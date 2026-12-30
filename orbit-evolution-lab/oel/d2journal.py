"""Append-only D2 journal. A snapshot is a self-contained prefix of one run."""
import hashlib
import json
from pathlib import Path
import sqlite3

FORMAT = "oel.d2.memory.v1"
EMPTY = "0" * 64
DEFAULT_BYTES = 64 << 20
# Everything else belongs to a particular occurrence, including its cost.
CONTENT = ("program", "claim", "packet", "source", "witness", "draft", "helpers")


def encode(obj):
    return json.dumps(obj, allow_nan=False, sort_keys=True, separators=(",", ":"))


def digest(obj):
    return hashlib.sha256(encode(obj).encode("ascii")).hexdigest()


def check_id(event, seq, previous):
    if (type(event.get("seq")) is not int or event["seq"] != seq
            or event.get("previous") != previous):
        raise ValueError(f"broken chain at #{seq}")
    body = {k: event[k] for k in CONTENT}
    meta = {k: v for k, v in event.items() if k not in CONTENT and k != "id"}
    if digest(body) != event["artifact"] or digest(meta) != event["id"]:
        raise ValueError(f"checksum mismatch at #{seq}")


def initialize(path, budget=DEFAULT_BYTES):
    """Create exclusively. A typo on later reads must never start a new run."""
    if type(budget) is not int or not 0 < budget < 2**63:
        raise ValueError("expected a positive byte budget")
    Path(path).touch(exist_ok=False, mode=0o600)
    db = sqlite3.connect(path)
    try:
        db.executescript("""
            BEGIN IMMEDIATE;
            CREATE TABLE config(format TEXT NOT NULL, budget INTEGER NOT NULL);
            CREATE TABLE objects(id TEXT PRIMARY KEY, data TEXT NOT NULL);
            CREATE TABLE events(seq INTEGER PRIMARY KEY, id TEXT UNIQUE NOT NULL,
              artifact TEXT NOT NULL REFERENCES objects(id), metadata TEXT NOT NULL,
              charged INTEGER NOT NULL);
        """)
        db.execute("INSERT INTO config VALUES (?,?)", (FORMAT, budget))
        for table in ("config", "objects", "events"):
            for action in ("UPDATE", "DELETE"):
                db.execute(f"""CREATE TRIGGER block_{table}_{action} BEFORE {action} ON {table}
                    BEGIN SELECT RAISE(ABORT, 'append-only journal'); END""")
        db.commit()
    finally:
        db.close()


class Journal:
    def __init__(self, path):
        self.db = sqlite3.connect(Path(path).resolve().as_uri() + "?mode=rw", uri=True)
        try:
            self.db.execute("PRAGMA trusted_schema=OFF")
            self.db.execute("PRAGMA foreign_keys=ON")
            config = self.db.execute("SELECT format, budget FROM config").fetchall()
            if len(config) != 1 or config[0][0] != FORMAT:
                raise ValueError("expected a D2.3 journal")
            self.budget = config[0][1]
        except Exception:
            self.db.close()
            raise

    def __enter__(self):
        return self

    def __exit__(self, *args):
        self.db.close()

    def _head(self):
        return self.db.execute(
            "SELECT seq,id,charged FROM events ORDER BY seq DESC LIMIT 1"
        ).fetchone() or (0, EMPTY, 0)

    def _append(self, record, guard=None):
        """Serialize the write and any capacity decision, never hold a lock for Lean."""
        record = record.copy()
        body = {key: record.pop(key) for key in CONTENT}
        artifact = digest(body)
        with self.db:
            self.db.execute("BEGIN IMMEDIATE")
            if guard:
                guard()
            n, previous, charged = self._head()
            meta = dict(record, seq=n+1, previous=previous, artifact=artifact)
            data, metadata = encode(body), encode(meta)
            inserted = self.db.execute("INSERT OR IGNORE INTO objects VALUES (?,?)",
                                       (artifact, data)).rowcount
            charged += len(metadata) + inserted*len(data)
            if charged > self.budget:
                raise ValueError("D2 storage budget exhausted. No event appended.")
            key = digest(meta)
            self.db.execute("INSERT INTO events VALUES (?,?,?,?,?)",
                            (n+1, key, artifact, metadata, charged))
        return dict(meta, id=key, **body)

    def get(self, seq):
        if type(seq) is not int or not 1 <= seq < 2**63:
            raise ValueError("expected a positive event number")
        row = self.db.execute("""
            SELECT e.id, e.metadata, o.data, p.id FROM events e
            JOIN objects o ON e.artifact=o.id LEFT JOIN events p ON p.seq=e.seq-1
            WHERE e.seq=?""", (seq,)).fetchone()
        if not row:
            raise ValueError(f"missing event #{seq}")
        key, meta, data, previous = row
        event = dict(json.loads(meta), id=key, **json.loads(data))
        check_id(event, seq, previous if seq > 1 else EMPTY)
        return event

    def snapshot(self, at=None):
        size, _, _ = self._head()
        if at is None:
            at = size
        if type(at) is not int or not 0 <= at <= size:
            raise ValueError("checkpoint outside this journal")
        events = [self.get(n) for n in range(1, at+1)]
        return dict(format=FORMAT, events=events, head=events[-1]["id"] if at else EMPTY)
