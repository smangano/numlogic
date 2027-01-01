"""Offline: hostile and ordinary refusals through the real client and meter. A local server stands in for the provider."""
import sys,json,time,threading,tempfile,os
sys.path.insert(0,'.')
from http.client import HTTPConnection
from http.server import BaseHTTPRequestHandler,ThreadingHTTPServer
from oel import examhttp as H, exammeter as M, examprompts as P
KEY='plantedkey0123456789'; SECRET='confidential words from the prompt'; MODE={}
E=lambda **k: json.dumps({"error":dict(k,message=SECRET)}).encode()
CASES={'nested param':(400,E(type='invalid_request_error',code='unknown_parameter',param='prompt_cache_options.mode')),
 'text in code':(400,E(type='x',code=SECRET)), 'key as code':(401,E(type='auth',code=KEY)),
 'quota':(429,E(type='insufficient_quota',code='insufficient_quota',param=None)),
 'redirect':(302,b''), 'stalled body':(500,None), 'html':(502,b'<html>'+SECRET.encode())}
class S(BaseHTTPRequestHandler):
    def log_message(self,*a): pass
    def do_POST(self):
        self.rfile.read(int(self.headers['Content-Length'])); MODE['n']=MODE.get('n',0)+1
        code,b=(200,b'{"input_tokens":1400}') if self.path==H.COUNT_PATH else CASES[MODE['m']]
        try:
            self.send_response(code); self.send_header('Content-Length',str(len(b) if b is not None else 50))
            if code==302: self.send_header('Location','http://127.0.0.1:1/elsewhere')
            self.end_headers()
            if b is None: self.wfile.write(b'{"err'); self.wfile.flush(); time.sleep(2)
            else: self.wfile.write(b)
        except OSError: pass
srv=ThreadingHTTPServer(('127.0.0.1',0),S); threading.Thread(target=srv.serve_forever,daemon=True).start()
conn=lambda host,timeout,context: HTTPConnection('127.0.0.1',srv.server_port,timeout=1)
for m in CASES:
    MODE.update(m=m,n=0)
    with tempfile.TemporaryDirectory() as t:
        p=os.path.join(t,'j.sqlite')
        with M.journal(p,'live-pilot',3584000) as db:
            meter=M.Meter(db,H.ResponsesClient(KEY,connection_factory=conn))
            try: meter.request(1,'feedback','rule',1,12000,lambda h:P.rule(1,24000)); r=None
            except M.Halt as e: r=meter.finish('halted',str(e))
            try: meter.request(1,'feedback','rule',2,12000,lambda h:P.rule(2,12000)); again='ALLOWED'
            except M.Halt as e: again='blocked'
        raw=open(p,'rb').read()
        print(f"{m:13}| {r['status']} | {r['reason']} | held {r['heldMicros']} | requests {MODE['n']} | next call {again} | key saved {KEY.encode() in raw} | text saved {SECRET.encode() in raw}")
