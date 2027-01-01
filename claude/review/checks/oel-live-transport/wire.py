"""Offline: what the live client and meter do when a reply is slow or refused. A local server stands in for the provider."""
import sys,json,time,threading,tempfile,os,sqlite3
sys.path.insert(0,'.')
from http.client import HTTPConnection
from http.server import BaseHTTPRequestHandler,ThreadingHTTPServer
from oel import examhttp as H, exammeter as M, examprompts as P
MODE={}
class S(BaseHTTPRequestHandler):
    def log_message(self,*a): pass
    def do_POST(self):
        self.rfile.read(int(self.headers['Content-Length']))
        if self.path==H.COUNT_PATH: code,body=200,{"input_tokens":1400}
        elif MODE['m']=='slow': time.sleep(3); code,body=200,{}
        else: code,body=400,{"error":{"type":"invalid_request_error","code":"unknown_parameter","message":"example","param":"example"}}
        b=json.dumps(body).encode()
        try: self.send_response(code); self.send_header('Content-Length',str(len(b))); self.end_headers(); self.wfile.write(b)
        except OSError: pass
srv=ThreadingHTTPServer(('127.0.0.1',0),S); threading.Thread(target=srv.serve_forever,daemon=True).start()
def conn(host,timeout,context): return HTTPConnection('127.0.0.1',srv.server_port,timeout=1)   # 1 s stands in for 180 s
for m in ('slow','refused'):
    MODE['m']=m; KEY='planted-key-0123456789'
    with tempfile.TemporaryDirectory() as t:
        p=os.path.join(t,'j.sqlite')
        with M.journal(p,'live-pilot',3584000) as db:
            meter=M.Meter(db,H.ResponsesClient(KEY,connection_factory=conn))
            try: meter.request(1,'feedback','rule',1,12000,lambda h:P.rule(1,24000)); r='no halt'
            except M.Halt as e: r=meter.finish('halted',str(e))
        print(m,{k:r[k] for k in ('status','reason','chargedMicros','heldMicros')},'outcome',r['calls'][0]['outcome'],'| planted key in journal:',KEY.encode() in open(p,'rb').read())
        print('   receipt stored:',sqlite3.connect(p).execute('select receipt,answer from dispatch').fetchall())
print('tokens per second needed inside 180 s: 12,000 ->',round(12000/180,1),' 24,000 ->',round(24000/180,1))
