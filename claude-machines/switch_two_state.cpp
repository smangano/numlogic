// Necessary conditions for returns beginning with opposite choices on two encounters.
// See paper/switch-two-state.md. Compile with -ftrapv.
// Arguments are maximum total, first case and last case (both inclusive).
// CHECK_PREFIX is a separate test mode. See the reproduction commands.
#include <cstdio>
#include <cstdlib>
#include <algorithm>
using I = long long;
I P[38]; // powers of three
I tick(I h){return h%2?(3*h+1)/2:h/2;}
// T in this program denotes TWO shortcut ticks.
I T(I h){return tick(tick(h));}
I nodes, leaves;
struct Base {
    int S; I D; int low, e; // e=odd count in the extra A block
    I initial(I H)const {return T(H+(low?D:-D));}
};
// The triples (H,x,y)+j*(dh,dx,dy), 0 <= j < N, for one encounter.
// cut restricts the index modulo jump. trim restricts to a value interval.
struct Axis {
    I H,x,y,dh,dx,dy,N;
    Axis cut(I t,I jump)const {
        I n=(N-t+jump-1)/jump;
        return {H+t*dh,x+t*dx,y+t*dy,n>1?dh*jump:0,n>1?dx*jump:0,n>1?dy*jump:0,n};
    }
    I count(I h,I d,I threshold)const{
        if(h>threshold)return 0;
        return d==0?N:std::min(N,(threshold-h)/d+1);
    }
    bool trim(I h,I d,I lo,I hi) {
        I first=count(h,d,lo-1),end=count(h,d,hi);
        if(first>=end)return false;
        H+=first*dh; x+=first*dx; y+=first*dy; N=end-first;
        if(N==1)dh=dx=dy=0;
        return true;
    }
};

// A(i), B(i) are the targets in a two-state recurrent class.
// The first six shapes exhaust these classes up to exchange of vertices.
struct Shape { int a[2], b[2]; };
const Shape shapes[]={
    {{1,0},{1,0}}, {{1,0},{0,1}}, {{0,1},{1,0}},
    {{0,0},{1,0}}, {{1,0},{0,0}}, {{0,0},{1,1}},
    // 6--11 require only one return from vertex 1. The unused image
    // is a dummy zero. Even cases omit B there and odd cases omit A.
    {{1,0},{1,0}}, {{1,0},{1,0}},
    {{0,0},{1,0}}, {{0,0},{1,0}},
    {{1,0},{0,0}}, {{1,0},{0,0}}
};
int shape;
Shape g;
bool activeA(int j) { return !j||shape<6||shape%2==0; }
bool activeB(int j) { return !j||shape<6||shape%2==1; }
// A zero scale marks an unused edge, so the other edge can be tested alone.

// A and B here are powers of three, A1 and B1 the updated powers.
// q is the current variable parity, ra and rb are the parities emitted
// by the two lookaheads. At even widths B uses the scale 4*B.
int advance_even(const Axis& input,int i,int q,int ra,int rb,const Base& b,
                 I A,I B,I A1,I B1,Axis* out) {
    int p=i==1;
    int jump=1;
    // Leave the B step divisible by four even after consuming two
    // digits, since the next visit reads its emitted digit up front.
    while((input.dx*jump&3)||(input.dy*jump&15))jump*=2;
    int count=0;
    if(jump>4)std::abort();
    for(int t=0;t<jump&&t<input.N;++t){
        Axis z=input.cut(t,jump);
        I a=p?-1:z.x&1;
        I f=(T(z.y)&1)^(i==0);
        if(p&&!b.low)f=-f;
        z.x+=a*(p?A/3:A); z.y+=f*(p?4*(B/3):4*B);
        if((A&&(z.x&3)!=p+2*ra) || (B&&(z.y&3)!=p+2*rb))continue;
        if((A&&!z.trim(z.x,z.dx,1,2*A+5))||(B&&!z.trim(z.y,z.dy,1,8*B+5)))continue;
        z.x=T(z.x); z.y=T(z.y);
        z.dx=z.dx*(p?3:1)*(ra?3:1)/4;
        z.dy=z.dy*(p?3:1)*(rb?3:1)/4;
        // At most four wrap combinations for each of four residue classes.
        for(int w=0;w<=(q&&A);++w)for(int v=0;v<=(q&&B);++v){
            Axis o=z;
            o.x-=w*A1; o.y-=v*4*B1;
            if((A&&!o.trim(o.x,o.dx,1,A1+5))||(B&&!o.trim(o.y,o.dy,1,4*B1+5)))continue;
            out[count++]=o;
        }
    }
    return count;
}

// At odd widths p is the variable parity. The A correction sign is
// determined modulo four. The B wrap can be ambiguous at one threshold.
int advance_odd(const Axis& input,int p,int ra,int rb,I A,I B,I A1,I B1,Axis* out) {
    int count=0;
    for(int t=0;t<4&&t<input.N;++t){
        Axis z=input.cut(t,4);
        I a=z.x&1;
        I f=T(z.y)&1;
        if(a&&p&&(z.x+A/3)%4!=2*ra)a=-1;
        if(p&&a) {
            if(a==1&&!z.trim(z.x,z.dx,1,A/3+2))continue;
            if(a==-1&&!z.trim(z.x,z.dx,A/3+2,A/2+6))continue;
        }
        z.x+=a*(p?A/3:A);
        if(A&&(z.x&3)!=2*ra)continue;
        if(A&&!z.trim(z.x,z.dx,1,2*A+6))continue;
        for(int v=0;v<=p*f;++v){
            Axis o=z;
            if(p&&f){
                if(v==0&&!o.trim(o.y,o.dy,1,4*B/3+2))continue;
                if(v==1&&!o.trim(o.y,o.dy,4*B/3+2,2*B+6))continue;
            }
            o.x=T(o.x);o.y=T(o.y)+(f-2*v)*B1;
            o.dx=o.dx*(ra?3:1)/4; o.dy=o.dy*(rb?3:1)/4;
            if((A&&!o.trim(o.x,o.dx,1,A1/2+6))||(B&&!o.trim(o.y,o.dy,1,2*B1+6)))continue;
            out[count++]=o;
        }
    }
    return count;
}

// B has finished. Check its target and the one extra A pair.
bool close_even(int j,const Axis& z,I HA,I HB,const Base& b,const Base& ca) {
   if(activeB(j)&&z.y!=HB)return false;
   if(!activeA(j))return true;
   I v=z.x+(z.x&1)*(b.e?3:1)*ca.D;
   if((v&3)!=2*ca.e)return false;
   I delta=T(v)-T(HA);
   return delta==0||(b.e&&delta==(ca.e?3:1)*ca.D);
}

// Check the last B block, the corresponding A block, and one extra A block.
bool close_odd(int j,const Axis& z,I HA,I HB,const Base& b,const Base& ca,const Base& cb,
               I A,int p,int ra) {
   I diff=HB-T(z.y);
   if(activeB(j)&&!(diff==0||diff==cb.D||(p&&diff==-cb.D)))return false;
   if(!activeA(j))return true;
   for(int a=z.x&1; a>=-1; a-=2) {
      if(a<0&&!p)continue;
      I v=z.x+a*(p?A/3:A);
      if(v<=0||(v&3)!=2*ra)continue;
      I x=T(v);
      for(int f=x&1;f>=-1;f-=2){
         if(f<0&&!b.e)continue;
         I w=x+f*ca.D;
         if(w>0&&(w&3)==2*ca.e&&T(w)==ca.initial(HA))return true;
      }
   }
   return false;
}

Base b[2];

template<bool Odd>
void visit(int i,const Axis& u,const Axis& v,int left,int right) {
    if(i>512)std::abort(); // no silent cutoff
#ifdef CHECK_PREFIX
    if(i==4){
        for(I h=0;h<u.N;++h)for(I j=0;j<v.N;++j)
            std::printf("%d %d %d %d %lld %lld %lld %d %lld %lld %lld %d\n",
                shape,int(Odd),b[0].S,b[1].S,u.H+h*u.dh,u.x+h*u.dx,u.y+h*u.dy,left,
                v.H+j*v.dh,v.x+j*v.dx,v.y+j*v.dy,right);
        return;
    }
#endif
    ++nodes;
    if(u.N==1&&v.N==1)++leaves;
    if(u.dy%4||v.dy%4)std::abort();
    int p=!Odd&&i==1;
    if((u.y&1)!=p || (activeB(1)&&(v.y&1)!=p))return;
    int remaining[2]={left,right};
    int used[2]={b[0].S-left,b[1].S-right};
    // The B values modulo four fix the variable parities at B targets.
    int y[2]={int((u.y>>1)&1),int((v.y>>1)&1)};
    if(activeB(1)&&g.b[0]==g.b[1]&&y[0]!=y[1])return;
    // Suffix of this row plus prefix of the corresponding target row.
    int sa[2],sb[2];
    for(int j=0;j<2;++j) {
        sa[j]=activeA(j)?remaining[j]+used[g.a[j]]+b[j].e:2;
        sb[j]=activeB(j)?remaining[j]+used[g.b[j]]:2;
        if(sa[j]<2||sb[j]<2)return;
    }
    const Axis* z[]={&u,&v};
    // If B is constant, try both parities at the missing target.
    for(int t=0;t<1+(!activeB(1)||g.b[0]==g.b[1]);++t) {
        int q[]={t,t};
        q[g.b[0]]=y[0]; if(activeB(1))q[g.b[1]]=y[1];
        if(!Odd&&i==0&&(!q[0]||!q[1]))continue;
        // Try every possible return. Continuations can remain possible.
        bool finish=i>=(Odd?1:2) && left==(Odd?q[0]:0) && right==(Odd?q[1]:0);
        if(Odd) {
            for(int j=0;j<2;++j)for(int k=0;k<2;++k){
                if(activeB(j)&&activeA(k)&&g.b[j]==g.a[k]&&q[j]!=b[k].e)finish=false;
                if(activeB(j)&&activeB(k)&&g.b[j]==g.b[k]&&q[j]!=q[k])finish=false;
            }
        } else if(q[0]!=b[0].e||q[1]!=b[1].e) finish=false;
        if(finish) {
            if(u.N!=1||v.N!=1)std::abort();
            for(int j=0;j<2;++j){
                int a=g.a[j], f=g.b[j];
                I HA=z[a]->H, HB=z[f]->H;
                finish &= Odd?close_odd(j,*z[j],HA,HB,b[j],b[a],b[f],P[sa[j]],q[j],q[a]):
                              close_even(j,*z[j],HA,HB,b[j],b[a]);
            }
            if(finish) std::printf("shape=%d k=%d S=%d,%d H=%lld,%lld\n",shape,
                 2*i+(Odd?3:2),b[0].S,b[1].S,u.H,v.H);
        }
        int l=left-p-q[0],r=right-p-q[1];
        if(l<0||r<0)continue;
        Axis options[2][16];
        int n[2]={0,0};
        for(int j=0;j<2;++j) {
            int ra=q[g.a[j]],rb=q[g.b[j]];
            int ea=sa[j]+ra-q[j],eb=sb[j]+rb-q[j];
            if((activeA(j)&&ea<2)||(activeB(j)&&eb<2))break;
            I A=activeA(j)?P[sa[j]]:0,B=activeB(j)?P[sb[j]]:0;
            I A1=activeA(j)?P[ea]:0,B1=activeB(j)?P[eb]:0;
            n[j]=Odd?advance_odd(*z[j],q[j],ra,rb,A,B,A1,B1,options[j]):
                     advance_even(*z[j],i,q[j],ra,rb,b[j],A,B,A1,B1,options[j]);
            if(!n[j])break;
        }
        for(int j=0;j<n[0];++j)for(int h=0;h<n[1];++h)
            visit<Odd>(i+1,options[0][j],options[1][h],l,r);
    }
}
// Initial intervals and congruences from the joint fixed-point test.
// At odd widths also process the first rotated block, which is always 11.
template<bool Odd>
int init(int j,int S,Base* bases,Axis* states) {
    int n=0;
    I D=P[S];
    for(int low=0;low<2;++low) {
        if constexpr (Odd) {
            I lo=low?1:17*D/9-1,hi=low?D/3+6:2*D+6;
            // The untested B target at odd width has q=1 but its
            // following p can be zero. Keep every odd H=2 mod 3.
            for(I residue=5;residue<24;residue+=6) {
                I start=residue+(std::max(0LL,lo-residue)+23)/24*24;
                for(I H=start;H<start+48&&H<=hi;H+=24) {
                    int e=(H+(low?D:-D))>>1&1;
                    Base b{S,D,low,e};
                    if(b.initial(H)%2)continue;
                    I v=H-(low?0:4*D/3);
                    I z=v+(low?1:-1)*(T(v)&1)*4*(D/9);
                    I x=b.initial(H)-(e?3*D:D)/9;
                    if((activeB(j)&&(z&3)!=3)||(activeA(j)&&(x&3)!=3))continue;
                    if(n>=16)std::abort();
                    bases[n]=b;
                    states[n++]={H,activeA(j)?T(x):0,activeB(j)?T(z):0,48,
                        activeA(j)?27*(e?3:1):0,activeB(j)?108:0,(hi-H+48)/48};
                }
            }
        } else {
            I lo=low?1:8*(4*D/9)-2,hi=low?4*D/3+5:4*D+5;
            // The dormant B target is still an encounter, but its
            // first middle need not be odd. Keep both values of e.
            for(int e=activeB(j)?1:0;e<=1;++e) {
                // Likewise the dormant A target can have first middle f=0.
                for(int f=activeA(j)?1:0;f<=1;++f) {
                    I H=2*e+4*((2*(e!=f)+8-low*(D%8))%8);
                    I step=32;
                    if(S>=3){while(H%3!=2)H+=32;step=96;}
                    H+=(std::max(0LL,lo-H)+step-1)/step*step;
                    if(H<=hi){
                        if(n>=16)std::abort();
                        bases[n]={S,D,low,e};
                        states[n++]={H,activeA(j)?T(H):0,activeB(j)?H:0,step,
                            activeA(j)?(e?3:1)*step/4:0,activeB(j)?step:0,(hi-H+step)/step};
                    }
                }
            }
        }
    }
    return n;
}

template<bool Odd>
void run(int bound,int lower) {
    for(int total=lower;total<=bound;++total) {
        nodes=leaves=0;
        for(int a=2;a<=total-2;++a){
            if(shape<3&&2*a>total)break;
#ifdef CHECK_PREFIX
            if(a!=9||total!=18)continue;
#endif
            Base d[16],c[16]; Axis u[16],v[16];
            int n=init<Odd>(0,a,d,u), m=init<Odd>(1,total-a,c,v);
            for(int j=0;j<n;++j)for(int k=0;k<m;++k){
                b[0]=d[j]; b[1]=c[k];
                if(Odd&&activeA(1)&&g.a[0]==g.a[1]&&b[0].e!=b[1].e)continue;
                visit<Odd>(Odd?1:0,u[j],v[k],a-(Odd?2:0),total-a-(Odd?2:0));
            }
        }
        std::fprintf(stderr,"shape=%d %s S=%d nodes=%lld leaves=%lld\n",shape,Odd?"odd":"even",total,nodes,leaves);
    }
}
int main(int argc,char** argv){
    int bound=argc>1?atoi(argv[1]):24;
    int first=argc>2?atoi(argv[2]):0;
    int last=argc>3?atoi(argv[3]):11;
    if(bound<4||bound>36||first<0||first>last||last>11)return 1;
    P[0]=1;for(int j=1;j<=37;++j)P[j]=3*P[j-1];
    for(shape=first;shape<=last;++shape){
        g=shapes[shape];
        run<false>(bound,4);
        run<true>(bound,4);
    }
}
