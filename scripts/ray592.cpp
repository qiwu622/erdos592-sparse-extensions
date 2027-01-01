// 仅在专属标准 CPU 上执行。图的三个坐标各自允许回跳，不同步。
// 每个普通动作同时更新两条带，每个回跳只影响一条带，费用为 0。
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using byte8=uint8_t;
using Mark=pair<int,int>;
constexpr int n=145,N=292,S=N*N,vol=S*N,lim=18;
constexpr int H[]={1,N,S};
static int dst[3][4][3][N];
static vector<byte8> f(vol);
static vector<int> q[lim+1];
static const int pairs3[][2]={{0,1},{0,2},{1,2}};
void init(const string &r) {
 for(int a=0;a<3;a++)for(int h=1;h<=3;h++)for(int j=0;j<3;j++)for(int s=0;s<N;s++){
    int k=s/2,u=s%2;
    if(a!=pairs3[j][0] && a!=pairs3[j][1]){dst[a][h][j][s]=s;continue;}
    if(a==pairs3[j][k%2]){
       if(!u || k==n)continue;
       k++;u=0;
    }else if(!k)continue;
    int t=r.at(k)-'0';
    if(t>=h)dst[a][h][j][s]=2*k+(u||t==4||t==h);
 }
}
void relax(int s,int v){
 if(v>f[s]){f[s]=v;q[v].push_back(s);}
}
int solve(const vector<Mark>& jumps,bool all=false){
 for(auto& v:q)v.clear();
 fill(f.begin(),f.end(),0);
 vector<int> drop[N];
 for(auto [k,d]:jumps)for(int u=0;u<2;u++)drop[2*k+u].push_back(d*2);
 relax(1+N+S,lim);
 int count=0;
 for(int v=lim;v>0;--v)for(size_t it=0;it<q[v].size();it++){
   int s=q[v][it];
   if(f[s]!=v)continue;
   if(!all && s==vol-1)return -v;
   count++;
   int c[]={s%N,s/N%N,s/S};
   for(int j=0;j<3;j++)for(int delta:drop[c[j]])relax(s-H[j]*delta,v);
   for(int a=0;a<3;a++)for(int h=1;h<=3;h++){
     auto &t=dst[a][h];
     int x=t[0][c[0]],y=t[1][c[1]],z=t[2][c[2]];
     if(!x||!y||!z)break;
     int opened=(x/2-c[0]/2)+(y/2-c[1]/2)+(z/2-c[2]/2);
     if(opened)relax(x+N*y+S*z,v-opened+1);
   }
 }
 return f.back()?-f.back():count;
}
void dump(const string &file) {
 ofstream out(file,ios::binary);
 vector<byte8> bits(5*(vol/8));
 for(int i=0;i<vol;i++)for(int j=0;j<5;j++)if((f[i]>>j)&1)
     bits[(vol/8)*j+i/8]|=1<<(i%8);
 out.write((char*)bits.data(),bits.size());assert(out.good());
}
int main(){
 string w;cin>>w;assert(w.size()==141);
 reverse(w.begin(),w.end());string r="#44"+w+"44";init(r);
 int base=solve({});cout<<"BASE "<<base<<endl;assert(base==774500);
 dump("control.bin");
 vector<Mark> jumps;
 for(int phase=0;phase<4;phase++){
    vector<Mark> more;
    for(int k=5;k<=143;k++){
       int t=(r[k]==r[k-2]?(r[k]==r[k-1]?0:r[k]=='1'?1:r[k]=='2'?2:3):-1);
       if(t==phase)more.push_back({k,2});
    }
    auto now=jumps;now.insert(now.end(),more.begin(),more.end());
    int cnt=solve(now);cout<<"GROUP "<<phase<<" candidates "<<more.size()<<" score "<<cnt<<endl;
    if(cnt>0)jumps=now;
    else for(auto p:more){
        jumps.push_back(p);
        if(solve(jumps)<0){cout<<"SKIP "<<p.first<<endl;jumps.pop_back();}
    }
    assert(solve(jumps)>0);dump("trial"+to_string(phase)+".bin");
    cout<<"TAKE "<<phase<<" "<<jumps.size();
    for(auto [k,d]:jumps)cout<<" "<<k;
    cout<<endl;
 }
 ofstream out("loops.txt");
 int cnt=solve(jumps,true);
 assert(cnt>0);
 sort(jumps.begin(),jumps.end());
 for(auto [k,d]:jumps){
    out<<k<<" "<<d<<"\n";
    cout<<"LOOP "<<k<<" "<<r[k]<<r[k-1]<<r[k-2]<<" forward "<<n-k<<endl;
 }
 dump("loop.bin");
 cout<<"RAY_OK "<<cnt<<" "<<jumps.size()<<endl;
}
