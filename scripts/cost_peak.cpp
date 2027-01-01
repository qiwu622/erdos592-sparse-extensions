// 仅在专属 Colab 运行。三带全高度或最高可行高度，游程总数分层。
#include <bits/stdc++.h>
using namespace std;
struct Step {int dst,bound,g;};
struct Cell {int key,x,y,z;};
constexpr int pairs3[][2]={{0,1},{0,2},{1,2}};
int main(int argc,char **argv){
 bool all=false,trace=false,rev=true;
 string file;
 for(int i=1;i<argc;i++){
    string s=argv[i];
    if(s=="--all")all=true;
    else if(s=="--trace")trace=true;
    else if(s=="--forward")rev=false;
    else if(s=="--planes" && i+1<argc)file=argv[++i];
    else return 2;
 }
 vector<unsigned char> best;
 vector<uint32_t> back;
 vector<Step> jump[3][3];
 vector<vector<Cell>> layers;
 int cap;string w;
 while(cin>>cap>>w){
    assert(w.size()%2 && w.size()<=245 && w.find_first_not_of("123")==string::npos && cap>=0 && cap<250);
    if(rev)reverse(w.begin(),w.end());
    string tape="044"+w+"44";
    int n=w.size()+4,N=2*n+2,S=N*N,size=S*N;
    if(int(best.size())<size)best.resize(size,255);
    if(trace)back.resize(size);
    layers.resize(3*n+1);
    for(int i=0;i<3;i++)for(int j=0;j<3;j++){
        auto& v=jump[i][j];v.resize(N);
        for(int s=0;s<N;s++){
            int k=s/2,m=s%2;
            Step bad={0,0,0};
            if(i!=pairs3[j][0] && i!=pairs3[j][1])v[s]={s,5,0};
            else if(i==pairs3[j][k%2])v[s]=(m && k<n)?Step{2*k+2,tape[k+1]-'0',1}:bad;
            else v[s]=k?Step{s,tape[k]-'0',0}:bad;
        }
    }
    int start=1+N+S,count=0,edges=0;
    best[start]=0;layers[0].push_back({start,1,1,1});
    for(int r=0;r<=3*n;r++){
        count+=layers[r].size();
        for(auto t:layers[r])for(int i=0;i<3;i++){
            Step x=jump[i][0][t.x],y=jump[i][1][t.y],z=jump[i][2][t.z];
            int g=x.g+y.g+z.g,pay=best[t.key]+g-1;
            if(!g || pay>cap)continue;
            for(int h=min({3,x.bound,y.bound,z.bound});h;--h){
                int u=x.dst|(x.bound==4||x.bound==h),v=y.dst|(y.bound==4||y.bound==h),b=z.dst|(z.bound==4||z.bound==h);
                int key=u+N*v+S*b;
                ++edges;
                if(best[key]>pay){
                    if(best[key]==255)layers[r+g].push_back({key,u,v,b});
                    best[key]=pay;
                    if(trace)back[key]=(uint32_t(t.key)<<4)|(i<<2)|h;
                }
                if(!all)break;
            }
        }
    }
    int ans=best[size-1];
    cout<<(ans==255?-1:ans-3)<<" "<<count<<" "<<edges<<" ";
    if(trace && ans!=255){
        vector<string> a;
        for(int k=size-1;k!=start;k=back[k]>>4){
            int j=back[k]&15;
            a.push_back(string(1,'A'+j/4)+char('0'+j%4));
        }
        assert(int(a.size())==3*n-ans);
        if(!rev)reverse(a.begin(),a.end());
        for(auto &s:a)cout<<s;
    }
    cout<<endl;
    if(!file.empty()){
        assert(all && rev && ans==255 && cap<31);
        int len=(size+7)/8;
        vector<uint8_t> data(5*len,0);
        for(auto& l:layers)for(auto t:l){
            int p=cap+1-best[t.key];
            for(int i=0;i<5;i++)if(p>>i&1)data[i*len+t.key/8]|=1<<(t.key%8);
        }
        ofstream out(file,ios::binary);out.write((char*)data.data(),data.size());out.close();assert(out.good());break;
    }
    for(auto& l:layers){for(auto t:l)best[t.key]=255;l.clear();}
 }
}
