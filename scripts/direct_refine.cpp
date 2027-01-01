// 直接域覆盖。按反例后缀递增地细化并集，循环仅允许指向已承担同等或更强义务的行。
// 输出需另行检查，不以搜索器成功作为形式证明。
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <ctime>
#include <deque>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <unordered_map>
#include <vector>
using namespace std;
using Q=uint16_t;
using Set=vector<Q>;
using W=vector<uint64_t>;
constexpr int N=65536;
array<Q,3> T[N];
struct Hash{
 size_t operator()(const W &a)const{
   size_t h=7;for(auto v:a)h=(h*1000000007)^v^(v>>27);return h;
 }
};
void normalize(Set&s){
 sort(s.begin(),s.end());s.erase(unique(s.begin(),s.end()),s.end());
 if(!s.empty() && !s.front())s.erase(s.begin());
}
struct Node{Q q;Set s;array<int,3> next{};};
struct Result{int proof,bad;};
struct Solver{
 Set universe;
 int pos[N]{};
 vector<W> words;
 unordered_map<W,int,Hash> known;
 vector<array<int,3>> pre;
 vector<vector<int>> tests,cache;
 deque<Node> rows;
 int blocks,limit,active=0,peak=0;
 long long calls=0,learned=0,scans=0;
 double start=double(clock())/CLOCKS_PER_SEC,budget;
 Solver(Q q,Set s,double b,int l):limit(l),budget(b){
  auto push=[&](Q x){if(!pos[x]){universe.push_back(x);pos[x]=universe.size();}};
  push(q);push(0);for(Q a:s)push(a);
  for(size_t i=0;i<universe.size();i++)for(Q a:T[universe[i]])push(a);
  blocks=(universe.size()+63)/64;
  tests.resize(universe.size()+1);cache.resize(universe.size()+1);
  W w(blocks);for(Q a:universe)if(a&1)set(w,a);add(move(w));
  for(Q a:universe)if(a&1)tests[pos[a]].push_back(0);
 }
 void set(W&w,Q q){int i=pos[q]-1;w[i>>6]|=1ULL<<(i&63);}
 bool get(const W&w,Q q)const{int i=pos[q]-1;return (w[i>>6]>>(i&63))&1;}
 int add(W w){
  auto [it,ins]=known.emplace(w,words.size());if(!ins)return it->second;
  if(words.size()*size_t(blocks)>30000000)throw runtime_error("wordlimit");
  words.push_back(move(w));pre.push_back({-1,-1,-1});return int(words.size())-1;
 }
 int extend(int j,int x){
  if(pre[j][x]<0){
   W w(blocks);for(Q a:universe)if(get(words[j],T[a][x]))set(w,a);
   int i=add(move(w));pre[j][x]=i;
  }
  return pre[j][x];
 }
 bool hits(const Set&s,int j)const{
  for(Q a:s)if(get(words[j],a))return true;
  return false;
 }
 double elapsed()const{return double(clock())/CLOCKS_PER_SEC-start;}
 Result solve(Q q,const Set &all,int depth=0){
  if(++calls%2048==0 && elapsed()>budget)throw runtime_error("timeout");
  if(depth>4000)throw runtime_error("depth");
  peak=max(peak,depth);
  auto &bucket=cache[pos[q]];
  auto &req=tests[pos[q]];
  if(!q)return {-1,-1};
  for(int id:bucket){
   scans++;auto &s=rows[id].s;
   if(s.size()<=all.size() && includes(all.begin(),all.end(),s.begin(),s.end()))return {id,-1};
  }
  Set picked;
  size_t examined=0;
  for(;;){
   for(;examined<req.size();examined++){
    int j=req[examined];
    if(hits(picked,j))continue;
    // 优先选择短后缀覆盖数多的状态
    int best=-1;Q pick=0;
    for(Q a:all)if(get(words[j],a)){
     int score=0;
     for(size_t k=examined+1;k<min(req.size(),examined+65);k++)
      score+=get(words[req[k]],a);
     if(a==q)score+=1000;
     if(score>best)best=score,pick=a;
    }
    if(best<0)return {-1,j};
    picked.push_back(pick);
   }
   normalize(picked);
   if(int(rows.size())>=limit)throw runtime_error("rowlimit");
   int id=rows.size();rows.push_back({q,picked,{}});bucket.push_back(id);
   int bad=-1;
   for(int x=0;x<3;x++){
    Q r=T[q][x];Set ss;
    if(r){for(Q a:picked)ss.push_back(T[a][x]);normalize(ss);}
    auto b=solve(r,ss,depth+1);
    if(b.bad>=0){bad=extend(b.bad,x);break;}
    rows[id].next[x]=b.proof;
   }
   if(bad<0)return {id,-1};
   // 可能有后代借用了当前循环假设，整段回滚。保留所有独立的后缀实验。
   while(int(rows.size())>id){
    auto &b=cache[pos[rows.back().q]];assert(b.back()==int(rows.size())-1);
    b.pop_back();rows.pop_back();
   }
   assert(get(words[bad],q) && !hits(picked,bad));
   if(find(req.begin()+examined,req.end(),bad)==req.end()){req.push_back(bad);learned++;}
   if(!hits(all,bad))return {-1,bad};
  }
 }
 void output(int i){
  ofstream f("refine-"+to_string(i)+".txt");f<<rows.size()<<'\n';
  for(auto &r:rows){
   f<<r.q;for(int id:r.next)f<<' '<<id;for(Q a:r.s)f<<' '<<a;f<<'\n';
  }
  if(!f)throw runtime_error("write");
 }
};
int main(int argc,char **argv){
 int m,n;cin>>m;
 for(int i=0;i<m;i++){int q;cin>>q;for(auto &a:T[q])cin>>a;}
 cin>>n;vector<Q>d(n);vector<Set>roots(n);
 for(int i=0;i<n;i++){int l;cin>>d[i]>>l;roots[i].resize(l);for(auto &a:roots[i])cin>>a;normalize(roots[i]);}
 assert(cin && argc>=4);
 for(int j=3;j<argc;j++){
  int i=stoi(argv[j]);Solver s(d.at(i),roots[i],stod(argv[1]),stoi(argv[2]));
  string status="ok";try{
   auto a=s.solve(d[i],roots[i]);assert(a.proof==0 && a.bad<0);s.output(i);
  }catch(runtime_error&e){status=e.what();}
  long long total=0;for(auto &r:s.rows)total+=r.s.size();
  cout<<i<<" "<<status<<" rows "<<s.rows.size()<<" entries "<<total<<" root "<<(s.rows.empty()?0:s.rows.front().s.size())
      <<" words "<<s.words.size()<<" tests "<<s.learned<<" calls "<<s.calls<<" depth "<<s.peak<<" scans "<<s.scans<<" cpu "<<s.elapsed()<<endl;
 }
}
