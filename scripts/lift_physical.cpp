// 正向穷尽实际高度。递归求后缀最长合法动作数，边使投影游程总数严格增加。
// 每条带单独读入。不用回跳表、势函数、轮廓程序或预设代价界。
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using Point = std::array<int,3>;
struct Physical {
  // 编号 2*i+b 表示已开 i 个游程，b 表示第 i 个已达标（零个时取 1）。
  std::array<std::string,3> tapes;
  std::array<std::array<std::vector<int>,10>,3> advance;
  Point goal;
  std::vector<int16_t> dist;
  long long states=0, edges=0;
  explicit Physical(const std::array<std::string,3>& words) {
    int order[3][2]={{0,1},{0,2},{1,2}};
    for(int k=0;k<3;k++) {
      assert(words[k].size()%2 && words[k].size()<=255 &&
        words[k].find_first_not_of("123")==std::string::npos);
      tapes[k]="44"+words[k]+"44";
      goal[k]=2*int(tapes[k].size())+1;
      for(int i=1;i<=9;i++){
        int v=(i-1)/3, value=1+(i-1)%3;
        auto& nxt=advance[k][i];
        nxt.assign(goal[k]+1,0);
        for(int a=1;a<=goal[k];a++){
          if(v!=order[k][0] && v!=order[k][1]){nxt[a]=a;continue;}
          int count=a/2;
          bool same=count>0 && v==order[k][(count-1)%2];
          if(!same){
            if(!(a%2) || count==int(tapes[k].size()) || v!=order[k][count%2])continue;
            ++count;
          }
          int target=tapes[k][count-1]-'0';
          if(value<=target) nxt[a]=2*count+int((same && (a%2)) || target==4 || value==target);
        }
      }
    }
    dist.assign((goal[0]+1)*(goal[1]+1)*(goal[2]+1),-2);
  }
  int index(Point p) const { return (p[0]*(goal[1]+1)+p[1])*(goal[2]+1)+p[2]; }
  static int opened(Point p){return p[0]/2+p[1]/2+p[2]/2;}
  bool move(Point p,int i,Point& q) const {
    for(int k=0;k<3;k++){
      q[k]=advance[k][i][p[k]];
      if(!q[k])return false;
    }
    return opened(p)<opened(q);
  }
  int best(Point p) {
    auto& val=dist[index(p)];
    if(val!=-2)return val;
    states++;
    if(p==goal)return val=0;
    int ans=-1;
    Point q;
    for(int i=1;i<=9;i++)if(move(p,i,q)){
      edges++;
      int b=best(q);
      if(b>=0)ans=std::max(ans,1+b);
    }
    return val=ans;
  }
  void report(){
    Point p{1,1,1},q;
    int b=best(p);
    std::string trace;
    while(b>0){
      int i=1;
      for(;i<=9;i++)if(move(p,i,q) && best(q)==b-1)break;
      assert(i<=9);
      trace.push_back(char('0'+i));
      p=q; --b;
    }
    assert(b==-1 || p==goal);
    std::cout << (b==-1?-1:opened(goal)-int(trace.size())-3) << " "
              << states << " " << edges << " " << (b==-1?"-":trace) << "\n" << std::flush;
  }
};
int main() {
  std::array<std::string,3> w;
  while(std::cin>>w[0]>>w[1]>>w[2])Physical(w).report();
  assert(std::cin.eof());
}
