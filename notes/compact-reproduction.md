# 收缩证书复现实验

在本项目专属 Colab 的 independent 目录放置 scripts 下同名程序和 experiments 下数据，固定数据目录为 ../build/datos。设置 LEAN_NUM_THREADS=1 和 OMP_NUM_THREADS=1。下列命令可从原始闭包直接复现优化，另存结果以免覆盖。

```bash
python3 direct_trim.py --out rerun.json
cmp rerun.json refine-trim.json
python3 emit_profiles.py --data direct.json --cert rerun.json --out rerun >rerun.txt
python3 check_profiles.py ../build/datos rerun.json rerun
```

如需从头重搜，先执行下列命令，再给收缩器加 --archive regenerated.tar.gz。任一域未得到 ok 时须停下核对资源上限，超时不蕴含反例。

```bash
python3 direct_export.py direct.json >input.txt
g++ -O3 -std=c++17 direct_refine.cpp -o direct_refine
./direct_refine 180 300000 0 1 2 4 5 6 7 {9..40} <input.txt
tar -czf regenerated.tar.gz refine-[0-9]*.txt
```

原归档 SHA-256 为 5c174b696426f906c206dd853680f0c59cbb29e3e04d3e2484949d2913b58839。重打包的时间和元数据会改变，须比较解包内容。收缩 JSON 的 SHA-256 为 75da34cdd6d51a4554717adb76188f9a6492b040756e84c7f30d2e09512afb49。

每行存左状态、三个目标行号及右状态序列，−1 指死行。Lean 版另存宽度、空词见证和三组来源下标。每 32 行前置 33 个小端 16 位字节偏移。每 128 行至多一个分块定理，平衡合并。核验器从 U.mundo 按原位布局取得转移，从 U.cab 和 U.rangos 核对起点，再读取生成的 Lean 常量，和收缩 JSON 逐行往返比对。

破坏测试以 verification/compact-profile-review2.log 为准。每个域各测试左状态、起点、目标行、左跳转、来源越界、空词校验六类损坏。27 个宽度大于一的域再各选一条内部边，改变为范围内但转移结果错误的来源下标。12 个单状态域没有这种替代下标。共 261 次拒绝。旧轮仅改变根行，未与本轮累加。
