# 灵敏度与可用的局部收敛半径

写 $F(x)=Tx-g e(x)$，$x$ 是相对于参考界面解的误差，$e$ 是已在同一坐标和尺度下表示的算子偏差。选择包含零点的闭球 $\|x\|\le R$。设 $e(0)=0$，球上每一点可微且 $\|De(x)\|\le L$，$g\ge0$，并且对所有向量 $v$ 有

$$\|Tv\|+gL\|v\|\le r\|v\|,\qquad 0\le r<1.$$

由球的凸性和平均值不等式，$\|e(x)-e(y)\|\le L\|x-y\|$。特别地，$\|F(x)\|\le r\|x\|$，所以球自动保持不变。归纳得 $\|F^n(x_0)\|\le r^n\|x_0\|\to0$。球上的导数界需要另行认证，随机抽样 Jacobian 不能提供全称证明。

标量 D–N 令 $D=3,N=f=1,\omega=1/4$。对每个 $\varepsilon>0$，令

$$b_\varepsilon(x)=\varepsilon\sin\left(\frac{8}{\varepsilon}(x-1/4)\right).$$

有 $|b_\varepsilon|\le\varepsilon$，$b_\varepsilon(1/4)=0$。更新为 $G(x)=1/4-b_\varepsilon(x)/4$，所以 $G'(1/4)=-2$。任意包含该点的开邻域都不可能有严格收缩常数。该局部导数结论不等价于所有起点的轨道都发散。
