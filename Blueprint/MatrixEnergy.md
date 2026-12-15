# 矩阵界面上，怎样验收近似子域的修正

## 模型与可检验的假设

设 $N,D$ 为两侧有共同自由度编号的界面刚度，$N$ 正定，$D$ 半正定，$A=N+D$。两侧凝聚载荷为 $b,c$。真解 $z$ 满足 $Az=b+c$。用 $Q_M(x)=x^\top Mx$ 记能量，假定 $A\preceq \Lambda N$，$\Lambda\ge1$。因为 $D\succeq0$，已有 $N\preceq A$。选定 $0\le\eta<1$ 与

$$0<\omega < \frac{2(1-\eta)}{\Lambda}.$$

设 $e=x-z$，本轮收到的反力包含偏差 $\delta$，$v=N^{-1}(Ae+\delta)$ 是提议的未松弛修正，$t=N^{-1}\delta$ 是其中的误差，$w=v-t$ 为参考修正。取 $x^+=x-\omega v$。验收条件是

$$Q_N(t)\le\eta^2 Q_N(v).$$

等价的计算量是比较反力偏差与收到的反力残差在 $N^{-1}$ 度量下的平方。它需要真反力或可证明的偏差上界。若每一轮都重新做完整参考求解，可能没有计算收益。若条件失败，可用准确的修正，令该步 $\delta=0$。这与按真实残差下降验收属于两种规则。

## 证明蓝图

1. 利用正定性，展开 $Q_N(t\pm\eta v)\ge0$，得 $|\langle v,Nt\rangle|\le\eta Q_N(v)$。当 $\eta=0$，正定性直接给出 $t=0$。
2. 展开 $Q_N(w)=Q_N(v-t)$，得 $Q_N(w)\le(1+\eta)^2 Q_N(v)$。又 $Nw=Ae$，由 $Q_N(w-e)\ge0$ 和 $Q_N(e)\le Q_A(e)$，有 $Q_A(e)\le Q_N(w)$。
3. 用 $Q_A(v)\le\Lambda Q_N(v)$，得到

$$
\begin{aligned}
Q_A(e-\omega v)
 &= Q_A(e)-2\omega\langle v,N(v-t)\rangle +\omega^2 Q_A(v)\\
 &\le Q_A(e)-\omega[2(1-\eta)-\omega\Lambda]Q_N(v)\\
 &\le qQ_A(e),\qquad
q=1-\frac{\omega[2(1-\eta)-\omega\Lambda]}{(1+\eta)^2}.
\end{aligned}
$$

4. 分母严格正。由 $\Lambda\ge1$ 和 $(1-\eta-\omega)^2\ge0$ 得 $0\le q<1$。任意随步变化的偏差只要每一步通过上述检验，能量趋于零。这里给出充分界，没有断言最优性。
5. 该推导是预条件 Richardson 与相对误差控制的一个有限维特例。比较量取收到的修正大小，不能把针对真修正的条件直接套入。尚无新颖性结论。

## 构造闭环，检查严格阈值是否可放宽

把相对验收写成实际选择函数，失败时偏差置零。允许任意候选序列依赖步数和当前位移。从给定起点递推构造闭环，证明在以上条件下存在唯一的平衡点且闭环能量误差趋零。

反向取任意正定 $N$，$D=(\Lambda-1)N$，零载荷，$0\le\eta<1$。对任意非零起点取 $k=\Lambda/(1-\eta)$，将本轮反力偏差设为 $\delta=\eta k Nx$。则 $v=kx$，$t=\eta v$，验收恰好取等号，每一轮都通过。松弛更新为 $(1-\omega k)x$。当 $\omega\Lambda\ge 2(1-\eta)$，能量不会下降且不能趋零。故就整个允许类而言，步长的严格上界不能放宽。它与充分收敛率 $q$ 是否最优是两个问题。这个族允许 $\Lambda=1$ 和 $D=0$。

## 同一个测试的第二种写法

对 $0\le\eta<1$ 和 $w=v-t$ 展开两边的平方，有

$$Q_N(t-\eta^2v)-\eta^2Q_N(w)=(1-\eta^2)\left[Q_N(t)-\eta^2Q_N(v)\right].$$

因此验收条件等价于 $Q_N((1-\eta^2)v-w)\le\eta^2Q_N(w)$。经缩放后就能与相对真实梯度的误差模型比较。对步长取 $\omega\Lambda=1-\eta^2$，重新配方给出更简单的单步界

$$Q_A(e^+)\le Q_A(e)-\omega Q_N(w)\le(1-\omega)Q_A(e).$$

第一步将 $2\langle v,Nw\rangle$ 写成 $Q_N(v)+Q_N(w)-Q_N(t)$，由验收条件消去 $Q_N(t)$。不能据此断言这个步长对任意谱和任意损失都最优。
