# 两种材料的无重叠 Dirichlet–Neumann 法

给定 $0<c<L$、$k,j>0$。左段的系数为 $k$，右段的系数为 $j$。两段分别解 $u''=p$ 和 $v''=s$，其中 $p,s$ 有连续实轴延拓。若物理源为 $F_L,F_R$，约定 $-(ku')'=F_L$、$-(jv')'=F_R$，则 $p=-F_L/k$，$s=-F_R/j$。两外端值固定为 $g,h$。内部约束为

$$u(c)=v(c),\qquad k u'(c)=j v'(c).$$

两边均用坐标向右的导数。右域在左端的外法向朝左，因此通量守恒在此写作等号。

## 从解算子求误差

左域给定 $u_t(c)=t$，右域取 $v_t'(c)=(k/j)u_t'(c)$。令 $A(t)=v_t(c)$。相同载荷作差使二阶导数消失，左端差为零，右端差为零。因此

$$u_t(x)-u_z(x)=\frac{x}{c}(t-z),\qquad v_t(x)-v_z(x)=(x-L)\frac{k}{j}\frac{t-z}{c}.$$

特别地 $A(t)-A(z)=-\mu(t-z)$，其中 $\mu=k(L-c)/(jc)>0$。通量守恒由构造自动满足，相容条件剩 $A(z)=z$。不假设全域问题有解，直接求得 $z=A(0)/(1+\mu)$。反过来，任意满足原方程及传递条件的解对必有同一个界面值，再由两个局部问题的唯一性确定两个场。

## 从误差推迭代

新值权重为 $\omega$，令 $T(t)=(1-\omega)t+\omega A(t)$。传值误差满足

$$T(t)-z=\bigl[1-\omega(1+\mu)\bigr]\,(t-z).$$

任意初值下两个局部场在各自闭区间上一致收敛到真解，当且仅当 $0<\omega<2/(1+\mu)$。充分性用上面两个场误差公式。必要性只要在左段右端观察原输入。取 $\omega=1/(1+\mu)$ 一次更新得到真迹，再解子域得到真场。若 $c=1,L=2,k=3,j=1$，权重 $1/2$ 对应倍率 $-1$，除真值外会振荡。

## 带非零源的手算检查

取 $c=1,L=2,k=3,j=1$，令 $g=h=0,p=2,s=0$。左段与右段的解分别是

$$u_t(x)=x^2+(t-1)x,\qquad v_t(x)=3(1+t)(x-2).$$

左侧 $u_t'(1)=1+t$，右侧 $v_t'(1)=3(1+t)$。两侧导数不同而通量相等。传回 $A(t)=-3(1+t)$，故真迹为 $z=-3/4$。从 $t=0$ 开始，新值权重 $1/2$ 产生 $0,-3/2,0,\ldots$。改用 $1/4$，从任意 $t$ 都会得到 $-3/4$。这也检查了通量正负号和权重乘在哪一项上。

```python
from fractions import Fraction as F
def transfer(t):
    return -3 * (1+t)
def update(t, weight):
    return (1-weight)*t + weight*transfer(t)
z = F(-3,4)
assert z == transfer(z)
t = update(0, F(1,2))
assert (t, update(t, F(1,2))) == (F(-3,2), 0)
assert all(update(t, F(1,4)) == z for t in (0, 1, F(7,3), z))
```

以上有理数复算作为算例。[解对存在唯一](../DDM/Layers.lean#L65)、[一步界面更新](../DDM/Layers.lean#L105)、[全初值收敛区间](../DDM/Layers.lean#L123)和[半权重反例](../DDM/Layers.lean#L163)的数学陈述由 Lean 检查。

常系数的解法和新值权重约定沿用[经典推导](Classic.md)，变系数限于分片常数，实际证明从连续子问题开始。
