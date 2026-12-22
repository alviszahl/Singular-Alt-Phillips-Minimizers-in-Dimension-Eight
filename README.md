# Singular Alt-Phillips Minimizers in Dimension Eight

This repository contains a Lean formalization of Theorem 1.1 of my paper *Singular Alt-Phillips Minimizers in Dimension Eight*.

For $\gamma>-2$ sufficiently close to $-2$, we construct a $\beta$-homogeneous global minimizer of the Alt-Phillips functional

$$
J_\gamma(u,B)=\int_B\left(|\nabla u|^2+u^\gamma\chi_{\{u>0\}}\right)\,dx,
\qquad \beta=\frac{2}{2-\gamma},
$$

in $\mathbb R^8$. The minimizer is invariant under $O(4)\times O(4)$ and its positivity set is given by

$$
\{u>0\}=\{(x,y)\in\mathbb R^4\times\mathbb R^4: |y|<|x|\tan L\},
\qquad 0\leq L-\frac{\pi}{4}\leq C(2+\gamma).
$$

Moreover, for every ball $B\subset\mathbb R^8$ and every $v\geq 0$ with $v-u\in H^1_0(B)$, we have

$$
J_\gamma(v,B)-J_\gamma(u,B)\geq c\beta\int_B\frac{|v-u|^2}{\rho^2},
\qquad \rho=|(x,y)|,
$$

where $c,C>0$ are independent of $\gamma$. In particular, the minimizer is unique up to equality almost everywhere for its boundary values on each ball.

The free boundary is singular at the origin and converges to the Simons cone as $\gamma\to-2$. Together with the regularity result of De Silva and Savin, this shows that eight is the lowest dimension in which singular minimizers exist for $\gamma$ sufficiently close to $-2$.

## The formalization

Theorem 1.1 is proved in [GlobalMinimum.lean](GlobalMinimum.lean) (`Cone.Window.global_minimum`). The theorem and its consequences are stated together in [Paper.lean](Paper.lean) (`Cone.Window.paper`).

We first construct the angular profile and choose the opening $L$ so that $E(L)=0$. To prove minimality we construct two vector fields $N$ and $D$ and complete the square in $J_\gamma$.

In [Domain.lean](Domain.lean), $g$ denotes the weak gradient of $u$. For $u,v\in H^1(B)$, `SameTrace` means that the weak gradient of the zero extension of $v-u$ is the zero extension of $\nabla v-\nabla u$. On a ball this is equivalent to $v-u\in H^1_0(B)$. We may assume that $J_\gamma(v,B)<\infty$, since otherwise the inequality is immediate.

The constant $c$ in Theorem 1.1 is denoted by $\kappa$. In [Stability.lean](Stability.lean) we obtain the estimate in Corollary 6.4 with the same $\kappa$ in place of $1/3072$. We do not keep track of its numerical value. For the viscosity property we use the result of De Silva and Savin.

## Assumptions

In addition to the standard axioms of Lean, `Cone.Window.paper` uses the following seven statements as axioms. The first four suffice for `Cone.Window.global_minimum`.

| Statement | Lean declaration |
|---|---|
| Hardy's inequality after extension from a ball | [`hardy_ball`](Literature.lean#L11) |
| Equality of traces after truncation | [`trunc_trace`](Literature.lean#L15) |
| Equality of traces after squaring | [`square_trace`](Literature.lean#L23) |
| Density of $C_c^\infty$ in $W^{1,1}(\mathbb R^8)$ | [`brezis_density`](WeightedGreen.lean#L11) |
| Sobolev chain rule under a bi-Lipschitz change of variables | [`ziemer_2_2_2`](TRPullback.lean#L10) |
| Regularity in dimensions at most seven for $\gamma$ close to $-2$ | [`deSilvaSavin_1_1`](Dimension.lean#L34) |
| Minimizers are viscosity solutions | [`deSilvaSavin_4_4`](Viscosity.lean#L22) |

We refer to [REFERENCES.md](REFERENCES.md) for the references and the changes of normalization.

## Checking the proof

We use Lean and Mathlib `v4.27.0-rc1`. With [Elan](https://github.com/leanprover/elan) and Git installed, run the following from the root of the repository.

```sh
lake exe cache get
lake build
```

To see the axioms used in the two statements, run

```sh
lake env lean GlobalMinimum.lean
lake env lean Paper.lean
```
