# References

The following are the results used as axioms in the formalization. We indicate how the statements in Lean follow from the references.

## Sobolev functions

Let $B$ be a ball in $\mathbb R^8$ and let $\rho=|x|$. We use the definition of weak derivatives in [Domain.lean](Domain.lean). Testing in the coordinate directions gives the usual definition. Conversely, the identity in an arbitrary direction follows by linearity.

We refer to H. Brezis, [*Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Chapter 9](https://www.math.utoronto.ca/almut/Brezis.pdf#page=287), for the extension theorem (Theorem 9.7), approximation by smooth functions (Corollary 9.8) and the characterization of zero boundary values by extension by zero (Proposition 9.18).

**`hardy_ball`.** Let $u\in H^1(B)$ and extend $u$ to $U\in H^1(\mathbb R^8)$. By the classical Hardy inequality,

$$
9\int_{\mathbb R^8}\frac{|U|^2}{\rho^2}\leq\int_{\mathbb R^8}|\nabla U|^2.
$$

See R. Frank and R. Seiringer, [*Non-linear ground state representations and sharp Hardy inequalities*, (1.1)](https://arxiv.org/pdf/0803.0503#page=1), with $p=2$ and $N=8$. The inequality follows for $U$ by approximation and Fatou's lemma. We only use that $u/\rho\in L^2(B)$.

**`trunc_trace` and `square_trace`.** Suppose $u,v\in H^1(B)$ and $v-u\in H^1_0(B)$. Adding the zero extension of $v-u$ to $U$ gives an extension $V$ of $v$. Thus $U=V$ and $\nabla U=\nabla V$ almost everywhere outside $B$.

For $0<m\leq 1$ and $\delta>0$, let $T(t)=0$ for $t\leq\delta$ and $T(t)=t^m-\delta^m$ otherwise. Since $T$ is Lipschitz, the chain rule gives $\nabla T(U)=T'(U)\nabla U$, where we may take $T'(\delta)=0$ since $\nabla U=0$ almost everywhere on $\{U=\delta\}$. See W. Arendt and M. Kreuter, [*Mapping theorems for Sobolev spaces of vector-valued functions*, Theorem 4.2](https://arxiv.org/pdf/1611.06161). Applying the same argument to $V$ and subtracting gives `trunc_trace`.

Similarly, $U^2\in W^{1,1}(\mathbb R^8)$ and $\nabla(U^2)=2U\nabla U$. This follows by smooth approximation in $H^1$ and the Cauchy-Schwarz inequality. Subtracting the corresponding identities for $U$ and $V$ gives `square_trace`. Here equality of traces is understood in $W^{1,1}$.

**`brezis_density`.** We use the density of $C_c^\infty(\mathbb R^8)$ in $W^{1,1}(\mathbb R^8)$. This follows by cutting off at infinity and mollifying, as in the proof of Corollary 9.8 of Brezis. In [WeightedGreen.lean](WeightedGreen.lean) we identify a vector with the linear functional given by its inner product.

**`ziemer_2_2_2`.** See W. Ziemer, [*Weakly Differentiable Functions*, Theorem 2.2.2, p. 52](https://doi.org/10.1007/978-1-4612-1015-3). Let $F$ be a bi-Lipschitz map of $\mathbb R^8$ onto itself preserving an open set $\Omega$. Apply the theorem to $F^{-1}$ to obtain $v=u\circ F^{-1}\in H^1(\Omega)$. Applying it again to $u=v\circ F$ gives

$$
\nabla u(x)=DF(x)^T\nabla v(F(x))
$$

almost everywhere in $\Omega$. This is the form used in [TRPullback.lean](TRPullback.lean).

## Free boundary regularity and viscosity solutions

We write $q=-\gamma$ for the positive exponent in the papers of D. De Silva and O. Savin. The numbering below is that of the linked preprints.

**`deSilvaSavin_1_1`.** By [*Compactness estimates for minimizers of the Alt-Phillips functional of negative exponents*, Theorem 1.1](https://arxiv.org/pdf/2211.00553#page=3), the free boundary is of class $C^{1,\delta}$ in dimensions $n\leq 7$ for $q<2$ sufficiently close to $2$. We may take the same neighborhood of $2$ for all these dimensions. A local graph has a $C^1$ defining function with nonvanishing gradient, as required in [Dimension.lean](Dimension.lean).

**`deSilvaSavin_4_4`.** See [*The Alt-Phillips functional for negative powers*, (2.1)–(2.2), Definition 4.1 and Proposition 4.4](https://arxiv.org/pdf/2203.07123#page=9). In their normalization the potential in twice the energy is $(2/q)u^{-q}$ in the positive phase. Let $a=(2/q)^{1/(2+q)}$. Replacing $u$ and every competitor by $au$ and the corresponding multiple of the competitor gives $a^2J_\gamma$ for twice their energy. Applying Proposition 4.4 on translated unit balls and dividing by $a$, we obtain

$$
\Delta u=\frac{\gamma}{2}u^{\gamma-1}\quad\text{in }\{u>0\}.
$$

Since $1-\beta=q\beta/2$, the leading coefficient of the comparison functions becomes $[\beta(1-\beta)]^{-1/(2+q)}/a=\beta^{-\beta}$. The sign of the second coefficient is unchanged. This gives the formulation in [Viscosity.lean](Viscosity.lean).
