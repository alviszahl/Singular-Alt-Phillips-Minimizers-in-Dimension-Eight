import Std

/-! Section 5–6, algebra over any ordered field. The differential and
integral identities and the estimates used as inputs are not postulated
as axioms. Each lemma's type records exactly the required data. -/
namespace Cone.Collar
open Lean.Grind Std
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

-- The first two Taylor coefficients of P, after clearing denominators.
theorem volterraCoeffs (s ε C D A₀ A₁ B : R)
    (he : ε = s+1) (hA : A₀ = 2*ε*C)
    (hD : 3*(s+2)*D = A₁ + 4*ε*C^2 - B) :
    (s+1)*(4*C) = 2*A₀ ∧
    (s+2)*(6*D) = 2*(A₁ + 2*C*A₀ - B) := by
  subst ε
  subst A₀
  constructor <;> grind

-- The cancellation in K at the limiting coefficients. We clear the
-- factors 2 and 6 defining j, D and β.
theorem K_limit (j D β C K : R) (hj : 2*j=7) (hD : 6*D=11) (hb : 2*β=1)
    (hK : 2*K=12*(j-1)-6*D-j^2+4*C^2-2*β*((j-1)^2+(2*C)^2)) :
    4*K=1 := by
  grind

-- Algebraic PDE consequence. X denotes ρ div N, Y denotes ρ² div(D/ρ),
-- U denotes N·D and V denotes |D|².
theorem compatibility (X Y U V z s β ε : R)
    (h : 2*(X+z*Y+U+z*V) = -2*s*U-s*z*V)
    (hb : 2*β=s+2) (he : ε=s+1) :
    X+ε*U = z*(-Y-β*V) := by
  subst ε
  grind

-- Direct collar estimate from J=zK. This avoids differentiating D.
theorem positive (X U z K h ε A C M B κ : R)
    (hA : A=2*ε*C) (hz : 0<z) (hh : 0<h)
    (he : 0≤ε) (hk : 0<κ)
    (hX : h ≤ 8*(X+A)) (hU : 2*C-U ≤ M*h)
    (hsmall : 16*ε*M≤1) (hupper : z≤B*h) (hκ : 16*κ*B≤1)
    (hPDE : X+ε*U=z*K) : κ≤K := by
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left hU he
  have h2 := OrderedRing.mul_le_mul_of_nonneg_right hsmall (show 0≤h by grind)
  have h3 := OrderedRing.mul_le_mul_of_nonneg_left hupper (show 0≤κ by grind)
  have h4 := OrderedRing.mul_le_mul_of_nonneg_right hκ (show 0≤h by grind)
  have h5 : z*κ≤z*K := by grind
  apply Classical.byContradiction
  intro hn
  have h6 := OrderedRing.mul_pos hz (show 0<κ-K by grind)
  grind

-- Same signed-distance argument on the exterior.
theorem negative (X U h ε A C M : R)
    (hA : A=2*ε*C) (hh : h<0)
    (he : 0≤ε) (hX : 8*(X+A) ≤ h) (hU : U-2*C ≤ M*(-h))
    (hsmall : 16*ε*M≤1) : X+ε*U<0 := by
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left hU he
  have h2 := OrderedRing.mul_le_mul_of_nonneg_right hsmall (show 0≤-h by grind)
  grind

-- N·D estimate in the interior. Write z=Z*h, e*z=z'-c.
-- The four errors are obtained by the linear / quadratic Taylor bounds.
theorem dotLower (b c d e z Z h C M₁ M₂ M₃ M₄ : R)
    (hz : z=Z*h) (hp : 0<z) (hh : 0<h)
    (hZ : 1≤2*Z)
    (hb : -(b*d)≤M₁*h) (hc : (1-c)*e≤M₂*h)
    (h1 : 2*C*(z-h)≤M₃*h^2) (h2 : 2*C*h-e*z≤M₄*h^2)
    (hM : 0≤M₃+M₄) :
    2*C-(b*d+c*e) ≤ (M₁+M₂+2*(M₃+M₄))*h := by
  have hm := OrderedRing.mul_le_mul_of_nonneg_right hZ
    (show 0≤(M₃+M₄)*h^2 from OrderedRing.mul_nonneg hM
      (by have := OrderedRing.mul_pos hh hh; grind))
  have hz2 : h^2*Z=z*h := by rw [hz]; grind
  have hs : (M₃+M₄)*h^2≤2*(M₃+M₄)*h*z := by rw [hz]; grind
  have ha : 2*C-e≤2*(M₃+M₄)*h := by
    apply Classical.byContradiction
    intro hn
    have hv := OrderedRing.mul_pos hp (show 0<2*C-e-2*(M₃+M₄)*h by grind)
    grind
  grind

-- Section 5. The inverse Volterra formula splits into the constant
-- contribution and a single integrated remainder. I is the remainder
-- after multiplication by y^(-s), J is B₀ y²/(s+2).
theorem volterraBound (I J C y P A ε W M N : R)
    (he : 0<ε) (hA : A=2*ε*C) (hW : ε*W=A*y)
    (hP : P-1=2*W+2*I-2*J)
    (hI : -(M*y^2)≤I ∧ I≤M*y^2)
    (hJ : -(N*y^2)≤J ∧ J≤N*y^2) :
    -(2*(M+N)*y^2)≤P-1-4*C*y ∧ P-1-4*C*y≤2*(M+N)*y^2 := by
  have hc : ε*(W-2*C*y)=0 := by rw [hA] at hW; grind
  have hw : W=2*C*y := by
    rcases Classical.em (0<W-2*C*y) with h|h
    · have := OrderedRing.mul_pos he h; grind
    · rcases Classical.em (0<2*C*y-W) with a|a
      · have := OrderedRing.mul_pos he a; grind
      · grind
  grind

-- Passing from P=z'² to the linear approximation of z'.
theorem sqrtBound (M y C v : R) (hv : 0≤v) (hc : 1≤2*(1+2*C*y))
    (h : -(M*y^2)≤v^2-1-4*C*y ∧ v^2-1-4*C*y≤M*y^2) :
    -(2*(M+4*C^2)*y^2)≤v-1-2*C*y ∧
    v-1-2*C*y≤2*(M+4*C^2)*y^2 := by
  have hs : 0≤(C*y)^2 := by
    rcases Classical.em (0≤C*y) with a|a
    · have := OrderedRing.mul_nonneg a a; grind
    · have h1 : 0≤-(C*y) := by grind
      have := OrderedRing.mul_nonneg h1 h1; grind
  rcases Classical.em (0≤v-1-2*C*y) with a|a
  · have := OrderedRing.mul_le_mul_of_nonneg_right
      (show 1≤2*(v+1+2*C*y) by grind) a
    grind
  · have := OrderedRing.mul_le_mul_of_nonneg_right
      (show 1≤2*(v+1+2*C*y) by grind) (show 0≤1+2*C*y-v by grind)
    grind

end Cone.Collar
