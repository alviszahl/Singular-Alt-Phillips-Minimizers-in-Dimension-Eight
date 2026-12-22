import Std

/- Section 6, scalar sign lemmas over any ordered field. Derivatives of
   the trigonometric parametrization and analytic estimates enter explicitly. -/
namespace Cone.Fields
open Lean.Grind Std
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

-- T = tan(2h), u = 1/sqrt(1+ℓ²T²), p = 1+ℓ²T².
theorem divergence (T u p ℓ : R) (hl : 4*ℓ = 7)
    (hp : p = 1 + ℓ^2*T^2) (hu : p*u^2 = 1) :
    64 * (7*(ℓ*T*u) - 2*ℓ^2*T*(1+T^2)*u^3 - 6*T*u)
      = T*(8+833*T^2)*u^3 := by
  have h : u = (1+ℓ^2*T^2)*u^3 := by
    have : p*u^2*u = 1*u := by rw [hu]
    grind
  calc
    _ = 64 * ((7*ℓ-6)*T*((1+ℓ^2*T^2)*u^3) -
         2*ℓ^2*T*(1+T^2)*u^3) := by rw [← h]; grind
    _ = _ := by grind

theorem divergenceSign (T u V : R) (hu : 0 < u)
    (h : 64*V = T*(8+833*T^2)*u^3) :
    (0 < T → 0 < V) ∧ (T < 0 → V < 0) := by
  have : 0 ≤ T*T := by
    by_cases ht : 0 ≤ T
    · exact OrderedRing.mul_nonneg ht ht
    · exact OrderedRing.mul_nonneg_of_nonpos_of_nonpos (by grind) (by grind)
  have hp : 0 < 8+833*T^2 := by grind
  have hu3 : 0 < u^3 := by
    have := OrderedRing.mul_pos (OrderedRing.mul_pos hu hu) hu
    grind
  have hq := OrderedRing.mul_pos hp hu3
  constructor
  · intro ht
    have := OrderedRing.mul_pos ht hq
    grind
  · intro ht
    have := OrderedRing.mul_pos (show 0 < -T by grind) hq
    grind

theorem positiveBulk (V ε M P z Z K κ : R) (hm : -M ≤ P)
    (he : 0 ≤ ε) (hk : 0 < κ) (hz : 0 < z) (hb : z ≤ Z)
    (hv : ε*M + Z*κ ≤ V) (hj : V + ε*P = z*K) : κ ≤ K := by
  have : 0 ≤ ε*(P+M) := OrderedRing.mul_nonneg he (by grind)
  have := OrderedRing.mul_nonneg (show 0 ≤ Z-z by grind) (show 0 ≤ κ by grind)
  by_cases hk' : κ ≤ K
  · exact hk'
  have := OrderedRing.mul_pos hz (show 0 < κ-K by grind)
  grind

theorem negativeBulk (V ε M P : R) (hm : P ≤ M)
    (he : 0 ≤ ε) (hv : V + ε*M ≤ 0) : V + ε*P ≤ 0 := by
  have : 0 ≤ ε*(M-P) := OrderedRing.mul_nonneg he (by grind)
  grind

theorem zeroTrace (ε C A d : R) (ha : A = 2*ε*C) :
    7*0 + 0 - A*1 + ε*(0*d + 1*(2*C)) = 0 := by grind

-- Input secant estimates can be obtained from the mean value theorem.
theorem negativeCollar (ε h V W V₀ W₀ M : R) (hh : h < 0)
    (he : 0 ≤ ε) (hsmall : 8*ε*M < 1)
    (hv : 8*(V-V₀) ≤ h) (hw : W-W₀ ≤ -h*M)
    (h0 : V₀ + ε*W₀ = 0) : V + ε*W < 0 := by
  have : 0 ≤ ε*(-h*M-(W-W₀)) := OrderedRing.mul_nonneg he (by grind)
  have := OrderedRing.mul_pos (show 0 < -h by grind) (show 0 < 1-8*ε*M by grind)
  grind

theorem exteriorK (β d A e ep : R) (hd : β*d = -3) :
    -6*d-ep+A*e-β*(d^2+e^2) = -3*d-ep+A*e-β*e^2 := by
  have : β*d*d = -3*d := by rw [hd]
  grind

-- t=1+h/δ, q=1/δ. For C ≤ 0 put P = −2C.
theorem negativeCutoff (P t q A β : R) (hp : 0 ≤ P)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hq : 1+P ≤ 2*q)
    (ha : A ≤ 1) (hb : β ≤ 1) :
    0 ≤ 2*P*q*t + A*(-P*t^2)-β*(-P*t^2)^2 := by
  have hx := OrderedRing.mul_nonneg hp ht
  have hy := OrderedRing.mul_nonneg hx ht
  have := OrderedRing.mul_nonneg hp (show 0 ≤ 1-t by grind)
  have := OrderedRing.mul_nonneg hx (show 0 ≤ 1-t by grind)
  have := OrderedRing.mul_nonneg hy (show 0 ≤ 1-A by grind)
  have := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hy hy) (show 0 ≤ 1-β by grind)
  have := OrderedRing.mul_nonneg hx (show 0 ≤ 2*q-(1+P) by grind)
  have := OrderedRing.mul_nonneg hy (show 0 ≤ P-P*t*t by grind)
  have := OrderedRing.mul_nonneg hp (show 0 ≤ P*t-P*t*t by grind)
  grind

-- For C ≥ 0 put P=2C, small compared with the fixed cutoff length.
theorem positiveCutoff (P t q A β : R) (hp : 0 ≤ P) (hp' : P ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hq : 2*P*q ≤ 1)
    (ha : -1 ≤ A) (hb : β ≤ 1) :
    -3 ≤ -2*P*q*t + A*(P*t^2)-β*(P*t^2)^2 := by
  have hx := OrderedRing.mul_nonneg hp ht
  have hy := OrderedRing.mul_nonneg hx ht
  have := OrderedRing.mul_nonneg hp (show 0 ≤ 1-t by grind)
  have := OrderedRing.mul_nonneg hx (show 0 ≤ 1-t by grind)
  have := OrderedRing.mul_nonneg hy (show 0 ≤ 1+A by grind)
  have := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hy hy) (show 0 ≤ 1-β by grind)
  have := OrderedRing.mul_nonneg ht (show 0 ≤ 1-2*P*q by grind)
  have := OrderedRing.mul_nonneg hy (show 0 ≤ 1-P*t*t by grind)
  grind

theorem exteriorLower (β d A e ep : R) (hd : β*d = -3)
    (hb : 0 < β) (hb' : β ≤ 1) (ht : -3 ≤ -ep+A*e-β*e^2) :
    6 ≤ -6*d-ep+A*e-β*(d^2+e^2) := by
  rw [exteriorK β d A e ep hd]
  by_cases hx : d ≤ -3
  · grind
  have := OrderedRing.mul_pos hb (show 0 < d+3 by grind)
  grind

#print axioms divergence
#print axioms divergenceSign
#print axioms positiveBulk
#print axioms negativeBulk
#print axioms zeroTrace
#print axioms negativeCollar
#print axioms exteriorK
#print axioms negativeCutoff
#print axioms positiveCutoff
#print axioms exteriorLower
end Cone.Fields
