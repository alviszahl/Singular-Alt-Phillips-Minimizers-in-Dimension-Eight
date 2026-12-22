import Rational
open MeasureTheory Filter Set
open scoped RealInnerProductSpace
noncomputable section
namespace Cone.Rational
open Cal Vertex
/-- Constants uniform over each angular link. -/
structure Params (b m a P M κ : ℝ) : Prop where
  bpos : 0 < b
  bmax : b ≤ 3/5
  mpos : 0 < m
  mmax : m ≤ 1
  relation : b*m = 2*b-1
  smallAngle : a^2 ≤ 1/100
  side : a ≤ 0
  nonneg : 0 ≤ P
  balance : 6*a+b*m*P*(1-a^2)=0
  smallOut : b*m*(5+P*(2+P)) ≤ 1/32
  smallIn : b*m*M ≤ 1/32
  kpos : 0 < κ
  kmax : κ ≤ 1

/-- Pointwise polar formulas, with x = cos(2θ), r = radius, A = div N,
C = div B. The positive-side PDE uses w=ρz and ∇w=N+ρz B.
Neither an energy inequality nor signs for the two divergences are inputs. -/
structure Polar (b m a P M κ r x n A C u : ℝ) (N B g : E8) : Prop where
  radius : 0 < r
  range : x^2 ≤ 1
  positive : 0 < n
  denom : n^2 = R a x
  unit : ‖N‖=1
  divN : r*A = 7*((7/4)*(x-a)/n)-8*x/n-
    2*(1-x^2)*((49/16)*(x-a)-x)/n^3
  inside : a < x → ∃ z : ℝ, 0 < u ∧ 0 < z ∧ z*r*W (m-1) u=b*u ∧
    g = W (m-1) u • (N + (z*r) • B) ∧
    2*(r*A+z*(r^2*C)+r*⟪N,B⟫+z*(r^2*‖B‖^2)) =
       -2*(2*b-2)*(r*⟪N,B⟫)-(2*b-2)*z*(r^2*‖B‖^2) ∧
    -M*(x-a) ≤ n*(r*⟪N,B⟫)+P*(1-a^2) ∧ n*z*κ ≤ (x-a)/32
  outside : x ≤ a →
    let V := P/(1-P*(x-a))
    u = 0 ∧ g = 0 ∧ n*(r*⟪N,B⟫)=(7/4)*(x-a)*(-5/2)-(1-x^2)*V ∧
    r^2*C = -15+8*x*V-2*(1-x^2)*V^2 ∧
    r^2*‖B‖^2 = 25/4+(1-x^2)*V^2

theorem calibrate {b m a P M κ r x n A C u : ℝ} {N B g : E8}
    (p : Params b m a P M κ) (t : Polar b m a P M κ r x n A C u N B g) :
    Calibrates b m (κ/r^2) A C u N B g := by
  have hr := t.radius
  have hn := t.positive
  have hX : n*(r*A)=(x-a)*G a x-6*a := by
    rw [t.divN]; exact divergence hn t.denom
  have he := (mul_pos p.bpos p.mpos).le
  have rel : n*(r*Cal.J b m A N B) = (x-a)*G a x-6*a + b*m*(n*(r*⟪N,B⟫)) := by
    unfold Cal.J
    linarith only [hX]
  rcases lt_or_ge a x with h|h
  · obtain ⟨z,hu,hz,scale,grad,pde,bd,upper⟩ := t.inside h
    have eq : r*Cal.J b m A N B=z*(r^2*Cal.K b C B) := by
      unfold Cal.J Cal.K
      rw [p.relation]
      linarith only [pde]
    have low : κ ≤ r^2*Cal.K b C B := by
      have l := mul_le_mul_of_nonneg_left (lower (x:=x) p.smallAngle).2 (sub_nonneg.mpr h.le)
      apply (mul_le_mul_iff_right₀ (mul_pos hn hz)).mp
      rw [eq] at rel
      linarith only [l,upper,rel,p.balance,mul_le_mul_of_nonneg_left bd he,
        mul_le_mul_of_nonneg_right p.smallIn (sub_nonneg.mpr h.le)]
    refine ⟨t.unit,(div_le_iff₀' (sq_pos_of_pos hr)).mpr low,?_,Or.inr ⟨hu,?_⟩⟩
    · rw [grad,smul_add,smul_smul,mul_comm (W _ _),scale]; rfl
    · have g1 : Cal.J b m A N B = z*r*Cal.K b C B := by
        apply mul_left_cancel₀ hr.ne'
        rw [eq]; ring
      rw [g1,← scale]; ring
  · obtain ⟨zu,zg,dot,dc,nB⟩ := t.outside h
    obtain ⟨out,low⟩ := exterior p.smallAngle t.range h p.side p.nonneg p.balance he
      p.smallOut p.bmax
    rw [dot] at rel
    refine ⟨t.unit,?_,?_,Or.inl ⟨zu,?_⟩⟩
    · apply (div_le_iff₀' (sq_pos_of_pos hr)).mpr
      unfold Cal.K
      linarith only [low,p.kmax,dc,congrArg (fun y => b*y) nB]
    · simp [zu,zg,Y,W]
    · have neg : n*(r*Cal.J b m A N B) ≤ 0 := rel.trans_le out
      exact nonpos_of_mul_nonpos_right (nonpos_of_mul_nonpos_right neg hn) hr
end Cone.Rational
#print axioms Cone.Rational.calibrate
