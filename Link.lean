import Estimate
import Lift
import Volterra
open MeasureTheory Filter Set Real Topology
open scoped RealInnerProductSpace
noncomputable section
namespace Cone.Rational
open Cal Vertex

def Jerr (k : ℝ) := 2*k*k+8*k*(6*k*k)+2*k
def Hbound (k P : ℝ) := 2*(Jerr k + P^2)
def Mbound (k D P : ℝ) := P+Hbound k P*D+7*D

/-- Data in the inverse coordinate on the collar. Outside the collar the
same one-sided estimate follows from v ≥ 0 once k is enlarged. -/
def Inverse (b P t k z v : ℝ) : Prop :=
  1 ≤ Jerr k*z^2 ∨
  (z ≤ 1 ∧ |7+(2*b-2)/2| ≤ k ∧ |-(P*t)/2| ≤ k ∧
   ∃ F Q A V : ℝ → ℝ, F z = v^2 ∧
   (∀ y ∈ Ioc 0 z, HasDerivAt F (Q y) y ∧
     Q y+(2*b-2)/y*(F y-1)=2*A y*V y-2*(7+(2*b-2)/2)*y) ∧
   Tendsto (fun y => y^(2*b-2)*(F y-1)) (𝓝[>] 0) (𝓝 0) ∧
   (∀ y ∈ Ioo 0 z, |A y-2*((2*b-2)+1)*(-(P*t)/2)| ≤ k*y) ∧
   (∀ y ∈ Ioo 0 z, 0 ≤ V y ∧ V y ≤ k ∧ V y^2=F y))

theorem speed {b P t k z v : ℝ} (hb : 1/2 < b) (hu : b ≤ 3/5) (hp : 0 ≤ P)
    (ht : 0 ≤ t) (ht' : t^2 ≤ 1) (hk : 1 ≤ k) (hz : 0 < z) (hv : 0 ≤ v)
    (data : Inverse b P t k z v) : 1-P*t*z-Hbound k P*z^2 ≤ v := by
  have k0 : 0 ≤ k := by linarith
  have je : 0 ≤ Jerr k := by unfold Jerr; positivity
  have l : 1-2*P*t*z-Jerr k*z^2 ≤ v^2 := by
    rcases data with bulk|⟨small,B,C,F,Q,A,V,endpt,ode,lim,coef,spd⟩
    · linarith [mul_nonneg (mul_nonneg hp ht) hz.le,sq_nonneg v]
    have a := Volterra.jet (s:=2*b-2) hz small (by linarith) (by linarith) hk B C ode lim coef spd
    rw [endpt] at a
    unfold Jerr
    linarith only [(abs_le.mp a).1]
  unfold Hbound
  linarith only [jet_global hz hv hp ht je l,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht' (sq_nonneg P)) (sq_nonneg z)]

/-- Polar differential data before establishing any calibration inequalities. -/
structure Link (input : ℝ → ℝ → ℝ → Prop) (b m a P D r x n A C u : ℝ) (N B g : E8) : Prop where
  radius : 0 < r
  range : x^2 ≤ 1
  positive : 0 < n
  denom : n^2 = R a x
  unit : ‖N‖=1
  divN : r*A = 7*((7/4)*(x-a)/n)-8*x/n-2*(1-x^2)*((49/16)*(x-a)-x)/n^3
  inside : a < x → ∃ z v s t : ℝ, 0 < u ∧ 0 < z ∧ 0 ≤ v ∧ 0 ≤ s ∧ 0 ≤ t ∧
    s^2=1-x^2 ∧ t^2=1-a^2 ∧ x-a ≤ D*z ∧ z ≤ D*(x-a) ∧
    z*r=b*u^(2-m) ∧ g = W (m-1) u • (N + (z*r) • B) ∧
    2*(r*A+z*(r^2*C)+r*⟪N,B⟫+z*(r^2*‖B‖^2)) =
       -2*(2*b-2)*(r*⟪N,B⟫)-(2*b-2)*z*(r^2*‖B‖^2) ∧
    n*(r*⟪N,B⟫)=(7/4)*(x-a)+(s*v-n)/z ∧ input z v t
  outside : x ≤ a →
    let V := P/(1-P*(x-a))
    u = 0 ∧ g = 0 ∧ n*(r*⟪N,B⟫)=(7/4)*(x-a)*(-5/2)-(1-x^2)*V ∧
    r^2*C = -15+8*x*V-2*(1-x^2)*V^2 ∧
    r^2*‖B‖^2 = 25/4+(1-x^2)*V^2

theorem toPolar {b m a P k D r x n A C u : ℝ} {N B g : E8}
    (p : Params b m a P (Mbound k D P) (1/(96*D))) (hk : 1 ≤ k) (hd : 1 ≤ D)
    {input : ℝ → ℝ → ℝ → Prop} (supply : ∀ z v t, input z v t → Inverse b P t k z v)
    (h : Link input b m a P D r x n A C u N B g) :
    Polar b m a P (Mbound k D P) (1/(96*D)) r x n A C u N B g := by
  refine ⟨h.radius,h.range,h.positive,h.denom,h.unit,h.divN,?_,h.outside⟩
  intro y
  obtain ⟨z,v,s,t,hu,hz,hv,hs,ht,es,et,low,high,scale,grad,eq,dot,inv⟩ := h.inside y
  have hb : 1/2 < b := by linarith [p.relation,mul_pos p.bpos p.mpos]
  have jet := speed hb p.bmax p.nonneg ht (by linarith [sq_nonneg a]) hk hz hv (supply z v t inv)
  have k0 : 0 ≤ k := by linarith
  have H : 0 ≤ Hbound k P := by unfold Hbound Jerr; positivity
  refine ⟨z,hu,hz,?_,grad,eq,?_,?_⟩
  · rw [scale,W,if_pos hu,mul_assoc,← Real.rpow_add hu,show 2-m+(m-1)=1 by ring,Real.rpow_one]
  · rw [dot]
    exact dot_bound p.smallAngle y hs ht es et h.positive h.denom p.nonneg H hz low high jet
  · have n3 := (norm_bounds p.smallAngle h.range h.positive h.denom).2
    have d0 : 0 < D := by linarith
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [mul_le_mul_of_nonneg_right n3 hz.le]
end Cone.Rational
#print axioms Cone.Rational.speed
#print axioms Cone.Rational.toPolar
