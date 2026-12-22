import Std
namespace Cone
open Lean.Grind Std
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

-- b = β, l = 1/m, p = v^(γ/2) on v>0 and zero otherwise,
-- t = v/ρ.  G,H are radial and angular gradient components.
-- A = ρ div N, B = ρ² div (D/ρ).
structure Frame (R : Type) where
  n : R
  c : R
  d : R
  e : R
  A : R
  B : R

namespace Frame
variable (F : Frame R)
def K (b : R) := -F.B - b*(F.d^2+F.e^2)
def J (b m : R) := F.A + b*m*(F.n*F.d+F.c*F.e)

theorem graph (b m s z : R) (hs : 2*b=s+2) (hm : b*m=s+1)
    (pde : F.A+z*F.B+(F.n*F.d+F.c*F.e)+z*(F.d^2+F.e^2) =
      -s*(F.n*F.d+F.c*F.e) - (b-1)*z*(F.d^2+F.e^2)) :
    F.J b m = z*F.K b := by
  unfold J K
  rw [hm]
  grind

def remn (b m l t p : R) := b*F.K b*t^2 - 2*l*F.J b m*(t*p)
def sq (b t p G H T : R) :=
  (G-p*F.n-b*t*F.d)^2+(H-p*F.c-b*t*F.e)^2+T

def flux (b l t p G H : R) :=
  2*p*(G*F.n+H*F.c)+2*b*t*(G*F.d+H*F.e)+2*l*t*p*F.A+b*t^2*F.B

theorem square (b m l t p G H T : R) (unit : F.n^2+F.c^2=1) (inv : l*m=1) :
    G^2+H^2+T+p^2 =
    F.sq b t p G H T + F.flux b l t p G H + F.remn b m l t p := by
  unfold sq flux remn J K
  have hu := congrArg (fun x => p^2*x) unit
  have hi := congrArg (fun x => 2*b*t*p*(F.n*F.d+F.c*F.e)*x) inv
  dsimp at hu hi
  grind

theorem gap (b m l t p u q : R)
    (hb : 0 < b) (hl : 0 < l) (inv : l*m=1)
    (hk : 0 < F.K b) (ht : 0 ≤ t) (hp : 0 ≤ p)
    (phase : (u=0 ∧ F.J b m ≤ 0) ∨
     (0 < u ∧ 0 < q ∧ F.J b m*q = b*u*F.K b ∧
       t*p-u*q ≤ m*q*(t-u))) :
    b*F.K b*(t-u)^2 ≤ F.remn b m l t p - F.remn b m l u q := by
  unfold remn
  rcases phase with ⟨hz,hj⟩ | ⟨hu,hq,hj,hs⟩
  · subst u
    have aux : 0 ≤ 2*l*(-F.J b m)*(t*p) :=
      OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (by grind) (by grind))
        (OrderedRing.mul_nonneg ht hp)
    grind
  · have hjp : 0 < F.J b m := by
      have : 0 < b*u*F.K b := OrderedRing.mul_pos (OrderedRing.mul_pos hb hu) hk
      apply Classical.byContradiction
      intro h
      have := OrderedRing.mul_nonneg (show 0 ≤ -F.J b m by grind) (show 0 ≤ q by grind)
      grind
    have aux : 0 ≤ 2*l*F.J b m*(m*q*(t-u)-(t*p-u*q)) :=
      OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (by grind) (by grind)) (by grind)
    have eq : 2*l*F.J b m*(m*q*(t-u)) = 2*b*u*F.K b*(t-u) := by
      calc
        _ = 2*(l*m)*(F.J b m*q)*(t-u) := by grind
        _ = _ := by rw [inv,hj]; grind
    grind
-- Data at a point in an orthonormal frame, allowing arbitrary transverse gradients.
structure Sample (R : Type) where
  t : R
  p : R
  G : R
  H : R
  T : R

def energy (v : Sample R) := v.G^2+v.H^2+v.T+v.p^2
def divZ (b l : R) (v : Sample R) := F.flux b l v.t v.p v.G v.H

structure Conditions (b m kap : R) (u v : Sample R) : Prop where
  unit : F.n^2+F.c^2=1
  lower : kap ≤ F.K b
  radial : u.G = u.p*F.n+b*u.t*F.d
  angular : u.H = u.p*F.c+b*u.t*F.e
  symm : u.T = 0
  nonneg : 0 ≤ v.t
  power : 0 ≤ v.p
  transverse : 0 ≤ v.T
  phase : (u.t=0 ∧ F.J b m ≤ 0) ∨
     (0 < u.t ∧ 0 < u.p ∧ F.J b m*u.p = b*u.t*F.K b ∧
       v.t*v.p-u.t*u.p ≤ m*u.p*(v.t-u.t))

theorem nonnegSq (x : R) : 0 ≤ x^2 := by
  by_cases h : 0 ≤ x
  · have := OrderedRing.mul_nonneg h h
    grind
  · have hn : 0 ≤ -x := by grind
    have := OrderedRing.mul_nonneg hn hn
    grind

theorem localGap (b m l kap : R) (u v : Sample R) (hb : 0 < b)
    (hl : 0 < l) (inv : l*m=1) (hk : 0 < kap) (data : F.Conditions b m kap u v) :
    b*kap*(v.t-u.t)^2 + (F.divZ b l v - F.divZ b l u) ≤ energy v - energy u := by
  have low := data.lower
  have gap1 := F.gap b m l v.t v.p u.t u.p hb hl inv (by grind) data.nonneg data.power data.phase
  have h1 := F.square b m l v.t v.p v.G v.H v.T data.unit inv
  have h2 := F.square b m l u.t u.p u.G u.H u.T data.unit inv
  have z : F.sq b u.t u.p u.G u.H u.T = 0 := by
    unfold sq
    rw [data.radial, data.angular, data.symm]
    grind
  have pos : 0 ≤ F.sq b v.t v.p v.G v.H v.T := by
    unfold sq
    have := nonnegSq (v.G-v.p*F.n-b*v.t*F.d)
    have := nonnegSq (v.H-v.p*F.c-b*v.t*F.e)
    have := data.transverse
    grind
  have aux := OrderedRing.mul_nonneg
    (OrderedRing.mul_nonneg (show 0 ≤ b by grind) (show 0 ≤ F.K b-kap by grind))
    (nonnegSq (v.t-u.t))
  unfold divZ energy
  grind

-- X can be a full-measure subset. The analytic input is monotonicity and
-- additivity for the specific integrable densities and cancellation of flux.
theorem integralGap {X : Type} (fields : X → Frame R) (u v : X → Sample R)
    (b m l kap : R) (hb : 0 < b) (hl : 0 < l) (inv : l*m=1) (hk : 0 < kap)
    (data : ∀ x, (fields x).Conditions b m kap (u x) (v x))
    (I : (X → R) → R) (ok : (X → R) → Prop)
    (order : ∀ f g, ok f → ok g → (∀ x, f x ≤ g x) → I f ≤ I g)
    (linear : ∀ f g a, ok f → ok g →
       ok (fun x => a*f x-g x) ∧ I (fun x => a*f x-g x) = a*I f-I g)
    (eu : ok (fun x => energy (u x))) (ev : ok (fun x => energy (v x)))
    (hd : ok (fun x => ((v x).t-(u x).t)^2))
    (hf : ok (fun x => (fields x).divZ b l (u x)-(fields x).divZ b l (v x)))
    (cancel : I (fun x => (fields x).divZ b l (u x)-(fields x).divZ b l (v x)) = 0) :
    b*kap*I (fun x => ((v x).t-(u x).t)^2) ≤
      I (fun x => energy (v x)) - I (fun x => energy (u x)) := by
  obtain ⟨ol,el⟩ := linear _ _ (b*kap) hd hf
  obtain ⟨orr,er⟩ := linear _ _ 1 ev eu
  have cmp := order _ _ ol orr (by
    intro x
    have h := (fields x).localGap b m l kap (u x) (v x) hb hl inv hk (data x)
    grind)
  rw [el,er,cancel] at cmp
  grind
end Frame
end Cone
#print axioms Cone.Frame.graph
#print axioms Cone.Frame.square
#print axioms Cone.Frame.gap
#print axioms Cone.Frame.integralGap
