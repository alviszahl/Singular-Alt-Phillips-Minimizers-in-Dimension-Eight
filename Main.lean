import Comparison
import Collar
import Fields
import Profile
namespace Cone
open Lean.Grind Std
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

def dot (F : Frame R) := F.n*F.d+F.c*F.e

-- All variables are pointwise, on the full-measure regular set.
def Inside (F : Frame R) (eps z kap : R) : Prop :=
  (∃ h A C M B : R, A=2*eps*C ∧ 0<h ∧ h ≤ 8*(F.A+A) ∧
    2*C-dot F ≤ M*h ∧ 16*eps*M≤1 ∧ z≤B*h ∧ 16*kap*B≤1) ∨
  (∃ M Z : R, -M ≤ dot F ∧ z ≤ Z ∧ eps*M+Z*kap ≤ F.A)

def Outside (F : Frame R) (eps : R) : Prop :=
  (∃ h A C M : R, A=2*eps*C ∧ h<0 ∧ 8*(F.A+A) ≤ h ∧
    dot F-2*C ≤ M*(-h) ∧ 16*eps*M≤1) ∨
  (∃ M : R, dot F ≤ M ∧ F.A+eps*M ≤ 0)

structure Input (F : Frame R) (b m kap : R) (u v : Frame.Sample R) : Prop where
  unit : F.n^2+F.c^2=1
  vt : 0 ≤ v.t
  vp : 0 ≤ v.p
  transverse : 0 ≤ v.T
  phases :
    (∃ z : R, 0 < z ∧ 0 < u.t ∧ 0 < u.p ∧ z*u.p=b*u.t ∧
      u.G=u.p*(F.n+z*F.d) ∧ u.H=u.p*(F.c+z*F.e) ∧ u.T=0 ∧
      v.t*v.p-u.t*u.p ≤ m*u.p*(v.t-u.t) ∧
      2*(F.A+z*F.B+dot F+z*(F.d^2+F.e^2)) =
        -2*(2*b-2)*dot F-(2*b-2)*z*(F.d^2+F.e^2) ∧ Inside F (b*m) z kap) ∨
    (u.t=0 ∧ u.p=0 ∧ u.G=0 ∧ u.H=0 ∧ u.T=0 ∧ Outside F (b*m) ∧
      b*F.d= -3 ∧ ∃ A ep : R, F.B=6*F.d+ep-A*F.e ∧ -3 ≤ -ep+A*F.e-b*F.e^2)

theorem assemble {b m kap : R} (hb : 0<b) (hb1 : b≤1) (hm : 0<m)
    (rel : b*m=2*b-1) (hk : 0<kap) (hs : kap≤6)
    {F : Frame R} {u v : Frame.Sample R} (H : Input F b m kap u v) :
    F.Conditions b m kap u v := by
  have he : 0 ≤ b*m := by have := OrderedRing.mul_pos hb hm; grind
  rcases H.phases with ⟨z,hz,hu,hp,scale,hr,ha,ht,conc,pde,side⟩ |
    ⟨ht,hp,hg,hh,hT,side,hd,A,ep,hB,hk0⟩
  · have graph : F.A+b*m*dot F=z*F.K b :=
      Collar.compatibility _ _ _ _ _ _ _ _ pde (by grind) (by grind)
    have low : kap ≤ F.K b := by
      rcases side with ⟨h,A,C,M,B,h0,h1,h2,h3,h4,h5,h6⟩ | ⟨M,Z,h0,h1,h2⟩
      · exact Collar.positive _ _ _ _ _ _ _ _ _ _ _ h0 hz h1 he hk h2 h3 h4 h5 h6 graph
      · exact Fields.positiveBulk _ _ _ _ _ _ _ _ h0 he hk hz h1 h2 graph
    refine ⟨H.unit,low,?_,?_,ht,H.vt,H.vp,H.transverse,Or.inr ⟨hu,hp,?_,conc⟩⟩
    · rw [hr]; grind
    · rw [ha]; grind
    · change (F.A+b*m*dot F)*u.p=_
      rw [graph]
      grind
  · have sign : F.J b m ≤ 0 := by
      change F.A+b*m*dot F ≤ 0
      rcases side with ⟨h,A0,C,M,h0,h1,h2,h3,h4⟩ | ⟨M,h0,h1⟩
      · have := Collar.negative _ _ _ _ _ _ _ h0 h1 he h2 h3 h4
        grind
      · exact Fields.negativeBulk _ _ _ _ h0 he h1
    have low := Fields.exteriorLower _ _ _ _ _ hd hb hb1 hk0
    refine ⟨H.unit,?_,?_,?_,hT,H.vt,H.vp,H.transverse,Or.inl ⟨ht,sign⟩⟩
    · unfold Frame.K
      rw [hB]
      grind
    · rw [ht,hp,hg]; grind
    · rw [ht,hp,hh]; grind
structure Integration {X : Type} (F : X → Frame R) (u v : X → Frame.Sample R)
    (b l : R) (I : (X → R) → R) (ok : (X → R) → Prop) : Prop where
  order : ∀ f g, ok f → ok g → (∀ x, f x ≤ g x) → I f ≤ I g
  linear : ∀ f g a, ok f → ok g →
       ok (fun x => a*f x-g x) ∧ I (fun x => a*f x-g x) = a*I f-I g
  eu : ok (fun x => Frame.energy (u x))
  ev : ok (fun x => Frame.energy (v x))
  hd : ok (fun x => ((v x).t-(u x).t)^2)
  hf : ok (fun x => (F x).divZ b l (u x)-(F x).divZ b l (v x))
  cancel : I (fun x => (F x).divZ b l (u x)-(F x).divZ b l (v x)) = 0
  zero : ok (fun _ => 0) ∧ I (fun _ => 0)=0
  definite : I (fun x => ((v x).t-(u x).t)^2) = 0 → ∀ x, (v x).t=(u x).t

-- The domain X may omit null sets separately for each competitor.
-- For uniqueness use an essential support convention, or include the
-- Lebesgue points only, so that definite is valid.
theorem comparison {X : Type} {b m l kap : R} (hb : 0<b) (hb1 : b≤1)
    (hm : 0<m) (hl : 0<l) (inv : l*m=1)
    (rel : b*m=2*b-1) (hk : 0<kap) (hs : kap≤6)
    {F : X → Frame R} {u v : X → Frame.Sample R}
    (data : ∀ x, Input (F x) b m kap (u x) (v x))
    {I : (X → R) → R} {ok : (X → R) → Prop}
    (ig : Integration F u v b l I ok) :
    b*kap*I (fun x => ((v x).t-(u x).t)^2) ≤
      I (fun x => Frame.energy (v x)) - I (fun x => Frame.energy (u x)) ∧
    I (fun x => Frame.energy (u x)) ≤ I (fun x => Frame.energy (v x)) ∧
    (I (fun x => Frame.energy (v x)) ≤ I (fun x => Frame.energy (u x)) →
       ∀ x, (v x).t=(u x).t) := by
  have g := Frame.integralGap F u v b m l kap hb hl inv hk
    (fun x => assemble hb hb1 hm rel hk hs (data x)) I ok ig.order ig.linear
    ig.eu ig.ev ig.hd ig.hf ig.cancel
  have n := ig.order _ _ ig.zero.1 ig.hd (fun x => Frame.nonnegSq _)
  rw [ig.zero.2] at n
  have p := OrderedRing.mul_pos hb hk
  have a := OrderedRing.mul_nonneg (show 0≤b*kap by grind) n
  refine ⟨g, by grind, ?_⟩
  intro hyp
  apply ig.definite
  apply Classical.byContradiction
  intro ne
  have := OrderedRing.mul_pos p
    (show 0 < I (fun x => ((v x).t-(u x).t)^2) by grind)
  grind

-- Pass from a comparison on each deformation to stability using an
-- explicit second-order approximation and the Fatou lower bound.
theorem stability (c Q L : R) (hc : 0<c) (hL : 0≤L)
    (diff mass : R → R)
    (gap : ∀ t, 0<t → c*mass t ≤ diff t)
    (approx : ∀ δ : R, 0<δ → ∃ t : R, 0<t ∧
      2*diff t ≤ (Q+δ)*t^2 ∧ (L-δ)*t^2 ≤ mass t) :
    2*c*L ≤ Q ∧ 0 ≤ Q := by
  have pos := OrderedRing.mul_nonneg (show 0≤c by grind) hL
  have bound : 2*c*L ≤ Q := by
    apply Classical.byContradiction
    intro h
    let d := (2*c*L-Q)*(2+4*c)⁻¹
    have hi : (2+4*c)*(2+4*c)⁻¹ = 1 := by grind
    have eq : (2+4*c)*d=2*c*L-Q := by
      unfold d
      grind
    have hd : 0<d := by
      apply Classical.byContradiction
      intro hn
      have := OrderedRing.mul_nonneg (show 0≤2+4*c by grind) (show 0≤ -d by grind)
      grind
    obtain ⟨t,ht,hu,hl⟩ := approx d hd
    have := gap t ht
    have := OrderedRing.mul_le_mul_of_nonneg_left hl (show 0≤c by grind)
    have ht2 : 0<t^2 := by have := OrderedRing.mul_pos ht ht; grind
    have := OrderedRing.mul_pos (show 0<2*c*(L-d)-(Q+d) by grind) ht2
    grind
  grind
-- Scalar consequence of the sharp barrier at a fixed h:
-- z ≤ h + error and z ≥ h+C h²−M h³.
theorem coefficientUpper (h z C M δ err : R) (hh : 0 < h)
    (lower : h+C*h^2-M*h^3 ≤ z) (upper : z ≤ h+err)
    (small : 2*M*h ≤ δ) (close : 2*err ≤ δ*h^2) : C ≤ δ := by
  have hp : 0 < h^2 := by have := OrderedRing.mul_pos hh hh; grind
  have := OrderedRing.mul_le_mul_of_nonneg_right small (show 0≤h^2 by grind)
  apply Classical.byContradiction
  intro hn
  have := OrderedRing.mul_pos (show 0<C-δ by grind) hp
  grind

-- An abstract angular family parametrized by angle, with arbitrary
-- competitor index W. No restriction to radial competitors.
theorem selectedComparison {X W : Type} (complete : Profile.Complete R)
    {left right mid eps c B b m l kap : R} {E a M : R → R}
    (lr : left < right) (he : 0 < eps) (hc : 0 < c)
    (cont : Profile.SignContinuous E left right)
    (bound : ∀ x, left ≤ x → x ≤ right →
      -B ≤ E x+2*a x*M x ∧ E x+2*a x*M x ≤ B)
    (mass : ∀ x, left ≤ x → x ≤ right → c ≤ eps*M x)
    (slope : ∀ x, left ≤ x → x ≤ right →
      (x ≤ mid → 12*(mid-x) ≤ a x) ∧ (mid ≤ x → a x ≤ 12*(mid-x)))
    (ls : B*eps < 2*a left*c) (rs : B*eps < -2*a right*c)
    (al : 0 < a left) (ar : a right < 0)
    (hb : 0<b) (hb1 : b≤1) (hm : 0<m) (hl : 0<l) (inv : l*m=1)
    (rel : b*m=eps) (eb : eps=2*b-1) (hk : 0<kap) (hs : kap≤6)
    (F : R → W → X → Frame R) (u v : R → W → X → Frame.Sample R)
    (I : R → W → (X → R) → R) (ok : R → W → (X → R) → Prop)
    (analytic : ∀ L, left<L → L<right → E L=0 →
      24*c*(mid-L) ≤ B*eps → 24*c*(L-mid) ≤ B*eps →
      ∀ w, (∀ x, Input (F L w x) b m kap (u L w x) (v L w x)) ∧
      Integration (F L w) (u L w) (v L w) b l (I L w) (ok L w)) :
    ∃ L, left<L ∧ L<right ∧ E L=0 ∧
      24*c*(mid-L) ≤ B*eps ∧ 24*c*(L-mid) ≤ B*eps ∧
      ∀ w, b*kap*I L w (fun x => ((v L w x).t-(u L w x).t)^2) ≤
       I L w (fun x => Frame.energy (v L w x)) -
       I L w (fun x => Frame.energy (u L w x)) := by
  obtain ⟨L,h1,h2,h3,h4,h5⟩ := Profile.selectAngle complete lr he hc cont bound mass slope ls rs al ar
  refine ⟨L,h1,h2,h3,h4,h5,?_⟩
  intro w
  obtain ⟨data,ig⟩ := analytic L h1 h2 h3 h4 h5 w
  exact (comparison hb hb1 hm hl inv (by grind) hk hs data ig).1
end Cone
#print axioms Cone.selectedComparison
#print axioms Cone.coefficientUpper
#print axioms Cone.comparison
#print axioms Cone.stability
#print axioms Cone.assemble
#print axioms Cone.Collar.volterraBound
#print axioms Cone.Collar.dotLower
#print axioms Cone.Collar.sqrtBound
#print axioms Cone.Collar.K_limit
