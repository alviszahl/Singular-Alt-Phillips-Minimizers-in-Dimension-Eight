import Std

/-! Algebraic and order-theoretic part of the profile construction.
Real calculus and the PDE estimates enter as explicit hypotheses. -/
namespace Cone.Profile
open Lean.Grind Std
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

def Complete (R : Type) [LE R] : Prop :=
  ∀ S : R → Prop, (∃ x, S x) → (∃ b, ∀ x, S x → x ≤ b) →
  ∃ z, (∀ x, S x → x ≤ z) ∧ ∀ b, (∀ x, S x → x ≤ b) → z ≤ b

def SignContinuous (F : R → R) (l r : R) : Prop :=
  ∀ x, l ≤ x → x ≤ r → ∀ s : R, 0 < s * F x →
    ∃ d : R, 0 < d ∧ ∀ y, l ≤ y → y ≤ r → x-d < y → y < x+d → 0 < s * F y

theorem ivt (complete : Complete R) {F : R → R} {l r : R}
    (lr : l < r) (cont : SignContinuous F l r) (fl : F l < 0) (fr : 0 < F r) :
    ∃ x, l < x ∧ x < r ∧ F x = 0 := by
  let S := fun t => l ≤ t ∧ t ≤ r ∧ F t < 0
  have sl : S l := ⟨by grind, by grind, fl⟩
  obtain ⟨z,top,least⟩ := complete S ⟨l,sl⟩ ⟨r,fun t h => h.2.1⟩
  have lz := top l sl
  have zr := least r (fun t h => h.2.1)
  have eq : F z = 0 := by
    by_cases p : 0 < F z
    · obtain ⟨d,hd,h⟩ := cont z lz zr 1 (by grind)
      have := least (z-d) (by
        intro t ht
        have tz := top t ht
        by_cases e : z-d < t
        · have := h t ht.1 ht.2.1 e (by grind)
          have := ht.2.2
          grind
        · grind)
      grind
    by_cases n : F z < 0
    · obtain ⟨d,hd,h⟩ := cont z lz zr (-1) (by grind)
      have e : z < r := by grind
      have ex : ∃ y, z < y ∧ y ≤ r ∧ y < z+d := by
        by_cases b : r < z+d
        · exact ⟨r,e,by grind,b⟩
        · have hh : (2:R) * (2:R)⁻¹ = 1 := Field.mul_inv_cancel (by grind)
          have := OrderedRing.mul_pos hd (show (0:R) < (2:R)⁻¹ by grind)
          exact ⟨z+d*2⁻¹,by grind,by grind,by grind⟩
      obtain ⟨y,zy,yr,yd⟩ := ex
      have := h y (by grind) yr (by grind) yd
      have := top y ⟨by grind,yr,by grind⟩
      grind
    grind
  exact ⟨z,by grind,by grind,eq⟩

-- H' from the ODE, with j = f^(γ−1), v = f', w = f''.
omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem stress (f v w a lam gamma j : R)
    (ode : 2*(w+a*v+lam*f) = gamma*j) :
    2*v*w - gamma*j*v + 2*lam*f*v = -2*a*v^2 := by
  rw [← ode]
  grind

-- The limiting barrier polynomial at L=π/4 and β=1/2.
theorem barrier (s c : R) (unit : s^2+c^2=1) :
    4 ≤ 4*s^2 + 32*c^2 - 13*c^2 := by
  have : 0 ≤ c^2 := by
    by_cases h : 0 < c
    · have := OrderedRing.mul_pos h h
      grind
    by_cases e : c = 0
    · rw [e]
      grind
    have n : 0 < -c := by grind
    have := OrderedRing.mul_pos n n
    grind
  grind

-- The endpoint estimate derived from the stress integral. X denotes
-- ∫ (a(θ)-a(L)) f'(θ)^2, and H denotes H(L-η).
theorem endpoint (E H a M X B D : R)
    (integral : E = H - 2*(a*M + X))
    (bulk : -B ≤ H ∧ H ≤ B) (collar : -D ≤ X ∧ X ≤ D) :
    -(B+2*D) ≤ E+2*a*M ∧ E+2*a*M ≤ B+2*D := by grind

private theorem mono {x y t : R} (xy : x ≤ y) (ht : 0 < t) : x*t ≤ y*t := by
  by_cases e : x = y
  · grind
  have := OrderedRing.mul_pos (show 0 < y-x by grind) ht
  grind

-- a = 6 cot(2L), M = collar mass, eps = 2β−1. The last
-- two conclusions are the two signed forms of 24*c*|x-mid| ≤ B*eps.
theorem selectAngle (complete : Complete R) {l r mid eps c B : R}
    {E a M : R → R} (lr : l < r) (he : 0 < eps) (hc : 0 < c)
    (cont : SignContinuous E l r)
    (bound : ∀ x, l ≤ x → x ≤ r →
      -B ≤ E x+2*a x*M x ∧ E x+2*a x*M x ≤ B)
    (mass : ∀ x, l ≤ x → x ≤ r → c ≤ eps*M x)
    (slope : ∀ x, l ≤ x → x ≤ r →
      (x ≤ mid → 12*(mid-x) ≤ a x) ∧ (mid ≤ x → a x ≤ 12*(mid-x)))
    (left : B*eps < 2*a l*c) (right : B*eps < -2*a r*c)
    (al : 0 < a l) (ar : a r < 0) :
    ∃ x, l < x ∧ x < r ∧ E x = 0 ∧
       24*c*(mid-x) ≤ B*eps ∧ 24*c*(x-mid) ≤ B*eps := by
  have el : E l < 0 := by
    have := mono (bound l (by grind) (by grind)).2 he
    have := mono (mass l (by grind) (by grind)) al
    by_cases b : 0 ≤ E l
    · have := mono b he
      grind
    grind
  have er : 0 < E r := by
    have := mono (bound r (by grind) (by grind)).1 he
    have := mono (mass r (by grind) (by grind)) (show 0 < -a r by grind)
    by_cases b : E r ≤ 0
    · have := mono b he
      grind
    grind
  obtain ⟨x,lx,xr,ex⟩ := ivt complete lr cont el er
  have lm : l ≤ x := by grind
  have rm : x ≤ r := by grind
  have mp : 0 < eps*M x := by have := mass x lm rm; grind
  have bnd := bound x lm rm
  rw [ex] at bnd
  have := mono bnd.1 he
  have := mono bnd.2 he
  have := mono (show (0:R) ≤ c by grind) he
  refine ⟨x,lx,xr,ex,?_⟩
  by_cases b : x < mid
  · have := mono ((slope x lm rm).1 (by grind)) mp
    have := mono (mass x lm rm) (show 0 < mid-x by grind)
    have := OrderedRing.mul_pos hc (show 0 < mid-x by grind)
    grind
  by_cases d : x = mid
  · rw [d]
    grind
  have := mono ((slope x lm rm).2 (by grind)) mp
  have := mono (mass x lm rm) (show 0 < x-mid by grind)
  have := OrderedRing.mul_pos hc (show 0 < x-mid by grind)
  grind

-- Variational comparison for the subsolution (or for the supersolution
-- after reversing the signed residual). Jmax/Jmin are lattice energies.
theorem compare (Jf Jv Jmax Jmin signedResidual Q normSq coercivity : R)
    (lattice : Jmax + Jmin = Jf + Jv)
    (minimality : Jf ≤ Jmax)
    (support : Jmin ≥ Jv - 2*signedResidual + Q)
    (sign : signedResidual ≤ 0)
    (coercive : coercivity * normSq ≤ Q)
    (pc : 0 < coercivity) (nn : 0 ≤ normSq) :
    normSq = 0 := by
  by_cases e : normSq = 0
  · exact e
  have := OrderedRing.mul_pos pc (show 0 < normSq by grind)
  grind

-- Direct algebra behind the strong convergence from pullback energy.
theorem midpoint (old new mid Q : R) (minimality : old ≤ mid)
    (convex : 4*mid ≤ 2*(old+new)-Q) : Q ≤ 2*(new-old) := by grind

-- Angular equation in the w variable: g=β f^(1/β), g'=r f',
-- r=f^(-γ/2), j=f^(γ−1), r² f j=1. Denominators cleared.
omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem transformed (β f v w a g r j k gp gpp : R)
    (ode : w+a*v+β*(β+6)*f = -k*j)
    (scaling : β*k=1-β) (powers : r^2*f*j=1)
    (base : g = β*f*r) (first : gp = r*v)
    (second : f*gpp = r*(f*w+k*v^2)) :
    g*(gpp+a*gp+7*g)=(β-1)*(1-g^2-gp^2) := by
  have h : w = -k*j-a*v-β*(β+6)*f := by grind
  rw [base,first]
  have h2 : β*f*r*gpp = β*r*(f*gpp) := by grind
  have h3 : β*f*r*gpp = β*r*(r*(f*(-k*j-a*v-β*(β+6)*f)+k*v^2)) := by
    rw [h2,second,h]
  grind

-- Pointwise weighted boundary flux from stress, using rr=f^(-γ).
omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem boundaryFlux (H v f lam p rr gp : R)
    (defH : H=v^2-p+lam*f^2) (powers : rr*p=1)
    (first : gp^2=rr*v^2) :
    gp^2-1=(H-lam*f^2)*rr := by
  rw [defH,first]
  grind

#print axioms transformed
#print axioms compare
#print axioms midpoint
#print axioms boundaryFlux
#print axioms stress
#print axioms barrier
#print axioms endpoint
#print axioms selectAngle
end Cone.Profile
