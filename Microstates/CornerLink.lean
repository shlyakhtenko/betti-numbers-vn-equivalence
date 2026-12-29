import Microstates.FiniteDiagonal

namespace Microstates.CornerLink
open Repack CStarAbsorption
open scoped ComplexOrder Classical
noncomputable section
variable {A I : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A) {p : I → A}

theorem positive (h : Blocks p) (ne : ∀ i, p i ≠ 0) (i : I) :
    0 < τ.positiveMap (p i) := by
  have a : star (p i)*p i = p i := by rw [h.adj,h.idem]
  refine lt_of_le_of_ne (τ.positiveMap.map_nonneg (by rw [← a]; exact star_mul_self_nonneg _)) ?_
  intro e
  exact ne i (τ.faithful (p i) (by rw [a,e]))

def Rel (p : I → A) (i j : I) :=
  ∃ v : A, v*star v = p i ∧ star v*v = p j ∧ p i*v = v ∧ v*p j = v

def classes (h : Blocks p) : Setoid I where
  r := Rel p
  iseqv := by
    constructor
    · intro i
      exact ⟨p i,by rw [h.adj,h.idem],by rw [h.adj,h.idem],h.idem _,h.idem _⟩
    · rintro i j ⟨v,l,r,a,b⟩
      refine ⟨star v,by rwa [star_star],by rwa [star_star],?_,?_⟩
      · simpa only [star_mul,h.adj] using congrArg star b
      · simpa only [star_mul,h.adj] using congrArg star a
    · rintro i j k ⟨v,l,r,a,b⟩ ⟨u,s,t,c,d⟩
      refine ⟨v*u,?_,?_,by rw [← mul_assoc,a],by rw [mul_assoc,d]⟩
      · rw [star_mul,← mul_assoc,mul_assoc v u,s,b,l]
      · rw [star_mul,← mul_assoc,mul_assoc (star u) (star v),r, mul_assoc,c,t]

theorem roots (h : Blocks p) :
    ∃ o : I → I, (∀ i, o (o i) = o i) ∧ (∀ i, Rel p (o i) i) ∧
      ∀ i j, Rel p i j → o i = o j := by
  let q := Quotient.mk (classes h)
  let o := fun i => (q i).out
  have e (i : I) : q (o i) = q i := Quotient.out_eq _
  exact ⟨o,fun i => congrArg Quotient.out (e i),fun i => Quotient.exact (e i),
    fun _ _ r => congrArg Quotient.out (Quotient.sound (s := classes h) r)⟩

include τ in
theorem connect (h : Blocks p) (ne : ∀ i, p i ≠ 0)
    (mini : ∀ i x, ∃ c : ℂ, p i*x*p i = c • p i)
    {i j : I} (x : A) (nonzero : p i*x*p j ≠ 0) : Rel p i j := by
  let z := p i*x*p j
  have l : p i*z = z := by simp only [z,← mul_assoc,h.idem]
  have r : z*p j = z := by simp only [z,mul_assoc,h.idem]
  have ls : star z*p i = star z := by simpa only [star_mul,h.adj] using congrArg star l
  have rs : p j*star z = star z := by simpa only [star_mul,h.adj] using congrArg star r
  obtain ⟨a,ha⟩ := mini i (z*star z)
  obtain ⟨b,hb⟩ := mini j (star z*z)
  rw [← mul_assoc,l,mul_assoc,ls] at ha
  rw [← mul_assoc,rs,mul_assoc,r] at hb
  have e : a = b := by
    apply smul_left_injective ℂ (show z ≠ 0 from nonzero)
    calc
      a • z = (a • p i)*z := by rw [smul_mul_assoc,l]
      _ = b • z := by rw [← ha,mul_assoc,hb,mul_smul_comm,r]
  subst a
  have pos : 0 < τ.positiveMap (star z*z) :=
    lt_of_le_of_ne (τ.positiveMap.map_nonneg (star_mul_self_nonneg _))
      (fun he => nonzero (τ.faithful z he.symm))
  have bp : 0 < b := by
    have hp := positive τ h ne j
    rw [hb,map_smul,smul_eq_mul] at pos
    have be : b = b*τ.positiveMap (p j) / τ.positiveMap (p j) :=
      (mul_div_cancel_right₀ b hp.ne').symm
    rw [be]
    exact div_pos pos hp
  let c : ℂ := Real.sqrt b.re
  have ac : star c = c := by simp [c]
  have nz : c ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (Complex.pos_iff.mp bp).1).ne'
  have eq : c*c = b := by
    unfold c
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt (Complex.pos_iff.mp bp).1.le]
    exact Complex.ext rfl (Complex.nonneg_iff.mp bp.le).2
  have cp : c⁻¹*c⁻¹*b = 1 := by rw [← eq]; field_simp
  refine ⟨c⁻¹ • z,?_,?_,by rw [mul_smul_comm,l],by rw [smul_mul_assoc,r]⟩
  · rw [star_smul,star_inv₀,ac,smul_mul_assoc,mul_smul_comm,ha,smul_smul,smul_smul,cp,one_smul]
  · rw [star_smul,star_inv₀,ac,smul_mul_assoc,mul_smul_comm,hb,smul_smul,smul_smul,cp,one_smul]

end
end Microstates.CornerLink
