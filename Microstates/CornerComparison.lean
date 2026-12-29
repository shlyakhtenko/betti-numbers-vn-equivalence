import Microstates.MaxIntertwiner

namespace Microstates.CornerComparison
open VonNeumannAlgebra
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => H →L[ℂ] H

theorem maximal (N : VonNeumannAlgebra H) (p q : N.toStarSubalgebra)
    (hp : star p = p) (hq : star q = q) :
    ∃ v : N.toStarSubalgebra, v * star v * v = v ∧ v*p = v ∧ q*v = v ∧
      ∀ d : N.toStarSubalgebra, d*p = d → q*d = d →
        d * star v = 0 → star d * v = 0 → d = 0 := by
  let R := fun a b : Op => (a ∈ N.commutant ∧ a = b) ∨
    (a = p.val ∧ b = 1) ∨ (a = 1 ∧ b = q.val)
  have hs : ∀ a b, R a b → R (star a) (star b) := by
    rintro a b (⟨ha,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact Or.inl ⟨star_mem ha,rfl⟩
    · exact Or.inr (Or.inl ⟨congrArg Subtype.val hp,star_one _⟩)
    · exact Or.inr (Or.inr ⟨star_one _,congrArg Subtype.val hq⟩)
  obtain ⟨v,hv,he,hmax⟩ := GraphExtension.maximal R hs
  have hm : v ∈ N := by
    rw [← commutant_commutant N,mem_commutant_iff]
    exact fun a ha => (he a a (Or.inl ⟨ha,rfl⟩)).symm
  refine ⟨⟨v,hm⟩,Subtype.ext hv,Subtype.ext ?_,Subtype.ext ?_,?_⟩
  · exact (he p.val 1 (Or.inr (Or.inl ⟨rfl,rfl⟩))).trans (one_mul v)
  · exact (he 1 q.val (Or.inr (Or.inr ⟨rfl,rfl⟩))).symm.trans (mul_one v)
  intro d hd hd' hl hr
  apply Subtype.ext
  refine hmax d.val ?_ (congrArg Subtype.val hl) (congrArg Subtype.val hr)
  rintro a b (⟨ha,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact mem_commutant_iff.mp ha _ d.property
  · rw [one_mul]; exact congrArg Subtype.val hd
  rw [mul_one]; exact congrArg Subtype.val hd'.symm

theorem residual (N : VonNeumannAlgebra H) (p q : N.toStarSubalgebra)
    (hp : star p = p) (hq : star q = q) (ep : p*p = p) (eq : q*q = q) :
    ∃ v : N.toStarSubalgebra, v * star v * v = v ∧ v*p = v ∧ q*v = v ∧
      ∀ a : N.toStarSubalgebra, (q - v*star v)*a*(p - star v*v) = 0 := by
  obtain ⟨v,hv,hl,hr,h⟩ := maximal N p q hp hq
  have hs : star v * v * star v = star v := by
    simpa only [star_mul,star_star,← mul_assoc] using congrArg star hv
  have h' : p * star v = star v := by simpa only [star_mul,hp] using congrArg star hl
  refine ⟨v,hv,hl,hr,fun a => h _ ?_ ?_ ?_ ?_⟩
  · have hm : (p-star v*v)*p = p-star v*v := by rw [sub_mul,ep,mul_assoc,hl]
    rw [mul_assoc,hm]
  · have hm : q*(q-v*star v) = q-v*star v := by rw [mul_sub,eq,← mul_assoc,hr]
    rw [← mul_assoc,← mul_assoc,hm]
  · have hm : (p-star v*v)*star v = 0 := by rw [sub_mul,h',hs,sub_self]
    rw [mul_assoc,hm,mul_zero]
  have hm : star (q-v*star v)*v = 0 := by rw [star_sub,hq,star_mul,star_star,sub_mul,hr,hv,sub_self]
  rw [star_mul,star_mul,mul_assoc,mul_assoc,hm,mul_zero,mul_zero]

end Microstates.CornerComparison
