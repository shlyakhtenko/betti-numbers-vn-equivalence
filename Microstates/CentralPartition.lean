import Microstates.TracePacking
import Mathlib.Data.Set.Card

namespace Microstates.CentralPartition
variable {A : Type*} [CStarAlgebra A]

structure Piece (p : A) : Prop where
  central : p ∈ Subalgebra.center ℂ A
  adj : star p = p
  idem : p*p = p
  ne : p ≠ 0

def Atom (p : A) : Prop :=
  ∀ z : A, z ∈ Subalgebra.center ℂ A → star z = z → z*z = z → p*z = 0 ∨ p*z = p

def below (p : A) := {q : A | Piece q ∧ p*q = q}

theorem smaller [FiniteDimensional ℂ (Subalgebra.center ℂ A)] {p q : A}
    (hp : Piece p) (h : p*q = q) (ne : p ≠ q) : (below q).ncard < (below p).ncard := by
  refine Set.ncard_lt_ncard ⟨?_,?_⟩ ((CenterProjections.finite A).subset ?_)
  · intro z hz
    exact ⟨hz.1,by rw [← hz.2,← mul_assoc,h]⟩
  · intro he
    have hh := (he (show p ∈ below p from ⟨hp,hp.idem⟩)).2
    exact ne (hh.symm.trans ((Subalgebra.mem_center_iff.mp hp.central q).trans h))
  intro z hz
  exact ⟨hz.1.central,hz.1.adj,hz.1.idem⟩

theorem split [FiniteDimensional ℂ (Subalgebra.center ℂ A)] {p : A} (hp : Piece p)
    (h : ¬ Atom p) : ∃ q r : A, Piece q ∧ Piece r ∧ p = q+r ∧
      (below q).ncard < (below p).ncard ∧ (below r).ncard < (below p).ncard := by
  unfold Atom at h
  push Not at h
  obtain ⟨z,hc,sz,ez,hn,he⟩ := h
  have hz := Subalgebra.mem_center_iff.mp hp.central z
  have sq : star (p*z) = p*z := by rw [star_mul,sz,hp.adj,hz]
  have eq : p*z*(p*z) = p*z := by rw [← mul_assoc,mul_assoc p z p,hz,← mul_assoc,hp.idem,mul_assoc,ez]
  have hq : p*(p*z) = p*z := by rw [← mul_assoc,hp.idem]
  have cq := mul_mem hp.central hc
  obtain ⟨sr,er⟩ := TracePacking.diff hp.adj hp.idem sq eq hq
  refine ⟨p*z,p-p*z,⟨cq,sq,eq,hn⟩,⟨sub_mem hp.central cq,sr,er,sub_ne_zero.mpr he.symm⟩,
    by abel,smaller hp hq he.symm,smaller hp (by rw [mul_sub,hp.idem,hq]) ?_⟩
  intro e
  exact hn (sub_eq_self.mp e.symm)

theorem induction_piece [FiniteDimensional ℂ (Subalgebra.center ℂ A)] (P : A → Prop)
    (base : ∀ p, Piece p → Atom p → P p)
    (join : ∀ q r, Piece q → Piece r → Piece (q+r) → P q → P r → P (q+r))
    (p : A) (hp : Piece p) : P p := by
  by_cases h : Atom p
  · exact base p hp h
  obtain ⟨q,r,hq,hr,e,h₁,h₂⟩ := split hp h
  have pq := induction_piece P base join q hq
  have pr := induction_piece P base join r hr
  rw [e] at hp ⊢
  exact join q r hq hr hp pq pr
termination_by (below p).ncard

end Microstates.CentralPartition
