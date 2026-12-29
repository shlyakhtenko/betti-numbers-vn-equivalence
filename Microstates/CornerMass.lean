import Microstates.CenterProjections

namespace Microstates.CornerMass
variable {A : Type*} [CStarAlgebra A]

structure Trace (q : A) where
  mass : A → ℝ
  pos : ∀ a, q*a = a → a ≠ 0 → 0 < mass (a*star a)
  cycle : ∀ a, q*a = a → a*q = a → mass (a*star a) = mass (star a*a)
  add : ∀ a b, mass (a+b) = mass a + mass b

variable {p q : A} (τ : Trace q)

theorem equal (a b : A) (ha : q*a = a) (hb : q*b = b)
    (ea : a*star a*a = a) (eb : b*star b*b = b) (h : star a*a = star b*b)
    (sq : star q = q) : τ.mass (a*star a) = τ.mass (b*star b) := by
  have h' : star b*q = star b := by simpa only [star_mul,sq] using congrArg star hb
  have e := τ.cycle (a*star b) (by rw [← mul_assoc,ha]) (by rw [mul_assoc,h'])
  rw [star_mul,star_star,← mul_assoc,mul_assoc a,← h,← mul_assoc,ea,
    ← mul_assoc (b*star a),mul_assoc b (star a) a,h,← mul_assoc,eb] at e
  exact e

def cut (p q : A) (t a : A) : Prop :=
  q*a = a ∧ a*star a*a = a ∧ star a*a = t*p

theorem lower [FiniteDimensional ℂ (Subalgebra.center ℂ A)]
    (sq : star q = q)
    (full : ∀ t : A, t ∈ Subalgebra.center ℂ A → star t = t → t*t = t → t ≠ 0 → t*p ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t a, t ∈ Subalgebra.center ℂ A → star t = t → t*t = t →
      t ≠ 0 → cut p q t a → ε ≤ τ.mass (a*star a) := by
  classical
  let S := {t : A | t ∈ Subalgebra.center ℂ A ∧ star t = t ∧ t*t = t ∧ t ≠ 0 ∧ ∃ a, cut p q t a}
  have hf : S.Finite := (CenterProjections.finite A).subset
    (fun _ ht => ⟨ht.1,ht.2.1,ht.2.2.1⟩)
  letI := hf.fintype
  choose f h using fun t : S => t.property.2.2.2.2
  let m (t : S) := τ.mass (f t*star (f t))
  have hm (t : S) : 0 < m t := by
    apply τ.pos _ (h t).1
    intro hz
    apply full t t.property.1 t.property.2.1 t.property.2.2.1 t.property.2.2.2.1
    rw [← (h t).2.2,hz,mul_zero]
  by_cases hn : Nonempty S
  · obtain ⟨t,_,ht⟩ := Finset.exists_min_image Finset.univ m Finset.univ_nonempty
    refine ⟨m t,hm t,?_⟩
    intro z a hc hs he hz ha
    let u : S := ⟨z,hc,hs,he,hz,a,ha⟩
    exact (ht u (Finset.mem_univ _)).trans_eq (equal τ _ _ (h u).1 ha.1 (h u).2.1
      ha.2.1 ((h u).2.2.trans ha.2.2.symm) sq)
  exact ⟨1,one_pos,fun t a hc hs he hz ha => (hn ⟨⟨t,hc,hs,he,hz,a,ha⟩⟩).elim⟩

end Microstates.CornerMass
