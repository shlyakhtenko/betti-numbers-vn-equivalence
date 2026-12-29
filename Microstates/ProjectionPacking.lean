import Microstates.TracePacking
import Microstates.TraceRatio

namespace Microstates.ProjectionPacking
open CornerMass TracePacking
variable {A : Type*} [CStarAlgebra A] (τ σ : Trace (1 : A))

def Step (p q : A) : Prop :=
  ∃ v : A, v*star v*v = v ∧ v*q = v ∧ p*v = v ∧
    (p = v*star v ∨ ∃ t : A, t ∈ Subalgebra.center ℂ A ∧ star t = t ∧ t*t = t ∧
      t ≠ 0 ∧ t*(star v*v) = t*q)

theorem remove {p q : A} (sp : star p = p) (ep : p*p = p) (sq : star q = q) (eq : q*q = q)
    (step : Step p q) {δ : ℝ}
    (low : ∀ t : A, t ∈ Subalgebra.center ℂ A → star t = t → t*t = t → t ≠ 0 → δ ≤ τ.mass t)
    (small : τ.mass 1 - τ.mass q + τ.mass p < δ) :
    ∃ r : A, star r = r ∧ r*r = r ∧ τ.mass r = τ.mass q - τ.mass p ∧
      σ.mass r = σ.mass q - σ.mass p := by
  obtain ⟨v,hv,hq,hp,h⟩ := step
  have sv : star (star v*v) = star v*v := by rw [star_mul,star_star]
  have ev : star v*v*(star v*v) = star v*v := by rw [← mul_assoc,mul_assoc (star v) v,mul_assoc,hv]
  have hs : q*star v = star v := by simpa only [star_mul,sq] using congrArg star hq
  obtain ⟨sr,er⟩ := diff sq eq sv ev (by rw [← mul_assoc,hs])
  have s : star (v*star v) = v*star v := by rw [star_mul,star_star]
  have e : v*star v*(v*star v) = v*star v := by rw [← mul_assoc,hv]
  have cyc (φ : Trace (1 : A)) : φ.mass (v*star v) = φ.mass (star v*v) :=
    φ.cycle v (one_mul _) (mul_one _)
  rcases h with h|⟨t,hc,st,et,nt,ht⟩
  · exact ⟨_,sr,er,by rw [sub,h,cyc],by rw [sub,h,cyc]⟩
  have le := mono τ sp ep s e (by rw [← mul_assoc,hp])
  obtain ⟨sd,ed⟩ := diff (star_one A) (one_mul (1 : A)) sr er (one_mul _)
  have ht' : (1-(q-star v*v))*t = t := by
    rw [Subalgebra.mem_center_iff.mp hc,mul_sub,mul_one,mul_sub,ht,sub_self,sub_zero]
  have hle := mono τ sd ed st et ht'
  rw [sub,sub,← cyc] at hle
  exact False.elim (by linarith [low t hc st et nt])

theorem bound [FiniteDimensional ℂ (Subalgebra.center ℂ A)]
    (step : ∀ p q : A, star p = p → star q = q → p*p = p → q*q = q → Step p q) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p : A, star p = p → p*p = p →
      δ*σ.mass p ≤ 2*σ.mass 1*τ.mass p := by
  obtain ⟨δ,hd,low⟩ := minimum τ
  refine ⟨δ,hd,?_⟩
  intro p sp ep
  have nonneg := pos τ p sp ep
  have pack (n : ℕ) (hn : n*τ.mass p < δ) :
      ∃ q : A, star q = q ∧ q*q = q ∧ τ.mass q = τ.mass 1 - n*τ.mass p ∧
        σ.mass q = σ.mass 1 - n*σ.mass p := by
    induction n with
    | zero => exact ⟨1,star_one _,one_mul _,by simp,by simp⟩
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul] at hn
      obtain ⟨q,sq,eq,hq,hq'⟩ := ih (by linarith)
      obtain ⟨r,sr,er,hr,hr'⟩ := remove τ σ sp ep sq eq (step p q sp sq ep eq) low (by linarith)
      exact ⟨r,sr,er,by rw [Nat.cast_succ,add_mul,one_mul,hr,hq,sub_sub],
        by rw [Nat.cast_succ,add_mul,one_mul,hr',hq',sub_sub]⟩
  apply TraceRatio.compare nonneg (pos σ _ sp ep) (mono σ (star_one A) (one_mul _) sp ep (one_mul _))
  intro n hn
  obtain ⟨q,sq,eq,_,hq⟩ := pack n hn
  exact sub_nonneg.mp (hq ▸ pos σ q sq eq : 0 ≤ σ.mass 1 - n*σ.mass p)

end Microstates.ProjectionPacking
