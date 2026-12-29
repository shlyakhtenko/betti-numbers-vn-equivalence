import Microstates.GaussianStein

namespace Microstates.EntryDerivative
open GUE GaussianStein MeasureTheory
noncomputable section
variable {N : ℕ} {i j : Labels N} {α β : ℂ} {f g u v : Sample N → ℂ}

def along (i j : Labels N) (α β : ℂ) (f g : Sample N → ℂ) : Prop :=
  ∃ a b : Sample N → ℂ, Diff i f a ∧ Diff j f b ∧ ∀ ω, g ω = α * a ω + β * b ω

theorem const (i j : Labels N) (α β z : ℂ) : along i j α β (fun _ => z) (fun _ => 0) :=
  ⟨_,_,Diff.const i z,Diff.const j z,fun _ => by simp⟩

theorem add (h : along i j α β f g) (k : along i j α β u v) :
    along i j α β (fun ω => f ω + u ω) (fun ω => g ω + v ω) := by
  obtain ⟨a,b,ha,hb,hg⟩ := h
  obtain ⟨c,d,hc,hd,hv⟩ := k
  exact ⟨_,_,ha.add hc,hb.add hd,fun ω => by simp only [hg,hv]; ring⟩

theorem mul (h : along i j α β f g) (k : along i j α β u v) :
    along i j α β (fun ω => f ω * u ω) (fun ω => g ω * u ω + f ω * v ω) := by
  obtain ⟨a,b,ha,hb,hg⟩ := h
  obtain ⟨c,d,hc,hd,hv⟩ := k
  exact ⟨_,_,ha.mul hc,hb.mul hd,fun ω => by simp only [hg,hv]; ring⟩

theorem sum {ι : Type*} (s : Finset ι) (f g : ι → Sample N → ℂ)
    (h : ∀ k ∈ s, along i j α β (f k) (g k)) :
    along i j α β (fun ω => ∑ k ∈ s, f k ω) (fun ω => ∑ k ∈ s, g k ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const i j α β 0
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact add (h k (by simp)) (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

theorem slope (h : along i j α β f g) : AllMoments.finite g := by
  obtain ⟨a,b,ha,hb,hg⟩ := h
  rw [show g = _ from funext hg]
  exact AllMoments.add (AllMoments.mul (AllMoments.const _) ha.slope)
    (AllMoments.mul (AllMoments.const _) hb.slope)

theorem identity (h : along i j α β f g) :
    (∫ ω, (α * (ω i:ℂ) + β * (ω j:ℂ)) * f ω ∂law N) = ∫ ω, g ω ∂law N := by
  obtain ⟨a,b,ha,hb,hg⟩ := h
  simp_rw [hg,add_mul,mul_assoc]
  have h₁ := AllMoments.integrable (AllMoments.mul (AllMoments.coord i) ha.value)
  have h₂ := AllMoments.integrable (AllMoments.mul (AllMoments.coord j) hb.value)
  rw [integral_add (h₁.const_mul α) (h₂.const_mul β),
    integral_add ((AllMoments.integrable ha.slope).const_mul α)
      ((AllMoments.integrable hb.slope).const_mul β)]
  simp only [integral_const_mul,GaussianStein.identity ha,GaussianStein.identity hb]

theorem linear (i j a b : Labels N) (α β c d : ℂ) :
    along i j α β (fun ω => c * (ω a:ℂ) + d * (ω b:ℂ))
      (fun _ => α * (c * (if a = i then 1 else 0) + d * (if b = i then 1 else 0)) +
        β * (c * (if a = j then 1 else 0) + d * (if b = j then 1 else 0))) := by
  have h (k : Labels N) := ((Diff.const k c).mul (Diff.coord k a)).add
    ((Diff.const k d).mul (Diff.coord k b))
  exact ⟨_,_,h i,h j,fun _ => by simp⟩

end
end Microstates.EntryDerivative
