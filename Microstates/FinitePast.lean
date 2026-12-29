import Microstates.TimePast
import Microstates.TimeRestriction

namespace Microstates.FinitePast
open CStarAbsorption FreeConjugation TimePast
open scoped ComplexOrder Classical
noncomputable section
set_option maxHeartbeats 800000
variable {A I : Type} [CStarAlgebra A] (S : ℝ → I → A) (a : ℝ)

def alg (u : Finset ℝ) := StarAlgebra.adjoin ℂ {x : A | ∃ s ∈ u, ∃ i, S s i = x}

theorem mono {u v : Finset ℝ} (h : u ⊆ v) : alg S u ≤ alg S v := by
  apply StarAlgebra.adjoin_le
  rintro x ⟨s,hs,i,rfl⟩
  exact StarAlgebra.subset_adjoin ℂ {x : A | ∃ t ∈ v, ∃ i, S t i = x} ⟨s,h hs,i,rfl⟩

def supported (x : A) := ∃ u : Finset ℝ, (↑u : Set ℝ) ⊆ Set.Ioc 0 a ∧ x ∈ alg S u

theorem compact (hz : ∀ i, S 0 i = 0) {x : A} (hx : x ∈ raw S a) :
    supported S a x := by
  unfold raw at hx
  induction hx using StarAlgebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨s,hs,he,i,rfl⟩ := hx
    rcases hs.eq_or_lt with rfl|hp
    · rw [hz]
      exact ⟨∅,by simp,zero_mem _⟩
    exact ⟨{s},by simpa using And.intro hp he,StarAlgebra.subset_adjoin ℂ
      {x : A | ∃ t ∈ ({s} : Finset ℝ), ∃ i, S t i = x} ⟨s,by simp,i,rfl⟩⟩
  | algebraMap r => exact ⟨∅,by simp,StarSubalgebra.algebraMap_mem _ _⟩
  | star x _ h =>
    obtain ⟨u,hu,hx⟩ := h
    exact ⟨u,hu,star_mem hx⟩
  | add x y _ _ hx hy =>
    obtain ⟨u,hu,hx⟩ := hx
    obtain ⟨v,hv,hy⟩ := hy
    exact ⟨u ∪ v,by rw [Finset.coe_union]; exact Set.union_subset hu hv,
      add_mem (mono S Finset.subset_union_left hx) (mono S Finset.subset_union_right hy)⟩
  | mul x y _ _ hx hy =>
    obtain ⟨u,hu,hx⟩ := hx
    obtain ⟨v,hv,hy⟩ := hy
    exact ⟨u ∪ v,by rw [Finset.coe_union]; exact Set.union_subset hu hv,
      mul_mem (mono S Finset.subset_union_left hx) (mono S Finset.subset_union_right hy)⟩

variable {τ : A →ₗ[ℂ] ℂ} (X : I → A)

theorem letter (hz : ∀ i, S 0 i = 0) (i : Option I) (z : A) (hz' : z ∈ TimeRestriction.sides (raw S a) X i) :
      ∃ u : Finset ℝ, (↑u : Set ℝ) ⊆ Set.Ioc 0 a ∧
        ∀ v : Finset ℝ, u ⊆ v → z ∈ TimeRestriction.sides (alg S v) X i := by
    cases i with
    | none =>
      obtain ⟨u,hu,hz'⟩ := compact S a hz hz'
      exact ⟨u,hu,fun _ he => mono S he hz'⟩
    | some i =>
      simp only [TimeRestriction.sides] at hz' ⊢
      exact ⟨∅,by simp,fun _ _ => hz'⟩

theorem finite (hz : ∀ i, S 0 i = 0) {k x}
    (h : Reduced τ (TimeRestriction.sides (raw S a) X) k x) :
    ∃ u : Finset ℝ, (↑u : Set ℝ) ⊆ Set.Ioc 0 a ∧
      Reduced τ (TimeRestriction.sides (alg S u) X) k x := by
  suffices ∃ u : Finset ℝ, (↑u : Set ℝ) ⊆ Set.Ioc 0 a ∧ ∀ v : Finset ℝ, u ⊆ v →
      Reduced τ (TimeRestriction.sides (alg S v) X) k x by
    obtain ⟨u,hu,e⟩ := this
    exact ⟨u,hu,e u (Finset.Subset.refl _)⟩
  induction h with
  | single hx tx =>
    obtain ⟨u,hu,e⟩ := letter S a X hz _ _ hx
    exact ⟨u,hu,fun _ h => .single (e _ h) tx⟩
  | cons hx tx ne _ ih =>
    obtain ⟨u,hu,e⟩ := letter S a X hz _ _ hx
    obtain ⟨v,hv,f⟩ := ih
    exact ⟨u ∪ v,by rw [Finset.coe_union]; exact Set.union_subset hu hv,fun w h =>
      .cons (e w (Finset.subset_union_left.trans h)) tx ne (f w (Finset.subset_union_right.trans h))⟩

end
end Microstates.FinitePast
