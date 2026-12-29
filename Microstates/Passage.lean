import Microstates.ChooseSystem
import Microstates.StageFinite
import Microstates.StageInclusion

/-! The two choices in Lemma 5.3, relative to the one-step assertions of Lemma 5.2. -/
namespace Microstates.Passage
open StageModel StagePairs StageInclusion StageIdentification ChooseSystem StageChain
open SemidirectProduct
noncomputable section

abbrev FreeTwo := FreeGroup (Fin 2)
abbrev Step (n : ℕ) := G n →* G (n+1)
def agrees (n : ℕ) (r : Step n) : Prop :=
  ∀ g : A n, r (inr g) = inr (iota n g)
def quotient (n : ℕ) (r : Step n) : Prop := agrees n r ∧ Function.Surjective r
def inclusion (n : ℕ) (r : Step n) : Prop :=
  agrees n r ∧ Function.Injective r ∧ ¬ Function.Surjective r

abbrev Limit (r : ∀ n, Step n) := DirectLimit G (maps r)

theorem tracial (init : Iso (G 0) FreeTwo)
    (onto : OneStep (G := G) quotient) (into : OneStep (G := G) inclusion) :
    ∃ r s : ∀ n, Step n, (∀ n, quotient n (r n)) ∧ (∀ n, inclusion n (s n)) ∧
      Nonempty (Iso (Limit r) FreeTwo) ∧ Nonempty (Iso (Limit s) FreeTwo) := by
  letI : Countable FreeTwo := by unfold FreeTwo FreeGroup; infer_instance
  have fg : ∀ n, Group.FG (G n) := fun n => (StageFinite.stages n).1
  obtain ⟨r,hr,⟨φ⟩⟩ := ChooseSystem.limit quotient FreeTwo fg init onto
  obtain ⟨s,hs,⟨ψ⟩⟩ := ChooseSystem.limit inclusion FreeTwo fg init into
  exact ⟨r,s,hr,hs,⟨φ⟩,⟨ψ⟩⟩

theorem both (init : Iso (G 0) FreeTwo)
    (onto : OneStep (G := G) quotient) (into : OneStep (G := G) inclusion) :
    ∃ r s : ∀ n, Step n, (∀ n, quotient n (r n)) ∧ (∀ n, inclusion n (s n)) ∧
      Nonempty (Alg (Limit r) ≃⋆ₐ[ℂ] Alg (Limit s)) ∧
      Nonempty (Alg (Limit s) ≃⋆ₐ[ℂ] Alg FreeTwo) := by
  obtain ⟨r,s,hr,hs,⟨φ⟩,⟨ψ⟩⟩ := tracial init onto into
  exact ⟨r,s,hr,hs,⟨φ.e.trans ψ.e.symm⟩,⟨ψ.e⟩⟩

end
end Microstates.Passage
