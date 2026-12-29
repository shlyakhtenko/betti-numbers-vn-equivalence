import Microstates.RecursiveLimit
import Microstates.StageIdentification

/-! Lemma 5.3 for a prescribed family of admissible connecting maps. -/
namespace Microstates.ChooseSystem
open CStarAbsorption Complementation CanonicalTrace StageIdentification StageDensity
  StageChain TestSchedule
open scoped ComplexOrder Classical
noncomputable section

variable {G : ℕ → Type*} [∀ i, Group (G i)]
variable (D : ∀ n, (G n →* G (n+1)) → Prop)

def OneStep : Prop :=
  ∀ n (E : Set (G n →₀ ℂ)), E.Finite → ∀ ε : ℝ, 0 < ε →
    ∃ (r : G n →* G (n+1)) (q : Iso (G n) (G (n+1))), D n r ∧
      ∀ x ∈ E, dist (column (q.e (test (G n) x)))
        (column (test (G (n+1)) (Finsupp.mapDomain r x))) < ε

variable (K : Type*) [Group K] [Countable K]
local instance (V : VonNeumannAlgebra (GroupHilbert K)) :
    IsClosed (V.toStarSubalgebra : Set (GroupHilbert K →L[ℂ] GroupHilbert K)) := vonNeumann_norm_isClosed V
local instance (V : VonNeumannAlgebra (GroupHilbert K)) : StarOrderedRing V.toStarSubalgebra :=
  vonNeumannStarOrderedRing V

omit [Countable K] in
theorem reverseIso (L : Type*) [Group L] (θ : Alg K ≃⋆ₐ[ℂ] Alg L)
    (ht : ∀ a, groupVectorFunctional (θ a).val = groupVectorFunctional a.val) :
    Nonempty (Iso L K) := by
  refine ⟨⟨θ.symm,?_⟩⟩
  intro x
  have h := ht (θ.symm x)
  rw [StarAlgEquiv.apply_symm_apply] at h
  exact h.symm

set_option maxHeartbeats 6000000 in
theorem limit (fg : ∀ i, Group.FG (G i)) (init : Iso (G 0) K) (step : OneStep D) :
    ∃ r : ∀ n, G n →* G (n+1), (∀ n, D n (r n)) ∧
      Nonempty (Iso (DirectLimit G (maps r)) K) := by
  letI := separable_target K
  obtain ⟨b,hb⟩ := TopologicalSpace.exists_dense_seq (TraceHilbert (faithfulTraceOfState (state K)))
  let R (n : ℕ) := {r : G n →* G (n+1) // D n r}
  have hh := RecursiveLimit.choose (groupVonNeumannAlgebra K) (state K) (G := G)
    (P := fun n => Iso (G n) K) (R := R) (normal K) fg
    (fun _ p => rep p) (fun _ r => r.val) init b hb
    (fun _ p => character_rep p) (fun _ p => total p)
    (fun n p E => by
      obtain ⟨r,q,hr,hq⟩ := step n E.val E.property (radius n) (positive n)
      exact ⟨⟨r,hr⟩,update p q,fun x hx =>
        (StageIdentification.step p q x (Finsupp.mapDomain r x)).trans_le (hq x hx).le⟩)
  obtain ⟨r,θ,ht⟩ := hh
  exact ⟨fun n => (r n).val,fun n => (r n).property,reverseIso K _ θ ht⟩

end
end Microstates.ChooseSystem
