import Microstates.RotationGraph
import Microstates.TimePast

namespace Microstates.RawRotation
open CStarAbsorption JointRotation TimePast
open scoped ComplexOrder
noncomputable section
variable {A I : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {τ : FaithfulTracialState A} {W : ℝ → StarSubalgebra ℂ A} {S : ℝ → I → A}
    {u : ℝ → I → unitary A} {R : ℝ → I → A}

theorem equiv (hs : IncrementLaw.Law τ.positiveMap.toLinearMap W S)
    (hu : ∀ t ≥ 0, ∀ i, (u t i : A) ∈ W t)
    (hr : ∀ t ≥ 0, ∀ i, Related τ W S u (S t i) (R t i)) (t : ℝ) :
    ∃ e : raw S t ≃⋆ₐ[ℂ] raw R t, ∀ x : raw S t, Related τ W S u x.val (e x).val := by
  apply RotationGraph.equiv hs hu
  · rintro ⟨x,hx⟩
    change ∃ y : raw R t, Related τ W S u x y.val
    unfold raw at hx
    induction hx using StarAlgebra.adjoin_induction with
    | mem x h =>
      obtain ⟨s,hs,he,i,rfl⟩ := h
      exact ⟨⟨R s i,StarAlgebra.subset_adjoin ℂ
        {z | ∃ a, 0 ≤ a ∧ a ≤ t ∧ ∃ j, R a j = z} ⟨s,hs,he,i,rfl⟩⟩,hr s hs i⟩
    | algebraMap r =>
      exact ⟨⟨_,(raw R t).algebraMap_mem r⟩,JointRotation.base ((W 0).algebraMap_mem r)⟩
    | star _ _ h =>
      obtain ⟨y,e⟩ := h
      exact ⟨star y,e.adj⟩
    | add _ _ _ _ h k =>
      obtain ⟨y,e⟩ := h
      obtain ⟨z,d⟩ := k
      exact ⟨y+z,e.add d⟩
    | mul _ _ _ _ h k =>
      obtain ⟨y,e⟩ := h
      obtain ⟨z,d⟩ := k
      exact ⟨y*z,e.mul d⟩
  · rintro ⟨x,hx⟩
    change ∃ y : raw S t, Related τ W S u y.val x
    unfold raw at hx
    induction hx using StarAlgebra.adjoin_induction with
    | mem x h =>
      obtain ⟨s,hs,he,i,rfl⟩ := h
      exact ⟨⟨S s i,StarAlgebra.subset_adjoin ℂ
        {z | ∃ a, 0 ≤ a ∧ a ≤ t ∧ ∃ j, S a j = z} ⟨s,hs,he,i,rfl⟩⟩,hr s hs i⟩
    | algebraMap r =>
      exact ⟨⟨_,(raw S t).algebraMap_mem r⟩,JointRotation.base ((W 0).algebraMap_mem r)⟩
    | star _ _ h =>
      obtain ⟨y,e⟩ := h
      exact ⟨star y,e.adj⟩
    | add _ _ _ _ h k =>
      obtain ⟨y,e⟩ := h
      obtain ⟨z,d⟩ := k
      exact ⟨y+z,e.add d⟩
    | mul _ _ _ _ h k =>
      obtain ⟨y,e⟩ := h
      obtain ⟨z,d⟩ := k
      exact ⟨y*z,e.mul d⟩

theorem trace_equiv (hs : IncrementLaw.Law τ.positiveMap.toLinearMap W S)
    (hu : ∀ t ≥ 0, ∀ i, (u t i : A) ∈ W t)
    (hr : ∀ t ≥ 0, ∀ i, Related τ W S u (S t i) (R t i)) (t : ℝ) :
    ∃ e : raw S t ≃⋆ₐ[ℂ] raw R t, ∀ x : raw S t, Related τ W S u x.val (e x).val ∧
      τ.positiveMap (e x).val = τ.positiveMap x.val := by
  obtain ⟨e,h⟩ := equiv hs hu hr t
  exact ⟨e,fun x => ⟨h x,(h x).trace hs hu⟩⟩

end
end Microstates.RawRotation
