import Microstates.Betti

namespace Microstates.SymmetricGenerators
variable (G : Type) [Group G] [Group.FG G]

theorem exists_tuple : ∃ m : ℕ, ∃ q : FreeGroup (Fin m) →* G,
    Function.Surjective q ∧ ∀ i, ∃ j, q (FreeGroup.of j) = (q (FreeGroup.of i))⁻¹ := by
  classical
  obtain ⟨S,hS,fin⟩ := Group.fg_iff.mp (inferInstance : Group.FG G)
  let T := S ∪ (fun g : G => g⁻¹) '' S
  letI := (fin.union (fin.image (fun g : G => g⁻¹))).fintype
  let e : T ≃ Fin (Fintype.card T) := Fintype.equivFin T
  let f := fun i => (e.symm i).val
  refine ⟨_,FreeGroup.lift f,?_,?_⟩
  · rw [← MonoidHom.range_eq_top, FreeGroup.range_lift_eq_closure]
    apply top_unique
    rw [← hS]
    apply Subgroup.closure_mono
    intro g hg
    exact ⟨e ⟨g,Or.inl hg⟩,by simp [f]⟩
  intro i
  have h : (f i)⁻¹ ∈ T := by
    have hi : f i ∈ T := (e.symm i).property
    rcases hi with h|⟨g,hg,he⟩
    · exact Or.inr ⟨_,h,rfl⟩
    exact Or.inl (by rw [← he];simpa)
  exact ⟨e ⟨_,h⟩,by simp [f]⟩

end Microstates.SymmetricGenerators
