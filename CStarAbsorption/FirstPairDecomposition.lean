import CStarAbsorption.FreeWordCancellation

/-! # Splitting an identity word at the partner of its first letter -/
namespace CStarAbsorption
variable {I : Type*}

theorem reduction_to_singleton_split (l : List (I × Bool)) (x : I × Bool)
    (h : FreeGroup.Red l [x]) :
    ∃ u v, l = u ++ x :: v ∧ FreeGroup.Red u [] ∧ FreeGroup.Red v [] := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], [], rfl, FreeGroup.Red.refl, FreeGroup.Red.refl⟩
  | @head a c hstep htail ih =>
    obtain ⟨u,v,he,hu,hv⟩ := ih
    cases hstep with
    | @not u0 v0 i s =>
      rcases List.append_eq_append_iff.mp he with ⟨w, huw, hv0⟩ | ⟨w, hu0, hxv⟩
      · subst u
        subst v0
        refine ⟨u0 ++ (i,s) :: (i,!s) :: w, v, ?_, ?_, hv⟩
        · simp [List.append_assoc]
        · exact FreeGroup.Red.trans FreeGroup.Red.Step.not.to_red hu
      · cases w with
        | nil =>
          simp only [List.append_nil, List.nil_append] at hu0 hxv
          subst u0
          subst v0
          refine ⟨u ++ [(i,s),(i,!s)], v, ?_, ?_, hv⟩
          · simp [List.append_assoc]
          · have hs : FreeGroup.Red (u ++ [(i,s),(i,!s)]) u :=
              by simpa using (FreeGroup.Red.Step.not (L₁ := u) (L₂ := [])
                (x := i) (b := s)).to_red
            exact hs.trans hu
        | cons y w =>
          simp only [List.cons_append, List.cons.injEq] at hxv
          obtain ⟨rfl, rfl⟩ := hxv
          subst u0
          refine ⟨u, w ++ (i,s) :: (i,!s) :: v0, ?_, hu, ?_⟩
          · simp [List.append_assoc]
          · exact FreeGroup.Red.trans FreeGroup.Red.Step.not.to_red hv

theorem freeWord_first_partner (i : I) (s : Bool) (l : List (I × Bool))
    (h : FreeGroup.mk ((i,s) :: l) = 1) :
    ∃ u v, l = u ++ (i,!s) :: v ∧ FreeGroup.mk u = 1 ∧ FreeGroup.mk v = 1 := by
  obtain ⟨u, v, he, hu, hv⟩ := reduction_to_singleton_split l (i,!s)
    (FreeGroup.Red.cons_nil_iff_singleton.mp
      ((freeWord_eq_one_iff_reduces _).mp h))
  exact ⟨u, v, he, (freeWord_eq_one_iff_reduces _).mpr hu,
    (freeWord_eq_one_iff_reduces _).mpr hv⟩

end CStarAbsorption
