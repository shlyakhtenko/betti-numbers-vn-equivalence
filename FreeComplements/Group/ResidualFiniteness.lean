import Mathlib.Logic.Equiv.Fintype
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Data.List.Infix
import Mathlib.GroupTheory.Perm.Basic
import FreeComplements.Group.Hopfian

namespace FreeComplements

variable {G : Type*} [Group G]
def finiteMulPartial (S : Set G) (a : G) :
    {x : S // a * (x : G) ∈ S} ≃ {y : S // a⁻¹ * (y : G) ∈ S} where
  toFun x := ⟨⟨a * (x.val : G), x.property⟩, by simp⟩
  invFun y := ⟨⟨a⁻¹ * (y.val : G), y.property⟩, by simp⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    simp
  right_inv y := by
    apply Subtype.ext
    apply Subtype.ext
    simp

noncomputable def finiteMulPerm (S : Set G) [Finite S] (a : G) : Equiv.Perm S := by
  classical
  exact (finiteMulPartial S a).extendSubtype

theorem finiteMulPerm_apply (S : Set G) [Finite S] (a : G) (x : S)
    (hx : a * (x : G) ∈ S) : ((finiteMulPerm S a) x : G) = a * (x : G) := by
  classical
  rw [finiteMulPerm, Equiv.extendSubtype_apply_of_mem _ x hx]
  rfl

theorem finiteMulPerm_symm_apply (S : Set G) [Finite S] (a : G) (x : S)
    (hx : a⁻¹ * (x : G) ∈ S) : ((finiteMulPerm S a).symm x : G) = a⁻¹ * (x : G) := by
  have he : finiteMulPerm S a ⟨a⁻¹ * (x : G), hx⟩ = x := by
    apply Subtype.ext
    rw [finiteMulPerm_apply S a _ (by simp)]
    simp
  have hi := congrArg (fun y : S => ((finiteMulPerm S a).symm y : G)) he
  simpa only [Equiv.symm_apply_apply] using hi.symm

variable {I : Type*}
noncomputable def finiteFreePerm (S : Set (FreeGroup I)) [Finite S] :
    FreeGroup I →* Equiv.Perm S := FreeGroup.lift (fun i => finiteMulPerm S (FreeGroup.of i))

theorem finiteFreePerm_letter (S : Set (FreeGroup I)) [Finite S] (a : I × Bool) (x : S)
    (hx : FreeGroup.mk [a] * (x : FreeGroup I) ∈ S) :
    ((finiteFreePerm S (FreeGroup.mk [a])) x : FreeGroup I) =
      FreeGroup.mk [a] * (x : FreeGroup I) := by
  rcases a with ⟨i, b⟩
  cases b
  · change (((finiteFreePerm S) ((FreeGroup.of i)⁻¹)) x : FreeGroup I) =
      (FreeGroup.of i)⁻¹ * (x : FreeGroup I)
    rw [map_inv, finiteFreePerm, FreeGroup.lift_apply_of]
    exact finiteMulPerm_symm_apply S (FreeGroup.of i) x hx
  · change (((finiteFreePerm S) (FreeGroup.of i)) x : FreeGroup I) =
      FreeGroup.of i * (x : FreeGroup I)
    rw [finiteFreePerm, FreeGroup.lift_apply_of]
    exact finiteMulPerm_apply S (FreeGroup.of i) x hx

theorem finiteFreePerm_word (S : Set (FreeGroup I)) [Finite S]
    (L : List (I × Bool)) (x : S)
    (hL : ∀ T, T <:+ L → FreeGroup.mk T * (x : FreeGroup I) ∈ S) :
    ((finiteFreePerm S (FreeGroup.mk L)) x : FreeGroup I) =
      FreeGroup.mk L * (x : FreeGroup I) := by
  induction L with
  | nil => simp [← FreeGroup.one_eq_mk]
  | cons a L ih =>
    have hT : ∀ T, T <:+ L → FreeGroup.mk T * (x : FreeGroup I) ∈ S := by
      intro T ht
      exact hL T (ht.trans (List.suffix_cons a L))
    have hm : FreeGroup.mk (a :: L) = FreeGroup.mk [a] * FreeGroup.mk L := by
      rw [FreeGroup.mul_mk]
      rfl
    rw [hm, map_mul, Equiv.Perm.mul_apply]
    have ha : FreeGroup.mk [a] *
        (((finiteFreePerm S) (FreeGroup.mk L)) x : FreeGroup I) ∈ S := by
      rw [ih hT, ← mul_assoc, ← hm]
      exact hL _ (List.suffix_refl _)
    rw [finiteFreePerm_letter S a _ ha, ih hT, mul_assoc]

theorem freeGroup_residuallyFinite (I : Type*) : Group.ResiduallyFinite (FreeGroup I) := by
  classical
  apply Group.residuallyFinite_of_forall_exists_finite_monoidHom
  intro g hg
  let S : Set (FreeGroup I) := ↑(g.toWord.tails.map FreeGroup.mk).toFinset
  have hfinite : S.Finite := Finset.finite_toSet _
  letI finiteS : Finite S := hfinite.to_subtype
  have hmem (T : List (I × Bool)) (hT : T <:+ g.toWord) : FreeGroup.mk T ∈ S := by
    change FreeGroup.mk T ∈ (g.toWord.tails.map FreeGroup.mk).toFinset
    simp only [List.mem_toFinset, List.mem_map]
    exact ⟨T, (List.mem_tails T g.toWord).mpr hT, rfl⟩
  have h1 : (1 : FreeGroup I) ∈ S := by
    simpa only [← FreeGroup.one_eq_mk] using hmem [] List.nil_suffix
  refine ⟨Equiv.Perm S, inferInstance, inferInstance, finiteFreePerm S, ?_⟩
  intro he
  have hv := finiteFreePerm_word S g.toWord ⟨1, h1⟩
    (fun T hT => by simpa only [mul_one] using hmem T hT)
  rw [FreeGroup.mk_toWord, he] at hv
  exact hg (by simpa only [Equiv.Perm.one_apply, mul_one] using hv.symm)

theorem finite_freeGroup_hopfian [Finite I] (f : FreeGroup I →* FreeGroup I)
    (hf : Function.Surjective f) : Function.Injective f := by
  letI residual : Group.ResiduallyFinite (FreeGroup I) := freeGroup_residuallyFinite I
  exact fg_residuallyFinite_hopfian f hf
end FreeComplements
