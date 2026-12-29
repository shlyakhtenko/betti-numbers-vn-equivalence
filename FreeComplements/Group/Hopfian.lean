import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.ResiduallyFinite

namespace FreeComplements

variable {I G H : Type*} [Group G] [Group H]
theorem finite_freeGroup_hom [Finite I] [Finite H] : Finite (FreeGroup I →* H) := by
  apply Finite.of_injective (fun f : FreeGroup I →* H => fun i => f (FreeGroup.of i))
  intro f g he
  exact FreeGroup.ext_hom f g (congrFun he)

theorem finite_fg_group_hom [Group.FG G] [Finite H] : Finite (G →* H) := by
  obtain ⟨A, hA, f, hf⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.mp
    (inferInstance : Group.FG G)
  letI finiteA : Finite A := hA
  letI finiteHom : Finite (FreeGroup A →* H) := finite_freeGroup_hom
  apply Finite.of_injective (fun q : G →* H => q.comp f)
  intro q r he
  exact (MonoidHom.cancel_right hf).mp he

theorem finite_hom_factors_surjective [Group.FG G] [Finite H]
    (f : G →* G) (hf : Function.Surjective f) (q : G →* H) :
    ∃ r : G →* H, r.comp f = q := by
  letI finiteHom : Finite (G →* H) := finite_fg_group_hom
  have hi : Function.Injective (fun r : G →* H => r.comp f) :=
    fun _ _ he => (MonoidHom.cancel_right hf).mp he
  exact (Finite.surjective_of_injective hi) q

theorem fg_residuallyFinite_hopfian [Group.FG G] [Group.ResiduallyFinite G]
    (f : G →* G) (hf : Function.Surjective f) : Function.Injective f := by
  apply (injective_iff_map_eq_one f).mpr
  intro g hg
  apply Group.eq_one_iff_forall_finiteIndexNormalSubroup g
  intro N
  obtain ⟨r, hr⟩ := finite_hom_factors_surjective f hf (QuotientGroup.mk' N.toSubgroup)
  have he := DFunLike.congr_fun hr g
  simp only [MonoidHom.comp_apply, hg, map_one] at he
  exact (QuotientGroup.eq_one_iff g).mp he.symm
end FreeComplements
