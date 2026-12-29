import FreeComplements.Group.ResidualFiniteness
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
/-! Finite-rank bounds and freeness of noncommuting pairs in actual free groups. -/

namespace FreeComplements
variable {I J : Type*}
/-- A finite-rank free group cannot surject onto a free group of larger rank. -/
theorem freeGroup_rank_le_of_surjective [Finite I] (f : FreeGroup I →* FreeGroup J)
    (hf : Function.Surjective f) : Finite J ∧ Nat.card J ≤ Nat.card I := by
  let C := Multiplicative (ZMod 2)
  let r : (J → C) → (I → C) := fun q i => FreeGroup.lift q (f (FreeGroup.of i))
  have hr : Function.Injective r := by
    intro q s he
    apply FreeGroup.lift.injective
    apply (MonoidHom.cancel_right hf).mp
    apply FreeGroup.ext_hom
    exact congrFun he
  letI finiteFunctions : Finite (J → C) := Finite.of_injective r hr
  have hJ : Finite J := by
    apply Finite.of_not_infinite
    intro hInf
    letI infiniteJ : Infinite J := hInf
    exact not_finite (J → C)
  letI finiteJ : Finite J := hJ
  refine ⟨hJ, ?_⟩
  have hc := Nat.card_le_card_of_injective r hr
  rw [Nat.card_fun, Nat.card_fun] at hc
  have hC : Nat.card C = 2 := by simp [C, Nat.card_eq_fintype_card]
  rw [hC] at hc
  exact (pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp hc

open scoped IsMulCommutative in
/-- A free group on at most one generator is commutative. -/
theorem freeGroup_commute_of_subsingleton [Subsingleton J] (x y : FreeGroup J) : Commute x y := by
  rcases isEmpty_or_nonempty J with hJ | hJ
  · letI emptyJ : IsEmpty J := hJ
    exact Subsingleton.elim _ _
  · letI uniqueJ : Unique J := ⟨⟨Classical.choice hJ⟩, fun _ => Subsingleton.elim _ _⟩
    exact mul_comm _ _

/-- A noncommuting pair forces the free rank to be at least two. -/
theorem freeGroup_two_le_rank_of_not_commute [Finite J] {x y : FreeGroup J}
    (hxy : ¬ Commute x y) : 2 ≤ Nat.card J := by
  by_contra h
  letI smallJ : Subsingleton J := Finite.card_le_one_iff_subsingleton.mp (by omega)
  exact hxy (freeGroup_commute_of_subsingleton x y)

/-- A surjection from rank two with noncommuting generator images is injective. -/
theorem freeGroup_bool_surjective_injective (f : FreeGroup Bool →* FreeGroup J)
    (hf : Function.Surjective f)
    (hxy : ¬ Commute (f (FreeGroup.of true)) (f (FreeGroup.of false))) :
    Function.Injective f := by
  obtain ⟨hJ, hcard⟩ := freeGroup_rank_le_of_surjective f hf
  letI finiteJ : Finite J := hJ
  have hlo := freeGroup_two_le_rank_of_not_commute hxy
  have hbool : Nat.card Bool = 2 := by simp [Nat.card_eq_fintype_card]
  have heq : Nat.card J = Nat.card Bool := by omega
  letI fintypeJ : Fintype J := Fintype.ofFinite J
  let e : FreeGroup J ≃* FreeGroup Bool := FreeGroup.freeGroupCongr
    (Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using heq))
  have hin := finite_freeGroup_hopfian (e.toMonoidHom.comp f) (e.surjective.comp hf)
  exact fun a b h => hin (congrArg e h)

/-- A map from rank two to any free group is injective when its generator images do not commute. -/
theorem freeGroup_pair_hom_injective (f : FreeGroup Bool →* FreeGroup I)
    (hxy : ¬ Commute (f (FreeGroup.of true)) (f (FreeGroup.of false))) :
    Function.Injective f := by
  let e := IsFreeGroup.toFreeGroup f.range
  let q := e.toMonoidHom.comp f.rangeRestrict
  have hq : Function.Surjective q := e.surjective.comp f.rangeRestrict_surjective
  have hqc : ¬ Commute (q (FreeGroup.of true)) (q (FreeGroup.of false)) := by
    intro hc
    exact hxy ((Commute.of_map e.injective hc).map f.range.subtype)
  exact fun a b hab => freeGroup_bool_surjective_injective q hq hqc
    (congrArg e (Subtype.ext hab))

/-- The actual evaluation map on any noncommuting pair is injective. -/
theorem freeGroup_pair_lift_injective {x y : FreeGroup I} (hxy : ¬ Commute x y) :
    Function.Injective (FreeGroup.lift (fun b : Bool => cond b x y)) := by
  apply freeGroup_pair_hom_injective
  simpa using hxy
end FreeComplements
