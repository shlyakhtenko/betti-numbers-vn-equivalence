import Mathlib.GroupTheory.ResiduallyFinite
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite

/-! Local finite models in the proof of Theorem 5.1. The maps are total, with conditions on the requested table only. -/

namespace Microstates.LocalModels

open Filter

universe u

/-- A local embedding preserves every product whose three entries belong to the sample. -/
def Models {G H : Type u} [Group G] [Group H] (s : Set G) (f : G → H) : Prop :=
  s.InjOn f ∧ ∀ x ∈ s, ∀ y ∈ s, x * y ∈ s → f (x * y) = f x * f y

/-- Every finite multiplication table embeds in a finite group. -/
def LEF (G : Type u) [Group G] : Prop :=
  ∀ s : Set G, s.Finite → ∃ (H : Type u) (_ : Group H) (_ : Finite H) (f : G → H), Models s f

variable {G H : Type u} [Group G] [Group H]

/-- Finitely many distinct pairs can be separated by a *single* finite quotient. -/
theorem finite_quotient [Group.ResiduallyFinite H] (s : Set H) (hs : s.Finite) :
    ∃ N : FiniteIndexNormalSubgroup H, s.InjOn (QuotientGroup.mk' N.toSubgroup) := by
  letI : Nonempty (FiniteIndexNormalSubgroup H) := ⟨⟨⊤, inferInstance, inferInstance⟩⟩
  suffices h : ∀ᶠ N : FiniteIndexNormalSubgroup H in atBot, ∀ x ∈ s, ∀ y ∈ s,
      (QuotientGroup.mk' N.toSubgroup) x = (QuotientGroup.mk' N.toSubgroup) y → x = y by
    obtain ⟨N, hN⟩ := h.exists
    exact ⟨N, fun x hx y hy => hN x hx y hy⟩
  apply hs.eventually_all.mpr
  intro x _
  apply hs.eventually_all.mpr
  intro y _
  by_cases h : x = y
  · exact Eventually.of_forall fun _ _ => h
  obtain ⟨K, hK⟩ := Group.exists_finiteIndexNormalSubgroup_of_residuallyFinite x y h
  filter_upwards [eventually_le_atBot K] with N hN hxy
  exact False.elim (hK (QuotientGroup.eq.mpr (hN (QuotientGroup.eq.mp hxy))))

/-- To be LEF it is enough to realize finite tables in residually finite groups. -/
theorem of_residually_finite_models
    (h : ∀ s : Set G, s.Finite →
      ∃ (H : Type u) (_ : Group H) (_ : Group.ResiduallyFinite H) (f : G → H), Models s f) :
    LEF G := by
  intro s hs
  obtain ⟨H, H₁, H₂, f, hf, hm⟩ := h s hs
  obtain ⟨N, hN⟩ := finite_quotient _ (hs.image f)
  let π := QuotientGroup.mk' N.toSubgroup
  refine ⟨H ⧸ N.toSubgroup, inferInstance, inferInstance, π ∘ f,
    hN.comp hf (Set.mapsTo_image f s), ?_⟩
  intro x hx y hy hxy
  simp only [Function.comp_apply, hm x hx y hy hxy, map_mul]

/-- The local-model argument for Γ. Each element lies in some term of the nested union. -/
theorem of_increasing_union (A : ℕ → Subgroup G) (mono : Monotone A)
    (cover : ∀ x, ∃ n, x ∈ A n) (rf : ∀ n, Group.ResiduallyFinite (A n)) : LEF G := by
  classical
  apply of_residually_finite_models
  intro s hs
  have h : ∀ᶠ n in atTop, ∀ x ∈ s, x ∈ A n := by
    apply hs.eventually_all.mpr
    intro x _
    obtain ⟨n, hn⟩ := cover x
    exact (eventually_ge_atTop n).mono fun _ hij => mono hij hn
  obtain ⟨n, hn⟩ := h.exists
  let f (x : G) : A n := if hx : x ∈ A n then ⟨x, hx⟩ else 1
  have val (x : G) (hx : x ∈ s) : (f x : G) = x := by simp [f, hn x hx]
  refine ⟨A n, inferInstance, rf n, f, ?_, ?_⟩
  · intro x hx y hy hxy
    exact (val x hx).symm.trans ((congrArg Subtype.val hxy).trans (val y hy))
  · intro x hx y hy hxy
    apply Subtype.ext
    rw [val _ hxy, Subgroup.coe_mul, val x hx, val y hy]

end Microstates.LocalModels
