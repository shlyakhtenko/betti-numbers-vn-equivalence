import FreeComplements.Operator.SubgroupNorm
import FreeComplements.Operator.WordSupport

/-! # Subgroup invariance of group-ring convolution injectivity -/

namespace FreeComplements
open Complementation CStarAbsorption

theorem productAmplification_injective_of {G K : Type*}
    (T : GroupHilbert G →L[ℂ] GroupHilbert G) (hT : Function.Injective T) :
    Function.Injective (productAmplification (K := K) T) := by
  intro ξ η h
  apply lp.ext
  funext w
  have ht := congrArg (fun v => productHilbertSlice v w.2) h
  have hs : productHilbertSlice ξ w.2 = productHilbertSlice η w.2 := hT ht
  exact congrArg (fun v : GroupHilbert G => v w.1) hs

noncomputable def productFiberVector {G K : Type*} (t : K) (ξ : GroupHilbert G) :
    GroupHilbert (G × K) := by
  classical
  refine ⟨fun w => if w.2 = t then ξ w.1 else 0, memℓp_gen ?_⟩
  have hi : Function.Injective (fun g : G => (g, t)) := fun _ _ h => congrArg Prod.fst h
  apply (hi.summable_iff ?_).mp
  · simpa only [Function.comp_def, if_pos rfl] using
      (lp.memℓp ξ).summable (by norm_num : 0 < (2 : ENNReal).toReal)
  · rintro ⟨g, k⟩ hn
    have hk : k ≠ t := fun h => hn ⟨g, by simp [h]⟩
    simp [hk]

theorem productFiberVector_apply {G K : Type*} (t : K) (ξ : GroupHilbert G) (g : G) :
    productFiberVector t ξ (g, t) = ξ g := by
  simp [productFiberVector]

theorem productFiberVector_injective {G K : Type*} (t : K) :
    Function.Injective (productFiberVector (G := G) t) := by
  intro ξ η h
  apply lp.ext
  funext g
  simpa only [productFiberVector_apply] using
    congrArg (fun v : GroupHilbert (G × K) => v (g, t)) h

theorem productHilbertSlice_fiber {G K : Type*} [DecidableEq K] (t u : K) (ξ : GroupHilbert G) :
    productHilbertSlice (productFiberVector t ξ) u = if u = t then ξ else 0 := by
  classical
  apply lp.ext
  funext g
  split_ifs with h <;> simp [productHilbertSlice_apply, productFiberVector, h]
  rfl

theorem productAmplification_fiber {G K : Type*}
    (T : GroupHilbert G →L[ℂ] GroupHilbert G) (t : K) (ξ : GroupHilbert G) :
    productAmplification T (productFiberVector t ξ) = productFiberVector t (T ξ) := by
  classical
  apply lp.ext
  funext w
  simp only [productAmplification_apply, productHilbertSlice_fiber]
  split_ifs with h <;> simp [productFiberVector, h]
  rfl

theorem productAmplification_injective_iff {G K : Type*}
    (T : GroupHilbert G →L[ℂ] GroupHilbert G) (t : K) :
    Function.Injective (productAmplification (K := K) T) ↔ Function.Injective T := by
  constructor
  · intro h ξ η he
    apply productFiberVector_injective t
    apply h
    rw [productAmplification_fiber, productAmplification_fiber, he]
  · exact productAmplification_injective_of T

variable {G : Type*} [Group G]

theorem subgroup_regular_sum_injective_iff (H : Subgroup G) {J : Type*}
    (s : Finset J) (a : J → H) (c : J → ℂ) :
    Function.Injective
      (∑ j ∈ s, c j • leftRegularOperator (a j : G) : GroupHilbert G →L[ℂ] GroupHilbert G) ↔
      Function.Injective
        (∑ j ∈ s, c j • leftRegularOperator (a j) : GroupHilbert H →L[ℂ] GroupHilbert H) := by
  let T := ∑ j ∈ s, c j • leftRegularOperator (a j)
  let A := ∑ j ∈ s, c j • leftRegularOperator (a j : G)
  have hi : Function.Injective A ↔
      Function.Injective (productAmplification (K := SubgroupOrbit H) T) := by
    constructor
    · intro h ξ η he
      obtain ⟨v, rfl⟩ := (subgroupHilbertSplit H).surjective ξ
      obtain ⟨w, rfl⟩ := (subgroupHilbertSplit H).surjective η
      apply congrArg (subgroupHilbertSplit H)
      apply h
      apply (subgroupHilbertSplit H).injective
      simpa only [A, subgroupHilbertSplit_finite_sum, T] using he
    · intro h ξ η he
      apply (subgroupHilbertSplit H).injective
      apply h
      simpa only [A, subgroupHilbertSplit_finite_sum, T] using congrArg (subgroupHilbertSplit H) he
  exact hi.trans (productAmplification_injective_iff T (Quotient.mk'' (1 : G)))

noncomputable def groupRingConvolution (p : G →₀ ℂ) : GroupHilbert G →L[ℂ] GroupHilbert G :=
  p.sum (fun g c => c • leftRegularOperator g)

theorem groupRingConvolution_mapDomain {L : Type*} (f : L → G) (p : L →₀ ℂ) :
    groupRingConvolution (p.mapDomain f) = p.sum (fun l c => c • leftRegularOperator (f l)) := by
  exact Finsupp.sum_mapDomain_index (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)

theorem subgroup_groupRingConvolution_injective_iff (H : Subgroup G) (p : H →₀ ℂ) :
    Function.Injective (groupRingConvolution (p.mapDomain H.subtype)) ↔
      Function.Injective (groupRingConvolution p) := by
  rw [groupRingConvolution_mapDomain]
  exact subgroup_regular_sum_injective_iff H p.support id p

omit [Group G] in
theorem finiteConvolution_eq_groupRingConvolution {I : Type*} [DecidableEq I]
    (p : FreeGroup I →₀ ℂ) : finiteConvolution p = groupRingConvolution p := rfl

end FreeComplements
