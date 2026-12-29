import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# Cocycles on a presented group (Section 2.1)

The action on the coefficients may be any additive action, including the left regular action.
A tuple on the generators lifts to an affine action of the free group. Its translation part
gives the row in (2.1). The affine action descends exactly when that part kills the relators.
-/

namespace Microstates.Cocycle

open groupCohomology

variable {F G E : Type*} [Group G] [AddCommGroup E] [DistribMulAction G E]

/-- Express the action on the additive group multiplicatively for the semidirect product. -/
private def action (G E : Type*) [Group G] [AddCommGroup E] [DistribMulAction G E] :
    G →* MulAut (Multiplicative E) :=
  (MulAutMultiplicative E).symm.toMonoidHom.comp (DistribMulAction.toAddAut G E)

variable (q : FreeGroup F →* G) (ξ : F → E)

private def affine : FreeGroup F →* Multiplicative E ⋊[action G E] G :=
  FreeGroup.lift (fun i ↦ ⟨Multiplicative.ofAdd (ξ i), q (FreeGroup.of i)⟩)

private theorem affine_right (w : FreeGroup F) : (affine q ξ w).right = q w := by
  have h : SemidirectProduct.rightHom.comp (affine q ξ) = q := by
    apply FreeGroup.ext_hom
    intro i
    rw [MonoidHom.comp_apply, affine, FreeGroup.lift_apply_of]
    rfl
  exact DFunLike.congr_fun h w

/-- The translation part of the free lift, evaluated on an arbitrary signed word. -/
def fox (w : FreeGroup F) : E := (affine q ξ w).left.toAdd

@[simp]
theorem fox_of (i : F) : fox q ξ (FreeGroup.of i) = ξ i := by
  rw [fox, affine, FreeGroup.lift_apply_of]
  rfl

theorem fox_mul (v w : FreeGroup F) :
    fox q ξ (v * w) = fox q ξ v + q v • fox q ξ w := by
  rw [fox, map_mul, SemidirectProduct.mul_left, affine_right]
  rfl

/-- Formula (2.1), with a zero-based list of letters. The empty prefix acts by the identity. -/
theorem fox_word (w : List F) :
    fox q ξ (w.map FreeGroup.of).prod =
      ∑ i : Fin w.length, q ((w.take i.val).map FreeGroup.of).prod • ξ (w.get i) := by
  induction w with
  | nil => simp [fox]
  | cons a w ih =>
    rw [List.map_cons, List.prod_cons, fox_mul, fox_of, ih, Finset.smul_sum]
    change _ = ∑ i : Fin (w.length + 1),
      q (((a :: w).take i.val).map FreeGroup.of).prod • ξ ((a :: w).get i)
    rw [Fin.sum_univ_succ]
    simp [Fin.succ, mul_smul]

/-- A cocycle is determined on the image of the free group by its generator values. -/
theorem pullback_eq_fox {b : G → E} (hb : IsCocycle₁ b)
    (hξ : ∀ i, b (q (FreeGroup.of i)) = ξ i) (w : FreeGroup F) :
    b (q w) = fox q ξ w := by
  let graph : G →* Multiplicative E ⋊[action G E] G :=
    { toFun := fun x ↦ ⟨Multiplicative.ofAdd (b x), x⟩
      map_one' := SemidirectProduct.ext (congrArg Multiplicative.ofAdd
        (map_one_of_isCocycle₁ hb)) rfl
      map_mul' := fun x y ↦ SemidirectProduct.ext (congrArg Multiplicative.ofAdd
        ((hb x y).trans (add_comm _ _))) rfl }
  have h : graph.comp q = affine q ξ := by
    apply FreeGroup.ext_hom
    intro i
    rw [MonoidHom.comp_apply, affine, FreeGroup.lift_apply_of]
    exact SemidirectProduct.ext (congrArg Multiplicative.ofAdd (hξ i)) rfl
  exact congrArg (fun z ↦ z.left.toAdd) (DFunLike.congr_fun h w)

/-- Formula (2.2) at the level of generator tuples. Every tuple satisfying the relator
equations extends to exactly one cocycle. No finiteness assumptions on the presentation
or on the coefficient group are necessary. -/
theorem extends_iff (hq : Function.Surjective q) (rels : Set (FreeGroup F))
    (hker : q.ker = Subgroup.normalClosure rels) :
    (∃! b : G → E, IsCocycle₁ b ∧ ∀ i, b (q (FreeGroup.of i)) = ξ i) ↔
      ∀ w ∈ rels, fox q ξ w = 0 := by
  have hq1 : ∀ w ∈ rels, q w = 1 := by
    intro w hw
    rw [← MonoidHom.mem_ker, hker]
    exact Subgroup.subset_normalClosure hw
  constructor
  · rintro ⟨b, ⟨hb, hξ⟩, _⟩ w hw
    rw [← pullback_eq_fox q ξ hb hξ, hq1 w hw, map_one_of_isCocycle₁ hb]
  intro hz
  have hle : q.ker ≤ (affine q ξ).ker := by
    rw [hker]
    apply Subgroup.normalClosure_le_normal
    intro w hw
    apply MonoidHom.mem_ker.mpr
    exact SemidirectProduct.ext (congrArg Multiplicative.ofAdd (hz w hw))
      ((affine_right q ξ w).trans (hq1 w hw))
  let B := q.liftOfSurjective hq ⟨affine q ξ, hle⟩
  let b : G → E := fun g ↦ (B g).left.toAdd
  have hb (w : FreeGroup F) : b (q w) = fox q ξ w := by
    have eq : B (q w) = affine q ξ w :=
      q.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hq) ⟨_, hle⟩ w
    exact congrArg (fun z ↦ z.left.toAdd) eq
  refine ⟨b, ⟨?_, ?_⟩, ?_⟩
  · intro x y
    obtain ⟨v, rfl⟩ := hq x
    obtain ⟨w, rfl⟩ := hq y
    rw [← map_mul, hb, hb, hb, fox_mul, add_comm]
  · intro i
    rw [hb, fox_of]
  · rintro b' ⟨hb', hξ⟩
    funext x
    obtain ⟨w, rfl⟩ := hq x
    rw [hb, pullback_eq_fox q ξ hb' hξ]

@[simp]
theorem fox_one : fox q ξ 1 = 0 := by simp [fox]

theorem fox_inv (w : FreeGroup F) : fox q ξ w⁻¹ = -(q w⁻¹ • fox q ξ w) := by
  exact eq_neg_of_add_eq_zero_left (by rw [← fox_mul, inv_mul_cancel, fox_one])

section Linear

variable (𝕜 : Type*) [Semiring 𝕜] [Module 𝕜 E] [SMulCommClass G 𝕜 E]

/-- The relator matrix in (2.2), viewed as a linear map on coefficient tuples. -/
def jacobian (rels : Set (FreeGroup F)) : (F → E) →ₗ[𝕜] (rels → E) where
  toFun x w := fox q x w
  map_add' x y := by
    funext w
    change fox q (x + y) w.val = fox q x w.val + fox q y w.val
    generalize w.val = v
    induction v with
    | C1 => simp
    | of => simp
    | inv_of a ih => simp only [fox_inv, ih, smul_add, neg_add]
    | mul a b ha hb => simp only [fox_mul, ha, hb, smul_add, add_add_add_comm]
  map_smul' c x := by
    funext w
    change fox q (c • x) w.val = c • fox q x w.val
    generalize w.val = v
    induction v with
    | C1 => simp
    | of => simp
    | inv_of a ih => simp only [fox_inv, ih, smul_comm (q _) c, smul_neg]
    | mul a b ha hb => simp only [fox_mul, ha, hb, smul_add, smul_comm (q _) c]

/-- The kernel of the relator matrix consists precisely of restrictions of cocycles. -/
theorem mem_ker_jacobian_iff (hq : Function.Surjective q) (rels : Set (FreeGroup F))
    (hker : q.ker = Subgroup.normalClosure rels) :
    ξ ∈ LinearMap.ker (jacobian q 𝕜 rels) ↔
      ∃! b : G → E, IsCocycle₁ b ∧ ∀ i, b (q (FreeGroup.of i)) = ξ i := by
  rw [LinearMap.mem_ker, extends_iff q ξ hq rels hker]
  exact ⟨fun h w hw ↦ congrFun h ⟨w, hw⟩, fun h ↦ funext fun w ↦ h w w.property⟩

end Linear

end Microstates.Cocycle
