import Mathlib.Tactic.Abel
import Microstates.Cocycle
import FreeComplements.Group.RegularCocycle
import Complementation.Operator.TraceCoefficients

/-! The regular action and coefficient conventions of §§2.1–3.
The action is local to this module to avoid creating a global instance on lp. -/
namespace Microstates.Regular
open Complementation FreeComplements groupCohomology

variable {G F : Type*} [Group G]

noncomputable local instance regularAction : DistribMulAction G (GroupHilbert G) where
  smul g x := leftRegular g x
  one_smul := leftRegular_one
  mul_smul := leftRegular_mul
  smul_add g := map_add (leftRegular g)
  smul_zero g := map_zero (leftRegular g)

local instance regularComm : SMulCommClass G ℂ (GroupHilbert G) where
  smul_comm g a x := (leftRegular g).map_smul a x

theorem cocycle_iff (c : G → GroupHilbert G) : IsCocycle₁ c ↔ IsRegularCocycle c := by
  unfold IsCocycle₁ IsRegularCocycle
  constructor
  · intro h g k
    rw [h, add_comm]
    rfl
  · intro h g k
    rw [h, add_comm]
    rfl

/-- The actual regular-representation kernel in (2.2). -/
theorem regular_kernel (q : FreeGroup F →* G) (hq : Function.Surjective q)
    (rels : Set (FreeGroup F)) (hker : q.ker = Subgroup.normalClosure rels)
    (x : F → GroupHilbert G) :
    x ∈ LinearMap.ker (Cocycle.jacobian q ℂ rels) ↔
      ∃! c : G → GroupHilbert G, IsRegularCocycle c ∧ ∀ i, c (q (FreeGroup.of i)) = x i := by
  rw [Cocycle.mem_ker_jacobian_iff q x ℂ hq rels hker]
  simp only [cocycle_iff]

omit [Group G] in
theorem square_sum (x : GroupHilbert G) : HasSum (fun g => ‖x g‖ ^ 2) (‖x‖ ^ 2) := by
  simpa using lp.hasSum_norm (by norm_num : 0 < (2 : ENNReal).toReal) x

/-- A fixed vector would have constant coefficients. -/
theorem fixed_eq_zero [Infinite G] (x : GroupHilbert G)
    (h : ∀ g : G, leftRegular g x = x) : x = 0 := by
  have hx (g : G) : x g = x 1 := by
    simpa [leftRegular_apply] using (congrArg (fun f : GroupHilbert G => f g) (h g)).symm
  have hs : Summable (fun _ : G => ‖x 1‖ ^ 2) :=
    (square_sum x).summable.congr fun g => by rw [hx g]
  have h0 := (summable_const_iff _).mp hs
  have he : x 1 = 0 := by simpa using h0
  exact lp.ext (funext fun g => (hx g).trans he)

/-- Injectivity of the coboundary map on a generating tuple for infinite G. -/
theorem coboundary_injective [Infinite G] (q : FreeGroup F →* G)
    (hq : Function.Surjective q) :
    Function.Injective (fun x : GroupHilbert G => fun i => leftRegular (q (FreeGroup.of i)) x - x) := by
  intro x y h
  apply sub_eq_zero.mp
  apply fixed_eq_zero
  intro g
  obtain ⟨w, rfl⟩ := hq g
  induction w using FreeGroup.induction_on with
  | C1 => rw [map_one, leftRegular_one]
  | of i =>
    have hi := congrFun h i
    dsimp only at hi
    rw [map_sub]
    rw [sub_eq_iff_eq_add.mp hi]
    abel
  | inv_of i ih =>
    apply (leftRegular (q (FreeGroup.of i))).injective
    rw [← leftRegular_mul, map_inv, mul_inv_cancel, leftRegular_one, ih]
  | mul a b ha hb => rw [map_mul, leftRegular_mul, hb, ha]

/-- Parseval with the actual group trace at the identity. -/
theorem trace_coefficients (x : (groupVonNeumannAlgebra G).toStarSubalgebra) :
    HasSum (fun g => ‖x.val (groupDelta (1 : G)) g‖ ^ 2)
      (groupVectorFunctional (star x.val * x.val)).re := by
  rw [groupVectorFunctional_square_re]
  exact square_sum _

/-- Both identities in (3.1) for a single regular cocycle. -/
theorem inverse_and_distance {c : G → GroupHilbert G} (hc : IsRegularCocycle c) (g h : G) :
    c g⁻¹ (g⁻¹ * h) = -c g h ∧ ‖c (g⁻¹ * h)‖ ^ 2 = ‖c h - c g‖ ^ 2 := by
  constructor
  · rw [regularCocycle_inv hc]
    change -(leftRegular g⁻¹ (c g) (g⁻¹ * h)) = _
    simp [leftRegular_apply]
  · rw [hc, regularCocycle_inv hc, neg_add_eq_sub, ← map_sub, LinearIsometryEquiv.norm_map]

end Microstates.Regular
