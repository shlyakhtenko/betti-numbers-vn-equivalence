import Microstates.Regular
import Microstates.Reality

/-!
# The closed space of tuples satisfying the relators (§2.1)

Each signed word gives a continuous row on the Hilbert direct sum over the generators.
Their common kernel is invariant under the diagonal action of the commutant and under
coordinatewise complex conjugation.
-/

namespace Microstates.RelatorSpace

open Complementation FreeComplements WithLp
attribute [local instance] Microstates.Regular.regularAction Microstates.Regular.regularComm

noncomputable section

variable {G F : Type*} [Group G] (q : FreeGroup F →* G)
  (rels : Set (FreeGroup F))

local notation "H" => PiLp 2 (fun _ : F ↦ GroupHilbert G)

/-- Every row is continuous, including those involving inverse letters. -/
theorem continuous_fox (w : FreeGroup F) :
    Continuous (fun x : H ↦ Cocycle.fox q x.ofLp w) := by
  induction w using FreeGroup.induction_on with
  | C1 => simpa only [Cocycle.fox_one] using
      (continuous_const : Continuous (fun _ : H ↦ (0 : GroupHilbert G)))
  | of i =>
    simp only [Cocycle.fox_of]
    exact PiLp.continuous_apply 2 _ i
  | inv_of i ih =>
    simp only [Cocycle.fox_inv]
    exact ((leftRegular (q (FreeGroup.of i)⁻¹)).continuous.comp ih).neg
  | mul v w hv hw =>
    simp only [Cocycle.fox_mul]
    exact hv.add ((leftRegular (q v)).continuous.comp hw)

/-- The relator operator, with product topology on the codomain for arbitrary relator sets. -/
def jacobian : H →L[ℂ] (rels → GroupHilbert G) where
  toLinearMap := (Cocycle.jacobian q ℂ rels).comp
    (WithLp.linearEquiv 2 ℂ (F → GroupHilbert G)).toLinearMap
  cont := continuous_pi fun w ↦ continuous_fox q w.val

/-- The closed subspace of generator tuples in (2.2). -/
def space : Submodule ℂ H := LinearMap.ker (jacobian q rels).toLinearMap

theorem closed : IsClosed (space q rels : Set H) := (jacobian q rels).isClosed_ker

theorem mem_iff_fox {x : H} :
    x ∈ space q rels ↔ ∀ w ∈ rels, Cocycle.fox q x.ofLp w = 0 := by
  rw [space, LinearMap.mem_ker]
  exact ⟨fun h w hw ↦ congrFun h ⟨w, hw⟩, fun h ↦ funext fun w ↦ h w w.property⟩

/-- In the case of a presentation, restriction to the generators identifies regular
cocycles with precisely this kernel. -/
theorem mem_iff (hq : Function.Surjective q) (hker : q.ker = Subgroup.normalClosure rels)
    (x : H) : x ∈ space q rels ↔
      ∃! c : G → GroupHilbert G, IsRegularCocycle c ∧ ∀ i, c (q (FreeGroup.of i)) = x i :=
  Regular.regular_kernel q hq rels hker x.ofLp

/-- An additive map intertwining the regular action intertwines every relator row. -/
theorem map_fox {A : Type*} [FunLike A (GroupHilbert G) (GroupHilbert G)]
    [AddMonoidHomClass A (GroupHilbert G) (GroupHilbert G)] (T : A)
    (hT : ∀ g : G, ∀ y : GroupHilbert G, T (g • y) = g • T y)
    (x : F → GroupHilbert G) (w : FreeGroup F) :
    Cocycle.fox q (fun i ↦ T (x i)) w = T (Cocycle.fox q x w) := by
  induction w using FreeGroup.induction_on with
  | C1 => simp
  | of => simp
  | inv_of i ih => rw [Cocycle.fox_inv, Cocycle.fox_inv, ih, map_neg, hT]
  | mul v w hv hw => rw [Cocycle.fox_mul, Cocycle.fox_mul, hv, hw, map_add, hT]

/-- Invariance does not require the relators to present the target group. -/
theorem invariant (T : GroupHilbert G →L[ℂ] GroupHilbert G)
    (hT : T ∈ Set.centralizer
      (groupStarAlgebra G : Set (GroupHilbert G →L[ℂ] GroupHilbert G)))
    {x : H} (hx : x ∈ space q rels) :
    toLp 2 (fun i ↦ T (x i)) ∈ space q rels := by
  have h (g : G) (y : GroupHilbert G) : T (g • y) = g • T y :=
    DFunLike.congr_fun (hT _ (leftRegularOperator_mem_groupStarAlgebra g)).symm y
  apply (mem_iff_fox q rels).mpr
  intro w hw
  change Cocycle.fox q (fun i ↦ T (x i)) w = 0
  rw [map_fox q T h x.ofLp w, (mem_iff_fox q rels).mp hx w hw, map_zero]

/-- Conjugating the coefficients of a tuple preserves all signed relator equations. -/
theorem invariant_conj (x : H) (hx : x ∈ space q rels) :
    Reality.conjTuple x ∈ space q rels := by
  let T : GroupHilbert G ≃+ GroupHilbert G := starAddEquiv
  have h (g : G) (y : GroupHilbert G) : T (g • y) = g • T y := rfl
  apply (mem_iff_fox q rels).mpr
  intro w hw
  change Cocycle.fox q (fun i ↦ T (x i)) w = 0
  rw [map_fox q T h x.ofLp w, (mem_iff_fox q rels).mp hx w hw, map_zero]

variable [Fintype F]

/-- Closedness supplies the projection on the finite Hilbert direct sum. -/
theorem hasProjection : (space q rels).HasOrthogonalProjection := by
  letI : CompleteSpace (space q rels) := (closed q rels).completeSpace_coe
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace _

/-- The orthogonal projection onto the relator space is real. -/
theorem projection_conjugation [(space q rels).HasOrthogonalProjection] (x : H) :
    (space q rels).starProjection (Reality.conjTuple x) =
      Reality.conjTuple ((space q rels).starProjection x) :=
  Reality.starProjection_conjTuple _ (invariant_conj q rels) x

end

end Microstates.RelatorSpace
