import Microstates.Reducing
import Microstates.RelatorSpace

/-! The real projection onto the space of regular cocycles in §2.1. -/
namespace Microstates.Kernel

open Complementation FreeComplements Blocks RelatorSpace Reality

variable {F G : Type*} [Group G] [Fintype F] (q : FreeGroup F →* G) (rels : Set (FreeGroup F))
local notation "W" => PiLp 2 (fun _ : F => GroupHilbert G)
local notation "M" => (W →L[ℂ] W)
attribute [local instance] Microstates.RelatorSpace.hasProjection

/-- The projection P from (2.2) on the finite sum of copies of ℓ²(G). -/
noncomputable def projection : M := (space q rels).starProjection

theorem block_mem (i j : F) : block (projection q rels) i j ∈ groupVonNeumannAlgebra G :=
  Reducing.block_mem _ (fun T hT _ hx => invariant q rels T hT hx) i j

/-- Being real means having real coefficients in every matrix entry. -/
def RealEntries (A : M) : Prop :=
  ∀ i j g, (block A i j (groupDelta (1 : G)) g).im = 0

theorem projection_real : RealEntries (projection q rels) := by
  classical
  intro i j g
  rw [block_apply]
  exact starProjection_single_im _ (invariant_conj q rels) j i g

theorem conjugate_cocycle {c : G → GroupHilbert G} (hc : IsRegularCocycle c) :
    IsRegularCocycle (fun g => conjVec (c g)) := by
  intro g h
  dsimp only
  rw [hc]
  apply lp.ext
  funext k
  exact map_add (starRingEnd ℂ) (c g k) (c h (g⁻¹ * k))

omit [Fintype F] in
/-- Real coefficients on the generators force reality on all group elements,
by uniqueness of extension to a cocycle. -/
theorem real_extension (hq : Function.Surjective q) (hker : q.ker = Subgroup.normalClosure rels)
    {x : W} (hx : x ∈ space q rels) (hr : ∀ i g, (x i g).im = 0) :
    ∃! c : G → GroupHilbert G, IsRegularCocycle c ∧
      (∀ i, c (q (FreeGroup.of i)) = x i) ∧ ∀ g h, (c g h).im = 0 := by
  obtain ⟨c, ⟨hc, hcx⟩, hu⟩ := (mem_iff q rels hq hker x).mp hx
  have h : (fun g => conjVec (c g)) = c := by
    refine hu _ ⟨conjugate_cocycle hc, ?_⟩
    intro i
    rw [hcx]
    exact lp.ext (funext fun g => Complex.conj_eq_iff_im.mpr (hr i g))
  refine ⟨c, ⟨hc, hcx, ?_⟩, fun d hd => hu d ⟨hd.1, hd.2.1⟩⟩
  intro g k
  exact Complex.conj_eq_iff_im.mp (congrArg (fun b : G → GroupHilbert G => b g k) h)

end Microstates.Kernel
