import Microstates.StageCoordinates
import Microstates.RangeTrace

/-! The rank estimate for bounded equivariant restriction maps in Lemma 5.4. -/
namespace Microstates.StageRank
open Complementation MatrixTrace StageCoordinates Rectangular FreeComplements
variable {G F : Type*} [Group G] [Fintype F] (D : Subgroup G) [Fintype D]
local notation "W" => PiLp 2 (fun _ : Option (Fin 6) => GroupHilbert G)
local notation "V" => PiLp 2 (fun _ : F => GroupHilbert G)

theorem bound (n : ℕ) (h : Fintype.card D = 2^n) (T : V →L[ℂ] W)
    (he : Equivariant T) (hs : ∀ v, proj D (T v) = T v) :
    tr T.kerᗮ.starProjection ≤ 1 + 6 * ((2 : ℝ)^n)⁻¹ := by
  have hp : IsStarProjection (proj D) := ⟨(projection D).2,(projection D).1⟩
  let R := T.range.topologicalClosure
  have hr : IsStarProjection R.starProjection := isStarProjection_starProjection
  have sub : R ≤ (proj D - 1).ker := by
    refine T.range.topologicalClosure_minimal ?_ (ContinuousLinearMap.isClosed_ker _)
    rintro _ ⟨x,rfl⟩
    exact sub_eq_zero.mpr (hs x)
  have hm : proj D * R.starProjection = R.starProjection := by
    apply ContinuousLinearMap.ext
    intro y
    exact sub_eq_zero.mp (sub (Submodule.starProjection_apply_mem R y))
  rw [← RangeTrace.tr_range he,← size D n h]
  apply tr_mono
  apply Support.le_of_mul_eq hr.nonneg hr.le_one hp
  simpa only [star_mul,hp.isSelfAdjoint.star_eq,hr.isSelfAdjoint.star_eq] using congrArg star hm

theorem restriction (n : ℕ) (h : Fintype.card D = 2^n) (T : V →L[ℂ] W)
    (he : Equivariant T) (A : Subgroup G) [Fintype A] (x : Fin 6 → G)
    (hDA : D ≤ A) (hx : ∀ d : D, ∀ i, Commute (d : G) (x i))
    (hc : ∀ v, ∃ c, IsRegularCocycle c ∧ T v = coords A x c) :
    tr T.kerᗮ.starProjection ≤ 1 + 6 * ((2 : ℝ)^n)⁻¹ := by
  apply bound D n h T he
  intro v
  obtain ⟨c,hc',e⟩ := hc v
  rw [e]
  exact supported D A x hDA hx hc'

end Microstates.StageRank
