import Microstates.CocycleWeights
import Microstates.CocycleEstimate

namespace Microstates.CocycleScale
open Complementation FreeComplements CocycleRates CocycleWeights Laplacian
open scoped Microstates.ProductOrder
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1400000
noncomputable section
variable {G : Type} [Group G] {m : ℕ} (c : Fin m → G → GroupHilbert G) (ε : ℝ)

def scale (j : Fin m) (g : G) := (ε : ℂ) • c j g

theorem regular (hc : ∀ j, IsRegularCocycle (c j)) (j : Fin m) :
    IsRegularCocycle (scale c ε j) := by
  intro g h
  rw [scale, hc j g h, smul_add,scale,scale,map_smul]

omit [Group G] in
theorem real (hr : ∀ j g h, (c j g h).im = 0) (j : Fin m) (g h : G) :
    (scale c ε j g h).im = 0 := by
  change ((ε : ℂ) * c j g h).im = 0
  simp [Complex.mul_im,hr]

omit [Group G] in
theorem weights (g : G) : weight (scale c ε) g = ε • weight c g := by
  apply lp.ext
  funext p
  change ((ε : ℂ) * c p.2 g p.1).re = ε * (c p.2 g p.1).re
  simp

omit [Group G] in
theorem vectors (g : G) : vec (scale c ε) g = (ε : ℂ) • vec c g := rfl

omit [Group G] in
theorem rows (g h : G) : row (scale c ε) g h = ε^2 * row c g h := by
  rw [row,row,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change ‖(ε : ℂ) * c j g h‖^2 = _
  rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem bound {F : Finset G} (μ : G → ℝ) (hs : Summable μ)
    (hle : ∀ h, ∑ g ∈ F, row c g h ≤ μ h) (ho : weighted μ ≤ generators F) :
    weighted (fun h => ∑ g ∈ F, row (scale c ε) g h) ≤ ε^2 • generators F := by
  have ht : Summable (fun h => ∑ g ∈ F, row c g h) :=
    (hasSum_sum fun g _ => CocycleRates.mass c g).summable
  simp_rw [rows,← Finset.mul_sum,weighted,mul_smul]
  rw [(Laplacian.summable ht).tsum_const_smul]
  refine smul_le_smul_of_nonneg_left (le_trans ?_ ho) (sq_nonneg _)
  apply Summable.tsum_le_tsum _ (Laplacian.summable ht) (Laplacian.summable hs)
  exact fun h => smul_le_smul_of_nonneg_right (hle h) (star_mul_self_nonneg _)

theorem tuple (q : FreeGroup (Fin m) →* G) {F : Finset G}
    (hF : Set.range (fun i => q (FreeGroup.of i)) = (F : Set G))
    (ho : weighted (CocycleEstimate.cocycleMass q c) ≤ generators F) :
    weighted (fun h => ∑ g ∈ F, row (scale c ε) g h) ≤ ε^2 • generators F := by
  classical
  let f := fun i => q (FreeGroup.of i)
  have he : F = Finset.univ.image f := by
    apply Finset.coe_injective
    rw [Finset.coe_image,Finset.coe_univ,Set.image_univ]
    exact hF.symm
  refine bound c ε _ ?_ ?_ ho
  · exact (hasSum_sum (s := Finset.univ) fun i _ => CocycleRates.mass c (f i)).summable
  intro h
  rw [he]
  exact Finset.sum_image_le_of_nonneg (f := fun g => row c g h) (fun g _ => row_nonneg c g h)

end
end Microstates.CocycleScale
