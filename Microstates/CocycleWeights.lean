import Microstates.CocycleRates
import Microstates.FieldSeries

namespace Microstates.CocycleWeights
open Complementation FreeComplements FieldSeries CocycleRates
noncomputable section
variable {G : Type} {m : ℕ}
local notation "W" => PiLp 2 (fun _ : Fin m => GroupHilbert G)

theorem mass (v : W) :
    HasSum (fun p : G × Fin m => ‖v p.2 p.1‖^2) (‖v‖^2) := by
  have h : Summable (fun p : G × Fin m => ‖v p.2 p.1‖^2) := by
    refine (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
      ⟨fun _ => (hasSum_fintype _).summable,?_⟩
    simp only [tsum_fintype]
    exact (hasSum_sum (s := Finset.univ) fun j _ => Regular.square_sum (v j)).summable
  apply h.hasSum_iff.mpr
  rw [h.tsum_prod,PiLp.norm_sq_eq_of_L2]
  simp only [tsum_fintype]
  exact (hasSum_sum fun j _ => Regular.square_sum (v j)).tsum_eq

def realPart (v : W) : Space (G × Fin m) :=
  ⟨fun p => (v p.2 p.1).re, by
    apply memℓp_gen
    simp only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs]
    exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun _ => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _)
      (mass v).summable⟩

theorem norm (v : W) (hv : ∀ j g, (v j g).im = 0) : ‖realPart v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have e (p : G × Fin m) : (realPart v p)^2 = ‖v p.2 p.1‖^2 := by
    have h : ((v p.2 p.1).re : ℂ) = v p.2 p.1 := Complex.ext rfl (by simp [hv])
    change (v p.2 p.1).re ^ 2 = _
    conv => rhs; rw [← h,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  exact (FieldSeries.square (realPart v)).unique (by simp_rw [e]; exact mass v)

variable [Group G] (c : Fin m → G → GroupHilbert G)

def weight (g : G) := realPart (vec c g)

theorem distance (hc : ∀ j, IsRegularCocycle (c j))
    (hr : ∀ j g h, (c j g h).im = 0) (g h : G) :
    ‖weight c h - weight c g‖ = ‖vec c (g⁻¹*h)‖ := by
  rw [norm_sub_rev,← displacement c hc]
  have e : weight c g - weight c h = realPart (vec c g - vec c h) := by
    apply lp.ext
    funext p
    exact (Complex.sub_re (c p.2 g p.1) (c p.2 h p.1)).symm
  rw [e]
  apply norm
  intro j k
  change (c j g k - c j h k).im = 0
  rw [Complex.sub_im,hr,hr,sub_zero]

end
end Microstates.CocycleWeights
