import Microstates.ArgCut
import Mathlib.Analysis.CStarAlgebra.Unitary.Connected

namespace Microstates.ArgOperator
open NormedSpace
open scoped Real
noncomputable section
variable {A : Type*} [CStarAlgebra A] (u : unitary A) {δ η : ℝ}

def cut (δ : ℝ) := cfc (ArgCut.log δ) (u : A)

theorem cont (hδ : 0 < δ) :
    ContinuousOn (ArgCut.log δ) (spectrum ℂ (u : A)) :=
  fun _ hz => (ArgCut.continuous hδ (spectrum.norm_eq_one_of_unitary u.property hz)).continuousWithinAt

theorem skew (δ : ℝ) : star (cut u δ) = -cut u δ := by
  unfold cut
  rw [← cfc_star,← cfc_neg]
  exact cfc_congr fun z _ => ArgCut.skew δ z

theorem bound (hδ : 0 < δ) : ‖cut u δ‖ ≤ π :=
  norm_cfc_le Real.pi_pos.le (fun z _ => ArgCut.uniform hδ z)

theorem flip (hδ : 0 < δ) : cfc (ArgCut.log δ) (star (u : A)) = -cut u δ := by
  have hc : ContinuousOn (ArgCut.log δ) ((fun z : ℂ => star z) '' spectrum ℂ (u : A)) := by
    rintro _ ⟨z,hz,rfl⟩
    exact (ArgCut.continuous hδ (by rw [norm_star]; exact spectrum.norm_eq_one_of_unitary u.property hz)).continuousWithinAt
  rw [← cfc_star_id (R := ℂ) (u : A),← cfc_comp' _ _ _ hc,cut,← cfc_neg]
  exact cfc_congr fun _ hz => ArgCut.odd δ (spectrum.norm_eq_one_of_unitary u.property hz)

theorem weighted (f g : ℂ → ℂ) (hf : ContinuousOn f (spectrum ℂ (u : A)))
    (hg : ContinuousOn g (spectrum ℂ (u : A))) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖(f z - g z) * (1 + z)‖ ≤ r) :
    ‖(cfc f (u : A) - cfc g (u : A)) * (1 + (u : A))‖ ≤ r := by
  have he := norm_cfc_le (a := (u : A)) (f := fun z : ℂ => (f z - g z) * (1 + z))
    hr (fun z hz => h z (spectrum.norm_eq_one_of_unitary u.property hz))
  rw [cfc_mul _ _ _ (hf.sub hg),cfc_sub _ _ _ hf hg,cfc_add ..,cfc_const_one ℂ (u : A),cfc_id' ℂ (u : A)] at he
  exact he

theorem difference (hδ : 0 < δ) (hη : 0 < η) :
    ‖(cut u δ - cut u η) * (1 + (u : A))‖ ≤ (2 * π) * max δ η :=
  weighted u _ _ (cont u hδ) (cont u hη) (by positivity)
    (fun z _ => ArgCut.diff_error hδ hη z)

theorem error (hδ : 0 < δ) :
    ‖(exp (cut u δ) - (u : A)) * (1 + (u : A))‖ ≤ 2 * δ := by
  have h := weighted u (fun z => exp (ArgCut.log δ z)) (fun z => z)
    ((exp_continuous.comp_continuousOn (cont u hδ))) (continuousOn_id' _) (r := 2 * δ)
    (by positivity) (fun z hz => by rw [← Complex.exp_eq_exp_ℂ]; exact ArgCut.exp_error hδ hz)
  rw [cfc_comp' exp _ _ (hf := cont u hδ),CFC.exp_eq_normedSpace_exp,cfc_id' ℂ (u : A)] at h
  exact h

theorem centered (hδ : 0 < δ) (τ : A →ₗ[ℂ] ℂ) (θ : A ≃⋆ₐ[ℂ] A)
    (ht : ∀ a, τ (θ a) = τ a) (hu : θ u = star (u : A)) : τ (cut u δ) = 0 := by
  have hm := StarAlgHomClass.map_cfc θ (ArgCut.log δ) (u : A) (cont u hδ)
    (StarAlgEquiv.isometry θ).continuous
  rw [hu,flip u hδ] at hm
  have h := ht (cut u δ)
  change θ (cut u δ) = _ at hm
  rw [hm,map_neg] at h
  exact neg_eq_self.mp h

end
end Microstates.ArgOperator
