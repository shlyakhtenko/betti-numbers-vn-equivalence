import CStarAbsorption.ExponentialConvolution
import CStarAbsorption.AmbientDerivationSeries

/-! # Composition through a continuous extension of the local series -/
namespace CStarAbsorption
variable {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]

theorem ambientDerivationSeries_comp (D : A →ₗ[ℂ] A) (ι : A →ₗᵢ[ℂ] B)
    (F : B →L[ℂ] B) (z w : ℂ)
    (hF : ∀ b, F (ι b) = ambientDerivationSeries D ι z b) (a : A)
    (hw : Summable (fun n => ‖(w ^ n / (n.factorial : ℂ)) • (D : A → A)^[n] a‖))
    (hr : Summable (fun n => (‖w‖ + ‖z‖) ^ n / (n.factorial : ℝ) * ‖(D ^ n) a‖)) :
    F (ambientDerivationSeries D ι w a) = ambientDerivationSeries D ι (w + z) a := by
  have hd := exponential_double_norm_summable (fun n => ι ((D ^ n) a)) w z
    (by simpa only [LinearIsometry.norm_map] using hr)
  rw [ambientDerivationSeries, F.map_tsum (ambientDerivationSeries_summable D ι w a hw)]
  simp only [map_smul, hF, ambientDerivationSeries]
  calc
    _ = ∑' i : ℕ, ∑' j : ℕ, ((w ^ i / (i.factorial : ℂ)) *
        (z ^ j / (j.factorial : ℂ))) • ι ((D ^ (i + j)) a) := by
      apply tsum_congr
      intro i
      rw [← tsum_const_smul'' ]
      apply tsum_congr
      intro j
      rw [smul_smul]
      congr 2
      rw [add_comm i j, pow_add, Module.End.mul_apply]
    _ = ∑' p : ℕ × ℕ, ((w ^ p.1 / (p.1.factorial : ℂ)) *
        (z ^ p.2 / (p.2.factorial : ℂ))) • ι ((D ^ (p.1 + p.2)) a) :=
      hd.of_norm.tsum_prod.symm
    _ = _ := exponential_double_tsum (fun n => ι ((D ^ n) a)) w z
      (by simpa only [LinearIsometry.norm_map] using hr)

end CStarAbsorption
