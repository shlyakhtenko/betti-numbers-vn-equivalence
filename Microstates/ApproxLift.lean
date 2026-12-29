import Microstates.FiniteTolerance
import Microstates.JointLift

namespace Microstates.ApproxLift
open scoped ComplexOrder Matrix.Norms.L2Operator
open Filter Topology MatrixTuple MicrostateProfile UniformLift TracialAction
  PolynomialAction AlgebraAction RowTest JointTrace PackingReduction
noncomputable section

variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {n m : ℕ} {φ : A →ₚ[ℂ] ℂ} {X Y : Fin n → A} {S : ℕ → A} {R : ℝ}
  {Ω : ℕ → Type*} (Z : ∀ N, Ω N → ℕ → selfAdjoint (Mat N))

theorem sequential {P : List (Term n m n)} {Q : GaussianPacking.Family n m}
    {ε C L c b : ℝ} (hp : represents P Q) (hφ : φ 1 = 1)
    (htr : ∀ a b, φ (a*b) = φ (b*a)) (hs : ∀ j, IsSelfAdjoint (S j))
    (hn : ∀ j, ‖Y j‖ < R) (hcore : ∀ j, embed φ (Y j) ∈ ClippedModel.core φ X S)
    (hlaw : ∀ w, φ (word Y w) = φ (word X w))
    (hx : ∀ i, IsSelfAdjoint (X i)) (hy : ∀ i, IsSelfAdjoint (Y i))
    (hr : ∀ i, IsSelfAdjoint (act X P (fun j => S j.val) i))
    (hc : 0 ≤ c) (hb : 0 ≤ b)
    (h₁ : ∀ i, ‖embed φ (Y i) - embed φ (X i) -
      ε • RowApproximation.eval φ X (fun j => S j.val) P i‖ ≤ c)
    (h₂ : ∀ i, ‖embed φ (Y i) - embed φ (X i)‖ ≤ b)
    (hc' : Real.sqrt n * c < (C + 2)*ε^2) (hb' : Real.sqrt n * b < L * ε)
    (i : Tolerance) :
    SequentialLift φ.toLinearMap X S R Z (fun N x ω => Q N x (first Z m N ω)) L C ε i := by
  intro M hM x ω hi
  have gap (a d : ℝ) (h : Real.sqrt n * a < d) :
      ∀ᶠ η in 𝓝[>] (0 : ℝ), Real.sqrt n * (a + η) < d := by
    have t : Tendsto (fun η : ℝ => Real.sqrt n * (a + η)) (𝓝[>] 0) (𝓝 (Real.sqrt n * a)) := by
      simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto (fun η : ℝ => η) (𝓝[>] 0) (𝓝 0)).const_add a).const_mul (Real.sqrt n)
    exact t.eventually (gt_mem_nhds h)
  obtain ⟨η,hη,hcη,hbη⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and
    ((gap _ _ hc').and (gap _ _ hb'))).exists
  have he : 0 < η := hη
  obtain ⟨U,y,hu,hsa,hd,hmem⟩ :=
    FiniteTolerance.approximate hφ htr hx hs hM hi hy hn hcore hlaw i he
  refine JointLift.transfer Z hp hx hsa hr (add_nonneg hc he.le) (add_nonneg hb he.le)
    ?_ ?_ hcη hbη i x y ω (PolynomialModel.limit X S x _ hφ hM hi)
    (PolynomialModel.input X S x _) (PolynomialModel.noise X S x _) hu hmem
  · intro j
    have h := hd j
    rw [dist_eq_norm] at h
    have t := norm_sub_norm_le (embed φ (U j) - embed φ (X j) -
      ε • RowApproximation.eval φ X (fun j => S j.val) P j)
      (embed φ (Y j) - embed φ (X j) - ε • RowApproximation.eval φ X (fun j => S j.val) P j)
    rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right] at t
    linarith only [t,h,h₁ j]
  · intro j
    have h := hd j
    rw [dist_eq_norm] at h
    have t := norm_sub_norm_le (embed φ (U j) - embed φ (X j)) (embed φ (Y j) - embed φ (X j))
    rw [sub_sub_sub_cancel_right] at t
    linarith only [t,h,h₂ j]

end
end Microstates.ApproxLift
