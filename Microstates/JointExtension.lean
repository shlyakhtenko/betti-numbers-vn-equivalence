import Microstates.GeneratedModels

namespace Microstates.JointExtension
open MatrixTuple MicrostateProfile UniformLift Filter Topology JointTrace
  TracialAction PolynomialModel OrbitInvariant
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {φ : A →ₚ[ℂ] ℂ} {m n : ℕ} {X : Fin n → A} {Y : Fin m → A}
  {M : ℕ → ℕ} (x : ∀ k, Space n (M k))

def join {N : ℕ} (a : Space n N) (b : Space m N) : Space (n+m) N :=
  Fin.append a b

theorem first {N : ℕ} (a : Space n N) (b : Space m N) (i : Fin n) :
    matrix (join a b) (Fin.castAdd m i) = matrix a i := by
  unfold matrix join
  rw [Fin.append_left]

theorem last {N : ℕ} (a : Space n N) (b : Space m N) (i : Fin m) :
    matrix (join a b) (Fin.natAdd n i) = matrix b i := by
  unfold matrix join
  rw [Fin.append_right]

set_option maxHeartbeats 900000
theorem eventually_join (h1 : φ 1 = 1) (ht : ∀ a b, φ (a*b) = φ (b*a))
    (hx : ∀ i, IsSelfAdjoint (X i)) (hg : Generates φ X)
    (hM : Tendsto M atTop atTop)
    (hm : ∀ k, x k ∈ microstates φ.toLinearMap X (Jung.cutoff X) (accuracy k) (M k))
    (hy : ∀ j, IsSelfAdjoint (Y j)) {R : ℝ} (hr : Jung.cutoff X ≤ R)
    (hR : ∀ j, ‖Y j‖ < R) (t : Tolerance) :
    ∀ᶠ k in atTop, ∃ b : Space m (M k), join (x k) b ∈
      microstates φ.toLinearMap (Fin.append X Y) R t (M k) := by
  have hi : Improves φ.toLinearMap X 0 (Jung.cutoff X) M x 0 :=
    improves_of_diagonal fun k => OrbitModel.extend _ _ k
      (le_trans (by norm_num) (Jung.cutoff_ge X)) (hm k)
  have hc (j) : embed φ (Y j) ∈ ClippedModel.core φ X 0 :=
    closure_mono (Set.image_mono (show (Algebra.adjoin ℂ (Set.range X) : Set A) ⊆
      (Algebra.adjoin ℂ (Set.range X ∪ Set.range (0 : ℕ → A)) : Set A) from
        Algebra.adjoin_mono Set.subset_union_left)) (hg _)
  have h (r : ℕ) (j : Fin m) := ClippedModel.approx h1 ht hx (fun _ => IsSelfAdjoint.zero _)
    hi (hy j) (hR j) (hc j) (ε := 1/((r:ℝ)+1)) (by positivity)
  choose a b hab _ hnorm hcut hdist using h
  let U (r : ℕ) := Fin.append X (a r)
  have hu (j : Fin (n+m)) : Tendsto (fun r => embed φ (U r j)) atTop
      (𝓝 (embed φ (Fin.append X Y j))) := by
    cases j using Fin.addCases with
    | left i => simp only [U,Fin.append_left]; exact tendsto_const_nhds
    | right j =>
      simp only [U,Fin.append_right]
      refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
      filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)]
        with r hr using (hdist r j).trans hr
  have hb (r j) : ‖U r j‖ ≤ R := by
    cases j using Fin.addCases with
    | left i => simpa [U] using (Jung.cutoff_lt X i).le.trans hr
    | right i => simpa [U] using hnorm r i
  have hw : ∀ᶠ r in atTop, ∀ w ∈ {w : List (Fin (n+m)) | w.length ≤ t.m},
      ‖φ (word (U r) w) - φ (word (Fin.append X Y) w)‖ < t.γ := by
    refine (eventually_all_finite (List.finite_length_le (Fin (n+m)) t.m)).2 fun w _ => ?_
    simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp
      (WordContinuity.moments ht hu hb w) t.γ t.pos
  obtain ⟨r,hrr⟩ := hw.exists
  let y (k : ℕ) : Space m (M k) := fun j => b r j k
  have hp (j : Fin (n+m)) : paired (model X 0 x 0) (U r j)
      (fun k => matrix (join (x k) (y k)) j) := by
    cases j using Fin.addCases with
    | left i => simpa only [U,Fin.append_left,first] using PolynomialModel.input X 0 x 0 i
    | right i => simp only [U,Fin.append_right,last]; exact hab r i
  have hq (k j) : ‖matrix (join (x k) (y k)) j‖ ≤ R := by
    cases j using Fin.addCases with
    | left i => rw [first]; exact ((hm k).1 i).trans hr
    | right i => rw [last]; exact hcut r i k
  have hl := PolynomialModel.limit X 0 x 0 h1 hM hi
  exact (FiniteTolerance.realize (y := fun k => join (x k) (y k)) (X := Fin.append X Y)
    t hl hp hq hrr).mono fun k hk => ⟨y k,hk⟩

end
end Microstates.JointExtension
