import CStarAbsorption.ApproximationConvergence
import CStarAbsorption.ApproximationLimit

/-! Norm limits with retained preimages, for increasing-union CAAP permanence. -/
namespace CStarAbsorption
open Filter
open scoped Topology
variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

omit [CStarAlgebra A] in
/-- Once a source element is controlled, all later increments remain controlled. -/
theorem persistentControl_tail (f : ℕ → A → B) (C : ℕ → Set A) (hC : Monotone C)
    (d : ℕ → ℝ) (hd : Summable d)
    (hstep : ∀ n x, x ∈ C n → dist (f n x) (f (n + 1) x) ≤ d n)
    (φ : A → B) (hφ : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (φ x)))
    (n : ℕ) (x : A) (hx : x ∈ C n) :
    dist (f n x) (φ x) ≤ ∑' j, d (n + j) :=
  limit_dist_le_summable_tail (fun n => f n x) d hd n
    (fun m hm => hstep m x (hC hm hx)) (φ x) (hφ x)

/-- Retained exact preimages of a dense target set force the limit to be onto. -/
theorem persistentControl_surjective (f : ℕ → A → B) (C : ℕ → Set A)
    (hC : Monotone C) (d : ℕ → ℝ) (hd : Summable d)
    (hstep : ∀ n x, x ∈ C n → dist (f n x) (f (n + 1) x) ≤ d n)
    (φ : A → B) (hφ : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (φ x)))
    (hiso : Isometry φ) (S : Set B) (hS : Dense S)
    (hpre : ∀ z ∈ S, ∀ᶠ n in atTop, ∃ x ∈ C n, f n x = z) :
    Function.Surjective φ := by
  suffices h : S ⊆ Set.range φ from fun z =>
    hiso.isClosedEmbedding.isClosed_range.closure_subset_iff.mpr h (hS z)
  exact fun z hz => hiso.isClosedEmbedding.isClosed_range.closure_eq ▸
    Metric.mem_closure_iff.mpr (fun ε hε =>
      match ((tendsto_sum_nat_add d).eventually (gt_mem_nhds hε)).and (hpre z hz)
        |>.exists with
      | ⟨n, hn, x, hx, hfx⟩ =>
        ⟨φ x, ⟨x, rfl⟩, hfx ▸
          (persistentControl_tail f C hC d hd hstep φ hφ n x hx).trans_lt (by simpa only [Nat.add_comm] using hn)⟩)

/-- Summable persistent controls and retained preimages construct the isomorphism. -/
theorem persistentControl_equiv (f : ℕ → A →⋆ₐ[ℂ] B)
    (hf : ∀ n, Isometry (f n)) (C : ℕ → Set A) (hC : Monotone C)
    (d : ℕ → ℝ) (hd : Summable d)
    (hstep : ∀ n x, x ∈ C n → dist (f n x) (f (n + 1) x) ≤ d n)
    (D : Set A) (hD : Dense D) (hmem : ∀ x ∈ D, ∀ᶠ n in atTop, x ∈ C n)
    (S : Set B) (hS : Dense S)
    (hpre : ∀ z ∈ S, ∀ᶠ n in atTop, ∃ x ∈ C n, f n x = z) :
    ∃ Φ : A ≃⋆ₐ[ℂ] B, ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (Φ x)) :=
  let hc := isometries_converge_of_dense_summable_control (fun n => f n) hf D hD d hd
    (fun x hx => match eventually_atTop.mp (hmem x hx) with
      | ⟨N, hN⟩ => ⟨N, fun n hn => hstep n x (hN n hn)⟩)
  let φ := fun x => Classical.choose (hc x)
  let hφ := fun x => Classical.choose_spec (hc x)
  let hi := pointwiseLimit_isometry atTop (fun n => f n) hf φ hφ
  ⟨StarAlgEquiv.ofBijective (starAlgHomOfPointwiseLimit atTop f φ hφ)
    ⟨hi.injective, persistentControl_surjective (fun n => f n) C hC d hd hstep φ hφ
      hi S hS hpre⟩, hφ⟩

/-- Summable unitary increments converge, retaining a separate operator-norm bound. -/
theorem unitaryLimit_of_summable_control (U : ℕ → B) (k : ℕ → ℝ) (hk : Summable k)
    (hstep : ∀ n, dist (U n) (U (n + 1)) ≤ k n)
    (hl : ∀ n, star (U n) * U n = 1) (hr : ∀ n, U n * star (U n) = 1)
    (r : ℝ) (hbound : ∀ n, ‖U n - 1‖ ≤ r) :
    ∃ V : B, Tendsto U atTop (𝓝 V) ∧ star V * V = 1 ∧ V * star V = 1 ∧
      ‖V - 1‖ ≤ r :=
  match converges_of_eventual_summable_steps U k hk 0 (fun n _ => hstep n) with
  | ⟨V, hV⟩ =>
    let hu := unitary_of_tendsto atTop U V hV hl hr
    ⟨V, hV, hu.1, hu.2,
      le_of_tendsto (hV.sub tendsto_const_nhds).norm (Eventually.of_forall hbound)⟩

/-- The increasing-range limit retains trace, relative fixing and norm-small implementation.
The recursive construction must supply the controls and retained preimages. -/
theorem persistentControl_implementedEquiv (f : ℕ → A →⋆ₐ[ℂ] B)
    (hf : ∀ n, Isometry (f n)) (C : ℕ → Set A) (hC : Monotone C)
    (d : ℕ → ℝ) (hd : Summable d)
    (hstep : ∀ n x, x ∈ C n → dist (f n x) (f (n + 1) x) ≤ d n)
    (D : Set A) (hD : Dense D) (hmem : ∀ x ∈ D, ∀ᶠ n in atTop, x ∈ C n)
    (S : Set B) (hS : Dense S)
    (hpre : ∀ z ∈ S, ∀ᶠ n in atTop, ∃ x ∈ C n, f n x = z)
    (τA : A → ℂ) (τB : B → ℂ) (hτ : Continuous τB)
    (ht : ∀ n x, τB (f n x) = τA x)
    (ι : A → B) (Q E : Set A) (hfix : ∀ n x, x ∈ Q → f n x = ι x)
    (U : ℕ → B) (k : ℕ → ℝ) (hk : Summable k)
    (hUstep : ∀ n, dist (U n) (U (n + 1)) ≤ k n)
    (hl : ∀ n, star (U n) * U n = 1) (hr : ∀ n, U n * star (U n) = 1)
    (r : ℝ) (hbound : ∀ n, ‖U n - 1‖ ≤ r)
    (himpl : ∀ n x, x ∈ E → f n x = U n * ι x * star (U n)) :
    ∃ Φ : A ≃⋆ₐ[ℂ] B, ∃ V : B,
      (∀ x, Tendsto (fun n => f n x) atTop (𝓝 (Φ x))) ∧
      Tendsto U atTop (𝓝 V) ∧
      (∀ x, τB (Φ x) = τA x) ∧ (∀ x ∈ Q, Φ x = ι x) ∧
      star V * V = 1 ∧ V * star V = 1 ∧ ‖V - 1‖ ≤ r ∧
      (∀ x ∈ E, Φ x = V * ι x * star V) ∧
      (∀ n x, x ∈ C n → dist (f n x) (Φ x) ≤ ∑' j, d (n + j)) :=
  match persistentControl_equiv f hf C hC d hd hstep D hD hmem S hS hpre with
  | ⟨Φ, hΦ⟩ =>
    match unitaryLimit_of_summable_control U k hk hUstep hl hr r hbound with
    | ⟨V, hV, hVl, hVr, hVb⟩ =>
      ⟨Φ, V, hΦ, hV,
        pointwiseLimit_trace atTop (fun n => f n) Φ hΦ τA τB hτ ht,
        (fun x hx => tendsto_nhds_unique (hΦ x) (by
          simpa only [hfix _ x hx] using
            (tendsto_const_nhds : Tendsto (fun _ : ℕ => ι x) atTop (𝓝 (ι x))))),
        hVl, hVr, hVb,
        (fun x hx => tendsto_nhds_unique (hΦ x) (by
          simpa only [himpl _ x hx] using (hV.mul tendsto_const_nhds).mul hV.star)),
        fun n x hx => persistentControl_tail (fun n => f n) C hC d hd hstep
          Φ hΦ n x hx⟩

end CStarAbsorption
