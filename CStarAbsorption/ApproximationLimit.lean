import CStarAbsorption.ApproximationStep

/-! # Pointwise limits and protected range witnesses -/
namespace CStarAbsorption
open Filter
open scoped Topology
variable {I A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

/-- Algebraic operations pass to a pointwise norm limit. -/
def starAlgHomOfPointwiseLimit (l : Filter I) [l.NeBot]
    (f : I → A →⋆ₐ[ℂ] B) (φ : A → B)
    (hφ : ∀ a, Tendsto (fun i => f i a) l (𝓝 (φ a))) : A →⋆ₐ[ℂ] B where
  toFun := φ
  map_one' := by
    exact tendsto_nhds_unique (hφ 1) (by simpa using (tendsto_const_nhds : Tendsto (fun _ : I => (1 : B)) l (𝓝 1)))
  map_mul' a b := by
    exact tendsto_nhds_unique (hφ (a * b)) (by simpa only [map_mul] using (hφ a).mul (hφ b))
  map_zero' := by
    exact tendsto_nhds_unique (hφ 0) (by simpa using (tendsto_const_nhds : Tendsto (fun _ : I => (0 : B)) l (𝓝 0)))
  map_add' a b := by
    exact tendsto_nhds_unique (hφ (a + b)) (by simpa only [map_add] using (hφ a).add (hφ b))
  commutes' c := by
    exact tendsto_nhds_unique (hφ (algebraMap ℂ A c)) (by simpa only [AlgHomClass.commutes] using (tendsto_const_nhds : Tendsto (fun _ : I => algebraMap ℂ B c) l (𝓝 (algebraMap ℂ B c))))
  map_star' a := by
    exact tendsto_nhds_unique (hφ (star a)) (by simpa only [map_star] using (hφ a).star)

theorem pointwiseLimit_isometry (l : Filter I) [l.NeBot]
    (f : I → A → B) (hf : ∀ i, Isometry (f i)) (φ : A → B)
    (hφ : ∀ a, Tendsto (fun i => f i a) l (𝓝 (φ a))) : Isometry φ := by
  apply isometry_iff_dist_eq.mpr
  intro a b
  exact tendsto_nhds_unique ((hφ a).dist (hφ b))
    (by simpa only [(hf _).dist_eq] using
      (tendsto_const_nhds : Tendsto (fun _ : I => dist a b) l (𝓝 (dist a b))))

/-- Vanishing errors at protected witnesses put the target in the limit range. -/
theorem protectedWitness_mem_range (f : ℕ → A → B) (φ : A → B)
    (hφ : Isometry φ) (y : ℕ → A) (z : B) (r e : ℕ → ℝ)
    (hr : Tendsto r atTop (𝓝 0)) (he : Tendsto e atTop (𝓝 0))
    (hprotect : ∀ n, ‖φ (y n) - f n (y n)‖ ≤ r n)
    (happrox : ∀ n, ‖f n (y n) - z‖ ≤ e n) : z ∈ Set.range φ := by
  have hlim : Tendsto (fun n => φ (y n)) atTop (𝓝 z) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
      (by simpa using hr.add he)
    exact (norm_sub_le_norm_sub_add_norm_sub (φ (y n)) (f n (y n)) z).trans
      (add_le_add (hprotect n) (happrox n))
  exact hφ.isClosedEmbedding.isClosed_range.mem_of_tendsto hlim
    (Eventually.of_forall (fun n => ⟨y n, rfl⟩))

/-- It suffices to protect witnesses for a dense set of ambient targets. -/
theorem pointwiseLimit_surjective_of_protectedWitnesses
    (f : ℕ → A → B) (φ : A → B) (hφ : Isometry φ)
    (S : Set B) (hS : Dense S)
    (hw : ∀ z ∈ S, ∃ y : ℕ → A, ∃ r e : ℕ → ℝ,
      Tendsto r atTop (𝓝 0) ∧ Tendsto e atTop (𝓝 0) ∧
      (∀ n, ‖φ (y n) - f n (y n)‖ ≤ r n) ∧
      (∀ n, ‖f n (y n) - z‖ ≤ e n)) : Function.Surjective φ := by
  have hs : S ⊆ Set.range φ := by
    intro z hz
    obtain ⟨y, r, e, hr, he, hp, ha⟩ := hw z hz
    exact protectedWitness_mem_range f φ hφ y z r e hr he hp ha
  intro z
  exact hφ.isClosedEmbedding.isClosed_range.closure_subset_iff.mpr hs (hS z)

/-- Package the isometric, surjective limit without choosing a new underlying map. -/
noncomputable def starAlgEquivOfProtectedLimit
    (f : ℕ → A →⋆ₐ[ℂ] B) (hf : ∀ n, Isometry (f n)) (φ : A → B)
    (hφ : ∀ a, Tendsto (fun n => f n a) atTop (𝓝 (φ a)))
    (S : Set B) (hS : Dense S)
    (hw : ∀ z ∈ S, ∃ y : ℕ → A, ∃ r e : ℕ → ℝ,
      Tendsto r atTop (𝓝 0) ∧ Tendsto e atTop (𝓝 0) ∧
      (∀ n, ‖φ (y n) - f n (y n)‖ ≤ r n) ∧
      (∀ n, ‖f n (y n) - z‖ ≤ e n)) : A ≃⋆ₐ[ℂ] B :=
  StarAlgEquiv.ofBijective (starAlgHomOfPointwiseLimit atTop f φ hφ)
    ⟨(pointwiseLimit_isometry atTop (fun n => f n) hf φ hφ).injective,
      pointwiseLimit_surjective_of_protectedWitnesses (fun n => f n) φ
        (pointwiseLimit_isometry atTop (fun n => f n) hf φ hφ) S hS hw⟩

omit [CStarAlgebra A] in
/-- A continuous trace survives the norm limit. -/
theorem pointwiseLimit_trace (l : Filter I) [l.NeBot]
    (f : I → A → B) (φ : A → B)
    (hφ : ∀ a, Tendsto (fun i => f i a) l (𝓝 (φ a)))
    (τA : A → ℂ) (τB : B → ℂ) (hτ : Continuous τB)
    (htrace : ∀ i a, τB (f i a) = τA a) : ∀ a, τB (φ a) = τA a := by
  intro a
  exact tendsto_nhds_unique ((hτ.tendsto (φ a)).comp (hφ a))
    (by simpa only [Function.comp_def, htrace] using
      (tendsto_const_nhds : Tendsto (fun _ : I => τA a) l (𝓝 (τA a))))

/-- Relative implementation survives simultaneous norm limits. -/
theorem pointwiseLimit_implementation (l : Filter I) [l.NeBot]
    (f : I → B → B) (φ : B → B)
    (hφ : ∀ a, Tendsto (fun i => f i a) l (𝓝 (φ a)))
    (U : I → B) (V : B) (hU : Tendsto U l (𝓝 V)) (E : Set B)
    (himpl : ∀ i, Set.EqOn (f i) (fun b => U i * b * star (U i)) E) :
    Set.EqOn φ (fun b => V * b * star V) E := by
  intro b hb
  exact tendsto_nhds_unique (hφ b)
    (by simpa only [himpl _ hb] using (hU.mul tendsto_const_nhds).mul hU.star)

/-- Both unitary identities, not just the isometry identity, survive the limit. -/
theorem unitary_of_tendsto (l : Filter I) [l.NeBot] (U : I → B) (V : B)
    (hU : Tendsto U l (𝓝 V))
    (hUl : ∀ i, star (U i) * U i = 1) (hUr : ∀ i, U i * star (U i) = 1) :
    star V * V = 1 ∧ V * star V = 1 := by
  constructor
  · exact tendsto_nhds_unique (hU.star.mul hU)
      (by simpa only [hUl] using (tendsto_const_nhds : Tendsto (fun _ : I => (1 : B)) l (𝓝 1)))
  · exact tendsto_nhds_unique (hU.mul hU.star)
      (by simpa only [hUr] using (tendsto_const_nhds : Tendsto (fun _ : I => (1 : B)) l (𝓝 1)))

end CStarAbsorption
