import Microstates.HilbertSchmidt

/-! A fixed approximate left inverse detects the row dimension.
Only its norm, and no uniform bound on the maps being tested, is needed. -/
namespace Microstates.RowTest
open RankStability MatrixTuple PolynomialAction GramAction ComplexTrace HilbertSchmidt
  MicrostateProfile SpectralTransfer Filter Topology
noncomputable section
variable {m n N : ℕ}

theorem subspace (Q : Space m N →L[ℝ] Space n N) (U : Space n N →L[ℝ] Space m N)
    {M c d : ℝ} (hc : 0 < c) (hU : ‖U‖ ≤ M)
    (he : hsSq (1 - U.comp Q) ≤ ((m : ℝ) - d) * c^2 * (N : ℝ)^2) :
    ∃ S : Submodule ℝ (Space m N), d * (N : ℝ)^2 ≤ Module.finrank ℝ S ∧
      ∀ u ∈ S, (1-c)/(M+1) * ‖u‖ ≤ ‖Q u‖ := by
  have hM := (norm_nonneg U).trans hU
  obtain ⟨S, -, hdim, hS⟩ := low_subspace (1 - U.comp Q) ⊤ hc.le
  refine ⟨S, ?_, fun u hu => ?_⟩
  · rw [finrank_top, MatrixTuple.finrank] at hdim
    have hdim' : (m : ℝ) * (N : ℝ)^2 ≤ (count (1 - U.comp Q) c : ℝ) + Module.finrank ℝ S := by
      exact_mod_cast hdim
    have h := (count_mul_sq_le (1 - U.comp Q) c).trans he
    have h' : (count (1 - U.comp Q) c : ℝ) ≤ ((m : ℝ) - d) * (N : ℝ)^2 := by
      apply le_of_mul_le_mul_right _ (sq_pos_of_pos hc)
      linarith
    linarith
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h : ‖u - U (Q u)‖ ≤ c * ‖u‖ := hS u hu
    have huq := (U.le_opNorm (Q u)).trans (mul_le_mul_of_nonneg_right hU (norm_nonneg _))
    linarith [norm_sub_norm_le u (U (Q u)), norm_nonneg (Q u)]

def identity (n m : ℕ) : List (Term n m m) :=
  List.ofFn fun i => ⟨i,i,[],[],1⟩

theorem eval_identity (x : Fin n → Mat N) (v : Full m N) :
    evaluate (identity n m) x v = v := by
  funext i
  simp [identity, evaluate, List.map_ofFn, List.sum_ofFn, LinearMap.sum_apply,
    Finset.sum_apply, Term.apply]

def residual (U : List (Term n n m)) (P : List (Term n m n)) :=
  identity n m ++ (product U P).map fun p => {p with z := -p.z}

theorem eval_residual (U : List (Term n n m)) (P : List (Term n m n))
    (x : Fin n → Mat N) (v : Full m N) :
    evaluate (residual U P) x v = v - evaluate U x (evaluate P x v) := by
  have neg (L : List (Term n m m)) :
      evaluate (L.map fun p => {p with z := -p.z}) x = -evaluate L x := by
    induction L with
    | nil => simp [evaluate]
    | cons p L ih =>
      rw [List.map_cons, eval_cons, ih, eval_cons, neg_add]
      apply LinearMap.ext
      intro a
      funext i
      by_cases hi : i = p.i <;> simp [Term.apply, hi]
  have app (L K : List (Term n m m)) : evaluate (L ++ K) x = evaluate L x + evaluate K x := by
    simp [evaluate]
  rw [residual, app, neg, eval_product, LinearMap.add_apply, eval_identity,
    LinearMap.neg_apply, LinearMap.comp_apply, sub_eq_add_neg]

variable {A : Type*} [Semiring A] [Algebra ℂ A]
    {τ : A →ₗ[ℂ] ℂ} {X : Fin n → A} {R d c : ℝ}

def represents {l : ℕ} (P : List (Term n m l))
    (Q : ∀ N, Space n N → Space m N →L[ℝ] Space l N) : Prop :=
  ∀ N x u, evaluate P (matrix x) (incl u) = incl (Q N x u)

def cost (τ : A →ₗ[ℂ] ℂ) (X : Fin n → A) (U : List (Term n n m))
    (P : List (Term n m n)) := (value τ X (gram (residual U P))).re

theorem residual_rep {U : List (Term n n m)} {P : List (Term n m n)}
    {W : ∀ N, Space n N → Space n N →L[ℝ] Space m N}
    {Q : GaussianPacking.Family n m} (hU : represents U W) (hP : represents P Q) :
    represents (residual U P) (fun N x => 1 - (W N x).comp (Q N x)) := by
  intro N x u
  rw [eval_residual, hP N x, hU N x, ← map_sub]
  rfl

theorem limit (hτ : τ 1 = 1) {L : List (Term n m m)}
    {D : ∀ N, Space n N → Space m N →L[ℝ] Space m N} (hD : represents L D) :
    Tendsto (fun z => hsSq (D z.1 z.2) / (z.1 : ℝ)^2)
      (accurate τ X R) (𝓝 (value τ X (gram L)).re) :=
  real_trace_tendsto τ X R hτ (gram L)
    (fun N x => ((ContinuousLinearMap.adjoint (D N x)).comp (D N x)).toLinearMap)
    (fun N x => gram_eval L (matrix x) (D N x) (hD N x))

theorem transfer (hτ : τ 1 = 1) (hR : 0 ≤ R) (hc : 0 < c)
    {U : List (Term n n m)} {P : List (Term n m n)}
    {W : ∀ N, Space n N → Space n N →L[ℝ] Space m N}
    {Q : GaussianPacking.Family n m} (hU : represents U W) (hP : represents P Q)
    (he : cost τ X U P < ((m : ℝ) - d) * c^2) :
    GaussianPacking.LowerSubspaces τ X R Q d ((1-c)/(bound R U + 1)) := by
  have ht := limit (X := X) (R := R) hτ (residual_rep hU hP)
  obtain ⟨i,hi⟩ := (eventually_accurate τ X R).mp
    ((ht.eventually (gt_mem_nhds he)).and
      ((size_tendsto τ X R).eventually (eventually_gt_atTop 0)))
  refine ⟨i,hi.mono fun N hN x hx => ?_⟩
  have hn : 0 < N := (hN x hx).2
  exact subspace (Q N x) (W N x) hc (op_bound (x := matrix x) hR hx.1 U (W N x) (hU N x))
    ((div_lt_iff₀ (by positivity : 0 < (N : ℝ)^2)).mp (hN x hx).1).le

end
end Microstates.RowTest
