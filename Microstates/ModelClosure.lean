import Microstates.JointSequence

namespace Microstates.ModelClosure
open MatrixTuple MatrixSize JointTrace JointSequence NearModels PolynomialModel Filter Topology
open scoped Matrix Matrix.Norms.L2Operator
noncomputable section
variable {A : Type} [CStarAlgebra A] {M : ℕ → ℕ} {D : Subalgebra ℂ (Pair A M)}
  {τ : A →ₗ[ℂ] ℂ} {a b : A} {x y : ∀ i, Mat (M i)}

theorem sum_pair (h : models D a x) (g : models D b y) :
    models D (a+b) (x+y) := by
  obtain ⟨v,hv,hl,C,hc⟩ := h
  obtain ⟨w,hw,hr,B,hb⟩ := g
  refine ⟨v+w,D.add_mem hv hw,?_,C+B,fun i => ?_⟩
  · refine squeeze_zero (fun _ => MatrixSize.nonneg _) (fun i => ?_) (by
      simpa only [add_zero] using hl.add hr)
    simp only [Pi.add_apply,add_sub_add_comm]
    exact MatrixSize.add _ _
  exact ⟨(norm_add_le _ _).trans (add_le_add (hc i).1 (hb i).1),
    (norm_add_le _ _).trans (add_le_add (hc i).2 (hb i).2)⟩

theorem scale (c : ℂ) (h : models D a x) : models D (c • a) (c • x) := by
  obtain ⟨v,hv,hl,C,hc⟩ := h
  refine ⟨c • v,D.smul_mem hv c,?_,‖c‖*C,fun i => ?_⟩
  · simp only [Pi.smul_apply,← smul_sub,MatrixSize.smul]
    simpa using hl.const_mul ‖c‖
  simp only [Pi.smul_apply,norm_smul]
  exact ⟨mul_le_mul_of_nonneg_left (hc i).1 (norm_nonneg _),
    mul_le_mul_of_nonneg_left (hc i).2 (norm_nonneg _)⟩

variable [∀ i, NeZero (M i)]

def close (D : Subalgebra ℂ (Pair A M)) : Subalgebra ℂ (Pair A M) where
  carrier := {z | models D z.1 z.2}
  mul_mem' := fun hx hy => product hx hy
  add_mem' := fun hx hy => sum_pair hx hy
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact scale c (exact_model D.one_mem (C := 1) (fun i => by simp))

theorem contains (h : Good D τ) : D ≤ close D := by
  intro z hz
  obtain ⟨C,hc⟩ := h.bound z hz
  exact exact_model hz hc

theorem good (h : Good D τ) : Good (close D) τ := by
  refine ⟨fun _ _ hz => NearModels.limit h.moments hz,?_,?_⟩
  · intro z hz
    obtain ⟨v,hv,hl,C,hc⟩ := hz
    change models D (star z.1) (star z.2)
    refine ⟨star v,h.adj _ hv,?_,C,fun i => ?_⟩
    · simpa only [Pi.star_apply,← star_sub,MatrixSize.adjoint] using hl
    simpa only [Pi.star_apply,norm_star] using hc i
  intro z hz
  obtain ⟨_,_,_,C,hc⟩ := hz
  exact ⟨C,fun i => (hc i).1⟩

omit [∀ i, NeZero (M i)] in
theorem zero (h : Good D τ) (hx : paired D 0 x) :
    Tendsto (fun i => size (x i)) atTop (𝓝 0) := by
  have ho := h.moments (star (0:A)*0) (fun i => star (x i)*x i) (D.mul_mem (h.adj _ hx) hx)
  have hs : Tendsto (fun i => (tr (star (x i)*x i)).re) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero,map_zero,Complex.zero_re] using
      (Complex.continuous_re.tendsto _).comp ho
  have he (i) : (tr (star (x i)*x i)).re = size (x i)^2 := by
    rw [Matrix.star_eq_conjTranspose,tr_star_mul,MatrixSize.square]
    rfl
  simpa only [he,Real.sqrt_sq (MatrixSize.nonneg _),Real.sqrt_zero] using hs.sqrt

end
end Microstates.ModelClosure
