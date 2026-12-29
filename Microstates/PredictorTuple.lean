import Microstates.PredictorEval

namespace Microstates.PredictorTuple
open MatrixTuple JointTrace PredictorEval Prediction
open scoped GaussianPacking Matrix.Norms.L2Operator
noncomputable section
variable {A : Type} [CStarAlgebra A] {n : ℕ} (X Y : Fin n → A)

def Represents (P : Predictor n) : Prop :=
  ∀ (M : ℕ → ℕ) (x : ∀ k, Space n (M k))
    (D : Subalgebra ℂ (A × (∀ k, Mat (M k)))),
    (∀ i, paired D (X i) (fun k => matrix (x k) i)) →
    ∀ i, paired D (Y i) (fun k => matrix (P (M k) (x k)) i)

theorem bundle {N : ℕ} (P : Space n N → Space n N)
    (h : ∀ i, Continuous fun x => matrix (P x) i) : Continuous P := by
  have he : Continuous (fun x => euclidean n N (P x)) := by
    change Continuous (fun x => WithLp.toLp 2 (fun p : Index n N =>
      ((matrix (P x) p.1 p.2.1 p.2.2).re + (matrix (P x) p.1 p.2.1 p.2.2).im) / Real.sqrt N))
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    have hc := (h i.1).matrix_elem i.2.1 i.2.2
    exact ((Complex.continuous_re.comp hc).add (Complex.continuous_im.comp hc)).div_const _
  simpa only [Function.comp_def,LinearIsometryEquiv.symm_apply_apply] using
    (euclidean n N).symm.continuous.comp he

theorem realize (hx : ∀ i, IsSelfAdjoint (X i)) (hy : ∀ i, IsSelfAdjoint (Y i))
    (ha : ∀ i, Y i ∈ StarAlgebra.adjoin ℂ (Set.range X)) :
    ∃ P : Predictor n, (∀ N, Measurable (P N)) ∧ Represents X Y P := by
  choose Q hc hQ using fun i => exists_raw X hx (ha i)
  let Z := fun N (x : Space n N) i => (1/2:ℂ) • (Q i N x + star (Q i N x))
  have hz (N) (x : Space n N) (i) : (Z N x i).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSelfAdjoint]
    simp [Z,IsSelfAdjoint,star_smul,add_comm]
  let P : Predictor n := fun N x => ofMatrices (Z N x) (hz N x)
  refine ⟨P,fun N => (bundle (P N) ?_).measurable,?_⟩
  · intro i
    change Continuous (fun x => (1/2:ℂ) • (Q i N x + star (Q i N x)))
    exact ((hc i N).add (hc i N).star).const_smul _
  intro M x D h i
  obtain ⟨hl,hr⟩ := hQ i M x D h
  have e : (1/2:ℂ) • (Y i + star (Y i)) = Y i := by rw [(hy i).star_eq]; module
  have h' : paired D ((1/2:ℂ) • (Y i + star (Y i))) (fun k => Z (M k) (x k) i) :=
    D.smul_mem (D.add_mem hl hr) _
  rw [e] at h'
  exact h'

end
end Microstates.PredictorTuple
