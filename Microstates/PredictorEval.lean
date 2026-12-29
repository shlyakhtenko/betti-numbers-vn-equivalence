import Microstates.Prediction
import Microstates.PolynomialModel

namespace Microstates.PredictorEval
open MatrixTuple JointTrace
open scoped GaussianPacking Matrix.Norms.L2Operator
noncomputable section
variable {A : Type} [CStarAlgebra A] {n : ℕ} (X : Fin n → A)

abbrev Raw (n : ℕ) := ∀ N, Space n N → Mat N

def Tracks (a : A) (P : Raw n) : Prop :=
  ∀ (M : ℕ → ℕ) (x : ∀ k, Space n (M k))
    (D : Subalgebra ℂ (A × (∀ k, Mat (M k)))),
    (∀ i, paired D (X i) (fun k => matrix (x k) i)) →
    paired D a (fun k => P (M k) (x k)) ∧ paired D (star a) (fun k => star (P (M k) (x k)))

theorem continuous_matrix (N : ℕ) (i : Fin n) : Continuous (fun x : Space n N => matrix x i) :=
  LinearMap.continuous_of_finiteDimensional
    (show Space n N →ₗ[ℝ] Mat N from
      { toFun := fun x => matrix x i
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl })

theorem exists_raw (hx : ∀ i, IsSelfAdjoint (X i)) {a : A}
    (ha : a ∈ StarAlgebra.adjoin ℂ (Set.range X)) :
    ∃ P : Raw n, (∀ N, Continuous (P N)) ∧ Tracks X a P := by
  induction ha using StarAlgebra.adjoin_induction with
  | mem x h =>
    obtain ⟨i,rfl⟩ := h
    refine ⟨fun N y => matrix y i,fun N => continuous_matrix N i,fun M x D h => ⟨h i,?_⟩⟩
    simp only [(hx i).star_eq,show ∀ k, star (matrix (x k) i) = matrix (x k) i from
      fun k => (hermitian (x k) i).eq]
    exact h i
  | algebraMap c =>
    refine ⟨fun N _ => c • (1 : Mat N),fun _ => continuous_const,fun M x D h => ?_⟩
    rw [Algebra.algebraMap_eq_smul_one,star_smul,star_one]
    simp only [star_smul,star_one]
    exact ⟨D.smul_mem D.one_mem c,D.smul_mem D.one_mem (star c)⟩
  | add a b _ _ ha hb =>
    obtain ⟨P,hP,h⟩ := ha
    obtain ⟨Q,hQ,h'⟩ := hb
    refine ⟨fun N y => P N y + Q N y,fun N => (hP N).add (hQ N),fun M x D hx => ?_⟩
    simp only [star_add]
    exact ⟨D.add_mem (h M x D hx).1 (h' M x D hx).1,D.add_mem (h M x D hx).2 (h' M x D hx).2⟩
  | mul a b _ _ ha hb =>
    obtain ⟨P,hP,h⟩ := ha
    obtain ⟨Q,hQ,h'⟩ := hb
    refine ⟨fun N y => P N y * Q N y,fun N => (hP N).mul (hQ N),fun M x D hx => ?_⟩
    simp only [star_mul]
    exact ⟨D.mul_mem (h M x D hx).1 (h' M x D hx).1,D.mul_mem (h' M x D hx).2 (h M x D hx).2⟩
  | star a _ ha =>
    obtain ⟨P,hP,h⟩ := ha
    refine ⟨fun N y => star (P N y),fun N => (hP N).star,fun M x D hx => ?_⟩
    simp only [star_star]
    exact ⟨(h M x D hx).2,(h M x D hx).1⟩

end
end Microstates.PredictorEval
