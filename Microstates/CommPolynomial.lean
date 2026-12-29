import Microstates.CommGram
import Microstates.GramDet
import Microstates.AlgebraAction

namespace Microstates.CommPolynomial
open MatrixTuple PolynomialAction ComplexTrace SpectralTransfer MeasureTheory Set Filter
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {n N : ℕ}

def poly (n : ℕ) : List (Term n 1 1) :=
  (List.ofFn fun i : Fin n => (⟨0,0,[i,i],[],1⟩ : Term n 1 1)) ++
  (List.ofFn fun i : Fin n => (⟨0,0,[],[i,i],1⟩ : Term n 1 1)) ++
  (List.ofFn fun i : Fin n => (⟨0,0,[i],[i],-1⟩ : Term n 1 1)) ++
  (List.ofFn fun i : Fin n => (⟨0,0,[i],[i],-1⟩ : Term n 1 1))

theorem matrices (x : Space n N) (u : Space 1 N) :
    evaluate (poly n) (matrix x) (incl u) = incl (DoubleComm.lap x u) := by
  funext j
  fin_cases j
  rw [DoubleComm.lap,ContinuousLinearMap.sum_apply,map_sum,Finset.sum_apply]
  simp only [poly,evaluate,List.map_append,List.sum_append,List.map_ofFn,List.sum_ofFn,
    LinearMap.add_apply,LinearMap.sum_apply,Pi.add_apply,Finset.sum_apply,Function.comp_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Term.apply,MicrostateProfile.word_cons,MicrostateProfile.word_nil,
    mul_one,one_mul,one_smul,neg_one_smul]
  change matrix x i * matrix x i * matrix u 0 + matrix u 0 * (matrix x i * matrix x i) +
    -(matrix x i * matrix u 0 * matrix x i) + -(matrix x i * matrix u 0 * matrix x i) =
    RelativeUnitary.comm (matrix x i) (RelativeUnitary.comm (matrix x i) (matrix u 0))
  unfold RelativeUnitary.comm
  noncomm_ring

theorem action {A : Type*} [Ring A] [Algebra ℂ A] (X : Fin n → A) (u : Fin 1 → A) :
    AlgebraAction.act X (poly n) u 0 =
      ∑ i, (X i * (X i * u 0 - u 0 * X i) - (X i * u 0 - u 0 * X i) * X i) := by
  simp only [poly,AlgebraAction.act,List.map_append,List.sum_append,List.map_ofFn,List.sum_ofFn,
    Pi.add_apply,Finset.sum_apply,Function.comp_apply,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [AlgebraAction.single,if_true,MicrostateProfile.word_cons,MicrostateProfile.word_nil,
    mul_one,one_mul,one_smul,neg_one_smul]
  noncomm_ring

section
variable {A : Type*} [Ring A] [Algebra ℂ A] (X : Fin n → A)

def lap (y : A) := ∑ i, (X i * (X i * y - y * X i) - (X i * y - y * X i) * X i)

theorem power (k : ℕ) (u : Fin 1 → A) :
    AlgebraAction.act X (powers (poly n) k) u 0 = (lap X)^[k+1] (u 0) := by
  induction k generalizing u with
  | zero => exact action X u
  | succ k ih =>
    rw [powers,AlgebraAction.composition,ih,action,Function.iterate_succ_apply (lap X) (k+1)]
    rfl

theorem moment (τ : A →ₗ[ℂ] ℂ) (S : A)
    (hs : AlgebraAction.covariance X τ (fun _ : Fin 1 => S)) (k : ℕ) :
    value τ X (powers (poly n) k) = τ (S * (lap X)^[k+1] S) := by
  rw [← AlgebraAction.diagonal X τ hs,AlgebraAction.pair,Fin.sum_univ_one,power]

end

theorem control {A : Type*} [NormedRing A] [Algebra ℂ A] (τ : A →ₗ[ℂ] ℂ) (X : Fin n → A)
    (hτ : τ 1 = 1) {μ : Measure ℝ} [IsFiniteMeasure μ] {B : ℝ}
    (hs : ∀ᵐ t ∂μ, t ∈ Ioc 0 B) (hi : Integrable (fun t => Real.log (max t 0)) μ)
    (mass : (∫ t, t ^ (0 : ℕ) ∂μ) = 1)
    (hm : ∀ k : ℕ, (∫ t, t ^ (k+1) ∂μ) = (value τ X (powers (poly n) k)).re) :
    OrbitSpread.Control τ X := by
  have hb : 0 ≤ Jung.cutoff X := le_trans (by norm_num) (Jung.cutoff_ge X)
  let M := max (Real.sqrt B) (Real.sqrt n * (2 * Jung.cutoff X))
  apply GramDet.control τ X (fun N x => CommGram.Q N x) (M := M)
    (fun _ x y => CommGram.factor x y) _ _ hi
  · filter_upwards [SpectralTransfer.cutoff τ X (Jung.cutoff X)] with z hz
    exact (CommGram.bound z.2 hb hz).trans (le_max_right _ _)
  · exact gramMoments τ X _ hτ (poly n) _ μ (fun N x u => by
      rw [matrices,CommGram.factor]) (by simpa using mass) hm
  · filter_upwards [hs] with t ht
    refine ⟨ht.1,ht.2.trans ?_⟩
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg B) (le_max_left (Real.sqrt B)
      (Real.sqrt n * (2 * Jung.cutoff X))) 2
    rwa [Real.sq_sqrt (ht.1.le.trans ht.2)] at h

end
end Microstates.CommPolynomial
