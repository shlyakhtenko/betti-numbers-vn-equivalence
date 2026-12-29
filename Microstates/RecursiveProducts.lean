import Microstates.TraceIntegrability
import Microstates.TraceLimit

namespace Microstates.RecursiveProducts
open MeasureTheory Filter Topology MatrixTuple MicrostateProfile UniformLift GUE
  TraceProducts TraceRecursion TraceLimit JointProbability
open scoped ComplexOrder
noncomputable section
variable {n N : ℕ} {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {φ : A →ₚ[ℂ] ℂ} {X : Fin n → A} {S : ℕ → A} {R : ℝ}

def expect (r : ℕ) (x : Space n N) : Family n r :=
  fun p => ∫ ω, random r x p ω ∂law N

def gaussianRule (n : ℕ) : Prop :=
  ∀ (N : ℕ), 0 < N → ∀ (r : ℕ) (x : Space n N),
    recursion (n := n) (r := r) (expect r x) ((N : ℂ)⁻¹ ^ 2)

def freeRule (φ : A →ₚ[ℂ] ℂ) (X : Fin n → A) (S : ℕ → A) : Prop :=
  ∀ r : ℕ, recursion (n := n) (r := r) (product φ (joint X S r)) 0

theorem input_word {B : Type*} [Monoid B] (x : Fin n → B) (s : ℕ → B) (r : ℕ)
    (w : List (Fin n)) : word (joint x s r) (w.map (Fin.castAdd r)) = word x w := by
  induction w with
  | nil => rfl
  | cons i p ih =>
    rw [List.map_cons,word_cons,ih,word_cons]
    simp [joint]

theorem input_expect (r : ℕ) (x : Space n N) (w : List (Fin n)) (p : Words (Fin (n+r))) :
    expect r x (w.map (Fin.castAdd r) :: p) =
      tr (word (matrix x) w) * expect r x p := by
  have he (ω : Sample N) : random r x (w.map (Fin.castAdd r) :: p) ω =
      tr (word (matrix x) w) * random r x p ω := by
    simp only [random,product,List.map_cons,List.prod_cons,matrix_combine,input_word]
  simp only [expect,he,integral_const_mul]

omit [StarOrderedRing A] in
theorem input_limit (hφ : φ 1 = 1) {M : ℕ → ℕ} (ht : Tendsto M atTop atTop)
    {x : ∀ k, Space n (M k)} (hi : converges φ.toLinearMap X R M x) (w : List (Fin n)) :
    Tendsto (fun k => tr (word (matrix (x k)) w)) atTop (𝓝 (φ (word X w))) := by
  cases w with
  | nil =>
    apply tendsto_const_nhds.congr'
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with k hk
    simp only [word_nil,hφ,tr,Matrix.trace_one,Fintype.card_fin]
    exact (div_self (by exact_mod_cast (show 0 < M k from hk).ne')).symm
  | cons i w =>
    refine Metric.tendsto_nhds.mpr fun δ hd => ?_
    filter_upwards [hi ⟨(i :: w).length,δ,hd⟩] with k hk
    rw [dist_eq_norm]
    exact hk.2 (i :: w) (by simp) le_rfl

omit [StarOrderedRing A] in
theorem factorization (hφ : φ 1 = 1) (hg : gaussianRule n) (hf : freeRule φ X S) :
    factorizes φ X S R := by
  intro M ht x hi r p
  refine ⟨fun k => TraceIntegrability.integrable r (x k) p,?_⟩
  have hc : Tendsto (fun k => (M k : ℂ)⁻¹ ^ 2) atTop (𝓝 0) := by
    simpa using ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)).comp ht).pow 2
  refine TraceLimit.limit (n := n) (r := r) (fun k => expect r (x k))
    (product φ (joint X S r)) _ ?_ (hf r) hc ?_ ?_ p
  · filter_upwards [ht.eventually (eventually_gt_atTop 0)] with k hk
    exact hg _ hk _ _
  · simp [expect,random,product]
  · intro w a ha
    simp_rw [input_expect]
    have he : product φ (joint X S r) (w.map (Fin.castAdd r) :: a) =
        φ (word X w) * product φ (joint X S r) a := by
      simp only [product,List.map_cons,List.prod_cons,input_word]
    rw [he]
    exact (input_limit hφ ht hi w).mul ha

end
end Microstates.RecursiveProducts
