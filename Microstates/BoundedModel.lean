import Microstates.PolynomialModel
import Microstates.PolynomialClip

namespace Microstates.BoundedModel
open scoped ComplexOrder Matrix.Norms.L2Operator Polynomial
open PolynomialModel UniformLift MatrixTuple
noncomputable section
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {n : ℕ} {M : ℕ → ℕ} {X : Fin n → A} {S : ℕ → A} {x : ∀ k, Space n (M k)}
    {s : ∀ k, ℕ → selfAdjoint (Mat (M k))} {R : ℝ} {τ : A →ₗ[ℂ] ℂ}

omit [PartialOrder A] [StarOrderedRing A] in
theorem bounded (hi : Improves τ X S R M x s) {z : Pair A M}
    (hz : z ∈ model X S x s) : ∃ C : ℝ, ∀ k, ‖z.2 k‖ ≤ C := by
  unfold model at hz
  induction hz using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨r,i,rfl⟩ := Set.mem_iUnion.mp hz
    obtain ⟨C,hC⟩ := hi.bounded r i
    refine ⟨C,fun k => ?_⟩
    have h := hC k
    cases i using Fin.addCases <;> simpa [letters,matrix_combine,joint] using h
  | algebraMap c =>
    refine ⟨‖c‖,fun k => ?_⟩
    change ‖algebraMap ℂ (Mat (M k)) c‖ ≤ ‖c‖
    rw [Algebra.algebraMap_eq_smul_one, norm_smul]
    by_cases h : M k = 0
    · haveI : IsEmpty (Fin (M k)) := by rw [h]; infer_instance
      rw [Subsingleton.elim (1 : Mat (M k)) 0, norm_zero, mul_zero]
      exact norm_nonneg _
    · letI : NeZero (M k) := ⟨h⟩
      simp
  | add a b _ _ ha hb =>
    obtain ⟨C,hC⟩ := ha
    obtain ⟨D,hD⟩ := hb
    exact ⟨C+D,fun k => (norm_add_le (a.2 k) (b.2 k)).trans (add_le_add (hC k) (hD k))⟩
  | mul a b _ _ ha hb =>
    obtain ⟨C,hC⟩ := ha
    obtain ⟨D,hD⟩ := hb
    exact ⟨C*D,fun k => (Matrix.l2_opNorm_mul (a.2 k) (b.2 k)).trans
      (mul_le_mul (hC k) (hD k) (norm_nonneg _) ((norm_nonneg (a.2 k)).trans (hC k)))⟩

omit [PartialOrder A] [StarOrderedRing A] in
theorem star_mem (hx : ∀ i, IsSelfAdjoint (X i)) (hs : ∀ j, IsSelfAdjoint (S j))
    {z : Pair A M} (hz : z ∈ model X S x s) : star z ∈ model X S x s := by
  unfold model at *
  induction hz using Algebra.adjoin_induction with
  | mem z hz =>
    have h : IsSelfAdjoint z := by
      obtain ⟨r,i,rfl⟩ := Set.mem_iUnion.mp hz
      apply Prod.ext
      · cases i using Fin.addCases <;> simp [letters,joint,(hx _).star_eq,(hs _).star_eq]
      · funext k
        cases i using Fin.addCases <;> simp [letters,joint,matrix]
    rw [h.star_eq]
    exact Algebra.subset_adjoin hz
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one]
    exact Subalgebra.smul_mem _ (one_mem _) _
  | add a b _ _ ha hb => rw [star_add]; exact add_mem ha hb
  | mul a b _ _ ha hb => rw [star_mul]; exact mul_mem hb ha

omit [PartialOrder A] [StarOrderedRing A] in
theorem polynomial {D : Subalgebra ℂ (Pair A M)} {a : A} {b : ∀ k, Mat (M k)}
    (h : JointTrace.paired D a b) (p : ℝ[X]) :
    JointTrace.paired D (Polynomial.aeval a p) (fun k => Polynomial.aeval (b k) p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add]
    exact D.add_mem hp hq
  | monomial k c =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    have he : (a^k, fun j => b j ^ k) ∈ D := D.pow_mem h k
    simp only [← Complex.coe_smul c]
    exact D.smul_mem he (c : ℂ)

omit [PartialOrder A] [StarOrderedRing A] in
theorem lift (x : ∀ k, Space n (M k)) (s : ∀ k, ℕ → selfAdjoint (Mat (M k)))
    {a : A} (ha : a ∈ Algebra.adjoin ℂ (Set.range X ∪ Set.range S)) :
    ∃ b, JointTrace.paired (model X S x s) a b := by
  induction ha using Algebra.adjoin_induction with
  | mem a h =>
    rcases h with ⟨i,rfl⟩ | ⟨j,rfl⟩
    · exact ⟨_,input X S x s i⟩
    · exact ⟨_,noise X S x s j⟩
  | algebraMap c =>
    exact ⟨algebraMap ℂ (∀ k, Mat (M k)) c, (model X S x s).algebraMap_mem c⟩
  | add a b _ _ ha hb =>
    obtain ⟨u,hu⟩ := ha
    obtain ⟨v,hv⟩ := hb
    exact ⟨u+v,add_mem hu hv⟩
  | mul a b _ _ ha hb =>
    obtain ⟨u,hu⟩ := ha
    obtain ⟨v,hv⟩ := hb
    exact ⟨u*v,mul_mem hu hv⟩

end
end Microstates.BoundedModel
