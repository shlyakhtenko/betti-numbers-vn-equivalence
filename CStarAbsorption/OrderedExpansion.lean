import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Tactic
import Complementation.Operator.RegularTrace
import CStarAbsorption.SignedWordDegree
import CStarAbsorption.WeightedCounting

/-! # Ordered products and finite noncommutative expansions -/
namespace CStarAbsorption

def orderedProduct {R : Type*} [Monoid R] {n : ℕ} (f : Fin n → R) : R := (List.ofFn f).prod

theorem orderedProduct_zero {R : Type*} [Monoid R] (f : Fin 0 → R) : orderedProduct f = 1 := rfl

theorem orderedProduct_succ {R : Type*} [Monoid R] {n : ℕ} (f : Fin (n + 1) → R) :
    orderedProduct f = f 0 * orderedProduct (fun i => f i.succ) := by
  simp only [orderedProduct, List.ofFn_succ, List.prod_cons]

def tupleHeadTail (I : Type*) (n : ℕ) : (Fin (n + 1) → I) ≃ I × (Fin n → I) where
  toFun f := (f 0, fun i => f i.succ)
  invFun z := Fin.cons z.1 z.2
  left_inv f := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  right_inv z := rfl

theorem sum_tuple_head_tail {I R : Type*} [Fintype I] [AddCommMonoid R] {n : ℕ}
    (f : (Fin (n + 1) → I) → R) :
    ∑ x, f x = ∑ a : I, ∑ t : Fin n → I, f (Fin.cons a t) := by
  rw [← (tupleHeadTail I n).symm.sum_comp f, Fintype.sum_prod_type]
  rfl

theorem orderedProduct_sum {I R : Type*} [Fintype I] [Semiring R] (n : ℕ)
    (f : Fin n → I → R) :
    orderedProduct (fun i => ∑ a : I, f i a) =
      ∑ x : Fin n → I, orderedProduct (fun i => f i (x i)) := by
  induction n with
  | zero => simp [orderedProduct]
  | succ n ih =>
    rw [orderedProduct_succ, sum_tuple_head_tail, ih]
    simp only [Finset.sum_mul, Finset.mul_sum, orderedProduct_succ, Fin.cons_zero, Fin.cons_succ]
    exact Finset.sum_comm

open Complementation

theorem orderedProduct_regular {G : Type*} [Group G] (n : ℕ) (g : Fin n → G) :
    orderedProduct (fun i => leftRegularOperator (g i)) = leftRegularOperator (orderedProduct g) := by
  induction n with
  | zero => simp only [orderedProduct_zero, leftRegularOperator_one]
  | succ n ih => rw [orderedProduct_succ, orderedProduct_succ g, ih, leftRegularOperator_mul]

theorem orderedProduct_weighted_regular {G : Type*} [Group G] (n : ℕ)
    (c : Fin n → ℂ) (g : Fin n → G) :
    orderedProduct (fun i => c i • leftRegularOperator (g i)) =
      orderedProduct c • leftRegularOperator (orderedProduct g) := by
  induction n with
  | zero => simp only [orderedProduct_zero, leftRegularOperator_one, one_smul]
  | succ n ih =>
    rw [orderedProduct_succ, orderedProduct_succ c, orderedProduct_succ g, ih,
      smul_mul_smul, leftRegularOperator_mul]

theorem trace_orderedProduct_weighted_regular {G : Type*} [Group G] [DecidableEq G]
    (n : ℕ) (c : Fin n → ℂ) (g : Fin n → G) :
    groupVectorFunctionalCLM G (orderedProduct (fun i => c i • leftRegularOperator (g i))) =
      orderedProduct c * (if orderedProduct g = 1 then 1 else 0) := by
  rw [orderedProduct_weighted_regular, groupVectorFunctionalCLM_apply,
    groupVectorFunctional_smul, groupVectorFunctional_regular]

theorem trace_orderedProduct_sum_regular {I G : Type*} [Fintype I] [Group G] [DecidableEq G]
    (n : ℕ) (c : Fin n → I → ℂ) (g : Fin n → I → G) :
    groupVectorFunctionalCLM G
      (orderedProduct (fun i => ∑ j : I, c i j • leftRegularOperator (g i j))) =
      ∑ x : Fin n → I, orderedProduct (fun i => c i (x i)) *
        (if orderedProduct (fun i => g i (x i)) = 1 then 1 else 0) := by
  rw [orderedProduct_sum, map_sum]
  apply Finset.sum_congr rfl
  intro x hx
  exact trace_orderedProduct_weighted_regular n _ _

theorem orderedProduct_norm_le_one (n : ℕ) (c : Fin n → ℂ) (hc : ∀ i, ‖c i‖ ≤ 1) :
    ‖orderedProduct c‖ ≤ 1 := by
  induction n with
  | zero => simp [orderedProduct_zero]
  | succ n ih =>
    rw [orderedProduct_succ, norm_mul]
    exact mul_le_one₀ (hc 0) (norm_nonneg _) (ih _ (fun i => hc i.succ))

theorem trace_orderedProduct_weighted_regular_norm_le_one {G : Type*}
    [Group G] [DecidableEq G] (n : ℕ) (c : Fin n → ℂ) (g : Fin n → G)
    (hc : ∀ i, ‖c i‖ ≤ 1) :
    ‖groupVectorFunctionalCLM G
      (orderedProduct (fun i => c i • leftRegularOperator (g i)))‖ ≤ 1 := by
  rw [trace_orderedProduct_weighted_regular]
  split_ifs
  · simpa only [mul_one] using orderedProduct_norm_le_one n c hc
  · simp

theorem signedWordEval_ofFn {I G : Type*} [Group G] (z : I → G) (n : ℕ)
    (x : Fin n → I) (sign : Fin n → Bool) :
    signedWordEval z (List.ofFn (fun i => (x i, sign i))) =
      orderedProduct (fun i => if sign i then z (x i) else (z (x i))⁻¹) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ, signedWordEval, orderedProduct_succ, ih]

open Filter in
theorem normalized_lowerSupport_trace_tendsto_zero {G : Type*} [Group G] [DecidableEq G]
    (L p : ℕ) (c : ∀ N : ℕ, Fin L → Fin N → ℂ) (g : ∀ N : ℕ, Fin L → Fin N → G)
    (hc : ∀ N i j, ‖c N i j‖ ≤ 1) :
    Tendsto (fun N : ℕ => ((N : ℝ) ^ p)⁻¹ •
      ∑ x ∈ wordsWithSupportBelow N L p, groupVectorFunctionalCLM G
        (orderedProduct (fun i => c N i (x i) • leftRegularOperator (g N i (x i)))))
      atTop (nhds 0) := by
  apply normalized_smallSupport_sum_tendsto_zero L p
  intro N x hx
  exact trace_orderedProduct_weighted_regular_norm_le_one L _ _ (fun i => hc N i (x i))

end CStarAbsorption
