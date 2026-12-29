import CStarAbsorption.VaryingIndexMoments

/-! # The omitted identity and the original prefix normalization -/
namespace CStarAbsorption
open Complementation
variable {ι : Type*}

noncomputable def fullPrefixSum (a b : ι) (M n : ℕ) :
    GroupHilbert (FreeGroup ι) →L[ℂ] GroupHilbert (FreeGroup ι) :=
  ∑ j : Fin (n+1) × Bool,
    (if j.2 then (-1 : ℂ) else 1) • leftRegularOperator (specialPrefixLetter a b M n j)

theorem fullPrefixSum_eq_one_add_trimmed (a b : ι) (M n : ℕ) :
    fullPrefixSum a b M n = 1 + trimmedPrefixSum a b M n := by
  rw [fullPrefixSum, Fintype.sum_eq_add_sum_subtype_ne _ (0,false)]
  simp only [Bool.false_eq_true, ite_false, one_smul, specialPrefixLetter]
  change leftRegularOperator (specialPrefix a b M 0) + _ = _
  simp only [specialPrefix, cocycleLongWord, leftRegularOperator_one]
  rfl

theorem fullPrefixSum_eq_differences (a b : ι) (M n : ℕ) :
    fullPrefixSum a b M n = ∑ j : Fin (n+1),
      (leftRegularOperator (specialPrefix a b M j.val) -
        leftRegularOperator (specialHalfPrefix a b M j.val)) := by
  simp [fullPrefixSum, Fintype.sum_prod_type, specialPrefixLetter,
    sub_eq_add_neg, add_comm]

theorem orderedProduct_one_add {R : Type*} [Semiring R] (n : ℕ) (f : Fin n → R) :
    orderedProduct (fun i => 1 + f i) =
      ∑ mask : Fin n → Bool, orderedProduct (fun i => if mask i then f i else 1) := by
  have h := orderedProduct_sum (I := Bool) n (fun i b => if b then f i else 1)
  simpa only [Fintype.sum_bool, Bool.false_eq_true, ite_false, ite_true, add_comm] using h

open Filter in
theorem prefix_normalization_ratio_tendsto_one :
    Tendsto (fun n : ℕ => (2*n+1 : ℝ) / (2*(n+1) : ℝ)) atTop (nhds 1) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat (1/2 : ℝ)).comp (tendsto_add_atTop_nat 1)
  have ht : Tendsto (fun n : ℕ => 1 - (1/2 : ℝ)/(n+1)) atTop (nhds 1) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, sub_zero] using tendsto_const_nhds.sub h
  apply ht.congr'
  apply Eventually.of_forall
  intro n
  dsimp only
  have hn : (n : ℝ)+1 ≠ 0 := by positivity
  field_simp
  ring

open Filter in
theorem trimmedPrefix_moments_original_normalization [DecidableEq ι]
    (a b : ι) (hab : a ≠ b) (M : ℕ → ℕ) (hM : ∀ n, 1 < M n)
    (hlim : Tendsto M atTop atTop) (p : ℕ) :
    Tendsto (fun n : ℕ => ((2*(n+1) : ℝ)^p)⁻¹ • groupVectorFunctionalCLM (FreeGroup ι)
      ((trimmedPrefixSum a b (M n) n * star (trimmedPrefixSum a b (M n) n)) ^ p))
      atTop (nhds (catalan p : ℂ)) := by
  have h := (prefix_normalization_ratio_tendsto_one.pow p).smul
    (trimmedPrefix_moments_tendsto_catalan a b hab M hM hlim p)
  simp only [one_pow, one_smul] at h
  apply h.congr'
  apply Eventually.of_forall
  intro n
  dsimp only
  rw [smul_smul]
  congr 1
  have hn : (2*(n : ℝ)+1) ≠ 0 := by positivity
  rw [div_pow]
  field_simp

theorem orderedProduct_one_add_split {R : Type*} [Semiring R] (n : ℕ) (f : Fin n → R) :
    orderedProduct (fun i => 1 + f i) = orderedProduct f +
      ∑ mask : {b : Fin n → Bool // b ≠ fun _ => true},
        orderedProduct (fun i => if mask.val i then f i else 1) := by
  rw [orderedProduct_one_add, Fintype.sum_eq_add_sum_subtype_ne _ (fun _ => true)]
  simp only [ite_true]

theorem identity_perturbation_power_expansion {R : Type*} [Ring R] [StarRing R]
    (p : ℕ) (T : R) :
    ((1+T) * star (1+T))^p = (T * star T)^p +
      ∑ mask : {b : Fin (2*p) → Bool // b ≠ fun _ => true},
        orderedProduct (fun i => if mask.val i then
          (if signAfter i.val true then T else star T) else 1) := by
  have he : ((1+T) * star (1+T))^p =
      orderedProduct (fun i : Fin (2*p) => 1 + if signAfter i.val true then T else star T) := by
    rw [← orderedProduct_alternating_even]
    congr 1
    funext i
    cases signAfter i.val true <;> simp
  rw [he, orderedProduct_one_add_split, orderedProduct_alternating_even]

theorem list_product_mask {K R : Type*} [Monoid R] (l : List K) (mask : K → Bool) (f : K → R) :
    (l.map (fun i => if mask i then f i else 1)).prod = ((l.filter mask).map f).prod := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : mask a <;> simp [h, ih]

theorem orderedProduct_mask_filter {R : Type*} [Monoid R] (n : ℕ)
    (mask : Fin n → Bool) (f : Fin n → R) :
    orderedProduct (fun i => if mask i then f i else 1) =
      (((List.finRange n).filter mask).map f).prod := by
  rw [orderedProduct, List.ofFn_eq_map, list_product_mask]

theorem nontrivial_mask_length_lt (n : ℕ) (mask : Fin n → Bool) (hm : mask ≠ fun _ => true) :
    ((List.finRange n).filter mask).length < n := by
  have hle := List.length_filter_le mask (List.finRange n)
  by_contra h
  have he : ((List.finRange n).filter mask).length = (List.finRange n).length := by
    simp only [List.length_finRange] at hle ⊢
    omega
  have hall := List.length_filter_eq_length_iff.mp he
  apply hm
  funext i
  exact hall i (List.mem_finRange i)

theorem fullPrefix_trace_expansion [DecidableEq ι] (a b : ι) (M n p : ℕ) :
    groupVectorFunctionalCLM (FreeGroup ι)
      ((fullPrefixSum a b M n * star (fullPrefixSum a b M n))^p) =
      groupVectorFunctionalCLM (FreeGroup ι)
        ((trimmedPrefixSum a b M n * star (trimmedPrefixSum a b M n))^p) +
      ∑ mask : {b : Fin (2*p) → Bool // b ≠ fun _ => true},
        groupVectorFunctionalCLM (FreeGroup ι)
          (orderedProduct (fun i => if mask.val i then
            (if signAfter i.val true then trimmedPrefixSum a b M n
              else star (trimmedPrefixSum a b M n)) else 1)) := by
  rw [fullPrefixSum_eq_one_add_trimmed, identity_perturbation_power_expansion, map_add, map_sum]

end CStarAbsorption
