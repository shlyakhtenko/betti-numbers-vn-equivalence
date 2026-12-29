import FreeComplements.Group.AmplifyingFreeness
import CStarAbsorption.ShortWordMoments

namespace FreeComplements
open CStarAbsorption Complementation
variable {G : Type*} [Group G]

noncomputable def trimmedAmplifyingOperator (a h : G) (m : ℕ) :
    GroupHilbert G →L[ℂ] GroupHilbert G :=
  ∑ j : Fin m, leftRegularOperator (amplifyingPrefix a h m (j.val + 1))

theorem amplifyingOperator_eq_one_add_trimmed (a h : G) (m : ℕ) :
    amplifyingOperator a h m = 1 + trimmedAmplifyingOperator a h m := by
  classical
  rw [amplifyingOperator, Finset.sum_range_succ']
  simp only [amplifyingPrefix, leftRegularOperator_one]
  rw [add_comm]
  congr 1
  exact (Fin.sum_univ_eq_sum_range _ m).symm

open Filter in
theorem trimmedAmplifying_moments_tendsto_catalan (a h : G)
    (hpair : Function.Injective (FreeGroup.lift (fun b : Bool => cond b a h))) (p : ℕ) :
    Tendsto (fun m : ℕ => ((m : ℝ) ^ p)⁻¹ • groupVectorFunctionalCLM G
      ((trimmedAmplifyingOperator a h m * star (trimmedAmplifyingOperator a h m)) ^ p))
      atTop (nhds (catalan p : ℂ)) := by
  classical
  have ht := normalized_trace_power_varying_tendsto_catalan (fun m => Fin m) p
    (fun m i => amplifyingPrefix a h m (i.val + 1)) (fun _ _ => 1)
    (fun _ _ => by simp) (fun _ _ => by simp)
    (by simpa only [Fintype.card_fin] using (tendsto_id : Tendsto (fun m : ℕ => m) atTop atTop))
    (amplifyingPrefix_eventual_balance a h hpair p true)
    (by simpa only [Fintype.card_fin] using
      normalized_maximalNonfree_amplifying_tendsto_zero a h hpair p)
  simpa only [Fintype.card_fin, one_smul, trimmedAmplifyingOperator] using ht


open Filter in
theorem trimmedAmplifying_short_moments_tendsto_zero (a h : G)
    (hpair : Function.Injective (FreeGroup.lift (fun b : Bool => cond b a h)))
    (L p : ℕ) (hL : L < 2 * p) (sign : Fin L → Bool) :
    Tendsto (fun m : ℕ => ((m : ℝ) ^ p)⁻¹ • groupVectorFunctionalCLM G
      (orderedProduct (fun i => if sign i then trimmedAmplifyingOperator a h m
        else star (trimmedAmplifyingOperator a h m)))) atTop (nhds 0) := by
  classical
  have hb : ∀ᶠ m in atTop, ∀ x : Fin L → Fin m,
      signedWordEval (fun j : Fin m => amplifyingPrefix a h m (j.val + 1))
        (List.ofFn (fun i => (x i, sign i))) = 1 →
        ∀ j, signedDegree (List.ofFn (fun i => (x i, sign i))) j = 0 := by
    filter_upwards [eventually_ge_atTop L] with m hm
    intro x hx
    exact amplifyingPrefix_short_relation_degrees a h hpair m _
      (by simpa only [List.length_ofFn] using (show L < m + 2 by omega)) hx
  have ht := normalized_short_signed_trace_tendsto_zero (fun m => Fin m) L p hL sign
    (fun m j => amplifyingPrefix a h m (j.val + 1)) (fun _ _ _ => 1)
    (fun _ _ _ => by simp)
    (by simpa only [Fintype.card_fin] using (tendsto_id : Tendsto (fun m : ℕ => m) atTop atTop)) hb
  apply ht.congr'
  apply Eventually.of_forall
  intro m
  dsimp only
  simp only [Fintype.card_fin]
  congr 2
  congr 1
  funext i
  cases hi : sign i <;> simp [trimmedAmplifyingOperator, star_sum,
    ContinuousLinearMap.star_eq_adjoint, leftRegularOperator_adjoint]


open Filter in
theorem trimmedAmplifying_mask_trace_tendsto_zero (a h : G)
    (hpair : Function.Injective (FreeGroup.lift (fun b : Bool => cond b a h))) (p : ℕ)
    (mask : Fin (2 * p) → Bool) (hm : mask ≠ fun _ => true) :
    Tendsto (fun m : ℕ => ((m : ℝ) ^ p)⁻¹ • groupVectorFunctionalCLM G
      (orderedProduct (fun i => if mask i then
        (if signAfter i.val true then trimmedAmplifyingOperator a h m
          else star (trimmedAmplifyingOperator a h m)) else 1))) atTop (nhds 0) := by
  classical
  simp_rw [orderedProduct_mask_get]
  exact trimmedAmplifying_short_moments_tendsto_zero a h hpair _ p
    (nontrivial_mask_length_lt (2 * p) mask hm)
    (fun i => signAfter (((List.finRange (2 * p)).filter mask).get i).val true)

theorem amplifyingOperator_trace_expansion (a h : G) (m p : ℕ) :
    groupVectorFunctionalCLM G ((amplifyingOperator a h m * star (amplifyingOperator a h m)) ^ p) =
      groupVectorFunctionalCLM G
        ((trimmedAmplifyingOperator a h m * star (trimmedAmplifyingOperator a h m)) ^ p) +
      ∑ mask : {b : Fin (2 * p) → Bool // b ≠ fun _ => true},
        groupVectorFunctionalCLM G (orderedProduct (fun i => if mask.val i then
          (if signAfter i.val true then trimmedAmplifyingOperator a h m
            else star (trimmedAmplifyingOperator a h m)) else 1)) := by
  classical
  rw [amplifyingOperator_eq_one_add_trimmed, identity_perturbation_power_expansion,
    map_add, map_sum]

open Filter in
theorem amplifyingOperator_moments_tendsto_catalan (a h : G)
    (hpair : Function.Injective (FreeGroup.lift (fun b : Bool => cond b a h))) (p : ℕ) :
    Tendsto (fun m : ℕ => ((m : ℝ) ^ p)⁻¹ • groupVectorFunctionalCLM G
      ((amplifyingOperator a h m * star (amplifyingOperator a h m)) ^ p))
      atTop (nhds (catalan p : ℂ)) := by
  classical
  simp_rw [amplifyingOperator_trace_expansion, smul_add, Finset.smul_sum]
  have hs := tendsto_finsetSum
    (Finset.univ : Finset {b : Fin (2 * p) → Bool // b ≠ fun _ => true})
    (fun mask _ => trimmedAmplifying_mask_trace_tendsto_zero a h hpair p
      mask.val mask.property)
  simpa only [Finset.sum_const_zero, add_zero] using
    (trimmedAmplifying_moments_tendsto_catalan a h hpair p).add hs

noncomputable def normalizedAmplifyingSquare (a h : G) (m : ℕ) :
    GroupHilbert G →L[ℂ] GroupHilbert G :=
  (m : ℝ)⁻¹ • (amplifyingOperator a h m * star (amplifyingOperator a h m))

open Filter in
theorem normalizedAmplifyingSquare_moments_tendsto_catalan (a h : G)
    (hpair : Function.Injective (FreeGroup.lift (fun b : Bool => cond b a h))) (p : ℕ) :
    Tendsto (fun m : ℕ => groupVectorFunctionalCLM G
      (normalizedAmplifyingSquare a h m ^ p)) atTop (nhds (catalan p : ℂ)) := by
  classical
  simpa [normalizedAmplifyingSquare, smul_pow, map_smul, inv_pow] using
    amplifyingOperator_moments_tendsto_catalan a h hpair p


theorem normalizedAmplifyingSquare_zeroth_moment (a h : G) (m : ℕ) :
    groupVectorFunctionalCLM G (normalizedAmplifyingSquare a h m ^ 0) = 1 := by
  classical
  simpa only [pow_zero] using groupVectorFunctional_one G

open Filter in
theorem normalizedAmplifyingSquare_polynomial_moments_tendsto (a h : G)
    (hpair : Function.Injective (FreeGroup.lift (fun b : Bool => cond b a h)))
    (f : Polynomial ℝ) :
    Tendsto (fun m : ℕ => groupVectorFunctionalCLM G
      (Polynomial.aeval (normalizedAmplifyingSquare a h m) f)) atTop
      (nhds (∑ k ∈ Finset.range (f.natDegree + 1), f.coeff k • (catalan k : ℂ))) := by
  classical
  have ht := tendsto_finsetSum (Finset.range (f.natDegree + 1)) (fun k _ =>
    (normalizedAmplifyingSquare_moments_tendsto_catalan a h hpair k).const_smul (f.coeff k))
  apply ht.congr'
  apply Eventually.of_forall
  intro m
  simp [Polynomial.aeval_eq_sum_range]
end FreeComplements
