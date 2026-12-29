import Microstates.EdgeTrace
import Microstates.WickCalculus

namespace Microstates.EdgeBound
open CStarAbsorption WickChain EdgeShift
open scoped ComplexOrder
noncomputable section
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]
    (τ : FaithfulTracialState A) {x p q : A}

structure Law (τ : FaithfulTracialState A) (p q x : A) : Prop where
  pair : Pair p q
  adj : IsSelfAdjoint x
  supp : (p+q)*x = x
  poly : ∀ v, v = p ∨ v = q → ∀ f : Polynomial ℂ,
    τ.positiveMap (v * Polynomial.aeval x f) =
      τ.positiveMap v * vacuumFunctional (Polynomial.aeval (semicircularOperator PUnit.{1}) f)

attribute [local instance] listHilbert_nontrivial

omit [StarOrderedRing A] [Nontrivial A] in
theorem power (L : Law τ p q x) {k : ℕ} (hk : k ≠ 0) :
    τ.positiveMap (x^k) = τ.positiveMap (p+q) *
      vacuumFunctional (semicircularOperator PUnit.{1} ^ k) := by
  have e : (p+q)*x^k = x^k := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [pow_succ',← mul_assoc,L.supp]
  have z := congrArg₂ (· + ·) (L.poly p (.inl rfl) (Polynomial.X^k))
    (L.poly q (.inr rfl) (Polynomial.X^k))
  simpa only [map_pow,Polynomial.aeval_X,← map_add,← add_mul,e] using z

theorem bound (L : Law τ p q x) : ‖x‖ ≤ 2 := by
  let a : A := ((2 : ℂ)^2) • (1 : A)
  have ha : 0 ≤ a := by
    have e : a = (1 : A) + 1 + 1 + 1 := by
      unfold a
      rw [show (2 : ℂ)^2 = 1+1+1+1 by norm_num, add_smul, add_smul, add_smul, one_smul]
    rw [e]
    exact add_nonneg (add_nonneg (add_nonneg zero_le_one zero_le_one) zero_le_one) zero_le_one
  have eq : ‖a‖ = 2 ^ 2 := by simp [a, norm_smul]
  have proj : star (p+q)*(p+q) = p+q := by
    have h := L.pair
    rw [star_add,h.adjp,h.adjq,add_mul,mul_add,mul_add,h.pp,h.qq,h.pq,h.qp,add_zero,zero_add]
  have r : ‖τ.positiveMap (p+q)‖ ≤ 1 := by
    have z := star_mul_self_nonneg (1-(p+q))
    rw [star_sub,star_one,sub_mul,one_mul,mul_sub,mul_one,proj,star_add,L.pair.adjp,L.pair.adjq,sub_self,sub_zero] at z
    have pos := τ.positiveMap.map_nonneg (star_mul_self_nonneg (p+q))
    rw [proj] at pos
    have le : τ.positiveMap (p+q) ≤ τ.positiveMap 1 := τ.positiveMap.monotone (sub_nonneg.mp z)
    rw [τ.normalized] at le
    rw [Complex.eq_coe_norm_of_nonneg pos] at le
    exact_mod_cast le
  have le : ‖star x * x‖ ≤ ‖a‖ := by
    apply faithfulState_norm_le_of_moments_le τ a _ ha (star_mul_self_nonneg x)
    intro n
    by_cases hn : n = 0
    · simp [hn]
    rw [L.adj.star_eq,← sq,← pow_mul,power τ L (mul_ne_zero (by norm_num) hn)]
    calc
      _ ≤ _ := Complex.re_le_norm _
      _ ≤ ‖vacuumFunctional (semicircularOperator PUnit.{1} ^ (2*n))‖ := by
        rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) r
      _ ≤ _ := vacuumFunctional_norm_le _
      _ ≤ _ := norm_pow_le _ _
      _ ≤ (2 : ℝ) ^ (2*n) := pow_le_pow_left₀ (norm_nonneg _) (semicircularOperator_norm_le _) _
      _ = _ := by
        simp [a, smul_pow, τ.normalized, pow_mul]
        exact (show (((2 : ℂ)^2)^n).re = ((2 : ℝ)^2)^n by norm_cast).symm
  rw [CStarRing.norm_star_mul_self, eq] at le
  nlinarith [norm_nonneg x]

end
end Microstates.EdgeBound
