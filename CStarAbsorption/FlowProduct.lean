import CStarAbsorption.LocalFlowSubdivision
import Mathlib.Algebra.Star.StarAlgHom

/-! # A monoid encoding the unitary cocycle multiplication law -/
namespace CStarAbsorption
variable {B : Type*} [Ring B] [Algebra ℂ B] [StarRing B]

@[ext] structure FlowProduct (α : ℝ → B →⋆ₐ[ℂ] B) where
  time : ℝ
  value : B

abbrev flowProductMonoid (α : ℝ → B →⋆ₐ[ℂ] B)
    (hzero : α 0 = 1) (hadd : ∀ s t, α (s + t) = α s * α t) :
    Monoid (FlowProduct α) where
  one := ⟨0, 1⟩
  mul x y := ⟨x.time + y.time, α x.time y.value * x.value⟩
  one_mul x := by
    change (⟨0 + x.time, α 0 x.value * 1⟩ : FlowProduct α) = x
    apply FlowProduct.ext
    · exact zero_add _
    · rw [hzero, mul_one]; rfl
  mul_one x := by
    change (⟨x.time + 0, α x.time 1 * x.value⟩ : FlowProduct α) = x
    apply FlowProduct.ext
    · exact add_zero _
    · rw [map_one, one_mul]
  mul_assoc x y z := by
    change (⟨(x.time + y.time) + z.time,
      α (x.time + y.time) z.value * (α x.time y.value * x.value)⟩ : FlowProduct α) =
      ⟨x.time + (y.time + z.time), α x.time (α y.time z.value * y.value) * x.value⟩
    apply FlowProduct.ext
    · exact add_assoc _ _ _
    · rw [hadd, map_mul, mul_assoc]; rfl

attribute [local instance] flowProductMonoid

theorem flowProduct_pow_time (α : ℝ → B →⋆ₐ[ℂ] B)
    (hzero : α 0 = 1) (hadd : ∀ s t, α (s + t) = α s * α t)
    (x : FlowProduct α) (n : ℕ) :
    letI := flowProductMonoid α hzero hadd
    (x ^ n).time = (n : ℝ) * x.time := by
  letI := flowProductMonoid α hzero hadd
  induction n with
  | zero => simp only [pow_zero, Nat.cast_zero, zero_mul]; rfl
  | succ n ih =>
    rw [pow_succ]
    change (x ^ n).time + x.time = _
    rw [ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul]

noncomputable def globalizeLocalCocycle (α : ℝ → B →⋆ₐ[ℂ] B)
    (hzero : α 0 = 1) (hadd : ∀ s t, α (s + t) = α s * α t)
    (U : ℝ → B) (ε : ℝ) (hε : 0 < ε) (t : ℝ) : B :=
  letI := flowProductMonoid α hzero hadd
  (globalizeLocalFlow (fun u => (⟨u, U u⟩ : FlowProduct α)) ε hε t).value

theorem globalizeCocycle_time (α : ℝ → B →⋆ₐ[ℂ] B)
    (hzero : α 0 = 1) (hadd : ∀ s t, α (s + t) = α s * α t)
    (U : ℝ → B) (ε : ℝ) (hε : 0 < ε) (t : ℝ) :
    letI := flowProductMonoid α hzero hadd
    (globalizeLocalFlow (fun u => (⟨u, U u⟩ : FlowProduct α)) ε hε t).time = t := by
  letI := flowProductMonoid α hzero hadd
  let n := (exists_localFlow_subdivision ε hε t).choose
  have hn : (n : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (exists_localFlow_subdivision ε hε t).choose_spec.1
  change ((⟨t / n, U (t / n)⟩ : FlowProduct α) ^ n).time = t
  rw [flowProduct_pow_time α hzero hadd]
  change (n : ℝ) * (t / n) = t
  field_simp

theorem globalizeLocalCocycle_local (α : ℝ → B →⋆ₐ[ℂ] B)
    (hzero : α 0 = 1) (hadd : ∀ s t, α (s + t) = α s * α t)
    (U : ℝ → B) (ε : ℝ) (hε : 0 < ε) (hU0 : U 0 = 1)
    (hc : ∀ s t, |s| + |t| < ε → U (s + t) = α s (U t) * U s)
    (t : ℝ) (ht : |t| < ε) : globalizeLocalCocycle α hzero hadd U ε hε t = U t := by
  letI := flowProductMonoid α hzero hadd
  have hz : (⟨0, U 0⟩ : FlowProduct α) = 1 := by
    apply FlowProduct.ext
    · rfl
    · exact hU0
  have ha (s t : ℝ) (hst : |s| + |t| < ε) :
      (⟨s + t, U (s + t)⟩ : FlowProduct α) = ⟨s, U s⟩ * ⟨t, U t⟩ := by
    apply FlowProduct.ext
    · rfl
    · exact hc s t hst
  exact congrArg FlowProduct.value (globalizeLocalFlow_local
    (fun u => (⟨u, U u⟩ : FlowProduct α)) ε hε hz ha t ht)

theorem globalizeLocalCocycle_add (α : ℝ → B →⋆ₐ[ℂ] B)
    (hzero : α 0 = 1) (hadd : ∀ s t, α (s + t) = α s * α t)
    (U : ℝ → B) (ε : ℝ) (hε : 0 < ε) (hU0 : U 0 = 1)
    (hc : ∀ s t, |s| + |t| < ε → U (s + t) = α s (U t) * U s)
    (s t : ℝ) : globalizeLocalCocycle α hzero hadd U ε hε (s + t) =
      α s (globalizeLocalCocycle α hzero hadd U ε hε t) *
        globalizeLocalCocycle α hzero hadd U ε hε s := by
  letI := flowProductMonoid α hzero hadd
  have hz : (⟨0, U 0⟩ : FlowProduct α) = 1 := by
    apply FlowProduct.ext
    · rfl
    · exact hU0
  have ha (s t : ℝ) (hst : |s| + |t| < ε) :
      (⟨s + t, U (s + t)⟩ : FlowProduct α) = ⟨s, U s⟩ * ⟨t, U t⟩ := by
    apply FlowProduct.ext
    · rfl
    · exact hc s t hst
  have he := congrArg FlowProduct.value (globalizeLocalFlow_add
    (fun u => (⟨u, U u⟩ : FlowProduct α)) ε hε hz ha s t)
  change globalizeLocalCocycle α hzero hadd U ε hε (s + t) =
    α ((globalizeLocalFlow (fun u => (⟨u, U u⟩ : FlowProduct α)) ε hε s).time)
      (globalizeLocalCocycle α hzero hadd U ε hε t) *
        globalizeLocalCocycle α hzero hadd U ε hε s at he
  rwa [globalizeCocycle_time α hzero hadd] at he

end CStarAbsorption
