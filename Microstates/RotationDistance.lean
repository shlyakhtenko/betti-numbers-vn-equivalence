import Microstates.StepIsometry

namespace Microstates.RotationDistance
open TraceDistance TraceProjection InverseRotation StepIsometry
noncomputable section
variable {A I : Type} [CStarAlgebra A] {τ : A →ₗ[ℂ] ℂ}
  {W : ℝ → StarSubalgebra ℂ A} {S : ℝ → I → A}

theorem exact_error (ht : FaithfulTrace τ) {x y : A} (hx : x ∈ unitary A) (hy : y ∈ unitary A) :
    tensorError τ (star x) x (star y) y = 2 * (1 - ‖τ (star x * y)‖ ^ 2) := by
  have e : τ (star y * x) = star (τ (star x * y)) := by
    rw [← ht.star_eq,star_mul,star_star]
  obtain ⟨h1,h2⟩ := Unitary.mem_iff.mp hx
  obtain ⟨h3,h4⟩ := Unitary.mem_iff.mp hy
  simp only [tensorError,pairing,star_star,h1,h2,h3,h4,ht.one,one_mul,
    ht.trace x (star y),ht.trace y (star x),e,Complex.star_def,
    Complex.sub_re,Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.one_re,
    ← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  ring

theorem bound (ht : FaithfulTrace τ) {x y : A} (hx : x ∈ unitary A) (hy : y ∈ unitary A) :
    tensorError τ (star x) x (star y) y ≤ 2 * square τ (x-y) := by
  have e : τ (star y * x) = star (τ (star x * y)) := by
    rw [← ht.star_eq,star_mul,star_star]
  rw [exact_error ht hx hy,square,star_sub,sub_mul,mul_sub (star x),mul_sub (star y),
    (Unitary.mem_iff.mp hx).1,(Unitary.mem_iff.mp hy).1,map_sub,map_sub,map_sub,e,ht.one]
  simp only [Complex.star_def,Complex.sub_re,Complex.conj_re,Complex.one_re,
    ← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  nlinarith [sq_nonneg ((τ (star x * y)).re - 1),sq_nonneg (τ (star x * y)).im]

def run (V X : ℝ → A) (u : ℕ → ℝ) (n : ℕ) :=
  InverseRotation.step (fun t => star (V t)) X u n

theorem compare [DecidableEq I] (i : I) (ht : FaithfulTrace τ) (hs : Increments τ W S)
    {U V : ℝ → A} (hu : InverseRotation.Adapted W U) (hv : InverseRotation.Adapted W V)
    (ux : ∀ s, U s ∈ unitary A) (vx : ∀ s, V s ∈ unitary A)
    {u : ℕ → ℝ} {n : ℕ} {t r : ℝ} (p : Partition u n t)
    (he : ∀ k < n, square τ (U (u k) - V (u k)) ≤ r) :
    square τ (run U (fun s => S s i) u n - run V (fun s => S s i) u n) ≤ t * (2*r) := by
  have eq := integral_sub_square (U := fun s _ => star (U s)) (V := fun s _ => U s)
    (X := fun s _ => star (V s)) (Y := fun s _ => V s)
    {i} (fun _ _ => 1) ht hs (fun s h _ => star_mem (hu s h)) (fun s h _ => hu s h)
      (fun s h _ => star_mem (hv s h)) (fun s h _ => hv s h) p
  simp only [integral,slice,Finset.sum_singleton,piece,one_smul,norm_one,one_pow,one_mul] at eq
  simp only [run,InverseRotation.step,increment,star_star]
  rw [eq]
  calc
    _ ≤ ∑ k ∈ Finset.range n, (u (k+1) - u k) * (2*r) := by
      refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
        ((bound ht (ux _) (vx _)).trans ?_) (sub_nonneg.mpr (p.mono (Nat.le_succ k)))
      exact mul_le_mul_of_nonneg_left (he k (Finset.mem_range.mp hk)) (by norm_num)
    _ = _ := by rw [← Finset.sum_mul,Finset.sum_range_sub,p.last,p.zero,sub_zero]

end
end Microstates.RotationDistance
