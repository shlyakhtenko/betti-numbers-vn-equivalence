import Microstates.FiniteUnits

namespace Microstates.FinitePermutation
open CyclicSlices FiniteUnits
open scoped Classical
noncomputable section
variable {A B : Type} [CStarAlgebra A] [Group B] [Fintype B] {τ : A →ₗ[ℂ] ℂ}
    (P : Partition τ B) (u : B → unitary A)
    (hu : ∀ i, (u i).val * P.p 1 * star (u i).val = P.p i)

def act (g : B) := ∑ i, entry P 1 u (g*i) i

include hu in
theorem one : act P u 1 = 1 := by
  simp only [act,one_mul,entry,diag P 1 u hu,P.total]

include hu in
theorem mul (g h : B) : act P u (g*h) = act P u g * act P u h := by
  unfold act
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul]
  simp only [mult P 1 u hu,Finset.sum_ite_eq',Finset.mem_univ,if_true,mul_assoc]

theorem adj (g : B) : star (act P u g) = act P u g⁻¹ := by
  rw [act,star_sum,act]
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ ?_
  intro i
  simp [entry,star_mul]

def rep (hu : ∀ i, (u i).val * P.p 1 * star (u i).val = P.p i) :
    B →* unitary A where
  toFun g := ⟨act P u g,by
    constructor
    · rw [adj,← mul P u hu,inv_mul_cancel,one P u hu]
    · rw [adj,← mul P u hu,mul_inv_cancel,one P u hu]⟩
  map_one' := Subtype.ext (one P u hu)
  map_mul' g h := Subtype.ext (mul P u hu g h)

theorem trace (tr : ∀ a b, τ (a*b) = τ (b*a)) (g : B) (hg : g ≠ 1) :
    τ (rep P u hu g).val = 0 := by
  change τ (act P u g) = 0
  rw [act,map_sum]
  exact Finset.sum_eq_zero fun i _ => traceOff P 1 u hu tr (fun e =>
    hg (mul_right_cancel (e.trans (one_mul i).symm)))

end
end Microstates.FinitePermutation
