import Microstates.CyclicSlices

namespace Microstates.FiniteUnits
open CyclicSlices
open scoped Classical
noncomputable section
variable {A I : Type} [CStarAlgebra A] [Fintype I] {τ : A →ₗ[ℂ] ℂ}
    (P : Partition τ I) (o : I) (u : I → unitary A)
    (hu : ∀ i, (u i).val * P.p o * star (u i).val = P.p i)

def v (i : I) := (u i).val * P.p o

include hu in
theorem diag (i : I) : v P o u i * star (v P o u i) = P.p i := by
  rw [v,star_mul,P.adj,← mul_assoc,mul_assoc (u i).val,P.idem,hu]

include hu in
theorem supp (i : I) : P.p i * v P o u i = v P o u i := by
  rw [← hu i,v,mul_assoc,← mul_assoc (star (u i).val),(u i).property.1,one_mul,
    mul_assoc,P.idem]

include hu in
theorem delta (i j : I) :
    star (v P o u i) * v P o u j = if i = j then P.p o else 0 := by
  by_cases h : i = j
  · subst j
    rw [if_pos rfl,v,star_mul,P.adj,mul_assoc,← mul_assoc (star (u i).val),
      (u i).property.1,one_mul,P.idem]
  · rw [if_neg h,← supp P o u hu i,← supp P o u hu j,star_mul,P.adj,
      mul_assoc,← mul_assoc (P.p i),P.orth i j h,zero_mul,mul_zero]

def entry (i j : I) := v P o u i * star (v P o u j)

include hu in
theorem mult (i j k l : I) :
    entry P o u i j * entry P o u k l = if j = k then entry P o u i l else 0 := by
  unfold entry
  rw [mul_assoc,← mul_assoc (star _),delta P o u hu]
  split
  · rw [← mul_assoc,v,mul_assoc (u i).val,P.idem]
  · rw [zero_mul,mul_zero]

include hu in
theorem traceOff (tr : ∀ a b, τ (a*b) = τ (b*a)) {i j : I} (h : i ≠ j) :
    τ (entry P o u i j) = 0 := by
  rw [entry,tr,delta P o u hu,if_neg h.symm,map_zero]

end
end Microstates.FiniteUnits
