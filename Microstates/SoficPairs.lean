import Microstates.SoficNet
import Microstates.IntegralRows

namespace Microstates.SoficPairs
open Complementation Equiv SoficNet MatrixTuple Filter Topology
open scoped InnerProductSpace
noncomputable section
variable {G : Type} [Group G] [DecidableEq G] (M : Models G)
local notation "Op" => (GroupHilbert G →L[ℂ] GroupHilbert G)
abbrev Family := ∀ j, Mat (M.N j)

/-- Integer linear combinations of matched words, including the reversed words. -/
inductive Match : (GroupHilbert G →L[ℂ] GroupHilbert G) → Family M → Prop
  | word (g : G) (a : ∀ j, Perm (Fin (M.N j))) (ha : Acts M g a)
      (hi : Acts M g⁻¹ (fun j => (a j)⁻¹)) :
      Match (IntegralRows.regular g) (fun j => PermTrace.P (M.N j) (a j))
  | zero : Match 0 0
  | add {x y : GroupHilbert G →L[ℂ] GroupHilbert G} {a b : Family M} : Match x a → Match y b → Match (x+y) (a+b)
  | neg {x : GroupHilbert G →L[ℂ] GroupHilbert G} {a : Family M} : Match x a → Match (-x) (-a)

variable {M : Models G} {x y : GroupHilbert G →L[ℂ] GroupHilbert G} {a b : Family M}

theorem product (hx : Match M x a) (hy : Match M y b) : Match M (x*y) (a*b) := by
  induction hx with
  | zero => simpa only [zero_mul] using (Match.zero (M := M))
  | add _ _ h k => rw [add_mul,add_mul]; exact Match.add h k
  | neg _ h => rw [neg_mul,neg_mul]; exact Match.neg h
  | word g p hp hi =>
    induction hy with
    | zero => simpa only [mul_zero] using (Match.zero (M := M))
    | add _ _ h k => rw [mul_add,mul_add]; exact Match.add h k
    | neg _ h => rw [mul_neg,mul_neg]; exact Match.neg h
    | word h q hq hk =>
      have he : Acts M (g*h)⁻¹ (fun j => (p j * q j)⁻¹) := by
        simpa only [mul_inv_rev] using SoficNet.mul M hk hi
      have eq : (fun j => PermTrace.P (M.N j) (p j * q j)) =
          (fun j => PermTrace.P (M.N j) (p j)) * (fun j => PermTrace.P (M.N j) (q j)) :=
        funext fun j => map_mul _ _ _
      rw [← map_mul,← eq]
      exact Match.word _ _ (SoficNet.mul M hp hq) he

theorem generator (g : G) :
    Match M (IntegralRows.evaluate (MonoidAlgebra.of ℤ G g))
      (fun j => PermTrace.P (M.N j) (M.p j g)) := by
  rw [IntegralRows.eval_of]
  exact Match.word g _ (SoficNet.generator M g) (SoficNet.inverse M g)

theorem integral (hx : Match M x a) (j : Index G) (r s : Fin (M.N j)) :
    ∃ z : ℤ, (z : ℂ) = a j r s := by
  induction hx with
  | zero => exact ⟨0, by simp⟩
  | neg _ ih =>
    obtain ⟨z,hz⟩ := ih
    exact ⟨-z, by simp [hz]⟩
  | add _ _ ih ik =>
    obtain ⟨z,hz⟩ := ih
    obtain ⟨w,hw⟩ := ik
    exact ⟨z+w, by simp [hz,hw]⟩
  | word g p _ _ =>
    change ∃ z : ℤ, (z : ℂ) = ((p j)⁻¹).permMatrix ℂ r s
    simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
    split
    · exact ⟨1,by simp⟩
    · exact ⟨0,by simp⟩

theorem sum {ι : Type*} {u : ι → Op} {v : ι → Family M} (s : Finset ι)
    (h : ∀ i, Match M (u i) (v i)) : Match M (∑ i ∈ s, u i) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Match.zero (M := M))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact Match.add (h i) ih

theorem unit : Match M 1 1 := by
  have h := generator (M := M) (1 : G)
  simpa only [map_one, fun j => (M.good j).unit,Pi.one_def] using h

theorem adjoint (hx : Match M x a) : Match M (star x) (star a) := by
  induction hx with
  | zero => simpa only [star_zero] using (Match.zero (M := M))
  | neg _ ih => rw [star_neg,star_neg]; exact Match.neg ih
  | add _ _ ih ik => rw [star_add,star_add]; exact Match.add ih ik
  | word g p hp hi =>
    have he : star (IntegralRows.regular g) = IntegralRows.regular g⁻¹ := by
      change star (leftRegularOperator g) = leftRegularOperator g⁻¹
      rw [ContinuousLinearMap.star_eq_adjoint,leftRegularOperator_adjoint]
    have hf : star (fun j => PermTrace.P (M.N j) (p j)) =
        (fun j => PermTrace.P (M.N j) ((p j)⁻¹)) :=
      funext fun j => PermTrace.adjoint _
    rw [he,hf]
    exact Match.word _ _ hi (by simpa only [inv_inv] using hp)

theorem limit (hx : Match M x a) :
    Tendsto (fun j => tr (a j)) atTop (𝓝 (groupVectorFunctional x)) := by
  induction hx with
  | zero => simp [tr,groupVectorFunctional]
  | neg _ ih =>
    simpa only [tr,Pi.neg_apply,Matrix.trace_neg,neg_div,groupVectorFunctional,
      ContinuousLinearMap.neg_apply,inner_neg_right] using ih.neg
  | add _ _ ih ik =>
    simpa only [tr,Pi.add_apply,Matrix.trace_add,add_div,groupVectorFunctional,
      ContinuousLinearMap.add_apply,inner_add_right] using ih.add ik
  | word g p hp hi =>
    have he : groupVectorFunctional (IntegralRows.regular g) = if g = 1 then 1 else 0 := by
      rw [groupVectorFunctional]
      change inner ℂ (groupDelta (1 : G)) (leftRegular g (groupDelta 1)) = _
      rw [leftRegular_delta,mul_one,orthonormal_iff_ite.mp (groupDelta_orthonormal G)]
      simp [eq_comm]
    rw [he]
    exact SoficNet.trace M (tracks_of_acts M hp)

theorem model (D : MonoidAlgebra ℤ G) :
    ∃ a : Family M, Match M (IntegralRows.evaluate D) a := by
  let H : AddSubgroup Op :=
    { carrier := {x | ∃ a : Family M, Match M x a}
      zero_mem' := ⟨_, Match.zero⟩
      add_mem' := by
        rintro x y ⟨a,ha⟩ ⟨b,hb⟩
        exact ⟨_,Match.add ha hb⟩
      neg_mem' := by
        rintro x ⟨a,ha⟩
        exact ⟨_,Match.neg ha⟩ }
  change IntegralRows.evaluate D ∈ H
  refine MonoidAlgebra.induction_on (p := fun X => IntegralRows.evaluate X ∈ H) D (fun g => ⟨_,generator g⟩) ?_ ?_
  · intro x y hx hy
    rw [map_add]
    exact H.add_mem hx hy
  · intro z x hx
    rw [map_smul]
    exact H.zsmul_mem hx z

end
end Microstates.SoficPairs
