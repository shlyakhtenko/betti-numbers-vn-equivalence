import Microstates.StageICC
import Microstates.Regular

namespace Microstates.StageFactor
open Complementation FreeICC
open scoped Classical
variable {G : Type*} [Group G]

theorem concentrated (x : GroupHilbert G)
    (h : ∀ g : G, rightRegular g⁻¹ x = leftRegular g x)
    (k : G) (hk : (conjugates k).Infinite) : x k = 0 := by
  have e (y : conjugates k) : x y.val = x k := by
    obtain ⟨y,g,rfl⟩ := y
    have he := congrArg (fun z : GroupHilbert G => z (g * k)) (h g)
    simpa only [rightRegular_apply,leftRegular_apply,inv_mul_cancel_left] using he
  letI := hk.to_subtype
  have hs : Summable (fun _ : conjugates k => ‖x k‖ ^ 2) :=
    ((Regular.square_sum x).summable.subtype (conjugates k)).congr fun y => by
      simp only [Function.comp_apply,e]
  simpa using (summable_const_iff _).mp hs

theorem scalar (icc : ∀ g : G, g ≠ 1 → (conjugates g).Infinite)
    (T : GroupHilbert G →L[ℂ] GroupHilbert G) (ht : T ∈ groupVonNeumannAlgebra G)
    (hc : T ∈ (groupVonNeumannAlgebra G).commutant) :
    T = groupVectorFunctional T • (1 : GroupHilbert G →L[ℂ] GroupHilbert G) := by
  let x := T (groupDelta (1 : G))
  have h (g : G) : rightRegular g⁻¹ x = leftRegular g x := by
    have he := DFunLike.congr_fun (VonNeumannAlgebra.mem_commutant_iff.mp hc _
      (leftRegularOperator_mem_groupVonNeumann g)) (groupDelta 1)
    change leftRegular g x = T (leftRegular g (groupDelta 1)) at he
    rw [leftRegular_delta,mul_one,groupVonNeumann_apply_delta ht] at he
    exact he.symm
  apply groupVonNeumann_ext ht ((groupVonNeumannAlgebra G).toStarSubalgebra.smul_mem
    (groupVonNeumannAlgebra G).toStarSubalgebra.one_mem (groupVectorFunctional T))
  apply lp.ext
  funext k
  change x k = groupVectorFunctional T * groupDelta (1 : G) k
  by_cases he : k = 1
  · subst k
    rw [groupVectorFunctional,groupDelta_inner]
    simp [x,groupDelta_eq_single]
  · rw [concentrated x h k (icc k he)]
    simp [groupDelta_eq_single,he]

theorem stages (n : ℕ) (T : GroupHilbert (StageModel.G n) →L[ℂ] GroupHilbert (StageModel.G n))
    (ht : T ∈ groupVonNeumannAlgebra (StageModel.G n))
    (hc : T ∈ (groupVonNeumannAlgebra (StageModel.G n)).commutant) :
    T = groupVectorFunctional T • (1 : GroupHilbert (StageModel.G n) →L[ℂ] GroupHilbert (StageModel.G n)) :=
  scalar (StageICC.stages n) T ht hc

end Microstates.StageFactor
