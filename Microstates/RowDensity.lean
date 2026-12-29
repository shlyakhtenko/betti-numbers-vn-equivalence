import Microstates.AntiGram
import Microstates.CutColumn
import Microstates.RowSupport

namespace Microstates.RowDensity
open Complementation Blocks MatrixTrace CutColumn
open scoped ComplexOrder InnerProductSpace
noncomputable section
variable {F G N : Type*} [Group G] [Fintype F] [CStarAlgebra N] [PartialOrder N] [StarOrderedRing N]
  (φ : N →ₚ[ℂ] ℂ) (f : (groupVonNeumannAlgebra G).toStarSubalgebra →⋆ₐ[ℂ] N)
  {Q : Matrix F F N}
local notation "H" => PiLp 2 (fun _ : F => GroupHilbert G)
local notation "K" => PiLp 2 (fun _ : F => φ.GNS)

def lift (Q : Matrix F F N) : (F → (groupVonNeumannAlgebra G).toStarSubalgebra) →ₗ⋆[ℂ] K :=
  (CutRows.U φ Q).comp (LinearMap.pi fun i => f.toLinearMap.comp (LinearMap.proj i))

variable (hQ : IsStarProjection Q) (central : ∀ i j a, φ (Q i j * a) = φ (a * Q i j))
  (rest : ∀ a, φ (f a) = groupVectorFunctional a.val)

include hQ central rest in
theorem contract (x : F → (groupVonNeumannAlgebra G).toStarSubalgebra) :
    ‖lift φ f Q x‖ ≤ 1 * ‖J x‖ := by
  rw [one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [CutColumn.norm]
  apply (CutRows.contraction φ hQ central (fun i => f (x i))).trans_eq
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← map_star, ← map_mul, rest]
  rfl

def V (Q : Matrix F F N) : H →L⋆[ℂ] K := (lift φ f Q).extendOfNorm J

include hQ central rest in
theorem extend (x : F → (groupVonNeumannAlgebra G).toStarSubalgebra) :
    V φ f Q (J x) = CutRows.U φ Q (fun i => f (x i)) :=
  LinearMap.extendOfNorm_eq (f := lift φ f Q) denseJ ⟨1,contract φ f hQ central rest⟩ x

include hQ central rest in
theorem order {P : H →L[ℂ] H} (m : InAlgebra P) (hp : IsStarProjection P)
    (s : ∀ j k, ∑ i, f (entries m j i) * Q i k = Q j k) :
    AntiGram.X (V φ f Q) ≤ P := by
  apply AntiGram.le _ hp
  intro z
  refine denseJ.induction ?_ (isClosed_le (by fun_prop) (by fun_prop)) z
  rintro _ ⟨x,rfl⟩
  have adj (i j) : star (entries m i j) = entries m j i := by
    apply Subtype.ext
    change star (block P i j) = block P j i
    rw [← block_star, hp.isSelfAdjoint.star_eq]
  rw [← act m, extend φ f hQ central rest, ← RowSupport.supported φ f adj s x]
  simpa only [one_mul] using contract φ f hQ central rest ((entries m).mulVec x)

end
end Microstates.RowDensity
