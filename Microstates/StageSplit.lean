import Microstates.AbelianProduct
import Microstates.StageFactors

/-! Each of the new sides has exactly 2^k equal-weight copies of L(ℱ₃). -/
namespace Microstates.StageSplit
open scoped Classical
open StagePairs StageFactors StageAttachment TracialDiagram AbelianProduct
noncomputable section
variable (n k : ℕ)
local instance ab : CommGroup (D n k) :=
  { (inferInstance : Group (D n k)) with mul_comm := fun a b => (abelian n k a b).eq }

local instance finiteBase : Fintype (D n k) := Fintype.ofFinite _

def Blocks : Prop :=
  Fintype.card (AddChar (Additive (D n k)) ℂ) = 2^k ∧
    Splits (D n k) (FreeGroup (Fin 3))

theorem blocks (h : k ≤ n) : Blocks n k := by
  refine ⟨?_,AbelianProduct.split _ _⟩
  rw [AddChar.card_eq,Fintype.card_congr (Additive.toMul : Additive (D n k) ≃ D n k),
    ← Nat.card_eq_fintype_card,StagePairs.order h]

theorem stages :
    (Realized (freshDiagram n) ∧ Blocks (n+4) (n+2)) ∧
    (Realized (firstDiagram n) ∧ Blocks (n+3) n) ∧
    (Realized (secondDiagram n) ∧ Blocks (n+3) (n+1)) :=
  ⟨⟨fresh n,blocks _ _ (by omega)⟩,⟨initial n,blocks _ _ (by omega)⟩,
    ⟨secondStage n,blocks _ _ (by omega)⟩⟩

end
end Microstates.StageSplit
