import Microstates.TreeRoute
import Microstates.PathCoefficient

namespace Microstates.RouteValue
open Complementation RangeTrace MatrixLimit PathCoefficient
open scoped Classical
noncomputable section
variable {G F Ω : Type} [Group G] [Fintype F]
local notation "HF" => PiLp 2 (fun _ : F => GroupHilbert G)
local notation "Code" => List (G × Option F × Option F)

def atom (x : G) : Option F → HF
  | none => 0
  | some i => PiLp.single 2 i (groupDelta x)

def vector : G → Code → HF
  | _, [] => 0
  | x, (y,i,j)::l => atom x i - atom y j + vector y l

theorem finiteAtom (x : G) (i : Option F) :
    atom x i ∈ Submodule.span ℂ (basisSet F G) := by
  cases i with
  | none => exact Submodule.zero_mem _
  | some j => exact Submodule.subset_span ⟨j,x,rfl⟩

theorem finite (x : G) (l : Code) :
    vector x l ∈ Submodule.span ℂ (basisSet F G) := by
  induction l generalizing x with
  | nil => exact Submodule.zero_mem _
  | cons a l ih =>
    obtain ⟨y,i,j⟩ := a
    exact Submodule.add_mem _ (Submodule.sub_mem _ (finiteAtom x i) (finiteAtom y j)) (ih y)

def read (w : HF) (x : G) : Option F → ℂ
  | none => 0
  | some i => w i x

theorem pairing (w : HF) (x k : G) (i : Option F) :
    inner ℂ (diagMap F (rightRegularOperator k⁻¹) (atom x i)) w = read w (x*k) i := by
  cases i with
  | none => simp [atom,read]
  | some i =>
    change inner ℂ (Reducing.diag (rightRegularOperator k⁻¹)
      (PiLp.single 2 i (groupDelta x) : HF)) w = _
    rw [Reducing.diag_single]
    change inner ℂ (PiLp.single 2 i (rightRegular k⁻¹ (groupDelta x)) : HF) w = _
    rw [rightRegular_delta,inv_inv,← Blocks.adjoint_proj_apply,ContinuousLinearMap.adjoint_inner_left,
      groupDelta_inner]
    rfl

theorem telescope (T : Ω → SimpleGraph G) (label : Ω → G → G → Option F × Option F)
    (ω : Ω) (w : HF) (k : G) (p : G → ℂ)
    (hp : ∀ x y, (T ω).Adj x y → p (y*k) - p (x*k) =
      read w (x*k) (label ω x y).1 - read w (y*k) (label ω x y).2)
    (z x : G) (l : Code) (h : TreeRoute.Valid T label ω z x l) :
    evaluate (vector x) w l k = p (z*k) - p (x*k) := by
  induction l generalizing x with
  | nil =>
    have e : x = z := h
    simp [evaluate,vector,e]
  | cons a l ih =>
    obtain ⟨y,i,j⟩ := a
    obtain ⟨hxy,he,hr⟩ := h
    have e := hp x y hxy
    rw [he] at e
    have h' := ih y hr
    unfold evaluate at *
    rw [vector,map_add,map_sub,inner_add_left,inner_sub_left,pairing,pairing,h',← e]
    abel

end
end Microstates.RouteValue
