import Microstates.StageRank
import Microstates.Coboundary

namespace Microstates.FiniteRestriction
open Complementation FreeComplements StageCoordinates StageCocycle Reducing Rectangular
noncomputable section
variable {G F : Type} [Group G] [Fintype F]
local notation "H" => GroupHilbert G
local notation "W" => PiLp 2 (fun _ : Option (Fin 6) => H)
local notation "V" => PiLp 2 (fun _ : F => H)
local notation "Op" => (H →L[ℂ] H)
local notation "Comm" => Set.centralizer (groupStarAlgebra G : Set Op)

def values (y : F → G) (c : G → H) : V := WithLp.toLp 2 (fun i => c (y i))

def space (y : F → G) : Submodule ℂ V where
  carrier := {v | ∃ c : G → H, IsRegularCocycle c ∧ values y c = v}
  zero_mem' := ⟨fun _ => 0,fun _ _ => by simp,rfl⟩
  add_mem' := by
    rintro _ _ ⟨c,hc,rfl⟩ ⟨b,hb,rfl⟩
    refine ⟨fun g => c g + b g,?_,rfl⟩
    intro g k
    simp only [hc g k,hb g k,map_add]
    abel
  smul_mem' := by
    rintro a _ ⟨c,hc,rfl⟩
    refine ⟨fun g => a • c g,?_,rfl⟩
    intro g k
    simp only [hc g k,smul_add,map_smul]

theorem swap (T : Op) (ht : T ∈ Comm) (g : G) (z : H) :
    leftRegular g (T z) = T (leftRegular g z) :=
  DFunLike.congr_fun (ht _ (leftRegularOperator_mem_groupStarAlgebra g)) z

theorem algebra (y : F → G) :
    MatrixTrace.InAlgebra (space y).topologicalClosure.starProjection := by
  apply Reducing.block_mem
  intro T ht x hx
  change x ∈ closure (space y : Set V) at hx
  apply map_mem_closure (continuous_diag T) hx
  rintro _ ⟨c,hc,rfl⟩
  refine ⟨fun g => T (c g),?_,rfl⟩
  intro g k
  simp only [hc g k,map_add,swap T ht]

variable (A : Subgroup G) [Fintype A] (x : Fin 6 → G)

def coord (i : Option (Fin 6)) : W →L[ℂ] H := PiLp.proj 2 (fun _ : Option (Fin 6) => H) i

def Row (g : G) : Prop := ∃ t : W →L[ℂ] H,
  (∀ T ∈ Comm, ∀ v, t (diag T v) = T (t v)) ∧
  ∀ c : G → H, IsRegularCocycle c → t (coords A x c) = c g

theorem row (g : G) (hg : g ∈ Subgroup.closure ((A : Set G) ∪ Set.range x)) :
    Row A x g := by
  let b := coord (G := G) none
  induction hg using Subgroup.closure_induction with
  | mem g h =>
    rcases h with h | ⟨i,rfl⟩
    · refine ⟨(leftRegularOperator g).comp b - b,?_,fun c hc => (StageCocycle.inner A hc ⟨g,h⟩).symm⟩
      intro T ht v
      change leftRegular g (T (b v)) - T (b v) = T (leftRegular g (b v) - b v)
      rw [swap T ht,map_sub]
    · refine ⟨coord (some i) + ((leftRegularOperator (x i)).comp b - b),?_,?_⟩
      · intro T ht v
        change T (v (some i)) + (leftRegular (x i) (T (b v)) - T (b v)) =
          T (v (some i) + (leftRegular (x i) (b v) - b v))
        rw [swap T ht,map_add,map_sub]
      · intro c _
        exact sub_add_cancel _ _
  | one => exact ⟨0,fun T _ _ => (map_zero T).symm,fun c hc => (regularCocycle_one hc).symm⟩
  | mul g k _ _ a b =>
    obtain ⟨u,hu,eu⟩ := a
    obtain ⟨v,hv,ev⟩ := b
    refine ⟨u + (leftRegularOperator g).comp v,?_,?_⟩
    · intro T ht z
      change u (diag T z) + leftRegular g (v (diag T z)) = T (u z + leftRegular g (v z))
      rw [hu T ht,hv T ht,swap T ht,map_add]
    · intro c hc
      change u _ + leftRegular g (v _) = _
      rw [eu c hc,ev c hc,hc]
  | inv g _ a =>
    obtain ⟨u,hu,eu⟩ := a
    refine ⟨-((leftRegularOperator g⁻¹).comp u),?_,?_⟩
    · intro T ht z
      change -leftRegular g⁻¹ (u (diag T z)) = T (-leftRegular g⁻¹ (u z))
      rw [hu T ht,swap T ht,map_neg]
    · intro c hc
      change -leftRegular g⁻¹ (u _) = _
      rw [eu c hc,regularCocycle_inv hc]

end
end Microstates.FiniteRestriction
