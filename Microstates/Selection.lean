import Microstates.Admissible
import Microstates.Transfer

/-! Normalizing the displacement and applying Lemma 2.4 in the actual order interval. -/
namespace Microstates.Selection

open Complementation OneVector WordBound Displacement Admissible MatrixL2 MatrixTrace

variable {G I : Type*} [Group G] [Fintype I]
local notation "W" => PiLp 2 (fun _ : I => GroupHilbert G)
local notation "M" => (W →L[ℂ] W)

/-- The two estimates supplied by the subgraph and its intersection with the kernel.
Here r is the trace of 1 − P and Y contains the supports of the entries. -/
def Estimates (P : M) (Y : Finset G) (r : ℝ) : Prop :=
  ∀ ψ : G → ℝ, IsTest ψ → ∃ X ∈ matrices P, ∃ q : G → ℝ,
    (∀ g ∈ Y, 1 - q g ≤ Real.sqrt (2 * ψ g)) ∧
    tr (P - X) ≤ r * ∑ g ∈ Y, (1 - q g) ∧
    (∑' g, ψ g * mass (coeff X) g) ≤ tr (P - X)

/-- The vector formulation of the universal inequality. -/
def Universal (X : M) (F : Finset G) (K : ℝ) : Prop :=
  ∀ ψ : G → ℝ, IsTest ψ → (∑' g, ψ g * mass (coeff X) g) ≤ K * ∑ g ∈ F, ψ g

theorem select (P : M) (hp : IsStarProjection P) (hm : InAlgebra P) (hre : Kernel.RealEntries P)
    {F Y : Finset G} (hF : Subgroup.closure (F : Set G) = ⊤)
    {r K : ℝ} (hr : 0 ≤ r) (hK : 0 < K) (hin : Estimates P Y r) :
    ∃ X ∈ matrices P, tr (P - X) ≤ constant F Y r ^ 2 / K ∧ Universal X F K := by
  have hb : coeff P ∈ vectors P := ⟨P, ⟨hm, hre, hp.nonneg, le_rfl⟩, rfl⟩
  have hl : loss P (coeff P) = 0 := by rw [loss_coeff, sub_self]
  have h := Transfer.from_normalized (Y := Y) hF hK hr (vectors P) (loss P)
    ⟨coeff P, hb⟩ hl (compact hp _) (Admissible.convex P _)
  suffices hh : ∃ x ∈ vectors P, loss P x ≤ constant F Y r ^ 2 / K ∧
      ∀ ψ : G → ℝ, IsTest ψ → (∑' g, ψ g * mass x g) ≤ K * ∑ g ∈ F, ψ g by
    obtain ⟨_, ⟨X,hX,rfl⟩,ht,hu⟩ := hh
    rw [loss_coeff] at ht
    exact ⟨X,hX,by rwa [tr_sub],hu⟩
  apply h
  intro ψ hψ _
  obtain ⟨X, hX, q, hq, hcost, henergy⟩ := hin ψ hψ
  rw [tr_sub] at hcost henergy
  refine ⟨coeff X, ⟨X,hX,rfl⟩, q, hq, ?_, ?_⟩ <;> rwa [loss_coeff]

end Microstates.Selection
