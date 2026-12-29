import Microstates.VelocityPair
import Mathlib.GroupTheory.FreeGroup.Basic

namespace Microstates.CartesianTuple
open VelocityPair
noncomputable section
variable {A G : Type} [CStarAlgebra A] [Group G] {m : ℕ}

def tuple (z : Fin m → A) := parts z (fun i => star (z i))

theorem symmetric (z : Fin m → A) (j) : IsSelfAdjoint (tuple z j) := by
  cases j using Fin.addCases with
  | left i =>
    rw [IsSelfAdjoint,tuple,parts,Fin.append_left,star_smul,star_add,star_star,add_comm]
    simp
  | right i =>
    rw [IsSelfAdjoint,tuple,parts,Fin.append_right,star_smul,star_sub,star_star,
      ← neg_sub (z i),smul_neg,← neg_smul]
    simp [Complex.conj_I,neg_div]

theorem inside (z : Fin m → A) {D : StarSubalgebra ℂ A} (h : ∀ i, z i ∈ D) (j) :
    tuple z j ∈ D :=
  VelocityPair.mem (z := z) (w := fun i => star (z i)) D.toSubalgebra.toSubmodule h
    (fun i => show star (z i) ∈ D from star_mem (h i)) j

theorem letters (z : Fin m → A) (i) :
    z i ∈ Algebra.adjoin ℂ (Set.range (tuple z)) ∧
      star (z i) ∈ Algebra.adjoin ℂ (Set.range (tuple z)) := by
  let B := Algebra.adjoin ℂ (Set.range (tuple z))
  have h (j) : tuple z j ∈ B := Algebra.subset_adjoin (Set.mem_range_self j)
  have hz : z i ∈ B := by
    rw [← recover z (fun i => star (z i)) i]
    exact B.add_mem (h _) (B.smul_mem (h _) _)
  refine ⟨hz,?_⟩
  have eq : star (z i) = (2:ℂ) • tuple z (Fin.castAdd m i) - z i := by
    rw [tuple,parts,Fin.append_left]
    module
  rw [eq]
  exact B.sub_mem (B.smul_mem (h _) _) hz

theorem generates (u : G →* A) (inv : ∀ g, star (u g) = u g⁻¹)
    (q : FreeGroup (Fin m) →* G) (hq : Function.Surjective q) (g : G) :
    u g ∈ Algebra.adjoin ℂ (Set.range (tuple (fun i => u (q (FreeGroup.of i))))) := by
  let z := fun i => u (q (FreeGroup.of i))
  obtain ⟨w,rfl⟩ := hq g
  induction w using FreeGroup.induction_on with
  | C1 => rw [map_one,map_one]; exact one_mem _
  | of i => exact (letters z i).1
  | inv_of i _ =>
    rw [map_inv,← inv]
    exact (letters z i).2
  | mul a b ha hb =>
    rw [map_mul,map_mul]
    exact mul_mem ha hb

end
end Microstates.CartesianTuple
