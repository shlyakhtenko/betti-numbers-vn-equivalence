import Microstates.DiscreteDimension
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Matrix.Basic

/-! Realize the signed relator equations as rows over the integral group ring. -/
namespace Microstates.IntegralRows

open Complementation FreeComplements RelatorSpace MatrixTrace
attribute [local instance] Microstates.Regular.regularAction

universe u
variable {G : Type*} [Group G] {F : Type u} [Fintype F]
local notation "Op" => (GroupHilbert G →L[ℂ] GroupHilbert G)
local notation "W" => PiLp 2 (fun _ : F => GroupHilbert G)

noncomputable def regular : G →* Op where
  toFun := leftRegularOperator
  map_one' := ContinuousLinearMap.ext leftRegular_one
  map_mul' g h := ContinuousLinearMap.ext (leftRegular_mul g h)

noncomputable def evaluate : MonoidAlgebra ℤ G →ₐ[ℤ] Op :=
  MonoidAlgebra.lift ℤ Op G regular

theorem eval_of (g : G) : evaluate (MonoidAlgebra.of ℤ G g) = leftRegularOperator g :=
  MonoidAlgebra.lift_of regular g

noncomputable def row (a : F → MonoidAlgebra ℤ G) : W →L[ℂ] GroupHilbert G :=
  ∑ i, (evaluate (a i)).comp (PiLp.proj 2 (fun _ : F => GroupHilbert G) i)

theorem row_apply (a : F → MonoidAlgebra ℤ G) (x : W) :
    row a x = ∑ i, evaluate (a i) (x i) := by
  rw [row, ContinuousLinearMap.sum_apply]
  rfl

/-- Multiplying a row by a single group element translates its output. -/
theorem row_translate (g : G) (a : F → MonoidAlgebra ℤ G) (x : W) :
    row (fun i => MonoidAlgebra.of ℤ G g * a i) x = leftRegular g (row a x) := by
  rw [row_apply, row_apply, map_sum]
  simp only [map_mul, eval_of, ContinuousLinearMap.mul_apply]
  rfl

theorem fox_row (q : FreeGroup F →* G) (w : FreeGroup F) :
    ∃ a : F → MonoidAlgebra ℤ G, ∀ x : W, row a x = Cocycle.fox q x.ofLp w := by
  classical
  induction w using FreeGroup.induction_on with
  | C1 =>
    exact ⟨fun _ => 0, fun x => by simp [row_apply, Cocycle.fox_one]⟩
  | of i =>
    refine ⟨fun j => if j = i then 1 else 0, fun x => ?_⟩
    rw [row_apply, Fintype.sum_eq_single i, Cocycle.fox_of]
    · simp
    · intro j hj
      simp [hj]
  | inv_of i ih =>
    obtain ⟨a,ha⟩ := ih
    refine ⟨fun j => -(MonoidAlgebra.of ℤ G (q (FreeGroup.of i)⁻¹) * a j), fun x => ?_⟩
    rw [Cocycle.fox_inv, ← ha x]
    change _ = -leftRegular _ _
    rw [← row_translate, row_apply, row_apply]
    simp only [map_neg, ContinuousLinearMap.neg_apply, Finset.sum_neg_distrib]
  | mul v w hv hw =>
    obtain ⟨a,ha⟩ := hv
    obtain ⟨b,hb⟩ := hw
    refine ⟨fun j => a j + MonoidAlgebra.of ℤ G (q v) * b j, fun x => ?_⟩
    rw [Cocycle.fox_mul, ← ha x, ← hb x]
    change _ = _ + leftRegular _ _
    rw [← row_translate, row_apply, row_apply, row_apply]
    simp only [map_add, ContinuousLinearMap.add_apply, Finset.sum_add_distrib]

/-- Matrix multiplication on ℓ² by the regular representation on entries. -/
noncomputable def operator {I : Type*} (A : Matrix I F (MonoidAlgebra ℤ G)) :
    W →L[ℂ] (I → GroupHilbert G) := ContinuousLinearMap.pi fun i => row (A i)

theorem matrix_for (q : FreeGroup F →* G) (s : Finset (FreeGroup F)) :
    ∃ A : Matrix (↥s) F (MonoidAlgebra ℤ G), (operator A).ker = space q (s : Set _) := by
  choose a ha using fox_row q
  refine ⟨Matrix.of fun i : ↥s => a i.val, ?_⟩
  ext x
  rw [LinearMap.mem_ker, mem_iff_fox]
  change (fun i : ↥s => row (a i.val) x) = 0 ↔ _
  exact ⟨fun h w hw => (ha w x).symm.trans (congrFun h ⟨w, hw⟩),
    fun h => funext fun i => (ha i.val x).trans (h i.val i.property)⟩

theorem hasProjection {I : Type*} (A : Matrix I F (MonoidAlgebra ℤ G)) :
    (operator A).ker.HasOrthogonalProjection := by
  letI : CompleteSpace (operator A).ker := (operator A).isClosed_ker.completeSpace_coe
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace _

attribute [local instance] hasProjection Microstates.RelatorSpace.hasProjection

/-- Discreteness for integer matrices with the given column set. -/
def Discrete (G : Type*) [Group G] (F : Type u) [Fintype F] (m : ℕ) : Prop :=
  ∀ (I : Type u) [Fintype I] (A : Matrix I F (MonoidAlgebra ℤ G)),
    ∃ n : ℕ, (m : ℝ) * tr (operator A).ker.starProjection = n

theorem discrete_rows (q : FreeGroup F →* G) {m : ℕ} (hd : Discrete G F m)
    (s : Finset (FreeGroup F)) :
    ∃ n : ℕ, (m : ℝ) * tr (Kernel.projection q ↑s) = n := by
  obtain ⟨A,ha⟩ := matrix_for q s
  simpa only [ha, Kernel.projection] using hd _ A

/-- Remark 4.3(2) requires no finite presentation of G. -/
theorem finite_relators (q : FreeGroup F →* G) (hq : Function.Surjective q) {m : ℕ}
    (hm : 0 < m) (hd : Discrete G F m) :
    ∃ s : Finset (FreeGroup F), ↑s ⊆ (q.ker : Set (FreeGroup F)) ∧ ∀ x : W,
      x ∈ space q ↑s ↔ ∃! c : G → GroupHilbert G,
        IsRegularCocycle c ∧ ∀ i, c (q (FreeGroup.of i)) = x i :=
  DiscreteDimension.finite_cocycles q _ hm (fun s _ => discrete_rows q hd s)
    hq (Subgroup.normalClosure_eq_self q.ker).symm

end Microstates.IntegralRows
