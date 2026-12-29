import Microstates.MatrixL2
import Microstates.MatrixLimit
import Microstates.StrongLimit
import Microstates.WeakCompact

/-! Weak compactness of the concrete order interval used after Lemma 2.4. -/
namespace Microstates.Admissible

open Complementation Kernel MatrixTrace MatrixL2 MatrixLimit Filter Topology
variable {G F : Type*} [Group G] [Fintype F]
local notation "W" => PiLp 2 (fun _ : F => GroupHilbert G)
local notation "M" => (W →L[ℂ] W)
local notation "L₂" => lp (fun _ : G × (F × F) => ℂ) 2

def matrices (P : M) : Set M :=
  {A | InAlgebra A ∧ RealEntries A ∧ 0 ≤ A ∧ A ≤ P}

def vectors (P : M) : Set L₂ := coeff '' matrices P

noncomputable def loss (P : M) (x : L₂) : ℝ := tr P - ∑ i : F, (x (1,i,i)).re

theorem loss_coeff (P A : M) : loss P (coeff A) = tr P - tr A := by
  simp only [loss, tr, coeff_apply, groupVectorFunctional, groupDelta_inner]

theorem order_convex {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A B P : H →L[ℂ] H} {a b : ℝ}
    (ha : 0 ≤ A) (hpa : A ≤ P) (hb : 0 ≤ B) (hpb : B ≤ P)
    (h₁ : 0 ≤ a) (h₂ : 0 ≤ b) (hab : a + b = 1) :
    0 ≤ a • A + b • B ∧ a • A + b • B ≤ P := by
  refine ⟨add_nonneg (smul_nonneg h₁ ha) (smul_nonneg h₂ hb), ?_⟩
  calc
    _ ≤ a • P + b • P := add_le_add (smul_le_smul_of_nonneg_left hpa h₁)
      (smul_le_smul_of_nonneg_left hpb h₂)
    _ = P := by rw [← add_smul, hab, one_smul]

theorem convex_matrices (P : M) : Convex ℝ (matrices P) := by
  rintro A ⟨hA, rA, ha, hpa⟩ B ⟨hB, rB, hb, hpb⟩ a b h₁ h₂ hab
  refine ⟨?_, ?_, order_convex ha hpa hb hpb h₁ h₂ hab⟩
  · rw [← algebraMap_smul ℂ a A, ← algebraMap_smul ℂ b B]
    exact (hA.smul _).add (hB.smul _)
  · apply (realEntries_iff _).mpr
    intro p
    rw [coeff_add, coeff_smul, coeff_smul]
    change (a • coeff A p + b • coeff B p).im = 0
    simp [Complex.add_im, (realEntries_iff _).mp rA p, (realEntries_iff _).mp rB p]

theorem convex (P : M) (b : ℝ) : Convex ℝ {x ∈ vectors P | loss P x ≤ b} := by
  rintro _ ⟨⟨A,hA,rfl⟩,ha⟩ _ ⟨⟨B,hB,rfl⟩,hb⟩ a c h₁ h₂ hac
  rw [← coeff_smul, ← coeff_smul, ← coeff_add]
  refine ⟨⟨_, convex_matrices P hA hB h₁ h₂ hac, rfl⟩, ?_⟩
  rw [loss_coeff] at ha hb
  rw [loss_coeff, tr_add, tr_smul, tr_smul]
  have u := add_le_add (mul_le_mul_of_nonneg_left ha h₁) (mul_le_mul_of_nonneg_left hb h₂)
  rw [← add_mul, hac, one_mul] at u
  calc
    _ = a * (tr P - tr A) + c * (tr P - tr B) := by
      linear_combination -tr P * hac
    _ ≤ b := u

omit [Group G] [Fintype F] in
theorem eval_continuous {I : Type*} (i : I) :
    Continuous (fun x : lp (fun _ : I => ℂ) 2 => x i) :=
  (lp.lipschitzWith_one_eval (E := fun _ : I => ℂ) 2 i).continuous

/-- Convergence of coefficient vectors, combined with the uniform operator norm
bound, gives strong convergence on the whole finite direct sum. -/
theorem recover {P : M} (hP : IsStarProjection P) {T : ℕ → M} (hT : ∀ n, T n ∈ matrices P)
    {x : L₂} (hx : Tendsto (fun n => coeff (T n)) atTop (𝓝 x)) :
    ∃ A ∈ matrices P, coeff A = x ∧ ∀ v, Tendsto (fun n => T n v) atTop (𝓝 (A v)) := by
  classical
  have hb (n : ℕ) : ‖T n‖ ≤ 1 :=
    (CStarAlgebra.norm_le_one_iff_of_nonneg _ (hT n).2.2.1).mpr ((hT n).2.2.2.trans hP.le_one)
  have hm (n : ℕ) : InAlgebra (T n) := (hT n).1
  obtain ⟨A, hA⟩ := StrongLimit.exists_limit T hb _ (dense_basis F G)
    (cauchy_basis T hm (coeff_tendsto hx))
  have he : coeff A = x := by
    apply lp.ext
    funext p
    obtain ⟨g,i,j⟩ := p
    exact tendsto_nhds_unique
      ((eval_continuous g).continuousAt.tendsto.comp (block_limit T A hA i j (groupDelta (1 : G))))
      ((eval_continuous (g,i,j)).continuousAt.tendsto.comp hx)
  refine ⟨A, ⟨inAlgebra_limit T hm A hA, ?_,
    StrongLimit.order_limit T hA P (fun n => (hT n).2.2)⟩, he, hA⟩
  rw [realEntries_iff, he]
  intro p
  apply tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp
    ((eval_continuous p).continuousAt.tendsto.comp hx))
  simpa only [Function.comp_def, (show ∀ n, (coeff (T n) p).im = 0 from
    fun n => (realEntries_iff _).mp (hT n).2.1 p)] using
      (tendsto_const_nhds (x := (0 : ℝ)) (f := atTop (α := ℕ)))

theorem closed {P : M} (hP : IsStarProjection P) (b : ℝ) :
    IsClosed {x ∈ vectors P | loss P x ≤ b} := by
  apply isSeqClosed_iff_isClosed.mp
  intro x y hxy hy
  choose T hm he using fun n => (hxy n).1
  have hx : Tendsto (fun n => coeff (T n)) atTop (𝓝 y) := by simpa only [he] using hy
  obtain ⟨A, hA, rfl, h⟩ := recover hP hm hx
  refine ⟨⟨A, hA, rfl⟩, ?_⟩
  rw [loss_coeff]
  apply le_of_tendsto (tendsto_const_nhds.sub (tr_limit T A h))
  filter_upwards with n
  simpa only [← he n, loss_coeff] using (hxy n).2

theorem compact {P : M} (hP : IsStarProjection P) (b : ℝ) :
    IsCompact (toWeakSpace ℝ L₂ '' {x ∈ vectors P | loss P x ≤ b}) := by
  apply WeakCompact.weak_compact_of_sq_le (R := Fintype.card F) _ (closed hP b) (convex P b)
  rintro _ ⟨⟨A,hA,rfl⟩,_⟩
  exact norm_coeff_sq_le_card hA.2.2.1 hA.2.2.2 hP

end Microstates.Admissible
