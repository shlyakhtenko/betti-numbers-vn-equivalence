import Microstates.ModelClosure
import Microstates.BlockNorm

namespace Microstates.ModelBlocks
open MatrixTuple MatrixSize MatrixFlatten JointTrace JointSequence PolynomialModel Filter Topology
open scoped Matrix Matrix.Norms.L2Operator
noncomputable section
variable {A : Type} [CStarAlgebra A] {M : ℕ → ℕ} {D : Subalgebra ℂ (Pair A M)}
  {τ : A →ₗ[ℂ] ℂ} {n : ℕ}
local notation "Sq" => Matrix (Fin n) (Fin n) A

def links (D : Subalgebra ℂ (Pair A M)) (a : Sq) (x : ∀ k, Blocks n (M k)) :=
  ∀ i j, paired D (a i j) (fun k => x k i j)

variable {a b : Matrix (Fin n) (Fin n) A} {x y : ∀ k, Blocks n (M k)}

theorem sum {ι : Type} [Fintype ι] {u : ι → A} {v : ι → ∀ k, Mat (M k)}
    (h : ∀ i, paired D (u i) (v i)) :
    paired D (∑ i, u i) (fun k => ∑ i, v i k) := by
  have he : (∑ i, (u i,v i)) ∈ D := D.sum_mem fun i _ => h i
  unfold paired
  convert he using 1
  classical
  clear he
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp; rfl
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi (f := fun j => (u j,v j)), ← ih]
    simp only [Finset.sum_insert hi]
    rfl

theorem prod (ha : links D a x) (hb : links D b y) : links D (a*b) (fun k => x k*y k) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact sum (v := fun l k => x k i l * y k l j) fun l => D.mul_mem (ha i l) (hb l j)

theorem sub (ha : links D a x) (hb : links D b y) : links D (a-b) (fun k => x k-y k) :=
  fun i j => D.sub_mem (ha i j) (hb i j)

theorem adj (h : Good D τ) (ha : links D a x) : links D (star a) (fun k => star (x k)) :=
  fun i j => h.adj _ (ha j i)

theorem sym (h : Good D τ) (ha : links D a x) (hs : star a = a) :
    links D a (fun k => (1/2:ℂ) • (x k + star (x k))) := by
  have he : (1/2:ℂ) • (a + star a) = a := by rw [hs]; module
  rw [← he]
  exact fun i j => D.smul_mem (D.add_mem (ha i j) (adj h ha i j)) _

theorem trace (h : Good D τ) (ha : links D a x) :
    Tendsto (fun k => tr (flat (x k))) atTop (𝓝 ((∑ i, τ (a i i))/n)) := by
  simp only [MatrixFlatten.trace]
  exact (tendsto_finsetSum Finset.univ (fun i _ => h.moments _ _ (ha i i))).div_const _

theorem vanish (h : Good D τ) (ha : links D 0 x) :
    Tendsto (fun k => size (flat (x k))) atTop (𝓝 0) := by
  have hl (i j) := (ModelClosure.zero h (x := fun k => x k i j) (ha i j)).pow 2
  have hs : Tendsto (fun k => size (flat (x k))^2) atTop (𝓝 0) := by
    simp only [MatrixFlatten.square]
    simpa using (tendsto_finsetSum Finset.univ (fun i _ =>
      tendsto_finsetSum Finset.univ (fun j _ => hl i j))).div_const (n:ℝ)
  simpa only [Real.sqrt_sq (MatrixSize.nonneg _),Real.sqrt_zero] using hs.sqrt

theorem bound [∀ i, NeZero (M i)] (h : Good D τ) (ha : links D a x) :
    ∃ C : ℝ, ∀ k, ‖flat (x k)‖ ≤ C := by
  choose c hc using fun i j => h.bound _ (ha i j)
  have hb (i j k) : ‖x k i j‖ ≤ c i j := hc i j k
  have hn (i j) := (norm_nonneg _).trans (hb i j 0)
  refine ⟨n*((n:ℝ)*∑ i, ∑ j, c i j),fun k => BlockNorm.op _ fun i j => ?_⟩
  exact (hb i j k).trans ((Finset.single_le_sum (f := c i) (fun l _ => hn i l)
    (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, c i j)
    (fun l _ => Finset.sum_nonneg fun j _ => hn l j) (Finset.mem_univ i)))

end
end Microstates.ModelBlocks
