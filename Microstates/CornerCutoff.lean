import Microstates.CornerDecode

namespace Microstates.CornerCutoff
open MatrixTuple MatrixFlatten JointSequence PolynomialModel ModelBlocks
  MatrixCut CompressedColumns CornerChart BlockDecode Filter
open scoped Matrix Matrix.Norms.L2Operator
noncomputable section
variable {A : Type} [CStarAlgebra A] {M L : ℕ → ℕ} {D : Subalgebra ℂ (Pair A M)}
  {τ : A →ₗ[ℂ] ℂ} {n m : ℕ} {c : ∀ k, Cut (n*M k) (L k)}
  {p : Matrix (Fin n) (Fin n) A} {R : ℝ}
  {B : Type} [CStarAlgebra B] (E : Chart B (Matrix (Fin n) (Fin n) A) p)
  (h : Good D τ) (hp : links D p (fun k => flat.symm (proj (c k))))

include h hp in
theorem coordinate [∀ k, NeZero (M k)] {b : B} (hb : IsSelfAdjoint b)
    (hx : ∀ i j, Within D R (E.inc b i j)) :
    ∃ y : ∀ k, selfAdjoint (Mat (L k)), acts D c (E.inc b) (fun k => (y k).val) ∧
      ∀ k, 0 < L k → ‖(y k).val‖ ≤ n*(n*R) := by
  unfold Within at hx
  choose z hz hn using hx
  let x : ∀ k, Blocks n (M k) := fun k => Matrix.of fun i j => z i j k
  have hx' : links D (E.inc b) x := hz
  let w := fun k => compress (c k) (flat (x k))
  have hw : acts D c (E.inc b) w :=
    compress_op hp hx' (by rw [(support E b).1,(support E b).2])
  refine ⟨fun k => ⟨BlockDecode.sym (w k),BlockDecode.herm _⟩,?_,?_⟩
  · have he := CornerDecode.adj h hw
    rw [← E.adj,hb.star_eq] at he
    have hs := CornerDecode.scale (1/2:ℂ) (CornerDecode.add hw he)
    rw [show (1/2:ℂ) • (E.inc b + E.inc b) = E.inc b by module] at hs
    exact hs
  intro k hk
  haveI : NeZero (L k) := ⟨hk.ne'⟩
  exact (BlockNorm.sym_norm (w k)).trans ((MatrixCut.op _ _).trans
    (BlockNorm.op (x k) fun i j => hn i j k))

def enlarge (Y : Fin m → B) (s : ℝ) : Fin (m+1) → B := Fin.cons ((s:ℂ) • (1:B)) Y

theorem selfadj {Y : Fin m → B} (hy : ∀ i, IsSelfAdjoint (Y i)) (s : ℝ) :
    ∀ i, IsSelfAdjoint (enlarge Y s i) := by
  intro i
  cases i using Fin.cases with
  | zero => simp [enlarge,IsSelfAdjoint,star_smul]
  | succ i => simpa [enlarge] using hy i

include hp in
theorem scalar (s : ℝ) : acts D c (E.inc ((s:ℂ) • (1:B)))
    (fun k => (s:ℂ) • (1:Mat (L k))) := by
  rw [map_smul,E.unit]
  apply CornerDecode.scale (x := fun k => 1)
  simpa only [acts,Matrix.mul_one,proj] using hp

include h hp in
theorem tuple [Nontrivial B] [∀ k, NeZero (M k)] {Y : Fin m → B}
    (hy : ∀ i, IsSelfAdjoint (Y i)) (hs : Tendsto L atTop atTop)
    (hx : ∀ l i j, Within D R (E.inc (Y l) i j)) :
    let Z := enlarge Y (n*(n*R))
    ∃ y : ∀ k, Space (m+1) (L k),
      (∀ i, acts D c (E.inc (Z i)) (fun k => matrix (y k) i)) ∧
      ∀ᶠ k in atTop, ∀ i, ‖matrix (y k) i‖ ≤ Jung.cutoff Z := by
  let s : ℝ := n*(n*R)
  intro Z
  choose v hv hn using fun l => coordinate E h hp (hy l) (hx l)
  let u (k) : selfAdjoint (Mat (L k)) := ⟨(s:ℂ) • 1,by
    change star ((s:ℂ) • (1 : Mat (L k))) = _
    simp [star_smul]⟩
  let y (k) : Space (m+1) (L k) := Fin.cons (u k) (fun i => v i k)
  have he (k) : matrix (y k) 0 = (s:ℂ) • 1 := by simp [matrix,y,u]
  have hf (k i) : matrix (y k) (Fin.succ i) = (v i k).val := by simp [matrix,y]
  refine ⟨y,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => simp only [Z,enlarge,Fin.cons_zero,he]; exact scalar E hp s
    | succ i => simp only [Z,enlarge,Fin.cons_succ,hf]; exact hv i
  have hb : ‖(s:ℂ)‖ ≤ Jung.cutoff Z := by
    simpa only [Z,enlarge,Fin.cons_zero,norm_smul,norm_one,mul_one] using (Jung.cutoff_lt Z 0).le
  filter_upwards [hs.eventually (eventually_gt_atTop 0)] with k hk
  haveI : NeZero (L k) := ⟨hk.ne'⟩
  intro i
  cases i using Fin.cases with
  | zero => rw [he,norm_smul,norm_one,mul_one]; exact hb
  | succ i =>
    rw [hf]
    exact (hn i k hk).trans ((show s ≤ ‖(s:ℂ)‖ by simpa [Real.norm_eq_abs] using le_abs_self s).trans hb)

end
end Microstates.CornerCutoff
