import Microstates.ModelBlocks
import Microstates.RoundSpectrum

namespace Microstates.ModelProjection
open MatrixTuple MatrixSize MatrixFlatten JointTrace JointSequence PolynomialModel
  Filter Topology BlockColumn BlockNorm ModelBlocks MatrixCut
open scoped Matrix Matrix.Norms.L2Operator
noncomputable section
variable {A : Type} [CStarAlgebra A] {M : ℕ → ℕ} {D : Subalgebra ℂ (Pair A M)}
  {τ : A →ₗ[ℂ] ℂ} {n N : ℕ}

theorem extract (x : Blocks n N) (i j : Fin n) :
    (col (slot i))ᴴ * flat x * col (slot j) = x i j := by
  ext p q
  simp [col,Matrix.mul_apply,Matrix.one_apply]
  exact MatrixFlatten.entry x (i,p) (j,q)

theorem op [NeZero N] (x : Blocks n N) (i j : Fin n) :
    ‖x i j‖ ≤ ‖flat x‖ := by
  rw [← extract x i j]
  have h := Matrix.l2_opNorm_mul ((col (slot i))ᴴ * flat x) (col (slot j))
  have h' := Matrix.l2_opNorm_mul (col (slot i))ᴴ (flat x)
  rw [column,mul_one] at h
  rw [Matrix.l2_opNorm_conjTranspose,column,one_mul] at h'
  exact h.trans h'

theorem hs [NeZero n] (x : Blocks n N) (i j : Fin n) :
    size (x i j)^2 ≤ size (flat x)^2*n := by
  rw [MatrixFlatten.square,div_mul_cancel₀ _ (by exact_mod_cast NeZero.ne n : (n:ℝ) ≠ 0)]
  exact (Finset.single_le_sum (f := fun j => size (x i j)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, size (x i j)^2)
      (fun _ _ => by positivity) (Finset.mem_univ i))

variable [NeZero n] [∀ i, NeZero (M i)] {p : Matrix (Fin n) (Fin n) A}
  {x : ∀ k, Blocks n (M k)}

theorem round (h : Good D τ) (hp : p*p = p) (hx : links D p x)
    (ha : ∀ k, star (x k) = x k) :
    ∃ L : ℕ → ℕ, ∃ c : ∀ k, Cut (n*M k) (L k),
      links (ModelClosure.close D) p (fun k => flat.symm (proj (c k))) := by
  have he : links D 0 (fun k => x k * x k - x k) := by
    simpa only [hp,sub_self] using ModelBlocks.sub (prod hx hx) hx
  have hz := vanish h he
  simp only [map_sub,map_mul] at hz
  have hh (k) : (flat (x k)).IsHermitian := by
    change star (flat (x k)) = _
    rw [← MatrixFlatten.adj,ha]
  choose L c hc using fun k => RoundSpectrum.rounding (hh k)
  have hl := squeeze_zero (fun k => MatrixSize.nonneg _) hc (by simpa using hz.const_mul 2)
  refine ⟨L,c,fun i j => ?_⟩
  obtain ⟨C,hb⟩ := h.bound _ (hx i j)
  refine ⟨fun k => x k i j,hx i j,?_,max 1 C,fun k => ⟨?_,(hb k).trans (le_max_right _ _)⟩⟩
  · have hd (k) : size (flat.symm (proj (c k)) i j - x k i j)^2 ≤
        size (proj (c k) - flat (x k))^2*n := by
      simpa only [Matrix.sub_apply,map_sub,AlgEquiv.apply_symm_apply] using
        hs (flat.symm (proj (c k)) - x k) i j
    have ht := squeeze_zero (fun _ => sq_nonneg _) hd (by simpa using (hl.pow 2).mul_const (n:ℝ))
    simpa only [Real.sqrt_sq (MatrixSize.nonneg _),Real.sqrt_zero] using ht.sqrt
  · exact (op _ i j).trans ((by simpa using proj_norm (c k) :
      ‖flat (flat.symm (proj (c k)))‖ ≤ 1).trans (le_max_left _ _))

theorem realize (h : Good D τ) (hp : IsStarProjection p)
    (hx : ∀ i j, Has D (p i j)) :
    ∃ L : ℕ → ℕ, ∃ c : ∀ k, Cut (n*M k) (L k),
      links (ModelClosure.close D) p (fun k => flat.symm (proj (c k))) := by
  choose y hy using hx
  let z : ∀ k, Blocks n (M k) := fun k => Matrix.of fun i j => y i j k
  have hz : links D p z := hy
  apply round h hp.1 (ModelBlocks.sym h hz hp.2)
  intro k
  simp [star_smul,add_comm]

end
end Microstates.ModelProjection
