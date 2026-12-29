import Microstates.ColumnModels

namespace Microstates.CompressedColumns
open MatrixTuple MatrixFlatten JointTrace JointSequence PolynomialModel ModelBlocks
  MatrixCut ColumnModels
open scoped Matrix
noncomputable section
variable {A : Type} [CStarAlgebra A] {M L : ℕ → ℕ} {D : Subalgebra ℂ (Pair A M)}
  {τ : A →ₗ[ℂ] ℂ} {n : ℕ}
  {c : ∀ k, Cut (n*M k) (L k)}
  {p a : Matrix (Fin n) (Fin n) A}
  {x : ∀ k, Blocks n (M k)}
  {u v : Fin n → A} {w z : ∀ k, Matrix (Fin (L k)) (Fin (M k)) ℂ}

def acts (D : Subalgebra ℂ (Pair A M)) (c : ∀ k, Cut (n*M k) (L k))
    (a : Matrix (Fin n) (Fin n) A) (y : ∀ k, Mat (L k)) :=
  links D a (fun k => flat.symm ((c k).V * y k * (c k).Vᴴ))

def represents (D : Subalgebra ℂ (Pair A M)) (c : ∀ k, Cut (n*M k) (L k))
    (u : Fin n → A) (w : ∀ k, Matrix (Fin (L k)) (Fin (M k)) ℂ) :=
  tracks D u (fun k => (c k).V*w k)

theorem compress_op (hp : links D p (fun k => flat.symm (proj (c k))))
    (ha : links D a x) (he : p*a*p = a) :
    acts D c a (fun k => compress (c k) (flat (x k))) := by
  have h := prod (prod hp ha) hp
  rw [he] at h
  unfold acts
  have eq (k) : (c k).V * compress (c k) (flat (x k)) * (c k).Vᴴ =
      proj (c k) * flat (x k) * proj (c k) := by simp only [compress,proj,Matrix.mul_assoc]
  simpa only [eq,map_mul,AlgEquiv.symm_apply_apply] using h

theorem lift (hp : links D p (fun k => flat.symm (proj (c k))))
    (hu : ∀ i, Has D (u i)) (h : ∀ i, ∑ j, p i j*u j = u i) :
    ∃ w, represents D c u w := by
  obtain ⟨b,hb⟩ := ColumnModels.lift hu
  refine ⟨fun k => (c k).Vᴴ*b k,?_⟩
  unfold represents
  simpa only [h,AlgEquiv.apply_symm_apply,proj,Matrix.mul_assoc] using ColumnModels.left hp hb

theorem gram (h : Good D τ) (hu : represents D c u w) :
    paired D (∑ i, star (u i)*u i) (fun k => (w k)ᴴ*w k) := by
  have he (k) : ((c k).V*w k)ᴴ*((c k).V*w k) = (w k)ᴴ*w k := by
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (c k).Vᴴ,
      (c k).iso,Matrix.one_mul]
  simpa only [he] using ColumnModels.gram h hu hu

theorem left {y : ∀ k, Mat (L k)} (ha : acts D c a y) (hu : represents D c u w) :
    represents D c (fun i => ∑ j, a i j*u j) (fun k => y k*w k) := by
  have he (k) : (c k).V * y k * (c k).Vᴴ * ((c k).V*w k) = (c k).V*(y k*w k) := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (c k).Vᴴ,(c k).iso,Matrix.one_mul,Matrix.mul_assoc]
  unfold represents
  simpa only [AlgEquiv.apply_symm_apply,he] using ColumnModels.left ha hu

theorem right {b : A} {y : ∀ k, Mat (M k)} (hu : represents D c u w) (hb : paired D b y) :
    represents D c (fun i => u i*b) (fun k => w k*y k) := by
  unfold represents
  simpa only [Matrix.mul_assoc] using ColumnModels.right hu hb

theorem sub (hu : represents D c u w) (hv : represents D c v z) :
    represents D c (fun i => u i-v i) (fun k => w k-z k) := by
  unfold represents
  simpa only [Matrix.mul_sub] using ColumnModels.sub hu hv

theorem total {ι : Type} [Fintype ι] {b : ι → Fin n → A}
    {y : ι → ∀ k, Matrix (Fin (L k)) (Fin (M k)) ℂ} (h : ∀ i, represents D c (b i) (y i)) :
    represents D c (fun j => ∑ i, b i j) (fun k => ∑ i, y i k) := by
  unfold represents at *
  simpa only [Matrix.mul_sum] using ColumnModels.total
    (b := fun i k => (c k).V * y i k) h

end
end Microstates.CompressedColumns
