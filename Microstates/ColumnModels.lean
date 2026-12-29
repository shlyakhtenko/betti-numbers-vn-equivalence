import Microstates.StackColumns
import Microstates.ModelProjection

namespace Microstates.ColumnModels
open MatrixTuple MatrixFlatten JointTrace JointSequence PolynomialModel ModelBlocks StackColumns
open scoped Matrix
noncomputable section
variable {A : Type} [CStarAlgebra A] {M : ℕ → ℕ} {D : Subalgebra ℂ (Pair A M)}
  {τ : A →ₗ[ℂ] ℂ} {n : ℕ}

abbrev Rect (n N : ℕ) := Matrix (Fin (n*N)) (Fin N) ℂ

def tracks (D : Subalgebra ℂ (Pair A M)) (u : Fin n → A) (v : ∀ k, Rect n (M k)) :=
  ∃ z : ∀ k, Fin n → Mat (M k), (∀ i, paired D (u i) (fun k => z k i)) ∧
    ∀ k, v k = stack (z k)

variable {u w : Fin n → A} {v z : ∀ k, Rect n (M k)}

theorem lift (h : ∀ i, Has D (u i)) : ∃ v, tracks D u v := by
  choose y hy using h
  exact ⟨fun k => stack (fun i => y i k),fun k i => y i k,hy,fun _ => rfl⟩

theorem left {a : Matrix (Fin n) (Fin n) A} {x : ∀ k, Blocks n (M k)}
    (ha : links D a x) (hu : tracks D u v) :
    tracks D (fun i => ∑ j, a i j*u j) (fun k => flat (x k)*v k) := by
  obtain ⟨b,hb,hv⟩ := hu
  refine ⟨fun k i => ∑ j, x k i j*b k j,fun i => ?_,fun k => ?_⟩
  · exact ModelBlocks.sum (v := fun j k => x k i j*b k j)
      fun j => D.mul_mem (ha i j) (hb j)
  simp only [hv,StackColumns.left]

theorem right {a : A} {x : ∀ k, Mat (M k)} (hu : tracks D u v) (ha : paired D a x) :
    tracks D (fun i => u i*a) (fun k => v k*x k) := by
  obtain ⟨b,hb,hv⟩ := hu
  exact ⟨fun k i => b k i*x k,fun i => D.mul_mem (hb i) ha,
    fun k => by simp only [hv,StackColumns.right]⟩

theorem gram (h : Good D τ) (hu : tracks D u v) (hw : tracks D w z) :
    paired D (∑ i, star (u i)*w i) (fun k => (v k)ᴴ*z k) := by
  obtain ⟨b,hb,hv⟩ := hu
  obtain ⟨c,hc,hz⟩ := hw
  simp only [hv,hz,StackColumns.gram]
  exact ModelBlocks.sum (v := fun i k => (b k i)ᴴ*c k i)
    fun i => D.mul_mem (h.adj _ (hb i)) (hc i)

theorem sub (hu : tracks D u v) (hw : tracks D w z) :
    tracks D (fun i => u i - w i) (fun k => v k - z k) := by
  obtain ⟨b,hb,hv⟩ := hu
  obtain ⟨c,hc,hz⟩ := hw
  exact ⟨fun k i => b k i - c k i,fun i => D.sub_mem (hb i) (hc i),
    fun k => by simp only [hv,hz,StackColumns.sub]⟩

theorem total {ι : Type} [Fintype ι] {a : ι → Fin n → A}
    {b : ι → ∀ k, Rect n (M k)} (h : ∀ i, tracks D (a i) (b i)) :
    tracks D (fun j => ∑ i, a i j) (fun k => ∑ i, b i k) := by
  unfold tracks at h
  choose y hy he using h
  refine ⟨fun k j => ∑ i, y i k j,fun j => ?_,fun k => ?_⟩
  · exact ModelBlocks.sum (v := fun i k => y i k j) fun i => hy i j
  simp only [he,StackColumns.sum]

end
end Microstates.ColumnModels
