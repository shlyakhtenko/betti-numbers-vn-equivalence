import Microstates.FreeBasis

/-! Reassign the diagonal corners of a countable family, keeping the other entries. -/
namespace Microstates.Repack
noncomputable section
variable {A I : Type} [CStarAlgebra A] [Fintype I] (p : I → A)

def diag (a : A) : A := ∑ i, p i * a * p i

def shift (s : ℕ → A) (n : ℕ) : A :=
  diag p (s n) + (s (n+1) - diag p (s (n+1)))

structure Blocks : Prop where
  idem : ∀ i, p i * p i = p i
  orth : ∀ i j, i ≠ j → p i * p j = 0
  adj : ∀ i, star (p i) = p i

theorem cut (h : Blocks p) (a : A) (i : I) :
    p i * diag p a = p i * a * p i := by
  unfold diag
  rw [Finset.mul_sum, Finset.sum_eq_single i]
  · rw [← mul_assoc, ← mul_assoc, h.idem]
  · intro j _ ne
    rw [← mul_assoc, ← mul_assoc, h.orth i j ne.symm, zero_mul, zero_mul]
  · simp

theorem read (h : Blocks p) (s : ℕ → A) (n : ℕ) :
    diag p (shift p s n) = diag p (s n) := by
  unfold shift
  change (∑ i, p i * (diag p (s n) + (s (n+1) - diag p (s (n+1)))) * p i) = ∑ i, p i * s n * p i
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_add, mul_sub, cut p h, cut p h, add_mul, sub_mul, mul_assoc _ (p i), h.idem,
    mul_assoc _ (p i), h.idem, sub_self, add_zero]

theorem recover (h : Blocks p) (s : ℕ → A) (n : ℕ) :
    s (n+1) = shift p s n - diag p (shift p s n) + diag p (shift p s (n+1)) := by
  rw [read p h, read p h, shift]
  abel

theorem adjoint (h : Blocks p) (s : ℕ → A) (hs : ∀ n, star (s n) = s n) (n : ℕ) :
    star (shift p s n) = shift p s n := by
  have hd (k : ℕ) : star (diag p (s k)) = diag p (s k) := by
    simp [diag, star_sum, h.adj, hs, mul_assoc]
  rw [shift, star_add, star_sub, hd, hd, hs]

theorem generates (h : Blocks p) (s : ℕ → A) (h0 : diag p (s 0) = s 0)
    (B : StarSubalgebra ℂ A) (hp : ∀ i, p i ∈ B) :
    (∀ n, shift p s n ∈ B) ↔ ∀ n, s n ∈ B := by
  have hd (a : A) (ha : a ∈ B) : diag p a ∈ B :=
    B.sum_mem fun i _ => B.mul_mem (B.mul_mem (hp i) ha) (hp i)
  constructor
  · intro ht n
    cases n with
    | zero => rw [← h0, ← read p h]; exact hd _ (ht 0)
    | succ k =>
      rw [recover p h s k]
      exact B.add_mem (B.sub_mem (ht k) (hd _ (ht k))) (hd _ (ht (k+1)))
  · intro hs n
    exact B.add_mem (hd _ (hs n)) (B.sub_mem (hs _) (hd _ (hs _)))

end
end Microstates.Repack
