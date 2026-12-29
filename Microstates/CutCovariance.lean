import Microstates.CutRouting

/-! The block diagonal covariance is a projection on the two factors of a cut. -/
namespace Microstates.CutCovariance
open CutJet CutRouting Repack
noncomputable section
variable {A I : Type} [CStarAlgebra A] [Fintype I] (p : I → A) (τ : A →ₗ[ℂ] ℂ)

def corner (a b : A) : ℂ := ∑ i, τ (a * p i) * τ (p i * b)

def initial : Cuts A
  | 0 => corner p τ
  | _+1 => fun a b => τ a * τ b

def scalar : Cuts A := fun _ a b => τ a * τ b

theorem inside (h : Blocks p) (i : I) (a b : A) :
    corner p τ (a*p i) (p i*b) = τ (a*p i) * τ (p i*b) := by
  unfold corner
  rw [Finset.sum_eq_single i]
  · rw [mul_assoc, ← mul_assoc (p i), h.idem]
  · intro j _ ne
    rw [mul_assoc, h.orth i j ne.symm, mul_zero, map_zero, zero_mul]
  · simp

theorem outside (h : Blocks p) (tr : ∀ a b, τ (a*b) = τ (b*a)) (i : I) (a b : A) :
    corner p τ (p i*a) (b*p i) = τ (a*p i) * τ (p i*b) := by
  unfold corner
  rw [Finset.sum_eq_single i]
  · rw [mul_assoc, tr (p i), mul_assoc a, h.idem, tr (p i) (b*p i),
      mul_assoc b, h.idem, tr b]
  · intro j _ ne
    rw [mul_assoc, tr (p i), mul_assoc a, h.orth j i ne, mul_zero, map_zero, zero_mul]
  · simp

def piece (m : ℕ) : Cuts A := fun n a b => if n = m then corner p τ a b else 0

theorem diagonal {B : Set A} {s : ℕ → A} (h : Blocks p) (hp : ∀ i, p i ∈ B)
    (hz : (0 : A) ∈ B) (m : ℕ) :
    Jet B s (initial p τ) (diag p (s m)) (piece p τ m) := by
  have he : piece p τ m =
      ∑ i, (fun (n : ℕ) (a b : A) => atom (initial p τ) m n (a*p i) (p i*b)) := by
    funext n a b
    simp only [Finset.sum_apply, atom, piece]
    by_cases eq : n = m
    · subst m
      cases n with
      | zero => simp only [if_true, initial, inside p τ h]; rfl
      | succ k => simp [initial, corner]
    · simp [eq]
  rw [he]
  exact CutJet.sum hz _ _ fun i => sandwich (.letter m) (hp i)

def entries (m : ℕ) : Cuts A :=
  piece p τ m + (atom (initial p τ) (m+1) - piece p τ (m+1))

theorem evaluate (m n : ℕ) (a b : A) :
    entries p τ m n a b = piece p τ m n a b +
      (if n = m+1 then τ a * τ b - corner p τ a b else 0) := by
  by_cases e : n = m+1
  · subst n
    simp [entries, atom, piece, initial]
  · simp [entries, atom, piece, e]

theorem exterior (h : Blocks p) (tr : ∀ a b, τ (a*b) = τ (b*a)) (m n : ℕ) (a b : A) :
    outer p (entries p τ m) n a b = piece p τ m n a b := by
  unfold outer
  have step (i : I) : entries p τ m n (p i*a) (b*p i) =
      if n = m then τ (a*p i) * τ (p i*b) else 0 := by
    rw [evaluate, piece, outside p τ h tr, tr (p i) a, tr b (p i)]
    simp
  simp_rw [step]
  by_cases ne : n = m <;> simp [ne, piece, corner]

theorem recombine {B : Set A} {s : ℕ → A} (h : Blocks p)
    (tr : ∀ a b, τ (a*b) = τ (b*a)) (hp : ∀ i, p i ∈ B) (hz : (0 : A) ∈ B)
    (law : Law τ B s (initial p τ)) : Law τ B (shift p s) (scalar τ) := by
  apply transfer p τ tr hp law
  intro m
  refine ⟨entries p τ m, .add (diagonal p τ h hp hz m)
    (.sub (.letter (m+1)) (diagonal p τ h hp hz (m+1))), ?_⟩
  funext n a b
  change outer p (entries p τ m) n a b + (entries p τ m (n+1) a b -
    outer p (entries p τ m) (n+1) a b) = _
  rw [exterior p τ h tr, exterior p τ h tr, evaluate]
  by_cases ne : n = m <;> simp [piece, ne, atom, scalar]

end
end Microstates.CutCovariance
