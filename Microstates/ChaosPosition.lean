import Microstates.ChaosWord

/-! The position of the latest increment splits each positive degree orthogonally. -/
namespace Microstates.ChaosPosition
open TraceDistance TraceProjection InverseRotation StepIsometry
noncomputable section
variable {A I : Type*} [CStarAlgebra A] {τ : A →ₗ[ℂ] ℂ}
  {W : ℝ → StarSubalgebra ℂ A} {S : ℝ → I → A}
  {a b c d : ℝ} {x y r s : A} {i j : I}

open ChaosInterval ChaosWord
variable {n m k l : ℕ} {t u : ℝ}

def blocks (S : ℝ → I → A) (t : ℝ) (n m : ℕ) : Set A :=
  {z | ∃ a b i x y, 0 ≤ a ∧ a ≤ b ∧ b ≤ t ∧ Word S a n x ∧ Word S a m y ∧
    z = inc S a b i x y}

def position (S : ℝ → I → A) (t : ℝ) (n m : ℕ) :=
  Submodule.span ℂ (blocks S t n m)

theorem into : position S t n m ≤ layer S t (n+1+m) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,b,i,x,y,ha,hab,hbt,hx,hy,rfl⟩
  exact Submodule.subset_span (Word.node i ha hab hbt hx hy)

theorem decompose (q : ℕ) :
    layer S t (q+1) = ⨆ i : Fin (q+1), position S t i.val (q-i.val) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro z hz
    change Word S t (q+1) z at hz
    suffices ∀ d, Word S t d z → q+1 = d →
        z ∈ (⨆ j : Fin (q+1), position S t j.val (q-j.val)) from this _ hz rfl
    intro d hw he
    cases hw with
    | scalar => omega
    | @node a b _ n m x y i ha hab hbt hx hy =>
      refine SetLike.le_def.mp (le_iSup (fun j : Fin (q+1) => position S t j.val (q-j.val)) ⟨n, by omega⟩) ?_
      change inc S a b i x y ∈ position S t n (q-n)
      rw [show q-n = m by omega]
      exact Submodule.subset_span ⟨a,b,i,x,y,ha,hab,hbt,hx,hy,rfl⟩
  · refine iSup_le fun i => ?_
    have h := into (S := S) (t := t) (n := i.val) (m := q-i.val)
    rwa [show i.val+1+(q-i.val) = q+1 by omega] at h

theorem piece_mem (ha : 0 ≤ a) (hab : a ≤ b) (hbt : b ≤ t)
    (hx : x ∈ layer S a n) (hy : y ∈ layer S a m) :
    inc S a b i x y ∈ position S t n m := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    induction hy using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span ⟨a,b,i,x,y,ha,hab,hbt,hx,hy,rfl⟩
    | zero => simp [inc]
    | add _ _ _ _ h1 h2 => rw [inc, mul_add]; exact add_mem h1 h2
    | smul z _ _ h => rw [inc, mul_smul_comm]; exact Submodule.smul_mem _ z h
  | zero => simp [inc]
  | add _ _ _ _ h1 h2 => rw [inc, add_mul, add_mul]; exact add_mem h1 h2
  | smul z _ _ h => rw [inc, smul_mul_assoc, smul_mul_assoc]; exact Submodule.smul_mem _ z h

theorem step (F : Finset I) (w : ℝ → I → ℂ) {X Y : ℝ → I → A}
    {v : ℕ → ℝ} {q : ℕ} (p : Partition v q t)
    (hx : ∀ a ≥ 0, ∀ i, X a i ∈ layer S a n)
    (hy : ∀ a ≥ 0, ∀ i, Y a i ∈ layer S a m) :
    StepIsometry.integral F S w X Y v q ∈ position S t n m := by
  refine sum_mem fun j hj => sum_mem fun i _ => Submodule.smul_mem _ _ ?_
  exact piece_mem (i := i) (p.nonneg j) (p.mono (Nat.le_succ j))
    (p.le_end (Finset.mem_range.mp hj)) (hx _ (p.nonneg j) i) (hy _ (p.nonneg j) i)

theorem disjoint [DecidableEq I] (ht : FaithfulTrace τ) (hs : Increments τ W S)
    (hx : x ∈ position S t n m) (hr : r ∈ position S u k l) (hne : n ≠ k ∨ m ≠ l) :
    τ (star x * r) = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    induction hr using Submodule.span_induction with
    | mem r hr =>
      obtain ⟨a,b,i,x,y,ha,hab,_,hx,hy,rfl⟩ := hx
      obtain ⟨c,d,j,r,s,hc,hcd,_,hr,hs',rfl⟩ := hr
      exact positions ht hs ha hab hc hcd hx hy hr hs' hne
    | zero => simp
    | add _ _ _ _ h1 h2 => simp [mul_add, h1, h2]
    | smul _ _ _ h => simp [h]
  | zero => simp
  | add _ _ _ _ h1 h2 => simp [add_mul, h1, h2]
  | smul _ _ _ h => simp [h]

end
end Microstates.ChaosPosition
