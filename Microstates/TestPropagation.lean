import Microstates.TestSchedule

namespace Microstates.TestPropagation
open Filter Microstates.TestSchedule Microstates.Intertwining
open scoped Topology
noncomputable section
variable {X : ℕ → Type*} {M : Type*} [MetricSpace M]
variable (π : ∀ n, X n → M) (f : ∀ n, X n → X (n+1))
variable (E : ∀ n, FiniteTests (X n))
variable (retain : ∀ n x, x ∈ (E n).val → f n x ∈ (E (n+1)).val)
variable (bound : ∀ n x, x ∈ (E n).val → dist (π n x) (π (n+1) (f n x)) ≤ radius n)

def carry (i : ℕ) (x : X i) (n : ℕ) (h : i ≤ n) : X n :=
  Nat.leRecOn (C := X) h (fun {k} => f k) x

def path (i : ℕ) (x : X i) (n : ℕ) : M :=
  if h : i ≤ n then π n (carry f i x n h) else π i x

include retain in
theorem retained {i : ℕ} {x : X i} (hx : x ∈ (E i).val) (n : ℕ) (h : i ≤ n) :
    carry f i x n h ∈ (E n).val := by
  induction n, h using Nat.le_induction with
  | base => simpa only [carry,Nat.leRecOn_self] using hx
  | succ n h ih =>
    rw [carry,Nat.leRecOn_succ h]
    exact retain n _ ih

include retain bound in
theorem steps {i : ℕ} {x : X i} (hx : x ∈ (E i).val) (n : ℕ) (h : i ≤ n) :
    dist (path π f i x n) (path π f i x (n+1)) ≤ radius n := by
  rw [path, dif_pos h, path, dif_pos (show i ≤ n + 1 from Nat.le.step h), carry, carry, Nat.leRecOn_succ h]
  exact bound n _ (retained f E retain hx n h)

variable [CompleteSpace M]

include retain bound in
theorem density (b : ℕ → M)
    (approx : ∀ n j, j ≤ n → ∃ x ∈ (E n).val, dist (b j) (π n x) ≤ radius n)
    (S : Set M)
    (image : ∀ i x, x ∈ (E i).val → ∀ y, Tendsto (path π f i x) atTop (𝓝 y) → y ∈ S) :
    closure (Set.range b) ⊆ closure S := by
  apply dense_targets
  intro n j hj
  obtain ⟨x,hx,he⟩ := approx n j hj
  have hs := steps π f E retain bound hx
  obtain ⟨y,hy,_⟩ := limit_of_steps _ n hs
  refine ⟨_,y,image n x hx y hy,?_,hs,hy⟩
  rw [path,dif_pos le_rfl,carry,Nat.leRecOn_self]
  exact he

end
end Microstates.TestPropagation
