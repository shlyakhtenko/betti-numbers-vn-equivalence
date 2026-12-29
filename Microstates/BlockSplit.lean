import Microstates.LocalSplit

namespace Microstates.BlockSplit
open CStarAbsorption NormedSpace SplitRefinement BlockProduct LocalSplit BlockPast FreeConjugation
open scoped ComplexOrder
noncomputable section
variable {A I : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A) (D : Option I → StarSubalgebra ℂ A)
    (b : ℕ → Set (Option I)) (X : ℕ → A) (k : ℕ)

def bundle (n : ℕ) := {p | ∃ j < k, p ∈ b (n*k+j)}
def chunk (n j : ℕ) := X (n*k+j)
def fineStep (n : ℕ) := product (fun j => exp (chunk X k n j)) k
def coarseStep (n : ℕ) := exp (partialSum (chunk X k n) k)

theorem separate (hd : Pairwise (fun i j => Disjoint (b i) (b j))) :
    Pairwise (fun i j => Disjoint (bundle b k i) (bundle b k j)) := by
  intro i j ne
  apply Set.disjoint_left.mpr
  rintro p ⟨a,ha,hp⟩ ⟨c,hc,hq⟩
  suffices i*k+a ≠ j*k+c from Set.disjoint_left.mp (hd this) hp hq
  rcases lt_or_gt_of_ne ne with h|h
  · have e := Nat.mul_le_mul_right k (show i+1 ≤ j from h)
    rw [Nat.succ_mul] at e
    omega
  have e := Nat.mul_le_mul_right k (show j+1 ≤ i from h)
  rw [Nat.succ_mul] at e
  omega

omit [PartialOrder A] [StarOrderedRing A] in
theorem join (n : ℕ) :
    product (fineStep X k) n = product (fun j => exp (X j)) (n*k) := by
  have split (a l : ℕ) :
      product (fun j => exp (X j)) (a+l) =
        product (fun j => exp (X (a+j))) l * product (fun j => exp (X j)) a := by
    induction l with
    | zero => simp [product]
    | succ l ih => rw [← Nat.add_assoc,product,ih,product,mul_assoc]
  induction n with
  | zero => simp [product]
  | succ n ih => rw [product,ih,Nat.succ_mul,split]; rfl

theorem factors (hf : Free τ.positiveMap.toLinearMap D)
    (hd : Pairwise (fun i j => Disjoint (b i) (b j))) (hx : ∀ i, X i ∈ block τ D (b i)) (n : ℕ) :
    Factors (tr τ) (fineStep X k) (coarseStep X k) n := by
  have mem (i j : ℕ) (hj : j < k) : chunk X k i j ∈ block τ D (bundle b k i) :=
    mono τ D (r := bundle b k i) (fun _ h => ⟨j,hj,h⟩) (hx (i*k+j))
  have c (i) : coarseStep X k i ∈ block τ D (bundle b k i) :=
    exponential τ D (sum_mem fun j hj => mem i j (Finset.mem_range.mp hj))
  have f (i) : fineStep X k i ∈ block τ D (bundle b k i) := by
    suffices ∀ l ≤ k, product (fun j => exp (chunk X k i j)) l ∈ block τ D (bundle b k i)
      from this _ le_rfl
    intro l hl
    induction l with
    | zero => exact one_mem _
    | succ l ih => exact mul_mem (exponential τ D (mem i l hl)) (ih (by omega))
  intro i _
  have e : Disjoint (bundle b k i) {p | ∃ j < i, p ∈ bundle b k j} := by
    apply Set.disjoint_left.mpr
    rintro p hp ⟨j,hj,hq⟩
    exact Set.disjoint_left.mp (separate b k hd (ne_of_gt hj)) hp hq
  exact factor τ D hf e (mul_mem (star_mem (c i)) (f i))
    (mul_mem (before τ D _ (bundle b k) i (fun j _ => f j))
      (star_mem (before τ D _ (bundle b k) i (fun j _ => c j))))

theorem estimate [Nontrivial A] (hf : Free τ.positiveMap.toLinearMap D)
    (hd : Pairwise (fun i j => Disjoint (b i) (b j))) (hx : ∀ i, X i ∈ block τ D (b i))
    (h : ∀ i, X i ∈ skewAdjoint A) (n : ℕ) (r : ℝ)
    (hr : ∀ i, ∀ j < k, ‖chunk X k i j‖ * ‖partialSum (chunk X k i) j‖ ≤ r) :
    ‖τ.positiveMap (product (fun j => exp (X j)) (n*k) * star (product (coarseStep X k) n)) - 1‖ ≤
      n * (cost k * (‖tr τ‖ * (2*r)^2) * ‖tr τ‖) := by
  letI : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  rw [← join]
  exact accumulate (tr τ) τ.tracial τ.normalized _ _
    (fun i => unit _ (fun j => exp_mem_unitary_of_mem_skewAdjoint (h (i*k+j))) k)
    (fun i => exp_mem_unitary_of_mem_skewAdjoint (skew (chunk X k i) (fun _ => h _) k))
    _ n (factors τ D b X k hf hd hx n) (fun i _ => LocalSplit.bound τ _ (fun _ => h _) k r (hr i))

end
end Microstates.BlockSplit
