import Microstates.BlockPast

namespace Microstates.BlockProduct
open CStarAbsorption FreeConjugation BlockPast SplitRefinement
open scoped ComplexOrder
noncomputable section
variable {A I : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A) (D : Option I → StarSubalgebra ℂ A)

def tr : A →L[ℂ] ℂ := ⟨τ.positiveMap.toLinearMap,map_continuous τ.positiveMap⟩

theorem before (v : ℕ → A) (b : ℕ → Set (Option I)) (i : ℕ)
    (h : ∀ j < i, v j ∈ block τ D (b j)) :
    product v i ∈ block τ D {k | ∃ j < i, k ∈ b j} := by
  induction i with
  | zero => exact (block τ D _).one_mem
  | succ i ih =>
    rw [product]
    refine mul_mem (mono τ D ?_ (h i i.lt_succ_self)) (mono τ D ?_
      (ih (fun j hj => h j (Nat.lt_succ_of_lt hj))))
    · exact fun k hk => ⟨i,i.lt_succ_self,hk⟩
    rintro k ⟨j,hj,hk⟩
    exact ⟨j,Nat.lt_succ_of_lt hj,hk⟩

theorem factors (hf : Free τ.positiveMap.toLinearMap D) (b : ℕ → Set (Option I))
    (hd : Pairwise (fun i j => Disjoint (b i) (b j))) (x y : ℕ → A) (n : ℕ)
    (hx : ∀ i < n, x i ∈ block τ D (b i)) (hy : ∀ i < n, y i ∈ block τ D (b i)) :
    Factors (tr τ) (fine x y) (coarse x y) n := by
  have f (i) (h : i < n) : fine x y i ∈ block τ D (b i) :=
    mul_mem (exponential τ D (hx i h)) (exponential τ D (hy i h))
  have c (i) (h : i < n) : coarse x y i ∈ block τ D (b i) :=
    exponential τ D (add_mem (hx i h) (hy i h))
  intro i hi
  have e : Disjoint (b i) {k | ∃ j < i, k ∈ b j} := by
    apply Set.disjoint_left.mpr
    rintro k hk ⟨j,hj,hk'⟩
    exact Set.disjoint_left.mp (hd (ne_of_gt hj)) hk hk'
  exact factor τ D hf e (mul_mem (star_mem (c i hi)) (f i hi))
    (mul_mem (before τ D _ b i (fun j hj => f j (hj.trans hi)))
      (star_mem (before τ D _ b i (fun j hj => c j (hj.trans hi)))))

theorem estimate [Nontrivial A] (hf : Free τ.positiveMap.toLinearMap D)
    (b : ℕ → Set (Option I)) (hd : Pairwise (fun i j => Disjoint (b i) (b j)))
    (x y : ℕ → A) (n : ℕ) (hx : ∀ i < n, x i ∈ block τ D (b i))
    (hy : ∀ i < n, y i ∈ block τ D (b i))
    (sx : ∀ i, x i ∈ skewAdjoint A) (sy : ∀ i, y i ∈ skewAdjoint A)
    (r : ℝ) (hr : ∀ i < n, ‖x i‖ * ‖y i‖ ≤ r) :
    ‖τ.positiveMap (product (fine x y) n * star (product (coarse x y) n)) - 1‖ ≤
      n * (‖tr τ‖ * (2 * r)^2 * ‖tr τ‖) :=
  SplitRefinement.bound (tr τ) τ.tracial τ.normalized x y sx sy n
    (factors τ D hf b hd x y n hx hy) r hr

end
end Microstates.BlockProduct
