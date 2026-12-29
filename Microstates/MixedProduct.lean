import Microstates.MixedExp

namespace Microstates.MixedProduct
open CStarAbsorption BlockProduct SplitRefinement BlockPast FreeConjugation
open scoped ComplexOrder
noncomputable section
variable {A I : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A) (D : Option I → StarSubalgebra ℂ A)
    (b : ℕ → Set (Option I)) (v w : ℕ → A)

def pair (n : ℕ) := τ.positiveMap (star (product v n) * product w n)

theorem succ (hf : Free τ.positiveMap.toLinearMap D)
    (hd : Pairwise (fun i j => Disjoint (b i) (b j)))
    (hv : ∀ i, v i ∈ block τ D (b i)) (hw : ∀ i, w i ∈ block τ D (b i)) (n : ℕ) :
    pair τ v w (n+1) = τ.positiveMap (star (v n) * w n) * pair τ v w n := by
  have e : Disjoint (b n) {k | ∃ j < n, k ∈ b j} := by
    apply Set.disjoint_left.mpr
    rintro k hk ⟨j,hj,hk'⟩
    exact Set.disjoint_left.mp (hd (ne_of_gt hj)) hk hk'
  unfold pair
  rw [product,product,star_mul,mul_assoc,← mul_assoc (star (v n)),τ.tracial (star (product v n)),
    mul_assoc,τ.tracial (star (product v n)) (product w n)]
  exact factor τ D hf e (mul_mem (star_mem (hv n)) (hw n))
    (mul_mem (before τ D w b n (fun i _ => hw i)) (star_mem (before τ D v b n (fun i _ => hv i))))

theorem estimate [Nontrivial A] (hf : Free τ.positiveMap.toLinearMap D)
    (hd : Pairwise (fun i j => Disjoint (b i) (b j)))
    (hv : ∀ i, v i ∈ block τ D (b i)) (hw : ∀ i, w i ∈ block τ D (b i))
    (uv : ∀ i, v i ∈ unitary A) (uw : ∀ i, w i ∈ unitary A)
    (z : ℂ) (hz : ‖z‖ ≤ 1) (r : ℝ) (he : ∀ i, ‖τ.positiveMap (star (v i)*w i) - z‖ ≤ r)
    (n : ℕ) : ‖pair τ v w n - z^n‖ ≤ n * (r * ‖tr τ‖) := by
  induction n with
  | zero => simp [pair,product,τ.normalized]
  | succ n ih =>
    have hp : ‖pair τ v w n‖ ≤ ‖tr τ‖ := by
      have h := (tr τ).le_opNorm (star (product v n) * product w n)
      rwa [CStarRing.norm_of_mem_unitary (mul_mem (Unitary.star_mem (unit v uv n)) (unit w uw n)),
        mul_one] at h
    rw [succ τ D b v w hf hd hv hw,pow_succ',Nat.cast_succ,add_mul,one_mul,add_comm ((n:ℝ)*_)]
    rw [show τ.positiveMap (star (v n)*w n)*pair τ v w n - z*z^n =
      (τ.positiveMap (star (v n)*w n) - z)*pair τ v w n +
        z*(pair τ v w n - z^n) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul]
    exact add_le_add (mul_le_mul (he n) hp (norm_nonneg _) ((norm_nonneg _).trans (he n)))
      ((mul_le_of_le_one_left (norm_nonneg _) hz).trans ih)

end
end Microstates.MixedProduct
