import Microstates.NoiseCovariance
import Microstates.RightAction
import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-! Proposition 4.1. The product trace pairing on the algebraic coarse bimodule.
The second tensor factor represents right multiplication, with reversed product. -/
namespace Microstates.CoarseGram
open FreeConjugation TracialAction RightAction UniformSpace
open scoped ComplexOrder InnerProductSpace TensorProduct
noncomputable section
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (φ : A →ₚ[ℂ] ℂ) {m : ℕ}

abbrev Fiber := Completion (φ.GNS ⊗[ℂ] φ.GNS)
abbrev Rows (m : ℕ) := PiLp 2 (fun _ : Fin m => Fiber φ)

def elementary (i : Fin m) (a b : A) : Rows φ m :=
  PiLp.single 2 i (↑(embed φ a ⊗ₜ[ℂ] embed φ b) : Fiber φ)

theorem pairing (i j : Fin m) (a b c d : A) :
    ⟪elementary φ i a b,elementary φ j c d⟫_ℂ =
      if i = j then φ (star a * c) * φ (star b * d) else 0 := by
  rw [PiLp.inner_apply,Fintype.sum_eq_single i]
  · unfold elementary
    rw [PiLp.single_eq_same]
    split_ifs with h
    · subst j
      rw [PiLp.single_eq_same,Completion.inner_coe,TensorProduct.inner_tmul,
        inner_embed,inner_embed]
    · rw [PiLp.single_eq_of_ne _ h,inner_zero_right]
  · intro k hk
    unfold elementary
    rw [PiLp.single_eq_of_ne _ hk,inner_zero_left]

variable {D : Option (Fin m) → StarSubalgebra ℂ A} {S : Fin m → A}
theorem gram (hτ : φ 1 = 1) (ht : ∀ a b, φ (a*b) = φ (b*a))
    (hf : Free φ.toLinearMap D) (hs : ∀ i, S i ∈ D (some i))
    (hz : ∀ i, φ (S i) = 0) (hv : ∀ i, φ (S i * S i) = 1)
    (hsa : ∀ i, IsSelfAdjoint (S i)) (i j : Fin m) {a b c d : A}
    (ha : a ∈ D none) (hb : b ∈ D none) (hc : c ∈ D none) (hd : d ∈ D none) :
    ⟪embed φ (a * S i * b),embed φ (c * S j * d)⟫_ℂ =
      ⟪elementary φ i a b,elementary φ j c d⟫_ℂ := by
  rw [inner_embed,pairing,star_mul,star_mul,(hsa i).star_eq]
  have he : φ (star b * (S i * star a) * (c * S j * d)) =
      φ (S i * (star a * c * S j * (d * star b))) := by
    rw [mul_assoc (star b),ht (star b)]
    simp only [mul_assoc]
  rw [he]
  have hm := NoiseCovariance.mixed (τ := φ.toLinearMap) (S := S) hτ ht hf hs hz
    i j (mul_mem (star_mem ha) hc) (mul_mem hd (star_mem hb))
  change φ _ = φ _ * (φ _ * φ _) at hm
  rw [hm,ht d (star b)]
  split_ifs with h
  · subst j
    rw [hv,mul_one]
  · have hij : φ (S i * S j) = 0 :=
      hf (.cons (hs i) (hz i) (by simpa using h) (.single (hs j) (hz j)))
    rw [hij,mul_zero,mul_zero]

end
end Microstates.CoarseGram
