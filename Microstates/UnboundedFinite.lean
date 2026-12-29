import Microstates.StageImage
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

namespace Microstates.UnboundedFinite
open StageModel StagePairs SemidirectProduct Passage

theorem bound {H : Type} [Group H] [Finite H] (n : ℕ)
    (f : H →* G n) (hf : Function.Injective f) :
    Nat.card H ≤ Nat.card (A n) := by
  letI := Fintype.ofFinite H
  let q : H →* A n := rightHom.comp f
  have ker (x : H) (hx : q x = 1) : x = 1 := by
    have a : f x ∈ (rightHom : G n →* A n).ker := hx
    rw [← range_inl_eq_ker_rightHom] at a
    obtain ⟨y,hy⟩ := a
    have e : y ^ Fintype.card H = 1 := by
      apply (inl_injective (φ := action (subgroups n)))
      rw [map_pow,hy,← map_pow,pow_card_eq_one,map_one,map_one]
    have b : y = 1 := pow_left_injective (Fintype.card_pos (α := H)).ne'
      (e.trans (one_pow _).symm)
    apply hf
    rw [← hy,b,map_one,map_one]
  apply Nat.card_le_card_of_injective q
  intro x y eq
  apply mul_inv_eq_one.mp
  exact ker _ (by rw [map_mul,map_inv,eq,mul_inv_cancel])

theorem impossible (r : ∀ n, Step n) (hr : ∀ n, agrees n (r n))
    (n : ℕ) (f : Limit r →* G n) (hf : Function.Injective f) : False := by
  let k := Nat.card (A n)
  have inj := (StageImage.injective r hr k).comp (D (k+3) k).subtype_injective
  have b := bound n (f.comp (StageImage.flips r k)) (hf.comp inj)
  rw [order (by omega : k ≤ k+3)] at b
  exact (not_lt_of_ge b) (Nat.lt_two_pow_self)

end Microstates.UnboundedFinite
