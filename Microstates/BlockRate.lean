import Microstates.BlockOrbit
import Microstates.OrbitReturn

namespace Microstates.BlockRate
open MatrixTuple BlockRecovery OrbitRate MicrostateProfile AsymptoticPacking Real Filter

theorem scale {N M a b : ℕ} (hn : 0 < N) (hm : 0 < M) {C B : ℝ}
    (hM : (M : ℝ) ≤ C*N) (hb : normalized M b ≤ B)
    (h : (a:ℝ) ≤ b*(289:ℝ)^(M^2)) : normalized N a ≤ (B + log 289)*C^2 := by
  have hu := OrbitReturn.bound (a := a) (b := b) hm (C := 289) (r := 1)
    (by norm_num) one_pos le_rfl (by simpa using h)
  rw [log_one,abs_zero,add_zero] at hu
  have hle := hu.trans (add_le_add_left hb _)
  have hp := (normalized_nonneg M a).trans hle
  have hd : (M:ℝ)^2 ≤ (C*N)^2 := pow_le_pow_left₀ (by positivity) hM _
  rw [normalized,div_le_iff₀ (by positivity)] at hle ⊢
  rw [mul_assoc,← mul_pow]
  exact hle.trans (mul_le_mul_of_nonneg_left hd hp)

variable {A B : Type*} [NormedRing A] [Algebra ℂ A] [NormedRing B] [Algebra ℂ B]
    {n : ℕ} (τ : A →ₗ[ℂ] ℂ) (X : Fin n → A) (σ : B →ₗ[ℂ] ℂ) (Y : Fin n → B)

def Extension : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ t : Tolerance, ∃ s : Tolerance, ∀ᶠ N : ℕ in atTop,
    ∃ M : ℕ, ∃ f : Fin N ↪ Fin M, (M:ℝ) ≤ C*N ∧
      ∀ x ∈ microstates τ X (Jung.cutoff X) s N,
        ∃ y ∈ microstates σ Y (Jung.cutoff Y) t M, Extends f x y

theorem transfer (he : Extension τ X σ Y) (hb : Bounded σ Y) : Bounded τ X := by
  obtain ⟨C,hc,h⟩ := he
  obtain ⟨b,hb⟩ := hb
  refine ⟨(b+log 289)*C^2,fun r hr => ?_⟩
  let d := r / (n*(4*C)*2+1)
  have hc' := one_pos.trans_le hc
  have hd : 0 < d := by unfold d; positivity
  have heq : d*(n*(4*C)*2+1) = r := div_mul_cancel₀ _ (by positivity)
  have hsmall : n*(4*C)*(2*d) < r := by linarith
  obtain ⟨t,ht⟩ := hb d hd
  obtain ⟨s,hs⟩ := h t
  refine ⟨s,?_⟩
  obtain ⟨k,hk⟩ := eventually_atTop.1 ht
  filter_upwards [hs,eventually_ge_atTop k,eventually_gt_atTop 0] with N hN hkN hn
  obtain ⟨M,f,hM,hl⟩ := hN
  have hm : N ≤ M := by simpa using Fintype.card_le_of_injective f f.injective
  letI : NeZero N := ⟨hn.ne'⟩
  letI : NeZero M := ⟨(hn.trans_le hm).ne'⟩
  intro S hS sep
  obtain ⟨T,hT,ht',card⟩ := BlockOrbit.compare f hc hM hd hsmall sep _
    (fun x hx => hl x (hS hx))
  exact scale hn (hn.trans_le hm) hM (hk M (hkN.trans hm) T hT ht') card

end Microstates.BlockRate
