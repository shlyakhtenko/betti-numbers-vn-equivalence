import CStarAbsorption.LocalFlowSubdivision
import Mathlib.Analysis.CStarAlgebra.Basic

/-! # Unitary implementation by subdivision of an isometric action -/
namespace CStarAbsorption
variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
  [StarRing B] [CStarRing B] [NormOneClass B]

theorem unitary_norm_of_star_mul (u : B) (hu : star u * u = 1) : ‖u‖ = 1 := by
  have h := congrArg norm hu
  rw [CStarRing.norm_star_mul_self, norm_one] at h
  nlinarith [norm_nonneg u]

theorem unitary_product_displacement (u v : B) (hv : star v * v = 1) :
    ‖u * v - 1‖ ≤ ‖u - 1‖ + ‖v - 1‖ := by
  calc
    _ = ‖(u - 1) * v + (v - 1)‖ := by congr 1; noncomm_ring
    _ ≤ ‖(u - 1) * v‖ + ‖v - 1‖ := norm_add_le _ _
    _ ≤ ‖u - 1‖ * ‖v‖ + ‖v - 1‖ := add_le_add (norm_mul_le _ _) le_rfl
    _ = _ := by rw [unitary_norm_of_star_mul v hv, mul_one]

theorem unitary_implementation_nat_mul (α : ℝ → B →⋆ₐ[ℂ] B)
    (hzero : α 0 = 1) (hadd : ∀ s t, α (s + t) = α s * α t)
    (hnorm : ∀ t b, ‖α t b‖ = ‖b‖) (s : Set B) (h : ℝ) (v : B)
    (hv : star v * v = 1) (hv' : v * star v = 1)
    (himpl : Set.EqOn (α h) (fun b => v * b * star v) s) (n : ℕ) :
    ∃ w : B, star w * w = 1 ∧ w * star w = 1 ∧
      ‖w - 1‖ ≤ (n : ℝ) * ‖v - 1‖ ∧
      Set.EqOn (α ((n : ℝ) * h)) (fun b => w * b * star w) s := by
  induction n with
  | zero => exact ⟨1, by simp, by simp, by simp, by intro b hb; simp only [Nat.cast_zero, zero_mul, hzero, star_one, one_mul, mul_one]; rfl⟩
  | succ n ih =>
    obtain ⟨w, hw, hw', hbound, hi⟩ := ih
    refine ⟨α ((n : ℝ) * h) v * w, ?_, ?_, ?_, ?_⟩
    · rw [star_mul, mul_assoc, ← mul_assoc (star ((α ((n : ℝ) * h)) v)),
        ← map_star, ← map_mul, hv, map_one, one_mul, hw]
    · rw [star_mul, mul_assoc, ← mul_assoc w, hw', one_mul, ← map_star,
        ← map_mul, hv', map_one]
    · have hn : ‖α ((n : ℝ) * h) v - 1‖ = ‖v - 1‖ := by
        simpa only [map_sub, map_one] using hnorm ((n : ℝ) * h) (v - 1)
      have hb := (unitary_product_displacement (α ((n : ℝ) * h) v) w hw).trans
        (add_le_add le_rfl hbound)
      simpa only [hn, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm] using hb
    · intro b hb
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, hadd]
      change α ((n : ℝ) * h) (α h b) = _
      rw [himpl hb, map_mul, map_mul, map_star, hi hb, star_mul]
      simp only [mul_assoc]

theorem unitary_implementation_global_exists (α : ℝ → B →⋆ₐ[ℂ] B)
    (hzero : α 0 = 1) (hadd : ∀ s t, α (s + t) = α s * α t)
    (hnorm : ∀ t b, ‖α t b‖ = ‖b‖) (s : Set B) (ε : ℝ) (hε : 0 < ε) (K : ℝ)
    (hlocal : ∀ h, |h| < ε → ∃ v : B, star v * v = 1 ∧ v * star v = 1 ∧
      ‖v - 1‖ ≤ |h| * K ∧ Set.EqOn (α h) (fun b => v * b * star v) s)
    (t : ℝ) :
    ∃ w : B, star w * w = 1 ∧ w * star w = 1 ∧ ‖w - 1‖ ≤ |t| * K ∧
      Set.EqOn (α t) (fun b => w * b * star w) s := by
  obtain ⟨n, hn, hsmall⟩ := exists_localFlow_subdivision ε hε t
  obtain ⟨v, hv, hv', hbound, hi⟩ := hlocal (t / n) hsmall
  obtain ⟨w, hw, hw', hwbound, hwi⟩ :=
    unitary_implementation_nat_mul α hzero hadd hnorm s (t / n) v hv hv' hi n
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have he : (n : ℝ) * (t / n) = t := by field_simp
  refine ⟨w, hw, hw', ?_, ?_⟩
  · have hb := hwbound.trans (mul_le_mul_of_nonneg_left hbound hnpos.le)
    have ha : (n : ℝ) * |t / n| = |t| := by
      rw [abs_div, abs_of_pos hnpos]
      field_simp
    simpa only [← mul_assoc, ha] using hb
  · simpa only [he] using hwi

end CStarAbsorption
