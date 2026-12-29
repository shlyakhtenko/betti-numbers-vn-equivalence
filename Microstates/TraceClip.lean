import Microstates.TracialAction
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.Tactic.NoncommRing

/-! Adapted from free-group-factors e631363ef3, CStarAbsorption.TracialPositiveProduct,
TracialPositivePart, TracialClipping, TracialSelfAdjointClipping, TracialSharpClipping
and TracialClippingCFC. Use Mathlib's GNS space directly. Faithfulness is unnecessary. -/
namespace Microstates.TraceClip
open scoped ComplexOrder
open TracialAction
variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

theorem tracialState_mul_nonneg (φ : B →ₚ[ℂ] ℂ) (htr : ∀ a b, φ (a*b) = φ (b*a)) (a b : B)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ φ (a * b) := by
  let s := CFC.sqrt b
  have hs : star s = s := (CFC.sqrt_nonneg b).isSelfAdjoint.star_eq
  have hsq : s * s = b := CFC.sqrt_mul_sqrt_self b hb
  have hp : 0 ≤ φ (star s * a * s) :=
    φ.map_nonneg (star_left_conjugate_nonneg ha s)
  have he : φ (star s * a * s) = φ (a * b) := by
    rw [hs, mul_assoc, htr s (a * s), mul_assoc, hsq]
  exact he ▸ hp


theorem positivePart_square_expansion (x y : B) (hx : IsSelfAdjoint x) (hy : 0 ≤ y) :
    star (x - y) * (x - y) = star (x⁺ - y) * (x⁺ - y) +
      star x⁻ * x⁻ + y * x⁻ + x⁻ * y := by
  have hp := (CFC.posPart_nonneg x).isSelfAdjoint.star_eq
  have hn := (CFC.negPart_nonneg x).isSelfAdjoint.star_eq
  rw [star_sub, hx.star_eq, hy.isSelfAdjoint.star_eq, star_sub, hp,
    hy.isSelfAdjoint.star_eq, hn]
  have hcalc : (x⁺ - x⁻ - y) * (x⁺ - x⁻ - y) =
      (x⁺ - y) * (x⁺ - y) + x⁻ * x⁻ + y * x⁻ + x⁻ * y := by
    noncomm_ring [CFC.posPart_mul_negPart, CFC.negPart_mul_posPart]
  simpa only [CFC.posPart_sub_negPart x hx] using hcalc

theorem tracialPositivePart_square_le (φ : B →ₚ[ℂ] ℂ) (htr : ∀ a b, φ (a*b) = φ (b*a))
    (x y : B) (hx : IsSelfAdjoint x) (hy : 0 ≤ y) :
    (φ (star (x⁺ - y) * (x⁺ - y))).re ≤
      (φ (star (x - y) * (x - y))).re := by
  have he := congrArg (fun z : B => (φ z).re)
    (positivePart_square_expansion x y hx hy)
  simp only [map_add, Complex.add_re] at he
  have h0 := (Complex.le_def.mp
    (φ.map_nonneg (star_mul_self_nonneg x⁻))).1
  have h1 := (Complex.le_def.mp
    (tracialState_mul_nonneg φ htr y x⁻ hy (CFC.negPart_nonneg x))).1
  have h2 := (Complex.le_def.mp
    (tracialState_mul_nonneg φ htr x⁻ y (CFC.negPart_nonneg x) hy)).1
  simp only [Complex.zero_re] at h0 h1 h2
  linarith

theorem tracialPositivePart_norm_le (φ : B →ₚ[ℂ] ℂ) (htr : ∀ a b, φ (a*b) = φ (b*a))
    (x y : B) (hx : IsSelfAdjoint x) (hy : 0 ≤ y) :
    ‖embed φ (x⁺ - y)‖ ≤
      ‖embed φ (x - y)‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simpa only [norm_sq] using tracialPositivePart_square_le φ htr x y hx hy

theorem positivePart_le_scalar (x : B) (hx : IsSelfAdjoint x) (r : ℝ) (hr : 0 ≤ r)
    (hbound : x ≤ algebraMap ℝ B r) : x⁺ ≤ algebraMap ℝ B r := by
  rw [CFC.posPart_def, cfcₙ_eq_cfc]
  apply cfc_le_algebraMap (fun t : ℝ => t⁺) r x
  intro t ht
  change max t 0 ≤ r
  exact max_le ((le_algebraMap_iff_spectrum_le (R := ℝ) hx).mp hbound t ht) hr

noncomputable def positiveClip (r : ℝ) (x : B) : B :=
  algebraMap ℝ B r - (algebraMap ℝ B r - x⁺)⁺

theorem positiveClip_bounds (r : ℝ) (hr : 0 ≤ r) (x : B) :
    0 ≤ positiveClip r x ∧ positiveClip r x ≤ algebraMap ℝ B r := by
  have hs : IsSelfAdjoint (algebraMap ℝ B r) :=
    (show IsSelfAdjoint r from by simp [IsSelfAdjoint]).algebraMap B
  have hb := hs.sub (CFC.posPart_nonneg x).isSelfAdjoint
  have h := positivePart_le_scalar (algebraMap ℝ B r - x⁺) hb r hr
    (sub_le_self _ (CFC.posPart_nonneg x))
  exact ⟨sub_nonneg.mpr h, sub_le_self _ (CFC.posPart_nonneg _)⟩

theorem positiveClip_norm_le (r : ℝ) (hr : 0 ≤ r) (x : B) :
    ‖positiveClip r x‖ ≤ r :=
  (CStarAlgebra.norm_le_iff_le_algebraMap _ hr (positiveClip_bounds r hr x).1).mpr
    (positiveClip_bounds r hr x).2

theorem positiveClip_l2_le (φ : B →ₚ[ℂ] ℂ) (htr : ∀ a b, φ (a*b) = φ (b*a)) (r : ℝ)
    (x y : B) (hx : IsSelfAdjoint x) (hy : 0 ≤ y) (hyr : y ≤ algebraMap ℝ B r) :
    ‖embed φ (positiveClip r x - y)‖ ≤
      ‖embed φ (x - y)‖ := by
  have hs : IsSelfAdjoint (algebraMap ℝ B r) :=
    (show IsSelfAdjoint r from by simp [IsSelfAdjoint]).algebraMap B
  have h := tracialPositivePart_norm_le φ htr
    (algebraMap ℝ B r - x⁺) (algebraMap ℝ B r - y)
    (hs.sub (CFC.posPart_nonneg x).isSelfAdjoint) (sub_nonneg.mpr hyr)
  have he1 : (algebraMap ℝ B r - x⁺)⁺ - (algebraMap ℝ B r - y) =
      -(positiveClip r x - y) := by
    dsimp only [positiveClip]
    abel
  have he2 : (algebraMap ℝ B r - x⁺) - (algebraMap ℝ B r - y) = -(x⁺ - y) := by
    abel
  rw [he1, he2, map_neg, map_neg, norm_neg, norm_neg] at h
  exact h.trans (tracialPositivePart_norm_le φ htr x y hx hy)


noncomputable def selfAdjointClip (r : ℝ) (x : B) : B :=
  positiveClip (r + r) (x + algebraMap ℝ B r) - algebraMap ℝ B r

theorem selfAdjointClip_isSelfAdjoint (r : ℝ) (hr : 0 ≤ r) (x : B) :
    IsSelfAdjoint (selfAdjointClip r x) := by
  exact (positiveClip_bounds (r + r) (add_nonneg hr hr) _).1.isSelfAdjoint.sub
    ((show IsSelfAdjoint r from by simp [IsSelfAdjoint]).algebraMap B)

theorem selfAdjointClip_norm_le (r : ℝ) (hr : 0 ≤ r) (x : B) :
    ‖selfAdjointClip r x‖ ≤ 3 * r := by
  have hs : ‖algebraMap ℝ B r‖ ≤ r := by
    apply (CStarAlgebra.norm_le_iff_le_algebraMap _ hr ?_).mpr le_rfl
    exact algebraMap_nonneg B hr
  have h := positiveClip_norm_le (r + r) (add_nonneg hr hr) (x + algebraMap ℝ B r)
  exact (norm_sub_le _ _).trans (by linarith)

theorem selfAdjointClip_l2_le (φ : B →ₚ[ℂ] ℂ) (htr : ∀ a b, φ (a*b) = φ (b*a)) (r : ℝ) (x y : B)
    (hx : IsSelfAdjoint x) (hylo : -(algebraMap ℝ B r) ≤ y)
    (hyhi : y ≤ algebraMap ℝ B r) :
    ‖embed φ (selfAdjointClip r x - y)‖ ≤
      ‖embed φ (x - y)‖ := by
  have hs : IsSelfAdjoint (algebraMap ℝ B r) :=
    (show IsSelfAdjoint r from by simp [IsSelfAdjoint]).algebraMap B
  have hlo : 0 ≤ y + algebraMap ℝ B r := by
    simpa [add_comm] using add_le_add_right hylo (algebraMap ℝ B r)
  have hhi : y + algebraMap ℝ B r ≤ algebraMap ℝ B (r + r) := by
    simpa only [map_add, add_comm] using add_le_add_right hyhi (algebraMap ℝ B r)
  have h := positiveClip_l2_le φ htr (r + r) (x + algebraMap ℝ B r)
    (y + algebraMap ℝ B r) (hx.add hs) hlo hhi
  have he : positiveClip (r + r) (x + algebraMap ℝ B r) -
      (y + algebraMap ℝ B r) = selfAdjointClip r x - y := by
    dsimp only [selfAdjointClip]
    abel
  simpa only [he, add_sub_add_right_eq_sub] using h


theorem selfAdjointClip_order_bounds (r : ℝ) (hr : 0 ≤ r) (x : B) :
    -(algebraMap ℝ B r) ≤ selfAdjointClip r x ∧
      selfAdjointClip r x ≤ algebraMap ℝ B r := by
  have h := positiveClip_bounds (r + r) (add_nonneg hr hr) (x + algebraMap ℝ B r)
  constructor
  · simpa only [selfAdjointClip, zero_sub] using
      sub_le_sub_right h.1 (algebraMap ℝ B r)
  · rw [selfAdjointClip, sub_le_iff_le_add]
    simpa only [map_add] using h.2

theorem selfAdjoint_norm_le_of_scalar_bounds (x : B) (hx : IsSelfAdjoint x)
    (r : ℝ) (hr : 0 ≤ r) (hlo : -(algebraMap ℝ B r) ≤ x)
    (hhi : x ≤ algebraMap ℝ B r) : ‖x‖ ≤ r := by
  obtain hsub | hnon := subsingleton_or_nontrivial B
  · have hx0 : x = 0 := Subsingleton.elim _ _
    simpa only [hx0, norm_zero] using hr
  · rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum hx with hp | hn
    · exact (le_algebraMap_iff_spectrum_le hx).mp hhi ‖x‖ hp
    · have h := (algebraMap_le_iff_le_spectrum hx).mp
        (show algebraMap ℝ B (-r) ≤ x from by simpa only [map_neg] using hlo) (-‖x‖) hn
      linarith

theorem selfAdjointClip_norm_le_radius (r : ℝ) (hr : 0 ≤ r) (x : B) :
    ‖selfAdjointClip r x‖ ≤ r :=
  selfAdjoint_norm_le_of_scalar_bounds _ (selfAdjointClip_isSelfAdjoint r hr x) r hr
    (selfAdjointClip_order_bounds r hr x).1 (selfAdjointClip_order_bounds r hr x).2

theorem selfAdjointClip_traceL2_le (φ : B →ₚ[ℂ] ℂ) (htr : ∀ a b, φ (a*b) = φ (b*a)) (r : ℝ) (x y : B)
    (hx : IsSelfAdjoint x) (hy : IsSelfAdjoint y) (hbound : ‖x‖ ≤ r) :
    ‖embed φ (selfAdjointClip r y - x)‖ ≤
      ‖embed φ (y - x)‖ := by
  have hs : algebraMap ℝ B ‖x‖ ≤ algebraMap ℝ B r := by
    rw [← sub_nonneg, ← map_sub]
    exact algebraMap_nonneg B (sub_nonneg.mpr hbound)
  exact
    selfAdjointClip_l2_le φ htr r y x hy
      ((neg_le_neg hs).trans hx.neg_algebraMap_norm_le_self)
      (hx.le_algebraMap_norm_self.trans hs)


omit [PartialOrder B] [StarOrderedRing B] in
theorem posPart_cfc_real (f : ℝ → ℝ) (hf : Continuous f) (x : B)
    (hx : IsSelfAdjoint x) : (cfc f x)⁺ = cfc (fun t => (f t)⁺) x := by
  rw [CFC.posPart_def, cfcₙ_eq_cfc]
  exact (cfc_comp' (fun t : ℝ => t⁺) f x (by fun_prop) hf.continuousOn hx).symm

omit [PartialOrder B] [StarOrderedRing B] in
theorem selfAdjointClip_eq_cfc_nested (r : ℝ) (x : B) (hx : IsSelfAdjoint x) :
    selfAdjointClip r x =
      cfc (fun t : ℝ => (r + r) - ((r + r) - (t + r)⁺)⁺ - r) x := by
  unfold selfAdjointClip positiveClip
  symm
  rw [cfc_sub (fun t : ℝ => (r + r) - ((r + r) - (t + r)⁺)⁺)
      (fun _ => r) x (by fun_prop) continuousOn_const,
    cfc_const r x hx,
    cfc_sub (fun _ : ℝ => r + r) (fun t => ((r + r) - (t + r)⁺)⁺) x
      continuousOn_const (by fun_prop), cfc_const (r + r) x hx,
    ← posPart_cfc_real (fun t : ℝ => (r + r) - (t + r)⁺) (by fun_prop) x hx,
    cfc_sub (fun _ : ℝ => r + r) (fun t => (t + r)⁺) x
      continuousOn_const (by fun_prop), cfc_const (r + r) x hx,
    ← posPart_cfc_real (fun t : ℝ => t + r) (by fun_prop) x hx,
    cfc_add_const r (fun t : ℝ => t) x continuous_id.continuousOn hx,
    cfc_id' ℝ x hx]

theorem clip_scalar_identity (r t : ℝ) :
    (r + r) - ((r + r) - (t + r)⁺)⁺ - r = min r (max (-r) t) := by
  change (r + r) - max ((r + r) - max (t + r) 0) 0 - r = min r (max (-r) t)
  grind

omit [PartialOrder B] [StarOrderedRing B] in
theorem selfAdjointClip_eq_cfc_clamp (r : ℝ) (x : B)
    (hx : IsSelfAdjoint x) :
    selfAdjointClip r x = cfc (fun t : ℝ => min r (max (-r) t)) x := by
  rw [selfAdjointClip_eq_cfc_nested r x hx]
  exact congrArg (fun f : ℝ → ℝ => cfc f x) (funext (fun t => clip_scalar_identity r t))

end Microstates.TraceClip
