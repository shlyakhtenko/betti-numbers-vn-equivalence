import CStarAbsorption.PrefixResolvent
import CStarAbsorption.RealFiniteVector

/-! # Real finite-support witnesses for the prefix residual -/
namespace CStarAbsorption
open Complementation Filter

noncomputable def realVectorPart {G : Type*} (x : GroupHilbert G) : GroupHilbert G :=
  (1/2 : ℝ) • (x + star x)

theorem realVectorPart_real {G : Type*} (x : GroupHilbert G) (g : G) :
    (realVectorPart x g).im = 0 := by
  change (((1/2 : ℝ) • (x g + star (x g))) : ℂ).im = 0
  simp [Complex.real_smul]

theorem realVectorPart_norm_le {G : Type*} (x : GroupHilbert G) :
    ‖realVectorPart x‖ ≤ ‖x‖ := by
  rw [realVectorPart, norm_smul]
  have h := norm_add_le x (star x)
  rw [norm_star] at h
  norm_num
  linarith

theorem realVectorPart_residual {G : Type*}
    (R : GroupHilbert G →L[ℂ] GroupHilbert G) (x y : GroupHilbert G)
    (hR : ∀ z, R (star z) = star (R z)) (hy : star y = y) :
    R (realVectorPart x) - y = realVectorPart (R x-y) := by
  simp only [realVectorPart, ContinuousLinearMap.map_smul_of_tower, map_add, hR, star_sub, hy]
  module

theorem leftRegularOperator_star_vector {G : Type*} [Group G] (g : G) (x : GroupHilbert G) :
    leftRegularOperator g (star x) = star (leftRegularOperator g x) := by
  apply lp.ext
  rfl

theorem fullPrefixSum_star_vector {ι : Type*} (a b : ι) (M n : ℕ)
    (x : GroupHilbert (FreeGroup ι)) :
    fullPrefixSum a b M n (star x) = star (fullPrefixSum a b M n x) := by
  rw [fullPrefixSum_eq_differences]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.sub_apply, star_sum, star_sub,
    leftRegularOperator_star_vector]

theorem groupDelta_star {G : Type*} (g : G) : star (groupDelta g) = groupDelta g := by
  classical
  rw [groupDelta_eq_single]
  apply lp.ext
  funext h
  by_cases hh : h = g <;> simp [lp.star_apply, lp.single_apply, hh]

theorem fullPrefix_exists_real_finite_witness {ι : Type*} [DecidableEq ι]
    (a b : ι) (hab : a ≠ b) (M : ℕ → ℕ) (hM : ∀ n, 1 < M n)
    (hlim : Tendsto M atTop atTop) (η : ℝ) (hη : 0 < η) :
    ∃ n : ℕ, ∃ f : FreeGroup ι →₀ ℝ, ‖realFiniteVector (FreeGroup ι) f‖ < η ∧
      ‖fullPrefixSum a b (M n) n (realFiniteVector (FreeGroup ι) f) -
        groupDelta (1 : FreeGroup ι)‖ < η := by
  obtain ⟨n, hn, hr⟩ := fullPrefix_exists_small_resolventVector a b hab M hM hlim
    (η/2) (by positivity)
  let x := resolventVector (fullPrefixSum a b (M n) n)
  have hx : ‖realVectorPart x‖ < η/2 := (realVectorPart_norm_le x).trans_lt hn
  have hy : ‖fullPrefixSum a b (M n) n (realVectorPart x) - groupDelta (1 : FreeGroup ι)‖ < η/2 := by
    rw [realVectorPart_residual _ x _ (fullPrefixSum_star_vector a b (M n) n)
      (groupDelta_star _)]
    exact (realVectorPart_norm_le _).trans_lt hr
  obtain ⟨f, hf, hfR⟩ := exists_realFiniteVector_small_residual (FreeGroup ι)
    (fullPrefixSum a b (M n) n) (realVectorPart x) (groupDelta (1 : FreeGroup ι))
    (realVectorPart_real x) η hη hx hy
  exact ⟨n, f, hf, hfR⟩

theorem finiteCoboundaryCocycle_prefix {ι : Type*} (a b : ι) (hab : a ≠ b)
    (M n : ℕ) (f : FreeGroup ι →₀ ℝ) :
    realFiniteVector (FreeGroup ι) (finiteCoboundaryCocycle a f (specialPrefix a b M (n+1))) =
      fullPrefixSum a b M n (realFiniteVector (FreeGroup ι) f) := by
  classical
  have h := freeCocycle_longWord (finiteRegularAction (FreeGroup ι))
    (fun j => if j = a then f - finiteRegularAction (FreeGroup ι) (FreeGroup.of a) f else 0)
    (FreeGroup.of a) (FreeGroup.of b) f
    (by simp [freeCocycle_of]) (by simp [freeCocycle_of, hab.symm])
    (specialBlockLength M) (n+1)
  change realFiniteVector (FreeGroup ι) (freeCocycle _ _ _) = _
  unfold specialPrefix
  rw [h, map_sum, fullPrefixSum_eq_differences, ContinuousLinearMap.sum_apply]
  simp only [map_sub, realFiniteVector_regular, ContinuousLinearMap.sub_apply]
  simpa only [specialPrefix, specialHalfPrefix] using
    (Fin.sum_univ_eq_sum_range (fun j =>
      leftRegularOperator (specialPrefix a b M j) (realFiniteVector (FreeGroup ι) f) -
      leftRegularOperator (specialHalfPrefix a b M j) (realFiniteVector (FreeGroup ι) f)) (n+1)).symm


noncomputable def realFiniteCoboundaryCocycle {ι : Type*} (a : ι) (f : FreeGroup ι →₀ ℝ)
    (g : FreeGroup ι) : GroupHilbert (FreeGroup ι) :=
  realFiniteVector (FreeGroup ι) (finiteCoboundaryCocycle a f g)

theorem realFiniteCoboundaryCocycle_mul {ι : Type*} (a : ι) (f : FreeGroup ι →₀ ℝ)
    (g h : FreeGroup ι) :
    realFiniteCoboundaryCocycle a f (g*h) = realFiniteCoboundaryCocycle a f g +
      leftRegularOperator g (realFiniteCoboundaryCocycle a f h) := by
  classical
  unfold realFiniteCoboundaryCocycle finiteCoboundaryCocycle
  rw [finiteSupportFreeCocycle_mul, map_add, realFiniteVector_regular]
  rfl

theorem realFiniteCoboundaryCocycle_self {ι : Type*} (a : ι) (f : FreeGroup ι →₀ ℝ) :
    realFiniteCoboundaryCocycle a f (FreeGroup.of a) = realFiniteVector (FreeGroup ι) f -
      leftRegularOperator (FreeGroup.of a) (realFiniteVector (FreeGroup ι) f) := by
  rw [realFiniteCoboundaryCocycle, finiteCoboundaryCocycle_self, map_sub, realFiniteVector_regular]
  rfl

theorem realFiniteCoboundaryCocycle_other {ι : Type*} (a b : ι) (hab : a ≠ b)
    (f : FreeGroup ι →₀ ℝ) : realFiniteCoboundaryCocycle a f (FreeGroup.of b) = 0 := by
  rw [realFiniteCoboundaryCocycle, finiteCoboundaryCocycle_other a b f hab.symm, map_zero]

/-- The small real finitely supported cocycle conclusion, for any two distinct free generators. -/
theorem exists_small_real_finite_cocycle {ι : Type*} [DecidableEq ι]
    (a b : ι) (hab : a ≠ b) (η : ℝ) (hη : 0 < η) :
    ∃ f : FreeGroup ι →₀ ℝ, ∃ w : FreeGroup ι, w ≠ 1 ∧
      ‖realFiniteVector (FreeGroup ι) f‖ < η ∧
      ‖realFiniteCoboundaryCocycle a f w - groupDelta (1 : FreeGroup ι)‖ < η := by
  obtain ⟨n, f, hf, hR⟩ := fullPrefix_exists_real_finite_witness a b hab
    (fun n => n+2) (fun n => by dsimp only; omega) (tendsto_add_atTop_nat 2) η hη
  refine ⟨f, specialPrefix a b (n+2) (n+1),
    specialPrefix_ne_one a b (n+2) (n+1) (by omega) (by omega), hf, ?_⟩
  simpa only [realFiniteCoboundaryCocycle, finiteCoboundaryCocycle_prefix a b hab] using hR

/-- Lemma 3.2 with the two free generators explicitly indexed by Bool. -/
theorem small_cocycle_lemma (η : ℝ) (hη : 0 < η) :
    ∃ f : FreeGroup Bool →₀ ℝ,
      ∃ c : FreeGroup Bool → GroupHilbert (FreeGroup Bool), ∃ w : FreeGroup Bool,
        w ≠ 1 ∧
        (∀ g h, c (g*h) = c g + leftRegularOperator g (c h)) ∧
        c (FreeGroup.of false) = realFiniteVector (FreeGroup Bool) f -
          leftRegularOperator (FreeGroup.of false) (realFiniteVector (FreeGroup Bool) f) ∧
        c (FreeGroup.of true) = 0 ∧
        ‖realFiniteVector (FreeGroup Bool) f‖ < η ∧
        ‖c w - groupDelta (1 : FreeGroup Bool)‖ < η := by
  obtain ⟨f, w, hw, hf, hc⟩ := exists_small_real_finite_cocycle false true (by decide) η hη
  exact ⟨f, realFiniteCoboundaryCocycle false f, w, hw,
    realFiniteCoboundaryCocycle_mul false f, realFiniteCoboundaryCocycle_self false f,
    realFiniteCoboundaryCocycle_other false true (by decide) f, hf, hc⟩

end CStarAbsorption
