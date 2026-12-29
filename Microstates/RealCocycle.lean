import Mathlib.Tactic.FinCases
import Microstates.StageFinite
import Microstates.LocalGram

namespace Microstates.RealCocycle
open Complementation FreeComplements Filter LocalWords StageModel SemidirectProduct
open scoped Classical Topology
noncomputable section
variable {D : Type*} [Group D]

def part (v : GroupHilbert D) : GroupHilbert D :=
  ⟨fun g => ((v g).re : ℂ), (lp.memℓp v).mono' fun g => by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact Complex.abs_re_le_norm _⟩

omit [Group D] in
theorem contract (v : GroupHilbert D) : ‖part v‖ ≤ ‖v‖ := by
  apply lp.norm_mono (by norm_num)
  intro g
  change ‖((v g).re : ℂ)‖ ≤ _
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact Complex.abs_re_le_norm _

theorem error (v : GroupHilbert D) :
    ‖part v - groupDelta 1‖ ≤ ‖v - groupDelta 1‖ := by
  have e : part (v - groupDelta 1) = part v - groupDelta 1 := by
    apply lp.ext
    funext g
    change (((v g - groupDelta 1 g).re : ℂ)) = ((v g).re : ℂ) - groupDelta 1 g
    by_cases h : g = 1
    · subst g; simp [groupDelta_eq_single]
    · simp [groupDelta_eq_single,h]
  rw [← e]
  exact contract _

theorem cocycle {c : D → GroupHilbert D} (hc : IsRegularCocycle c) :
    IsRegularCocycle (fun g => part (c g)) := by
  intro g h
  dsimp only
  rw [hc g h]
  apply lp.ext
  funext k
  change (((c g k + c h (g⁻¹*k)).re : ℂ)) = ((c g k).re : ℂ) + ((c h (g⁻¹*k)).re : ℂ)
  simp

def finite (v : GroupHilbert D) := (Function.support ⇑v).Finite

omit [Group D] in
theorem part_finite {v : GroupHilbert D} (h : finite v) : finite (part v) := by
  refine Set.Finite.subset h ?_
  intro g hg
  change ((v g).re : ℂ) ≠ 0 at hg
  exact fun e => hg (by simp [e])

theorem shift (g : D) {v : GroupHilbert D} (h : finite v) : finite (leftRegular g v) := by
  refine (Set.Finite.image (fun k => g*k) h).subset ?_
  intro k hk
  exact ⟨g⁻¹*k,hk,mul_inv_cancel_left _ _⟩

omit [Group D] in
theorem add {v w : GroupHilbert D} (hv : finite v) (hw : finite w) : finite (v+w) := by
  refine (Set.Finite.union hv hw).subset ?_
  intro k hk
  by_contra h
  have e : v k = 0 ∧ w k = 0 := by simpa [Function.mem_support] using h
  exact hk (show v k + w k = 0 by simp [e])

omit [Group D] in
theorem truncate (v : GroupHilbert D) (S : Set (GroupHilbert D)) (hs : IsOpen S)
    (hv : v ∈ S) : ∃ w ∈ S, finite w := by
  have ht := lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤) v
  obtain ⟨s,h⟩ := (ht.eventually (hs.mem_nhds hv)).exists
  refine ⟨_,h,Set.Finite.subset s.finite_toSet ?_⟩
  intro k hk
  by_contra hn
  exact hk (by
    simp only [lp.coeFn_sum,Finset.sum_apply]
    exact Finset.sum_eq_zero fun i hi => by
      have hne : k ≠ i := fun he => hn (he.symm ▸ hi)
      simp [hne])

omit [Group D] in
theorem zero : finite (0 : GroupHilbert D) := by
  apply Set.Finite.subset Set.finite_empty
  exact fun g hg => (hg rfl).elim

omit [Group D] in
theorem scale (z : ℂ) {v : GroupHilbert D} (h : finite v) : finite (z • v) := by
  refine Set.Finite.subset h ?_
  intro g hg
  exact fun e => hg (show z * v g = 0 by rw [e,mul_zero])

theorem average_finite {v : GroupHilbert G} (h : finite v) : finite (average v) :=
  scale _ (add h (shift _ h))

theorem average_bound (v : GroupHilbert G) : ‖average v‖ ≤ ‖v‖ := by
  rw [average,norm_smul,norm_inv,Complex.norm_ofNat]
  have h := norm_add_le v (leftRegular (inr σ : G) v)
  rw [LinearIsometryEquiv.norm_map] at h
  linarith

theorem all_finite {c : G → GroupHilbert G} (hc : IsRegularCocycle c)
    (hk : ∀ k : K, c (inr k) = 0) (hx : finite (c x)) (hy : finite (c y))
    (hz : c (letter family 2) = 0) (g : G) : finite (c g) := by
  let S : Subgroup G := {
    carrier := {u | finite (c u)}
    one_mem' := by change finite (c 1); rw [regularCocycle_one hc]; exact zero
    mul_mem' := by
      intro a b ha hb
      change finite (c (a*b))
      rw [hc]
      exact add ha (shift a hb)
    inv_mem' := by
      intro a ha
      change finite (c a⁻¹)
      rw [regularCocycle_inv hc,← neg_one_smul ℂ]
      exact scale _ (shift _ ha) }
  have e : S = ⊤ := by
    apply StageFinite.generated family
    · intro k
      change finite (c (inr k))
      rw [hk]
      exact zero
    · intro i
      change finite (c (letter family i))
      fin_cases i
      · exact hx
      · exact hy
      · change finite (c (letter family 2)); rw [hz]; exact zero
  exact show g ∈ S from e.symm ▸ Subgroup.mem_top g

end
end Microstates.RealCocycle
