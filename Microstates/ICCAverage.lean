import Microstates.StageFactor
import Microstates.Reducing

/-! Simultaneous averaging over conjugations in an ICC group, in dual form. -/
namespace Microstates.ICCAverage
open Complementation WithLp FreeICC
open scoped InnerProductSpace Classical
set_option synthInstance.maxHeartbeats 200000
variable {G F : Type*} [Group G]
local notation "V" => PiLp 2 (fun _ : F => GroupHilbert G)

noncomputable def act (g : G) (x : V) : V :=
  toLp 2 fun i => leftRegular g (rightRegular g (x i))

theorem mul (g h : G) (x : V) : act (g*h) x = act g (act h x) := by
  apply PiLp.ext
  intro i
  simp only [act, ofLp_toLp, leftRegular_mul, rightRegular_mul, regular_commute h g]

theorem one (x : V) : act (1 : G) x = x := by
  apply PiLp.ext
  intro i
  simp only [act, ofLp_toLp, leftRegular_one, rightRegular_one]

variable [Fintype F]
theorem adj (g : G) (x y : V) : inner ℂ (act g x) y = inner ℂ x (act g⁻¹ y) := by
  have he (w : V) : inner ℂ (act g x) (act g w) = inner ℂ x w := by
    simp only [PiLp.inner_apply, act, LinearIsometryEquiv.inner_map_map]
  simpa only [← mul, mul_inv_cancel, one] using he (act g⁻¹ y)

noncomputable def perp (z : V) := (Submodule.span ℂ (Set.range fun g : G => act g z))ᗮ

theorem mem (z w : V) : w ∈ perp z ↔ ∀ g : G, inner ℂ w (act g z) = 0 := by
  rw [perp, Submodule.mem_orthogonal']
  constructor
  · exact fun h g => h _ (Submodule.subset_span (Set.mem_range_self g))
  intro h x hx
  have incl : Submodule.span ℂ (Set.range fun g : G => act g z) ≤
      (innerSL ℂ w).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    exact h g
  exact incl hx

theorem invariant (z : V) (g : G) (w : V) (hw : w ∈ perp z) : act g w ∈ perp z := by
  rw [mem] at *
  intro h
  rw [adj, ← mul, hw]

set_option maxHeartbeats 800000 in
theorem average (icc : ∀ g : G, g ≠ 1 → (conjugates g).Infinite)
    (z w : V) (h : ∀ g : G, inner ℂ w (act g z) = 0) :
    ∑ i, star (w i 1) * z i 1 = 0 := by
  let c : V := toLp 2 fun i => z i 1 • groupDelta (1 : G)
  let K := perp z
  letI : K.HasOrthogonalProjection := by unfold K perp; infer_instance
  let v := K.starProjection c
  have hv : v ∈ K := K.starProjection_apply_mem _
  have fixv (g : G) : act g v = v := by
    have hc : act g c = c := by
      apply PiLp.ext
      intro i
      simp [act,c,rightRegular_delta,leftRegular_delta]
    have he : K.starProjection (act g c) = act g v := by
      apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (invariant z g v hv)
      intro y hy
      have sub : act g c - act g v = act g (c-v) := by
        apply PiLp.ext
        intro i
        simp [act]
      rw [sub, adj]
      exact Submodule.starProjection_inner_eq_zero c _ (invariant z g⁻¹ y hy)
    rw [hc] at he
    exact he.symm
  have scalar (i : F) : v i = v i 1 • groupDelta (1 : G) := by
    have hi (g : G) : rightRegular g⁻¹ (v i) = leftRegular g (v i) := by
      have e := congrArg (fun x : V => rightRegular g⁻¹ (x i)) (fixv g)
      simpa only [act, ofLp_toLp, ← regular_commute, ← rightRegular_mul,
        inv_mul_cancel, rightRegular_one] using e.symm
    apply lp.ext
    funext k
    by_cases hk : k = 1
    · simp [hk,groupDelta_eq_single]
    · simp [StageFactor.concentrated _ hi k (icc k hk),groupDelta_eq_single,hk]
  have he : inner ℂ v c = inner ℂ v z := by
    rw [PiLp.inner_apply,PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [scalar i,inner_smul_left,inner_smul_left,groupDelta_inner,groupDelta_inner]
    simp [c,groupDelta_eq_single]
  have hz := (mem z v).mp hv 1
  rw [one, ← he] at hz
  have hv0 := Submodule.starProjection_inner_eq_zero c _ hv
  change inner ℂ (c-v) v = 0 at hv0
  rw [inner_sub_left, inner_eq_zero_symm.mp hz, zero_sub, neg_eq_zero,
    inner_self_eq_zero] at hv0
  have hw := Submodule.starProjection_inner_eq_zero c w ((mem z w).mpr h)
  change inner ℂ (c-v) w = 0 at hw
  rw [hv0, sub_zero, inner_eq_zero_symm, PiLp.inner_apply] at hw
  simpa only [c, ofLp_toLp, inner_smul_right, ← inner_conj_symm (𝕜 := ℂ) _ (groupDelta _),
    groupDelta_inner, mul_comm, Complex.star_def] using hw

end Microstates.ICCAverage
