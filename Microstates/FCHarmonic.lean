import Microstates.Betti
import Microstates.FreeICC

namespace Microstates.FCHarmonic
open Complementation FreeComplements FreeICC RelatorSpace Coboundary Dimension
open scoped InnerProductSpace
noncomputable section
variable {G I : Type*} [Group G]

def finiteClasses (G : Type*) [Group G] := {k : G | (conjugates k).Finite}

theorem fixed_zero (hi : (finiteClasses G).Infinite) (x : GroupHilbert G)
    (hf : ∀ k ∈ finiteClasses G, leftRegular k x = x) : x = 0 := by
  letI := hi.to_subtype
  apply lp.ext
  funext g
  have hinj : Function.Injective (fun k : finiteClasses G => (k : G)*g) :=
    fun _ _ h => Subtype.ext (mul_right_cancel h)
  have hs : Summable (fun _ : finiteClasses G => ‖x g‖^2) := by
    refine ((Regular.square_sum x).summable.comp_injective hinj).congr fun k => ?_
    have h := congrArg (fun v : GroupHilbert G => v ((k : G)*g)) (hf k k.property)
    simp only [leftRegular_apply, inv_mul_cancel_left] at h
    simp only [Function.comp_apply,h]
  have h := (summable_const_iff _).mp hs
  simpa using h

theorem identity {c : G → GroupHilbert G} (hc : IsRegularCocycle c)
    (g : G) {k : G} (hk : (conjugates k).Finite) :
    leftRegular g (∑ a ∈ hk.toFinset, c a) - (∑ a ∈ hk.toFinset, c a) =
      ∑ a ∈ hk.toFinset, (leftRegular a (c g) - c g) := by
  classical
  have h (u a : G) (ha : a ∈ hk.toFinset) : u*a*u⁻¹ ∈ hk.toFinset := by
    obtain ⟨v,rfl⟩ := hk.mem_toFinset.mp ha
    exact hk.mem_toFinset.mpr ⟨u*v,by group⟩
  have he : ∑ a ∈ hk.toFinset, c (g*a) = ∑ a ∈ hk.toFinset, c (a*g) := by
    refine Finset.sum_bij (fun a _ => g*a*g⁻¹) (fun a ha => h g a ha)
      (fun _ _ _ _ e => mul_left_cancel (mul_right_cancel e)) ?_ ?_
    · intro b hb
      exact ⟨_, h g⁻¹ b hb,by group⟩
    intro a _
    rw [inv_mul_cancel_right]
  simp_rw [hc _ _] at he
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at he
  rw [map_sum,Finset.sum_sub_distrib]
  exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm,he,add_comm])

variable [Fintype I]
local notation "W" => PiLp 2 (fun _ : I => GroupHilbert G)

def shift (k : G) (x : W) : W := WithLp.toLp 2 (fun i => leftRegular k (x i))

theorem fixed (q : FreeGroup I →* G) (hq : Function.Surjective q)
    {x : W} (hx : x ∈ harmonic q) (k : G) (hk : (conjugates k).Finite) :
    shift k x = x := by
  obtain ⟨c,⟨hc,hv⟩,_⟩ := (mem_iff q _ hq
    (Subgroup.normalClosure_eq_self q.ker).symm x).mp hx.1
  let b := ∑ a ∈ hk.toFinset, c a
  have he : boundary q b = ∑ a ∈ hk.toFinset, (shift a x - x) := by
    apply PiLp.ext
    intro i
    let p : W →L[ℂ] GroupHilbert G := PiLp.proj 2 (fun _ : I => GroupHilbert G) i
    change boundary q b i = p _
    rw [boundary_apply,show b = ∑ a ∈ hk.toFinset, c a from rfl,identity hc _ hk,map_sum p]
    exact Finset.sum_congr rfl fun a _ => by rw [hv i]; rfl
  have ho : ⟪boundary q b,x⟫_ℂ = 0 :=
    hx.2 _ (Submodule.le_topologicalClosure _ (show boundary q b ∈ (boundary q).range from ⟨b,rfl⟩))
  rw [he,sum_inner] at ho
  have hs : ∑ a ∈ hk.toFinset, ‖shift a x - x‖^2 = 0 := by
    have ha (a : G) : ‖shift a x - x‖^2 = -2 * (⟪shift a x - x,x⟫_ℂ).re := by
      have hn : ‖shift a x‖^2 = ‖x‖^2 := by
        rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
        exact Finset.sum_congr rfl fun i _ => by
          change ‖leftRegular a (x i)‖^2 = _
          rw [LinearIsometryEquiv.norm_map]
      rw [norm_sub_sq (𝕜 := ℂ),hn,inner_sub_left,Complex.sub_re]
      change ‖x‖ ^ 2 - 2 * (⟪shift a x,x⟫_ℂ).re + ‖x‖ ^ 2 =
        -2 * ((⟪shift a x,x⟫_ℂ).re - (⟪x,x⟫_ℂ).re)
      rw [show (⟪x,x⟫_ℂ).re = ‖x‖^2 from inner_self_eq_norm_sq (𝕜 := ℂ) x]
      ring
    simp_rw [ha]
    rw [← Finset.mul_sum,← Complex.re_sum,ho,Complex.zero_re,mul_zero]
  have hmem : k ∈ hk.toFinset := hk.mem_toFinset.mpr ⟨1,by simp⟩
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hs k hmem)))

theorem vanishing [Group.FG G] (hi : (finiteClasses G).Infinite) : Betti.betaOne G = 0 := by
  obtain ⟨J,hJ,q,hq⟩ := (Group.fg_iff_exists_freeGroup_hom_surjective_finite).mp
    (inferInstance : Group.FG G)
  letI := Fintype.ofFinite J
  have he : harmonic q = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    change x = 0
    apply PiLp.ext
    intro i
    exact fixed_zero hi (x i) (fun k hk => congrArg (fun z => z.ofLp i) (fixed q hq hx k hk))
  letI := Dimension.harmonic_hasProjection q
  have h := Submodule.starProjection_inj.mpr he
  rw [Betti.betaOne_eq q hq,firstBetti,h,Submodule.starProjection_bot,MatrixTrace.tr_zero]

end
end Microstates.FCHarmonic
