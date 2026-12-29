import Microstates.Regular

/-! Lemma 5.4. Work with the image of the finite subgroup in the limit.
The stage itself need not embed. -/
namespace Microstates.StageCocycle
open Complementation FreeComplements
noncomputable section
variable {G I : Type*} [Group G] (A : Subgroup G) [Fintype A]
  {c b : G → GroupHilbert G}

def primitive (u : G → GroupHilbert G) :=
  -((Fintype.card A : ℂ)⁻¹ • ∑ a : A, u a)

theorem inner (hc : IsRegularCocycle c) (a : A) :
    c a = leftRegular (a : G) (primitive A c) - primitive A c := by
  have hn : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hs : ∑ h : A, c ↑(a * h) = ∑ h : A, c h :=
    Fintype.sum_bijective (a * ·) (Group.mulLeft_bijective a) _ _ (fun _ => rfl)
  simp_rw [Subgroup.coe_mul,hc (a : G)] at hs
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℂ, ← map_sum] at hs
  rw [primitive,map_neg,map_smul,neg_sub_neg,← smul_sub,
    sub_eq_iff_eq_add.mpr hs.symm, inv_smul_smul₀ hn]

def residual (u : G → GroupHilbert G) (g : G) :=
  u g - (leftRegular g (primitive A u) - primitive A u)

theorem regular (hc : IsRegularCocycle c) : IsRegularCocycle (residual A c) := by
  intro g h
  simp only [residual,hc g h,leftRegular_mul,map_sub]
  abel

theorem vanishes (hc : IsRegularCocycle c) (a : G) (ha : a ∈ A) :
    residual A c a = 0 := sub_eq_zero.mpr (inner A hc ⟨a,ha⟩)

theorem fixed (hc : IsRegularCocycle c) {d g : G} (hd : d ∈ A) (h : Commute d g) :
    leftRegular d (residual A c g) = residual A c g := by
  have e := congrArg (residual A c) h.eq
  rw [regular A hc,regular A hc,vanishes A hc d hd,zero_add,map_zero,add_zero] at e
  exact e

theorem determine (hc : IsRegularCocycle c) (hb : IsRegularCocycle b)
    (hp : primitive A c = primitive A b) (x : I → G)
    (hx : ∀ i, residual A c (x i) = residual A b (x i)) :
    Set.EqOn c b (Subgroup.closure ((A : Set G) ∪ Set.range x) : Set G) := by
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with hy | ⟨i,rfl⟩
    · exact (inner A hc ⟨y,hy⟩).trans (by rw [hp]; exact (inner A hb ⟨y,hy⟩).symm)
    · have h := hx i
      rw [residual,residual,hp] at h
      exact sub_left_inj.mp h
  | one => rw [regularCocycle_one hc,regularCocycle_one hb]
  | mul x y _ _ ih ik => rw [hc,hb,ih,ik]
  | inv x _ ih => rw [regularCocycle_inv hc,regularCocycle_inv hb,ih]

end
end Microstates.StageCocycle
