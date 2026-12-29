import Microstates.BlockRecovery
import Microstates.SmallUnitaryCover
import Microstates.OrbitNet

namespace Microstates.BlockOrbit
open MatrixTuple BlockRecovery OrbitRate OrbitAction
open scoped Matrix.Norms.L2Operator
variable {n N M : ℕ}

theorem relative (u v : unitary (Mat M)) (h : ‖v.val-u.val‖ ≤ 1/4) :
    ‖(v * star u).val - 1‖ ≤ 1/4 := by
  rw [Submonoid.coe_mul,← show u.val*(star u).val = 1 from u.property.2,← sub_mul,
    CStarRing.norm_mul_coe_unitary]
  exact h

theorem separated {r : ℝ} {S : Finset (Space n N)} (sep : Separated r S)
    (x y : ↥S) (hn : x.val ≠ y.val) (z : unitary (Mat N)) :
    r ≤ dist x.val (act z y.val) := by
  apply sep x.val x.property y.val y.property hn x.val (act z y.val)
  · exact ⟨1,fun i => by simp⟩
  · refine ⟨z,?_⟩
    intro i
    exact OrbitAction.action z y.val i

set_option maxHeartbeats 500000
theorem compare [NeZero M] [NeZero N] (f : Fin N ↪ Fin M)
    {C : ℝ} (hc : 1 ≤ C) (hm : (M : ℝ) ≤ C*N)
    {r d : ℝ} (hd : 0 < d) (hr : n*(4*C)*(2*d) < r)
    {S : Finset (Space n N)} (sep : Separated r S)
    (E : Set (Space n M)) (lift : ∀ x ∈ S, ∃ X ∈ E, Extends f x X) :
    ∃ T : Finset (Space n M), (T : Set _) ⊆ E ∧ Separated d T ∧
      (S.card : ℝ) ≤ T.card * (289:ℝ)^(M^2) := by
  classical
  choose X hX h using fun x : ↥S => lift x.val x.property
  let F := Finset.univ.image X
  obtain ⟨T,hT,ht,hh⟩ := OrbitNet.maximal F hd
  choose a ha u hu using fun x : ↥S => hh (X x) (Finset.mem_image_of_mem _ (Finset.mem_univ x))
  obtain ⟨I,_,hI,cover⟩ := SmallUnitaryCover.coarse M
  choose c hcI hc' using fun x : ↥S => cover (u x)
  let L (x : ↥S) : ↥T × ↥I := (⟨a x,ha x⟩,⟨c x,hcI x⟩)
  have hinj : Function.Injective L := by
    intro x y he
    have e : a x = a y := congrArg (fun z : ↥T × ↥I => z.1.val) he
    have e' : c x = c y := congrArg (fun z : ↥T × ↥I => z.2.val) he
    have hs : ‖(u y).val-(u x).val‖ ≤ 1/4 := by
      have hb := norm_sub_le_norm_sub_add_norm_sub (u y).val (c y) (u x).val
      rw [norm_sub_rev (c y),← e'] at hb
      have hy := hc' y
      rw [← e'] at hy
      linarith [hc' x]
    let w := u y * star (u x)
    have heq : act w (act (u x) (a x)) = act (u y) (a y) := by
      rw [show w = u y * star (u x) from rfl,← OrbitAction.mul,inverse,e]
    have hd' : dist (act w (X x)) (X y) < 2*d := by
      have ht' := dist_triangle (act w (X x)) (act w (act (u x) (a x))) (X y)
      rw [iso,heq,dist_comm (act (u y) (a y))] at ht'
      linarith [hu x,hu y]
    obtain ⟨z,hz⟩ := recover f hc hm (h x) (h y) w (relative _ _ hs)
    apply Subtype.ext
    by_contra hn
    have h₁ := separated sep x y hn z
    have hp := mul_le_mul_of_nonneg_left hd'.le (show 0 ≤ (n:ℝ)*(4*C) by
      have : 0 ≤ C := by linarith
      positivity)
    exact hr.not_ge (h₁.trans (hz.trans hp))
  have hcard := Fintype.card_le_of_injective L hinj
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe] at hcard
  refine ⟨T,?_,ht,le_trans (by exact_mod_cast hcard : (S.card : ℝ) ≤ (T.card : ℝ)*I.card)
    (mul_le_mul_of_nonneg_left hI (by positivity))⟩
  intro b hb
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp (hT hb)
  exact hX x

end Microstates.BlockOrbit
