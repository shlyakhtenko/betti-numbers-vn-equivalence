import Microstates.BlockRate

namespace Microstates.OrbitCover
open MatrixTuple BlockRecovery OrbitRate OrbitAction BlockOrbit
open scoped Matrix.Norms.L2Operator
variable {n N M : ℕ}

def Near (f : Fin N ↪ Fin M) (d : ℝ) (x : Space n N) (a : Space n M) : Prop :=
  ∃ X, Extends f x X ∧ ∃ u : unitary (Mat M), dist X (act u a) < d

set_option maxHeartbeats 500000
theorem packing [NeZero M] [NeZero N] (f : Fin N ↪ Fin M)
    {C : ℝ} (hc : 1 ≤ C) (hm : (M : ℝ) ≤ C*N)
    {r d : ℝ} (hr : n*(4*C)*(2*d) < r)
    {S : Finset (Space n N)} (sep : Separated r S)
    {ι : Type} (T : Finset ι) (a : ι → Space n M)
    (lift : ∀ x ∈ S, ∃ i ∈ T, Near f d x (a i)) :
    (S.card : ℝ) ≤ T.card * (289:ℝ)^(M^2) := by
  classical
  choose b hb X h u hu using fun x : ↥S => lift x.val x.property
  obtain ⟨I,_,hI,cover⟩ := SmallUnitaryCover.coarse M
  choose c hcI hc' using fun x : ↥S => cover (u x)
  let L (x : ↥S) : ↥T × ↥I := (⟨b x,hb x⟩,⟨c x,hcI x⟩)
  have hinj : Function.Injective L := by
    intro x y he
    have e : b x = b y := congrArg (fun z : ↥T × ↥I => z.1.val) he
    have e' : c x = c y := congrArg (fun z : ↥T × ↥I => z.2.val) he
    have hs : ‖(u y).val-(u x).val‖ ≤ 1/4 := by
      have hb := norm_sub_le_norm_sub_add_norm_sub (u y).val (c y) (u x).val
      rw [norm_sub_rev (c y),← e'] at hb
      have hy := hc' y
      rw [← e'] at hy
      linarith [hc' x]
    let w := u y * star (u x)
    have heq : act w (act (u x) (a (b x))) = act (u y) (a (b y)) := by
      rw [show w = u y * star (u x) from rfl,← OrbitAction.mul,inverse,e]
    have hd' : dist (act w (X x)) (X y) < 2*d := by
      have ht' := dist_triangle (act w (X x)) (act w (act (u x) (a (b x)))) (X y)
      rw [iso,heq,dist_comm (act (u y) (a (b y)))] at ht'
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
  exact le_trans (by exact_mod_cast hcard : (S.card : ℝ) ≤ (T.card : ℝ)*I.card)
    (mul_le_mul_of_nonneg_left hI (by positivity))

end Microstates.OrbitCover
