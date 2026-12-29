import Microstates.MatrixSize
import Mathlib.Analysis.SpecificLimits.Normed

namespace Microstates.OrbitCayley
open MatrixTuple MatrixSize
open scoped Matrix Matrix.Norms.L2Operator
noncomputable section
variable {N : ℕ}

theorem solve {A : Mat N} (ha : star A = -A) (hn : ‖A‖ < 1) :
    ∃ U : unitary (Mat N), (U : Mat N) * (1-A) = 1+A := by
  have h := isUnit_one_sub_of_norm_lt_one hn
  have hs : star (1-A) = 1+A := by rw [star_sub,star_one,ha,sub_neg_eq_add]
  have hi : IsUnit (1+A) := hs ▸ h.star
  let u := (1+A) * (↑h.unit⁻¹ : Mat N)
  have he : u * (1-A) = 1+A := by
    unfold u
    rw [mul_assoc,h.val_inv_mul,mul_one]
  refine ⟨⟨u,(hi.mul (h.unit⁻¹).isUnit).mem_unitary_of_star_mul_self ?_⟩,he⟩
  apply h.mul_left_inj.mp
  apply h.star.mul_right_inj.mp
  rw [mul_assoc (star u),he,one_mul,← mul_assoc,← star_mul,he,hs,star_add,star_one,ha]
  noncomm_ring

def skew (x : Space 1 N) := (Complex.I / 512) • matrix x 0

theorem skew_norm {x : Space 1 N} (h : ‖matrix x 0‖ ≤ 16) : ‖skew x‖ ≤ 1/32 := by
  rw [skew,norm_smul,norm_div,Complex.norm_I]
  norm_num
  linarith

theorem exists_map : ∃ U : Space 1 N → unitary (Mat N),
    ∀ x, ‖matrix x 0‖ ≤ 16 → (U x : Mat N) * (1-skew x) = 1+skew x := by
  classical
  refine Classical.axiomOfChoice (β := fun _ : Space 1 N => unitary (Mat N))
    (r := fun x u => ‖matrix x 0‖ ≤ 16 → (u : Mat N) * (1-skew x) = 1+skew x) ?_
  intro x
  by_cases h : ‖matrix x 0‖ ≤ 16
  · have ha : star (skew x) = -skew x := by
      rw [skew,star_smul,show star (matrix x 0) = matrix x 0 from (hermitian x 0).eq]
      simp [neg_div]
    obtain ⟨u,hu⟩ := solve ha (lt_of_le_of_lt (skew_norm h) (by norm_num))
    exact ⟨u,fun _ => hu⟩
  exact ⟨1,fun hx => (h hx).elim⟩

def U : Space 1 N → unitary (Mat N) := Classical.choose exists_map

theorem equation {x : Space 1 N} (hx : ‖matrix x 0‖ ≤ 16) :
    (U x : Mat N) * (1-skew x) = 1+skew x :=
  Classical.choose_spec exists_map x hx

theorem near {x : Space 1 N} (hx : ‖matrix x 0‖ ≤ 16) :
    ‖(U x : Mat N) - 1‖ ≤ 1/16 := by
  have he := equation hx
  rw [mul_sub,mul_one] at he
  have hh : (U x : Mat N) - 1 = (U x : Mat N) * skew x + skew x := by
    rw [sub_eq_iff_eq_add]
    exact (sub_eq_iff_eq_add.mp he).trans (by abel)
  rw [hh]
  have h := norm_add_le ((U x : Mat N) * skew x) (skew x)
  rw [CStarRing.norm_coe_unitary_mul] at h
  linarith [skew_norm hx]


theorem twice (A : Mat N) : size (A+A) = 2 * size A := by
  rw [← two_smul ℂ A,MatrixSize.smul]
  norm_num

set_option maxHeartbeats 1000000 in
theorem inverse_bound {x y : Space 1 N}
    (hx : ‖matrix x 0‖ ≤ 16) (hy : ‖matrix y 0‖ ≤ 16) :
    dist x y ≤ 512 * size ((U x : Mat N) - (U y : Mat N)) := by
  let P := (U x : Mat N)
  let Q := (U y : Mat N)
  let A := skew x
  let B := skew y
  have ex : P*(1-A) = 1+A := equation hx
  have ey : Q*(1-B) = 1+B := equation hy
  have he : (A-B)+(A-B) = ((P-Q) - (P-Q)*B) - (P-1)*(A-B) := by
    calc
      _ = ((P-Q) - (P-Q)*B) - (P-1)*(A-B) -
          (P*(1-A)-(1+A)) + (Q*(1-B)-(1+B)) := by noncomm_ring
      _ = _ := by rw [ex,ey,sub_self,sub_self,sub_zero,add_zero]
  have hh := MatrixSize.sub ((P-Q) - (P-Q)*B) ((P-1)*(A-B))
  rw [← he,twice] at hh
  have hl := (MatrixSize.left (P-1) (A-B)).trans
    (mul_le_mul_of_nonneg_right (near hx) (nonneg _))
  have hr := (MatrixSize.right (P-Q) B).trans
    (mul_le_mul_of_nonneg_right (skew_norm hy) (nonneg _))
  have hd : size (A-B) ≤ size (P-Q) := by
    linarith only [hh,hl,hr,MatrixSize.sub (P-Q) ((P-Q)*B),nonneg (P-Q)]
  change size (skew x-skew y) ≤ size ((U x : Mat N) - (U y : Mat N)) at hd
  rw [skew,skew,← smul_sub,MatrixSize.smul,MatrixSize.distance,norm_div,Complex.norm_I] at hd
  norm_num at hd
  linarith

end
end Microstates.OrbitCayley
