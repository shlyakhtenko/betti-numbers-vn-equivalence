import Microstates.RotationDistance
import Microstates.DyadicMesh

namespace Microstates.MeshSample
open DyadicMesh InverseRotation RotationDistance
noncomputable section
variable {A : Type} [CStarAlgebra A] {t : ℝ}

def left (t : ℝ) (n : ℕ) (s : ℝ) := mesh t n ⌊s / (t / 2^n)⌋₊

theorem partition (ht : 0 < t) (n : ℕ) : Partition (mesh t n) (2^n) t := by
  refine ⟨zero t n,?_,(strict ht n).monotone⟩
  simp only [mesh,Nat.cast_pow,Nat.cast_ofNat]
  field_simp

theorem spec (ht : 0 < t) (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ left t n s ∧ left t n s ≤ s ∧ s < left t n s + t / 2^n := by
  have hp : 0 < t / 2^n := by positivity
  unfold left mesh
  refine ⟨by positivity,(le_div_iff₀ hp).mp (Nat.floor_le (by positivity)),?_⟩
  simpa only [add_mul,one_mul] using (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (s / (t / 2^n)))

theorem node (ht : 0 < t) (n k : ℕ) : left t n (mesh t n k) = mesh t n k := by
  unfold left mesh
  rw [mul_div_cancel_right₀ _ (by positivity : t / 2^n ≠ 0),Nat.floor_natCast]

theorem between (ht : 0 < t) {n m : ℕ} (h : n ≤ m) (k : ℕ) :
    left t n (mesh t (m+1) (2*k+1)) = left t n (mesh t m k) := by
  let j := ⌊mesh t (m+1) (2*k+1) / (t / 2^n)⌋₊
  have lift (a : ℕ) : ∃ b, mesh t n a = mesh t m b := by
    induction h with
    | refl => exact ⟨a,rfl⟩
    | @step l _ ih =>
      obtain ⟨b,e⟩ := ih
      exact ⟨2*b,e.trans (even t l b).symm⟩
  have e := (spec ht n ((partition ht (m+1)).nonneg (2*k+1))).2.1
  change mesh t n j ≤ _ at e
  obtain ⟨b,hb⟩ := lift j
  rw [hb,← even t m b] at e
  have le := (strict ht (m+1)).le_iff_le.mp e
  have e' : mesh t n j ≤ mesh t m k := hb.le.trans ((strict ht m).monotone (by omega))
  have lt := (strict ht (m+1)) (Nat.lt_succ_self (2*k))
  rw [even] at lt
  apply le_antisymm
  · apply (strict ht n).monotone
    exact (Nat.le_floor ((le_div_iff₀ (by positivity : 0 < t / 2^n)).mpr e'))
  · exact (strict ht n).monotone (Nat.floor_mono (div_le_div_of_nonneg_right lt.le (by positivity)))

theorem refine_once (ht : 0 < t) {n m : ℕ} (h : n ≤ m) (V X : ℝ → A) (l : ℕ) :
    RotationDistance.run (V ∘ left t n) X (mesh t (m+1)) (2*l) = RotationDistance.run (V ∘ left t n) X (mesh t m) l := by
  unfold RotationDistance.run step
  induction l with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,Finset.sum_range_succ,Finset.sum_range_succ,ih,
      Finset.sum_range_succ _ k,add_assoc]
    simp only [increment,Function.comp_apply,show 2*k+1+1 = 2*(k+1) by omega,even,between ht h,
      ← add_mul,← mul_add,star_star]
    rw [add_comm (_ - _) (_ - _),sub_add_sub_cancel]

theorem refine_grid (ht : 0 < t) {n m : ℕ} (h : n ≤ m) (V X : ℝ → A) :
    RotationDistance.run (V ∘ left t n) X (mesh t m) (2^m) = RotationDistance.run V X (mesh t n) (2^n) := by
  induction h with
  | refl => simp only [RotationDistance.run,step,Function.comp_apply,node ht]
  | step h ih => rw [pow_succ',refine_once ht h,ih]

end
end Microstates.MeshSample
