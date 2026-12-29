import Microstates.HaarLog
import Microstates.CopyDensity
import Microstates.MomentClosure
import Microstates.CharacterBlocks
import Mathlib.Data.ZMod.Basic

namespace Microstates.CyclicRoot
open CStarAbsorption Complementation StageIdentification CanonicalTrace NormedSpace Multiplicative
open scoped ComplexOrder Classical
noncomputable section

abbrev Z := Multiplicative ℤ
def gen : Z := ofAdd 1
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)

set_option maxHeartbeats 1600000
theorem root (n : ℕ) [NeZero n] :
    ∃ u : unitary (Alg Z), u.val ^ n = (regular Z gen⁻¹).val := by
  letI : NormedAlgebra ℚ (Alg Z) := .restrictScalars ℚ ℂ _
  have hi : Function.Injective (fun k : ℕ => (gen⁻¹)^k) := by
    intro a b e
    have h := congrArg toAdd e
    simp [gen] at h
    exact h
  obtain ⟨X,_,_,hs,he⟩ := HaarLog.logarithm gen⁻¹ hi (MulEquiv.inv Z) rfl
    (groupVonNeumannAlgebra Z) (leftRegularOperator_mem_groupVonNeumann _)
  let y := (n : ℝ)⁻¹ • X
  have hy : y ∈ skewAdjoint (Alg Z) := by
    rw [skewAdjoint.mem_iff]
    simp [y,star_smul,hs]
  refine ⟨⟨exp y,exp_mem_unitary_of_mem_skewAdjoint hy⟩,?_⟩
  change exp y ^ n = _
  rw [← exp_nsmul,← Nat.cast_smul_eq_nsmul ℝ,show (n : ℝ) • y = X by
    unfold y; rw [smul_smul,mul_inv_cancel₀ (by exact_mod_cast NeZero.ne n),one_smul],he]

variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A)

theorem commuteClosure {U : Set A} {a x : A} (hx : x ∈ MomentClosure.close τ U)
    (h : ∀ b ∈ U, Commute a b) : Commute a x := by
  let z := a*x-x*a
  have eq (b : A) : τ.positiveMap (star z * (a*b-b*a)) =
      τ.positiveMap ((star z*a-a*star z)*b) := by
    rw [mul_sub,sub_mul,← mul_assoc,← mul_assoc,mul_assoc a,map_sub,map_sub,τ.tracial a]
  have ht : τ.positiveMap (star z*z) = 0 := by
    change τ.positiveMap (star z * (a*x-x*a)) = 0
    rw [eq]
    apply MomentClosure.test τ hx
    intro b hb
    rw [← eq,(h b hb).eq,sub_self,mul_zero,map_zero]
  exact sub_eq_zero.mp (τ.faithful z ht)

variable {G : Type} [Group G] (g : G) (d : G →* Z) (hd : d g = gen)
    (n : ℕ) [NeZero n]

omit [NeZero n] in
include hd in
theorem degree (i : Z) : (d (zpowersHom G (g^n) i)).toAdd = i.toAdd * n := by
  simp [map_zpow,map_pow,hd,gen]

include hd in
theorem inject : Function.Injective (zpowersHom G (g^n)) := by
  intro a b e
  have h := congrArg (fun z => (d z).toAdd) e
  change (d _).toAdd = (d _).toAdd at h
  rw [degree g d hd n,degree g d hd n] at h
  exact toAdd.injective (mul_right_cancel₀ (by exact_mod_cast NeZero.ne n : (n : ℤ) ≠ 0) h)

omit [NeZero n] in
include hd in
theorem outside (k : ℕ) (hk : 0 < k) (hn : k < n) (i : Z) :
    g^k * zpowersHom G (g^n) i ≠ 1 := by
  intro e
  have h := congrArg d e
  rw [map_mul,map_one] at h
  have q := congrArg toAdd h
  rw [toAdd_mul,degree g d hd n,map_pow,hd] at q
  simp [gen] at q
  have hdiv : (n : ℤ) ∣ k := ⟨-i.toAdd,by rw [mul_neg,mul_comm]; linarith⟩
  exact (Nat.not_dvd_of_pos_of_lt hk hn) (by exact_mod_cast hdiv)

end
end Microstates.CyclicRoot
