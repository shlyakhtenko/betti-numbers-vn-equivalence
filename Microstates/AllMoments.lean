import Microstates.GUE
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

namespace Microstates.AllMoments
open MeasureTheory ProbabilityTheory GUE
open scoped ENNReal
variable {N : ℕ} {f g : Sample N → ℂ}

def finite (f : Sample N → ℂ) : Prop := ∀ p : ℝ≥0∞, p ≠ ∞ → MemLp f p (law N)

theorem const (c : ℂ) : finite (N := N) (fun _ => c) :=
  fun _ _ => memLp_const c

theorem coord (i : Labels N) : finite (fun ω : Sample N => (ω i : ℂ)) := by
  intro p hp
  have h : MeasurePreserving (fun x : Sample N => x i) (law N) (gaussianReal 0 1) :=
    measurePreserving_eval_infinitePi _ i
  have hi : MemLp (fun ω : Sample N => ω i) p (law N) :=
    (memLp_id_gaussianReal' p hp).comp_measurePreserving h
  exact hi.ofReal

theorem add (hf : finite f) (hg : finite g) : finite (fun ω => f ω + g ω) :=
  fun p hp => (hf p hp).add (hg p hp)

theorem sub (hf : finite f) (hg : finite g) : finite (fun ω => f ω - g ω) :=
  fun p hp => (hf p hp).sub (hg p hp)

theorem mul (hf : finite f) (hg : finite g) : finite (fun ω => f ω * g ω) := by
  intro p hp
  have h : 2*p ≠ ∞ := ENNReal.mul_ne_top (by norm_num) hp
  haveI : ENNReal.HolderTriple (2*p) (2*p) p := by
    constructor
    rw [← two_mul, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  exact (hg _ h).mul' (r := p) (hf _ h)

theorem sum {ι : Type*} (s : Finset ι) (Z : ι → Sample N → ℂ)
    (h : ∀ i ∈ s, finite (Z i)) : finite (fun ω => ∑ i ∈ s, Z i ω) :=
  fun p hp => memLp_finsetSum s (fun i hi => h i hi p hp)

theorem integrable (hf : finite f) : Integrable f (law N) :=
  memLp_one_iff_integrable.mp (hf 1 (by simp))

end Microstates.AllMoments
