import Microstates.ProjectionPacking
import Microstates.TraceStep
import CStarAbsorption.VonNeumannStarOrder

namespace Microstates.TraceDomination
open CornerMass CStarAbsorption
open scoped ComplexOrder
noncomputable section
variable {A : Type*} [CStarAlgebra A]

structure Law (φ : A →ₗ[ℂ] ℂ) : Prop where
  cycle : ∀ x y, φ (x*y) = φ (y*x)
  strict : ∀ x, x ≠ 0 → 0 < (φ (star x*x)).re

variable {φ : A →ₗ[ℂ] ℂ}

def mass (h : Law φ) : Trace (1 : A) where
  mass x := (φ x).re
  pos x _ hx := by rw [h.cycle]; exact h.strict x hx
  cycle x _ _ := congrArg Complex.re (h.cycle _ _)
  add x y := by rw [map_add,Complex.add_re]

def realPart (φ : A →ₗ[ℂ] ℂ) : A →ₗ[ℝ] ℝ :=
  Complex.reCLM.toLinearMap.comp (φ.restrictScalars ℝ)

theorem mono [PartialOrder A] [StarOrderedRing A] (h : Law φ) : Monotone (realPart φ) := by
  intro x y hxy
  apply sub_nonneg.mp
  rw [← map_sub]
  obtain ⟨z,hz⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (sub_nonneg.mpr hxy)
  rw [hz]
  by_cases hn : z = 0
  · simp [hn]
  exact (h.strict z hn).le

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N : VonNeumannAlgebra H)
local notation "B" => N.toStarSubalgebra
local instance (V : VonNeumannAlgebra H) : IsClosed (V.toStarSubalgebra : Set (H →L[ℂ] H)) :=
  vonNeumann_norm_isClosed V

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
theorem compare (fd : FiniteDimensional ℂ (Subalgebra.center ℂ B))
    {τ σ : B →ₗ[ℂ] ℂ} (ht : Law τ) (hs : Law σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : B, 0 ≤ x → (σ x).re ≤ C*(τ x).re := by
  letI := vonNeumannStarOrderedRing N
  obtain ⟨δ,hd,h⟩ := @ProjectionPacking.bound _ _ (mass ht) (mass hs) fd
    (fun p q sp sq ep eq => CornerCut.peel N q p sq sp eq ep)
  have h1 : 0 ≤ (σ 1).re := by
    have he := mono hs (show (0 : B) ≤ 1 from (zero_le_one : (0 : H →L[ℂ] H) ≤ 1))
    rw [map_zero] at he
    exact he
  let c := 2*(σ 1).re/δ
  have hc : 0 ≤ c := div_nonneg (mul_nonneg (by norm_num) h1) hd.le
  let g : B →ₗ[ℝ] ℝ := c • realPart τ
  have mp : Monotone g := fun _ _ le =>
    mul_le_mul_of_nonneg_left (mono ht le) hc
  have proj (p : B) (sp : star p = p) (ep : p*p = p) :
      realPart σ p ≤ g p := by
    change (σ p).re ≤ 2*(σ 1).re/δ*(τ p).re
    rw [div_mul_eq_mul_div,le_div_iff₀ hd,mul_comm (σ p).re]
    exact h p sp ep
  refine ⟨c+1,by linarith,fun x hx => ?_⟩
  have hx' := mono ht hx
  rw [map_zero] at hx'
  exact (TraceStep.extend N _ _ (mono hs) mp proj x hx).trans
    (mul_le_mul_of_nonneg_right (show c ≤ c+1 by linarith) hx')

end
end Microstates.TraceDomination
