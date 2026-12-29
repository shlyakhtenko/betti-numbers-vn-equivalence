import Microstates.StripOverlap

namespace Microstates.StripLaw
open MeasureTheory CutAction StripRegular StripMirror StripAlgebra StripCrossed
  ContinuousLinearMap VectorWeight StripWeight StripOverlap Filter
open scoped InnerProductSpace ENNReal Topology ComplexOrder
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A weight on the positive cone. The extension off that cone is irrelevant.
The complex trace agrees with it on finite positive operators. -/
structure Law (N : VonNeumannAlgebra H) (w : (H →L[ℂ] H) → ℝ≥0∞)
    (τ : (H →L[ℂ] H) → ℂ) : Prop where
  additive : ∀ {T U}, T ∈ N → U ∈ N → 0 ≤ T → 0 ≤ U → w (T+U) = w T + w U
  scale : ∀ T {c : ℝ}, 0 ≤ c → w ((c : ℂ) • T) = ENNReal.ofReal c * w T
  cyclic : ∀ {T}, T ∈ N → w (star T*T) = w (T*star T)
  faithful : ∀ {T}, T ∈ N → 0 ≤ T → w T = 0 → T = 0
  normal : ∀ {I : Type*} [Preorder I] [IsDirected I (· ≤ ·)] [Nonempty I]
    (T : I → N.toStarSubalgebra) (S : N.toStarSubalgebra), (∀ i, 0 ≤ T i) → Monotone T →
    IsLUB (Set.range T) S → w S.val = ⨆ i, w (T i).val
  semifinite : ∀ {T}, T ∈ N → 0 ≤ T →
    w T = ⨆ U : {x // x ∈ N ∧ 0 ≤ x ∧ x ≤ T ∧ w x < ⊤}, w U.val
  finite : ∀ {T}, T ∈ N → 0 ≤ T → w T ≠ ⊤ → τ T = ((w T).toReal : ℂ)

variable {Ω G : Type*} [MeasurableSpace Ω] [Group G] (a : Data G Ω) (b : Exhaustion a)
local notation "Op" => (Hilb a →L[ℂ] Hilb a)
set_option maxHeartbeats 600000

theorem agree {T : Op} (ht : T ∈ algebra a) (hp : 0 ≤ T)
    (hf : trace a b T ≠ ⊤) :
    Tendsto (fun n => ⟪vector a b n,T (vector a b n)⟫_ℂ)
      atTop (𝓝 ((trace a b T).toReal : ℂ)) := by
  have h := (ENNReal.tendsto_toReal hf).comp (tendsto_atTop_iSup (increasing a b ht hp))
  refine ((Complex.continuous_ofReal.tendsto _).comp h).congr (fun n => ?_)
  simp only [Function.comp_apply,value,ENNReal.toReal_ofReal (positive _ hp)]
  have e := (ContinuousLinearMap.le_def 0 T).mp hp
  rw [sub_zero] at e
  exact Complex.conj_eq_iff_re.mp (by
    rw [inner_conj_symm,← adjoint_inner_right,← star_eq_adjoint,hp.isSelfAdjoint.star_eq])

theorem law : Law (algebra a) (trace a b) (integrate a b) where
  additive := StripWeight.sum a b
  scale := VectorWeight.scale _
  cyclic := StripWeight.swap a b
  faithful := StripWeight.faithful a b
  normal := VectorWeight.normal (algebra a) _
  semifinite := StripSemifinite.semifinite a b
  finite := fun ht hp hf => (agree a b ht hp hf).limUnder_eq

end
end Microstates.StripLaw
