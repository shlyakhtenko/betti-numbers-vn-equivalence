import CStarAbsorption.BoundedTraceCompleteness
import CStarAbsorption.TraceGNSBoundedApproximation

/-! Normal faithful traces identify the original von Neumann algebra with its actual GNS closure. -/
namespace CStarAbsorption
open Filter
open scoped Topology ComplexOrder
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local instance (V : VonNeumannAlgebra H) :
    IsClosed (V.toStarSubalgebra : Set (H →L[ℂ] H)) := vonNeumann_norm_isClosed V
local instance (V : VonNeumannAlgebra H) : StarOrderedRing V.toStarSubalgebra :=
  vonNeumannStarOrderedRing V

theorem traceGNSInclusion_surjective_of_closed_balls {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (τ : FaithfulTracialState B)
    (hclosed : ∀ r : ℝ, 0 ≤ r → IsClosed {x : TraceHilbert (faithfulTraceOfState τ) |
      ∃ a : B, ‖a‖ ≤ r ∧ traceHilbertInclusion (faithfulTraceOfState τ) a = x}) :
    Function.Surjective (traceGNSInclusion τ) := by
  intro T
  let Ω := traceHilbertInclusion (faithfulTraceOfState τ) 1
  have hc := hclosed (6 * ‖T.val‖) (by positivity)
  have hm : T.val Ω ∈ closure {x | ∃ a : B, ‖a‖ ≤ 6 * ‖T.val‖ ∧
      traceHilbertInclusion (faithfulTraceOfState τ) a = x} := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨a, ha, he⟩ := traceGNS_exists_bounded_approximation τ T ε hε
    refine ⟨traceHilbertInclusion (faithfulTraceOfState τ) a, ⟨a, ha, rfl⟩, ?_⟩
    simpa only [Ω, dist_eq_norm, ContinuousLinearMap.sub_apply,
      traceHilbertRepresentation_inclusion, mul_one, norm_sub_rev] using he
  rw [hc.closure_eq] at hm
  obtain ⟨a, _, ha⟩ := hm
  refine ⟨a, Subtype.ext (traceGNS_vector_injective τ _ _
    (traceHilbertRepresentation_mem_closure τ a) T.property ?_)⟩
  change traceHilbertRepresentation τ a Ω = T.val Ω
  simpa only [Ω, traceHilbertRepresentation_inclusion, mul_one] using ha

theorem traceHilbert_bounded_image_closed_of_normal (V : VonNeumannAlgebra H)
    (τ : FaithfulTracialState V.toStarSubalgebra)
    (hnormal : ∀ (T : ℕ → V.toStarSubalgebra) (S : V.toStarSubalgebra),
      (∀ m, 0 ≤ T m) → Monotone T → IsLUB (Set.range T) S →
      Tendsto (fun m => τ.positiveMap (T m)) atTop (𝓝 (τ.positiveMap S)))
    (r : ℝ) (hr : 0 ≤ r) :
    IsClosed {x : TraceHilbert (faithfulTraceOfState τ) |
      ∃ a : V.toStarSubalgebra, ‖a‖ ≤ r ∧ traceHilbertInclusion (faithfulTraceOfState τ) a = x} := by
  refine IsSeqClosed.isClosed fun x p hx hp => ?_
  choose a ha hax using hx
  obtain ⟨S, hS, _, hlim⟩ := bounded_traceHilbert_cauchy_exists_limit V τ hnormal a r hr ha
    (by simpa only [hax] using hp.cauchySeq)
  exact ⟨S, hS, tendsto_nhds_unique (by simpa only [hax] using hlim) hp⟩

theorem traceGNSInclusion_surjective_of_normal (V : VonNeumannAlgebra H)
    (τ : FaithfulTracialState V.toStarSubalgebra)
    (hnormal : ∀ (T : ℕ → V.toStarSubalgebra) (S : V.toStarSubalgebra),
      (∀ m, 0 ≤ T m) → Monotone T → IsLUB (Set.range T) S →
      Tendsto (fun m => τ.positiveMap (T m)) atTop (𝓝 (τ.positiveMap S))) :
    Function.Surjective (traceGNSInclusion τ) :=
  traceGNSInclusion_surjective_of_closed_balls τ
    (traceHilbert_bounded_image_closed_of_normal V τ hnormal)

noncomputable def traceGNSNormalEquiv (V : VonNeumannAlgebra H)
    (τ : FaithfulTracialState V.toStarSubalgebra)
    (hnormal : ∀ (T : ℕ → V.toStarSubalgebra) (S : V.toStarSubalgebra),
      (∀ m, 0 ≤ T m) → Monotone T → IsLUB (Set.range T) S →
      Tendsto (fun m => τ.positiveMap (T m)) atTop (𝓝 (τ.positiveMap S))) :
    V.toStarSubalgebra ≃⋆ₐ[ℂ]
      (operatorBicommutant (traceHilbertRepresentation τ).range).toStarSubalgebra :=
  StarAlgEquiv.ofBijective (traceGNSInclusion τ)
    ⟨fun _ _ h => traceHilbertRepresentation_injective τ (congrArg Subtype.val h),
      traceGNSInclusion_surjective_of_normal V τ hnormal⟩

theorem traceGNSNormalEquiv_apply (V : VonNeumannAlgebra H)
    (τ : FaithfulTracialState V.toStarSubalgebra)
    (hnormal : ∀ (T : ℕ → V.toStarSubalgebra) (S : V.toStarSubalgebra),
      (∀ m, 0 ≤ T m) → Monotone T → IsLUB (Set.range T) S →
      Tendsto (fun m => τ.positiveMap (T m)) atTop (𝓝 (τ.positiveMap S))) (a : V.toStarSubalgebra) :
    (traceGNSNormalEquiv V τ hnormal a).val = traceHilbertRepresentation τ a := rfl

theorem traceGNSNormalEquiv_state (V : VonNeumannAlgebra H)
    (τ : FaithfulTracialState V.toStarSubalgebra)
    (hnormal : ∀ (T : ℕ → V.toStarSubalgebra) (S : V.toStarSubalgebra),
      (∀ m, 0 ≤ T m) → Monotone T → IsLUB (Set.range T) S →
      Tendsto (fun m => τ.positiveMap (T m)) atTop (𝓝 (τ.positiveMap S))) (a : V.toStarSubalgebra) :
    traceGNSPositiveMap τ (traceGNSNormalEquiv V τ hnormal a) = τ.positiveMap a :=
  traceHilbertRepresentation_state τ a

theorem traceGNSNormalEquiv_norm (V : VonNeumannAlgebra H)
    (τ : FaithfulTracialState V.toStarSubalgebra)
    (hnormal : ∀ (T : ℕ → V.toStarSubalgebra) (S : V.toStarSubalgebra),
      (∀ m, 0 ≤ T m) → Monotone T → IsLUB (Set.range T) S →
      Tendsto (fun m => τ.positiveMap (T m)) atTop (𝓝 (τ.positiveMap S))) (a : V.toStarSubalgebra) :
    ‖traceGNSNormalEquiv V τ hnormal a‖ = ‖a‖ :=
  StarAlgEquiv.norm_map (traceGNSNormalEquiv V τ hnormal) a

theorem traceGNSNormalEquiv_isLUB_iff (V : VonNeumannAlgebra H)
    (τ : FaithfulTracialState V.toStarSubalgebra)
    (hnormal : ∀ (T : ℕ → V.toStarSubalgebra) (S : V.toStarSubalgebra),
      (∀ m, 0 ≤ T m) → Monotone T → IsLUB (Set.range T) S →
      Tendsto (fun m => τ.positiveMap (T m)) atTop (𝓝 (τ.positiveMap S)))
    (s : Set V.toStarSubalgebra) (a : V.toStarSubalgebra) :
    IsLUB (traceGNSNormalEquiv V τ hnormal '' s) (traceGNSNormalEquiv V τ hnormal a) ↔
      IsLUB s a :=
  (OrderIsoClass.toOrderIso (traceGNSNormalEquiv V τ hnormal)).isLUB_image'

end CStarAbsorption
