import CStarAbsorption.NormalGNSOnto
import CStarAbsorption.TraceSubalgebraAmbient
import CStarAbsorption.VonNeumannSubalgebraImage

/-! Original von Neumann subalgebras have exact von Neumann images under the normal GNS map. -/
namespace CStarAbsorption
open Filter
open scoped Topology ComplexOrder

theorem traceSubalgebraProjection_fixes_bicommutant {A : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A) (S : StarSubalgebra ℂ A)
    (T : TraceHilbert (faithfulTraceOfState τ) →L[ℂ] TraceHilbert (faithfulTraceOfState τ))
    (hT : T ∈ operatorBicommutant (S.map (traceHilbertRepresentation τ))) :
    traceSubalgebraProjection τ S (T (traceHilbertInclusion (faithfulTraceOfState τ) 1)) =
      T (traceHilbertInclusion (faithfulTraceOfState τ) 1) := by
  have hP : traceSubalgebraProjection τ S ∈ Set.centralizer
      ((S.map (traceHilbertRepresentation τ)) : Set _) :=
    fun _ ⟨a, ha, he⟩ => he ▸ traceSubalgebraProjection_left_commutes τ S ha
  have hTc : T ∈ Set.centralizer (Set.centralizer
      ((S.map (traceHilbertRepresentation τ)) : Set _)) :=
    (operatorBicommutant_coe (S.map (traceHilbertRepresentation τ))) ▸ hT
  exact (DFunLike.congr_fun (hTc (traceSubalgebraProjection τ S) hP) _).trans
    (congrArg T (traceSubalgebraProjection_fixes τ S S.one_mem))

theorem traceSubalgebraProjection_fixed_mem_of_closed_balls {A : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A) (S : StarSubalgebra ℂ A) [IsClosed (S : Set A)]
    (hclosed : ∀ r : ℝ, 0 ≤ r → IsClosed {x : TraceHilbert (faithfulTraceOfState τ) |
      ∃ b : A, b ∈ S ∧ ‖b‖ ≤ r ∧ traceHilbertInclusion (faithfulTraceOfState τ) b = x})
    (a : A) (hfix : traceSubalgebraProjection τ S
      (traceHilbertInclusion (faithfulTraceOfState τ) a) =
        traceHilbertInclusion (faithfulTraceOfState τ) a) : a ∈ S := by
  have hc := hclosed (6 * ‖a‖) (by positivity)
  suffices hm : traceHilbertInclusion (faithfulTraceOfState τ) a ∈
      closure {x | ∃ b : A, b ∈ S ∧ ‖b‖ ≤ 6 * ‖a‖ ∧
        traceHilbertInclusion (faithfulTraceOfState τ) b = x} from
    match hc.closure_eq ▸ hm with
    | ⟨b, hb, _, he⟩ => (traceHilbertInclusion_injective (faithfulTraceOfState τ) he) ▸ hb
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  exact (traceSubalgebra_projected_bounded_approximation τ S a ε hε).elim fun b ⟨hb, he⟩ =>
    ⟨traceHilbertInclusion (faithfulTraceOfState τ) b.val,
      ⟨b.val, b.property, hb, rfl⟩,
      by simpa only [hfix, dist_eq_norm, norm_sub_rev] using he⟩

theorem representedSubalgebra_bicommutant_eq_of_closed_balls {A : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A) (S : StarSubalgebra ℂ A) [IsClosed (S : Set A)]
    (hsurj : Function.Surjective (traceGNSInclusion τ))
    (hclosed : ∀ r : ℝ, 0 ≤ r → IsClosed {x : TraceHilbert (faithfulTraceOfState τ) |
      ∃ b : A, b ∈ S ∧ ‖b‖ ≤ r ∧ traceHilbertInclusion (faithfulTraceOfState τ) b = x}) :
    (operatorBicommutant (S.map (traceHilbertRepresentation τ))).toStarSubalgebra =
      S.map (traceHilbertRepresentation τ) := by
  refine le_antisymm (fun T hT => ?_) (fun _ ⟨a, ha, he⟩ =>
    he ▸ represented_mem_subalgebra_bicommutant (traceHilbertRepresentation τ) S ha)
  exact (hsurj ⟨T, representedBicommutant_le_ambient (traceHilbertRepresentation τ) S hT⟩).elim
    fun a ha =>
      let he : traceHilbertRepresentation τ a = T := congrArg Subtype.val ha
      ⟨a, traceSubalgebraProjection_fixed_mem_of_closed_balls τ S hclosed a
        (by simpa only [← he, traceHilbertRepresentation_inclusion, mul_one] using
          traceSubalgebraProjection_fixes_bicommutant τ S T hT), he⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local instance (V : VonNeumannAlgebra H) :
    IsClosed (V.toStarSubalgebra : Set (H →L[ℂ] H)) := vonNeumann_norm_isClosed V
local instance (V : VonNeumannAlgebra H) : StarOrderedRing V.toStarSubalgebra :=
  vonNeumannStarOrderedRing V

theorem traceHilbert_subalgebra_bounded_image_closed_of_normal (V P : VonNeumannAlgebra H)
    (τ : FaithfulTracialState V.toStarSubalgebra)
    (hnormal : ∀ (T : ℕ → V.toStarSubalgebra) (S : V.toStarSubalgebra),
      (∀ m, 0 ≤ T m) → Monotone T → IsLUB (Set.range T) S →
      Tendsto (fun m => τ.positiveMap (T m)) atTop (𝓝 (τ.positiveMap S)))
    (r : ℝ) (hr : 0 ≤ r) :
    IsClosed {x : TraceHilbert (faithfulTraceOfState τ) |
      ∃ a : V.toStarSubalgebra, a.val ∈ P ∧ ‖a‖ ≤ r ∧
        traceHilbertInclusion (faithfulTraceOfState τ) a = x} := by
  refine IsSeqClosed.isClosed fun x p hx hp => ?_
  choose a hap ha hax using hx
  obtain ⟨S, hS, hstrong, hlim⟩ := bounded_traceHilbert_cauchy_exists_limit V τ hnormal a r hr ha
    (by simpa only [hax] using hp.cauchySeq)
  exact ⟨S, vonNeumann_strong_limit_mem P (fun n => (a n).val) S.val atTop hap hstrong,
    hS, tendsto_nhds_unique (by simpa only [hax] using hlim) hp⟩

theorem normalGNSSubalgebra_bicommutant_eq (V P : VonNeumannAlgebra H)
    (τ : FaithfulTracialState V.toStarSubalgebra)
    (hnormal : ∀ (T : ℕ → V.toStarSubalgebra) (S : V.toStarSubalgebra),
      (∀ m, 0 ≤ T m) → Monotone T → IsLUB (Set.range T) S →
      Tendsto (fun m => τ.positiveMap (T m)) atTop (𝓝 (τ.positiveMap S))) :
    (operatorBicommutant ((P.toStarSubalgebra.comap V.toStarSubalgebra.subtype).map
      (traceHilbertRepresentation τ))).toStarSubalgebra =
      (P.toStarSubalgebra.comap V.toStarSubalgebra.subtype).map
        (traceHilbertRepresentation τ) := by
  exact @representedSubalgebra_bicommutant_eq_of_closed_balls V.toStarSubalgebra _ _ _ τ
    (P.toStarSubalgebra.comap V.toStarSubalgebra.subtype)
    (vonNeumannSubalgebra_comap_isClosed V P)
    (traceGNSInclusion_surjective_of_normal V τ hnormal)
    (traceHilbert_subalgebra_bounded_image_closed_of_normal V P τ hnormal)

theorem normalGNSSubalgebra_mem_iff (V P : VonNeumannAlgebra H)
    (τ : FaithfulTracialState V.toStarSubalgebra)
    (hnormal : ∀ (T : ℕ → V.toStarSubalgebra) (S : V.toStarSubalgebra),
      (∀ m, 0 ≤ T m) → Monotone T → IsLUB (Set.range T) S →
      Tendsto (fun m => τ.positiveMap (T m)) atTop (𝓝 (τ.positiveMap S)))
    (a : V.toStarSubalgebra) :
    traceHilbertRepresentation τ a ∈
      (operatorBicommutant ((P.toStarSubalgebra.comap V.toStarSubalgebra.subtype).map
        (traceHilbertRepresentation τ))).toStarSubalgebra ↔ a.val ∈ P := by
  exact (Iff.of_eq (congrArg
    (fun S : StarSubalgebra ℂ (TraceHilbert (faithfulTraceOfState τ) →L[ℂ]
      TraceHilbert (faithfulTraceOfState τ)) => traceHilbertRepresentation τ a ∈ S)
    (normalGNSSubalgebra_bicommutant_eq V P τ hnormal))).trans
      (traceHilbertRepresentation_injective τ).mem_set_image
end CStarAbsorption
