import Microstates.GeneratedCore
import Microstates.MomentClosure
import CStarAbsorption.TraceRealizationComparison

namespace Microstates.DenseGenerators
open CStarAbsorption MomentClosure TracialAction RightAction
open scoped ComplexOrder InnerProductSpace
noncomputable section
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A)
local notation "φ" => (τ.positiveMap)
local notation "J" => (embed τ.positiveMap)
local notation "L" => (τ.positiveMap.gnsStarAlgHom)

theorem extend (B : StarSubalgebra ℂ A) (hd : ∀ a, a ∈ close τ B)
    (T : τ.positiveMap.GNS →L[ℂ] τ.positiveMap.GNS) (hc : ∀ x ∈ B, T * L x = L x * T) (y : A) :
    T * L y = L y * T := by
  have dense : Dense (J '' (B : Set A)) := by
    intro v
    refine RightAction.induction φ (p := fun u => u ∈ closure (J '' (B : Set A)))
      isClosed_closure (fun a => ?_) v
    change J a ∈ closure (J '' (B : Set A))
    rw [Metric.mem_closure_iff]
    intro ε he
    obtain ⟨b,hb,h⟩ := hd a ε he
    refine ⟨J b,⟨b,hb,rfl⟩,?_⟩
    rw [dist_comm,dist_eq_norm,← map_sub,
      traceRealization_norm (faithfulTraceOfState τ) J (RightAction.inner_embed φ)]
    exact h
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro w
  refine RightAction.induction₂ φ
    (p := fun u z => ⟪z,(T * L y) u⟫_ℂ = ⟪z,(L y * T) u⟫_ℂ)
    (isClosed_eq (continuous_snd.inner ((T * L y).continuous.comp continuous_fst))
      (continuous_snd.inner ((L y * T).continuous.comp continuous_fst))) ?_ v w
  intro a b
  have e (x : A) : ⟪J b,(T * L x) (J a)⟫_ℂ = ⟪J b,(L x * T) (J a)⟫_ℂ ↔
      ⟪J b,T (right φ a (J x))⟫_ℂ =
        ⟪right φ b (conjugate φ (J x)),T (J a)⟫_ℂ := by
    rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
      ← ContinuousLinearMap.adjoint_inner_left (L x),← ContinuousLinearMap.star_eq_adjoint]
    simp only [← map_star,left,conjugate_embed φ τ.tracial,right_embed φ τ.tracial]
  apply (e y).mpr
  have sub : J '' (B : Set A) ⊆ {u | ⟪J b,T (right φ a u)⟫_ℂ =
      ⟪right φ b (conjugate φ u),T (J a)⟫_ℂ} := by
    rintro _ ⟨x,hx,rfl⟩
    exact (e x).mp (by rw [hc x hx])
  exact closure_minimal sub (isClosed_eq
    (continuous_const.inner (T.continuous.comp (continuous_right φ a)))
    (((continuous_right φ b).comp (continuous_conjugate φ)).inner continuous_const)) (dense (J y))

theorem full {m : ℕ} (X : Fin m → A) (S : ℕ → A)
    (hx : ∀ i, IsSelfAdjoint (X i)) (hs : ∀ i, IsSelfAdjoint (S i))
    (hd : ∀ B : StarSubalgebra ℂ A, (∀ i, X i ∈ B) → (∀ i, S i ∈ B) →
      ∀ a, a ∈ close τ B) (y : A) : y ∈ GeneratedCore.generated φ X S := by
  intro T hT
  let B := (StarSubalgebra.centralizer ℂ ({T} : Set (τ.positiveMap.GNS →L[ℂ] τ.positiveMap.GNS))).comap L
  have mem (x : A) (h : x ∈ Set.range X ∪ Set.range S) (sa : IsSelfAdjoint x) : x ∈ B := by
    have e : L x * T = T * L x := hT _ ⟨x,h,rfl⟩
    change L x ∈ StarSubalgebra.centralizer ℂ {T}
    apply (StarSubalgebra.mem_centralizer_iff ℂ).mpr
    rintro _ rfl
    refine ⟨e.symm,?_⟩
    have he := congrArg star e
    rw [star_mul,star_mul,← map_star,sa.star_eq] at he
    exact he
  apply extend τ B (hd B (fun i => mem _ (Or.inl ⟨i,rfl⟩) (hx i))
    (fun i => mem _ (Or.inr ⟨i,rfl⟩) (hs i)))
  intro x h
  change L x ∈ StarSubalgebra.centralizer ℂ {T} at h
  exact ((StarSubalgebra.mem_centralizer_iff ℂ).mp h T rfl).1

end
end Microstates.DenseGenerators
