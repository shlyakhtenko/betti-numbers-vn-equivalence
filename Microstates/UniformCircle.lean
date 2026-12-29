import Microstates.SampleGenerator

namespace Microstates.UniformCircle
open CStarAbsorption MeasureTheory CircleCauchy MomentClosure
open scoped ComplexOrder
noncomputable section
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A) (u : unitary A)

theorem mean : Continuous (fun f : D => ∫ z : UnitAddCircle, f z) := by
  let L : D →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∫ z, f z
      map_add' := fun f g => integral_add (continuous_circle_complex_integrable _ f.continuous)
        (continuous_circle_complex_integrable _ g.continuous)
      map_smul' := fun c f => integral_smul c f }
  exact (L.mkContinuous 1 (fun f => by
    simpa only [one_mul, BoundedContinuousFunction.norm_mkOfCompact] using
      (BoundedContinuousFunction.mkOfCompact f).norm_integral_le_norm volume)).continuous

theorem uniform (F : D →⋆ₐ[ℂ] A)
    (h : ∀ n : ℤ, τ.positiveMap (F (fourier n)) = if n = 0 then 1 else 0) :
    Uniform τ F := by
  intro f
  have hf : f ∈ closure (Submodule.span ℂ (Set.range (@fourier 1)) : Set D) := by
    change f ∈ (Submodule.span ℂ (Set.range (@fourier 1))).topologicalClosure
    rw [span_fourier_closure_eq_top]
    trivial
  refine closure_minimal (t := {g : D | τ.positiveMap (F g) = ∫ z, g z}) ?_
    (isClosed_eq ((map_continuous τ.positiveMap).comp (WickGeneration.cont F)) mean) hf
  intro g hg
  change g ∈ Submodule.span ℂ _ at hg
  change τ.positiveMap (F g) = ∫ z, g z
  induction hg using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨n,rfl⟩ := hy
    rw [h, unitCircle_fourier_integral]
  | zero => simp
  | add a b _ _ ha hb =>
    simp only [map_add, ha, hb, ContinuousMap.add_apply]
    exact (integral_add (continuous_circle_complex_integrable _ a.continuous)
      (continuous_circle_complex_integrable _ b.continuous)).symm
  | smul c _ _ h => simp only [map_smul, h, ContinuousMap.smul_apply, integral_smul]

def Haar : Prop := ∀ n : ℕ, n ≠ 0 → τ.positiveMap ((u : A)^n) = 0

theorem calculus (hu : Haar τ u) : Uniform τ (unitaryCircleCalculus u) := by
  apply uniform
  intro n
  rcases Int.eq_nat_or_neg n with ⟨n,rfl | rfl⟩
  ·
    rw [unitaryCircleCalculus_nat_character]
    by_cases hn : n = 0
    · simp [hn, τ.normalized]
    · simp [hn, hu n hn]
  ·
    rw [unitaryCircleCalculus_neg_nat_character, map_star]
    by_cases hn : n = 0
    · simp [hn, τ.normalized]
    · simp [hn, hu n hn]

theorem inside (S : StarSubalgebra ℂ A) (hu : (u : A) ∈ S) (g : D) :
    unitaryCircleCalculus u g ∈ close τ S := by
  apply WickJoint.normClose
  apply WickGeneration.dense
  intro n
  change unitaryCircleCalculus u (fourier n.toAdd) ∈ S
  rcases Int.eq_nat_or_neg n.toAdd with ⟨k,e | e⟩
  · rw [e]; rw [unitaryCircleCalculus_nat_character]; exact S.pow_mem hu k
  · rw [e]; rw [unitaryCircleCalculus_neg_nat_character]; exact S.star_mem' (S.pow_mem hu k)

theorem convert_generator (hu : Haar τ u) (c : WickLimit.Complete τ) :
    ∃ x : A, IsSelfAdjoint x ∧ WickChain.Standard τ.positiveMap.toLinearMap x ∧
      ∀ S : StarSubalgebra ℂ A, (x ∈ close τ S ↔ (u : A) ∈ close τ S) := by
  obtain ⟨x,hx,hw,left,right⟩ := SampleGenerator.exists_standard (calculus τ u hu) c
  refine ⟨x,hx,hw,fun S => ?_⟩
  constructor
  · intro a
    apply WickJoint.twice τ S
    simpa only [unitaryCircleCalculus_coordinate] using
      right (BoundedClosure.algebra τ S) a (fourier 1)
  · intro a
    exact WickJoint.twice τ S (left _ (inside τ u (BoundedClosure.algebra τ S) a))

end
end Microstates.UniformCircle
