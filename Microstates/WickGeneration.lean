import Microstates.WickRecover

namespace Microstates.WickGeneration
open CStarAbsorption WickChain WickCalculus WickHaar ThreeSteps MomentClosure
open scoped ComplexOrder
noncomputable section
variable {A : Type} [CStarAlgebra A] {x : A}

theorem cont {D : Type} [CStarAlgebra D] (F : D →⋆ₐ[ℂ] A) : Continuous F := by
  exact (F.toAlgHom.toLinearMap.mkContinuous 1 (fun z => by
    rw [one_mul]
    exact NonUnitalStarAlgHom.norm_apply_le F z)).continuous

theorem dense (F : C(UnitAddCircle, ℂ) →⋆ₐ[ℂ] A) (S : StarSubalgebra ℂ A)
    (hs : ∀ n, (characters F n).val ∈ S) (f : C(UnitAddCircle, ℂ)) :
    F f ∈ closure (S : Set A) := by
  let L := Submodule.span ℂ (Set.range (@fourier 1))
  have hf : f ∈ closure (L : Set C(UnitAddCircle, ℂ)) := by
    change f ∈ L.topologicalClosure
    rw [show L.topologicalClosure = ⊤ from span_fourier_closure_eq_top]
    trivial
  have inc : L ≤ S.toSubalgebra.toSubmodule.comap F.toAlgHom.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n,rfl⟩
    exact hs (Multiplicative.ofAdd n)
  exact (closure_minimal (show (L : Set C(UnitAddCircle, ℂ)) ⊆
    F ⁻¹' closure (S : Set A) from fun _ hm => subset_closure (inc hm))
    (isClosed_closure.preimage (cont F))) hf

variable [Nontrivial A]

theorem inside (sa : IsSelfAdjoint x) (h : ‖x‖ ≤ 2) (S : StarSubalgebra ℂ A) (hx : x ∈ S)
    (f : C(SemicircleInterval, ℂ)) : calcHom sa h f ∈ closure (S : Set A) := by
  refine (intervalComplexPolynomial_dense PUnit.{1}).induction_on f ?_ ?_
  · exact isClosed_closure.preimage (cont (calcHom sa h))
  · intro p
    rw [WickCalculus.polynomial]
    apply subset_closure
    induction p using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add]; exact S.add_mem ha hb
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_X,
        Polynomial.aeval_C]
      exact S.mul_mem (S.algebraMap_mem c) (S.pow_mem hx n)

variable [PartialOrder A] [StarOrderedRing A] (τ : FaithfulTracialState A)
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)

theorem generates (sa : IsSelfAdjoint x) (h : ‖x‖ ≤ 2) (hw : Standard τ.positiveMap.toLinearMap x)
    (S : StarSubalgebra ℂ A) (hs : ∀ n, (characters (circle sa h) n).val ∈ S) :
    x ∈ close τ (S : Set A) := by
  intro ε he
  obtain ⟨f,hf⟩ := WickRecover.recover τ sa h hw (sq_pos_of_pos (half_pos he))
  let y := circle sa h f
  have small : ‖J x - J y‖ < ε/2 := by
    rw [← map_sub, norm_eq_sqrt_re_inner (𝕜 := ℂ), traceHilbertInclusion_inner]
    exact (Real.sqrt_lt' (half_pos he)).mpr hf
  have cy : J y ∈ closure (J '' (S : Set A)) :=
    mem_closure_image (traceHilbertInclusion_continuous _ (faithfulTraceOfState_continuous τ)).continuousAt
      (dense _ S hs f)
  obtain ⟨_,⟨a,ha,rfl⟩,near⟩ := Metric.mem_closure_iff.mp cy (ε/2) (half_pos he)
  refine ⟨a,ha,?_⟩
  rw [gap, map_sub, ← dist_eq_norm, dist_comm]
  rw [← dist_eq_norm] at small
  exact (dist_triangle _ _ _).trans_lt (by linarith : dist (J x) (J y) + dist (J y) (J a) < ε)

end
end Microstates.WickGeneration
