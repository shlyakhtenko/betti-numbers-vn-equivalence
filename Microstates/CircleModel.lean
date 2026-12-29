import Microstates.CircleCauchy
import Microstates.CircleProduct

/-! A measurable circle function and the operator obtained by bounded approximation. -/
namespace Microstates.CircleModel
open Filter MeasureTheory CStarAbsorption CircleCauchy
open scoped ComplexOrder Topology CStarAlgebra
noncomputable section
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A) (F : D →⋆ₐ[ℂ] A)
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)

def Models (f : UnitAddCircle → ℂ) (x : A) : Prop :=
  ∃ (u : ℕ → D) (M : ℝ), (∀ n, ‖u n‖ ≤ M) ∧
    (∀ᵐ z ∂volume, Tendsto (fun n => u n z) atTop (𝓝 (f z))) ∧
    Tendsto (fun n => J (F (u n))) atTop (𝓝 (J x))

theorem exists_real (h : Uniform τ F) (c : WickLimit.Complete τ)
    (f : UnitAddCircle → ℝ) (hf : Measurable f) (M : ℝ) (hM : 0 ≤ M)
    (b : ∀ᵐ z ∂volume, ‖f z‖ ≤ M) :
    ∃ x, Models τ F (fun z => (f z : ℂ)) x ∧ ‖x‖ ≤ M := by
  obtain ⟨u,hu,lim⟩ := CircleApprox.bounded f hf M hM b
  obtain ⟨x,hx,t⟩ := c (fun n => F (u n)) M hM
    (fun n => (NonUnitalStarAlgHom.norm_apply_le F _).trans (hu n)) (cauchy τ F h hu lim)
  exact ⟨x,⟨u,M,hu,lim,by simpa using t 1⟩,hx⟩

variable {τ F} {f g : UnitAddCircle → ℂ} {x y : A}

theorem continuous (τ : FaithfulTracialState A) (F : D →⋆ₐ[ℂ] A) (u : D) :
    Models τ F u (F u) :=
  ⟨fun _ => u, ‖u‖, fun _ => le_rfl, .of_forall fun _ => tendsto_const_nhds, tendsto_const_nhds⟩

theorem Models.congr (a : Models τ F f x) (e : f =ᵐ[volume] g) : Models τ F g x := by
  obtain ⟨u,M,b,t,r⟩ := a
  refine ⟨u,M,b,?_,r⟩
  filter_upwards [e,t] with z hz l
  rwa [← hz]

theorem Models.mul (a : Models τ F f x) (b : Models τ F g y) :
    Models τ F (fun z => f z * g z) (x*y) := by
  obtain ⟨u,M,bu,tu,ru⟩ := a
  obtain ⟨v,N,bv,tv,rv⟩ := b
  refine ⟨fun n => u n * v n, M*N, fun n => (norm_mul_le _ _).trans
    (mul_le_mul (bu n) (bv n) (norm_nonneg _) ((norm_nonneg _).trans (bu n))), ?_, ?_⟩
  · filter_upwards [tu,tv] with z hu hv
    exact hu.mul hv
  · simp only [map_mul F]
    exact CircleProduct.times τ (fun n => (NonUnitalStarAlgHom.norm_apply_le F _).trans (bu n)) ru rv

theorem Models.sub (a : Models τ F f x) (b : Models τ F g y) :
    Models τ F (fun z => f z - g z) (x-y) := by
  obtain ⟨u,M,bu,tu,ru⟩ := a
  obtain ⟨v,N,bv,tv,rv⟩ := b
  refine ⟨fun n => u n - v n, M+N, fun n => (norm_sub_le _ _).trans
    (add_le_add (bu n) (bv n)), ?_, ?_⟩
  · filter_upwards [tu,tv] with z hu hv
    exact hu.sub hv
  · simpa only [map_sub] using ru.sub rv

theorem Models.adjoint (a : Models τ F f x) :
    Models τ F (fun z => star (f z)) (star x) := by
  obtain ⟨u,M,bu,tu,ru⟩ := a
  refine ⟨fun n => star (u n), M, fun n => by rw [norm_star (u n)]; exact bu n, ?_, ?_⟩
  · filter_upwards [tu] with z hu
    exact hu.star
  · simp only [map_star F]
    exact CircleProduct.adjoint τ ru

theorem Models.trace (a : Models τ F f x) (h : Uniform τ F) :
    τ.positiveMap x = ∫ z, f z := by
  obtain ⟨u,M,b,t,r⟩ := a
  have e (y : A) : inner ℂ (J 1) (J y) = τ.positiveMap y := by
    rw [traceHilbertInclusion_inner, star_one, one_mul]
    rfl
  have lim := (tendsto_const_nhds (x := J 1)).inner (𝕜 := ℂ) r
  unfold Uniform at h
  simp_rw [e, h] at lim
  exact tendsto_nhds_unique lim (dominated b t)

theorem Models.unique (a : Models τ F f x) (b : Models τ F g y) (h : Uniform τ F)
    (e : f =ᵐ[volume] g) : x = y := by
  have c := (a.congr e).sub b
  apply sub_eq_zero.mp
  apply τ.faithful
  rw [(c.adjoint.mul c).trace h]
  simp

theorem Models.belongs (a : Models τ F f x) (S : StarSubalgebra ℂ A)
    (hs : ∀ u, F u ∈ MomentClosure.close τ S) : x ∈ MomentClosure.close τ S := by
  obtain ⟨u,M,b,t,r⟩ := a
  apply (BoundedClosure.mem τ S).mpr
  exact isClosed_closure.mem_of_tendsto r (.of_forall fun n =>
    (BoundedClosure.mem τ S).mp (hs (u n)))

end
end Microstates.CircleModel
