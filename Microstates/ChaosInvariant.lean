import Microstates.ChaosShift
import Microstates.ChaosPast
import Microstates.ChaosDefect

namespace Microstates.ChaosInvariant
open CStarAbsorption ChaosWord ChaosParseval
open scoped ComplexOrder
noncomputable section
variable {A I : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A) {S : ℝ → I → A} {D : StarSubalgebra ℂ A}
    (R : ℝ → I → D) (e : ∀ a i, (R a i).val = S a i)
    (α : D ≃⋆ₐ[ℂ] D) (tr : ∀ x : D, τ.positiveMap (α x).val = τ.positiveMap x.val)
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)

include tr in
theorem norm_eq (x : D) : ‖J (α x).val‖ = ‖J x.val‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← RotationCauchy.sq,← RotationCauchy.sq]
  have h := tr (star x * x)
  rw [map_mul,map_star] at h
  exact congrArg Complex.re h

include e tr

theorem residual (f : I → I) (h : ∀ a ≥ 0, ∀ i, α (R a i) = R a (f i))
    (t : ℝ) (n : ℕ) (x : D) :
    ‖J (α x).val - proj J (layer S t n) (J (α x).val)‖ ≤
      ‖J x.val - proj J (layer S t n) (J x.val)‖ := by
  let K := ((layer S t n).map J).topologicalClosure
  have hm : proj J (layer S t n) (J x.val) ∈ K := K.starProjection_apply_mem _
  change proj J (layer S t n) (J x.val) ∈ closure (((layer S t n).map J) : Set (TraceHilbert (faithfulTraceOfState τ))) at hm
  refine closure_minimal (s := ((layer S t n).map J : Set (TraceHilbert (faithfulTraceOfState τ))))
    (t := {z | ‖J (α x).val - K.starProjection (J (α x).val)‖ ≤ ‖J x.val - z‖})
    ?_ (isClosed_le continuous_const (continuous_const.sub continuous_id).norm) hm
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨y,rfl,hy⟩ := ChaosShift.lift R e α f h hu
  have hmem : J (α y).val ∈ K := Submodule.le_topologicalClosure _ ⟨_,hy,rfl⟩
  change ‖J (α x).val - K.starProjection (J (α x).val)‖ ≤ ‖J x.val - J y.val‖
  have eq := norm_eq τ α tr (x-y)
  rw [map_sub] at eq
  change ‖J ((α x).val - (α y).val)‖ = ‖J (x.val - y.val)‖ at eq
  rw [map_sub,map_sub] at eq
  rw [← eq, Submodule.starProjection_minimal]
  exact ciInf_le (f := fun z : K => ‖J (α x).val - z.val‖) (by
    refine ⟨0, ?_⟩; rintro _ ⟨z,rfl⟩; exact norm_nonneg _) ⟨_,hmem⟩

theorem invariant (f : I ≃ I) (h : ∀ a ≥ 0, ∀ i, α (R a i) = R a (f i))
    (t : ℝ) (n : ℕ) (x : D) (hx : ‖J x.val‖ = 1) :
    energy J (layer S t n) (J (α x).val) = energy J (layer S t n) (J x.val) := by
  have htr (y : D) : τ.positiveMap (α.symm y).val = τ.positiveMap y.val := by
    simpa using (tr (α.symm y)).symm
  have hi (a : ℝ) (ha : 0 ≤ a) (i : I) : α.symm (R a i) = R a (f.symm i) := by
    have hh := congrArg α.symm (h a ha (f.symm i))
    rw [α.symm_apply_apply,f.apply_symm_apply] at hh
    exact hh.symm
  have g := residual τ R e α.symm htr f.symm hi t n (α x)
  rw [α.symm_apply_apply] at g
  have k := congrArg (· ^ 2) (le_antisymm (residual τ R e α tr f h t n x) g)
  dsimp only at k
  rw [ChaosDefect.difference J _ _ ((norm_eq τ α tr x).trans hx),
    ChaosDefect.difference J _ _ hx] at k
  exact sub_right_inj.mp k

theorem quotient {G : Type} [Group G] (V : G → D) (g h : G)
    (hu : V h ∈ unitary D) (hv : ∀ k, V (h*k) = V h * α (V k))
    (f : I ≃ I) (hf : ∀ a ≥ 0, ∀ i, α (R a i) = R a (f i))
    (t : ℝ) (n : ℕ) (hx : ‖J (V (h⁻¹*g)).val‖ = 1) :
    energy J (layer S t n) (J (star (V h) * V g).val) =
    energy J (layer S t n) (J (V (h⁻¹*g)).val) := by
  have hh := hv (h⁻¹*g)
  rw [mul_inv_cancel_left] at hh
  have he : star (V h) * V g = α (V (h⁻¹*g)) :=
    (congrArg (star (V h) * ·) hh).trans
      (by rw [← mul_assoc, (Unitary.mem_iff.mp hu).1, one_mul])
  rw [he]
  exact invariant τ R e α tr f hf t n _ hx

end
end Microstates.ChaosInvariant
