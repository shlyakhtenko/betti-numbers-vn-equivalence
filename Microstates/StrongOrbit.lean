import Microstates.FiniteOrbitClosure

namespace Microstates.StrongOrbit
open FiniteOrbitClosure WithLp
open scoped InnerProductSpace
noncomputable section
variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Fintype F] (S : StarSubalgebra ℂ (H →L[ℂ] H))
local notation "W" => PiLp 2 (fun _ : F => H)
local notation "Op" => (H →L[ℂ] H)

def orbit (v : W) : Submodule ℂ W :=
  LinearMap.range ({
    toFun := fun T : S => diag T.val v
    map_add' := fun _ _ => PiLp.ext fun _ => rfl
    map_smul' := fun _ _ => PiLp.ext fun _ => rfl } : S →ₗ[ℂ] W)

theorem density (v : W) {x : Op} (hx : x ∈ Set.centralizer (Set.centralizer (S : Set Op))) :
    diag x v ∈ (orbit S v).topologicalClosure := by
  have h (T : Op) (hT : T ∈ S) (w : W) (hw : w ∈ (orbit S v).topologicalClosure) :
      diag T w ∈ (orbit S v).topologicalClosure := by
    have hc : Continuous (diag T : W → W) :=
      (PiLp.continuous_toLp 2 (fun _ : F => H)).comp
        (continuous_pi fun i => T.continuous.comp (PiLp.continuous_apply 2 (fun _ : F => H) i))
    apply closure_minimal (t := (diag T) ⁻¹' ((orbit S v).topologicalClosure : Set W))
      _ ((orbit S v).isClosed_topologicalClosure.preimage hc) hw
    rintro _ ⟨a,rfl⟩
    exact (orbit S v).le_topologicalClosure ⟨(⟨T,hT⟩ : S)*a,rfl⟩
  exact invariant S _ h hx v ((orbit S v).le_topologicalClosure ⟨1,rfl⟩)

theorem cycle (ξ : H) {x y : Op}
    (hx : x ∈ Set.centralizer (Set.centralizer (S : Set Op)))
    (tr : ∀ T ∈ S, ⟪ξ,T (y ξ)⟫_ℂ = ⟪ξ,y (T ξ)⟫_ℂ) :
    ⟪ξ,x (y ξ)⟫_ℂ = ⟪ξ,y (x ξ)⟫_ℂ := by
  let v := toLp 2 (fun i : Bool => if i then y ξ else ξ)
  let D : Set (PiLp 2 (fun _ : Bool => H)) :=
    {w | ⟪ξ,w true⟫_ℂ = ⟪ξ,y (w false)⟫_ℂ}
  have hc : IsClosed D :=
    isClosed_eq (continuous_const.inner (PiLp.continuous_apply 2 _ true))
      (continuous_const.inner (y.continuous.comp (PiLp.continuous_apply 2 _ false)))
  have hs : (orbit S v : Set _) ⊆ D := by
    rintro _ ⟨a,rfl⟩
    exact tr _ a.property
  exact closure_minimal hs hc (density S v hx)

end
end Microstates.StrongOrbit
