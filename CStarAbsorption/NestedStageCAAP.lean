import CStarAbsorption.ComparisonStageInduction
import CStarAbsorption.CAAPTransportPullback

/-! Identity base and exact transport of CAAP between nested stage presentations. -/
namespace CStarAbsorption
set_option maxHeartbeats 800000
variable {C : Type*} [CStarAlgebra C]

theorem nestedStageEquiv_relative_comap (L N Q : StarSubalgebra ℂ C) (hLN : L ≤ N) :
    (((Q.comap N.subtype).comap (L.comap N.subtype).subtype).comap
      (nestedStarSubalgebraEquiv L N hLN : L →⋆ₐ[ℂ] L.comap N.subtype)) =
      Q.comap L.subtype := by
  ext a
  rfl

theorem relativeNormCAAPWithImplementation_nested_stage
    (τ : C → ℂ) (L N B Q R : StarSubalgebra ℂ C)
    [IsClosed (L : Set C)] [IsClosed (N : Set C)] (hLN : L ≤ N)
    (h : RelativeNormCAAPWithImplementation (fun a : L => τ a.val)
      (B.comap L.subtype) (Q.comap L.subtype) (R.comap L.subtype)) :
    RelativeNormCAAPWithImplementation (fun a : L.comap N.subtype => τ a.val.val)
      ((B.comap N.subtype).comap (L.comap N.subtype).subtype)
      ((Q.comap N.subtype).comap (L.comap N.subtype).subtype)
      ((R.comap N.subtype).comap (L.comap N.subtype).subtype) := by
  letI : IsClosed (L.comap N.subtype : Set N) :=
    (show IsClosed (L : Set C) from inferInstance).preimage continuous_subtype_val
  apply relativeNormCAAPWithImplementation_transport_comap
    (nestedStarSubalgebraEquiv L N hLN) (fun a : L => τ a.val)
    (fun a : L.comap N.subtype => τ a.val.val) (fun _ => rfl)
  exact h

theorem relativeNormCAAPWithImplementation_top (τ : C → ℂ) (Q R : StarSubalgebra ℂ C) :
    RelativeNormCAAPWithImplementation τ ⊤ Q R :=
  fun _F _hF _hFA z _η _ε _κ hη hε hκ =>
    ⟨StarAlgEquiv.refl, 1, fun _ => rfl, fun _ _ => rfl,
      fun _ _ => by simpa using hη,
      ⟨z, trivial, by simpa using hε⟩,
      by simp, by simp, by simpa using hκ, fun _ _ => by simp⟩

theorem finiteExtensionAlgebra_caap_zero (τ : C → ℂ)
    (B Q R : StarSubalgebra ℂ C) (X : ℕ → C) (hB : IsClosed (B : Set C)) :
    RelativeNormCAAPWithImplementation
      (fun a : finiteExtensionAlgebra B X 0 => τ a.val)
      (B.comap (finiteExtensionAlgebra B X 0).subtype)
      (Q.comap (finiteExtensionAlgebra B X 0).subtype)
      (R.comap (finiteExtensionAlgebra B X 0).subtype) := by
  letI := finiteExtensionAlgebra_isClosed B X 0
  have ht : B.comap (finiteExtensionAlgebra B X 0).subtype = ⊤ :=
    SetLike.ext fun (a : finiteExtensionAlgebra B X 0) =>
      iff_of_true ((congrArg (fun T : StarSubalgebra ℂ C => a.val ∈ T)
        (finiteExtensionAlgebra_zero B X hB)).mp a.property) trivial
  exact (congrArg (fun A : StarSubalgebra ℂ (finiteExtensionAlgebra B X 0) =>
    RelativeNormCAAPWithImplementation (fun a => τ a.val) A
      (Q.comap (finiteExtensionAlgebra B X 0).subtype)
      (R.comap (finiteExtensionAlgebra B X 0).subtype)) ht).mpr
        (relativeNormCAAPWithImplementation_top _ _ _)

end CStarAbsorption
