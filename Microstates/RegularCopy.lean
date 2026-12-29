import Microstates.Amplification

/-! Copies of L(G) supplied by a multiple of the left regular
representation. The trace is evaluated on the identity vector of one copy. -/
namespace Microstates.RegularCopy

open Fubini Amplification Complementation
noncomputable section

variable {G I K : Type*} [Group G] [NormedAddCommGroup K]
  [InnerProductSpace ℂ K] [CompleteSpace K]
local notation "H" => GroupHilbert G
local notation "B" => (H →L[ℂ] H)

variable (e : Fibres I G ≃ₗᵢ[ℂ] K)

def regularMap : B →⋆ₐ[ℂ] (K →L[ℂ] K) :=
  StarAlgHom.comp (e.conjStarAlgEquiv : (Fibres I G →L[ℂ] Fibres I G) →⋆ₐ[ℂ] (K →L[ℂ] K)) (amplify I)

omit [Group G] in
theorem copy_apply (T : B) (x : K) : regularMap e T x = e (amplify I T (e.symm x)) := rfl

omit [Group G] in
theorem injective [Nonempty I] : Function.Injective (regularMap e) :=
  e.conjStarAlgEquiv.injective.comp Amplification.injective

variable {M : VonNeumannAlgebra K}

theorem mem (h : ∀ g : G, regularMap e (leftRegularOperator g) ∈ M)
    {T : B} (hT : T ∈ groupVonNeumannAlgebra G) : regularMap e T ∈ M := by
  rw [← M.commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]
  intro U hU
  apply e.conjStarAlgEquiv.symm.injective
  have he (a : B) : e.conjStarAlgEquiv.symm.toRingEquiv (regularMap e a) = amplify I a :=
    e.conjStarAlgEquiv.symm_apply_apply _
  rw [map_mul, map_mul, he]
  symm
  refine Amplification.commute hT (fun g => ?_)
  have hp := congrArg e.conjStarAlgEquiv.symm.toRingEquiv
    ((VonNeumannAlgebra.mem_commutant_iff.mp hU) _ (h g))
  rwa [map_mul, map_mul, he] at hp

def embedding (h : ∀ g : G, regularMap e (leftRegularOperator g) ∈ M) :
    (groupVonNeumannAlgebra G).toStarSubalgebra →⋆ₐ[ℂ] M.toStarSubalgebra where
  toFun T := ⟨regularMap e T.val, mem e h T.property⟩
  map_zero' := Subtype.ext (map_zero (regularMap e))
  map_one' := Subtype.ext (map_one (regularMap e))
  map_add' _ _ := Subtype.ext (map_add (regularMap e) _ _)
  map_mul' _ _ := Subtype.ext (map_mul (regularMap e) _ _)
  commutes' z := Subtype.ext ((regularMap e).commutes z)
  map_star' _ := Subtype.ext (map_star (regularMap e) _)

theorem embedding_injective [Nonempty I] (h : ∀ g : G, regularMap e (leftRegularOperator g) ∈ M) :
    Function.Injective (embedding e h) :=
  fun _ _ he => Subtype.ext (injective e (congrArg Subtype.val he))

theorem trace [DecidableEq I] (i : I) (T : B) :
    let v : K := e (lp.single 2 i (groupDelta (1 : G)))
    inner ℂ v (regularMap e T v) = T (groupDelta 1) 1 := by
  dsimp only
  rw [copy_apply, e.symm_apply_apply, e.inner_map_map, lp.inner_single_left,
    coord, lp.single_apply_self, groupDelta_inner]

end
end Microstates.RegularCopy
