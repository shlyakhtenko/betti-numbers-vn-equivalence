import Microstates.RegularCopy
import Microstates.FibreUnitary
import Microstates.JonesDistance

/-! Trace-preserving embedding by the twisted shifts in Lemma 3.2.
The regular crossed product acts on ℓ²(G,H). Its canonical generators are
the shifts and diagonal operators with k-th fibre π(α_{k⁻¹}(a)).
A diagonal change of basis realizes the twisted shifts as an amplification. -/
namespace Microstates.CrossedEmbedding

open Complementation Fubini FibreUnitary RegularCopy
noncomputable section
variable {G I A : Type*} [Group G] [CStarAlgebra A]
  (π : A →⋆ₐ[ℂ] (GroupHilbert I →L[ℂ] GroupHilbert I))
  (α : G →* A ≃⋆ₐ[ℂ] A)
  {V : G → A} (hu : ∀ g, V g ∈ unitary A)
local notation "D" => Fibres G I
local notation "B" => (D →L[ℂ] D)

def basis (k : G) : GroupHilbert I ≃ₗᵢ[ℂ] GroupHilbert I :=
  Unitary.linearIsometryEquiv ⟨π (α k⁻¹ (V k)), by
    rw [Unitary.mem_iff]
    have hh := Unitary.mem_iff.mp (hu k)
    simp only [← map_star, ← map_mul, hh.1, hh.2, map_one, and_self]⟩

theorem basis_apply (k : G) (x : GroupHilbert I) :
    basis π α hu k x = π (α k⁻¹ (V k)) x := rfl

variable (hv : ∀ g h, V (g * h) = V g * α g (V h))
include hv

theorem transport (g k : G) (x : GroupHilbert I) :
    basis π α hu k x = π (α k⁻¹ (V g)) (basis π α hu (g⁻¹ * k) x) := by
  have e := hv g (g⁻¹ * k)
  rw [mul_inv_cancel_left] at e
  rw [basis_apply, basis_apply]
  conv_lhs => rw [e, map_mul, map_mul, ContinuousLinearMap.mul_apply]
  rw [mul_inv_rev, inv_inv, map_mul]
  rfl

theorem shift (g : G) (x : D) (k : G) :
    regularMap (transform (basis π α hu)) (leftRegularOperator g) x k =
      π (α k⁻¹ (V g)) (x (g⁻¹ * k)) := by
  rw [copy_apply, transform_apply, transport π α hu hv g]
  congr 1
  exact (basis π α hu (g⁻¹ * k)).apply_symm_apply (x (g⁻¹ * k))

theorem vacuum [DecidableEq I] (i : I) :
    transform (basis π α hu) (lp.single 2 i (groupDelta (1 : G))) =
      swap I G (lp.single 2 i (groupDelta (1 : G))) := by
  classical
  apply lp.ext
  funext k
  rw [transform_apply]
  by_cases hk : k = 1
  · subst k
    rw [basis_apply, JonesDistance.at_one hu hv, map_one, map_one, ContinuousLinearMap.one_apply]
  · have hz : swap I G (lp.single 2 i (groupDelta (1 : G))) k = 0 := by
      apply lp.ext
      funext j
      rw [swap_apply]
      by_cases hj : j = i
      · subst j
        rw [lp.single_apply_self, groupDelta_eq_single, lp.single_apply_ne _ _ _ hk]
        rfl
      · rw [lp.single_apply_ne _ _ _ hj]
        rfl
    rw [hz, map_zero]

def shiftOp (I : Type*) (g : G) : Fibres G I →L[ℂ] Fibres G I :=
  regularMap (swap I G) (leftRegularOperator g)

omit hv in
theorem shiftOp_apply (g : G) (x : D) (k : G) :
    shiftOp I g x k = x (g⁻¹ * k) := rfl

/-- Concrete regular covariant representation of the base algebra
and the shifts, inside any von Neumann algebra containing them. -/
structure Contains (π : A →⋆ₐ[ℂ] (GroupHilbert I →L[ℂ] GroupHilbert I))
    (α : G →* A ≃⋆ₐ[ℂ] A) (M : VonNeumannAlgebra (Fibres G I)) : Prop where
  shift_mem : ∀ g : G, shiftOp I g ∈ M
  diag_mem : ∀ a : A, ∃ T ∈ M, ∀ (x : Fibres G I) k, T x k = π (α k⁻¹ a) (x k)

variable {M : VonNeumannAlgebra (Fibres G I)}

theorem twisted_mem (h : Contains π α M) (g : G) :
    regularMap (transform (basis π α hu)) (leftRegularOperator g) ∈ M := by
  obtain ⟨T,hT,ht⟩ := h.diag_mem (V g)
  have he : regularMap (transform (basis π α hu)) (leftRegularOperator g) =
      T * shiftOp I g := by
    apply ContinuousLinearMap.ext
    intro x
    apply lp.ext
    funext k
    rw [shift π α hu hv, ContinuousLinearMap.mul_apply, ht, shiftOp_apply]
  exact he.symm ▸ M.mul_mem hT (h.shift_mem g)

def vacuumVector [DecidableEq I] (G : Type*) [Group G] (i : I) : Fibres G I :=
  swap I G (lp.single 2 i (groupDelta (1 : G)))

include hu in
/-- The twisted shifts extend to a unital injective star homomorphism on L(G)
preserving the canonical vector trace, with no amenability assumption. -/
theorem exists_embedding [DecidableEq I] (i : I) (h : Contains π α M) :
    ∃ Φ : (groupVonNeumannAlgebra G).toStarSubalgebra →⋆ₐ[ℂ] M.toStarSubalgebra,
      Function.Injective Φ ∧
      (∀ g : G, ∀ (x : D) k,
        (Φ ⟨leftRegularOperator g, leftRegularOperator_mem_groupVonNeumann g⟩).val x k =
          π (α k⁻¹ (V g)) (x (g⁻¹ * k))) ∧
      (∀ T, inner ℂ (vacuumVector G i) ((Φ T).val (vacuumVector G i)) =
        T.val (groupDelta 1) 1) := by
  letI : Nonempty I := ⟨i⟩
  let e := transform (basis π α hu)
  have hm := twisted_mem π α hu hv h
  refine ⟨embedding e hm, embedding_injective e hm, shift π α hu hv, ?_⟩
  intro T
  have hvac : vacuumVector G i = e (lp.single 2 i (groupDelta (1 : G))) :=
    (vacuum π α hu hv i).symm
  rw [hvac]
  exact RegularCopy.trace e i T.val

end
end Microstates.CrossedEmbedding
