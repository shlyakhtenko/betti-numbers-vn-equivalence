import Microstates.ResidualCorners
import Microstates.CornerAverage
import Mathlib.Algebra.Star.UnitaryStarAlgAut

/-! Equal characters of finite group representations in an ICC group factor. -/
namespace Microstates.FiniteConjugacy
open scoped ComplexOrder Classical
open CStarAbsorption Complementation CanonicalTrace StageIdentification FreeICC
variable {G B : Type*} [Group G] [Group B] [Fintype B]
local instance (D : Type*) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type*) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)

set_option maxHeartbeats 2000000 in
theorem conjugate (icc : ∀ g : G, g ≠ 1 → (conjugates g).Infinite)
    (u v : B →* unitary (Alg G))
    (h : ∀ b, (state G).positiveMap (u b).val = (state G).positiveMap (v b).val) :
    ∃ V : unitary (Alg G), ∀ b, V.val * (u b).val = (v b).val * V.val := by
  obtain ⟨V,hv,he,hm⟩ := MaxIntertwiner.exists_max (groupVonNeumannAlgebra G) u v
  have hu : V ∈ unitary (Alg G) :=
    ResidualCorners.finish (state G).positiveMap.toLinearMap.toAddMonoidHom
      (state G).tracial (state G).faithful u v h V hv he hm (CornerAverage.exists_corner icc u v)
  exact ⟨⟨V,hu⟩,he⟩

set_option maxHeartbeats 1500000 in
noncomputable def rotate {K : Type*} [Group K] (e : Iso K G) (V : unitary (Alg G)) :
    Iso K G where
  e := e.e.trans (Unitary.conjStarAlgAut ℂ (Alg G) V)
  trace x := by
    change (state G).positiveMap (V.val * e.e x * star V.val) = _
    rw [(state G).tracial,← mul_assoc,V.property.1,one_mul]
    exact e.trace x

set_option maxHeartbeats 2000000 in
theorem align {K : Type*} [Group K] (icc : ∀ g : G, g ≠ 1 → (conjugates g).Infinite)
    (a : B →* K) (b : B →* G) (ha : Function.Injective a) (hb : Function.Injective b)
    (e : Iso K G) :
    ∃ f : Iso K G, ∀ i, f.e (regular K (a i)).val = (regular G (b i)).val := by
  have h (i : B) : (state G).positiveMap (rep e (a i)).val =
      (state G).positiveMap (regular G (b i)).val := by
    rw [character_rep,character]
    have h₁ : a i = 1 ↔ i = 1 := by rw [← map_one a,ha.eq_iff]
    have h₂ : b i = 1 ↔ i = 1 := by rw [← map_one b,hb.eq_iff]
    by_cases hi : i = 1
    · rw [if_pos (h₁.mpr hi),if_pos (h₂.mpr hi)]
    · rw [if_neg (mt h₁.mp hi),if_neg (mt h₂.mp hi)]
  obtain ⟨V,hv⟩ := conjugate icc ((rep e).comp a) ((regular G).comp b) h
  refine ⟨rotate e V,fun i => ?_⟩
  change V.val * ((rep e).comp a i).val * star V.val = _
  rw [hv,mul_assoc,V.property.2,mul_one]
  rfl

end Microstates.FiniteConjugacy
