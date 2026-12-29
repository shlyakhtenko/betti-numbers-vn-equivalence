import Microstates.BasisAverage

/-! Arbitrary finite-dimensional tracial bases in ICC group factors. -/
namespace Microstates.BaseConjugacy
open CStarAbsorption Complementation CanonicalTrace StageIdentification FreeICC
  FiniteTraceBasis BasisAverage
open scoped ComplexOrder Classical
noncomputable section
variable {G C : Type} [Group G] [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    [FiniteDimensional ℂ C] (γ : FaithfulTracialState C)
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)

variable (icc : ∀ g : G, g ≠ 1 → (conjugates g).Infinite)
    (u v : C →⋆ₐ[ℂ] Alg G)
set_option maxHeartbeats 2400000
include γ icc

theorem residual (p q : Alg G) (hp : p*p=p) (hq : q*q=q) (hs : star p = p)
    (hc : ∀ b : unitary C, u b.val * p = p * u b.val)
    (hd : ∀ b : unitary C, v b.val * q = q * v b.val)
    (he : ∀ b : unitary C, (state G).positiveMap (star (v b.val * q)) =
      (state G).positiveMap (star (u b.val * p)))
    (hn : (state G).positiveMap p ≠ 0) :
    ∃ r : Alg G, r ≠ 0 ∧ q*r = r ∧ r*p = r ∧
      ∀ b : unitary C, v b.val*r = r*u b.val := by
  obtain ⟨n,e,h⟩ := exists_basis γ
  obtain ⟨i,hi⟩ := nonzero u (state G).positiveMap.toLinearMap γ h p hs hn
  obtain ⟨g,hg⟩ := TraceDetect.detect icc (fun j => star (u (e j)*p))
    (fun j => star (v (e j)*q))
    (fun j => coefficients u v (state G).positiveMap.toLinearMap p q he (e j)) i hi
  let x := q * (regular G g).val * p
  have eq (j) : star (star (v (e j)*q)) * (regular G g).val * star (u (e j)*p) =
      v (e j) * x * star (u (e j)) := by
    simp only [x,star_star,star_mul,hs,mul_assoc]
  simp_rw [eq] at hg
  obtain ⟨hl,hr⟩ := supports u v e p q (regular G g).val hp hq hs hc hd
  exact ⟨average u v e x,hg,hl,hr,fun b => intertwine γ u v h x b.val⟩

theorem conjugate (ht : ∀ a, (state G).positiveMap (u a) = (state G).positiveMap (v a)) :
    ∃ V : unitary (Alg G), ∀ a, V.val * u a * star V.val = v a := by
  obtain ⟨V,hv,he,hm⟩ := MaxIntertwiner.exists_max (groupVonNeumannAlgebra G) (units u) (units v)
  have hu : V ∈ unitary (Alg G) :=
    ResidualCorners.finish (state G).positiveMap.toLinearMap.toAddMonoidHom
      (state G).tracial (state G).faithful (units u) (units v) (fun b => ht b.val)
      V hv he hm (residual γ icc u v)
  refine ⟨⟨V,hu⟩,?_⟩
  intro a
  have e := BasisAverage.extend v u V (fun b => (he b).symm) a
  change V * u a * star V = v a
  exact (congrArg (fun z : Alg G => z * star V) e.symm).trans
    ((mul_assoc (v a) V (star V)).trans ((congrArg (fun z : Alg G => v a * z) hu.2).trans (mul_one _)))

theorem align {H : Type} [Group H] (e : Iso H G) (l : C →⋆ₐ[ℂ] Alg H)
    (ht : ∀ a, (state H).positiveMap (l a) = (state G).positiveMap (v a)) :
    ∃ f : Iso H G, ∀ a, f.e (l a) = v a := by
  obtain ⟨V,hV⟩ := conjugate γ icc ((e.e : Alg H →⋆ₐ[ℂ] Alg G).comp l) v
    (fun a => (e.trace _).trans (ht a))
  exact ⟨FiniteConjugacy.rotate e V,hV⟩

end
end Microstates.BaseConjugacy
