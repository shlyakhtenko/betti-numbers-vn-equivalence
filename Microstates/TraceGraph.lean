import Microstates.ClosedRotation

namespace Microstates.TraceGraph
open CStarAbsorption Filter
open scoped ComplexOrder Topology
noncomputable section
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {τ : FaithfulTracialState A} {S : StarSubalgebra ℂ A} {f : S →⋆ₐ[ℂ] A}
    {x y z w : A}
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)

def Maps (f : S →⋆ₐ[ℂ] A) (x y : A) := ∃ a : S, a.val = x ∧ f a = y

section
omit [PartialOrder A] [StarOrderedRing A]
theorem one (f : S →⋆ₐ[ℂ] A) : Maps f 1 1 := ⟨1,rfl,map_one f⟩
theorem zero (f : S →⋆ₐ[ℂ] A) : Maps f 0 0 := ⟨0,rfl,map_zero f⟩

theorem Maps.unique (h : Maps f x y) (k : Maps f x z) : y = z := by
  obtain ⟨a,rfl,rfl⟩ := h
  obtain ⟨b,e,rfl⟩ := k
  exact congrArg f (Subtype.ext e.symm)

theorem Maps.adj (h : Maps f x y) : Maps f (star x) (star y) := by
  obtain ⟨a,rfl,rfl⟩ := h
  exact ⟨star a,rfl,map_star f a⟩

theorem Maps.smul (h : Maps f x y) (c : ℂ) : Maps f (c • x) (c • y) := by
  obtain ⟨a,rfl,rfl⟩ := h
  exact ⟨c • a,rfl,map_smul f c a⟩

theorem Maps.add (h : Maps f x y) (k : Maps f z w) : Maps f (x+z) (y+w) := by
  obtain ⟨a,rfl,rfl⟩ := h
  obtain ⟨b,rfl,rfl⟩ := k
  exact ⟨a+b,rfl,map_add f a b⟩

theorem Maps.sub (h : Maps f x y) (k : Maps f z w) : Maps f (x-z) (y-w) := by
  obtain ⟨a,rfl,rfl⟩ := h
  obtain ⟨b,rfl,rfl⟩ := k
  exact ⟨a-b,rfl,map_sub f a b⟩

theorem Maps.mul (h : Maps f x y) (k : Maps f z w) : Maps f (x*z) (y*w) := by
  obtain ⟨a,rfl,rfl⟩ := h
  obtain ⟨b,rfl,rfl⟩ := k
  exact ⟨a*b,rfl,map_mul f a b⟩

end
theorem Maps.trace (h : Maps f x y) (tr : ∀ a : S, τ.positiveMap (f a) = τ.positiveMap a.val) :
    τ.positiveMap y = τ.positiveMap x := by
  obtain ⟨a,rfl,rfl⟩ := h
  exact tr a

theorem Maps.distance (h : Maps f x y) (k : Maps f z w)
    (tr : ∀ a : S, τ.positiveMap (f a) = τ.positiveMap a.val) :
    dist (J y) (J w) = dist (J x) (J z) := by
  have d := h.sub k
  have e := (d.adj.mul d).trace tr
  rw [dist_eq_norm,dist_eq_norm,← map_sub,← map_sub]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← RotationCauchy.sq,← RotationCauchy.sq]
  exact congrArg Complex.re e

end
end Microstates.TraceGraph
