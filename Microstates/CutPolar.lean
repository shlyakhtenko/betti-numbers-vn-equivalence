import Microstates.PartialPolar
import Mathlib.Analysis.VonNeumannAlgebra.Basic

namespace Microstates.CutPolar
open VonNeumannAlgebra ContinuousLinearMap PartialPolar

structure Supports {A : Type*} [Ring A] [StarRing A] (D u : A) : Prop where
  partial_iso : u*star u*u = u
  source : D*(star u*u) = D
  target : u*star u*D = D
  right : ∀ a, D*a = 0 → u*a = 0
  left : ∀ a, a*D = 0 → a*u = 0

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => H →L[ℂ] H

theorem laws {D u : Op} (h : IsPolar D u) : Supports D u := by
  have hi : star u*u = D.kerᗮ.starProjection := h.initial
  have hf : u*star u = D.range.topologicalClosure.starProjection := h.final
  have hk (x : H) : D (x - D.kerᗮ.starProjection x) = 0 := by
    change x - D.kerᗮ.starProjection x ∈ D.ker
    simpa only [Submodule.orthogonal_orthogonal] using
      (Submodule.sub_starProjection_mem_orthogonal (K := D.kerᗮ) x)
  have hu : u*star u*u = u := by
    rw [mul_assoc,hi]
    apply ContinuousLinearMap.ext
    intro x
    exact (sub_eq_zero.mp (by simpa only [map_sub] using h.vanishes _ (hk x) :
      u x - u (D.kerᗮ.starProjection x) = 0)).symm
  refine ⟨hu,?_,?_,?_,?_⟩
  · rw [hi]
    apply ContinuousLinearMap.ext
    intro x
    exact (sub_eq_zero.mp (by simpa only [map_sub] using hk x :
      D x - D (D.kerᗮ.starProjection x) = 0)).symm
  · rw [hf]
    apply ContinuousLinearMap.ext
    intro x
    exact Submodule.starProjection_eq_self_iff.mpr
      (D.range.le_topologicalClosure ⟨x,rfl⟩)
  · intro a ha
    exact ContinuousLinearMap.ext (fun x => h.vanishes _ (DFunLike.congr_fun ha x))
  · intro a ha
    have he : D.range.topologicalClosure ≤ a.ker := by
      apply D.range.topologicalClosure_minimal _ a.isClosed_ker
      rintro _ ⟨x,rfl⟩
      exact DFunLike.congr_fun ha x
    rw [← hu,hf]
    exact ContinuousLinearMap.ext (fun x =>
      he (D.range.topologicalClosure.starProjection_apply_mem (u x)))

theorem inside (N : VonNeumannAlgebra H) {D : Op} (hdN : D ∈ N) :
    ∃ u ∈ N, Supports D u := by
  obtain ⟨u,h⟩ := exists_polar D
  have hm : u ∈ N := by
    rw [← commutant_commutant N,mem_commutant_iff]
    intro a ha
    have hd := mem_commutant_iff.mp ha _ hdN
    have hs := mem_commutant_iff.mp ha _ (star_mem hdN)
    have hc : Commute (star D*D) a := Commute.mul_left hs hd
    exact ContinuousLinearMap.ext (fun x => (h.intertwine hc
      (fun y => DFunLike.congr_fun hd y) x).symm)
  exact ⟨u,hm,laws h⟩

theorem obtainPolar (N : VonNeumannAlgebra H) (D : N.toStarSubalgebra)
    (L : VonNeumannAlgebra H) (hl : L ≤ N) (hd : D.val ∈ L) :
    ∃ u : N.toStarSubalgebra, u.val ∈ L ∧ Supports D u := by
  obtain ⟨u,hu,l⟩ := inside L hd
  exact ⟨⟨u,hl hu⟩,hu,Subtype.ext l.partial_iso,Subtype.ext l.source,Subtype.ext l.target,
    fun a ha => Subtype.ext (l.right a.val (congrArg Subtype.val ha)),
    fun a ha => Subtype.ext (l.left a.val (congrArg Subtype.val ha))⟩

end Microstates.CutPolar
