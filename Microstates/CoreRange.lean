import Microstates.FactorShear
import Microstates.SpatialFlow

namespace Microstates.CoreRange
open CanonicalTrace NielsenShear CStarAbsorption Complementation Monoid.Coprod FactorShear
noncomputable section
variable {G A : Type*} [Group G] [CStarAlgebra A]
    (i : A →⋆ₐ[ℂ] (groupVonNeumannAlgebra (Joint G)).toStarSubalgebra)

theorem covers (old : ∀ g : G, ∃ x, i x = unit (inl g))
    (new : ∀ j, ∃ x, i x = unit (fresh j)) (g : Joint G) : ∃ x, i x = unit g := by
  let H : Subgroup (Joint G) := {
    carrier := {g | ∃ x, i x = unit g}
    one_mem' := ⟨1,by rw [map_one,unit,map_one]; rfl⟩
    mul_mem' := by
      intro a b ha hb
      obtain ⟨x,hx⟩ := ha
      obtain ⟨y,hy⟩ := hb
      exact ⟨x*y,by rw [map_mul,hx,hy,unit_mul]⟩
    inv_mem' := by
      intro a ha
      obtain ⟨x,hx⟩ := ha
      exact ⟨star x,by rw [map_star,hx,unit,unit,map_inv]; rfl⟩ }
  have h : (⊤ : Subgroup (FreeGroup (Fin 3))) ≤ H.comap inr := by
    rw [← FreeGroup.closure_range_of,Subgroup.closure_le]
    rintro _ ⟨j,rfl⟩
    exact new j
  change g ∈ H
  exact Monoid.Coprod.induction_on g old (fun a => h (Subgroup.mem_top a)) (fun _ _ => H.mul_mem)

end
end Microstates.CoreRange
