import Microstates.SummandFree
import Mathlib.Algebra.Star.UnitaryStarAlgAut

/-! The summands may be conjugated independently by old unitaries.
Their new support projections need not be orthogonal. -/
namespace Microstates.RotateSummands
open CStarAbsorption CornerWord SummandFree
open scoped ComplexOrder
noncomputable section
variable {A M I : Type} [CStarAlgebra A] [PartialOrder A] [CStarAlgebra M]
    (τ : FaithfulTracialState A) (P : StarSubalgebra ℂ A) (f : I → M →ₗ[ℂ] A)
    (u : I → unitary A)

def aut (i : I) := Unitary.conjStarAlgAut ℂ A (u i)
def moved (i : I) := (aut u i).toAlgEquiv.toLinearEquiv.toLinearMap.comp (f i)

theorem trace (i : I) (x : A) :
    τ.positiveMap (aut u i x) = τ.positiveMap x := by
  change τ.positiveMap ((u i).val*x*star (u i).val) = _
  rw [τ.tracial,← mul_assoc,(u i).property.1,one_mul]

theorem back (i : I) (x : A) :
    τ.positiveMap ((aut u i).symm x) = τ.positiveMap x := by
  rw [← trace τ u i ((aut u i).symm x),StarAlgEquiv.apply_symm_apply]

omit [PartialOrder A] in
theorem contains (S : StarSubalgebra ℂ A) (hu : ∀ i, (u i).val ∈ S)
    (i : I) (x : M) : moved f u i x ∈ S ↔ f i x ∈ S := by
  constructor
  · intro hx
    have h : (aut u i).symm (aut u i (f i x)) ∈ S :=
      S.mul_mem (S.mul_mem (S.star_mem' (hu i)) hx) (hu i)
    rwa [StarAlgEquiv.symm_apply_apply] at h
  · intro hx
    exact S.mul_mem (S.mul_mem (hu i) hx) (S.star_mem' (hu i))

omit [PartialOrder A] in
theorem sub (hu : ∀ i, (u i).val ∈ P) (k : I) :
    rest P (moved f u) k ≤ rest P f k := by
  have hl : P ≤ rest P f k := fun _ h => StarAlgebra.subset_adjoin ℂ _ (Or.inl h)
  apply StarAlgebra.adjoin_le
  rintro x (h | ⟨i,ne,a,rfl⟩)
  · exact hl h
  · apply (contains f u _ (fun j => hl (hu j)) i a).mpr
    exact StarAlgebra.subset_adjoin ℂ _ (Or.inr ⟨i,ne,a,rfl⟩)

omit [PartialOrder A] in
theorem pull (hu : ∀ i, (u i).val ∈ P) (k : I) (b : Bool) (x : A)
    (hx : x ∈ compressed P (moved f u) k b) : (aut u k).symm x ∈ compressed P f k b := by
  cases b
  · obtain ⟨a,ha,rfl⟩ := hx
    have h : (u k).val ∈ rest P f k := StarAlgebra.subset_adjoin ℂ _ (Or.inl (hu k))
    refine ⟨(aut u k).symm a, (rest P f k).mul_mem
      ((rest P f k).mul_mem ((rest P f k).star_mem' h) (sub P f u hu k ha)) h,?_⟩
    change _ = (aut u k).symm (aut u k (f k 1)*a*aut u k (f k 1))
    rw [map_mul,map_mul,StarAlgEquiv.symm_apply_apply]
  · obtain ⟨a,rfl⟩ := hx
    exact ⟨a,((aut u k).symm_apply_apply _).symm⟩

theorem free (hu : ∀ i, (u i).val ∈ P) (k : I) (hf : Free τ (compressed P f k)) :
    Free τ (compressed P (moved f u) k) := by
  intro i x hx
  rw [← back τ u k x]
  apply hf (i := i)
  induction hx with
  | single i x h z => exact .single i _ (pull P f u hu k i x h) ((back τ u k x).trans z)
  | cons x h z ne _ ih =>
    rw [map_mul]
    exact .cons _ (pull P f u hu k _ x h) ((back τ u k x).trans z) ne ih

end
end Microstates.RotateSummands
