import Microstates.JointCornerWord
import Microstates.AttachmentModel

/-! Joint freeness of the compressed old algebra and the attached copies
in the common corner. -/
namespace Microstates.CommonFreeness
open CStarAbsorption CornerWord SummandFree JointCornerWord
open scoped ComplexOrder
noncomputable section
variable {A I M : Type} [CStarAlgebra A] [PartialOrder A] [CStarAlgebra M]
    (τ : FaithfulTracialState A) (P : StarSubalgebra ℂ A)
    (p : A) (f : I → M →ₗ[ℂ] A)

def sides : Option I → Set A
  | none => {x | ∃ a ∈ P, p*a*p = x}
  | some i => Set.range (f i)

def tags (s : Finset I) : Set (Option I) := {i | ∀ j, i = some j → j ∈ s}

omit [PartialOrder A] in
theorem closed (hp : p ∈ P) (he : p*p = p) (unit : ∀ i, f i 1 = p) (k : I)
    (x y : A) (hx : x ∈ compressed P f k false) (hy : y ∈ compressed P f k false) :
    x*y ∈ compressed P f k false := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,hb,rfl⟩ := hy
  have h : p ∈ rest P f k := StarAlgebra.subset_adjoin ℂ _ (Or.inl hp)
  refine ⟨a*p*b,(rest P f k).mul_mem ((rest P f k).mul_mem ha h) hb,?_⟩
  rw [unit]
  simp only [← mul_assoc]
  rw [mul_assoc (p*a) p p,he]

omit [PartialOrder A] in
theorem contained (unit : ∀ i, f i 1 = p) (mult : ∀ i x y, f i (x*y) = f i x * f i y)
    {s : Finset I} {k : I} (hk : k ∉ s) :
    ∀ j ∈ tags s, sides P p f j ⊆ compressed P f k false := by
  rintro (_|i) hi x hx
  · obtain ⟨a,ha,rfl⟩ := hx
    exact ⟨a,StarAlgebra.subset_adjoin ℂ _ (Or.inl ha),by rw [unit]⟩
  · obtain ⟨a,rfl⟩ := hx
    have ne : i ≠ k := fun h => hk (h ▸ hi i rfl)
    refine ⟨f i a,StarAlgebra.subset_adjoin ℂ _ (Or.inr ⟨i,ne,a,rfl⟩),?_⟩
    rw [unit k,← unit i,← mult,one_mul,← mult,mul_one]

theorem joint [Fintype I] (hp : p ∈ P) (he : p*p = p) (unit : ∀ i, f i 1 = p)
    (mult : ∀ i x y, f i (x*y) = f i x * f i y) (hf : ∀ i, Free τ (compressed P f i)) :
    Joint τ (sides P p f) Set.univ := by
  classical
  have aux (s : Finset I) : Joint τ (sides P p f) (tags s) := by
    induction s using Finset.induction_on with
    | empty =>
      intro i x hx
      have e {j : Option I} (h : j ∈ tags (∅ : Finset I)) : j = none := by
        cases j with
        | none => rfl
        | some a => exact (Finset.notMem_empty a (h a rfl)).elim
      cases hx with
      | single _ _ z => exact z
      | cons hi _ _ ne tail => exact (ne ((e hi).trans (e (first tail)).symm)).elim
    | @insert k s hk ih =>
      have e : tags (insert k s) = insert (some k) (tags s) := by
        ext i
        cases i <;> simp [tags]
      rw [e]
      exact insertFree ih (hf k) Set.Subset.rfl (contained P p f unit mult hk)
        (closed P p f hp he unit k)
  have e : tags (Finset.univ : Finset I) = Set.univ := by ext; simp [tags]
  rw [← e]
  exact aux _

end
end Microstates.CommonFreeness
