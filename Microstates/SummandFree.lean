import Microstates.PathFreeness

/-! A common interface for compressed factors and ordinary free products. -/
namespace Microstates.SummandFree
open CornerPath
open CStarAbsorption CornerWord
open scoped ComplexOrder
noncomputable section
variable {A I : Type} [CStarAlgebra A] [PartialOrder A]
    {τ : FaithfulTracialState A}
local notation "trc" => τ.positiveMap
variable {M : Type} [CStarAlgebra M] (P : StarSubalgebra ℂ A)
    (f : I → M →ₗ[ℂ] A)

def rows : Bool → Set A
  | false => {x | x ∈ P ∧ ∃ i, f i 1 * x = x}
  | true => {x | ∃ i, x ∈ Set.range (f i)}

def rest (k : I) := StarAlgebra.adjoin ℂ {x | x ∈ P ∨ ∃ i, i ≠ k ∧ x ∈ Set.range (f i)}

def compressed (k : I) : Bool → Set A
  | false => {x | ∃ a ∈ rest P f k, f k 1 * a * f k 1 = x}
  | true => Set.range (f k)

theorem separate [Fintype I] (hp : ∀ i, f i 1 ∈ P)
    (hw : ∀ i, trc (f i 1) ≠ 0) (ho : ∀ i j, i ≠ j → f i 1 * f j 1 = 0)
    (hm : ∀ i x y, f i (x*y) = f i x * f i y)
    (hs : ∀ i x, f i (star x) = star (f i x))
    (one : ∑ i, f i 1 = 1) (hf : Free τ (rows P f)) (k : I) :
    Free τ (compressed P f k) := by
  let F : Family τ I := {
    P := P
    p := fun i => f i 1
    N := fun i => LinearMap.range (f i)
    old := hp
    unit := fun i => ⟨1,rfl⟩
    weight := hw
    orth := ho
    supp := by
      rintro i _ ⟨x,rfl⟩
      exact ⟨by rw [← hm,one_mul],by rw [← hm,mul_one]⟩
    mult := by
      rintro i _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
      exact ⟨x*y,hm i x y⟩
    adj := by
      rintro i _ ⟨x,rfl⟩
      exact ⟨star x,hs i x⟩ }
  have e : letters F = rows P f := by funext b; cases b <;> rfl
  have d : PathFreeness.pair F k = compressed P f k := by funext b; cases b <;> rfl
  rw [← d]
  exact PathFreeness.free F k one (e.symm ▸ hf)

end
end Microstates.SummandFree
