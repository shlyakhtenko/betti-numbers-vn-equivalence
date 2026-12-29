import Microstates.CornerWord

/-! Reduced words between orthogonal corners. No commutativity of the old
algebra, equal weights, or group realization is required. -/
namespace Microstates.CornerPath
open CStarAbsorption CornerWord
open scoped ComplexOrder
noncomputable section
variable {A I : Type} [CStarAlgebra A] [PartialOrder A]
    {τ : FaithfulTracialState A}
local notation "trc" => τ.positiveMap

structure Family (τ : FaithfulTracialState A) (I : Type) where
  P : StarSubalgebra ℂ A
  p : I → A
  N : I → Submodule ℂ A
  old : ∀ i, p i ∈ P
  unit : ∀ i, p i ∈ N i
  weight : ∀ i, τ.positiveMap (p i) ≠ 0
  orth : ∀ i j, i ≠ j → p i * p j = 0
  supp : ∀ i x, x ∈ N i → p i * x = x ∧ x * p i = x
  mult : ∀ i x y, x ∈ N i → y ∈ N i → x*y ∈ N i
  adj : ∀ i x, x ∈ N i → star x ∈ N i

variable (F : Family τ I) (k : I)

def letters : Bool → Set A
  | false => {x | x ∈ F.P ∧ ∃ i, F.p i * x = x}
  | true => {x | ∃ i, x ∈ F.N i}

def Block (i j : I) (x : A) := x ∈ F.P ∧ F.p i*x = x ∧ x*F.p j = x

inductive Path : I → Bool → A → Prop
  | last {i x} (h : Block F i k x) (z : trc x = 0) : Path i false x
  | old {i j x y} (h : Block F i j x) (z : trc x = 0)
      (tail : Path j true y) : Path i false (x*y)
  | fresh {i x y} (ne : i ≠ k) (h : x ∈ F.N i) (z : trc x = 0)
      (tail : Path i false y) : Path i true (x*y)

def normal (i : I) : Submodule ℂ A :=
  Submodule.span ℂ {x | (i = k ∧ x = F.p k) ∨ ∃ b, Path F k i b x}

variable {F k} {i j l : I} {b : Bool} {x y : A}

theorem join (h : Block F i j x) (g : Block F j l y) : Block F i l (x*y) :=
  ⟨F.P.mul_mem h.1 g.1,by rw [← mul_assoc,h.2.1],by rw [mul_assoc,g.2.2]⟩

theorem alternate (h : Path F k i b x) : Alternating τ (letters F) b x := by
  induction h with
  | last h z => exact .single false _ ⟨h.1,_,h.2.1⟩ z
  | old h z _ ih => exact .cons (i := false) _ ⟨h.1,_,h.2.1⟩ z (by decide) ih
  | fresh _ h z _ ih => exact .cons (i := true) _ ⟨_,h⟩ z (by decide) ih

theorem support (h : Path F k i b x) : F.p i*x = x := by
  cases h with
  | last h _ => exact h.2.1
  | old h _ _ => rw [← mul_assoc,h.2.1]
  | fresh _ h _ _ => rw [← mul_assoc,(F.supp _ _ h).1]

theorem mem (h : Path F k i b x) : x ∈ normal F k i :=
  Submodule.subset_span (Or.inr ⟨b,h⟩)

theorem base (F : Family τ I) (k : I) : F.p k ∈ normal F k k :=
  Submodule.subset_span (Or.inl ⟨rfl,rfl⟩)

theorem center (F : Family τ I) (i : I) (x : A) :
    trc (x - (trc x / trc (F.p i)) • F.p i) = 0 := by
  rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ (F.weight i),sub_self]

theorem off (h : Block F i j x) (ne : i ≠ j) : trc x = 0 := by
  calc
    _ = trc (x * F.p j) := by rw [h.2.2]
    _ = trc (F.p j * x) := τ.tracial _ _
    _ = trc (F.p j * (F.p i * x)) := by rw [h.2.1]
    _ = 0 := by rw [← mul_assoc,F.orth _ _ ne.symm,zero_mul,map_zero]

end
end Microstates.CornerPath
