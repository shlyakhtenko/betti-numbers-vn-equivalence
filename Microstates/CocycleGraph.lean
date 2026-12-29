import Mathlib.Algebra.TrivSqZeroExt.Basic
import Microstates.DerivationDescent

namespace Microstates.CocycleGraph
open TrivSqZeroExt Complementation FreeComplements RealCocycle CocycleDerivative
noncomputable section
variable {G A : Type*} [Group G] [Ring A] [Algebra ℂ A]
local notation "E" => TrivSqZeroExt A A

def value : E →ₐ[ℂ] A := fstHom ℂ A A

def slope : E →ₗ[ℂ] A where
  toFun := snd
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rule (x y : E) : slope (x*y) = value x * slope y + slope x * value y := rfl

variable (u : G →* A) (s : A) {c : G → GroupHilbert G}
    (hc : IsRegularCocycle c) (fin : ∀ g, finite (c g))

def jet (hc : IsRegularCocycle c) (fin : ∀ g, finite (c g)) : G →* E where
  toFun g := (u g, D u s c g)
  map_one' := by
    apply TrivSqZeroExt.ext
    · exact map_one u
    change D u s c 1 = 0
    rw [D,regularCocycle_one hc,expansion u s RealCocycle.zero]
    simp [show ∀ k, (0 : GroupHilbert G) k = 0 from fun _ => rfl]
  map_mul' g h := TrivSqZeroExt.ext (map_mul u g h) (product u s hc fin g h)

def constants (V : Subalgebra ℂ A) : Subalgebra ℂ E := V.map (inlAlgHom ℂ A A)

theorem constant {V : Subalgebra ℂ A} {x : E} (hx : x ∈ constants V) :
    value x ∈ V ∧ slope x = 0 := by
  obtain ⟨a,ha,rfl⟩ := hx
  exact ⟨ha,rfl⟩

theorem onto (V : Subalgebra ℂ A) (gen : Algebra.adjoin ℂ (Set.range u ∪ (V : Set A)) = ⊤)
    (hc : IsRegularCocycle c) (fin : ∀ g, finite (c g)) :
    Function.Surjective (value.comp
      (Algebra.adjoin ℂ (Set.range (jet u s hc fin) ∪ (constants V : Set E))).val) := by
  let R := Algebra.adjoin ℂ (Set.range (jet u s hc fin) ∪ (constants V : Set E))
  suffices h : Algebra.adjoin ℂ (Set.range u ∪ (V : Set A)) ≤ (value.comp R.val).range by
    rw [gen] at h
    exact fun a => h (show a ∈ (⊤ : Subalgebra ℂ A) by simp)
  apply Algebra.adjoin_le
  intro a ha
  rcases ha with ⟨g,rfl⟩|ha
  · exact ⟨⟨jet u s hc fin g,Algebra.subset_adjoin (Or.inl ⟨g,rfl⟩)⟩,rfl⟩
  · exact ⟨⟨inl a,Algebra.subset_adjoin (Or.inr ⟨a,ha,rfl⟩)⟩,rfl⟩

end
end Microstates.CocycleGraph
