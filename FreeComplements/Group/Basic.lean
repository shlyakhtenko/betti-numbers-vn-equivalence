import Mathlib.GroupTheory.FreeGroup.Basic

namespace FreeComplements
variable {G K : Type*} [Group G] [Group K]

/-- Natural proper powers; inverse bases include negative powers. -/
def ProperPower (g : G) : Prop := ∃ h : G, ∃ k : ℕ, 2 ≤ k ∧ g = h ^ k

/-- The identity is explicitly excluded. This does not mean primitive in a free basis. -/
def RootFree (g : G) : Prop := g ≠ 1 ∧ ¬ ProperPower g

theorem properPower_map (f : G →* K) {g : G} (hg : ProperPower g) :
    ProperPower (f g) := by
  obtain ⟨h, k, hk, rfl⟩ := hg
  exact ⟨f h, k, hk, map_pow f h k⟩

theorem properPower_equiv_iff (e : G ≃* K) (g : G) :
    ProperPower (e g) ↔ ProperPower g := by
  constructor
  · intro h
    simpa using properPower_map e.symm.toMonoidHom h
  · exact properPower_map e.toMonoidHom

theorem rootFree_equiv_iff (e : G ≃* K) (g : G) : RootFree (e g) ↔ RootFree g := by
  simp [RootFree, properPower_equiv_iff]
end FreeComplements
