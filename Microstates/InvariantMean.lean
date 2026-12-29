import Mathlib.Data.Real.Basic

namespace Microstates.InvariantMean
variable {G : Type}

def Bounded (f : G → ℝ) := ∃ C, ∀ g, |f g| ≤ C

/-- A mean on bounded real functions. Values outside the bounded functions
are arbitrary and no law refers to them. -/
structure Mean (G : Type) [Group G] where
  avg : (G → ℝ) → ℝ
  const : ∀ c, avg (fun _ => c) = c
  add : ∀ f h, Bounded f → Bounded h → avg (fun g => f g + h g) = avg f + avg h
  smul : ∀ c f, Bounded f → avg (fun g => c * f g) = c * avg f
  pos : ∀ f, Bounded f → (∀ g, 0 ≤ f g) → 0 ≤ avg f
  shift : ∀ a f, Bounded f → avg (fun g => f (a*g)) = avg f

variable [Group G] (m : Mean G)

theorem bound {f : G → ℝ} {C : ℝ} (h : ∀ g, |f g| ≤ C) : |m.avg f| ≤ C := by
  have hb : Bounded f := ⟨C,h⟩
  have hc : Bounded (fun _ : G => C) := ⟨|C|,fun _ => le_rfl⟩
  have lo := m.pos (fun g => C + f g)
    ⟨|C|+C,fun g => (abs_add_le _ _).trans (add_le_add le_rfl (h g))⟩
    (fun g => by change 0 ≤ C + f g; rw [add_comm]; exact neg_le_iff_add_nonneg.mp (abs_le.mp (h g)).1)
  have hi := m.pos (fun g => C + -1 * f g)
    ⟨|C|+C,fun g => (abs_add_le _ _).trans (add_le_add le_rfl (by simpa using h g))⟩
    (fun g => by simpa [← sub_eq_add_neg] using sub_nonneg.mpr (abs_le.mp (h g)).2)
  rw [m.add _ _ hc hb,m.const] at lo
  rw [m.add _ _ hc ⟨C,fun g => by simpa using h g⟩,m.const,m.smul _ _ hb,neg_one_mul,
    ← sub_eq_add_neg] at hi
  exact abs_le.mpr ⟨neg_le_iff_add_nonneg.mpr (by rwa [add_comm]),sub_nonneg.mp hi⟩

end Microstates.InvariantMean
