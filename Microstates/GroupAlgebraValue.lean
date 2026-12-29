import Microstates.TheoremC

namespace Microstates.GroupAlgebraValue
open GroupDimension DimensionLower
noncomputable section
variable {G : Type} [Group G] [DecidableEq G]

/-- The values on the real and imaginary parts of finite symmetric generating
tuples of group elements admitting microstates. -/
def values (G : Type) [Group G] [DecidableEq G] : Set ℝ :=
  {r | ∃ (m : ℕ) (q : FreeGroup (Fin m) →* G), Function.Surjective q ∧
    (∀ i, ∃ j, generatorsOf q j = (generatorsOf q i)⁻¹) ∧ ∃ h : Admissible q, value q h = r}

def delta (G : Type) [Group G] [DecidableEq G] := sSup (values G)

variable [Infinite G] [Group.FG G] [Group.IsFinitelyPresented G]
    {m : ℕ} (q : FreeGroup (Fin m) →* G) (hq : Function.Surjective q)
    (sym : ∀ i, ∃ j, generatorsOf q j = (generatorsOf q i)⁻¹) (h : Admissible q)
include hq sym h

theorem singleton : values G = {1 + Betti.betaOne G} := by
  ext r
  constructor
  · rintro ⟨n,p,hp,hs,hv,rfl⟩
    exact TheoremC.equality p hp hs hv
  · rintro (rfl : r = 1 + Betti.betaOne G)
    exact ⟨m,q,hq,sym,h,TheoremC.equality q hq sym h⟩

theorem equality : value q h = delta G ∧ delta G = 1 + Betti.betaOne G := by
  rw [delta, singleton q hq sym h, csSup_singleton]
  exact ⟨TheoremC.equality q hq sym h,rfl⟩

end
end Microstates.GroupAlgebraValue
