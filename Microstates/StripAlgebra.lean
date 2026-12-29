import Microstates.StripMirror
import Microstates.MirrorTrace

namespace Microstates.StripAlgebra
open MeasureTheory CutAction StripProjection StripAction StripRegular StripMirror
open scoped InnerProductSpace
noncomputable section
variable {Ω G : Type*} [MeasurableSpace Ω] [Group G] (a : Data G Ω)
local notation "Op" => (Hilb a →L[ℂ] Hilb a)

def generators : Set Op := Set.range (left a) ∪ {T | ∃ (s : Set Ω) (hs : MeasurableSet s),
  T = diag a hs}

def core := StarAlgebra.adjoin ℂ (generators a)

def vector (b : Exhaustion a) (n : ℕ) := vac a (StripVector.vec (b.meas n) (b.finite n))

theorem mirror_generators (b : Exhaustion a) (n : ℕ) (x : Op) (hx : x ∈ generators a) :
    MirrorTrace.Matches (generators a) (vector a b n) x := by
  rcases hx with ⟨g,rfl⟩|⟨s,hs,rfl⟩
  · refine ⟨right a g⁻¹,left_right a b n g,?_,?_⟩
    · rw [left_adj,right_adj]
      exact left_right a b n g⁻¹
    · intro T ht
      rw [right_adj]
      rcases ht with ⟨k,rfl⟩|⟨t,ht,rfl⟩
      · exact ⟨commute a _ _,commute a _ _⟩
      · exact ⟨central a _ _,central a _ _⟩
  · refine ⟨constCut a hs,mirror a hs _,?_,?_⟩
    · rw [(projection a hs).isSelfAdjoint.star_eq,StripMirror.adj]
      exact mirror a hs _
    · intro T ht
      rw [StripMirror.adj]
      rcases ht with ⟨k,rfl⟩|⟨t,ht,rfl⟩
      · exact ⟨left_const a _ _,left_const a _ _⟩
      · exact ⟨diag_const a _ _,diag_const a _ _⟩

theorem tracial (b : Exhaustion a) (n : ℕ) {x y : Op} (hx : x ∈ core a)
    (hy : y ∈ Set.centralizer (Set.centralizer (core a : Set Op))) :
    ⟪vector a b n,x (y (vector a b n))⟫_ℂ = ⟪vector a b n,y (x (vector a b n))⟫_ℂ :=
  MirrorTrace.cycle _ _ (mirror_generators a b n) hx hy

end
end Microstates.StripAlgebra
