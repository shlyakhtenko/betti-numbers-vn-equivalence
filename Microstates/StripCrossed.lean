import Microstates.StripAlgebra
import Microstates.StrongOrbit
import CStarAbsorption.SpatialBicommutant

namespace Microstates.StripCrossed
open MeasureTheory CutAction StripRegular StripMirror StripAlgebra CStarAbsorption
open scoped InnerProductSpace
noncomputable section
variable {Ω G : Type*} [MeasurableSpace Ω] [Group G] (a : Data G Ω)
local notation "Op" => (Hilb a →L[ℂ] Hilb a)
def algebra := operatorBicommutant (core a)

theorem mem {x : Op} : x ∈ algebra a ↔
    x ∈ Set.centralizer (Set.centralizer (core a : Set Op)) :=
  Set.ext_iff.mp (operatorBicommutant_coe _) _

theorem contains {x : Op} (h : x ∈ generators a) : x ∈ algebra a := by
  apply (mem a).mpr
  intro T ht
  exact (ht x (StarAlgebra.subset_adjoin ℂ (generators a) h)).symm

theorem group (g : G) : left a g ∈ algebra a := contains a (Or.inl ⟨g,rfl⟩)

theorem event {s : Set Ω} (hs : MeasurableSet s) : diag a hs ∈ algebra a :=
  contains a (Or.inr ⟨s,hs,rfl⟩)

theorem cycle (b : Exhaustion a) (n : ℕ) {x y : Op} (hx : x ∈ algebra a) (hy : y ∈ algebra a) :
    ⟪vector a b n,x (y (vector a b n))⟫_ℂ = ⟪vector a b n,y (x (vector a b n))⟫_ℂ :=
  StrongOrbit.cycle (core a) _ ((mem a).mp hx)
    (fun _ h => tracial a b n h ((mem a).mp hy))

theorem constant {s : Set Ω} (hs : MeasurableSet s) {x : Op} (hx : x ∈ algebra a) :
    Commute (constCut a hs) x := by
  apply (mem a).mp hx
  intro T ht
  refine (MirrorTrace.through (generators a) (B := constCut a hs) ?_ ht).1.eq
  intro Z hz
  rw [StripMirror.adj]
  rcases hz with ⟨g,rfl⟩|⟨t,ht,rfl⟩
  · exact ⟨left_const a _ _,left_const a _ _⟩
  · exact ⟨diag_const a _ _,diag_const a _ _⟩

theorem central (b : Exhaustion a) (n : ℕ) :
    diag a (b.meas n) = constCut a (b.meas n) := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext k
  rw [coord,at_coord]
  congr 2
  exact b.inv k n

theorem nested (b : Exhaustion a) {n m : ℕ} (h : n ≤ m) :
    diag a (b.meas n) (vector a b m) = vector a b n := by
  rw [vector,diag_vac,StripVector.nested _ _ (b.finite n) _ (b.mono h)]
  rfl

end
end Microstates.StripCrossed
