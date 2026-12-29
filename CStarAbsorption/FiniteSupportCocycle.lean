import CStarAbsorption.FreeCocycle
import Mathlib.Data.Finsupp.Basic

/-! # Free cocycles valued in finitely supported real functions -/
namespace CStarAbsorption

noncomputable def finiteRegularAction (G : Type*) [Group G] : G →* AddAut (G →₀ ℝ) where
  toFun g := Finsupp.domCongr (Equiv.mulLeft g)
  map_one' := by
    ext f x
    change f (1⁻¹ * x) = f x
    simp
  map_mul' g h := by
    ext f x
    change f ((g * h)⁻¹ * x) = f (h⁻¹ * (g⁻¹ * x))
    simp [mul_assoc]

theorem finiteRegularAction_apply (G : Type*) [Group G] (g h : G) (x : G →₀ ℝ) :
    finiteRegularAction G g x h = x (g⁻¹ * h) := rfl

variable {ι : Type*}

noncomputable def finiteSupportFreeCocycle (v : ι → FreeGroup ι →₀ ℝ) :
    FreeGroup ι → FreeGroup ι →₀ ℝ :=
  freeCocycle (finiteRegularAction (FreeGroup ι)) v

theorem finiteSupportFreeCocycle_of (v : ι → FreeGroup ι →₀ ℝ) (i : ι) :
    finiteSupportFreeCocycle v (FreeGroup.of i) = v i :=
  freeCocycle_of _ _ _

theorem finiteSupportFreeCocycle_mul (v : ι → FreeGroup ι →₀ ℝ) (g h : FreeGroup ι) :
    finiteSupportFreeCocycle v (g * h) = finiteSupportFreeCocycle v g +
      finiteRegularAction (FreeGroup ι) g (finiteSupportFreeCocycle v h) :=
  freeCocycle_mul _ _ _ _

/-- The prescribed data from Lemma 3.2, with one moving generator. -/
noncomputable def finiteCoboundaryCocycle (i : ι) (x : FreeGroup ι →₀ ℝ) :
    FreeGroup ι → FreeGroup ι →₀ ℝ := by
  classical
  exact finiteSupportFreeCocycle (fun j => if j = i then
    x - finiteRegularAction (FreeGroup ι) (FreeGroup.of i) x else 0)

theorem finiteCoboundaryCocycle_self (i : ι) (x : FreeGroup ι →₀ ℝ) :
    finiteCoboundaryCocycle i x (FreeGroup.of i) =
      x - finiteRegularAction (FreeGroup ι) (FreeGroup.of i) x := by
  classical
  simp [finiteCoboundaryCocycle, finiteSupportFreeCocycle_of]

theorem finiteCoboundaryCocycle_other (i j : ι) (x : FreeGroup ι →₀ ℝ) (hji : j ≠ i) :
    finiteCoboundaryCocycle i x (FreeGroup.of j) = 0 := by
  classical
  simp [finiteCoboundaryCocycle, finiteSupportFreeCocycle_of, hji]

theorem finiteSupportFreeCocycle_mul_apply (v : ι → FreeGroup ι →₀ ℝ)
    (g h k : FreeGroup ι) :
    finiteSupportFreeCocycle v (g * h) k = finiteSupportFreeCocycle v g k +
      finiteSupportFreeCocycle v h (g⁻¹ * k) := by
  rw [finiteSupportFreeCocycle_mul]
  rfl

end CStarAbsorption
