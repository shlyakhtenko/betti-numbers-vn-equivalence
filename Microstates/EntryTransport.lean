import Microstates.EntryCuts

namespace Microstates.EntryTransport
open ProjectionCorner EntryPair CornerTrace CutJet CutCovariance CStarAbsorption EntryCuts
open scoped ComplexOrder
noncomputable section
variable {A I : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {s : Support A} {B : StarSubalgebra ℂ A} {u : I → A} (h : Units s B u)
  (τ : FaithfulTracialState A) (X : ℕ → A) (e : ℕ ≃ ℕ × I × I)
local notation "t" => τ.positiveMap
local notation "c" => (scale s τ : ℂ)

def block (m : ℕ) (i j : I) : space s :=
  c⁻¹ • mix (entry h i j (X m)) (entry h j i (X m))

def family (n : ℕ) := block h τ X (e n).1 (e n).2.1 (e n).2.2

omit [StarOrderedRing A] in
theorem sa (hx : ∀ n, star (X n) = X n) (n : ℕ) :
    star (family h τ X e n) = family h τ X e n := by
  unfold family block
  rw [star_smul,EntryPair.self (entry_star h _ _ _ (hx _))]
  simp

def readCut (d : Cuts A) (n : ℕ) (x y : space s) :=
  sample u (e n).1 (e n).2.1 (e n).2.2 d x y

def Rel (x : space s) (d : Cuts (space s)) : Prop :=
  ∃ w, Jet B X (scalar τ.positiveMap.toLinearMap) x.val w ∧
    ∀ n y z, readCut (u := u) e w n y z = c*t s.p*d n y z

theorem letter (k : ℕ) : Rel (B := B) (u := u) τ X e (family h τ X e k)
    (atom (scalar (state s τ).positiveMap.toLinearMap) k) := by
  classical
  refine ⟨c⁻¹ • mixed τ u (e k).1 (e k).2.1 (e k).2.2,
    .smul _ (.add (.smul _ (jet h τ X _ _ _)) (.smul _ (jet h τ X _ _ _))),?_⟩
  intro n y z
  have eq : ((e n).1 = (e k).1 ∧ (e n).2.1 = (e k).2.1 ∧ (e n).2.2 = (e k).2.2) ↔ n = k := by
    exact (Prod.ext_iff.trans (and_congr_right fun _ => Prod.ext_iff)).symm.trans e.injective.eq_iff
  have scaleOut (w : Cuts A) : readCut (u := u) e (c⁻¹ • w) n y z =
      c⁻¹ * readCut (u := u) e w n y z := by
    simp [readCut,sample]; ring
  rw [scaleOut,readCut,evaluate h τ,if_congr eq rfl rfl]
  by_cases hn : n = k
  · rw [if_pos hn,atom,if_pos hn,scalar,restore s τ y,restore s τ z,← square s τ]
    have nz : c ≠ 0 := Complex.ofReal_ne_zero.mpr (scale_pos s τ).ne'
    change c⁻¹ * (c*c*(state s τ).positiveMap y * (c*c*(state s τ).positiveMap z)) =
      c*(c*c)*((state s τ).positiveMap y*(state s τ).positiveMap z)
    field_simp
  · simp [hn,atom]

end
end Microstates.EntryTransport
