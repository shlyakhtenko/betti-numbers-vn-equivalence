import Microstates.EntryPair

namespace Microstates.EntryCuts
open ProjectionCorner EntryPair CornerTrace CutJet CutCovariance CStarAbsorption
open scoped ComplexOrder
noncomputable section
variable {A I : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {s : Support A} {B : StarSubalgebra ℂ A} {u : I → A} (h : Units s B u)
  (τ : FaithfulTracialState A)
local notation "t" => τ.positiveMap

def single (i j : I) (m : ℕ) : Cuts A :=
  fun n x y => if n = m then t (x*u i) * t (star (u j)*y) else 0

omit [StarOrderedRing A] in
theorem jet (X : ℕ → A) (i j : I) (m : ℕ) :
    Jet B X (scalar τ.positiveMap.toLinearMap) (entry h i j (X m)).val (single (u := u) τ i j m) := by
  convert Jet.mul (Jet.mul (Jet.base (h.mem i)) (Jet.letter m))
    (Jet.base (B.star_mem' (h.mem j))) using 1
  funext n x y
  simp [single,prod,atom,scalar]

include h in
theorem trace [DecidableEq I] (i j : I) (x : space s) :
    t (star (u j)*x.val*u i) = if i = j then t s.p * (state s τ).positiveMap x else 0 := by
  rw [τ.tracial _ (u i),← mul_assoc]
  split
  · subst j
    rw [h.same,x.property.1,restore]
  · rw [h.diff i j ‹_›,zero_mul,map_zero]

def sample (u : I → A) (m : ℕ) (i j : I) (d : Cuts A) (x y : space s) :=
  a*d m (star (u j)*x.val) (y.val*u i) + b*d m (star (u i)*x.val) (y.val*u j)

omit [PartialOrder A] [StarOrderedRing A] in
theorem product (m : ℕ) (i j : I) (d e : Cuts A) (w z x y : space s) :
    sample u m i j (prod w.val z.val d e) x y =
      sample u m i j d x (z*y) + sample u m i j e (x*w) y := by
  simp only [sample,prod,NonUnitalStarSubalgebra.coe_mul,mul_assoc]
  ring

variable [DecidableEq I]
include h in
theorem cross (n m : ℕ) (i j k l : I) (x y : space s) :
    single (u := u) τ k l m n (star (u j)*x.val) (y.val*u i) =
      if n = m ∧ i = l ∧ j = k then t x.val * t y.val else 0 := by
  unfold single
  rw [← mul_assoc (star (u l)),trace h τ,trace h τ,← restore,← restore]
  split_ifs <;> simp_all [eq_comm]

def mixed (u : I → A) (m : ℕ) (k l : I) : Cuts A :=
  a • single (u := u) τ k l m + b • single (u := u) τ l k m

include h in
theorem evaluate (n m : ℕ) (i j k l : I) (x y : space s) :
    sample u n i j (mixed τ u m k l) x y =
      if n = m ∧ i = k ∧ j = l then t x.val * t y.val else 0 := by
  simp only [sample,mixed,Pi.add_apply,Pi.smul_apply,smul_eq_mul,cross h τ]
  have calcMix (x y : ℂ) : a*(a*x+b*y)+b*(a*y+b*x) = y := by
    linear_combination x * off + y * diag
  simp only [show (j = l ∧ i = k) ↔ (i = k ∧ j = l) from and_comm,
    show (j = k ∧ i = l) ↔ (i = l ∧ j = k) from and_comm,calcMix]

end
end Microstates.EntryCuts
