import Microstates.MildOrthogonal

namespace Microstates.MildSum
open CStarAbsorption BlockProduct BlockPast SplitRefinement NormedSpace MildDamping MildOrthogonal
open scoped ComplexOrder
noncomputable section
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A) (X : ℕ → A) (a : ℝ) (w : ℕ → ℂ)

def drift (i : ℕ) :=
  w (i+1) • ((τ.positiveMap (exp (X i)) - decay a) • partialU X i)

def integral (X : ℕ → A) (w : ℕ → ℂ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, w i • (X i * partialU X i)

theorem step (i : ℕ) (hw : w i = w (i+1) * decay a) :
    w (i+1) • partialU X (i+1) - w i • partialU X i =
    w i • (X i * partialU X i) + term τ X a (fun k => w (k+1)) i + drift τ X a w i := by
  rw [hw, mul_smul, mul_smul]
  change w (i+1) • (exp (X i) * partialU X i) - _ = _
  simp only [term,drift,remainder,sub_mul,smul_mul_assoc,one_mul,sub_smul,smul_sub]
  abel

theorem telescope (n : ℕ) (hw : ∀ i, w i = w (i+1) * decay a) :
    w n • partialU X n - w 0 • (1:A) - integral X w n =
      (∑ i ∈ Finset.range n, term τ X a (fun k => w (k+1)) i) +
      ∑ i ∈ Finset.range n, drift τ X a w i := by
  have h := Finset.sum_range_sub (fun i => w i • partialU X i) n
  have hs (i : ℕ) := step τ X a w i (hw i)
  simp only [hs,Finset.sum_add_distrib] at h
  change w n • partialU X n - w 0 • partialU X 0 - _ = _
  rw [← h]
  unfold integral
  abel

end
end Microstates.MildSum
