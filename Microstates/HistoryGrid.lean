import Microstates.PastEndpoints
import Microstates.BlockFree

namespace Microstates.HistoryGrid
open CStarAbsorption FreeConjugation TimeRestriction BlockSpan FinitePast TimePast
open scoped ComplexOrder
noncomputable section
variable {I A : Type} [CStarAlgebra A] [PartialOrder A]
    (τ : FaithfulTracialState A) (S : ℝ → I → A)

def start (u : Finset ℝ) (a : ℝ) (i : Option (↥u)) :=
  i.elim a (fun s => PastEndpoints.prev u s)
def stop (u : Finset ℝ) (b : ℝ) (i : Option (↥u)) := i.elim b Subtype.val

theorem separated {u : Finset ℝ} {a b : ℝ} (hu : (↑u : Set ℝ) ⊆ Set.Ioc 0 a)
    (i j : Option (↥u)) (ne : i ≠ j) :
    stop u b i ≤ start u a j ∨ stop u b j ≤ start u a i := by
  rcases i with _|i <;> rcases j with _|j
  · contradiction
  · exact Or.inr (hu j.property).2
  · exact Or.inl (hu i.property).2
  rcases lt_or_gt_of_ne (show i ≠ j from fun e => ne (congrArg some e)) with h|h
  · exact Or.inl (PastEndpoints.le u h)
  exact Or.inr (PastEndpoints.le u h)

theorem sub {D B : Option I → StarSubalgebra ℂ A} (h : Free τ.positiveMap.toLinearMap D)
    (le : ∀ i, B i ≤ D i) : Free τ.positiveMap.toLinearMap B := by
  intro i x hx
  apply h (i := i)
  induction hx with
  | single hx tx => exact .single (le _ hx) tx
  | cons hx tx ne _ ih => exact .cons (le _ hx) tx ne ih

def tag {u : Finset ℝ} (p : I × Option (↥u)) : Option I :=
  p.2.elim (some p.1) (fun _ => none)

theorem grouped {u : Finset ℝ} {a b : ℝ} (hz : ∀ i, S 0 i = 0)
    (D : Option (I × Option (↥u)) → StarSubalgebra ℂ A)
    (hf : Free τ.positiveMap.toLinearMap D)
    (hm : ∀ i k, S (stop u b k) i - S (start u a k) i ∈ D (some (i,k))) :
    Free τ.positiveMap.toLinearMap (sides (alg S u) (fun i => S b i - S a i)) := by
  let c (i : Option I) : Set (Option (I × Option (↥u))) := {z | ∃ p, z = some p ∧ tag p = i}
  have hd : Pairwise (fun i j => Disjoint (c i) (c j)) := by
    intro i j ne
    apply Set.disjoint_left.mpr
    rintro _ ⟨p,rfl,hp⟩ ⟨q,eq,hq⟩
    cases eq
    exact ne (hp.symm.trans hq)
  have e (i k) : S (stop u b k) i - S (start u a k) i ∈ blockAlg D (c (tag (i,k))) :=
    StarAlgebra.subset_adjoin ℂ {x : A | ∃ j ∈ c (tag (i,k)), x ∈ D j}
      ⟨some (i,k),⟨(i,k),rfl,rfl⟩,hm i k⟩
  apply sub τ (BlockFree.free τ D hf c hd)
  intro j
  cases j with
  | none => exact PastEndpoints.past u S hz _ (fun s i => e i (some s))
  | some i => exact StarAlgebra.adjoin_le (Set.singleton_subset_iff.mpr (e i none))

end
end Microstates.HistoryGrid
