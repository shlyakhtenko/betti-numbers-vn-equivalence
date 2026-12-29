import Microstates.BlockFree
import Microstates.IncrementLaw
import Microstates.SplitRefinement

namespace Microstates.BlockPast
open CStarAbsorption FreeConjugation BlockSpan BoundedClosure NormedSpace SplitRefinement
open scoped ComplexOrder
noncomputable section
variable {A I : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A) (D : Option I → StarSubalgebra ℂ A)

def block (s : Set (Option I)) := algebra τ (blockAlg D s)

theorem inside {s : Set (Option I)} {i} (hi : i ∈ s) {x : A} (hx : x ∈ D i) :
    x ∈ block τ D s :=
  inc τ _ (StarAlgebra.subset_adjoin ℂ {x : A | ∃ i ∈ s, x ∈ D i} ⟨i,hi,hx⟩)

theorem mono {s r : Set (Option I)} (h : s ⊆ r) : block τ D s ≤ block τ D r := by
  have le : blockAlg D s ≤ blockAlg D r := by
    apply StarAlgebra.adjoin_le
    rintro x ⟨i,hi,hx⟩
    exact StarAlgebra.subset_adjoin ℂ {x : A | ∃ i ∈ r, x ∈ D i} ⟨i,h hi,hx⟩
  intro x hx ε he
  obtain ⟨a,ha,e⟩ := hx ε he
  exact ⟨a,le ha,e⟩

theorem limit {s : Set (Option I)} {x : A} (hx : x ∈ closure (block τ D s : Set A)) :
    x ∈ block τ D s :=
  WickJoint.twice τ _ (WickJoint.normClose τ _ hx)

theorem exponential {s : Set (Option I)} {x : A} (hx : x ∈ block τ D s) :
    exp x ∈ block τ D s := by
  apply limit τ D
  apply isClosed_closure.mem_of_tendsto (exp_series_hasSum_exp' (𝕂 := ℂ) x)
  filter_upwards with u
  exact subset_closure ((block τ D s).sum_mem (fun i _ =>
    (block τ D s).smul_mem ((block τ D s).pow_mem hx i) _))

theorem factor (hf : Free τ.positiveMap.toLinearMap D)
    {s r : Set (Option I)} (hd : Disjoint s r) {x y : A}
    (hx : x ∈ block τ D s) (hy : y ∈ block τ D r) :
    τ.positiveMap (x*y) = τ.positiveMap x * τ.positiveMap y := by
  let b : Option Unit → Set (Option I) := fun i => i.elim s (fun _ => r)
  have hp : Pairwise (fun i j => Disjoint (b i) (b j)) := by
    intro i j ne
    cases i <;> cases j <;> simp_all [b,hd.symm]
  have h : Free τ.positiveMap.toLinearMap (fun i => block τ D (b i)) :=
    WickJoint.freeClosure τ _ (BlockFree.free τ D hf b hp)
  rw [mul_comm (τ.positiveMap x)]
  exact IncrementLaw.mixed (i := ()) τ.normalized h hy hx

end
end Microstates.BlockPast
