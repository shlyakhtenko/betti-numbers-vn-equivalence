import Microstates.BlockPast

namespace Microstates.TimePast
open CStarAbsorption BoundedClosure NormedSpace
open scoped ComplexOrder
noncomputable section
variable {A I : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A) (S : ℝ → I → A)

def raw (t : ℝ) := StarAlgebra.adjoin ℂ {x : A | ∃ s, 0 ≤ s ∧ s ≤ t ∧ ∃ i, S s i = x}
def W (t : ℝ) := algebra τ (raw S t)

theorem mono : Monotone (W τ S) := by
  intro a b h
  have le : raw S a ≤ raw S b := by
    apply StarAlgebra.adjoin_le
    rintro x ⟨s,hs,e,i,rfl⟩
    exact StarAlgebra.subset_adjoin ℂ {x : A | ∃ s, 0 ≤ s ∧ s ≤ b ∧ ∃ i, S s i = x}
      ⟨s,hs,e.trans h,i,rfl⟩
  intro x hx ε he
  obtain ⟨z,hz,d⟩ := hx ε he
  exact ⟨z,le hz,d⟩

theorem mem {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) (i : I) : S s i ∈ W τ S t :=
  inc τ (raw S t) (StarAlgebra.subset_adjoin ℂ
    {x : A | ∃ s, 0 ≤ s ∧ s ≤ t ∧ ∃ i, S s i = x} ⟨s,hs,ht,i,rfl⟩)

theorem closed {t : ℝ} {x : A} (hx : x ∈ closure (W τ S t : Set A)) : x ∈ W τ S t :=
  WickJoint.twice τ (raw S t) (WickJoint.normClose τ _ hx)

theorem exp_mem {t : ℝ} {x : A} (hx : x ∈ W τ S t) : exp x ∈ W τ S t := by
  apply closed τ S
  apply isClosed_closure.mem_of_tendsto (exp_series_hasSum_exp' (𝕂 := ℂ) x)
  filter_upwards with u
  exact subset_closure ((W τ S t).sum_mem (fun i _ =>
    (W τ S t).smul_mem ((W τ S t).pow_mem hx i) _))

end
end Microstates.TimePast
