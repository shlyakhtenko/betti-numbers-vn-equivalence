import Microstates.GridLaw
import Microstates.TraceSequence
import Microstates.CommonLimit

namespace Microstates.JointRotation
open CStarAbsorption FreeConjugation TraceSequence CommonRefinement Filter
open scoped ComplexOrder Topology
noncomputable section
variable {A I : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A) (W : ℝ → StarSubalgebra ℂ A) (S : ℝ → I → A)
    (u : ℝ → I → unitary A)

def Covers (g : ℕ → Grid) (s : Finset ℝ) :=
  ∀ t ∈ s, ∀ n k, k ≤ 2^n → DyadicMesh.mesh t n k ∈ Set.range (g n).time

def Related (x y : A) : Prop := ∃ s : Finset ℝ, (∀ t ∈ s, 0 < t) ∧
  ∀ g : ℕ → Grid, Covers g s → ∃ f : ℕ → A, Converges τ f y ∧
    ∀ n, GridLaw.pair W S (g n).time (u ∘ (g n).time) x (f n)

variable {τ W S u} {x y z w : A}

theorem base (hx : x ∈ W 0) : Related τ W S u x x := by
  refine ⟨∅,by simp,fun g _ => ⟨_,TraceSequence.const τ x,fun n => ?_⟩⟩
  have e : x ∈ W ((g n).time 0) := by rw [(g n).zero]; exact hx
  exact Paired.letter (i := none) e

theorem Related.adj (h : Related τ W S u x y) : Related τ W S u (star x) (star y) := by
  obtain ⟨s,hp,h⟩ := h
  refine ⟨s,hp,fun g hg => ?_⟩
  obtain ⟨f,hf,p⟩ := h g hg
  exact ⟨_,hf.adj,fun n => (p n).star_pair⟩

theorem Related.smul (h : Related τ W S u x y) (c : ℂ) : Related τ W S u (c • x) (c • y) := by
  obtain ⟨s,hp,h⟩ := h
  refine ⟨s,hp,fun g hg => ?_⟩
  obtain ⟨f,hf,p⟩ := h g hg
  exact ⟨_,hf.smul c,fun n => (p n).smul c⟩

theorem Related.add (h : Related τ W S u x y) (k : Related τ W S u z w) :
    Related τ W S u (x + z) (y + w) := by
  obtain ⟨s,hp,h⟩ := h
  obtain ⟨r,hq,k⟩ := k
  refine ⟨s ∪ r,fun t ht => (Finset.mem_union.mp ht).elim (hp t) (hq t),fun g hg => ?_⟩
  obtain ⟨f,hf,p⟩ := h g (fun t ht => hg t (Finset.mem_union_left _ ht))
  obtain ⟨l,hl,q⟩ := k g (fun t ht => hg t (Finset.mem_union_right _ ht))
  exact ⟨_,hf.add hl,fun n => (p n).add (q n)⟩

theorem Related.mul (h : Related τ W S u x y) (k : Related τ W S u z w) :
    Related τ W S u (x * z) (y * w) := by
  obtain ⟨s,hp,h⟩ := h
  obtain ⟨r,hq,k⟩ := k
  refine ⟨s ∪ r,fun t ht => (Finset.mem_union.mp ht).elim (hp t) (hq t),fun g hg => ?_⟩
  obtain ⟨f,hf,p⟩ := h g (fun t ht => hg t (Finset.mem_union_left _ ht))
  obtain ⟨l,hl,q⟩ := k g (fun t ht => hg t (Finset.mem_union_right _ ht))
  exact ⟨_,hf.mul hl,fun n => (p n).mul (q n)⟩

theorem Related.trace (h : Related τ W S u x y)
    (hs : IncrementLaw.Law τ.positiveMap.toLinearMap W S)
    (hu : ∀ t ≥ 0, ∀ i, (u t i : A) ∈ W t) : τ.positiveMap y = τ.positiveMap x := by
  obtain ⟨s,hp,h⟩ := h
  choose g hg using common s hp
  obtain ⟨f,hf,e⟩ := h g (fun t ht n => hg n t ht)
  apply tendsto_nhds_unique hf.trace
  apply tendsto_const_nhds.congr'
  filter_upwards with n
  have hn (k : ℕ) : 0 ≤ (g n).time k := (g n).zero.ge.trans ((g n).mono (Nat.zero_le k))
  exact (GridLaw.trace τ W S _ _ hs (g n).mono (hn 0)
    (fun k => hu _ (hn k)) (e n)).symm

end
end Microstates.JointRotation
