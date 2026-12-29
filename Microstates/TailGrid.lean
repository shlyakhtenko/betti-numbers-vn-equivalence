import Microstates.CommonLimit
import Microstates.GridLaw

namespace Microstates.TailGrid
open CStarAbsorption CommonRefinement JointCornerWord
open scoped ComplexOrder
noncomputable section
variable {A I : Type} [CStarAlgebra A] {s t : ℝ}

def Contains (g : ℕ → Grid) (t : ℝ) := ∀ n k, k ≤ 2^n →
    DyadicMesh.mesh t n k ∈ Set.range (g n).time

theorem joint (hs : 0 ≤ s) (ht : s < t) :
    ∃ g : ℕ → Grid, Contains g s ∧ Contains g t := by
  classical
  rcases hs.eq_or_lt with rfl|h
  · choose g hg using common ({t} : Finset ℝ) (by simpa using ht)
    refine ⟨g,fun n k _ => ⟨0,?_⟩,fun n => hg n t (by simp)⟩
    simp [(g n).zero,DyadicMesh.mesh]
  choose g hg using common ({s,t} : Finset ℝ) (by simp [h,h.trans ht])
  exact ⟨g,fun n => hg n s (by simp),fun n => hg n t (by simp)⟩

theorem index {g : ℕ → Grid} (ht : 0 ≤ t) (h : Contains g t) :
    ∃ b : ℕ → ℕ, ∀ n, (g n).time (b n) = t := by
  rcases ht.eq_or_lt with rfl|ht
  · exact ⟨fun _ => 0,fun n => (g n).zero⟩
  choose b hb using fun n => h n (2^n) le_rfl
  exact ⟨b,fun n => (hb n).trans (MeshSample.partition ht n).last⟩

def tail (g : Grid) (a : ℕ) (k : ℕ) := g.time (a+k)

theorem mono (g : Grid) (a : ℕ) : Monotone (tail g a) :=
  fun _ _ e => g.mono (Nat.add_le_add_left e a)

theorem diff (W : ℝ → StarSubalgebra ℂ A) (S : ℝ → I → A) (u : ℝ → I → unitary A)
    (g : Grid) {a b : ℕ} (h : a ≤ b) (i : I) :
    GridLaw.pair W S (tail g a) (u ∘ tail g a) (S (g.time b) i - S (g.time a) i)
      (RotationBound.step S g.time (u ∘ g.time) i b -
       RotationBound.step S g.time (u ∘ g.time) i a) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
  have eq := GridLaw.step W S (tail g a) (u ∘ tail g a) i l
  unfold RotationBound.step
  rw [Finset.sum_range_add,add_sub_cancel_left]
  simpa only [RotationBound.step,tail,add_zero,Nat.add_assoc] using eq

end
end Microstates.TailGrid
