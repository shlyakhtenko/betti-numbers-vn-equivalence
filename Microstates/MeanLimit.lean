import Microstates.InvariantMean
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.GroupWithZero

namespace Microstates.MeanLimit
open Filter Topology InvariantMean
noncomputable section

def u : Ultrafilter ℕ := Ultrafilter.of atTop

theorem limit {f : ℕ → ℝ} {C : ℝ} (hb : ∀ n, |f n| ≤ C) :
    Tendsto f (u : Filter ℕ) (𝓝 (limUnder (u : Filter ℕ) f)) := by
  obtain ⟨x,_,hx⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds'
    (u.map f) (show f ⁻¹' Set.Icc (-C) C ∈ (u : Filter ℕ) from
      Eventually.of_forall (fun n => abs_le.mp (hb n)))
  have h : Tendsto f (u : Filter ℕ) (𝓝 x) := hx
  rwa [h.limUnder_eq]

variable {G : Type} [Group G]

theorem exists_mean (A : ℕ → (G → ℝ) → ℝ)
    (const : ∀ c n, A n (fun _ => c) = c)
    (add : ∀ f g, Bounded f → Bounded g → ∀ n, A n (fun x => f x + g x) = A n f + A n g)
    (smul : ∀ (c : ℝ) f, Bounded f → ∀ n, A n (fun x => c * f x) = c * A n f)
    (pos : ∀ f, Bounded f → (∀ x, 0 ≤ f x) → ∀ n, 0 ≤ A n f)
    (bound : ∀ f C, (∀ x, |f x| ≤ C) → ∀ n, |A n f| ≤ C)
    (shift : ∀ a f, Bounded f → Tendsto (fun n => A n (fun g => f (a*g)) - A n f) atTop (𝓝 0)) :
    Nonempty (Mean G) := by
  let m := fun f => limUnder (u : Filter ℕ) (fun n => A n f)
  have h (f) (hf : Bounded f) : Tendsto (fun n => A n f) (u : Filter ℕ) (𝓝 (m f)) := by
    obtain ⟨C,hC⟩ := hf
    exact limit (bound f C hC)
  refine ⟨⟨m,?_,?_,?_,?_,?_⟩⟩
  · intro c
    exact (tendsto_const_nhds.congr (fun n => (const c n).symm)).limUnder_eq
  · intro f g hf hg
    exact (((h f hf).add (h g hg)).congr (fun n =>
      (add f g hf hg n).symm)).limUnder_eq
  · intro c f hf
    exact (((h f hf).const_mul c).congr (fun n =>
      (smul c f hf n).symm)).limUnder_eq
  · intro f hf hp
    exact ge_of_tendsto (h f hf) (Eventually.of_forall (pos f hf hp))
  · intro a f hf
    have ht := ((shift a f hf).mono_left (show (u : Filter ℕ) ≤ atTop from
      Ultrafilter.of_le _)).add (h f hf)
    simp only [sub_add_cancel, zero_add] at ht
    exact ht.limUnder_eq

end
end Microstates.MeanLimit
