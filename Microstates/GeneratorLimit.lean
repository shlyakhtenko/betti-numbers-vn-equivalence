import Microstates.TestSchedule

namespace Microstates.GeneratorLimit
open Filter Microstates.Intertwining
open scoped Topology
noncomputable section
variable {G : ℕ → Type*} [∀ i, Group (G i)]
variable (ρ : ∀ i j, i ≤ j → G i →* G j) [DirectedSystem G (ρ · · ·)]
variable {U : Type*} [Group U] [MetricSpace U] [IsTopologicalGroup U]
variable (π : ∀ n, G n →* U)

def convergent (i : ℕ) : Subgroup (G i) where
  carrier := {g | ∃ y, Tendsto (trajectory ρ π i g) atTop (𝓝 y)}
  one_mem' := by
    refine ⟨1,tendsto_const_nhds.congr' ?_⟩
    exact Eventually.of_forall fun n => by simp [trajectory]
  inv_mem' := by
    rintro g ⟨y,hy⟩
    refine ⟨y⁻¹,hy.inv.congr' ?_⟩
    filter_upwards [eventually_ge_atTop i] with n hn
    simp [trajectory,hn]
  mul_mem' := by
    rintro g h ⟨y,hy⟩ ⟨z,hz⟩
    refine ⟨y*z,(hy.mul hz).congr' ?_⟩
    filter_upwards [eventually_ge_atTop i] with n hn
    simp [trajectory,hn]

theorem from_generators [CompleteSpace U] (F : ∀ i, Set (G i))
    (gen : ∀ i, Subgroup.closure (F i) = ⊤)
    (step : ∀ i, ∀ g ∈ F i, ∀ n ≥ i,
      dist (trajectory ρ π i g n) (trajectory ρ π i g (n+1)) ≤ (1/2 : ℝ)^n) :
    ∃ Φ : DirectLimit G ρ →* U, ∀ i (g : G i),
      Tendsto (trajectory ρ π i g) atTop (𝓝 (Φ ⟦⟨i,g⟩⟧)) := by
  apply of_convergence
  intro i g
  have h : Subgroup.closure (F i) ≤ convergent ρ π i := by
    rw [Subgroup.closure_le]
    intro a ha
    obtain ⟨y,hy,_⟩ := limit_of_steps _ i (step i a ha)
    exact ⟨y,hy⟩
  rw [gen i] at h
  exact h (Subgroup.mem_top g)

open Microstates.TestSchedule

theorem from_tests [CompleteSpace U] {X : ℕ → Type*} {M : Type*} [MetricSpace M]
    (F : ∀ i, Set (G i)) (gen : ∀ i, Subgroup.closure (F i) = ⊤)
    (single : ∀ i, G i → X i) (f : ∀ i, X i → X (i+1))
    (compat : ∀ i g, f i (single i g) = single (i+1) (ρ i (i+1) (Nat.le_succ i) g))
    (T : ∀ i, X i → M) (J : U → M) (iso : Isometry J)
    (eval : ∀ i g, T i (single i g) = J (π i g))
    (E : ∀ i, FiniteTests (X i))
    (start : ∀ i, ∀ g ∈ F i, single i g ∈ (E i).val)
    (retain : ∀ n x, x ∈ (E n).val → f n x ∈ (E (n+1)).val)
    (bound : ∀ n x, x ∈ (E n).val → dist (T n x) (T (n+1) (f n x)) ≤ radius n) :
    ∃ Φ : DirectLimit G ρ →* U, ∀ i (g : G i),
      Tendsto (trajectory ρ π i g) atTop (𝓝 (Φ ⟦⟨i,g⟩⟧)) := by
  apply from_generators ρ π F gen
  intro i g hg n hn
  have mem : single n (ρ i n hn g) ∈ (E n).val := by
    induction n, hn using Nat.le_induction with
    | base => rw [DirectedSystem.map_self' ρ]; exact start i g hg
    | succ n h ih =>
      simpa only [compat,DirectedSystem.map_map' ρ] using retain n _ ih
  have h := bound n _ mem
  rw [compat,DirectedSystem.map_map' ρ,eval,eval,iso.dist_eq] at h
  simpa only [trajectory,dif_pos hn,dif_pos (show i ≤ n+1 from Nat.le.step hn)] using h

end
end Microstates.GeneratorLimit
