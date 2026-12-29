import Microstates.GeneratorLimit
import Microstates.TestPropagation
import Mathlib.Data.Finsupp.Basic
import Mathlib.Analysis.Complex.Basic

namespace Microstates.RingLimit
open Filter Microstates.Intertwining Microstates.TestPropagation Microstates.TestSchedule
open scoped Topology
noncomputable section

variable {G : ℕ → Type*} [∀ i, Group (G i)]
variable (ρ : ∀ i j, i ≤ j → G i →* G j) [DirectedSystem G (ρ · · ·)]

def push (i : ℕ) (a : G i →₀ ℂ) : G (i+1) →₀ ℂ :=
  Finsupp.mapDomain (ρ i (i+1) (Nat.le_succ i)) a

theorem transport (i : ℕ) (a : G i →₀ ℂ) (n : ℕ) (h : i ≤ n) :
    carry (push ρ) i a n h = Finsupp.mapDomain (ρ i n h) a := by
  induction n,h using Nat.le_induction with
  | base =>
    rw [carry,Nat.leRecOn_self,show ⇑(ρ i i le_rfl) = id from funext (fun x => DirectedSystem.map_self' ρ x),Finsupp.mapDomain_id]
  | succ n h ih =>
    rw [carry,Nat.leRecOn_succ h]
    change push ρ n (carry (push ρ) i a n h) = _
    rw [ih,push,← Finsupp.mapDomain_comp]
    congr 1
    exact funext fun g => DirectedSystem.map_map' ρ h (Nat.le_succ n) g

variable {U : Type*} [Group U] [MetricSpace U]
variable {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
variable (π : ∀ i, G i →* U) (J : U → M)

def eval (i : ℕ) (a : G i →₀ ℂ) : M := a.sum fun g z => z • J (π i g)

theorem limit (hJ : Continuous J) (Φ : DirectLimit G ρ →* U)
    (conv : ∀ i (g : G i), Tendsto (trajectory ρ π i g) atTop (𝓝 (Φ ⟦⟨i,g⟩⟧)))
    (i : ℕ) (a : G i →₀ ℂ) :
    Tendsto (path (eval π J) (push ρ) i a) atTop
      (𝓝 (a.sum fun g z => z • J (Φ ⟦⟨i,g⟩⟧))) := by
  have ht : Tendsto (fun n => a.sum fun g z => z • J (trajectory ρ π i g n)) atTop
      (𝓝 (a.sum fun g z => z • J (Φ ⟦⟨i,g⟩⟧))) := by
    unfold Finsupp.sum
    exact tendsto_finsetSum _ fun g _ => ((hJ.tendsto _).comp (conv i g)).const_smul _
  apply ht.congr'
  filter_upwards [eventually_ge_atTop i] with n hn
  rw [path,dif_pos hn,transport,eval,Finsupp.sum_mapDomain_index (h := fun g (z : ℂ) => z • J (π n g)) (fun _ => zero_smul ℂ _) (fun _ _ _ => add_smul _ _ _)]
  simp only [trajectory,dif_pos hn]

theorem span [CompleteSpace M] (hJ : Continuous J) (Φ : DirectLimit G ρ →* U)
    (conv : ∀ i (g : G i), Tendsto (trajectory ρ π i g) atTop (𝓝 (Φ ⟦⟨i,g⟩⟧)))
    (E : ∀ i, FiniteTests (G i →₀ ℂ))
    (retain : ∀ n x, x ∈ (E n).val → push ρ n x ∈ (E (n+1)).val)
    (bound : ∀ n x, x ∈ (E n).val →
      dist (eval π J n x) (eval π J (n+1) (push ρ n x)) ≤ radius n)
    (b : ℕ → M)
    (approx : ∀ n j, j ≤ n → ∃ x ∈ (E n).val, dist (b j) (eval π J n x) ≤ radius n) :
    closure (Set.range b) ⊆ closure (↑(Submodule.span ℂ (Set.range (J ∘ Φ))) : Set M) := by
  apply density (eval π J) (push ρ) E retain bound b approx
  intro i a _ y hy
  rw [tendsto_nhds_unique hy (limit ρ π J hJ Φ conv i a)]
  apply Submodule.sum_mem
  intro g _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟦⟨i,g⟩⟧,rfl⟩)

theorem representation [CompleteSpace M] [CompleteSpace U] [IsTopologicalGroup U]
    (iso : Isometry J) (F : ∀ i, Set (G i)) (gen : ∀ i, Subgroup.closure (F i) = ⊤)
    (E : ∀ i, FiniteTests (G i →₀ ℂ))
    (start : ∀ i, ∀ g ∈ F i, Finsupp.single g 1 ∈ (E i).val)
    (retain : ∀ n x, x ∈ (E n).val → push ρ n x ∈ (E (n+1)).val)
    (bound : ∀ n x, x ∈ (E n).val →
      dist (eval π J n x) (eval π J (n+1) (push ρ n x)) ≤ radius n)
    (b : ℕ → M)
    (approx : ∀ n j, j ≤ n → ∃ x ∈ (E n).val, dist (b j) (eval π J n x) ≤ radius n) :
    ∃ Φ : DirectLimit G ρ →* U,
      (∀ i (g : G i), Tendsto (trajectory ρ π i g) atTop (𝓝 (Φ ⟦⟨i,g⟩⟧))) ∧
      closure (Set.range b) ⊆ closure (↑(Submodule.span ℂ (Set.range (J ∘ Φ))) : Set M) := by
  obtain ⟨Φ,hΦ⟩ := GeneratorLimit.from_tests ρ π F gen
    (fun _ g => Finsupp.single g (1 : ℂ)) (push ρ)
    (fun _ _ => by simp [push]) (eval π J) J iso
    (fun _ _ => by simp [eval]) E start retain bound
  exact ⟨Φ,hΦ,span ρ π J iso.continuous Φ hΦ E retain bound b approx⟩

end
end Microstates.RingLimit
