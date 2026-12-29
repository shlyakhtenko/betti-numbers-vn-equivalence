import Microstates.PermTrace
import Mathlib.Analysis.SpecificLimits.Basic

namespace Microstates.SoficNet
open Filter Topology Equiv SoficModels PermError MatrixTuple
noncomputable section
variable {G : Type} [Group G] [DecidableEq G]

abbrev Index (G : Type) := Finset G × ℕ

def tol (j : Index G) : ℝ := 1 / ((j.2 : ℝ) + 1)

structure Models (G : Type) [Group G] where
  N : Index G → ℕ
  pos : ∀ j, 0 < N j
  p : ∀ j, G → Perm (Fin (N j))
  good : ∀ j, Good (j.1 : Set G) (tol j) (p j)

omit [DecidableEq G] in
theorem exists_models (hs : Sofic.IsSofic G) : Nonempty (Models G) := by
  choose N hn p hp using fun j : Index G =>
    arbitrarily_large hs _ j.1.finite_toSet (show 0 < tol j by unfold tol; positivity) 0
  exact ⟨⟨N,hn,p,hp⟩⟩

omit [Group G] [DecidableEq G] in
theorem mem (g : G) : ∀ᶠ j : Index G in atTop, g ∈ j.1 := by
  filter_upwards [eventually_ge_atTop (({g},0) : Index G)] with j hj
  exact hj.1 (Finset.mem_singleton_self g)

omit [Group G] [DecidableEq G] in
theorem zero : Tendsto (tol (G := G)) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat.comp (show Tendsto (fun j : Index G => j.2) atTop atTop by
    apply tendsto_atTop.2
    intro n
    filter_upwards [eventually_ge_atTop ((∅,n) : Index G)] with j hj using hj.2)

variable (M : Models G)

def Tracks (g : G) (a : ∀ j, Perm (Fin (M.N j))) : Prop :=
  Tendsto (fun j => err (a j) (M.p j g) / M.N j) atTop (𝓝 0)

theorem one : Tracks M 1 (fun _ => 1) := by
  unfold Tracks
  simp [fun j => (M.good j).unit,err]

theorem step {g y : G} {a b : ∀ j, Perm (Fin (M.N j))} (h : Tracks M g a)
    (he : ∀ᶠ j in atTop, err (b j) (M.p j y) ≤ err (a j) (M.p j g) + tol j * M.N j) :
    Tracks M y b := by
  have ht := Tendsto.add h (zero (G := G))
  rw [add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · exact Eventually.of_forall fun j => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  filter_upwards [he] with j hj
  have hn : (0 : ℝ) < M.N j := by exact_mod_cast M.pos j
  simpa only [add_div,mul_div_cancel_right₀ _ hn.ne'] using div_le_div_of_nonneg_right hj hn.le

theorem trace {g : G} {a : ∀ j, Perm (Fin (M.N j))} (h : Tracks M g a) :
    Tendsto (fun j => tr (PermTrace.P (M.N j) (a j))) atTop (𝓝 (if g = 1 then 1 else 0)) := by
  have ht := Tendsto.add h (zero (G := G))
  rw [add_zero] at ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [mem g] with j hj
  exact PermTrace.estimate (M.good j) (by unfold tol; positivity) (M.pos j) hj _

/-- Approximate left multiplication, tested on every already approximated suffix. -/
def Acts (x : G) (b : ∀ j, Perm (Fin (M.N j))) : Prop :=
  ∀ (g : G) (a : ∀ j, Perm (Fin (M.N j))), Tracks M g a →
    Tracks M (x*g) (fun j => b j * a j)

theorem generator (x : G) : Acts M x (fun j => M.p j x) := by
  intro g a h
  apply step M h
  filter_upwards [mem x,mem g] with j hx hg
  exact PermError.left (M.good j) hx hg _

theorem inverse (x : G) : Acts M x⁻¹ (fun j => (M.p j x)⁻¹) := by
  intro g a h
  apply step M h
  filter_upwards [mem x,mem (x⁻¹*g)] with j hx hg
  exact PermError.inverse (M.good j) hx hg _

theorem mul {x y : G} {b c : ∀ j, Perm (Fin (M.N j))}
    (hb : Acts M x b) (hc : Acts M y c) : Acts M (x*y) (fun j => b j * c j) := by
  intro g a h
  simpa only [mul_assoc] using hb _ _ (hc _ _ h)

theorem tracks_of_acts {x : G} {b : ∀ j, Perm (Fin (M.N j))}
    (hb : Acts M x b) : Tracks M x b := by
  simpa only [mul_one] using hb _ _ (one M)

end
end Microstates.SoficNet
