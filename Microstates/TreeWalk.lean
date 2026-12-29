import Microstates.TreeAverage

namespace Microstates.TreeWalk
open Filter Topology TreeAverage
variable {V : Type*} (P : (V → ℝ) →ₗ[ℝ] (V → ℝ))

def Copy (x y : V) : Prop := ∀ f, P f x = f y

/-- On a doubly infinite chain the next step chooses either direction equally. -/
def Along (R : V → V → Prop) : Prop :=
  ∀ x y, R x y → ∃ z, R y z ∧ ∀ f, 2 * P f y = f x + f z

def Edge (R : V → V → Prop) (x y : V) : Prop :=
  Copy P x y ∨ Copy P y x ∨ R x y

variable (contract : ∀ (f : V → ℝ) (C : ℝ), (∀ x, |f x| ≤ C) → ∀ x, |P f x| ≤ C)
    {f : V → ℝ} {C : ℝ} (hb : ∀ x, |f x| ≤ C)
include contract hb

theorem single {x y : V} (h : Copy P x y) :
    Tendsto (fun n => avg P n f y - avg P n f x) atTop (𝓝 0) := by
  have hd : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * (2*C)) atTop (𝓝 0) := by
    simpa using (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.mul_const (2*C)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hd.eventually (gt_mem_nhds hε)] with n hn
  rw [Real.dist_eq, sub_zero, ← h (avg P n f)]
  exact (defect P contract hb n x).trans_lt hn

variable {R : V → V → Prop} (hr : Along P R)
include hr

theorem edge {x y : V} (h : Edge P R x y) :
    Tendsto (fun n => avg P n f y - avg P n f x) atTop (𝓝 0) := by
  rcases h with h|h|h
  · exact single P contract hb h
  · simpa only [neg_sub, neg_zero] using (single P contract hb h).neg
  have hd : Tendsto (fun n : ℕ => 2 * ((n : ℝ)⁻¹ * (2*C))) atTop (𝓝 0) := by
    simpa using ((tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.mul_const (2*C)).const_mul 2
  refine TreeSlope.flatten hd (bounded P contract hb) ?_ h
  intro k a b hab
  obtain ⟨z,hz,he⟩ := hr a b hab
  refine ⟨z,hz,?_⟩
  have e := abs_le.mp (defect P contract hb k b)
  rw [abs_le]
  constructor <;> linarith [he (avg P k f)]

theorem connected {x y : V} (h : Relation.ReflTransGen (Edge P R) x y) :
    Tendsto (fun n => avg P n f y - avg P n f x) atTop (𝓝 0) := by
  induction h with
  | refl => simp
  | tail _ he ih =>
    simpa only [sub_add_sub_cancel, add_zero] using (edge P contract hb hr he).add ih

end Microstates.TreeWalk
