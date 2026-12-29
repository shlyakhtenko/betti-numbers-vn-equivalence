import Microstates.MicrostateProfile

/-! Jung, A free entropy dimension lemma, Definition 2.1, Remark 2.3 and
Corollary 2.4. We use the fixed-cutoff packing formulation as the definition
on tuples with finite-dimensional approximants. The size limsup below runs
only through nonempty packings, so the logarithm never needs a zero argument. -/
namespace Microstates.Jung
open Filter Topology AsymptoticPacking MicrostateProfile Clouds
open scoped Filter
noncomputable section

def sizes (m : ℕ → ℕ) := (atTop : Filter ℕ) ⊓ 𝓟 {N | 0 < m N}

theorem nonempty_rate {m : ℕ → ℕ} (hne : ∃ᶠ N in atTop, 0 < m N)
    (hb : IsBoundedUnder (· ≤ ·) atTop (fun N => normalized N (m N))) :
    limsup (fun N => Real.log (m N : ℝ) / (N : ℝ)^2) (sizes m) =
      limsup (fun N => normalized N (m N)) atTop := by
  haveI : (sizes m).NeBot := frequently_iff_neBot.mp hne
  have hl : sizes m ≤ atTop := inf_le_left
  have eq : (fun N => Real.log (m N : ℝ) / (N : ℝ)^2) =ᶠ[sizes m]
      (fun N => normalized N (m N)) := by
    filter_upwards [show ∀ᶠ N in sizes m, 0 < m N from
      eventually_inf_principal.mpr (.of_forall fun _ h => h)] with N h
    have hh : (1 : ℝ) ≤ m N := by exact_mod_cast h
    rw [normalized,max_eq_right hh]
  rw [limsup_congr eq]
  have hc := isCoboundedUnder_le_of_eventually_le (sizes m) (x := (0 : ℝ))
    (Eventually.of_forall fun N => normalized_nonneg N (m N))
  refine le_antisymm (limsup_le_limsup_of_le hl hc hb)
    ((le_limsup_iff hc (IsBoundedUnder.mono hl hb)).mpr ?_)
  intro a ha
  exact frequently_inf_principal.mpr (frequent_positive hne ha)

variable {A : Type*} [NormedRing A] [Algebra ℂ A] {n : ℕ} (τ : A →ₗ[ℂ] ℂ) (X : Fin n → A)

/-- A fixed cutoff strictly exceeding the norm of every coordinate. -/
def cutoff := 16 + ‖X‖

omit [Algebra ℂ A] in
theorem cutoff_ge : 16 ≤ cutoff X := le_add_of_nonneg_right (norm_nonneg _)

omit [Algebra ℂ A] in
theorem cutoff_lt (i : Fin n) : ‖X i‖ < cutoff X :=
  (norm_le_pi_norm X i).trans_lt (lt_add_of_pos_left _ (by norm_num : (0 : ℝ) < 16))

def count (a : ℝ) (t : Tolerance) (N : ℕ) :=
  number a (microstates τ X (cutoff X) t N)

def packing (a : ℝ) : ℝ :=
  ⨅ t : Tolerance, limsup (fun N => Real.log (count τ X a t N : ℝ) / (N : ℝ)^2)
    (sizes (count τ X a t))

/-- Modified free entropy dimension in the packing convention, for approximable tuples. -/
def deltaZero (_h : Approximable τ X (cutoff X)) : ℝ :=
  limsup (fun a => packing τ X a / |Real.log a|) (𝓝[>] (0 : ℝ))

theorem packing_eq (h : Approximable τ X (cutoff X)) {a : ℝ} (ha : 0 < a) :
    packing τ X a = MicrostateProfile.profile τ X (cutoff X) a := by
  have hR : 0 ≤ cutoff X := le_trans (by norm_num) (cutoff_ge X)
  unfold packing MicrostateProfile.profile AsymptoticPacking.profile
  apply iInf_congr
  intro t
  apply nonempty_rate (m := count τ X a t) _ (bounded τ X hR ha t)
  refine (h t).mono fun N hn => number_pos ?_ ha hn
  exact (isCompact_closedBall _ _).totallyBounded.subset (cutoff_ball τ X hR t N)

theorem deltaZero_eq (h : Approximable τ X (cutoff X)) :
    deltaZero τ X h = dimension τ X (cutoff X) := by
  apply limsup_congr
  filter_upwards [eventually_mem_nhdsWithin] with a ha
  exact congrArg (fun u => u / |Real.log a|) (packing_eq τ X h ha)

end
end Microstates.Jung
