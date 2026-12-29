import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Displacement along words and the uniform constant of Proposition 2.3

For a finite generating set the sum of squared generator displacements controls every
word. We use signed words, which for a symmetric set give the manuscript's length.
-/

namespace Microstates.WordBound

open scoped Pointwise
noncomputable section

variable {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Shortest length with letters in `F ∪ F⁻¹`. All subsequent uses assume generation. -/
def wordLength (F : Finset G) (g : G) : ℕ :=
  sInf {n | ∃ w : List G, (∀ a ∈ w, a ∈ (F : Set G) ∪ (F : Set G)⁻¹) ∧
    w.prod = g ∧ w.length = n}

/-- Choose a shortest representing word in the generating set and its inverses. -/
theorem shortest_word {F : Finset G} (hF : Subgroup.closure (F : Set G) = ⊤) (g : G) :
    ∃ w : List G, (∀ a ∈ w, a ∈ (F : Set G) ∪ (F : Set G)⁻¹) ∧
      w.prod = g ∧ w.length = wordLength F g := by
  have hg : g ∈ (Subgroup.closure (F : Set G)).toSubmonoid := by
    rw [hF]
    exact Subgroup.mem_top g
  rw [Subgroup.closure_toSubmonoid] at hg
  obtain ⟨w, hw, hprod⟩ := Submonoid.exists_list_of_mem_closure hg
  unfold wordLength
  exact Nat.sInf_mem (s := {n | ∃ v : List G,
    (∀ a ∈ v, a ∈ (F : Set G) ∪ (F : Set G)⁻¹) ∧ v.prod = g ∧ v.length = n})
    ⟨w.length, w, hw, hprod, rfl⟩

variable (ρ : G →* H ≃ₗᵢ[ℝ] H) (ξ : H)

/-- The function ψ used for one vector test in Lemma 2.4. -/
def displacement (g : G) : ℝ := ‖ρ g ξ - ξ‖ ^ 2

/-- Energy measured on the generating set. -/
def energy (F : Finset G) : ℝ := ∑ g ∈ F, displacement ρ ξ g

theorem norm_inv (g : G) : ‖ρ g⁻¹ ξ - ξ‖ = ‖ρ g ξ - ξ‖ := by
  rw [← (ρ g).norm_map (ρ g⁻¹ ξ - ξ), map_sub, map_inv,
    LinearIsometryEquiv.coe_inv, LinearIsometryEquiv.apply_symm_apply, norm_sub_rev]

theorem norm_mul (g h : G) : ‖ρ (g * h) ξ - ξ‖ ≤ ‖ρ h ξ - ξ‖ + ‖ρ g ξ - ξ‖ := by
  calc
    _ ≤ ‖ρ (g * h) ξ - ρ g ξ‖ + ‖ρ g ξ - ξ‖ := by
      simp only [← dist_eq_norm]
      exact dist_triangle _ _ _
    _ = _ := by rw [map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply, ← map_sub,
      LinearIsometryEquiv.norm_map]

/-- Control by word length, for any orthogonal representation and test vector. -/
theorem displacement_le {F : Finset G} (hF : Subgroup.closure (F : Set G) = ⊤) (g : G) :
    ‖ρ g ξ - ξ‖ ≤ (wordLength F g : ℝ) * Real.sqrt (energy ρ ξ F) := by
  have ha (a : G) (ha : a ∈ F) : ‖ρ a ξ - ξ‖ ≤ Real.sqrt (energy ρ ξ F) := by
    apply Real.le_sqrt_of_sq_le
    exact Finset.single_le_sum (f := displacement ρ ξ) (fun _ _ ↦ sq_nonneg _) ha
  obtain ⟨w, hw, hp, hl⟩ := shortest_word hF g
  rw [← hl, ← hp]
  clear hl hp
  induction w with
  | nil => simp
  | cons a w ih =>
    have he : ‖ρ a ξ - ξ‖ ≤ Real.sqrt (energy ρ ξ F) := by
      rcases hw a List.mem_cons_self with h | h
      · exact ha a h
      · rw [← norm_inv ρ ξ a]
        exact ha a⁻¹ h
    rw [List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact (norm_mul ρ ξ a w.prod).trans
      (add_le_add (ih fun b hb ↦ hw b (List.mem_cons_of_mem _ hb)) he)

/-- The zero-energy case needs no normalization. Every vector is fixed if its test vanishes. -/
theorem fixed_of_energy_zero {F : Finset G} (hF : Subgroup.closure (F : Set G) = ⊤)
    (hz : energy ρ ξ F = 0) (g : G) : ρ g ξ = ξ := by
  have h := displacement_le ρ ξ hF g
  rw [hz, Real.sqrt_zero, mul_zero] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))

/-- The number `C` in Proposition 2.3 depends only on the support, rank and generators. -/
def constant (F Y : Finset G) (r : ℝ) : ℝ :=
  1 + Real.sqrt 2 * r * ∑ g ∈ Y, (wordLength F g : ℝ)

theorem constant_pos (F Y : Finset G) {r : ℝ} (hr : 0 ≤ r) : 0 < constant F Y r := by
  unfold constant
  positivity

/-- Combine the overlap control of Lemma 2.7 with the trace estimate of Lemma 2.6. -/
theorem trace_loss {F Y : Finset G} (hF : Subgroup.closure (F : Set G) = ⊤)
    {r K loss : ℝ} (hr : 0 ≤ r) (hK : 0 < K)
    (hn : energy ρ ξ F = constant F Y r ^ 2 / K ^ 2)
    (q : G → ℝ) (hq : ∀ g ∈ Y, 1 - q g ≤ Real.sqrt (2 * displacement ρ ξ g))
    (ht : loss ≤ r * ∑ g ∈ Y, (1 - q g)) :
    loss ≤ constant F Y r ^ 2 / K := by
  have hc := constant_pos F Y hr
  have hs : Real.sqrt (energy ρ ξ F) = constant F Y r / K := by
    rw [hn, ← div_pow, Real.sqrt_sq (div_pos hc hK).le]
  have h (g : G) (hg : g ∈ Y) :
      1 - q g ≤ (wordLength F g : ℝ) * (Real.sqrt 2 * (constant F Y r / K)) := by
    have hb := displacement_le ρ ξ hF g
    rw [hs] at hb
    refine (hq g hg).trans ?_
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), displacement, Real.sqrt_sq (norm_nonneg _)]
    exact (mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)).trans_eq (by ring)
  refine ht.trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum h) hr).trans ?_)
  rw [← Finset.sum_mul]
  calc
    _ = (constant F Y r - 1) * (constant F Y r / K) := by unfold constant; ring
    _ ≤ constant F Y r * (constant F Y r / K) :=
      mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (div_pos hc hK).le
    _ = _ := by ring

theorem displacement_smul (c : ℝ) (g : G) :
    displacement ρ (c • ξ) g = c ^ 2 * displacement ρ ξ g := by
  simp only [displacement, map_smul, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

theorem energy_smul (F : Finset G) (c : ℝ) :
    energy ρ (c • ξ) F = c ^ 2 * energy ρ ξ F := by
  simp only [energy, displacement_smul, Finset.mul_sum]

/-- Normalize any non-invariant test vector to the energy level used in Proposition 2.3. -/
theorem normalize {F Y : Finset G} {r K : ℝ} (hr : 0 ≤ r) (hK : 0 < K)
    (he : 0 < energy ρ ξ F) :
    ∃ c : ℝ, 0 < c ∧ energy ρ (c • ξ) F = constant F Y r ^ 2 / K ^ 2 := by
  have hc := constant_pos F Y hr
  refine ⟨constant F Y r / K / Real.sqrt (energy ρ ξ F), by positivity, ?_⟩
  rw [energy_smul, div_pow, Real.sq_sqrt he.le, div_pow, div_mul_cancel₀ _ he.ne']

/-- From the normalized inputs of Lemmas 2.5–2.7 to the single-vector inequality required
in Lemma 2.4. The type `A` may be the subtype of real matrices between 0 and P; `base` is P,
`loss` is the trace defect and `mass` is the squared coefficient norm. -/
theorem vector_test_of_normalized {F Y : Finset G} (hF : Subgroup.closure (F : Set G) = ⊤)
    {r K : ℝ} (hr : 0 ≤ r) (hK : 0 < K)
    {A : Type*} (loss : A → ℝ) (mass : A → G → ℝ) (base : A) (hp : loss base = 0)
    (hinput : ∀ η : H, energy ρ η F = constant F Y r ^ 2 / K ^ 2 →
      ∃ (X : A) (q : G → ℝ),
        (∀ g ∈ Y, 1 - q g ≤ Real.sqrt (2 * displacement ρ η g)) ∧
        loss X ≤ r * ∑ g ∈ Y, (1 - q g) ∧
        Summable (fun g ↦ displacement ρ η g * mass X g) ∧
        (∑' g, displacement ρ η g * mass X g) ≤ loss X) :
    ∃ X : A, loss X ≤ constant F Y r ^ 2 / K ∧
      Summable (fun g ↦ displacement ρ ξ g * mass X g) ∧
      (∑' g, displacement ρ ξ g * mass X g) ≤ K * energy ρ ξ F := by
  have he : 0 ≤ energy ρ ξ F := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases he.eq_or_lt with hz | he
  · have hzero (g : G) : displacement ρ ξ g = 0 := by
      simp [displacement, fixed_of_energy_zero ρ ξ hF hz.symm g]
    refine ⟨base, hp.trans_le (by positivity), ?_⟩
    simp [hzero, ← hz]
  obtain ⟨c, hc, hn⟩ := normalize ρ ξ (Y := Y) hr hK he
  obtain ⟨X, q, hq, ht, hs, hb⟩ := hinput _ hn
  have htrace := trace_loss ρ (c • ξ) hF hr hK hn q hq ht
  have hbound : (∑' g, displacement ρ (c • ξ) g * mass X g) ≤ K * energy ρ (c • ξ) F := by
    refine hb.trans (htrace.trans_eq ?_)
    rw [hn]
    field_simp
  simp only [energy_smul, displacement_smul, mul_assoc, tsum_mul_left] at hs hbound
  refine ⟨X, htrace, (summable_mul_left_iff (pow_pos hc 2).ne').mp hs, ?_⟩
  rw [mul_left_comm K] at hbound
  exact le_of_mul_le_mul_left hbound (pow_pos hc 2)

end
end Microstates.WordBound
