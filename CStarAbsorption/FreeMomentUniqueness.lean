import CStarAbsorption.ClosureVanishing

/-! # Mixed moments are determined by free marginals -/
namespace CStarAbsorption

variable {ι A : Type*} [Ring A] [Algebra ℂ A]

/-- A product of centered factor elements with adjacent factor indices distinct.
The optional index records the first factor; `none` is the empty word. -/
inductive CenteredReducedWord (S : ι → Subalgebra ℂ A) (φ : A →ₗ[ℂ] ℂ) :
    Option ι → A → Prop
  | nil : CenteredReducedWord S φ none 1
  | cons (i : ι) (a : A) (ha : a ∈ S i) (hc : φ a = 0)
      {j : Option ι} {x : A} (hx : CenteredReducedWord S φ j x)
      (hj : j ≠ some i) : CenteredReducedWord S φ (some i) (a * x)

noncomputable def reducedWordSpan (S : ι → Subalgebra ℂ A) (φ : A →ₗ[ℂ] ℂ) :
    Submodule ℂ A := Submodule.span ℂ {x | ∃ j, CenteredReducedWord S φ j x}

theorem reducedWord_mem_span (S : ι → Subalgebra ℂ A) (φ : A →ₗ[ℂ] ℂ)
    {j : Option ι} {x : A} (hx : CenteredReducedWord S φ j x) :
    x ∈ reducedWordSpan S φ := Submodule.subset_span ⟨j, hx⟩

theorem reducedWordSpan_one (S : ι → Subalgebra ℂ A) (φ : A →ₗ[ℂ] ℂ) :
    (1 : A) ∈ reducedWordSpan S φ := reducedWord_mem_span S φ .nil

theorem center_mem_factor (S : ι → Subalgebra ℂ A) (φ : A →ₗ[ℂ] ℂ)
    {i : ι} {a : A} (ha : a ∈ S i) : a - φ a • 1 ∈ S i :=
  (S i).sub_mem ha ((S i).smul_mem ((S i).one_mem) (φ a))

theorem center_functional_zero (φ : A →ₗ[ℂ] ℂ) (hφ : φ 1 = 1) (a : A) :
    φ (a - φ a • 1) = 0 := by simp [hφ]

theorem factor_mul_reducedWord_of_ne
    (S : ι → Subalgebra ℂ A) (φ : A →ₗ[ℂ] ℂ) (hφ : φ 1 = 1)
    {i : ι} {a : A} (ha : a ∈ S i) {j : Option ι} {x : A}
    (hx : CenteredReducedWord S φ j x) (hj : j ≠ some i) :
    a * x ∈ reducedWordSpan S φ := by
  have hc := reducedWord_mem_span S φ
    (CenteredReducedWord.cons i (a - φ a • 1) (center_mem_factor S φ ha)
      (center_functional_zero φ hφ a) hx hj)
  have hs := (reducedWordSpan S φ).smul_mem (φ a) (reducedWord_mem_span S φ hx)
  simpa only [sub_mul, smul_mul_assoc, one_mul, sub_add_cancel] using
    (reducedWordSpan S φ).add_mem hc hs

theorem factor_mul_reducedWord
    (S : ι → Subalgebra ℂ A) (φ : A →ₗ[ℂ] ℂ) (hφ : φ 1 = 1)
    {i : ι} {a : A} (ha : a ∈ S i) {j : Option ι} {x : A}
    (hx : CenteredReducedWord S φ j x) : a * x ∈ reducedWordSpan S φ := by
  classical
  cases hx with
  | nil => exact factor_mul_reducedWord_of_ne S φ hφ ha .nil (by simp)
  | @cons k b hb hc j x hx hj =>
    by_cases hik : i = k
    · subst k
      simpa only [mul_assoc] using
        factor_mul_reducedWord_of_ne S φ hφ ((S i).mul_mem ha hb) hx hj
    · exact factor_mul_reducedWord_of_ne S φ hφ ha
        (.cons k b hb hc hx hj) (by simpa using Ne.symm hik)

theorem factor_mul_reducedWordSpan
    (S : ι → Subalgebra ℂ A) (φ : A →ₗ[ℂ] ℂ) (hφ : φ 1 = 1)
    {i : ι} {a : A} (ha : a ∈ S i) {x : A} (hx : x ∈ reducedWordSpan S φ) :
    a * x ∈ reducedWordSpan S φ := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, hj⟩ := hx
    exact factor_mul_reducedWord S φ hφ ha hj
  | zero => simpa only [mul_zero] using (reducedWordSpan S φ).zero_mem
  | add x y hx hy ihx ihy =>
    simpa only [mul_add] using (reducedWordSpan S φ).add_mem ihx ihy
  | smul c x hx ih =>
    simpa only [mul_smul_comm] using (reducedWordSpan S φ).smul_mem c ih

theorem adjoin_factors_mul_reducedWordSpan
    (S : ι → Subalgebra ℂ A) (φ : A →ₗ[ℂ] ℂ) (hφ : φ 1 = 1)
    {a : A} (ha : a ∈ Algebra.adjoin ℂ {a | ∃ i, a ∈ S i}) :
    ∀ x ∈ reducedWordSpan S φ, a * x ∈ reducedWordSpan S φ := by
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨i, hi⟩ := ha
    exact fun x hx => factor_mul_reducedWordSpan S φ hφ hi hx
  | algebraMap c =>
    intro x hx
    simpa only [Algebra.smul_def] using (reducedWordSpan S φ).smul_mem c hx
  | add a b ha hb iha ihb =>
    intro x hx
    simpa only [add_mul] using (reducedWordSpan S φ).add_mem (iha x hx) (ihb x hx)
  | mul a b ha hb iha ihb =>
    intro x hx
    simpa only [mul_assoc] using iha (b * x) (ihb x hx)

theorem adjoin_factors_le_reducedWordSpan
    (S : ι → Subalgebra ℂ A) (φ : A →ₗ[ℂ] ℂ) (hφ : φ 1 = 1) :
    (Algebra.adjoin ℂ {a | ∃ i, a ∈ S i}).toSubmodule ≤ reducedWordSpan S φ := by
  intro a ha
  simpa only [mul_one] using
    adjoin_factors_mul_reducedWordSpan S φ hφ ha 1 (reducedWordSpan_one S φ)

theorem reducedWord_mem_adjoin (S : ι → Subalgebra ℂ A) (φ : A →ₗ[ℂ] ℂ)
    {j : Option ι} {x : A} (hx : CenteredReducedWord S φ j x) :
    x ∈ Algebra.adjoin ℂ {a | ∃ i, a ∈ S i} := by
  induction hx with
  | nil => exact one_mem _
  | cons i a ha hc hx hj ih =>
    exact mul_mem (Algebra.subset_adjoin ⟨i, ha⟩) ih

theorem reducedWordSpan_eq_adjoin
    (S : ι → Subalgebra ℂ A) (φ : A →ₗ[ℂ] ℂ) (hφ : φ 1 = 1) :
    reducedWordSpan S φ = (Algebra.adjoin ℂ {a | ∃ i, a ∈ S i}).toSubmodule := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro x ⟨j, hx⟩
    exact reducedWord_mem_adjoin S φ hx
  · exact adjoin_factors_le_reducedWordSpan S φ hφ

theorem centeredReducedWord_transfer
    (S : ι → Subalgebra ℂ A) (φ ψ : A →ₗ[ℂ] ℂ)
    (hm : ∀ i a, a ∈ S i → φ a = ψ a)
    {j : Option ι} {x : A} (hx : CenteredReducedWord S φ j x) :
    CenteredReducedWord S ψ j x := by
  induction hx with
  | nil => exact .nil
  | cons i a ha hc hx hj ih =>
    exact .cons i a ha ((hm i a ha).symm.trans hc) ih hj

/-- Algebraic freeness: every nonempty centered alternating word has zero state. -/
def FreeFactorFamily (S : ι → Subalgebra ℂ A) (φ : A →ₗ[ℂ] ℂ) : Prop :=
  ∀ i x, CenteredReducedWord S φ (some i) x → φ x = 0

theorem free_marginal_state_unique
    (S : ι → Subalgebra ℂ A) (φ ψ : A →ₗ[ℂ] ℂ)
    (hφ : φ 1 = 1) (hψ : ψ 1 = 1)
    (hm : ∀ i a, a ∈ S i → φ a = ψ a)
    (hfφ : FreeFactorFamily S φ) (hfψ : FreeFactorFamily S ψ)
    {a : A} (ha : a ∈ Algebra.adjoin ℂ {a | ∃ i, a ∈ S i}) : φ a = ψ a := by
  have hs := adjoin_factors_le_reducedWordSpan S φ hφ ha
  clear ha
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, hj⟩ := hx
    cases hj with
    | nil => exact hφ.trans hψ.symm
    | cons i a ha hc hx hj =>
      exact (hfφ i _ (.cons i a ha hc hx hj)).trans
        (hfψ i _ (centeredReducedWord_transfer S φ ψ hm (.cons i a ha hc hx hj))).symm
  | zero => simp only [map_zero]
  | add x y hx hy ihx ihy => simp only [map_add, ihx, ihy]
  | smul c x hx ih => simp only [map_smul, ih]

theorem free_marginal_state_eq
    (S : ι → Subalgebra ℂ A) (φ ψ : A →ₗ[ℂ] ℂ)
    (hφ : φ 1 = 1) (hψ : ψ 1 = 1)
    (hm : ∀ i a, a ∈ S i → φ a = ψ a)
    (hfφ : FreeFactorFamily S φ) (hfψ : FreeFactorFamily S ψ)
    (hgen : Algebra.adjoin ℂ {a | ∃ i, a ∈ S i} = ⊤) : φ = ψ := by
  ext a
  apply free_marginal_state_unique S φ ψ hφ hψ hm hfφ hfψ
  rw [hgen]
  trivial

/-- Continuous free states are determined on the closure of the generated algebra. -/
theorem free_marginal_state_unique_closure [TopologicalSpace A]
    (S : ι → Subalgebra ℂ A) (φ ψ : A →ₗ[ℂ] ℂ)
    (hφ : φ 1 = 1) (hψ : ψ 1 = 1)
    (hm : ∀ i a, a ∈ S i → φ a = ψ a)
    (hfφ : FreeFactorFamily S φ) (hfψ : FreeFactorFamily S ψ)
    (hcφ : Continuous φ) (hcψ : Continuous ψ)
    {a : A} (ha : a ∈ closure (Algebra.adjoin ℂ {a | ∃ i, a ∈ S i} : Set A)) :
    φ a = ψ a :=
  closure_minimal (fun _ hx => free_marginal_state_unique S φ ψ hφ hψ hm hfφ hfψ hx)
    (isClosed_eq hcφ hcψ) ha

noncomputable def alternatingCenteredSets (S : Bool → Subalgebra ℂ A)
    (φ : A →ₗ[ℂ] ℂ) : Bool → ℕ → List (Set A)
  | _, 0 => []
  | b, n + 1 => {a | a ∈ S b ∧ φ a = 0} :: alternatingCenteredSets S φ (!b) n

theorem centeredReducedWord_bool_list
    (S : Bool → Subalgebra ℂ A) (φ : A →ₗ[ℂ] ℂ)
    {j : Option Bool} {x : A} (hx : CenteredReducedWord S φ j x) :
    ∀ b, (j = none ∨ j = some b) → ∃ (n : ℕ) (ys : List A),
      x = ys.prod ∧ (j = none ↔ n = 0) ∧
        List.Forall₂ (fun a s => a ∈ s) ys (alternatingCenteredSets S φ b n) := by
  induction hx with
  | nil =>
    intro b _
    exact ⟨0, [], rfl, by simp, List.Forall₂.nil⟩
  | @cons k a ha hc j x hx hj ih =>
    intro b hb
    have hkb : k = b := by simpa using hb
    subst b
    have ht : j = none ∨ j = some (!k) := by
      cases j with
      | none => exact Or.inl rfl
      | some c =>
        right
        cases c <;> cases k <;> simp_all
    obtain ⟨n, ys, heq, hn, hys⟩ := ih (!k) ht
    refine ⟨n + 1, a :: ys, ?_, by simp, ?_⟩
    · simp only [List.prod_cons, heq]
    · exact List.Forall₂.cons ⟨ha, hc⟩ hys

theorem freeFactorFamily_of_alternating
    (S : Bool → Subalgebra ℂ A) (φ : A →ₗ[ℂ] ℂ)
    (hf : ∀ b n, n ≠ 0 → ∀ ys : List A,
      List.Forall₂ (fun a s => a ∈ s) ys (alternatingCenteredSets S φ b n) →
        φ ys.prod = 0) : FreeFactorFamily S φ := by
  intro b x hx
  obtain ⟨n, ys, rfl, hn, hys⟩ := centeredReducedWord_bool_list S φ hx b (Or.inr rfl)
  exact hf b n (by simpa using hn.not.mp (by simp)) ys hys

theorem closedFactor_alternatingSets (G : Type*) [Group G] (b : Bool) (n : ℕ) :
    alternatingCenteredSets (fun b => (polynomialFactor G b).topologicalClosure)
      (vacuumFunctionalCLM G).toLinearMap b n = alternatingClosedFactorSets G b n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    simpa only [alternatingCenteredSets, alternatingClosedFactorSets] using
      congrArg (List.cons (centeredClosedFactorSet G b)) (ih (!b))

/-- The concrete completed group/semicircular factors satisfy the freeness interface. -/
theorem completed_factors_free (G : Type*) [Group G] :
    FreeFactorFamily (fun b => (polynomialFactor G b).topologicalClosure)
      (vacuumFunctionalCLM G).toLinearMap := by
  apply freeFactorFamily_of_alternating
  intro b n hn ys hys
  rw [closedFactor_alternatingSets] at hys
  exact alternating_centered_closed_factors_trace_zero b n hn ys hys

end CStarAbsorption
