import Microstates.JetRepack
import Microstates.WickExpansion

/-! Relate the last-letter deletion expansion from Section 4 to all word cuts. -/
namespace Microstates.JetWick
open CutJet FreeConjugation WickChain WickExpansion JetUnion JetRepack CutCovariance
noncomputable section
variable {A : Type} [CStarAlgebra A] {τ : A →ₗ[ℂ] ℂ}
    {D : Option ℕ → StarSubalgebra ℂ A} {s : ℕ → A} {j : ℕ} {v : A}

def Acts (τ : A →ₗ[ℂ] ℂ) (D : Option ℕ → StarSubalgebra ℂ A) (j : ℕ)
    (v w : A) (d : Cuts A) : Prop :=
  ∀ ⦃x y⦄, Pair τ D j v x y → ∃ z, Pair τ D j v (w*x) z ∧
    ∀ a, τ (a*z) = d (j+1) a x + τ (a*w*y)

variable {w r : A} {d e : Cuts A}

theorem plus (h : Acts τ D j v w d) (g : Acts τ D j v r e) :
    Acts τ D j v (w+r) (d+e) := by
  intro x y p
  obtain ⟨a,ha,ea⟩ := h p
  obtain ⟨b,hb,eb⟩ := g p
  rw [add_mul]
  refine ⟨_, .add ha hb, fun c => ?_⟩
  simp only [Pi.add_apply, mul_add, add_mul, map_add, ea, eb]
  abel

theorem scale (c : ℂ) (h : Acts τ D j v w d) :
    Acts τ D j v (c • w) (c • d) := by
  intro x y p
  obtain ⟨a,ha,ea⟩ := h p
  rw [smul_mul_assoc]
  refine ⟨_, .smul c ha, fun b => ?_⟩
  simp [ea, mul_add]

theorem times (h : Acts τ D j v w d) (g : Acts τ D j v r e) :
    Acts τ D j v (w*r) (prod w r d e) := by
  intro x y p
  obtain ⟨b,hb,eb⟩ := g p
  obtain ⟨a,ha,ea⟩ := h hb
  rw [mul_assoc]
  refine ⟨a, ha, fun c => ?_⟩
  rw [ea, eb, prod, add_assoc, mul_assoc c w r]

theorem plain {i} (h1 : τ 1 = 1) (ne : i ≠ some j) (hw : w ∈ D i) (hd : ∀ a b, d (j+1) a b = 0) :
    Acts τ D j v w d := by
  intro x y p
  refine ⟨_, other h1 ne hw p, fun a => ?_⟩
  simp [mul_assoc, hd]

theorem allCuts {B : Set A} {K : Cuts A} (h1 : τ 1 = 1) (hf : Free τ D)
    (hb : B ⊆ D none) (hs : ∀ k, s (k+1) ∈ D (some k))
    (hw : ∀ k, Standard τ (s (k+1))) (hk : ∀ k a b, K (k+1) a b = τ a * τ b)
    (jet : Jet B (part color s true) K w d) (k : ℕ) :
    τ (s (k+1) * w) = d (k+1) 1 1 := by
  suffices Acts τ D k (s (k+1)) w d by
    obtain ⟨z,hz,ez⟩ := this .vac
    simpa using (trace hf (hs k) (hw k) hz).trans (by simpa using ez 1 :
      τ z = d (k+1) 1 1)
  induction jet with
  | base b => exact plain h1 (by simp) (hb b) (fun _ _ => rfl)
  | add _ _ h g => exact plus h g
  | sub _ _ h g =>
    simpa only [neg_one_smul, sub_eq_add_neg] using plus h (scale (-1) g)
  | smul c _ h => exact scale c h
  | mul _ _ h g => exact times h g
  | letter m =>
    cases m with
    | zero =>
      exact plain (i := none) h1 (by simp) (by simp [part, color]) (by simp [atom])
    | succ m =>
      change Acts τ D k (s (k+1)) (s (m+1)) _
      by_cases eq : m = k
      · subst m
        intro x y p
        refine ⟨_, special h1 hf (hs k) (hw k) p, fun a => ?_⟩
        simp [atom, hk, mul_add, mul_assoc, add_comm, mul_comm]
      · exact plain h1 (by simpa using eq : some m ≠ some k) (hs m)
          (by simp [atom, Ne.symm eq])

theorem inactive {B : Set A} {K : Cuts A} (j : Jet B s K w d)
    (n : ℕ) (h : ∀ a b, K n a b = 0) : ∀ a b, d n a b = 0 := by
  induction j with
  | base _ => exact fun _ _ => rfl
  | letter _ => simp [atom, h]
  | add _ _ ih ig => simp [ih, ig]
  | sub _ _ ih ig => simp [ih, ig]
  | smul _ _ ih => simp [ih]
  | mul _ _ ih ig => simp [prod, ih, ig]

theorem tailLaw {B : Set A} {I : Type} [Fintype I] (p : I → A)
    (h1 : τ 1 = 1) (hf : Free τ D)
    (hb : B ⊆ D none) (hs : ∀ k, s (k+1) ∈ D (some k))
    (hw : ∀ k, Standard τ (s (k+1))) :
    Law τ B (part color s true) (part color (initial p τ) true) := by
  intro x d jet n
  cases n with
  | zero =>
    rw [inactive jet 0 (fun _ _ => rfl)]
    simp [part, color]
  | succ k => exact allCuts h1 hf hb hs hw (fun _ _ _ => rfl) jet k

end
end Microstates.JetWick
