import Microstates.ProjectedLimit
import Microstates.FreeProjection
import Microstates.LossContinuity
import Microstates.IncrementLaw

/-! Projecting the integral equation via freeness of the future. -/
namespace Microstates.FutureProjection

open TraceDistance TraceProjection FreeProjection FreeConjugation StepIsometry
variable {A I : Type*} [CStarAlgebra A] {τ : A →ₗ[ℂ] ℂ}
  {W B : ℝ → StarSubalgebra ℂ A} {S : ℝ → I → A} {P : ℝ → A →ₗ[ℂ] A}

/-- Over (s,t] regard all the future increments as one free algebra. -/
def Future (τ : A →ₗ[ℂ] ℂ) (W B : ℝ → StarSubalgebra ℂ A) (S : ℝ → I → A) : Prop :=
  ∀ s t : ℝ, 0 ≤ s → s ≤ t → ∃ D : Option Unit → StarSubalgebra ℂ A,
    D none = W s ∧ Free τ D ∧ Generates τ D (B s) (B t) ∧
    ∀ b ∈ Set.Icc s t, ∀ i, S b i - S s i ∈ D (some ())

variable (ht : FaithfulTrace τ) (hf : Future τ W B S)
  (hin : ∀ s ≥ 0, B s ≤ W s) (hE : ∀ s ≥ 0, IsExpectation τ (B s) (P s))
include ht hf hin hE

theorem past (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (x : A) (hx : x ∈ W s) :
    P t x = P s x := by
  obtain ⟨D,hD,hfree,hgen,_⟩ := hf s t hs hst
  exact project_past ht (by rw [hD]; exact hin s hs) hfree (hE s hs) hgen
    (hE t (hs.trans hst)) (hD.symm ▸ hx)

theorem step (hl : IncrementLaw.Law τ W S)
    {U V : ℝ → I → A} (hU : Adapted W U) (hV : Adapted W V)
    (F : Finset I) (z : ℝ → I → ℂ) {u : ℕ → ℝ} {n : ℕ} {t : ℝ}
    (p : InverseRotation.Partition u n t) :
    P t (integral F S z U V u n) =
      integral F S z (fun s i => P s (U s i)) (fun s i => P s (V s i)) u n := by
  unfold integral
  rw [map_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn := Finset.mem_range.mp hk
  have ha := p.nonneg k
  have hab : u k ≤ u (k + 1) := p.mono (Nat.le_succ _)
  have hbt := p.le_end hkn
  obtain ⟨D,hD,hfree,hgen,hmem⟩ := hf _ _ ha (hab.trans hbt)
  unfold slice
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [piece, piece, map_smul]
  have hb : B (u k) ≤ D none := hD.symm ▸ hin _ ha
  exact congrArg (z (u k) i • ·) (project_increment ht hb hfree (hE _ ha) hgen
    (hE t (ha.trans (hab.trans hbt))) (hD.symm ▸ hU _ ha i)
    (hmem _ ⟨hab,hbt⟩ i) (hl.centered _ _ ha hab i) (hD.symm ▸ hV _ ha i))

end Microstates.FutureProjection
