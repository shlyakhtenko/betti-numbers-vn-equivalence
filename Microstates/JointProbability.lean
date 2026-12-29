import Microstates.HighProbability
import Microstates.GUE

namespace Microstates.JointProbability
open scoped Matrix.Norms.L2Operator
open Filter Topology MatrixTuple MicrostateProfile UniformLift HighProbability GUE
variable {A : Type*} [Semiring A] [Algebra ℂ A] {n : ℕ}
    {τ : A →ₗ[ℂ] ℂ} {X : Fin n → A} {S : ℕ → A} {R : ℝ}

def normControl (R : ℝ) : Prop :=
  ∀ j, holds law fun N ω => ‖(sampleMatrix N ω j).val‖ ≤ R

def converges (τ : A →ₗ[ℂ] ℂ) (X : Fin n → A) (R : ℝ) (M : ℕ → ℕ)
    (x : ∀ k, Space n (M k)) : Prop :=
  ∀ u, ∀ᶠ k in atTop, x k ∈ microstates τ X R u (M k)

def mixed (τ : A →ₗ[ℂ] ℂ) (X : Fin n → A) (S : ℕ → A) (R : ℝ) : Prop :=
  ∀ (M : ℕ → ℕ), Tendsto M atTop atTop → ∀ (x : ∀ k, Space n (M k)),
    converges τ X R M x → ∀ r (p : List (Fin (n+r))), 1 ≤ p.length → ∀ δ : ℝ, 0 < δ →
      holds (fun k => law (M k)) (fun k ω =>
        ‖tr (word (matrix (combine (x k) (sampleMatrix (M k) ω) r)) p) -
          τ (word (joint X S r) p)‖ < δ)

theorem sequence (hc : normControl R) (hm : mixed τ X S R)
    {M : ℕ → ℕ} (ht : Tendsto M atTop atTop) {x : ∀ k, Space n (M k)}
    (hx : converges τ X R M x) (r : ℕ) (u : Tolerance) :
    holds (fun k => law (M k)) (fun k ω => Joint τ X S R u r (x k) (sampleMatrix (M k) ω)) := by
  let W := {p : List (Fin (n+r)) | p.length ≤ u.m} ∩ {p | 1 ≤ p.length}
  have hw : W.Finite := (List.finite_length_le (Fin (n+r)) u.m).inter_of_left _
  have h₁ := HighProbability.finite (μ := fun k => law (M k)) (Set.finite_univ (α := Fin r))
    (fun j k ω => ‖(sampleMatrix (M k) ω j.val).val‖ ≤ R)
    (fun j _ => by
      have hj := hc j.val
      unfold holds at hj
      exact hj.comp ht)
  have h₂ := HighProbability.finite (μ := fun k => law (M k)) hw
    (fun p k ω => ‖tr (word (matrix (combine (x k) (sampleMatrix (M k) ω) r)) p) -
      τ (word (joint X S r) p)‖ < u.γ)
    (fun p hp => hm M ht x hx r p hp.2 _ u.pos)
  refine HighProbability.mono (both h₁ h₂) ?_
  filter_upwards [hx u] with k hk
  intro ω h
  refine ⟨?_, fun p hp hd => h.2 p ⟨hd,hp⟩⟩
  intro j
  rw [matrix_combine]
  cases j using Fin.addCases with
  | left j => simpa only [joint,Fin.append_left] using hk.1 j
  | right j => simpa only [joint,Fin.append_right] using h.1 j (Set.mem_univ _)

theorem uniform (hc : normControl R) (hm : mixed τ X S R) :
    Likely τ X S R law sampleMatrix := by
  intro r u
  by_contra h
  have bad (k : ℕ) : ∃ N ≥ k, ∃ x ∈ microstates τ X R (accuracy k) N,
      ¬ 1 / 2 < (law N).real {ω | Joint τ X S R u r x (sampleMatrix N ω)} := by
    by_contra! h'
    apply h
    refine ⟨accuracy k, ?_⟩
    filter_upwards [eventually_ge_atTop k] with N hN
    exact h' N hN
  choose M hM using bad
  choose x hx using fun k => (hM k).2
  have ht : Tendsto M atTop atTop := tendsto_atTop_mono (fun k => (hM k).1) tendsto_id
  have hi : converges τ X R M x := by
    intro i
    filter_upwards [eventually_fine i] with k hk
    exact MicrostateProfile.mono τ X R (j := accuracy k) hk.1 hk.2 (hx k).1
  obtain ⟨k,hk⟩ := (majority (sequence hc hm ht hi r u)).exists
  exact (hx k).2 hk

end Microstates.JointProbability
