import Microstates.Jones
import Microstates.VectorTests
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Finite sums of squared displacements and the vector form of Lemma 2.4. -/
namespace Microstates.Displacement
open WithLp
universe u
variable {G : Type u} [Group G]

/-- Index tests by functions on G, keeping the universe of a finite direct sum
the same as the universe of each of its summands. -/
def IsTest (ψ : G → ℝ) : Prop :=
  ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
    (ρ : G →* H ≃ₗᵢ[ℝ] H) (ξ : H), ∀ g, ψ g = ‖ρ g ξ - ξ‖ ^ 2

variable {ι : Type u} [Fintype ι] {H : ι → Type u}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]

noncomputable def directSum (ρ : ∀ i, G →* H i ≃ₗᵢ[ℝ] H i) :
    G →* PiLp 2 H ≃ₗᵢ[ℝ] PiLp 2 H where
  toFun g := LinearIsometryEquiv.piLpCongrRight 2 (fun i => ρ i g)
  map_one' := by
    apply LinearIsometryEquiv.ext
    intro x
    apply PiLp.ext
    intro i
    change ρ i 1 (x i) = x i
    rw [map_one]
    rfl
  map_mul' g k := by
    apply LinearIsometryEquiv.ext
    intro x
    apply PiLp.ext
    intro i
    change ρ i (g * k) (x i) = ρ i g (ρ i k (x i))
    rw [map_mul]
    rfl

theorem weighted_sum (ψ : ι → G → ℝ) (hψ : ∀ i, IsTest (ψ i))
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    IsTest (fun g => ∑ i, w i * ψ i g) := by
  unfold IsTest at *
  choose E N I C ρ ξ h using hψ
  let y : PiLp 2 E := toLp 2 (fun i => Real.sqrt (w i) • ξ i)
  refine ⟨PiLp 2 E, inferInstance, inferInstance, inferInstance, directSum ρ, y, ?_⟩
  intro g
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl ?_
  intro i _
  change w i * ψ i g = ‖ρ i g (Real.sqrt (w i) • ξ i) - Real.sqrt (w i) • ξ i‖ ^ 2
  rw [h, map_smul, ← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hw i)]

theorem summable {μ ψ : G → ℝ} (hs : Summable μ) (hp : ∀ g, 0 ≤ μ g)
    (hψ : IsTest ψ) : Summable fun g => μ g * ψ g := by
  obtain ⟨H, N, I, C, ρ, ξ, h⟩ := hψ
  simp only [h]
  exact Jones.summable_displacement ρ hs hp ξ

end Microstates.Displacement
