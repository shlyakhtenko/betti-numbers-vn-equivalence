import Microstates.PaddedTuple
import Microstates.PaddingMoment
import Microstates.BlockRate

namespace Microstates.TraceMixture
open MicrostateProfile MatrixTuple PaddingRatio PaddedTuple Filter
open scoped Matrix.Norms.L2Operator
variable {A : Type*} [NormedRing A] [Algebra ℂ A] {n : ℕ}
    {τ σ ρ : A →ₗ[ℂ] ℂ} {a : ℝ} (X : Fin n → A)

def Models (ρ : A →ₗ[ℂ] ℂ) : Prop :=
  ∀ s : Tolerance, ∃ K : ℕ, 0 < K ∧ (microstates ρ X (Jung.cutoff X) s K).Nonempty

theorem models (h : Approximable ρ X (Jung.cutoff X)) : Models X ρ := by
  intro s
  obtain ⟨K,hK,h'⟩ := frequently_atTop.mp (h s) 1
  exact ⟨K,hK,h'⟩

theorem extension (ha : 0 < a) (hb : a ≤ 1)
    (mix : ∀ b, σ b = a • τ b + (1-a) • ρ b) (hρ : Models X ρ) :
    BlockRate.Extension τ X σ X := by
  refine ⟨a⁻¹,(one_le_inv₀ ha).mpr hb,fun t => ?_⟩
  let s : Tolerance := ⟨t.m,t.γ/2,half_pos t.pos⟩
  obtain ⟨K,hk,y,hy⟩ := hρ s
  refine ⟨s,?_⟩
  filter_upwards [eventually_gt_atTop 0,
    PaddingMoment.tests ha hb hk t (fun w => τ (word X w)) (fun w => ρ (word X w))] with N hn h
  let m := copies a K N
  refine ⟨N+K*m,first N K m,PaddingRatio.bound ha hb hk N,fun x hx =>
    ⟨PaddedTuple.join m x y,⟨?_,?_⟩,extends_block m x y⟩⟩
  · intro i
    exact (PaddedMatrix.bound m (matrix x i) (matrix y i)).trans (max_le (hx.1 i) (hy.1 i))
  intro w hw ht
  rw [formula m x y w hn hk,mix]
  exact PaddingMoment.error (interval a K N hn).1 (interval a K N hn).2
    (hx.2 w hw ht) (hy.2 w hw ht) (h w ht)

theorem transfer (ha : 0 < a) (hb : a ≤ 1)
    (mix : ∀ b, σ b = a • τ b + (1-a) • ρ b) (hρ : Models X ρ)
    (h : OrbitRate.Bounded σ X) : OrbitRate.Bounded τ X :=
  BlockRate.transfer τ X σ X (extension X ha hb mix hρ) h

end Microstates.TraceMixture
