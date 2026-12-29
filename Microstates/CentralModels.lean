import Microstates.CentralState
import Microstates.CenterTrace
import Microstates.TraceMixture

namespace Microstates.CentralModels
open Filter MicrostateProfile TraceMixture CStarAbsorption CentralPartition CentralState
open scoped ComplexOrder

theorem mixture {A : Type*} [NormedRing A] [Algebra ℂ A] {n : ℕ}
    (X : Fin n → A) {τ σ ρ : A →ₗ[ℂ] ℂ} {a : ℝ} (ha : 0 < a) (hb : a ≤ 1)
    (mix : ∀ x, σ x = a • τ x + (1-a) • ρ x)
    (hτ : Approximable τ X (Jung.cutoff X)) (hρ : Approximable ρ X (Jung.cutoff X)) :
    Approximable σ X (Jung.cutoff X) := by
  obtain ⟨_,_,h⟩ := extension X ha hb mix (models X hρ)
  intro t
  obtain ⟨s,hs⟩ := h t
  refine frequently_atTop.mpr fun k => ?_
  obtain ⟨N,⟨x,hx⟩,hN,hk⟩ := ((hτ s).and_eventually (hs.and (eventually_ge_atTop k))).exists
  obtain ⟨M,f,_,hl⟩ := hN
  obtain ⟨y,hy,_⟩ := hl x hx
  have hm : N ≤ M := by simpa using Fintype.card_le_of_injective f f.injective
  exact ⟨M,hk.trans hm,y,hy⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N : VonNeumannAlgebra H)
local instance (V : VonNeumannAlgebra H) : IsClosed (V.toStarSubalgebra : Set (H →L[ℂ] H)) :=
  vonNeumann_norm_isClosed V
local instance (V : VonNeumannAlgebra H) : StarOrderedRing V.toStarSubalgebra :=
  vonNeumannStarOrderedRing V
local notation "A" => N.toStarSubalgebra
set_option maxHeartbeats 1000000

theorem all (fd : FiniteDimensional ℂ (Subalgebra.center ℂ A)) {n : ℕ} (X : Fin n → A)
    (φ : FaithfulTracialState A)
    (base : ∀ p : A, Piece p → Atom p → Approximable (cond φ p) X (Jung.cutoff X))
    (ψ : FaithfulTracialState A) : Approximable ψ.positiveMap.toLinearMap X (Jung.cutoff X) := by
  have hn : (1 : A) ≠ 0 := fun hz => by
    have h := φ.normalized
    rw [hz,map_zero] at h
    exact zero_ne_one h
  have h1 : Piece (1 : A) := ⟨one_mem _,star_one _,one_mul _,hn⟩
  have he : ψ.positiveMap.toLinearMap = cond ψ 1 := LinearMap.ext fun x => (CentralState.one ψ x).symm
  rw [he]
  refine @induction_piece _ _ fd (fun z => Approximable (cond ψ z) X (Jung.cutoff X))
    ?_ ?_ 1 h1
  · intro p hp ha
    have e := CenterTrace.unique N (cond ψ p) (cond φ p) (cycle ψ hp) (cycle φ hp)
      (CentralState.nonneg ψ hp) (CentralState.nonneg φ hp)
      (fun z hc sz ez => value ψ hp ha z hc sz ez φ)
    rw [e]
    exact base p hp ha
  intro q r hq hr _ h₁ h₂
  obtain ⟨a,ha,hb,h⟩ := blend ψ hq hr
  exact mixture X ha hb h h₁ h₂

end Microstates.CentralModels
