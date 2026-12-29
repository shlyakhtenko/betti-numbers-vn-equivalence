import Microstates.CornerRate
import Microstates.UniformLift

namespace Microstates.CornerSequence
open MatrixTuple OrbitRate OrbitCover OrbitAction CornerRate Filter MicrostateProfile UniformLift
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {n m N M k K : ℕ}

theorem perturb {f : Fin N ↪ Fin M} {d : ℝ}
    {x : Space n N} {a b : Space n M} (h : Near f (d/2) x a)
    (u : unitary (Mat M)) (hu : dist a (act u b) < d/2) : Near f d x b := by
  obtain ⟨X,hX,v,hv⟩ := h
  refine ⟨X,hX,v*u,?_⟩
  rw [← OrbitAction.mul]
  have hh := dist_triangle X (act v a) (act v (act u b))
  rw [OrbitAction.iso] at hh
  linarith

variable {A B : Type*} [NormedRing A] [Algebra ℂ A] [NormedRing B] [Algebra ℂ B]
    (τ : A →ₗ[ℂ] ℂ) (X : Fin n → A) (σ : B →ₗ[ℂ] ℂ) (Y : Fin m → B)
    (D : ∀ M, Space m M → Space n (k*M))

def ContinuousOrbit : Prop :=
  ∀ d > (0:ℝ), ∃ δ > (0:ℝ), ∀ M, ∀ y z : Space m M, ∀ u : unitary (Mat M),
    dist y (act u z) < δ → ∃ v : unitary (Mat (k*M)), dist (D M y) (act v (D M z)) < d

def Realizes (K : ℕ) (d : ℝ) (t : Tolerance) (J : ℕ) (x : Space n N) : Prop :=
  ∃ M ≤ K*N, J ≤ M ∧ ∃ h : N ≤ k*M, ∃ y ∈ microstates σ Y (Jung.cutoff Y) t M,
    Near (Fin.castLEEmb h) d x (D M y)

def Sequential (K : ℕ) : Prop :=
  ∀ d > (0:ℝ), ∀ t : Tolerance, ∀ J : ℕ, ∀ N : ℕ → ℕ, Tendsto N atTop atTop →
    ∀ x : ∀ i, Space n (N i), (∀ i, x i ∈ microstates τ X (Jung.cutoff X) (accuracy i) (N i)) →
      ∃ i, Realizes σ Y D K d t J (x i)

theorem lift (hc : ContinuousOrbit D) (hs : Sequential τ X σ Y D K) :
    Lift τ X σ Y k K := by
  classical
  intro d hd
  obtain ⟨δ,hδ,hh⟩ := hc (d/2) (half_pos hd)
  refine ⟨δ,hδ,fun t J => ?_⟩
  by_contra fail
  have bad (i : ℕ) : ∃ᶠ N in atTop, ∃ x ∈ microstates τ X (Jung.cutoff X) (accuracy i) N,
      ¬ Realizes σ Y D K (d/2) t J x := by
    intro he
    apply fail
    refine ⟨accuracy i,he.mono fun N hN => ⟨D,fun x hx => ?_⟩⟩
    have h : Realizes σ Y D K (d/2) t J x := Classical.byContradiction fun h => hN ⟨x,hx,h⟩
    obtain ⟨M,hm,hj,hf,y,hy,ha⟩ := h
    refine ⟨M,hm,hj,hf,y,hy,fun z _ u hu => ?_⟩
    obtain ⟨v,hv⟩ := hh M y z u hu
    exact perturb ha v hv
  choose N hn x hx hx' using fun i => frequently_atTop.mp (bad i) i
  obtain ⟨i,hi⟩ := hs (d/2) (half_pos hd) t J N (tendsto_atTop_mono hn tendsto_id) x hx
  exact hx' i hi

theorem transfer (hk : 1 ≤ k) (hK : 1 ≤ K) (hc : ContinuousOrbit D)
    (hs : Sequential τ X σ Y D K) (hb : Bounded σ Y) : Bounded τ X :=
  CornerRate.transfer τ X σ Y hk hK (lift τ X σ Y D hc hs) hb

end
end Microstates.CornerSequence
