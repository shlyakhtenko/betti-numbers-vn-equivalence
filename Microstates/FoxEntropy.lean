import Microstates.FoxColumns

namespace Microstates.FoxEntropy
open FoxColumns FoxSpectral PositiveMatrix MicrostateProfile JacobianScore EntropyFromFisher Filter
open scoped Topology
open JacobianSecant JacobianTuple PositiveRelators GroupLetters GroupWords Complementation
open scoped ComplexOrder
attribute [local instance] Microstates.Regular.regularAction
noncomputable section
variable {G A : Type} [Group G] [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (φ : A →ₚ[ℂ] ℂ) (ht : ∀ a b, φ (a*b) = φ (b*a)) {m k : ℕ}
    (q : FreeGroup (Fin m) →* G) (u : G →* A) (hu : ∀ a, star (u a) = u a⁻¹)

variable [Infinite G] [Group.FG G] (hq : Function.Surjective q) (hf : FiniteTest.HasFiniteTest q)
    (S : Fin (m+m) → A) (b : Fin (m+m) → φ.GNS →L[ℂ] GroupHilbert G)
    (hb : ∀ i a y, b i (rotate φ ht u a y) = a • b i y)
    (hn : ∀ y, ∑ i, ‖b i y‖^2 ≤ ‖y‖^2 / 2)
    (hx : ∀ i j, b i (direction φ ht q u (lift φ S) j) = basis G (m+m) i j)
include hu hq hf hb hn hx

theorem system :
    ∃ k : ℕ, ∃ P : Fin k → Expr (m+m), ∃ D : Matrix (Fin k) (Fin (m+m)) (MonoidAlgebra ℤ G),
      (∀ j, eval (cart q u) (P j) = 0) ∧
      RelationEntropy.Spectral φ ht P (cart q u) S (law D)
        (((m+m : ℕ) : ℝ) - (1 + Betti.betaOne G)) := by
  obtain ⟨k,r,hr⟩ := DoubledTest.exists_tests q hf
  let P := fun j => relation (r j)
  let L := fun i => ColumnCut.columns (fun j => (b i).comp (col φ ht q u j))
  let R := fun i => ColumnCut.columns (fun j => (b i).comp (PiLp.proj 2 (fun _ : Fin k => φ.GNS) j))
  have e (v : Vec φ (m+m)) (i j) : L i v j = b i (direction φ ht q u v j) := by
    exact congrArg (b i) (FoxColumns.apply φ ht q u j v)
  obtain ⟨D,hD⟩ := spectral φ ht q hq r hr P (cart q u) S L R
    (fun i => PiLp.ext fun j => (e _ i j).trans (hx i j))
    (fun y => bound φ b hn _ y (energy φ ht q u hu y).le)
    (fun y => bound φ b hn (fun j => PiLp.proj 2 (fun _ : Fin k => φ.GNS) j) y (by
      change ∑ j, ‖y j‖^2 ≤ 2 * ‖y‖^2
      rw [← PiLp.norm_sq_eq_of_L2]
      nlinarith)) (by
      intro v i j
      rw [show (L i v).ofLp = _ from funext (e v i)]
      exact FoxDerivative.row φ ht q u hu (b i) (hb i) r hr v j)
  exact ⟨k,P,D,fun j => vanishes q u hu (r j) (hr.1 j),hD⟩

variable {C : ℝ} (hc : Comparison φ.toLinearMap (cart q u) (score φ (cart q u) S) C)
include hc

theorem dimension (hne : Approximable φ.toLinearMap (cart q u) (Jung.cutoff (cart q u))) :
    Jung.deltaZero φ.toLinearMap (cart q u) hne ≤ 1 + Betti.betaOne G := by
  obtain ⟨k,P,D,hp,hs⟩ := system φ ht q u hu hq hf S b hb hn hx
  have h := RelationEntropy.dimension φ ht P (cart q u) S hp hs hc hne
  rwa [sub_sub_cancel] at h

theorem bounded (hd : LogIntegrable G) :
    ∃ B : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ),
      Jung.packing φ.toLinearMap (cart q u) a ≤ (1 + Betti.betaOne G) * |Real.log a| + B := by
  obtain ⟨k,P,D,hp,hs⟩ := system φ ht q u hu hq hf S b hb hn hx
  have h := RelationEntropy.bounded φ ht P (cart q u) S hp hs hc (hd _ _ D)
  rwa [sub_sub_cancel] at h

end
end Microstates.FoxEntropy
