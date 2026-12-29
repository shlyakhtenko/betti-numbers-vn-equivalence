import Microstates.EntryLaw

namespace Microstates.EntryGeneration
open ProjectionCorner EntryPair CornerTrace CutJet CutCovariance CStarAbsorption
  EntryTransport BoundedClosure MomentClosure MatrixFrame
open scoped ComplexOrder
noncomputable section
variable {A I : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {s : Support A} {B : StarSubalgebra ℂ A} {u : I → A} (h : Units s B u)
  (τ : FaithfulTracialState A) (X : ℕ → A) (e : ℕ ≃ ℕ × I × I)
local notation "c" => (scale s τ : ℂ)

theorem raw (M : StarSubalgebra ℂ A) (hy : ∀ n, (family h τ X e n).val ∈ M)
    (m : ℕ) (i j : I) :
    mix (u i*X m*star (u j)) (u j*X m*star (u i)) ∈ M := by
  obtain ⟨n,hn⟩ := e.surjective (m,i,j)
  have z := hy n
  rw [family,hn] at z
  have nz : c ≠ 0 := Complex.ofReal_ne_zero.mpr (scale_pos s τ).ne'
  change c⁻¹ • mix (u i*X m*star (u j)) (u j*X m*star (u i)) ∈ M at z
  simpa only [smul_inv_smul₀ nz] using M.smul_mem z c

variable [Fintype I]

theorem recoverAll (one : ∑ i, star (u i)*u i = 1) (M : StarSubalgebra ℂ A)
    (sub : B ≤ M) (hy : ∀ n, (family h τ X e n).val ∈ M) (m : ℕ) :
    X m ∈ M := by
  have entryMem (i j : I) : u i*X m*star (u j) ∈ M := by
    rw [← recover (u i*X m*star (u j)) (u j*X m*star (u i))]
    exact M.add_mem (M.smul_mem (raw h τ X e M hy m i j) b)
      (M.smul_mem (raw h τ X e M hy m j i) a)
  have eq : X m = (∑ i, star (u i)*u i)*X m*(∑ i, star (u i)*u i) := by rw [one,one_mul,mul_one]
  rw [eq,Finset.sum_mul,Finset.sum_mul]
  apply M.sum_mem
  intro i _
  rw [Finset.mul_sum]
  apply M.sum_mem
  intro j _
  simpa only [mul_assoc] using M.mul_mem
    (M.mul_mem (M.star_mem' (sub (h.mem i))) (entryMem i j)) (sub (h.mem j))

theorem extract (hp : s.p ∈ B) (one : ∑ i, star (u i)*u i = 1) (fr : Frame τ B)
    (h : Units s B u) (e : ℕ ≃ ℕ × I × I) :
    ∃ Y : ℕ → space s, (∀ n, IsSelfAdjoint (Y n)) ∧
      (∀ n, WickChain.Standard (state s τ).positiveMap.toLinearMap (Y n)) ∧
      FreeConjugation.Free (state s τ).positiveMap.toLinearMap (WickSpan.sides (CornerJet.base s B hp) Y) ∧
      ∀ M : StarSubalgebra ℂ A, B ≤ M → (∀ n, (Y n).val ∈ close τ M) →
        ∀ x, x ∈ close τ M := by
  obtain ⟨X,L,adj,gen⟩ := fr
  have law := EntryLaw.law h τ X e hp L
  have a := sa h τ X e adj
  refine ⟨family h τ X e,a,HigherWick.standard (state s τ).normalized
    (CornerJet.base s B hp).one_mem law,
    WickOutput.free (state s τ).normalized (state s τ).tracial a law,?_⟩
  intro M sub hy x
  have incl : B ≤ algebra τ M := fun _ hx => inc τ M (sub hx)
  exact WickJoint.twice τ M (gen _ incl (recoverAll h τ X e one _ incl hy) x)

end
end Microstates.EntryGeneration
