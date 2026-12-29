import Microstates.SuccessiveLayers
import Microstates.BrownianLaw

namespace Microstates.StepRotation
open CStarAbsorption FreeConjugation TimeRestriction SuccessiveLayers
open scoped ComplexOrder
noncomputable section
variable {A I : Type} [CStarAlgebra A] [PartialOrder A]
    (τ : FaithfulTracialState A) (W : ℝ → StarSubalgebra ℂ A) (S : ℝ → I → A)
    (T : ℕ → ℝ) (u : ℕ → I → unitary A)

def layer (k : ℕ) := rotated (sides (W (T k)) (fun i => S (T (k+1)) i - S (T k) i)) (u k)

theorem free (h : IncrementLaw.Law τ.positiveMap.toLinearMap W S)
    (ht : Monotone T) (hz : 0 ≤ T 0) (hu : ∀ k i, (u k i : A) ∈ W (T k)) :
    Free τ.positiveMap.toLinearMap (family (layer W S T u)) := by
  have h0 (k : ℕ) := hz.trans (ht (Nat.zero_le k))
  apply SuccessiveLayers.free
  · intro n
    apply free_rotated τ.normalized τ.tracial _ (hu n)
    obtain ⟨C,he,hf,hc⟩ := h.free _ _ (h0 n) (ht (Nat.le_succ n))
    have sub (p : Option I) : sides (W (T n)) (fun i => S (T (n+1)) i - S (T n) i) p ≤ C p := by
      cases p with
      | none => exact le_of_eq he.symm
      | some i => exact StarAlgebra.adjoin_le (Set.singleton_subset_iff.mpr (hc i))
    intro p x hx
    apply hf (i := p)
    induction hx with
    | single hm e => exact .single (sub _ hm) e
    | cons hm e ne _ ih => exact .cons (sub _ hm) e ne ih
  rintro n (_|⟨k,i⟩) hp
  · exact h.mono (ht (Nat.zero_le n))
  have hk := hp k i rfl
  have prev := h.mono (ht hk.le)
  have sub : StarAlgebra.adjoin ℂ ({S (T (k+1)) i - S (T k) i} : Set A) ≤ W (T n) :=
    StarAlgebra.adjoin_le (Set.singleton_subset_iff.mpr
      (sub_mem (h.mono (ht hk) (h.adapted _ (h0 _) i)) (prev (h.adapted _ (h0 _) i))))
  intro y hy
  obtain ⟨x,hx,rfl⟩ := (mem_rotated _ (u k) (i := some i)).mp
    (show y ∈ layer W S T u k (some i) from hy)
  exact mul_mem (mul_mem (star_mem (prev (hu k i))) (sub hx)) (prev (hu k i))

theorem standard (v : I → unitary A) (i : I) (x : A)
    (h : WickChain.Standard τ.positiveMap.toLinearMap x) :
    WickChain.Standard τ.positiveMap.toLinearMap (rotate v (some i) x) := by
  have e (n : ℕ) : WickChain.wick (rotate v (some i) x) n =
      rotate v (some i) (WickChain.wick x n) := by
    induction n using Nat.twoStepInduction with
    | zero => rw [WickChain.wick,WickChain.wick,map_one]
    | one => rfl
    | more n ih ih' => simp only [WickChain.wick,ih',ih,map_sub,map_mul]
  intro n
  rw [e]
  exact (trace_rotate (τ := τ.positiveMap.toLinearMap) τ.tracial v (some i) _).trans (h n)

end
end Microstates.StepRotation
