import Microstates.StepRotation

namespace Microstates.RotationBound
open CStarAbsorption FreeConjugation SuccessiveLayers StepRotation
open scoped ComplexOrder
noncomputable section
variable {A I : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A) (W : ℝ → StarSubalgebra ℂ A) (S : ℝ → I → A)
    (T : ℕ → ℝ) (u : ℕ → I → unitary A)

def step (i : I) (n : ℕ) : A :=
  ∑ k ∈ Finset.range n, rotate (u k) (some i) (S (T (k+1)) i - S (T k) i)

theorem bound (h : IncrementLaw.Law τ.positiveMap.toLinearMap W S)
    (ht : StrictMono T) (hz : 0 ≤ T 0) (hu : ∀ k i, (u k i : A) ∈ W (T k))
    (X : ℕ → I → A) (hw : ∀ k i, WickChain.Standard τ.positiveMap.toLinearMap (X k i))
    (ha : ∀ k i, IsSelfAdjoint (X k i))
    (he : ∀ k i, S (T (k+1)) i - S (T k) i = (Real.sqrt (T (k+1)-T k) : ℂ) • X k i)
    (i : I) (n : ℕ) : ‖step S T u i n‖ ≤ 2 * Real.sqrt (T n - T 0) := by
  let D := family (layer W S T u)
  let Y : ℕ × I → A := fun p => rotate (u p.1) (some p.2) (X p.1 p.2)
  have hm (p : ℕ × I) : Y p ∈ D (some p) := by
    obtain ⟨k,j⟩ := p
    apply (mem_rotated _ (u k) (i := some j)).mpr
    refine ⟨X k j,?_,rfl⟩
    let B := StarAlgebra.adjoin ℂ ({S (T (k+1)) j - S (T k) j} : Set A)
    have hx : S (T (k+1)) j - S (T k) j ∈ B := StarAlgebra.subset_adjoin ℂ _ (Set.mem_singleton _)
    rw [he] at hx
    have hp : 0 < T (k+1)-T k := sub_pos.mpr (ht (Nat.lt_succ_self k))
    have hn : (Real.sqrt (T (k+1)-T k) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hp).ne'
    simpa only [inv_smul_smul₀ hn] using B.smul_mem hx (Real.sqrt (T (k+1)-T k) : ℂ)⁻¹
  have hy (p : ℕ × I) : IsSelfAdjoint (Y p) := by
    unfold IsSelfAdjoint Y
    rw [← map_star,(ha _ _).star_eq]
  let f : ℕ ↪ ℕ × I := ⟨fun k => (k,i),fun _ _ e => congrArg Prod.fst e⟩
  have b := FieldBound.bound τ (StepRotation.free τ W S T u h ht.monotone hz hu) hm
    (fun p => StepRotation.standard τ (u p.1) p.2 _ (hw _ _)) hy
    ((Finset.range n).map f) (fun p => Real.sqrt (T (p.1+1)-T p.1))
  have sq (k : ℕ) : Real.sqrt (T (k+1)-T k) ^ 2 = T (k+1)-T k :=
    Real.sq_sqrt (sub_nonneg.mpr (ht.monotone (Nat.le_succ k)))
  unfold FieldBound.sum at b
  rw [Finset.sum_map,Finset.sum_map] at b
  simp only [f,Function.Embedding.coeFn_mk,sq,Finset.sum_range_sub] at b
  unfold step
  simp only [he,map_smul]
  simpa only [Complex.coe_smul,Y] using b

end
end Microstates.RotationBound
