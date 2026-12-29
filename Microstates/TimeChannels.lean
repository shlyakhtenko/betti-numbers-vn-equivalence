import Microstates.TimeVectors
import Microstates.FieldSeries

namespace Microstates.TimeChannels
open TimeVectors FieldSeries
open scoped InnerProductSpace
noncomputable section
variable {I : Type} {m : ℕ}

theorem indexing [Countable I] (i : I) (m : ℕ) :
    ∃ f : Fin m × I → ℕ, Function.Injective f ∧ ∀ j, f (j,i) = j.val := by
  classical
  obtain ⟨e,he⟩ := Countable.exists_injective_nat (Fin m × I)
  refine ⟨fun p => if p.2 = i then p.1.val else m + e p,?_,fun j => if_pos rfl⟩
  rintro ⟨j,x⟩ ⟨k,y⟩
  dsimp
  split_ifs with h k'
  · subst x; subst y
    intro h'
    rw [Fin.ext h']
  · omega
  · omega
  intro h'
  exact he (Nat.add_left_cancel h')

def unit (n : ℕ) : Space ℕ := lp.single 2 n 1

theorem orthogonal : Orthonormal ℝ unit := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [unit,unit,lp.inner_single_left,lp.single_apply]
  by_cases h : i = j
  · subst i; simp
  simp [h]

theorem lift (b : HilbertBasis I ℝ Time) (f : I → ℕ) (hf : Function.Injective f) :
    ∃ L : Time →ₗᵢ[ℝ] Space ℕ, ∀ i, L (b i) = unit (f i) := by
  classical
  let h := (orthogonal.comp f hf).orthogonalFamily
  refine ⟨h.linearIsometry.comp b.repr.toLinearIsometry,?_⟩
  intro i
  change h.linearIsometry (b.repr (b i)) = _
  rw [b.repr_self,h.linearIsometry_apply_single]
  exact one_smul ℝ _

theorem extend (b : HilbertBasis I ℝ Time) (L : Time →ₗᵢ[ℝ] Space ℕ) (a : Space ℕ)
    (h : ∀ i, ⟪a,L (b i)⟫_ℝ = 0) (x : Time) : ⟪a,L x⟫_ℝ = 0 := by
  have e : (innerSL ℝ a).comp L.toContinuousLinearMap = 0 := by
    apply ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span)
    rintro _ ⟨i,rfl⟩
    exact h i
  exact DFunLike.congr_fun e x

theorem channels (m : ℕ) :
    ∃ L : Fin m → Time →ₗᵢ[ℝ] Space ℕ, (∀ j, L j (seg 0 1) = unit j.val) ∧
      ∀ j k, j ≠ k → ∀ x y, ⟪L j x,L k y⟫_ℝ = 0 := by
  obtain ⟨s,b,i,hc,e⟩ := basis
  obtain ⟨f,hf,fix⟩ := indexing i m
  choose L hL using fun j => lift b (fun r => f (j,r))
    (fun _ _ h => (Prod.mk.inj (hf h)).2)
  refine ⟨L,fun j => by rw [← e,hL,fix],?_⟩
  intro j k ne x y
  apply extend b
  intro r
  rw [real_inner_comm]
  apply extend b
  intro t
  rw [hL,hL]
  exact orthogonal.inner_eq_zero fun h => ne (Prod.mk.inj (hf h.symm)).1

end
end Microstates.TimeChannels
