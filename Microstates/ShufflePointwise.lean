import Microstates.FiniteConjugacy
import Microstates.ShuffleDensity
import Microstates.ShuffleExtension

namespace Microstates.ShufflePointwise
open CStarAbsorption Complementation StageIdentification CanonicalTrace PairAmalgam
  ShuffleDiagram ShuffleExtension Monoid.Coprod Filter StageTests ThreeSteps FreeICC StageDensity
open scoped ComplexOrder Classical
noncomputable section
variable {B P Q G : Type} [Group B] [Group P] [Group Q] [Group G]
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)

set_option maxHeartbeats 5500000

theorem unique (θ φ : Alg Q →⋆ₐ[ℂ] Alg G)
    (hθ : ∀ a, (state G).positiveMap (θ a) = groupVectorFunctional a.val)
    (hφ : ∀ a, (state G).positiveMap (φ a) = groupVectorFunctional a.val)
    (he : ∀ g, θ (regular Q g).val = φ (regular Q g).val) : θ = φ := by
  let J := traceHilbertInclusion (faithfulTraceOfState (state G))
  have eq (c : Q →₀ ℂ) : θ (test Q c) = φ (test Q c) := by
    simp only [test,eval,Finsupp.sum,map_sum,map_smul,he]
  apply DFunLike.ext
  intro x
  apply traceHilbertInclusion_injective (faithfulTraceOfState (state G))
  by_contra hn
  let δ := dist (J (θ x)) (J (φ x))
  obtain ⟨c,hc⟩ := (dense Q).exists_dist_lt (column x) (half_pos (dist_pos.mpr hn))
  change dist (column x) (column (test Q c)) < δ / 2 at hc
  have h₁ : dist (J (θ x)) (J (θ (test Q c))) < δ / 2 := by
    rw [dist_eq_norm,← map_sub]
    exact (CopyDensity.gap_eq (state G) θ hθ _ _).trans_lt hc
  have h₂ : dist (J (φ (test Q c))) (J (φ x)) < δ / 2 := by
    rw [dist_comm,dist_eq_norm,← map_sub]
    exact (CopyDensity.gap_eq (state G) φ hφ _ _).trans_lt hc
  rw [eq] at h₁
  exact (lt_irrefl δ) ((dist_triangle _ _ _).trans_lt
    ((add_lt_add h₁ h₂).trans_eq (add_halves δ)))

theorem pointwise [Fintype B] [Countable P] [Countable Q]
    (m : Diagram B P Q G) (ha : Function.Injective m.a) (hb : Function.Injective m.b)
    (hp : Function.Injective m.p) (hq : Function.Injective m.q)
    (ip : ∀ g : P, g ≠ 1 → (conjugates g).Infinite)
    (iq : ∀ g : Q, g ≠ 1 → (conjugates g).Infinite)
    (U : Iso (T B) P) (V : Iso (T B) Q) :
    ∃ (J : Alg Q →⋆ₐ[ℂ] Alg G) (ψ : ℕ → Iso Q G),
      (∀ a, (state G).positiveMap (J a) = groupVectorFunctional a.val) ∧
      (∀ y, J (regular Q y).val = (regular G (m.q y)).val) ∧
      (∀ n b, (ψ n).e (regular Q (m.b b)).val = J (regular Q (m.b b)).val) ∧
      ∀ x : Alg Q, Tendsto (fun n => gap (state G) ((ψ n).e x) (J x)) atTop (nhds 0) := by
  obtain ⟨u,hu⟩ := FiniteConjugacy.align ip inl m.a inl_injective ha U
  obtain ⟨v,hv⟩ := FiniteConjugacy.align iq inl m.b inl_injective hb V
  choose p θ tr hg hs using extendSide m ha hb hp hq u v hu hv
  have same (n : ℕ) : θ n = θ 0 := unique _ _ (tr n) (tr 0)
    (fun y => (hg n y).trans (hg 0 y).symm)
  refine ⟨θ 0,fun n => update (p n) v,tr 0,hg 0,?_,?_⟩
  · intro n b
    have a : (p n).e (regular (T B) (inl b)).val =
        θ n (v.e (regular (T B) (inl b)).val) := hs n (inl b)
    change (p n).e (v.e.symm (regular Q (m.b b)).val) = _
    rw [← hv b,StarAlgEquiv.symm_apply_apply,a,same n]
  · intro x
    have agree (y : T B) : ∀ᶠ n in atTop,
        (p n).e (regular (T B) y).val = θ n (v.e (regular (T B) y).val) := by
      filter_upwards [ShuffleDiagram.old y] with n h
      exact (congrArg (fun z => (p n).e (regular (T B) z).val) h).symm.trans (hs n y)
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [ShuffleDensity.approx p v θ tr agree x hε] with n hn
    rw [same n] at hn
    rw [Real.dist_eq,sub_zero,gap,abs_of_nonneg (norm_nonneg _)]
    exact hn

end
end Microstates.ShufflePointwise
