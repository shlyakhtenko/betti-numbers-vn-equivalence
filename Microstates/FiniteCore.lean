import Microstates.CocycleFlow
import Microstates.WordCapture
import Mathlib.GroupTheory.Finiteness

namespace Microstates.FiniteCore
noncomputable section
variable {G A : Type*} [Group G] [Ring A] [Algebra ℂ A]

theorem generators (fg : Group.FG G) (u : G →* A) (s : Set A) (hs : s.Finite)
    (gen : Algebra.adjoin ℂ (Set.range u ∪ s) = ⊤) :
    ∃ t : Set A, t.Finite ∧ Algebra.adjoin ℂ t = ⊤ := by
  obtain ⟨F,hF,fin⟩ := Group.fg_iff.mp fg
  let t := u '' F ∪ (fun g => u g⁻¹) '' F ∪ s
  let M := Algebra.adjoin ℂ t
  let H : Subgroup G := {
    carrier := {g | u g ∈ M ∧ u g⁻¹ ∈ M}
    one_mem' := by simp
    mul_mem' := by
      intro g h hg hh
      simp only [Set.mem_setOf_eq,mul_inv_rev,map_mul]
      exact ⟨M.mul_mem hg.1 hh.1,M.mul_mem hh.2 hg.2⟩
    inv_mem' := by
      intro g hg
      exact ⟨hg.2,by rw [inv_inv]; exact hg.1⟩ }
  have h : Subgroup.closure F ≤ H := by
    rw [Subgroup.closure_le]
    intro g hg
    exact ⟨Algebra.subset_adjoin (.inl (.inl ⟨g,hg,rfl⟩)),
      Algebra.subset_adjoin (.inl (.inr ⟨g,hg,rfl⟩))⟩
  rw [hF] at h
  refine ⟨t,((fin.image _).union (fin.image _)).union hs,top_unique ?_⟩
  rw [← gen]
  apply Algebra.adjoin_le
  rintro x (⟨g,rfl⟩|hx)
  · exact (h (Subgroup.mem_top g)).1
  · exact Algebra.subset_adjoin (.inr hx)

end

open LocalWords WordCapture CStarAbsorption FreeConjugation NormedSpace Complementation
open scoped ComplexOrder
noncomputable section
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A) (S : StarSubalgebra ℂ A)
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)

theorem local_flow (u : G →* S) (hu : ∀ g, star (u g) = u g⁻¹)
    (B : Option Unit → StarSubalgebra ℂ A) (hf : Free τ.positiveMap.toLinearMap B)
    (hm : ∀ g, (u g : A) ∈ B none) (hg : ∀ g, g ≠ 1 → τ.positiveMap (u g : A) = 0)
    (hS : DenseRange S.subtype)
    (s : S) (hs : (s : A) ∈ B (some ())) (ts : τ.positiveMap (s : A) = 0)
    (sk : star s = -s) (gen : Algebra.adjoin ℂ (Set.range u ∪ {s}) = ⊤)
    {c : G → GroupHilbert G} (hc : Good c) :
    ∃ θ : A ≃⋆ₐ[ℂ] A, (∀ a, τ.positiveMap (θ a) = τ.positiveMap a) ∧
      θ s = s ∧ (∀ k : K, θ (u (SemidirectProduct.inr k)) = u (SemidirectProduct.inr k)) ∧
      (∀ g, ‖J (θ (u g) - u g)‖ ≤ ‖J s‖ * ‖c g‖) ∧
      ∀ g, ‖J (θ (u g) - exp (s : A) * u g)‖ ≤ ‖J s‖ * ‖c g - groupDelta 1‖ := by
  let V := (B (some ())).comap S.subtype
  have h : Algebra.adjoin ℂ (Set.range u ∪ (V : Set S)) = ⊤ := by
    apply top_unique
    rw [← gen]
    exact Algebra.adjoin_mono (Set.union_subset_union_right _ (Set.singleton_subset_iff.mpr hs))
  obtain ⟨θ,ht,hθ,hk,h₁,h₂⟩ := CocycleFlow.flow τ S u hu B hf hm hg hS
    (generators (StageFinite.fg family) u {s} (Set.finite_singleton s) gen) s hs ts sk V (fun _ h => h) hs h
    hc.cocycle hc.supported hc.real
  exact ⟨θ,ht,hθ s hs,fun k => hk _ (hc.base k),h₁,h₂⟩

end
end Microstates.FiniteCore
