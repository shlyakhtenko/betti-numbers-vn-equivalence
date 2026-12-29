import Microstates.RelationModule
import Microstates.RelatorSpace

/-! Pass from arbitrary finite generators of the rational relation module to
actual relator words, then specialize the descent criterion to the regular representation. -/
namespace Microstates.RationalTest

open RelationModule Complementation FreeComplements
open scoped TensorProduct
attribute [local instance] Microstates.Regular.regularAction Microstates.Regular.regularComm
variable {F G : Type*} [Group G] (q : FreeGroup F →* G)

/-- Finite generation over ℚG, expressed as spanning by all translates of a finite
family. For a surjection q every group element occurs and the lift is immaterial. -/
def FinitelyGenerated : Prop :=
  ∃ t : Finset (RationalRelations q),
    Submodule.span ℚ (Set.range fun p : FreeGroup F × ↥t =>
      rationalConjugate q p.1 p.2.val) = ⊤

theorem finite_span (x : RationalRelations q) :
    ∃ s : Finset q.ker, x ∈ Submodule.span ℚ (imageOf q '' (s : Set q.ker)) := by
  classical
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨∅, Submodule.zero_mem _⟩
  | tmul a y =>
    obtain ⟨n, rfl⟩ := classOf_surjective q y
    refine ⟨{n}, ?_⟩
    have h : imageOf q n ∈ Submodule.span ℚ (imageOf q '' (({n} : Finset q.ker) : Set q.ker)) :=
      Submodule.subset_span ⟨n, by simp, rfl⟩
    have he : a • imageOf q n = a ⊗ₜ[ℤ] classOf q n := by
      rw [imageOf, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [← he]
    exact Submodule.smul_mem _ a h
  | add x y hx hy =>
    obtain ⟨s,hs⟩ := hx
    obtain ⟨t,ht⟩ := hy
    refine ⟨s ∪ t, Submodule.add_mem _ ?_ ?_⟩
    · exact Submodule.span_mono (Set.image_mono (by simp)) hs
    · exact Submodule.span_mono (Set.image_mono (by simp)) ht

theorem finite_generating_relators (hf : FinitelyGenerated q) :
    ∃ s : Finset q.ker, Generates q (s : Set q.ker) := by
  classical
  obtain ⟨t,ht⟩ := hf
  choose f h using finite_span q
  let s := t.biUnion f
  refine ⟨s, ?_⟩
  unfold Generates
  apply top_unique
  rw [← ht]
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨w,x⟩,rfl⟩
  let V := Submodule.span ℚ (Set.range fun p : FreeGroup F × ↥s =>
    imageOf q (MulAut.conjNormal p.1 p.2.val))
  have hs : Submodule.span ℚ (imageOf q '' (f x.val : Set q.ker)) ≤
      V.comap (rationalConjugate q w) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n, hn, rfl⟩
    have hns : n ∈ s := Finset.mem_biUnion.mpr ⟨x.val,x.property,hn⟩
    change rationalConjugate q w (imageOf q n) ∈ V
    rw [rationalConjugate_imageOf]
    exact Submodule.subset_span ⟨(w,⟨n,hns⟩), rfl⟩
  exact hs (h x.val)

/-- Remark 4.3(1) for the regular representation. -/
theorem finite_relators (hq : Function.Surjective q) (hf : FinitelyGenerated q) :
    ∃ s : Finset (FreeGroup F), ↑s ⊆ (q.ker : Set (FreeGroup F)) ∧
      ∀ x : PiLp 2 (fun _ : F => GroupHilbert G),
        x ∈ RelatorSpace.space q ↑s ↔ ∃! c : G → GroupHilbert G,
          IsRegularCocycle c ∧ ∀ i, c (q (FreeGroup.of i)) = x i := by
  classical
  obtain ⟨s,hs⟩ := finite_generating_relators q hf
  refine ⟨s.image q.ker.subtype, ?_, ?_⟩
  · intro w hw
    obtain ⟨n,_,rfl⟩ := Finset.mem_image.mp hw
    exact n.property
  · intro x
    rw [Finset.coe_image]
    simpa only [Regular.cocycle_iff] using finite_jacobian q x.ofLp ℂ hq s hs

end Microstates.RationalTest
