import Microstates.GraphTrace

namespace Microstates.CoreDerivation
open CocycleGraph FreeConjugation CocycleDerivative RealCocycle FreeComplements Complementation
noncomputable section
variable {G A : Type*} [Group G] [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    (u : G →* A) (s : A) {c : G → GroupHilbert G}
    (hc : IsRegularCocycle c) (fin : ∀ g, finite (c g))
    (V : Subalgebra ℂ A) (τ : A →ₗ[ℂ] ℂ)
local notation "E" => TrivSqZeroExt A A
local notation "U" => jet u s hc fin

include hc fin in
theorem construct (B : Option Unit → StarSubalgebra ℂ A) (hf : Free τ B)
    (ht : τ 1 = 1) (tr : ∀ a b, τ (a*b) = τ (b*a))
    (hm : ∀ g, u g ∈ B none) (hg : ∀ g, g ≠ 1 → τ (u g) = 0)
    (hs : s ∈ B (some ())) (ts : τ s = 0) (hv : ∀ x ∈ V, x ∈ B (some ()))
    (gen : Algebra.adjoin ℂ (Set.range u ∪ (V : Set A)) = ⊤)
    (faith : ∀ x, τ (star x * x) = 0 → x = 0)
    (hu : ∀ g, star (u g) = u g⁻¹) (sk : star s = -s)
    (real : ∀ g k, (c g k).im = 0) (sv : ∀ x ∈ V, star x ∈ V) :
    ∃ d : A →ₗ[ℂ] A, (∀ x y, d (x*y) = x*d y + d x*y) ∧ (∀ x, τ (d x) = 0) ∧
      (∀ g, d (u g) = D u s c g) ∧ (∀ x ∈ V, d x = 0) ∧
      ∀ x, d (star x) = star (d x) := by
  let R := Algebra.adjoin ℂ (Set.range U ∪ (constants V : Set E))
  obtain ⟨d,e,hd,hτ⟩ := DerivationDescent.descend τ faith (value.comp R.val)
    (onto u s V gen hc fin) (slope.comp R.val.toLinearMap) (fun x y => rule x.val y.val)
    (fun x => GraphTrace.zero u s hc fin V τ B hf ht tr hm hg hs ts hv x.property)
  have du (g : G) : d (u g) = D u s c g :=
    e ⟨U g,Algebra.subset_adjoin (Or.inl ⟨g,rfl⟩)⟩
  have dv (x : A) (hx : x ∈ V) : d x = 0 :=
    e ⟨TrivSqZeroExt.inl x,Algebra.subset_adjoin (Or.inr ⟨x,hx,rfl⟩)⟩
  refine ⟨d,hd,hτ,du,dv,?_⟩
  intro x
  have hx : x ∈ Algebra.adjoin ℂ (Set.range u ∪ (V : Set A)) := by rw [gen]; simp
  induction hx using Algebra.adjoin_induction with
  | mem a ha =>
    rcases ha with ⟨g,rfl⟩|ha
    · rw [hu,du,du,adjoint u s hu sk hc fin real]
    · rw [dv _ ha,dv _ (sv _ ha),star_zero]
  | algebraMap r =>
    have h := V.algebraMap_mem r
    rw [dv _ h,dv _ (sv _ h),star_zero]
  | add a b _ _ ia ib => rw [star_add,map_add,ia,ib,map_add,star_add]
  | mul a b _ _ ia ib => rw [star_mul,hd,ia,ib,hd,star_add,star_mul,star_mul,add_comm]

end
end Microstates.CoreDerivation
