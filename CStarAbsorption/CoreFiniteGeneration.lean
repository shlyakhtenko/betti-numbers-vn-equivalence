import CStarAbsorption.ConcreteCoreDensity
import Mathlib.GroupTheory.FreeGroup.Basic

/-! # Finite generators for the concrete free-group polynomial core -/
namespace CStarAbsorption
open Complementation

noncomputable def groupCoreUnitary (G : Type) [Group G] (g : G) : groupStarAlgebra G :=
  ⟨leftRegularOperator g, leftRegularOperator_mem_groupStarAlgebra g⟩

theorem groupCoreUnitary_one (G : Type) [Group G] : groupCoreUnitary G 1 = 1 :=
  Subtype.ext leftRegularOperator_one

theorem groupCoreUnitary_mul (G : Type) [Group G] (g h : G) :
    groupCoreUnitary G (g * h) = groupCoreUnitary G g * groupCoreUnitary G h :=
  Subtype.ext (leftRegularOperator_mul g h)

theorem groupCoreUnitary_inv (G : Type) [Group G] (g : G) :
    groupCoreUnitary G g⁻¹ = star (groupCoreUnitary G g) :=
  Subtype.ext (leftRegularOperator_adjoint g).symm

theorem freeGroupCore_generators (α : Type) :
    StarAlgebra.adjoin ℂ (Set.range (fun a : α => groupCoreUnitary (FreeGroup α) (FreeGroup.of a))) = ⊤ := by
  let S := StarAlgebra.adjoin ℂ
    (Set.range (fun a : α => groupCoreUnitary (FreeGroup α) (FreeGroup.of a)))
  change S = ⊤
  have hu (g : FreeGroup α) : groupCoreUnitary (FreeGroup α) g ∈ S := by
    induction g using FreeGroup.induction_on with
    | C1 => rw [groupCoreUnitary_one]; exact S.one_mem
    | of a => exact StarAlgebra.subset_adjoin ℂ _ (Set.mem_range_self a)
    | inv_of a ha => rw [groupCoreUnitary_inv]; exact star_mem ha
    | mul g h hg hh => rw [groupCoreUnitary_mul]; exact S.mul_mem hg hh
  have hm : groupStarAlgebra (FreeGroup α) ≤
      StarSubalgebra.map (groupStarAlgebra (FreeGroup α)).subtype S := by
    apply StarAlgebra.adjoin_le
    rintro x ⟨g, rfl⟩
    exact ⟨groupCoreUnitary (FreeGroup α) g, hu g, rfl⟩
  apply top_unique
  intro x _
  obtain ⟨y, hy, he⟩ := hm x.property
  exact (Subtype.ext he : y = x) ▸ hy

variable (G : Type) [Group G]
variable {A : Type} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]

theorem concreteCore_star_generators (ρ : A →⋆ₐ[ℂ] reducedGroupAlgebra G) (s : Set A)
    (hs : StarAlgebra.adjoin ℂ s = ⊤) :
    StarAlgebra.adjoin ℂ ((fun a => concreteCoreEvaluation G ρ (extensionCoefficient A a)) '' s ∪
      {concreteCoreEvaluation G ρ (extensionVariable A)}) = ⊤ := by
  let T := StarAlgebra.adjoin ℂ
    ((fun a => concreteCoreEvaluation G ρ (extensionCoefficient A a)) '' s ∪
      {concreteCoreEvaluation G ρ (extensionVariable A)})
  change T = ⊤
  have hle : StarAlgebra.adjoin ℂ s ≤
      StarSubalgebra.comap ((concreteCoreEvaluation G ρ).comp (extensionCoefficient A)) T := by
    apply StarAlgebra.adjoin_le
    intro a ha
    exact StarAlgebra.subset_adjoin ℂ _ (Or.inl ⟨a, ha, rfl⟩)
  rw [hs] at hle
  have hcoeff (a : A) : concreteCoreEvaluation G ρ (extensionCoefficient A a) ∈ T :=
    hle (show a ∈ (⊤ : StarSubalgebra ℂ A) from trivial)
  have hvar : concreteCoreEvaluation G ρ (extensionVariable A) ∈ T :=
    StarAlgebra.subset_adjoin ℂ _ (Or.inr rfl)
  have hpoly (p : Polynomial ℂ) : concreteCoreEvaluation G ρ (extensionPolynomial A p) ∈ T := by
    rw [← extensionPolynomial_aeval_apply, ← Polynomial.aeval_algHom_apply]
    exact polynomial_aeval_mem_factor (fun _ : Unit => T.toSubalgebra) (j := ())
      _ hvar p
  have hpre : T.toSubalgebra.comap (concreteCoreEvaluation G ρ).toAlgHom = ⊤ := by
    apply freeProduct_subalgebra_eq_top (ExtensionFactor A)
    intro i a
    cases i with
    | false => exact hcoeff a
    | true => exact hpoly a
  apply top_unique
  intro x _
  obtain ⟨a, rfl⟩ := concreteCoreEvaluation_surjective G ρ x
  have ha : a ∈ T.toSubalgebra.comap (concreteCoreEvaluation G ρ).toAlgHom := by
    rw [hpre]
    trivial
  exact ha

theorem concreteCore_finitely_star_generated (ρ : A →⋆ₐ[ℂ] reducedGroupAlgebra G)
    (s : Set A) (hfinite : s.Finite) (hs : StarAlgebra.adjoin ℂ s = ⊤) :
    ∃ t : Set (ConcreteExtensionCore G ρ), t.Finite ∧ StarAlgebra.adjoin ℂ t = ⊤ :=
  ⟨_, (hfinite.image _).union (Set.finite_singleton _), concreteCore_star_generators G ρ s hs⟩

theorem finite_star_generators_to_algebra_generators (s : Set A) (hs : s.Finite)
    (hgen : StarAlgebra.adjoin ℂ s = ⊤) :
    ∃ t : Set A, t.Finite ∧ Algebra.adjoin ℂ t = ⊤ := by
  exact ⟨s ∪ star s, hs.union hs.star, (StarAlgebra.adjoin_toSubalgebra ℂ s).symm.trans
    ((congrArg StarSubalgebra.toSubalgebra hgen).trans StarSubalgebra.top_toSubalgebra)⟩

theorem concreteCore_finitely_generated (ρ : A →⋆ₐ[ℂ] reducedGroupAlgebra G)
    (s : Set A) (hfinite : s.Finite) (hs : StarAlgebra.adjoin ℂ s = ⊤) :
    ∃ t : Set (ConcreteExtensionCore G ρ), t.Finite ∧ Algebra.adjoin ℂ t = ⊤ := by
  obtain ⟨t, ht, hgen⟩ := concreteCore_finitely_star_generated G ρ s hfinite hs
  exact finite_star_generators_to_algebra_generators t ht hgen

theorem freeGroupPolynomialCore_finitely_generated (n : ℕ) :
    ∃ t : Set (ConcreteExtensionCore (FreeGroup (Fin n))
      (groupCoreInclusion (FreeGroup (Fin n)))),
      t.Finite ∧ Algebra.adjoin ℂ t = ⊤ :=
  concreteCore_finitely_generated (FreeGroup (Fin n))
    (A := groupStarAlgebra (FreeGroup (Fin n)))
    (groupCoreInclusion (FreeGroup (Fin n)))
    (Set.range (fun a : Fin n => groupCoreUnitary (FreeGroup (Fin n)) (FreeGroup.of a)))
    (Set.finite_range _) (freeGroupCore_generators (Fin n))

end CStarAbsorption
