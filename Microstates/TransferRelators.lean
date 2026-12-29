import Mathlib.GroupTheory.FinitelyPresentedGroup
import Mathlib.GroupTheory.QuotientGroup.Basic

namespace Microstates.TransferRelators
variable {G : Type} [Group G] {n m : ℕ}

theorem lift (p : FreeGroup (Fin n) →* G) (hp : Function.Surjective p)
    (q : FreeGroup (Fin m) →* G) :
    ∃ f : FreeGroup (Fin m) →* FreeGroup (Fin n), p.comp f = q := by
  choose w hw using fun i => hp (q (FreeGroup.of i))
  refine ⟨FreeGroup.lift w,?_⟩
  apply FreeGroup.ext_hom
  intro i
  rw [MonoidHom.comp_apply,FreeGroup.lift_apply_of,hw]

theorem finite [Group.IsFinitelyPresented G]
    (q : FreeGroup (Fin m) →* G) (hq : Function.Surjective q) :
    ∃ s : Finset (FreeGroup (Fin m)), q.ker = Subgroup.normalClosure (s : Set _) := by
  classical
  obtain ⟨n,p,hp,S,hS,hker⟩ := Group.IsFinitelyPresented.out (G := G)
  obtain ⟨f,hf⟩ := lift p hp q
  obtain ⟨g,hg⟩ := lift q hq p
  let d := fun i : Fin m => g (f (FreeGroup.of i)) * (FreeGroup.of i)⁻¹
  let R := (g '' S) ∪ Set.range d
  have hR : R.Finite := (hS.image _).union (Set.finite_range _)
  refine ⟨hR.toFinset,?_⟩
  rw [hR.coe_toFinset]
  let H := Subgroup.normalClosure R
  have h₁ : p.ker ≤ H.comap g := by
    rw [← hker]
    apply Subgroup.normalClosure_le_normal
    exact fun w hw => Subgroup.subset_normalClosure (show g w ∈ R from Or.inl ⟨w,hw,rfl⟩)
  let π := QuotientGroup.mk' H
  have h₂ : π.comp (g.comp f) = π := by
    apply FreeGroup.ext_hom
    intro i
    have h : d i ∈ H := Subgroup.subset_normalClosure (Or.inr ⟨i,rfl⟩)
    have he : π (d i) = 1 := (QuotientGroup.eq_one_iff _).mpr h
    unfold d at he
    rw [map_mul,map_inv,mul_inv_eq_one] at he
    exact he
  apply le_antisymm
  · intro w hw
    have h : f w ∈ p.ker := by
      rw [MonoidHom.mem_ker,← MonoidHom.comp_apply,hf]
      exact hw
    have he : π (g (f w)) = 1 := (QuotientGroup.eq_one_iff _).mpr (h₁ h)
    rw [← MonoidHom.comp_apply g f,← MonoidHom.comp_apply,h₂] at he
    exact (QuotientGroup.eq_one_iff _).mp he
  · apply Subgroup.normalClosure_le_normal
    rintro _ (⟨w,hw,rfl⟩ | ⟨i,rfl⟩)
    · change q (g w) = 1
      rw [← MonoidHom.comp_apply,hg,← MonoidHom.mem_ker,← hker]
      exact Subgroup.subset_normalClosure hw
    · change q (d i) = 1
      unfold d
      rw [map_mul,map_inv,← MonoidHom.comp_apply q g,hg,← MonoidHom.comp_apply p f,hf,
        mul_inv_cancel]

end Microstates.TransferRelators
