import Microstates.StageFinite
import Microstates.LimitModels
import Microstates.Sofic
import Mathlib.Logic.Equiv.Fintype

namespace Microstates.Residual
open FreeGroup (of)
variable {I : Type}

def Tracks (s : Set (FreeGroup I)) (p : FreeGroup I →* Equiv.Perm s) : Prop :=
  ∀ i (x : s), of i * x.val ∈ s → (p (of i) x).val = of i * x.val

theorem model (s : Set (FreeGroup I)) (hs : s.Finite) :
    ∃ p : FreeGroup I →* Equiv.Perm s, Tracks s p := by
  classical
  letI := hs.fintype
  let D (i : I) := {x : s // of i * x.val ∈ s}
  let f (i : I) : D i → s := fun x => x.val
  let g (i : I) : D i → s := fun x => ⟨of i * x.val.val,x.property⟩
  have inj (i) : Function.Injective (g i) := by
    intro x y e
    exact Subtype.ext (Subtype.ext (mul_left_cancel (congrArg Subtype.val e)))
  choose a ha using fun i =>
    Equiv.Perm.exists_extending_pair (f i) (g i) Subtype.val_injective (inj i)
  refine ⟨FreeGroup.lift a,?_⟩
  intro i x hx
  rw [FreeGroup.lift_apply_of]
  exact congrArg Subtype.val (ha i ⟨x,hx⟩)

/-- A finite path suffices to test the action of a given word. -/
theorem path (w : FreeGroup I) : ∀ x : FreeGroup I,
    ∃ t : Set (FreeGroup I), t.Finite ∧ x ∈ t ∧ w*x ∈ t ∧
      ∀ s : Set (FreeGroup I), t ⊆ s → ∀ p : FreeGroup I →* Equiv.Perm s,
        Tracks s p → ∀ y : s, y.val = x → (p w y).val = w*x := by
  induction w using FreeGroup.induction_on with
  | C1 =>
    intro x
    refine ⟨{x},Set.finite_singleton _,rfl,by simp,?_⟩
    intro s _ p _ y hy
    simpa using hy
  | of i =>
    intro x
    refine ⟨{x,of i*x},(Set.finite_singleton _).insert _,by simp,by simp,?_⟩
    rintro s sub p hp y rfl
    exact hp i y (sub (by simp))
  | inv_of i ih =>
    intro x
    obtain ⟨t,ht,h1,h2,he⟩ := ih ((of i)⁻¹*x)
    rw [mul_inv_cancel_left] at h2 he
    refine ⟨t,ht,h2,h1,?_⟩
    intro s sub p hp y hy
    let z : s := ⟨_,sub h1⟩
    have e : p (of i) z = y := Subtype.ext ((he s sub p hp z rfl).trans hy.symm)
    rw [map_inv,← e,← Equiv.Perm.mul_apply,inv_mul_cancel]
    rfl
  | mul g h ig ih =>
    intro x
    obtain ⟨t,ht,hx,h1,eh⟩ := ih x
    obtain ⟨u,hu,_,h2,eg⟩ := ig (h*x)
    rw [mul_assoc]
    refine ⟨t ∪ u,ht.union hu,Or.inl hx,Or.inr h2,?_⟩
    intro s sub p hp y hy
    rw [map_mul,Equiv.Perm.mul_apply]
    exact eg s (Set.Subset.trans Set.subset_union_right sub) p hp _
      (eh s (Set.Subset.trans Set.subset_union_left sub) p hp y hy)

theorem free (I : Type) : Group.ResiduallyFinite (FreeGroup I) := by
  classical
  apply Group.residuallyFinite_of_forall_exists_finite_monoidHom.{0}
  intro w hw
  obtain ⟨s,hs,h1,_,he⟩ := path w 1
  letI := hs.fintype
  obtain ⟨p,hp⟩ := model s hs
  refine ⟨Equiv.Perm s,inferInstance,inferInstance,p,?_⟩
  intro e
  have h := he s (Set.Subset.refl _) p hp ⟨1,h1⟩ rfl
  rw [e,mul_one] at h
  exact hw h.symm

theorem virtually_free {L : Type} [Group L] (H : Subgroup L) [hH : H.FiniteIndex]
    (e : FreeGroup I ≃* H) : Group.ResiduallyFinite L := by
  apply Group.residuallyFinite_iff_exists_finiteIndex.mpr
  intro g hg
  by_cases h : g ∈ H
  · let x := e.symm ⟨g,h⟩
    have hx : x ≠ 1 := by
      intro he
      have eq : e x = 1 := by rw [he,map_one]
      rw [show e x = ⟨g,h⟩ from e.apply_symm_apply _] at eq
      exact hg (congrArg Subtype.val eq)
    obtain ⟨K,hK,hxK⟩ := Group.residuallyFinite_iff_exists_finiteIndex.mp (free I) x hx
    refine ⟨(K.map (e : FreeGroup I →* H)).map H.subtype,⟨?_⟩,?_⟩
    · rw [Subgroup.index_map_subtype,Subgroup.index_map_equiv]
      exact mul_ne_zero hK.index_ne_zero hH.index_ne_zero
    · rintro ⟨_,⟨y,hy,rfl⟩,ey⟩
      have eq : e y = ⟨g,h⟩ := Subtype.ext ey
      exact hxK (show x ∈ K by unfold x; rw [← eq,e.symm_apply_apply]; exact hy)
  · exact ⟨H,hH,h⟩

theorem stages (n : ℕ) : Group.ResiduallyFinite (StageModel.G n) := by
  obtain ⟨H,_,_,⟨e⟩⟩ := (StageFinite.stages n).2
  exact virtually_free H e

open StageModel
theorem limits (ρ : ∀ i j, i ≤ j → G i →* G j) [DirectedSystem G (ρ · · ·)] :
    LocalModels.LEF (DirectLimit G ρ) ∧ Sofic.IsSofic (DirectLimit G ρ) := by
  letI : ∀ n, Group.ResiduallyFinite (G n) := stages
  exact ⟨LimitModels.lef ρ,Sofic.of_lef (LimitModels.lef ρ)⟩

end Microstates.Residual
