import Microstates.Stabilization

namespace Microstates.StableCorner
open Complementation ContinuousLinearMap MinimalTrace Stabilization
open scoped InnerProductSpace
noncomputable section
variable {G : Type*} [Group G]

def Atom (G : Type*) [Group G] : Prop :=
  ∃ a : Stable G, star a = a ∧ a ≠ 0 ∧ ∀ b : Stable G, ∃ c : ℂ, a*b*a = c • a

set_option maxHeartbeats 1200000

theorem transfer {H : Type*} [Group H] (e : Stable G ≃⋆ₐ[ℂ] Stable H)
    (h : Atom G) : Atom H := by
  obtain ⟨a,sa,ne,ha⟩ := h
  refine ⟨e a,by rw [← map_star,sa],fun z => ne (e.injective (z.trans (map_zero e).symm)),?_⟩
  intro b
  obtain ⟨x,rfl⟩ := e.surjective b
  obtain ⟨c,hc⟩ := ha x
  have h := congrArg e hc
  rw [map_mul,map_mul,show e (c • a) = c • e a from e.toAlgEquiv.toLinearEquiv.map_smul c a] at h
  exact ⟨c,h⟩

theorem enter (a : M G) (i : ℕ) : entry i (put i a) = a := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  change adjoint (inc i) (inc i (a.val (adjoint (inc i) (inc i x)))) = a.val x
  rw [cancel,cancel]

theorem lift {a : M G} (sa : star a = a) (ne : a ≠ 0) (ha : Scalar a) : Atom G := by
  refine ⟨put 0 a,?_,?_,?_⟩
  · apply Subtype.ext
    change star ((inc 0).comp (a.val.comp (adjoint (inc 0)))) = _
    have e : star a.val = a.val := congrArg Subtype.val sa
    rw [star_eq_adjoint,adjoint_comp,adjoint_comp,adjoint_adjoint,← star_eq_adjoint,e,comp_assoc]
    rfl
  · intro e
    exact ne ((enter a 0).symm.trans (by rw [e]; apply Subtype.ext; ext x; simp [entry]))
  · intro b
    obtain ⟨c,h⟩ := ha (entry 0 b)
    refine ⟨c,?_⟩
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    change inc 0 ((a * entry 0 b * a).val (adjoint (inc 0) x)) =
      c • inc 0 (a.val (adjoint (inc 0) x))
    rw [h]
    exact map_smul (inc 0) c _

theorem descend (h : Atom G) : ∃ x : M G, star x = x ∧ x ≠ 0 ∧ Scalar x := by
  obtain ⟨a,sa,ne,ha⟩ := h
  have adj : star a.val = a.val := congrArg Subtype.val sa
  obtain ⟨c,hc⟩ := ha 1
  rw [mul_one] at hc
  have eq : star a.val * a.val = c • a.val := by
    rw [adj]
    exact congrArg Subtype.val hc
  have some : ∃ i, entry i a ≠ 0 := by
    by_contra! z
    apply ne
    apply Subtype.ext
    apply lp.ext_continuousLinearMap (by norm_num)
    intro i
    apply ContinuousLinearMap.ext
    intro x
    change a.val (inc i x) = 0
    have hz : adjoint (inc i) (a.val (inc i x)) = 0 :=
      DFunLike.congr_fun (congrArg Subtype.val (z i)) x
    rw [← inner_self_eq_zero (𝕜 := ℂ), ← adjoint_inner_right, ← star_eq_adjoint,
      ← mul_apply, eq, smul_apply, inner_smul_right, ← adjoint_inner_right, hz, inner_zero_right,
      mul_zero]
  obtain ⟨i,hi⟩ := some
  refine ⟨entry i a,?_,hi,?_⟩
  · apply Subtype.ext
    change star ((adjoint (inc i)).comp (a.val.comp (inc i))) = _
    rw [star_eq_adjoint, adjoint_comp, adjoint_comp, adjoint_adjoint,
      ← star_eq_adjoint, adj, comp_assoc]
    rfl
  · intro b
    obtain ⟨d,hd⟩ := ha (put i b)
    refine ⟨d,?_⟩
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    change adjoint (inc i) ((a * put i b * a).val (inc i x)) =
      d • adjoint (inc i) (a.val (inc i x))
    rw [hd]
    exact map_smul (adjoint (inc i)) d _

end
end Microstates.StableCorner
