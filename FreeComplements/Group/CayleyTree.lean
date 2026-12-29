import FreeComplements.Group.CayleyGraph
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace FreeComplements
variable {I : Type*}

theorem signed_pair_reduced_of_ne_one (a b : I × Bool)
    (h : FreeGroup.mk [a] * FreeGroup.mk [b] ≠ 1) : a.1 = b.1 → a.2 = b.2 := by
  rcases a with ⟨i, x⟩
  rcases b with ⟨j, y⟩
  intro he
  change i = j at he
  subst j
  cases x <;> cases y
  all_goals try rfl
  · change (FreeGroup.of i)⁻¹ * FreeGroup.of i ≠ 1 at h
    exact False.elim (h (inv_mul_cancel _))
  · change FreeGroup.of i * (FreeGroup.of i)⁻¹ ≠ 1 at h
    exact False.elim (h (mul_inv_cancel _))

theorem cayleyEdgeLetter_reduced_pair {u v w : FreeGroup I}
    (h : freeCayleyGraph.Adj u v) (k : freeCayleyGraph.Adj v w) (hne : u ≠ w) :
    (cayleyEdgeLetter h).1 = (cayleyEdgeLetter k).1 →
      (cayleyEdgeLetter h).2 = (cayleyEdgeLetter k).2 := by
  apply signed_pair_reduced_of_ne_one
  intro he
  have hw : u * FreeGroup.mk [cayleyEdgeLetter h] * FreeGroup.mk [cayleyEdgeLetter k] = w := by
    rw [cayleyEdgeLetter_spec, cayleyEdgeLetter_spec]
  rw [mul_assoc, he, mul_one] at hw
  exact hne hw

theorem cayleyWalkWord_reduced_of_isPath {u v : FreeGroup I}
    (p : freeCayleyGraph.Walk u v) (hp : p.IsPath) : FreeGroup.IsReduced (cayleyWalkWord p) := by
  induction p with
  | nil => exact FreeGroup.IsReduced.nil
  | @cons u w v h p ih =>
    have ht := ih hp.of_cons
    cases p with
    | nil => exact FreeGroup.IsReduced.singleton
    | @cons _ z _ k p =>
      apply FreeGroup.isReduced_cons_cons.mpr
      refine ⟨cayleyEdgeLetter_reduced_pair h k ?_, ht⟩
      intro he
      have hn := (SimpleGraph.Walk.cons_isPath_iff h (.cons k p)).mp hp |>.2
      apply hn
      rw [he]
      exact List.mem_cons_of_mem _ p.start_mem_support

theorem cayleyWalkWord_injective {u v : FreeGroup I} :
    Function.Injective (@cayleyWalkWord I u v) := by
  intro p
  induction p with
  | nil =>
    intro q he
    cases q with
    | nil => rfl
    | cons h q => simp [cayleyWalkWord] at he
  | @cons u w v h p ih =>
    intro q he
    cases q with
    | nil => simp [cayleyWalkWord] at he
    | @cons _ z _ k q =>
      have hw := List.cons.inj he
      have hz : w = z := (cayleyEdgeLetter_spec h).symm.trans
        ((congrArg (fun a => u * FreeGroup.mk [a]) hw.1).trans (cayleyEdgeLetter_spec k))
      subst z
      have ht := ih hw.2
      cases ht
      rfl

theorem cayleyPath_unique {u v : FreeGroup I} (p q : freeCayleyGraph.Path u v) : p = q := by
  classical
  apply Subtype.ext
  apply cayleyWalkWord_injective
  have hg : FreeGroup.mk (cayleyWalkWord p.val) = FreeGroup.mk (cayleyWalkWord q.val) :=
    mul_left_cancel ((cayleyWalkWord_endpoint p.val).trans (cayleyWalkWord_endpoint q.val).symm)
  have hw := congrArg FreeGroup.toWord hg
  simpa only [FreeGroup.toWord_mk,
    (cayleyWalkWord_reduced_of_isPath p.val p.property).reduce_eq,
    (cayleyWalkWord_reduced_of_isPath q.val q.property).reduce_eq] using hw

theorem freeCayleyGraph_acyclic : (freeCayleyGraph (I := I)).IsAcyclic :=
  SimpleGraph.isAcyclic_of_path_unique (fun _ _ => cayleyPath_unique)

theorem freeCayleyGraph_isTree : (freeCayleyGraph (I := I)).IsTree :=
  ⟨freeCayleyGraph_connected, freeCayleyGraph_acyclic⟩

end FreeComplements
