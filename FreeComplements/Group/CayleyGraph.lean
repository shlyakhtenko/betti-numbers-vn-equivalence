import FreeComplements.Group.WordGeometry
import Mathlib.Combinatorics.SimpleGraph.Cayley
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

namespace FreeComplements
variable {I : Type*}

def freeCayleyGraph : SimpleGraph (FreeGroup I) :=
  SimpleGraph.mulCayley (Set.range FreeGroup.of)

def cayleyLeft (g : FreeGroup I) :
    freeCayleyGraph (I := I) ≃g freeCayleyGraph (I := I) where
  toEquiv := Equiv.mulLeft g
  map_rel_iff' := SimpleGraph.mulCayley_adj_mul_iff_right

theorem cayleyLeft_free (g x : FreeGroup I) : cayleyLeft g x = x ↔ g = 1 := by
  change g * x = x ↔ g = 1
  exact mul_eq_right

theorem freeCayleyGraph_adj_generator (i : I) :
    freeCayleyGraph.Adj (1 : FreeGroup I) (FreeGroup.of i) := by
  rw [freeCayleyGraph, SimpleGraph.mulCayley_adj']
  exact ⟨(FreeGroup.of_ne_one i).symm, FreeGroup.of i, ⟨i, rfl⟩, Or.inl (one_mul _)⟩

theorem freeCayleyGraph_reachable_one (g : FreeGroup I) :
    freeCayleyGraph.Reachable (1 : FreeGroup I) g := by
  induction g using FreeGroup.induction_on with
  | C1 => exact SimpleGraph.Reachable.refl _
  | of i => exact (freeCayleyGraph_adj_generator i).reachable
  | inv_of i ih =>
    have h := ih.map (cayleyLeft (FreeGroup.of i)⁻¹).toHom
    simpa [cayleyLeft] using h.symm
  | mul g h ihg ihh =>
    have hh := ihh.map (cayleyLeft g).toHom
    exact ihg.trans (by simpa [cayleyLeft] using hh)

theorem freeCayleyGraph_connected : (freeCayleyGraph (I := I)).Connected := by
  exact ⟨fun u v => (freeCayleyGraph_reachable_one u).symm.trans
    (freeCayleyGraph_reachable_one v)⟩

theorem signedLetter_ne_one (a : I × Bool) : FreeGroup.mk [a] ≠ 1 := by
  rcases a with ⟨i, b⟩
  cases b
  · change (FreeGroup.of i)⁻¹ ≠ 1
    simp [FreeGroup.of_ne_one i]
  · exact FreeGroup.of_ne_one i

theorem freeCayleyGraph_adj_iff (u v : FreeGroup I) :
    freeCayleyGraph.Adj u v ↔ ∃ a : I × Bool, u * FreeGroup.mk [a] = v := by
  rw [freeCayleyGraph, SimpleGraph.mulCayley_adj']
  constructor
  · rintro ⟨_, _, ⟨i, rfl⟩, h | h⟩
    · exact ⟨(i, true), h⟩
    · refine ⟨(i, false), ?_⟩
      change u * (FreeGroup.of i)⁻¹ = v
      rw [h, mul_assoc, mul_inv_cancel, mul_one]
  · rintro ⟨⟨i, b⟩, h⟩
    have hne : u ≠ v := by
      intro he
      have hz : FreeGroup.mk [(i, b)] = 1 := mul_left_cancel (h.trans (he.symm.trans (mul_one u).symm))
      exact signedLetter_ne_one (i, b) hz
    refine ⟨hne, FreeGroup.of i, ⟨i, rfl⟩, ?_⟩
    cases b
    · right
      change u * (FreeGroup.of i)⁻¹ = v at h
      rw [← h, mul_assoc, inv_mul_cancel, mul_one]
    · exact Or.inl h

theorem signedLetter_injective : Function.Injective (fun a : I × Bool => FreeGroup.mk [a]) := by
  classical
  intro a b h
  have hw := congrArg FreeGroup.toWord h
  simpa [FreeGroup.toWord_mk] using hw

theorem freeCayleyGraph_adj_unique_letter {u v : FreeGroup I} (h : freeCayleyGraph.Adj u v) :
    ∃! a : I × Bool, u * FreeGroup.mk [a] = v := by
  obtain ⟨a, ha⟩ := (freeCayleyGraph_adj_iff u v).mp h
  refine ⟨a, ha, ?_⟩
  intro b hb
  exact signedLetter_injective (mul_left_cancel (hb.trans ha.symm))

noncomputable def cayleyEdgeLetter {u v : FreeGroup I} (h : freeCayleyGraph.Adj u v) : I × Bool :=
  (freeCayleyGraph_adj_unique_letter h).choose

theorem cayleyEdgeLetter_spec {u v : FreeGroup I} (h : freeCayleyGraph.Adj u v) :
    u * FreeGroup.mk [cayleyEdgeLetter h] = v :=
  (freeCayleyGraph_adj_unique_letter h).choose_spec.1

noncomputable def cayleyWalkWord {u v : FreeGroup I} :
    (freeCayleyGraph (I := I)).Walk u v → List (I × Bool)
  | .nil => []
  | .cons h p => cayleyEdgeLetter h :: cayleyWalkWord p

theorem cayleyWalkWord_endpoint {u v : FreeGroup I} (p : freeCayleyGraph.Walk u v) :
    u * FreeGroup.mk (cayleyWalkWord p) = v := by
  induction p with
  | nil => simp [cayleyWalkWord, ← FreeGroup.one_eq_mk]
  | @cons u w v h p ih =>
    change u * FreeGroup.mk ([cayleyEdgeLetter h] ++ cayleyWalkWord p) = v
    rw [← FreeGroup.mul_mk, ← mul_assoc, cayleyEdgeLetter_spec, ih]

theorem cayleyWalkWord_length {u v : FreeGroup I} (p : freeCayleyGraph.Walk u v) :
    (cayleyWalkWord p).length = p.length := by
  induction p with
  | nil => rfl
  | cons h p ih => simpa [cayleyWalkWord] using congrArg Nat.succ ih

end FreeComplements
