import FreeComplements.Group.CayleyMetric
import Mathlib.Tactic

namespace FreeComplements
variable {I : Type*}

def cyclicBlockVertex (L : List (I × Bool)) (q : ℤ) (r : ℕ) : FreeGroup I :=
  FreeGroup.mk L ^ q * FreeGroup.mk (L.take r)

theorem cyclicBlockVertex_adj (L : List (I × Bool)) (q : ℤ) (r : ℕ) (hr : r < L.length) :
    freeCayleyGraph.Adj (cyclicBlockVertex L q r) (cyclicBlockVertex L q (r + 1)) := by
  apply (freeCayleyGraph_adj_iff _ _).mpr
  refine ⟨L[r], ?_⟩
  simp only [cyclicBlockVertex, List.take_succ_eq_append_getElem hr, ← FreeGroup.mul_mk,
    mul_assoc]

theorem cyclicBlockVertex_boundary (L : List (I × Bool)) (q : ℤ) :
    cyclicBlockVertex L q L.length = cyclicBlockVertex L (q + 1) 0 := by
  simp [cyclicBlockVertex, List.take_length, ← FreeGroup.one_eq_mk, zpow_add_one]

def cyclicAxisVertex (L : List (I × Bool)) (n : ℤ) : FreeGroup I :=
  cyclicBlockVertex L (n / (L.length : ℤ)) (n % (L.length : ℤ)).toNat

theorem cyclicAxisVertex_block (L : List (I × Bool)) (q : ℤ) (r : ℕ)
    (hr : r < L.length) :
    cyclicAxisVertex L ((r : ℤ) + (L.length : ℤ) * q) = cyclicBlockVertex L q r := by
  have hp : (0 : ℤ) < L.length := by omega
  simp only [cyclicAxisVertex, Int.add_mul_ediv_left _ _ (ne_of_gt hp),
    Int.add_mul_emod_self_left, Int.ediv_eq_zero_of_lt (b := (L.length : ℤ)) (Int.natCast_nonneg r) (by omega),
    Int.emod_eq_of_lt (b := (L.length : ℤ)) (Int.natCast_nonneg r) (by omega), zero_add, Int.toNat_natCast]

theorem cyclicAxisVertex_translate (L : List (I × Bool)) (hL : 0 < L.length) (n : ℤ) :
    cyclicAxisVertex L (n + L.length) = FreeGroup.mk L * cyclicAxisVertex L n := by
  have hd : (n + L.length) / (L.length : ℤ) = n / (L.length : ℤ) + 1 := by
    simpa only [mul_one] using Int.add_mul_ediv_left n 1 (show (L.length : ℤ) ≠ 0 by omega)
  have hm : (n + L.length) % (L.length : ℤ) = n % (L.length : ℤ) := by
    simpa only [mul_one] using Int.add_mul_emod_self_left n (L.length : ℤ) 1
  simp only [cyclicAxisVertex, cyclicBlockVertex, hd, hm]
  rw [add_comm (n / (L.length : ℤ)) 1, zpow_add, zpow_one, mul_assoc]

theorem cyclicAxisVertex_block_le (L : List (I × Bool)) (hL : 0 < L.length)
    (q : ℤ) (r : ℕ) (hr : r ≤ L.length) :
    cyclicAxisVertex L ((r : ℤ) + (L.length : ℤ) * q) = cyclicBlockVertex L q r := by
  rcases lt_or_eq_of_le hr with h | rfl
  · exact cyclicAxisVertex_block L q r h
  · have he : (L.length : ℤ) + (L.length : ℤ) * q =
        (0 : ℤ) + (L.length : ℤ) * (q + 1) := by ring
    rw [he, cyclicBlockVertex_boundary]
    simpa using cyclicAxisVertex_block L (q + 1) 0 hL

theorem cyclicAxisVertex_adj (L : List (I × Bool)) (hL : 0 < L.length) (n : ℤ) :
    freeCayleyGraph.Adj (cyclicAxisVertex L n) (cyclicAxisVertex L (n + 1)) := by
  let q := n / (L.length : ℤ)
  let r := (n % (L.length : ℤ)).toNat
  have hp : (0 : ℤ) < L.length := by omega
  have hr0 := Int.emod_nonneg n (ne_of_gt hp)
  have hrlt := Int.emod_lt_of_pos n hp
  have hr : r < L.length := by omega
  have he : (r : ℤ) + (L.length : ℤ) * q = n := by
    simpa only [r, q, Int.toNat_of_nonneg hr0] using Int.emod_add_mul_ediv n (L.length : ℤ)
  have hs : ((r + 1 : ℕ) : ℤ) + (L.length : ℤ) * q = n + 1 := by omega
  rw [← he, cyclicAxisVertex_block L q r hr]
  have hn := cyclicAxisVertex_block_le L hL q (r + 1) (by omega)
  rw [hs] at hn
  rw [he, hn]
  exact cyclicBlockVertex_adj L q r hr

theorem cyclicAxisVertex_multiple (L : List (I × Bool)) (hL : 0 < L.length) (q : ℤ) :
    cyclicAxisVertex L ((L.length : ℤ) * q) = FreeGroup.mk L ^ q := by
  simpa [cyclicBlockVertex, ← FreeGroup.one_eq_mk] using cyclicAxisVertex_block L q 0 hL

variable [DecidableEq I]
noncomputable def conjugateAxisVertex (g : FreeGroup I) (n : ℤ) : FreeGroup I :=
  cyclicConjugator g * cyclicAxisVertex (FreeGroup.reduceCyclically g.toWord) n

theorem conjugateAxisVertex_adj {g : FreeGroup I} (hg : g ≠ 1) (n : ℤ) :
    freeCayleyGraph.Adj (conjugateAxisVertex g n) (conjugateAxisVertex g (n + 1)) := by
  exact (cayleyLeft (cyclicConjugator g)).toHom.map_adj
    (cyclicAxisVertex_adj _ (cyclicCore_length_pos hg) n)

theorem conjugateAxisVertex_translate {g : FreeGroup I} (hg : g ≠ 1) (n : ℤ) :
    conjugateAxisVertex g (n + (FreeGroup.reduceCyclically g.toWord).length) =
      g * conjugateAxisVertex g n := by
  simp only [conjugateAxisVertex, cyclicAxisVertex_translate _ (cyclicCore_length_pos hg)]
  have ht : g * cyclicConjugator g = cyclicConjugator g * cyclicCore g := by
    simpa using zpow_mul_cyclicConjugator g 1
  rw [← mul_assoc g, ht, mul_assoc]
  rfl

theorem conjugateAxisVertex_multiple {g : FreeGroup I} (hg : g ≠ 1) (q : ℤ) :
    conjugateAxisVertex g (((FreeGroup.reduceCyclically g.toWord).length : ℤ) * q) =
      g ^ q * cyclicConjugator g := by
  rw [conjugateAxisVertex, cyclicAxisVertex_multiple _ (cyclicCore_length_pos hg)]
  exact (zpow_mul_cyclicConjugator g q).symm

end FreeComplements
