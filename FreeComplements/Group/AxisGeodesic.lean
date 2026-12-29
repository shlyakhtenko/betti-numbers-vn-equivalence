import FreeComplements.Group.AxisVertices

namespace FreeComplements
variable {V : Type*} (G : SimpleGraph V) (hG : G.Connected)
    (f : ℤ → V) (hf : ∀ n, G.Adj (f n) (f (n + 1)))

include hG hf

theorem integerWalk_dist_le_add (i : ℤ) (k : ℕ) : G.dist (f i) (f (i + k)) ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ht := hG.dist_triangle (u := f i) (v := f (i + k)) (w := f (i + ((k + 1 : ℕ) : ℤ)))
    have hs : G.dist (f (i + k)) (f (i + ((k + 1 : ℕ) : ℤ))) = 1 := by
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using
        (SimpleGraph.dist_eq_one_iff_adj.mpr (hf (i + k)))
    omega

theorem integerWalk_dist_le (i j : ℤ) (hij : i ≤ j) : (G.dist (f i) (f j) : ℤ) ≤ j - i := by
  have h := integerWalk_dist_le_add G hG f hf i (j - i).toNat
  have he : i + ((j - i).toNat : ℤ) = j := by omega
  rw [he] at h
  omega

theorem integerWalk_dist_eq_of_bracket (a i j b : ℤ) (hai : a ≤ i) (hij : i ≤ j)
    (hjb : j ≤ b) (hab : (G.dist (f a) (f b) : ℤ) = b - a) :
    (G.dist (f i) (f j) : ℤ) = j - i := by
  have h₁ := integerWalk_dist_le G hG f hf a i hai
  have h₂ := integerWalk_dist_le G hG f hf j b hjb
  have h₃ := integerWalk_dist_le G hG f hf i j hij
  have ht₁ : (G.dist (f a) (f b) : ℤ) ≤ G.dist (f a) (f i) + G.dist (f i) (f b) := by
    exact_mod_cast hG.dist_triangle (u := f a) (v := f i) (w := f b)
  have ht₂ : (G.dist (f i) (f b) : ℤ) ≤ G.dist (f i) (f j) + G.dist (f j) (f b) := by
    exact_mod_cast hG.dist_triangle (u := f i) (v := f j) (w := f b)
  omega

omit hG hf
variable {I : Type*} [DecidableEq I]

theorem conjugateAxisVertex_dist_of_le {g : FreeGroup I} (hg : g ≠ 1)
    (i j : ℤ) (hij : i ≤ j) :
    (freeCayleyGraph.dist (conjugateAxisVertex g i) (conjugateAxisVertex g j) : ℤ) = j - i := by
  let ell : ℤ := (FreeGroup.reduceCyclically g.toWord).length
  let a := i / ell
  let b := j / ell + 1
  have hp : 0 < ell := by
    dsimp [ell]
    exact_mod_cast cyclicCore_length_pos hg
  have hai : ell * a ≤ i := by
    have he := Int.emod_add_mul_ediv i ell
    have hn := Int.emod_nonneg i (ne_of_gt hp)
    dsimp [a]
    omega
  have hjb : j ≤ ell * b := by
    have he := Int.emod_add_mul_ediv j ell
    have hn := Int.emod_lt_of_pos j hp
    dsimp [b]
    nlinarith
  have hab : a ≤ b := by nlinarith
  apply integerWalk_dist_eq_of_bracket freeCayleyGraph freeCayleyGraph_connected
    (conjugateAxisVertex g) (conjugateAxisVertex_adj hg) (ell * a) i j (ell * b) hai hij hjb
  change (freeCayleyGraph.dist
    (conjugateAxisVertex g (((FreeGroup.reduceCyclically g.toWord).length : ℤ) * a))
    (conjugateAxisVertex g (((FreeGroup.reduceCyclically g.toWord).length : ℤ) * b)) : ℤ) = _
  rw [conjugateAxisVertex_multiple hg, conjugateAxisVertex_multiple hg,
    cyclicConjugator_orbit_dist, Nat.cast_mul, Int.natCast_natAbs, abs_of_nonneg (by omega)]
  dsimp [ell]
  ring


theorem conjugateAxisVertex_dist {g : FreeGroup I} (hg : g ≠ 1) (i j : ℤ) :
    freeCayleyGraph.dist (conjugateAxisVertex g i) (conjugateAxisVertex g j) =
      (j - i).natAbs := by
  have he : (freeCayleyGraph.dist (conjugateAxisVertex g i)
      (conjugateAxisVertex g j) : ℤ) = ((j - i).natAbs : ℤ) := by
    rw [Int.natCast_natAbs]
    rcases le_total i j with hij | hji
    · rw [conjugateAxisVertex_dist_of_le hg i j hij, abs_of_nonneg (by omega)]
    · rw [SimpleGraph.dist_comm, conjugateAxisVertex_dist_of_le hg j i hji,
        abs_of_nonpos (by omega)]
      omega
  exact_mod_cast he

theorem conjugateAxisVertex_injective {g : FreeGroup I} (hg : g ≠ 1) :
    Function.Injective (conjugateAxisVertex g) := by
  intro i j he
  have hd := conjugateAxisVertex_dist hg i j
  rw [he, SimpleGraph.dist_self] at hd
  omega

theorem exists_translation_axis {g : FreeGroup I} (hg : g ≠ 1) :
    ∃ a : ℤ → FreeGroup I,
      (∀ i j, freeCayleyGraph.dist (a i) (a j) = (j - i).natAbs) ∧
      (∀ i, a (i + (FreeGroup.reduceCyclically g.toWord).length) = g * a i) ∧
      0 < (FreeGroup.reduceCyclically g.toWord).length :=
  ⟨conjugateAxisVertex g, conjugateAxisVertex_dist hg, conjugateAxisVertex_translate hg,
    cyclicCore_length_pos hg⟩

theorem reduceCyclically_eq_of_cyclicallyReduced (L : List (I × Bool))
    (hL : FreeGroup.IsCyclicallyReduced L) : FreeGroup.reduceCyclically L = L := by
  induction L using List.bidirectionalRec with
  | nil => simp
  | singleton a => simp
  | cons_append a L b ih =>
    rw [FreeGroup.reduceCyclically.cons_append]
    split
    · rename_i h
      have hs := (FreeGroup.isCyclicallyReduced_cons_append_iff.mp hL).2 h.1
      cases hb : b.2 <;> simp_all
    · rfl

theorem exists_translation_axis_of_cyclicallyReduced {g : FreeGroup I} (hg : g ≠ 1)
    (hcyc : FreeGroup.IsCyclicallyReduced g.toWord) :
    ∃ a : ℤ → FreeGroup I,
      (∀ i j, freeCayleyGraph.dist (a i) (a j) = (j - i).natAbs) ∧
      (∀ i, a (i + FreeGroup.norm g) = g * a i) ∧ 0 < FreeGroup.norm g := by
  simpa only [reduceCyclically_eq_of_cyclicallyReduced g.toWord hcyc, FreeGroup.norm] using
    exists_translation_axis hg

end FreeComplements
