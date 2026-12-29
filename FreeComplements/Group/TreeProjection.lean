import FreeComplements.Group.AxisGeodesic
namespace FreeComplements

variable {V : Type*} {G : SimpleGraph V}
theorem tree_predecessor_unique (hG : G.IsTree) {o v a b : V}
    (ha : G.Adj a v) (hb : G.Adj b v)
    (hda : G.dist o a + 1 = G.dist o v)
    (hdb : G.dist o b + 1 = G.dist o v) : a = b := by
  obtain ⟨p, hp⟩ := hG.connected.exists_walk_length_eq_dist o a
  obtain ⟨q, hq⟩ := hG.connected.exists_walk_length_eq_dist o b
  have hpv : (p.concat ha).IsPath := (p.concat ha).isPath_of_length_eq_dist
    (by simpa only [SimpleGraph.Walk.length_concat, hp] using hda)
  have hqv : (q.concat hb).IsPath := (q.concat hb).isPath_of_length_eq_dist
    (by simpa only [SimpleGraph.Walk.length_concat, hq] using hdb)
  have he : p.concat ha = q.concat hb :=
    Subtype.mk.inj (hG.isAcyclic.path_unique ⟨_, hpv⟩ ⟨_, hqv⟩)
  simpa only [SimpleGraph.Walk.penultimate_concat] using congrArg SimpleGraph.Walk.penultimate he

theorem tree_dist_increase (hG : G.IsTree) {o a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hne : a ≠ c)
    (h : G.dist o a + 1 = G.dist o b) : G.dist o b + 1 = G.dist o c := by
  rcases hG.dist_eq_dist_add_one_of_adj o hbc with hc | hc
  · exact False.elim (hne (tree_predecessor_unique hG hab hbc.symm h hc.symm))
  · omega

theorem tree_ray_dist_step (hG : G.IsTree) (f : ℕ → V) (o : V)
    (hf : ∀ n, G.Adj (f n) (f (n + 1))) (hi : Function.Injective f)
    (h₀ : G.dist o (f 0) + 1 = G.dist o (f 1)) (n : ℕ) :
    G.dist o (f n) + 1 = G.dist o (f (n + 1)) := by
  induction n with
  | zero => exact h₀
  | succ n ih =>
    apply tree_dist_increase hG (hf n) (hf (n + 1)) _ ih
    exact fun he => by have := hi he; omega

theorem tree_ray_dist (hG : G.IsTree) (f : ℕ → V) (o : V)
    (hf : ∀ n, G.Adj (f n) (f (n + 1))) (hi : Function.Injective f)
    (h₀ : G.dist o (f 0) + 1 = G.dist o (f 1)) (n : ℕ) :
    G.dist o (f n) = G.dist o (f 0) + n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hs := tree_ray_dist_step hG f o hf hi h₀ n
    omega

theorem tree_ray_dist_of_min (hG : G.IsTree) (f : ℕ → V) (o : V)
    (hf : ∀ n, G.Adj (f n) (f (n + 1))) (hi : Function.Injective f)
    (hmin : G.dist o (f 0) ≤ G.dist o (f 1)) (n : ℕ) :
    G.dist o (f n) = G.dist o (f 0) + n := by
  apply tree_ray_dist hG f o hf hi _ n
  have hs : G.dist o (f 0) = G.dist o (f 1) + 1 ∨
      G.dist o (f 1) = G.dist o (f 0) + 1 := by
    simpa only [Nat.zero_add] using hG.dist_eq_dist_add_one_of_adj o (hf 0)
  omega

theorem tree_line_dist_add (hG : G.IsTree) (f : ℤ → V) (o : V)
    (hf : ∀ i, G.Adj (f i) (f (i + 1))) (hi : Function.Injective f)
    (p : ℤ) (hmin : ∀ i, G.dist o (f p) ≤ G.dist o (f i)) (n : ℕ) :
    G.dist o (f (p + n)) = G.dist o (f p) + n := by
  have ha : ∀ k : ℕ, G.Adj (f (p + k)) (f (p + (k + 1 : ℕ))) := by
    intro k
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using hf (p + k)
  have hin : Function.Injective (fun k : ℕ => f (p + k)) := by
    intro a b he
    have := hi he
    omega
  simpa only [Nat.cast_zero, Nat.cast_one, add_zero] using
    tree_ray_dist_of_min hG (fun k : ℕ => f (p + k)) o ha hin
      (by simpa only [Nat.cast_zero, Nat.cast_one, add_zero] using hmin (p + 1)) n

theorem tree_line_dist_sub (hG : G.IsTree) (f : ℤ → V) (o : V)
    (hf : ∀ i, G.Adj (f i) (f (i + 1))) (hi : Function.Injective f)
    (p : ℤ) (hmin : ∀ i, G.dist o (f p) ≤ G.dist o (f i)) (n : ℕ) :
    G.dist o (f (p - n)) = G.dist o (f p) + n := by
  have ha : ∀ i : ℤ, G.Adj (f (-i)) (f (-(i + 1))) := by
    intro i
    convert (hf (-(i + 1))).symm using 1
    congr 1
    omega
  have hm : ∀ i : ℤ, G.dist o (f (-(-p))) ≤ G.dist o (f (-i)) := by
    intro i
    simpa only [neg_neg] using hmin (-i)
  simpa only [neg_add_rev, neg_neg, sub_eq_add_neg, add_comm] using
    tree_line_dist_add hG (fun i : ℤ => f (-i)) o ha (hi.comp neg_injective) (-p) hm n

theorem tree_line_dist_of_min (hG : G.IsTree) (f : ℤ → V) (o : V)
    (hf : ∀ i, G.Adj (f i) (f (i + 1))) (hi : Function.Injective f)
    (p : ℤ) (hmin : ∀ i, G.dist o (f p) ≤ G.dist o (f i)) (j : ℤ) :
    G.dist o (f j) = G.dist o (f p) + (j - p).natAbs := by
  obtain ⟨n, hn | hn⟩ := Int.eq_nat_or_neg (j - p)
  · have hj : j = p + n := by omega
    rw [hn, hj]
    simpa only [Int.natAbs_natCast] using tree_line_dist_add hG f o hf hi p hmin n
  · have hj : j = p - n := by omega
    rw [hn, hj]
    simpa only [Int.natAbs_neg, Int.natAbs_natCast] using
      tree_line_dist_sub hG f o hf hi p hmin n

theorem tree_line_existsUnique_nearest (hG : G.IsTree) (f : ℤ → V) (o : V)
    (hf : ∀ i, G.Adj (f i) (f (i + 1))) (hi : Function.Injective f) :
    ∃! p : ℤ, ∀ i, G.dist o (f p) ≤ G.dist o (f i) := by
  let p := Function.argmin (fun i : ℤ => G.dist o (f i))
  have hp : ∀ i, G.dist o (f p) ≤ G.dist o (f i) :=
    fun i => Function.argmin_le (fun j : ℤ => G.dist o (f j)) i
  refine ⟨p, hp, ?_⟩
  intro q hq
  have hd := tree_line_dist_of_min hG f o hf hi p hp q
  have hm := hq p
  omega

variable {I : Type*} [DecidableEq I]

noncomputable def conjugateAxisProjection (g x : FreeGroup I) : ℤ :=
  Function.argmin (fun i : ℤ => freeCayleyGraph.dist x (conjugateAxisVertex g i))

theorem conjugateAxisProjection_min (g x : FreeGroup I) (i : ℤ) :
    freeCayleyGraph.dist x (conjugateAxisVertex g (conjugateAxisProjection g x)) ≤
      freeCayleyGraph.dist x (conjugateAxisVertex g i) :=
  Function.argmin_le (fun j : ℤ => freeCayleyGraph.dist x (conjugateAxisVertex g j)) i


theorem conjugateAxisProjection_dist {g : FreeGroup I} (hg : g ≠ 1)
    (x : FreeGroup I) (j : ℤ) :
    freeCayleyGraph.dist x (conjugateAxisVertex g j) =
      freeCayleyGraph.dist x (conjugateAxisVertex g (conjugateAxisProjection g x)) +
        (j - conjugateAxisProjection g x).natAbs :=
  tree_line_dist_of_min freeCayleyGraph_isTree (conjugateAxisVertex g) x
    (conjugateAxisVertex_adj hg) (conjugateAxisVertex_injective hg)
    (conjugateAxisProjection g x) (conjugateAxisProjection_min g x) j


theorem conjugateAxisProjection_eq_iff {g : FreeGroup I} (hg : g ≠ 1)
    (x : FreeGroup I) (p : ℤ) : p = conjugateAxisProjection g x ↔
      ∀ i, freeCayleyGraph.dist x (conjugateAxisVertex g p) ≤
        freeCayleyGraph.dist x (conjugateAxisVertex g i) := by
  constructor
  · intro hp
    subst p
    exact conjugateAxisProjection_min g x
  · intro hp
    have hd := conjugateAxisProjection_dist hg x p
    have hm := hp (conjugateAxisProjection g x)
    omega
end FreeComplements
