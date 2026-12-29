import FreeComplements.Group.TreeProjection

namespace FreeComplements

variable {V : Type*} {G : SimpleGraph V}
theorem tree_rectangle_zero (hG : G.IsTree) {x y a b : V}
    (hxy : G.Adj x y) (hab : G.Adj a b) (h : ℕ)
    (hxa : G.dist x a = h) (hyb : G.dist y b = h)
    (hxb : G.dist x b = h + 1) (hya : G.dist y a = h + 1) : h = 0 := by
  obtain ⟨p, hp⟩ := hG.connected.exists_walk_length_eq_dist x a
  obtain ⟨q, hq⟩ := hG.connected.exists_walk_length_eq_dist y b
  have hpb : (p.concat hab).IsPath := (p.concat hab).isPath_of_length_eq_dist
    (by simp only [SimpleGraph.Walk.length_concat, hp, hxa, hxb])
  have hqb : (q.cons hxy).IsPath := (q.cons hxy).isPath_of_length_eq_dist
    (by simp only [SimpleGraph.Walk.length_cons, hq, hyb, hxb])
  have he : p.concat hab = q.cons hxy :=
    Subtype.mk.inj (hG.isAcyclic.path_unique ⟨_, hpb⟩ ⟨_, hqb⟩)
  cases p with
  | nil => simpa only [SimpleGraph.dist_self] using hxa.symm
  | @cons x z a hx p =>
    have hs := congrArg SimpleGraph.Walk.snd he
    simp only [SimpleGraph.Walk.concat_cons, SimpleGraph.Walk.snd_cons] at hs
    subst z
    have hd := SimpleGraph.dist_le p
    simp only [SimpleGraph.Walk.length_cons] at hp
    omega

theorem tree_adjacent_gates (hG : G.IsTree) {x y a b : V}
    (hxy : G.Adj x y)
    (hx : G.dist x b = G.dist x a + G.dist a b)
    (hy : G.dist y a = G.dist y b + G.dist a b) :
    a = b ∨ (x = a ∧ y = b) := by
  have ht₁ := hG.connected.dist_triangle (u := x) (v := y) (w := b)
  have ht₂ := hG.connected.dist_triangle (u := y) (v := x) (w := a)
  have hd : G.dist x y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hxy
  have hd' : G.dist y x = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hxy.symm
  by_cases hab : a = b
  · exact Or.inl hab
  · have hpos : 0 < G.dist a b := hG.connected.pos_dist_of_ne hab
    have hab₁ : G.dist a b = 1 := by omega
    have hz := tree_rectangle_zero hG hxy (SimpleGraph.dist_eq_one_iff_adj.mp hab₁)
      (G.dist x a) rfl (by omega) (by omega) (by omega)
    exact Or.inr ⟨hG.connected.dist_eq_zero_iff.mp hz,
      hG.connected.dist_eq_zero_iff.mp (by omega)⟩

theorem walk_gate_mem (P : V → V)
    (hP : ∀ {x y}, G.Adj x y → P x = P y ∨ (x = P x ∧ y = P y))
    {x y : V} (p : G.Walk x y) (hne : P x ≠ P y) : P x ∈ p.support := by
  induction p with
  | nil => exact False.elim (hne rfl)
  | cons hadj p ih =>
    rcases hP hadj with he | he
    · rw [he]
      exact List.mem_cons_of_mem _ (ih (he ▸ hne))
    · rw [← he.1]
      exact (p.cons hadj).start_mem_support

theorem shortest_walk_dist_split (hG : G.Connected) {x y a : V}
    (p : G.Walk x y) (hp : p.length = G.dist x y) (ha : a ∈ p.support) :
    G.dist x y = G.dist x a + G.dist a y := by
  obtain ⟨q, r, he⟩ := p.mem_support_iff_exists_append.mp ha
  have hl : p.length = q.length + r.length := by rw [he, SimpleGraph.Walk.length_append]
  have hq := SimpleGraph.dist_le q
  have hr := SimpleGraph.dist_le r
  have ht := hG.dist_triangle (u := x) (v := a) (w := y)
  omega

variable {I : Type*} [DecidableEq I]
theorem conjugateAxisProjection_adj {g x y : FreeGroup I} (hg : g ≠ 1)
    (hxy : freeCayleyGraph.Adj x y) :
    conjugateAxisVertex g (conjugateAxisProjection g x) =
      conjugateAxisVertex g (conjugateAxisProjection g y) ∨
    (x = conjugateAxisVertex g (conjugateAxisProjection g x) ∧
      y = conjugateAxisVertex g (conjugateAxisProjection g y)) := by
  apply tree_adjacent_gates freeCayleyGraph_isTree hxy
  · simpa only [conjugateAxisVertex_dist hg] using
      conjugateAxisProjection_dist hg x (conjugateAxisProjection g y)
  · rw [SimpleGraph.dist_comm (u := conjugateAxisVertex g (conjugateAxisProjection g x))
      (v := conjugateAxisVertex g (conjugateAxisProjection g y))]
    simpa only [conjugateAxisVertex_dist hg] using
      conjugateAxisProjection_dist hg y (conjugateAxisProjection g x)

theorem conjugateAxisProjection_dist_of_ne {g x y : FreeGroup I} (hg : g ≠ 1)
    (hne : conjugateAxisProjection g x ≠ conjugateAxisProjection g y) :
    freeCayleyGraph.dist x y =
      freeCayleyGraph.dist x (conjugateAxisVertex g (conjugateAxisProjection g x)) +
      freeCayleyGraph.dist y (conjugateAxisVertex g (conjugateAxisProjection g y)) +
      (conjugateAxisProjection g x - conjugateAxisProjection g y).natAbs := by
  obtain ⟨p, hp⟩ := freeCayleyGraph_connected.exists_walk_length_eq_dist x y
  have hm := walk_gate_mem (fun z => conjugateAxisVertex g (conjugateAxisProjection g z))
    (fun h => conjugateAxisProjection_adj hg h) p
    (fun he => hne (conjugateAxisVertex_injective hg he))
  rw [shortest_walk_dist_split freeCayleyGraph_connected p hp hm,
    SimpleGraph.dist_comm (u := conjugateAxisVertex g (conjugateAxisProjection g x)) (v := y),
    conjugateAxisProjection_dist hg y (conjugateAxisProjection g x), add_assoc]

theorem conjugateAxisProjection_translate {g : FreeGroup I} (hg : g ≠ 1)
    (x : FreeGroup I) :
    conjugateAxisProjection g (g * x) =
      conjugateAxisProjection g x + (FreeGroup.reduceCyclically g.toWord).length := by
  symm
  apply (conjugateAxisProjection_eq_iff hg (g * x) _).mpr
  intro i
  have hi : conjugateAxisVertex g i =
      g * conjugateAxisVertex g (i - (FreeGroup.reduceCyclically g.toWord).length) := by
    simpa only [sub_add_cancel] using
      conjugateAxisVertex_translate hg (i - (FreeGroup.reduceCyclically g.toWord).length)
  rw [conjugateAxisVertex_translate hg, hi, freeCayleyGraph_dist_left, freeCayleyGraph_dist_left]
  exact conjugateAxisProjection_min g x _

theorem conjugateAxis_displacement {g : FreeGroup I} (hg : g ≠ 1) (x : FreeGroup I) :
    freeCayleyGraph.dist x (g * x) =
      2 * freeCayleyGraph.dist x (conjugateAxisVertex g (conjugateAxisProjection g x)) +
      (FreeGroup.reduceCyclically g.toWord).length := by
  have hne : conjugateAxisProjection g x ≠ conjugateAxisProjection g (g * x) := by
    rw [conjugateAxisProjection_translate hg]
    have hp := cyclicCore_length_pos hg
    omega
  have hd := conjugateAxisProjection_dist_of_ne hg hne
  rw [conjugateAxisProjection_translate hg, conjugateAxisVertex_translate hg,
    freeCayleyGraph_dist_left] at hd
  omega

theorem conjugateAxis_min_displacement_iff {g : FreeGroup I} (hg : g ≠ 1)
    (x : FreeGroup I) :
    freeCayleyGraph.dist x (g * x) = (FreeGroup.reduceCyclically g.toWord).length ↔
      x ∈ Set.range (conjugateAxisVertex g) := by
  constructor
  · intro hx
    have hd := conjugateAxis_displacement hg x
    have hz : freeCayleyGraph.dist x
        (conjugateAxisVertex g (conjugateAxisProjection g x)) = 0 := by omega
    exact ⟨conjugateAxisProjection g x,
      (freeCayleyGraph_connected.dist_eq_zero_iff.mp hz).symm⟩
  · rintro ⟨i, rfl⟩
    rw [← conjugateAxisVertex_translate hg, conjugateAxisVertex_dist hg]
    simp

theorem conjugateAxis_mem_mul_iff {g h : FreeGroup I} (hg : g ≠ 1)
    (hcomm : Commute h g) (x : FreeGroup I) :
    h * x ∈ Set.range (conjugateAxisVertex g) ↔ x ∈ Set.range (conjugateAxisVertex g) := by
  rw [← conjugateAxis_min_displacement_iff hg (h * x),
    ← conjugateAxis_min_displacement_iff hg x]
  have he : g * (h * x) = h * (g * x) := by
    rw [← mul_assoc, ← hcomm.eq, mul_assoc]
  rw [he, freeCayleyGraph_dist_left]
end FreeComplements
