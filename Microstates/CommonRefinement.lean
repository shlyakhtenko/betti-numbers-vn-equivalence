import Microstates.MeshSample
import Mathlib.Data.Finset.Sort

namespace Microstates.CommonRefinement
open DyadicMesh MeshSample InverseRotation
noncomputable section
variable {A : Type} [CStarAlgebra A] {t : ℝ}

structure Grid where
  time : ℕ → ℝ
  zero : time 0 = 0
  strictTime : StrictMono time

theorem Grid.mono (g : Grid) : Monotone g.time := g.strictTime.monotone

theorem exists_grid (s : Finset ℝ) (hs : 0 ∈ s) (hp : ∀ x ∈ s, 0 ≤ x) :
    ∃ g : Grid, ∀ x ∈ s, x ∈ Set.range g.time := by
  have hc : 0 < s.card := Finset.card_pos.mpr ⟨0,hs⟩
  let f : ℕ → Fin s.card := fun k => ⟨min k (s.card-1),by omega⟩
  have hm : Monotone f := fun _ _ h => Fin.mk_le_mk.mpr (min_le_min_right _ h)
  let T := s.orderEmbOfFin rfl ∘ f
  have hT : Monotone T := (s.orderEmbOfFin rfl).monotone.comp hm
  let U (k : ℕ) := T k + ((k - (s.card-1) : ℕ) : ℝ)
  have hu : StrictMono U := by
    intro i j hij
    by_cases hj : j < s.card
    · have he : f i < f j := by
        change min i (s.card-1) < min j (s.card-1)
        omega
      exact add_lt_add_of_lt_of_le ((s.orderEmbOfFin rfl).strictMono he)
        (Nat.cast_le.mpr (by omega))
    exact add_lt_add_of_le_of_lt (hT hij.le) (Nat.cast_lt.mpr (by omega))
  have hmem (x : ℝ) (hx : x ∈ s) : x ∈ Set.range U := by
    obtain ⟨j,rfl⟩ := (show x ∈ Set.range (s.orderEmbOfFin rfl) by
      rw [Finset.range_orderEmbOfFin]; exact hx)
    refine ⟨j.val,?_⟩
    have hfj : f j.val = j := by apply Fin.ext; simp only [f]; omega
    simp only [U,T,Function.comp_apply,hfj,show j.val - (s.card-1) = 0 by omega,
      Nat.cast_zero,add_zero]
  obtain ⟨j,hj⟩ := hmem 0 hs
  have h0 : U 0 = 0 := le_antisymm ((hu.monotone (Nat.zero_le j)).trans_eq hj)
    (add_nonneg (hp _ (s.orderEmbOfFin_mem rfl (f 0))) (Nat.cast_nonneg _))
  exact ⟨⟨U,h0,hu⟩,hmem⟩

def nodes (t : ℝ) (n : ℕ) :=
  (Finset.range (2^n+1)).image (mesh t n)

theorem common (s : Finset ℝ) (hp : ∀ x ∈ s, 0 < x) (n : ℕ) :
    ∃ g : Grid, ∀ x ∈ s, ∀ k ≤ 2^n, mesh x n k ∈ Set.range g.time := by
  obtain ⟨g,hg⟩ := exists_grid (insert 0 (s.biUnion (fun t => nodes t n))) (by simp) (by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|h
    · exact le_rfl
    obtain ⟨t,ht,e⟩ := Finset.mem_biUnion.mp h
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp e
    exact (partition (hp t ht) n).nonneg k)
  refine ⟨g,fun x hx k hk => hg _ (Finset.mem_insert_of_mem ?_)⟩
  exact Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_image.mpr
    ⟨k,Finset.mem_range.mpr (by omega),rfl⟩⟩

theorem sample (ht : 0 < t) (n k : ℕ) {s : ℝ}
    (hl : mesh t n k ≤ s) (hr : s < mesh t n (k+1)) : left t n s = mesh t n k := by
  have hp : 0 < t / 2^n := by positivity
  unfold left
  congr 1
  exact Nat.floor_eq_iff (div_nonneg ((partition ht n).nonneg k |>.trans hl) hp.le) |>.mpr
    ⟨(le_div_iff₀ hp).mpr hl,(div_lt_iff₀ hp).mpr (by simpa [mesh] using hr)⟩

theorem block (ht : 0 < t) (n k : ℕ) (g : Grid) {a b : ℕ}
    (ha : g.time a = mesh t n k) (hb : g.time b = mesh t n (k+1))
    (V X : ℝ → A) :
    step (V ∘ left t n) X g.time b = step (V ∘ left t n) X g.time a +
      V (g.time a) * (X (g.time b) - X (g.time a)) * star (V (g.time a)) := by
  have hab : a ≤ b := by
    by_contra! e
    exact (strict ht n (Nat.lt_succ_self k)).not_ge (hb.symm.le.trans ((g.mono e.le).trans_eq ha))
  suffices ∀ j, a ≤ j → j ≤ b →
      step (V ∘ left t n) X g.time j = step (V ∘ left t n) X g.time a +
        V (g.time a) * (X (g.time j) - X (g.time a)) * star (V (g.time a)) from this b hab le_rfl
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => intro; simp
  | succ j hj ih =>
    intro hjb
    have e : step (V ∘ left t n) X g.time (j+1) = step (V ∘ left t n) X g.time j +
        V (left t n (g.time j)) * (X (g.time (j+1)) - X (g.time j)) * star (V (left t n (g.time j))) :=
      Finset.sum_range_succ _ _
    rw [e,ih (by omega),add_assoc]
    rcases (g.mono (show j ≤ b by omega)).eq_or_lt with h|h
    · have he := le_antisymm (g.mono hjb) (h.ge.trans (g.mono (Nat.le_succ j)))
      simp [he,h]
    rw [sample ht n k (ha.ge.trans (g.mono hj)) (h.trans_eq hb),← ha,
      ← add_mul,← mul_add,add_comm (_ - _) (_ - _),sub_add_sub_cancel]

theorem represent (ht : 0 < t) (n : ℕ) (g : Grid)
    (h : ∀ k ≤ 2^n, mesh t n k ∈ Set.range g.time) :
    ∃ b, Partition g.time b t ∧ ∀ V X : ℝ → A,
      RotationDistance.run (V ∘ left t n) X g.time b =
        RotationDistance.run V X (mesh t n) (2^n) := by
  suffices ∀ k ≤ 2^n, ∃ j, g.time j = mesh t n k ∧ ∀ V X : ℝ → A,
      step (V ∘ left t n) X g.time j = step V X (mesh t n) k by
    obtain ⟨b,hb,he⟩ := this _ le_rfl
    exact ⟨b,⟨g.zero,hb.trans (partition ht n).last,g.mono⟩,
      fun V X => he (fun s => star (V s)) X⟩
  intro k hk
  induction k with
  | zero => exact ⟨0,g.zero.trans (zero t n).symm,by simp [step]⟩
  | succ k ih =>
    obtain ⟨a,ha,e⟩ := ih (by omega)
    obtain ⟨b,hb⟩ := h _ hk
    refine ⟨b,hb,fun V X => ?_⟩
    rw [block ht n k g ha hb,e V X,ha,hb]
    exact (Finset.sum_range_succ _ _).symm

end
end Microstates.CommonRefinement
