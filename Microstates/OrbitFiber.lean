import Microstates.BlockRate

namespace Microstates.OrbitFiber
open AsymptoticPacking Real

theorem count {a b K N : ℕ} (hn : 0 < N) (h : a ≤ (K*N+1)*b) :
    normalized N a ≤ normalized N b + K := by
  have hh : max 1 (a:ℝ) ≤ ((K:ℝ)*N+1)*max 1 (b:ℝ) := by
    apply max_le
    · exact one_le_mul_of_one_le_of_one_le (by simp; positivity) (le_max_left _ _)
    exact le_trans (by exact_mod_cast h : (a:ℝ) ≤ ((K:ℝ)*N+1)*b)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
  have he := log_le_log (by positivity) hh
  rw [log_mul (by positivity) (by positivity)] at he
  have hl := log_le_sub_one_of_pos (show 0 < (K:ℝ)*N+1 by positivity)
  have hN : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hm := mul_le_mul_of_nonneg_left (show (N:ℝ) ≤ (N:ℝ)^2 by nlinarith)
    (Nat.cast_nonneg K : (0:ℝ) ≤ K)
  unfold normalized
  rw [← sub_le_iff_le_add',← sub_div,div_le_iff₀ (by positivity)]
  linarith

theorem largest {α : Type} (S : Finset α) (K : ℕ) (P : ℕ → α → Prop)
    (cover : ∀ x ∈ S, ∃ m ≤ K, P m x) :
    ∃ m ≤ K, ∃ T ⊆ S, (∀ x ∈ T, P m x) ∧ S.card ≤ (K+1)*T.card := by
  classical
  let F := Finset.range (K+1)
  let B (m : ℕ) := S.filter (P m)
  obtain ⟨m,hm,hmax⟩ := F.exists_max_image (fun i => (B i).card)
    (by simp [F])
  refine ⟨m,Nat.le_of_lt_succ (Finset.mem_range.mp hm),B m,Finset.filter_subset _ _,
    fun _ hx => (Finset.mem_filter.mp hx).2,?_⟩
  have hi : S ⊆ F.biUnion B := by
    intro x hx
    obtain ⟨i,hl,hp⟩ := cover x hx
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le hl),
      Finset.mem_filter.mpr ⟨hx,hp⟩⟩
  refine (Finset.card_le_card hi).trans (Finset.card_biUnion_le.trans ?_)
  simpa [F] using (Finset.sum_le_sum hmax : ∑ i ∈ F, (B i).card ≤ ∑ _i ∈ F, (B m).card)

theorem enlarge {M L b : ℕ} (hm : 0 < M) (h : M ≤ L) :
    normalized L b ≤ normalized M b := by
  exact div_le_div_of_nonneg_left (log_nonneg (le_max_left _ _)) (by positivity)
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast h) _)

end Microstates.OrbitFiber
