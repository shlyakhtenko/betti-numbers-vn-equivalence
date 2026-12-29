import Microstates.OrbitAction

namespace Microstates.OrbitNet
open MatrixTuple MatrixSize OrbitRate OrbitAction Metric Clouds
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {n N : ℕ}

theorem maximal (S : Finset (Space n N)) {r : ℝ} (hr : 0 < r) :
    ∃ T ⊆ S, Separated r T ∧ ∀ x ∈ S, ∃ y ∈ T, ∃ u : unitary (Mat N), dist x (act u y) < r := by
  classical
  let F := S.powerset.filter (Separated r)
  have hF : F.Nonempty := ⟨∅,by simp [F,Separated]⟩
  obtain ⟨T,hT,hm⟩ := Finset.exists_max_image F Finset.card hF
  obtain ⟨ht,hs⟩ := Finset.mem_filter.mp hT
  have hsub := Finset.mem_powerset.mp ht
  refine ⟨T,hsub,hs,?_⟩
  intro x hx
  by_cases h : x ∈ T
  · have h₁ : act (1 : unitary (Mat N)) x = x := by
      apply MatrixTuple.ext
      intro i
      simp [action]
    exact ⟨x,h,1,by rwa [h₁,dist_self]⟩
  by_contra! hn
  have he (y) (hy : y ∈ T) (z w) (hz : Conjugate x z) (hw : Conjugate y w) :
      r ≤ dist z w := by
    obtain ⟨u,hu⟩ := hz
    obtain ⟨v,hv⟩ := hw
    rw [show z = act u x from MatrixTuple.ext hu,show w = act v y from MatrixTuple.ext hv,
      ← iso (star u),inverse,mul]
    exact hn y hy _
  have hi : insert x T ∈ F := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hx hsub),?_⟩
    intro a ha b hb hab z w hz hw
    rcases Finset.mem_insert.mp ha with rfl|ha' <;> rcases Finset.mem_insert.mp hb with rfl|hb'
    · exact (hab rfl).elim
    · exact he _ hb' _ _ hz hw
    · rw [dist_comm]; exact he _ ha' _ _ hw hz
    exact hs a ha' b hb' hab z w hz hw
  have hh := hm _ hi
  rw [Finset.card_insert_of_notMem h] at hh
  exact Nat.not_succ_le_self _ hh

def cost (n : ℕ) (R : ℝ) := 1 + n * (2*R)

theorem compare [NeZero N] {r R : ℝ} (hr : 0 < r) (hs : r ≤ 1) (hR : 0 ≤ R)
    {E : Set (Space n N)} (hE : ∀ x ∈ E, ∀ i, ‖matrix x i‖ ≤ R)
    (S : Finset (Space n N)) (hp : Packs r E S) :
    ∃ T ⊆ S, Separated (r/4) T ∧
      (S.card : ℝ) ≤ T.card * ((243 * (16 * cost n R))/r)^(N^2) := by
  classical
  obtain ⟨T,hT,ht,hh⟩ := maximal S (show 0 < r/4 by positivity)
  have hc : 1 ≤ cost n R := by unfold cost; exact le_add_of_nonneg_right (by positivity)
  have hc' : 0 < cost n R := one_pos.trans_le hc
  let d := r / (16 * cost n R)
  obtain ⟨I,hI,f,hf,hl⟩ := UnitaryCover.labels N (show 0 < d by unfold d; positivity)
    (by unfold d; rw [div_le_iff₀ (by positivity)]; linarith)
  choose a ha u hu using fun x : ↥S => hh x.val x.property
  let L (x : ↥S) : ↥T × I := (⟨a x,ha x⟩,f (u x))
  have hinj : Function.Injective L := by
    intro x y he
    have he₁ : a x = a y := congrArg (fun z : ↥T × I => z.1.val) he
    have he₂ : f (u x) = f (u y) := congrArg Prod.snd he
    have hm := moving (u x) (u y) (a x) (hE _ (hp.1 (hT (ha x))))
    have h₁ := mul_lt_mul_of_pos_left (hl _ _ he₂) hc'
    have h₂ : cost n R * (4*d) = r/4 := by unfold d; field_simp; norm_num
    have h₃ := mul_le_mul_of_nonneg_right
      (show (n:ℝ)*(2*R) ≤ cost n R from le_add_of_nonneg_left one_pos.le)
      (MatrixSize.nonneg ((u x : Mat N) - (u y : Mat N)))
    have hd := hm.trans_lt (h₃.trans_lt (h₁.trans_eq h₂))
    have hy := hu y
    rw [← he₁] at hy
    apply Subtype.ext
    by_contra hne
    have hball : act (u x) (a x) ∈ ball x.val r := by
      rw [mem_ball,dist_comm]; linarith [hu x]
    apply Set.disjoint_left.mp (hp.2 x.property y.property hne) hball
    rw [mem_ball]
    exact (dist_triangle_right _ _ (act (u y) (a x))).trans_lt (by linarith)
  have hcard := Fintype.card_le_of_injective L hinj
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe] at hcard
  refine ⟨T,hT,ht,?_⟩
  have he : 243/d = 243 * (16 * cost n R) /r := by unfold d; field_simp
  rw [← he]
  exact le_trans (by exact_mod_cast hcard : (S.card : ℝ) ≤ (T.card : ℝ) * Fintype.card I)
    (mul_le_mul_of_nonneg_left hf (by positivity))

end
end Microstates.OrbitNet
