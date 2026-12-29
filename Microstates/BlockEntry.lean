import Microstates.MatrixData

namespace Microstates.BlockEntry
open MatrixData Repack CStarAbsorption
open scoped Classical ComplexOrder
noncomputable section
variable {A I : Type} [CStarAlgebra A] [Fintype I] {o : I → I} {p v : I → A}

def entry (v : I → A) (x : A) (i j : I) := v i*x*star (v j)

theorem front (s : System o p v) (i : I) : star (v i)*p (o i) = star (v i) := by
  simpa only [star_mul,s.blocks.adj] using congrArg star (s.link i).target

theorem back (s : System o p v) (i : I) : p i*star (v i) = star (v i) := by
  simpa only [star_mul,s.blocks.adj] using congrArg star (s.link i).source

theorem delta (s : System o p v) (i j : I) (ne : i ≠ j) : v i*star (v j) = 0 := by
  calc
    _ = v i*p i*(p j*star (v j)) := by rw [(s.link i).source,back s]
    _ = 0 := by rw [← mul_assoc,mul_assoc (v i),s.blocks.orth _ _ ne,mul_zero,zero_mul]

theorem total (s : System o p v) : ∑ i, star (v i)*v i = 1 := by
  simp only [fun i => (s.link i).right,s.one]

theorem ext (s : System o p v) {x y : A} (h : ∀ i j, entry v x i j = entry v y i j) :
    x = y := by
  have eq (a : A) : a = ∑ i, ∑ j, star (v i)*entry v a i j*v j := by
    calc
      a = (∑ i, star (v i)*v i)*a*(∑ j, star (v j)*v j) := by rw [total s,one_mul,mul_one]
      _ = _ := by
        simp only [Finset.sum_mul,Finset.mul_sum,entry,mul_assoc]
        exact Finset.sum_comm
  rw [eq x,eq y]
  simp only [h]

theorem product (s : System o p v) (x y : A) (i j : I) :
    entry v (x*y) i j = ∑ k, entry v x i k * entry v y k j := by
  calc
    _ = v i*x*(∑ k, star (v k)*v k)*(y*star (v j)) := by rw [total s,mul_one]; simp [entry,mul_assoc]
    _ = _ := by simp only [Finset.mul_sum,Finset.sum_mul,entry,mul_assoc]

theorem scalar (s : System o p v) (root : ∀ i, o (o i) = o i)
    (mini : ∀ i x, ∃ c : ℂ, p i*x*p i = c • p i)
    (sep : ∀ i j, o i ≠ o j → ∀ x, p i*x*p j = 0) (x : A) (i j : I) :
    ∃ c : ℂ, entry v x i j = c • p (o i) ∧ (o i ≠ o j → c = 0) := by
  have e : p (o i)*entry v x i j*p (o j) = entry v x i j := by
    unfold entry
    rw [← mul_assoc,← mul_assoc,(s.link i).target,mul_assoc,front s]
  by_cases h : o i = o j
  · obtain ⟨c,hc⟩ := mini (o i) (entry v x i j)
    rw [← h] at e
    exact ⟨c,e.symm.trans hc,fun ne => (ne h).elim⟩
  · refine ⟨0,?_,fun _ => rfl⟩
    rw [zero_smul]
    exact e.symm.trans (sep _ _ (by rwa [root,root]) _)

def realize (v : I → A) (c : I → I → ℂ) := ∑ i, ∑ j, c i j • (star (v i)*v j)

theorem realize_entry (s : System o p v) (c : I → I → ℂ)
    (hc : ∀ i j, o i ≠ o j → c i j = 0) (i j : I) :
    entry v (realize v c) i j = c i j • p (o i) := by
  unfold entry realize
  rw [Finset.mul_sum,Finset.sum_mul,Finset.sum_eq_single i]
  · rw [Finset.mul_sum,Finset.sum_mul,Finset.sum_eq_single j]
    · by_cases h : o i = o j
      · rw [mul_smul_comm,smul_mul_assoc,← mul_assoc (v i), (s.link i).left,
          mul_assoc,(s.link j).left,← h,s.blocks.idem]
      · rw [hc i j h,zero_smul,zero_smul,mul_zero,zero_mul]
    · intro k _ ne
      rw [mul_assoc,smul_mul_assoc,mul_assoc,delta s k j ne, mul_zero,smul_zero,mul_zero]
    · simp
  · intro k _ ne
    rw [Finset.mul_sum]
    simp only [mul_smul_comm,← mul_assoc (v i),delta s i k ne.symm,zero_mul,smul_zero,
      Finset.sum_const_zero]
  · simp

theorem trace [PartialOrder A] [StarOrderedRing A] (τ : FaithfulTracialState A)
    (s : System o p v) (x : A) :
    τ.positiveMap x = ∑ i, τ.positiveMap (entry v x i i) := by
  have h (i : I) : τ.positiveMap (entry v x i i) = τ.positiveMap (p i*x) := by
    rw [entry,τ.tracial,← mul_assoc,(s.link i).right]
  simp only [h,← map_sum,← Finset.sum_mul,s.one,one_mul]

end
end Microstates.BlockEntry
