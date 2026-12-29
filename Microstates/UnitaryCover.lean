import Microstates.OrbitDecoder

namespace Microstates.UnitaryCover
open MatrixTuple MatrixSize RelativeUnitary Metric Clouds AsymptoticPacking
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {N : ℕ}

theorem coarse (N : ℕ) [NeZero N] :
    ∃ T : Finset (Mat N), (T : Set (Mat N)) ⊆ (unitary (Mat N) : Set (Mat N)) ∧
      (T.card : ℝ) ≤ 81 ^ (N^2) ∧ ∀ u : unitary (Mat N), ∃ c ∈ T, ‖(u : Mat N)-(c : Mat N)‖ ≤ 1/4 := by
  letI : ProperSpace (Mat N) := FiniteDimensional.proper_real _
  have hu : (unitary (Mat N) : Set (Mat N)) ⊆ closedBall 0 1 := by
    intro u h
    rw [mem_closedBall,dist_zero_right]
    exact (CStarRing.norm_coe_unitary (⟨u,h⟩ : unitary (Mat N))).le
  have ht := (isCompact_closedBall (0 : Mat N) 1).totallyBounded.subset hu
  have hr : (0:ℝ) < 1/8 := by norm_num
  obtain ⟨T,hT,he⟩ := exists_largest ht hr
  refine ⟨T,hT.1,?_,fun u => ?_⟩
  · rw [he]
    refine (packing_upper hr (by norm_num) hu).trans_eq ?_
    have hd : Module.finrank ℝ (Mat N) = 2 * N^2 := by
      rw [← Module.finrank_mul_finrank ℝ ℂ]
      simp [Mat,Module.finrank_matrix,sq]
    rw [hd,pow_mul]
    norm_num
  obtain ⟨c,hc,h⟩ := covers ht hr hT he (y := (u : Mat N)) u.property
  rw [dist_eq_norm] at h
  exact ⟨c,hc,by linarith⟩

def coord (c u : Mat N) := field (star c * u)

theorem small (c u : unitary (Mat N)) (h : ‖(u : Mat N)-(c : Mat N)‖ ≤ 1/4) :
    ‖star (c : Mat N) * (u : Mat N) - 1‖ ≤ 1/4 := by
  rw [← show star (c : Mat N) * (c : Mat N) = 1 from c.property.1,← mul_sub,
    show star (c : Mat N) = ((star c : unitary (Mat N)) : Mat N) from rfl,
    CStarRing.norm_coe_unitary_mul]
  exact h

theorem comparison (c u v : unitary (Mat N)) (hu : ‖(u : Mat N)-(c : Mat N)‖ ≤ 1/4)
    (hv : ‖(v : Mat N)-(c : Mat N)‖ ≤ 1/4) :
    size ((u : Mat N)-(v : Mat N)) ≤ dist (coord (c : Mat N) (u : Mat N)) (coord (c : Mat N) (v : Mat N)) := by
  have h (a : unitary (Mat N)) :
      star (star (c : Mat N) * (a : Mat N)) * (star (c : Mat N) * (a : Mat N)) = 1 :=
    (star c * a).property.1
  have he := lower (h u) (h v) (small c u hu) (small c v hv)
  rw [← mul_sub,show star (c : Mat N) = ((star c : unitary (Mat N)) : Mat N) from rfl,
    RelativeUnitary.isometry] at he
  exact he

theorem radius [NeZero N] (c u : unitary (Mat N)) : ‖coord (c : Mat N) (u : Mat N)‖ ≤ 2 := by
  rw [← MatrixSize.single,coord,coord_field,MatrixSize.smul,Complex.norm_I,one_mul]
  refine (MatrixSize.sub _ _).trans ?_
  rw [MatrixSize.adjoint]
  have h := (le_op ((star c * u : unitary (Mat N)) : Mat N)).trans_eq
    (CStarRing.norm_coe_unitary _)
  exact (add_le_add h h).trans_eq (by norm_num)

theorem labels (N : ℕ) [NeZero N] {r : ℝ} (hr : 0 < r) (hs : r ≤ 1) :
    ∃ (I : Type) (_ : Fintype I) (f : unitary (Mat N) → I),
      (Fintype.card I : ℝ) ≤ (243/r)^(N^2) ∧
      ∀ u v, f u = f v → size ((u : Mat N) - (v : Mat N)) < 4*r := by
  classical
  obtain ⟨T,hT,hc,ht⟩ := coarse N
  have hb := (isCompact_closedBall (0 : Space 1 N) 2).totallyBounded
  obtain ⟨F,hF,he⟩ := exists_largest hb hr
  have hcard : (F.card : ℝ) ≤ (3/r)^(N^2) := by
    rw [he]
    refine (packing_upper hr (by norm_num : (0:ℝ) ≤ 2)
      (Set.Subset.rfl : closedBall (0 : Space 1 N) 2 ⊆ _)).trans ?_
    rw [MatrixTuple.finrank,one_mul]
    exact pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right (by linarith) hr.le) _
  choose a ha hd using ht
  let c (u) : unitary (Mat N) := ⟨a u,hT (ha u)⟩
  have hm (u : unitary (Mat N)) :
      coord (c u : Mat N) (u : Mat N) ∈ closedBall 0 2 := by
    rw [mem_closedBall,dist_zero_right]
    exact radius (c u) u
  choose b hmem hnear using fun u => covers hb hr hF he (hm u)
  refine ⟨↥T × ↥F,inferInstance,fun u => (⟨a u,ha u⟩,⟨b u,hmem u⟩),?_,?_⟩
  · rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,Nat.cast_mul]
    refine (mul_le_mul hc hcard (by positivity) (by positivity)).trans_eq ?_
    rw [← mul_pow,← mul_div_assoc]
    norm_num
  intro u v huv
  have h₁ : c u = c v := Subtype.ext (congrArg (fun z : ↥T × ↥F => z.1.val) huv)
  have h₂ : b u = b v := congrArg (fun z : ↥T × ↥F => z.2.val) huv
  have hv : ‖(v : Mat N)-(c u : Mat N)‖ ≤ 1/4 := by rw [h₁]; exact hd v
  refine (comparison (c u) u v (hd u) hv).trans_lt ?_
  have hh := hnear v
  rw [← h₁,← h₂] at hh
  exact (dist_triangle_right _ _ (b u)).trans_lt (by linarith [hnear u])

end
end Microstates.UnitaryCover
