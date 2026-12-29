import Microstates.FreeICC

namespace Microstates.StageICC
open SemidirectProduct StageModel StagePairs FreeICC
noncomputable section
variable {I K : Type*} [Group K] (D : I → Subgroup K)

theorem coordinates {x : Stage D} (h : (conjugates x).Finite) (i : Labels D) :
    ∃ n : ℤ, n ≠ 0 ∧
      x.left * FreeGroup.of (move D x.right i) ^ n = FreeGroup.of i ^ n * x.left := by
  obtain ⟨n,hn,e⟩ := power h (inl (FreeGroup.of i))
  refine ⟨n,hn,?_⟩
  rw [← map_zpow] at e
  have he := congrArg SemidirectProduct.left e
  rw [mul_left,mul_left,left_inl,right_inl,map_one,MulAut.one_apply,map_zpow] at he
  have m : action D x.right (FreeGroup.of i) = FreeGroup.of (move D x.right i) := by
    change FreeGroup.map (move D x.right) (FreeGroup.of i) = _
    rw [FreeGroup.map.of]
  rwa [m] at he

theorem icc [Nontrivial (Labels D)] (faithful : ∀ k, (∀ i, move D k i = i) → k = 1)
    (x : Stage D) (hx : x ≠ 1) : (conjugates x).Infinite := by
  intro h
  have fix (i : Labels D) : move D x.right i = i := by
    obtain ⟨_,hn,he⟩ := coordinates D h i
    exact separated hn x.left he
  have hl : x.left = 1 := by
    apply FreeICC.trivial
    intro i
    simpa only [fix] using coordinates D h i
  apply hx
  rw [← inl_left_mul_inr_right x,hl,faithful x.right fix,map_one,map_one,one_mul]

theorem stages (n : ℕ) (x : G n) (hx : x ≠ 1) : (conjugates x).Infinite := by
  let j : Fin 3 × Bool := (0,false)
  haveI : Nontrivial (Labels (subgroups n)) :=
    ⟨⟨⟨j,↑(1 : A n)⟩,⟨(1,false),↑(1 : A n)⟩,fun he =>
      (by decide : (0 : Fin 3) ≠ 1) (congrArg (fun t => t.1.1) he)⟩⟩
  apply icc (subgroups n) _ x hx
  intro k hk
  letI := StageCosets.stage n
  apply FaithfulSMul.eq_of_smul_eq_smul (α := A n ⧸ StagePairs.D (n+3) n)
  intro z
  rw [one_smul]
  have he := hk ⟨j,z⟩
  exact (Sigma.mk.inj he).2 |> eq_of_heq

end
end Microstates.StageICC
