import Microstates.Examples

namespace Microstates.LimitLift
open Filter LimitModels
variable {G : ℕ → Type} [∀ n, Group (G n)]
  (ρ : ∀ i j, i ≤ j → G i →* G j) [DirectedSystem G (ρ · · ·)]

theorem killed {x : G 0} (h : stage ρ 0 x = 1) :
    ∀ᶠ n in atTop, ρ 0 n (Nat.zero_le _) x = 1 := by
  have e : stage ρ 0 x = stage ρ 0 1 := by rw [map_one,h]
  obtain ⟨k,hk,_,he⟩ := Quotient.exact e
  change 0 ≤ k at hk
  change ρ 0 k hk x = ρ 0 k hk 1 at he
  rw [map_one] at he
  filter_upwards [eventually_ge_atTop k] with n hn
  rw [← DirectedSystem.map_map' ρ hk hn,he,map_one]

theorem retract (onto : Function.Surjective (stage ρ 0))
    (pres : Examples.Presented (DirectLimit G ρ)) :
    ∃ n, ∃ f : DirectLimit G ρ →* G n, Function.LeftInverse (stage ρ n) f := by
  classical
  obtain ⟨m,q,R,sur,fin,ker⟩ := pres
  choose y hy using fun i : Fin m => onto (q (FreeGroup.of i))
  let u := FreeGroup.lift y
  have eq : (stage ρ 0).comp u = q := by
    apply FreeGroup.ext_hom
    intro i
    rw [MonoidHom.comp_apply,show u (FreeGroup.of i) = y i from FreeGroup.lift_apply_of]
    exact hy i
  have ev : ∀ᶠ n in atTop, ∀ w ∈ R, ρ 0 n (Nat.zero_le _) (u w) = 1 := by
    refine fin.eventually_all.mpr fun w hw => killed ρ ?_
    have a : w ∈ q.ker := ker.symm ▸ Subgroup.subset_normalClosure hw
    exact (DFunLike.congr_fun eq w).trans ((q.mem_ker).mp a)
  obtain ⟨n,hn⟩ := ev.exists
  let v := (ρ 0 n (Nat.zero_le _)).comp u
  have sub : q.ker ≤ v.ker := by
    rw [ker]
    apply Subgroup.normalClosure_le_normal
    exact fun w hw => hn w hw
  obtain ⟨g,hg⟩ := sur.hasRightInverse
  refine ⟨n,q.liftOfRightInverseAux g hg v sub,?_⟩
  intro x
  change stage ρ n (ρ 0 n (Nat.zero_le _) (u (g x))) = x
  exact (DirectLimit.eq_of_le (f := ρ) ⟨0,u (g x)⟩ n (Nat.zero_le _)).symm.trans
    ((DFunLike.congr_fun eq (g x)).trans (hg x))

end Microstates.LimitLift
