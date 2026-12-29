import Microstates.CommonStage

namespace Microstates.FreshStage
open StageModel StagePairs StageInclusion SemidirectProduct Transvection CommonStage
noncomputable section
variable (n : ℕ) (r : G n →* G (n+1))
    (ha : ∀ k : A n, r (inr k) = inr (iota n k))

def noise (j : Fin 3) := includeOld n (old n j) * (includeNext n (r (old n j)))⁻¹

theorem next_base (k : A (n+1)) : includeNext n (inr k) = inr k := lift_base _ _ _ _ _

include ha in
theorem central (j : Fin 3) (k : A n) (hk : k ∈ D (n+3) n) :
    Commute (inr (iota n k)) (noise n r j) := by
  have h := relation (subgroups n) (j,false) (g := k) hk
  have a := h.map (includeOld n)
  have b := h.map ((includeNext n).comp r)
  rw [CommonStage.base,includeP,StageUnion.left_base] at a
  rw [MonoidHom.comp_apply,ha,next_base] at b
  exact a.mul_right b.inv_right

variable {L : Type*} [Group L] (q : G (n+1) →* L) (v : Fin 3 → L)
  (hv : ∀ j k, k ∈ D (n+3) n → Commute (q (inr (iota n k))) (v j))

include ha hv in
theorem universal :
    ∃! a : common n →* L, a.comp (includeNext n) = q ∧ ∀ j, a (noise n r j) = v j := by
  let f : Fin 3 ⊕ (Fin 3 × Bool) → L :=
    Sum.elim (fun j => q (kept (n+1) j))
      (fun i => if i.2 then q (old (n+1) i.1) else v i.1 * q (r (old n i.1)))
  have hf : ∀ i g, g ∈ allLetters n i → Commute ((q.comp inr) g) (f i) := by
    rintro (j|⟨j,_|_⟩) g hg
    · exact (relation (subgroups (n+1)) (j,true) (g := g) hg).map q
    · change g ∈ previous n (j,false) at hg
      rw [← mapped] at hg
      obtain ⟨k,hk,rfl⟩ := hg
      have c := (relation (subgroups n) (j,false) (g := k) hk).map (q.comp r)
      rw [MonoidHom.comp_apply,ha] at c
      exact (hv j k hk).mul_right c
    · exact (relation (subgroups (n+1)) (j,false) (g := g) hg).map q
  let a := liftStage (allLetters n) (q.comp inr) f hf
  have hq : a.comp (includeNext n) = q := by
    apply StageModel.unique
    · intro k
      rw [MonoidHom.comp_apply,next_base]; unfold a; rw [lift_base]; rfl
    · rintro ⟨j,b⟩
      rw [MonoidHom.comp_apply,includeNext,lift_letter]; unfold a; rw [lift_letter]
      cases b <;> rfl
  refine ⟨a,⟨hq,?_⟩,?_⟩
  · intro j
    rw [noise,map_mul,map_inv,← MonoidHom.comp_apply _ (includeNext n),hq,old,letters]; unfold a; rw [lift_letter]
    exact mul_inv_cancel_right _ _
  · rintro b ⟨hb,he⟩
    have hnext (x) : b (includeNext n x) = a (includeNext n x) :=
      DFunLike.congr_fun (hb.trans hq.symm) x
    apply StageModel.unique
    · intro k
      rw [← next_base]
      exact hnext _
    · rintro (j|⟨j,_|_⟩)
      · simpa only [kept,includeNext,lift_letter] using hnext (kept (n+1) j)
      · have e := he j
        rw [noise,map_mul,map_inv,← MonoidHom.comp_apply _ (includeNext n),hb,old,letters] at e
        unfold a; rw [lift_letter]
        exact (mul_inv_eq_iff_eq_mul.mp e)
      · simpa only [old,includeNext,lift_letter] using hnext (old (n+1) j)

end
end Microstates.FreshStage
