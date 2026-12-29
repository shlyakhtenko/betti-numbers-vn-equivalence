import Microstates.StageModel

/-! The two transpositions of (5.4) move one point from each of the next
two pairs to the new pair. Indices are zero based. -/
namespace Microstates.StageBridge
open StagePairs StageInclusion StageCosets Equiv
noncomputable section
variable (n : ℕ)

abbrev P := Points (n+4)
def first (b : ZMod 2) : P n := (⟨n,by omega⟩,b)
def second (b : ZMod 2) : P n := (⟨n+1,by omega⟩,b)
def last (b : ZMod 2) : P n := (⟨n+3,by omega⟩,b)

def bridge : A (n+1) :=
  swap (first n 1) (last n 0) * swap (second n 1) (last n 1)

theorem first_out : bridge n (first n 1) = last n 0 := by
  rw [bridge,Perm.mul_apply,swap_apply_of_ne_of_ne (a := second n 1) (b := last n 1),swap_apply_left]
  all_goals simp [first,second,last,Fin.ext_iff]

theorem second_out : bridge n (second n 1) = last n 1 := by
  rw [bridge,Perm.mul_apply,swap_apply_left,swap_apply_of_ne_of_ne]
  all_goals simp [first,last,Fin.ext_iff]

theorem last_fixed (g : A n) (b : ZMod 2) : iota n g (last n b) = last n b :=
  Perm.extendDomain_apply_not_subtype g (initial (Nat.le_succ (n+3))) (b := last n b)
    (by exact lt_irrefl _)

theorem proper : ¬ Function.Surjective (iota n) := by
  intro h
  obtain ⟨g,hg⟩ := h (bridge n)
  have e := first_out n
  rw [← hg,← last_fixed n g 0] at e
  have ne : first n 1 ≠ last n 0 := by simp [first,last]
  exact ne ((iota n g).injective e)

theorem commutes (g : A (n+1)) (hg : g ∈ D (n+4) n) : Commute g (bridge n) := by
  unfold bridge
  apply Commute.mul_right
  · unfold Commute SemiconjBy
    rw [mul_swap_eq_swap_mul,fixes g hg _ (le_refl n),fixes g hg (last n 0) (by simp [last])]
  · unfold Commute SemiconjBy
    rw [mul_swap_eq_swap_mul,fixes g hg (second n 1) (by simp [second]),
      fixes g hg (last n 1) (by simp [last])]

theorem trim {m k : ℕ} (hk : k < m) (g : Perm (Points m))
    (hg : g ∈ D m (k+1)) (he : g (⟨k,hk⟩,1) = (⟨k,hk⟩,1)) : g ∈ D m k := by
  obtain ⟨v,rfl⟩ := hg
  have hz : v.toAdd (Fin.last k) = 0 := by
    simpa [flips,bit,Fin.last] using he
  refine ⟨Multiplicative.ofAdd (fun i : Fin k => v.toAdd i.castSucc),?_⟩
  apply Perm.ext
  rintro ⟨i,b⟩
  by_cases e : i.val < k
  · simp [flips,bit,e,show i.val ≤ k by omega,Fin.castSucc]
  by_cases t : i.val = k
  · have hi : i = ⟨k,hk⟩ := Fin.ext t
    subst i
    simp [flips,bit,show v.toAdd ⟨k,by omega⟩ = 0 from hz]
  · simp [flips,bit,e,show ¬i.val ≤ k by omega]

theorem reflected (k : ℕ) (hk : k ≤ n+3) (g : A n) :
    g ∈ D (n+3) k ↔ iota n g ∈ D (n+4) k := by
  rw [show D (n+4) k = (D (n+3) k).map (iota n) from (iota_D hk).symm]
  exact (Subgroup.mem_map_iff_mem (iota_injective n)).symm

theorem cancel {U : Type*} [Group U] {x y : U} (h : Commute (x⁻¹ * y * x) x) :
    x⁻¹ * y * x = y := by
  have hc := h.eq
  rw [← mul_assoc x,mul_inv_cancel_left] at hc
  exact mul_right_cancel hc

theorem intersection (g : A n) :
    g ∈ D (n+3) n ↔ (bridge n)⁻¹ * iota n g * bridge n ∈ D (n+4) (n+2) := by
  rw [reflected n n (by omega)]
  constructor
  · intro hg
    rw [mul_assoc,(commutes n _ hg).eq,inv_mul_cancel_left]
    exact nested (by omega) (by omega) hg
  intro hg
  have h1 : ((bridge n)⁻¹ * iota n g * bridge n) (first n 1) = first n 1 := by
    rw [Perm.mul_apply,first_out,Perm.mul_apply,last_fixed,← first_out,← Perm.mul_apply,inv_mul_cancel,Perm.one_apply]
  have h2 : ((bridge n)⁻¹ * iota n g * bridge n) (second n 1) = second n 1 := by
    rw [Perm.mul_apply,second_out,Perm.mul_apply,last_fixed,← second_out,← Perm.mul_apply,inv_mul_cancel,Perm.one_apply]
  have he := trim (by omega : n < n+4) _ (trim (by omega : n+1 < n+4) _ hg h2) h1
  exact (cancel (commutes n _ he)) ▸ he

end
end Microstates.StageBridge
