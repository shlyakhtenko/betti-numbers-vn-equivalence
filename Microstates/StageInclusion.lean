import Microstates.StagePairs

namespace Microstates.StageInclusion
open StagePairs Equiv
noncomputable section
variable {n m k : ℕ}

def initial (h : n ≤ m) : Points n ≃ {p : Points m // p.1.val < n} where
  toFun p := ⟨(Fin.castLE h p.1,p.2),p.1.isLt⟩
  invFun p := (⟨p.val.1.val,p.property⟩,p.val.2)
  left_inv _ := rfl
  right_inv _ := rfl

def extend (h : n ≤ m) : Perm (Points n) →* Perm (Points m) :=
  Perm.extendDomainHom (initial h)

theorem injective (h : n ≤ m) : Function.Injective (extend h) :=
  Perm.extendDomainHom_injective (initial h)

theorem compatible (h : n ≤ m) (hk : k ≤ n) (x : Bits k) :
    extend h (flips n k x) = flips m k x := by
  apply Perm.ext
  intro p
  change (flips n k x).extendDomain (initial h) p = _
  by_cases e : p.1.val < n
  · rw [Perm.extendDomain_apply_subtype (flips n k x) (initial h) (b := p) e]
    rfl
  · rw [Perm.extendDomain_apply_not_subtype (flips n k x) (initial h) (b := p) e]
    have he : ¬p.1.val < k := fun hl => e (lt_of_lt_of_le hl hk)
    simp [flips,bit,he]

theorem map_D (h : n ≤ m) (hk : k ≤ n) : (D n k).map (extend h) = D m k := by
  ext y
  constructor
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨x,(compatible h hk x).symm⟩
  · rintro ⟨x,rfl⟩
    exact ⟨_,⟨x,rfl⟩,compatible h hk x⟩

theorem nested {l : ℕ} (h : k ≤ l) (hl : l ≤ n) : D n k ≤ D n l := by
  rw [generated (h.trans hl),generated hl,Subgroup.closure_le]
  rintro _ ⟨i,rfl⟩
  exact Subgroup.subset_closure ⟨Fin.castLE h i,rfl⟩

def iota (n : ℕ) : A n →* A (n+1) := extend (Nat.le_succ (n+3))

theorem iota_injective (n : ℕ) : Function.Injective (iota n) :=
  injective (Nat.le_succ (n+3))

theorem iota_D (h : k ≤ n+3) : (D (n+3) k).map (iota n) = D (n+1+3) k :=
  map_D (Nat.le_succ (n+3)) h

end
end Microstates.StageInclusion
