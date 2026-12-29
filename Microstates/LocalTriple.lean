import Microstates.StageGeneration
import Microstates.LocalWords

namespace Microstates.LocalTriple
open StagePairs StageCosets StageGeneration LocalWords Equiv
noncomputable section
variable (n : ℕ)

def point (i : Fin 3) : Points (n+3) :=
  if i = 0 then (⟨n+2,by omega⟩,0)
  else (⟨n,by omega⟩,if i = 1 then 0 else 1)

theorem distinct : Function.Injective (point n) := by
  intro i j he
  fin_cases i <;> fin_cases j <;> simp [point,Fin.ext_iff] at he ⊢

def triple : Fin 3 ↪ Points (n+3) := ⟨point n,distinct n⟩

open scoped Classical in
def includeK : K →* A n :=
  Perm.extendDomainHom (triple n).toEquivRange

theorem injective : Function.Injective (includeK n) := by
  classical
  exact Perm.extendDomainHom_injective _

theorem acts (k : K) (i : Fin 3) : includeK n k (point n i) = point n (k i) := by
  classical
  exact Perm.extendDomain_apply_image k (triple n).toEquivRange i

theorem outside (k : K) (p : Points (n+3)) (h : p.1.val < n) :
    includeK n k p = p := by
  classical
  have he : p ∉ Set.range (triple n) := by
    rintro ⟨i,rfl⟩
    change (point n i).1.val < n at h
    unfold point at h
    split at h <;> simp at h
  exact Perm.extendDomain_apply_not_subtype k (triple n).toEquivRange he

theorem centralizes (k : K) (g : A n) (hg : g ∈ D (n+3) n) :
    Commute (includeK n k) g := by
  obtain ⟨v,rfl⟩ := hg
  apply Perm.ext
  intro p
  rw [Perm.mul_apply,Perm.mul_apply]
  by_cases h : p.1.val < n
  · rw [outside n k p h, outside n k (flips (n+3) n v p) h]
  have e : n ≤ (includeK n k p).1.val := by
    by_contra! hu
    have eq := (includeK n k).injective (outside n k _ hu)
    exact h (eq ▸ hu)
  rw [fixes _ (show flips (n+3) n v ∈ D (n+3) n from ⟨v,rfl⟩) p (le_of_not_gt h),
    fixes _ (show flips (n+3) n v ∈ D (n+3) n from ⟨v,rfl⟩) _ e]

theorem subgroup (k : K) : includeK n k ∈ D (n+3) (n+1) ↔ k ∈ H := by
  constructor
  · intro hk
    change k 0 = 0
    apply distinct n
    rw [← acts]
    exact fixes _ hk _ (by simp [point])
  intro hk
  rcases stabilizer k hk with rfl | rfl
  · rw [map_one]; exact one_mem _
  classical
  have eq : includeK n σ = swap (point n 1) (point n 2) :=
    swap_extend (triple n).toEquivRange 1 2
  rw [eq]
  exact ⟨_,single (by omega : n+1 ≤ n+3) (Fin.last n)⟩

end
end Microstates.LocalTriple
