import Microstates.CommonStage
import Microstates.LocalTriple

namespace Microstates.StageBase
open StagePairs StageInclusion LocalTriple LocalWords StageCosets StageGeneration
noncomputable section
variable (n : ℕ)

abbrev Flips := D (n+3) n
abbrev Base := Flips n × K

def combine : Base n →* A n where
  toFun x := x.1.val * includeK n x.2
  map_one' := by simp
  map_mul' x y := by
    change x.1.val * y.1.val * includeK n (x.2 * y.2) = _ * _ * (_ * _)
    rw [map_mul,mul_assoc,← mul_assoc y.1.val,(centralizes n x.2 _ y.1.property).symm.eq]
    simp only [mul_assoc]

theorem faithful : Function.Injective (combine n) := by
  apply (injective_iff_map_eq_one _).mpr
  rintro ⟨d,k⟩ h
  change d.val * includeK n k = 1 at h
  have hk : k = 1 := by
    apply Equiv.Perm.ext
    intro i
    apply distinct n
    rw [← acts]
    have e := DFunLike.congr_fun h (point n i)
    rw [Equiv.Perm.mul_apply,acts,fixes _ d.property (point n (k i)) (by unfold point; split <;> simp)] at e
    rwa [acts]
  subst k
  rw [map_one,mul_one] at h
  exact Prod.ext (Subtype.ext h) rfl

def inc := (iota n).comp (combine n)

theorem injective : Function.Injective (inc n) := (iota_injective n).comp (faithful n)

def stab : Subgroup (Base n) := H.comap (MonoidHom.snd _ _)

theorem image : (stab n).map (combine n) = D (n+3) (n+1) := by
  apply le_antisymm
  · rintro _ ⟨⟨d,k⟩,hk,rfl⟩
    exact Subgroup.mul_mem _ (nested (Nat.le_succ n) (by omega : n+1 ≤ n+3) d.property)
      ((subgroup n k).mpr hk)
  · rw [generated (by omega : n+1 ≤ n+3),Subgroup.closure_le]
    rintro _ ⟨i,rfl⟩
    by_cases hi : i.val < n
    · have hd : transposition (Fin.castLE (by omega : n+1 ≤ n+3) i) ∈ Flips n :=
        ⟨_,single (by omega : n ≤ n+3) ⟨i.val,hi⟩⟩
      refine ⟨(⟨_,hd⟩,1),H.one_mem,?_⟩
      simp [combine]
    · have he : i = Fin.last n := Fin.ext (by simp; omega)
      subst i
      refine ⟨(1,σ),show σ ∈ H from (by change σ 0 = 0; decide),?_⟩
      classical
      have eq : includeK n σ = Equiv.swap (point n 1) (point n 2) :=
        swap_extend (triple n).toEquivRange 1 2
      change 1 * includeK n σ = _
      rw [one_mul,eq]
      rfl

theorem mapped : (stab n).map (inc n) = D (n+4) (n+1) := by
  rw [inc,← Subgroup.map_map,image]
  exact iota_D (by omega)

end
end Microstates.StageBase
