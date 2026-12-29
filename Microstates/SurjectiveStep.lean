import Microstates.StageGeneration
import Microstates.StageFinite
import Microstates.InjectiveStep

namespace Microstates.SurjectiveStep
open StageModel StagePairs StageInclusion StageBridge SemidirectProduct
noncomputable section
variable (n : ℕ)

def image (i : Fin 3 × Bool) : G (n+1) :=
  if i.2 then letter (subgroups (n+1)) (i.1,false)
  else inr (bridge n) * letter (subgroups (n+1)) (i.1,true)

theorem compatible (i : Fin 3 × Bool) (g : A n) (hg : g ∈ subgroups n i) :
    Commute (inr (iota n g)) (image n i) := by
  rcases i with ⟨j,_|_⟩
  · have h := (reflected n n (by omega) g).mp hg
    change Commute _ (inr (bridge n) * letter (subgroups (n+1)) (j,true))
    exact ((commutes n _ h).map inr).mul_right
      (relation _ _ (nested (by omega : n ≤ n+2) (by omega : n+2 ≤ n+4) h))
  · exact relation (subgroups (n+1)) (j,false)
      ((reflected n (n+1) (by omega) g).mp hg)

def step : G n →* G (n+1) :=
  liftStage (subgroups n) (inr.comp (iota n)) (image n) (compatible n)

theorem base (g : A n) : step n (inr g) = inr (iota n g) :=
  lift_base _ _ _ _ _

theorem generators (i : Fin 3 × Bool) : step n (letter (subgroups n) i) = image n i :=
  lift_letter _ _ _ _ _

theorem finite_part (g : A (n+1)) : inr g ∈ (step n).range := by
  let H := (step n).range
  have ha : (iota n).range ≤ H.comap inr := by
    rintro _ ⟨u,rfl⟩
    exact ⟨_,base n u⟩
  have hc (d : A (n+1)) (hd : d ∈ D (n+4) (n+2)) :
      bridge n * d * (bridge n)⁻¹ ∈ H.comap inr := by
    have h := hd
    rw [show D (n+4) (n+2) = (D (n+3) (n+2)).map (iota n) from
      (iota_D (by omega : n+2 ≤ n+3)).symm] at h
    obtain ⟨u,_,he⟩ := h
    have hm : inr d ∈ H := ha ⟨u,he⟩
    let z := letter (subgroups (n+1)) (0,true)
    have hcomm : Commute (inr d) z := relation _ _ hd
    have hz : inr (bridge n) * z ∈ H := ⟨_,generators n (0,false)⟩
    have hcon := H.mul_mem (H.mul_mem hz hm) (H.inv_mem hz)
    rw [mul_assoc (inr (bridge n)) z,← hcomm.eq,← mul_assoc,mul_inv_rev,
      ← mul_assoc,mul_inv_cancel_right] at hcon
    rw [Subgroup.mem_comap,map_mul,map_mul,map_inv]
    exact hcon
  have hfull := StageGeneration.conjugates n (H.comap inr) ha hc
  exact show g ∈ H.comap inr from hfull.symm ▸ Subgroup.mem_top g

theorem surjective : Function.Surjective (step n) := by
  apply MonoidHom.range_eq_top.mp
  apply StageFinite.generated _ _ (finite_part n)
  rintro ⟨i,_|_⟩
  · exact ⟨_,generators n (i,true)⟩
  · have h : inr (bridge n) * letter (subgroups (n+1)) (i,true) ∈ (step n).range :=
      ⟨_,generators n (i,false)⟩
    simpa only [inv_mul_cancel_left] using
      (step n).range.mul_mem ((step n).range.inv_mem (finite_part n (bridge n))) h

end
end Microstates.SurjectiveStep
