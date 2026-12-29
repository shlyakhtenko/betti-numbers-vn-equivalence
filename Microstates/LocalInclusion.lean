import Microstates.LocalTriple
import Microstates.Transvection
import Mathlib.GroupTheory.Subgroup.Centralizer

namespace Microstates.LocalInclusion
open StageModel StagePairs StageInclusion Transvection LocalTriple SemidirectProduct
noncomputable section
variable (n : ℕ)

def small (_ : Fin 3) := D (n+3) (n+1)

def embed : Stage (small n) →* G n :=
  liftStage (small n) inr (kept n) (fun j _ hd => relation _ (j,true) hd)

def retract : G n →* Stage (small n) :=
  liftStage (subgroups n) inr (fun i => if i.2 then letter (small n) i.1 else 1)
    (by
      rintro ⟨j,_|_⟩ d hd
      · exact Commute.one_right _
      · exact relation _ j hd)

theorem embedding : Function.Injective (embed n) := by
  have h : (retract n).comp (embed n) = MonoidHom.id _ := by
    apply StageModel.unique
    · intro d
      rw [MonoidHom.comp_apply,embed,lift_base,retract,lift_base]; rfl
    · intro j
      rw [MonoidHom.comp_apply,embed,lift_letter,kept,retract,lift_letter]; rfl
  exact Function.LeftInverse.injective (g := retract n) (fun x => DFunLike.congr_fun h x)

theorem compatible (j : Fin 3) (g : LocalWords.K) :
    g ∈ LocalWords.family j ↔ ((1:A n)⁻¹ * includeK n g * 1) ∈ small n j := by
  rw [inv_one,one_mul,mul_one]
  exact (subgroup n g).symm

def localMap : LocalWords.G →* G n :=
  (embed n).comp (CosetEmbedding.hom LocalWords.family (small n) (includeK n)
    (fun _ => 1) (compatible n))

theorem injective : Function.Injective (localMap n) :=
  (embedding n).comp (CosetEmbedding.injective _ _ _ _ _ (LocalTriple.injective n))

theorem base (k : LocalWords.K) : localMap n (inr k) = inr (includeK n k) := by
  rw [localMap,MonoidHom.comp_apply,CosetEmbedding.hom,SemidirectProduct.map_inr,
    embed,lift_base]

theorem generator (j : Fin 3) :
    localMap n (letter LocalWords.family j) = kept n j := by
  rw [localMap,MonoidHom.comp_apply,CosetEmbedding.generator,map_one,one_mul,
    inv_one,mul_one,embed,lift_letter]

theorem fixed (g : LocalWords.G) : localMap n g ∈ fixedPart n := by
  have e : (fixedPart n).comap (localMap n) = ⊤ := by
    apply StageFinite.generated
    · intro k
      rw [Subgroup.mem_comap,base]
      exact Subgroup.subset_closure (Or.inl ⟨_,rfl⟩)
    · intro j
      rw [Subgroup.mem_comap,generator]
      exact Subgroup.subset_closure (Or.inr ⟨_,rfl⟩)
  exact show g ∈ (fixedPart n).comap (localMap n) from e.symm ▸ Subgroup.mem_top g

theorem central (g : LocalWords.G) (d : A n) (hd : d ∈ D (n+3) n) :
    Commute (inr d) (localMap n g) := by
  let C := Subgroup.centralizer ({inr d} : Set (G n))
  have e : C.comap (localMap n) = ⊤ := by
    apply StageFinite.generated
    · intro k
      rw [Subgroup.mem_comap,base,Subgroup.mem_centralizer_singleton_iff]
      exact ((centralizes n k d hd).map (inr : A n →* G n)).eq
    · intro j
      rw [Subgroup.mem_comap,generator,Subgroup.mem_centralizer_singleton_iff]
      exact (relation (subgroups n) (j,true)
        (nested (by omega : n ≤ n+1) (by omega : n+1 ≤ n+3) hd)).symm.eq
  have hh : localMap n g ∈ C := show g ∈ C.comap (localMap n) from e.symm ▸ Subgroup.mem_top g
  exact (Subgroup.mem_centralizer_singleton_iff.mp hh).symm

theorem words (w : Fin 3 → LocalWords.G) :
    admissible n (fun i => localMap n (w i)) :=
  fun j => ⟨fixed n (w j),central n (w j)⟩

end
end Microstates.LocalInclusion
