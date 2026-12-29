import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic

/-! # Triangular changes between generators and consecutive prefixes -/
namespace CStarAbsorption
variable {G H : Type*} [Group G] [Group H] {n : ℕ}

def finPrefixProduct (d : Fin (n + 1) → G) : Fin (n + 1) → G :=
  Fin.induction (d 0) (fun i prev => prev * d i.succ)

def finConsecutiveDifference (v : Fin (n + 1) → G) : Fin (n + 1) → G :=
  Fin.cases (v 0) (fun i => (v i.castSucc)⁻¹ * v i.succ)

theorem finPrefixProduct_zero (d : Fin (n + 1) → G) : finPrefixProduct d 0 = d 0 := rfl

theorem finPrefixProduct_succ (d : Fin (n + 1) → G) (i : Fin n) :
    finPrefixProduct d i.succ = finPrefixProduct d i.castSucc * d i.succ := by
  simp [finPrefixProduct]

theorem finConsecutiveDifference_zero (v : Fin (n + 1) → G) :
    finConsecutiveDifference v 0 = v 0 := rfl

theorem finConsecutiveDifference_succ (v : Fin (n + 1) → G) (i : Fin n) :
    finConsecutiveDifference v i.succ = (v i.castSucc)⁻¹ * v i.succ := rfl

theorem finPrefixProduct_difference (v : Fin (n + 1) → G) (i : Fin (n + 1)) :
    finPrefixProduct (finConsecutiveDifference v) i = v i := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    rw [finPrefixProduct_succ, ih, finConsecutiveDifference_succ]
    simp

theorem finConsecutiveDifference_prefix (d : Fin (n + 1) → G) (i : Fin (n + 1)) :
    finConsecutiveDifference (finPrefixProduct d) i = d i := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    rw [finConsecutiveDifference_succ, finPrefixProduct_succ]
    simp

theorem map_finPrefixProduct (f : G →* H) (d : Fin (n + 1) → G) (i : Fin (n + 1)) :
    f (finPrefixProduct d i) = finPrefixProduct (fun j => f (d j)) i := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih => rw [finPrefixProduct_succ, map_mul, ih, finPrefixProduct_succ]

theorem map_finConsecutiveDifference (f : G →* H) (v : Fin (n + 1) → G)
    (i : Fin (n + 1)) :
    f (finConsecutiveDifference v i) = finConsecutiveDifference (fun j => f (v j)) i := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih => simp only [finConsecutiveDifference_succ, map_mul, map_inv]

def prefixSubstitution (n : ℕ) : FreeGroup (Fin (n + 1)) →* FreeGroup (Fin (n + 1)) :=
  FreeGroup.lift (finPrefixProduct FreeGroup.of)

def differenceSubstitution (n : ℕ) : FreeGroup (Fin (n + 1)) →* FreeGroup (Fin (n + 1)) :=
  FreeGroup.lift (finConsecutiveDifference FreeGroup.of)

theorem difference_prefix_comp (n : ℕ) :
    (differenceSubstitution n).comp (prefixSubstitution n) = MonoidHom.id _ := by
  apply FreeGroup.ext_hom
  intro i
  simp only [MonoidHom.comp_apply, prefixSubstitution, differenceSubstitution,
    FreeGroup.lift_apply_of, map_finPrefixProduct, finPrefixProduct_difference,
    MonoidHom.id_apply]

theorem prefix_difference_comp (n : ℕ) :
    (prefixSubstitution n).comp (differenceSubstitution n) = MonoidHom.id _ := by
  apply FreeGroup.ext_hom
  intro i
  simp only [MonoidHom.comp_apply, prefixSubstitution, differenceSubstitution,
    FreeGroup.lift_apply_of, map_finConsecutiveDifference, finConsecutiveDifference_prefix,
    MonoidHom.id_apply]

theorem prefixSubstitution_injective (n : ℕ) : Function.Injective (prefixSubstitution n) := by
  apply Function.LeftInverse.injective (g := differenceSubstitution n)
  intro x
  exact DFunLike.congr_fun (difference_prefix_comp n) x

theorem differenceSubstitution_injective (n : ℕ) :
    Function.Injective (differenceSubstitution n) := by
  apply Function.LeftInverse.injective (g := prefixSubstitution n)
  intro x
  exact DFunLike.congr_fun (prefix_difference_comp n) x

theorem lift_finPrefixProduct (d : Fin (n + 1) → G) :
    FreeGroup.lift (finPrefixProduct d) = (FreeGroup.lift d).comp (prefixSubstitution n) := by
  apply FreeGroup.ext_hom
  intro i
  simp only [MonoidHom.comp_apply, prefixSubstitution, FreeGroup.lift_apply_of,
    map_finPrefixProduct]

theorem lift_finConsecutiveDifference (v : Fin (n + 1) → G) :
    FreeGroup.lift (finConsecutiveDifference v) =
      (FreeGroup.lift v).comp (differenceSubstitution n) := by
  apply FreeGroup.ext_hom
  intro i
  simp only [MonoidHom.comp_apply, differenceSubstitution, FreeGroup.lift_apply_of,
    map_finConsecutiveDifference]

theorem finPrefixProduct_lift_injective (d : Fin (n + 1) → G)
    (hd : Function.Injective (FreeGroup.lift d)) :
    Function.Injective (FreeGroup.lift (finPrefixProduct d)) := by
  rw [lift_finPrefixProduct]
  exact hd.comp (prefixSubstitution_injective n)

theorem finConsecutiveDifference_lift_injective_iff (v : Fin (n + 1) → G) :
    Function.Injective (FreeGroup.lift (finConsecutiveDifference v)) ↔
      Function.Injective (FreeGroup.lift v) := by
  constructor
  · intro h
    have he : finPrefixProduct (finConsecutiveDifference v) = v :=
      funext (finPrefixProduct_difference v)
    simpa only [he] using finPrefixProduct_lift_injective _ h
  · intro h
    rw [lift_finConsecutiveDifference]
    exact h.comp (differenceSubstitution_injective n)

end CStarAbsorption
