import Microstates.Cocycle
import Mathlib.Data.Fin.Tuple.Basic

namespace Microstates.PositiveRelators
open Cocycle
variable {m : ℕ} {G E : Type*} [Group G] [AddCommGroup E] [DistribMulAction G E]
    (q : FreeGroup (Fin m) →* G)

def doubled := FreeGroup.lift (Fin.append (fun i => q (FreeGroup.of i))
  (fun i => (q (FreeGroup.of i))⁻¹))

theorem first (i : Fin m) : doubled q (FreeGroup.of (Fin.castAdd m i)) = q (FreeGroup.of i) := by
  rw [doubled,FreeGroup.lift_apply_of,Fin.append_left]

theorem second (i : Fin m) : doubled q (FreeGroup.of (Fin.natAdd m i)) = (q (FreeGroup.of i))⁻¹ := by
  rw [doubled,FreeGroup.lift_apply_of,Fin.append_right]

theorem onto (hq : Function.Surjective q) : Function.Surjective (doubled q) := by
  let f := FreeGroup.lift (fun i : Fin m => FreeGroup.of (Fin.castAdd m i))
  have h : (doubled q).comp f = q := by
    apply FreeGroup.ext_hom
    intro i
    simp only [MonoidHom.comp_apply,f,FreeGroup.lift_apply_of,first]
  rw [← h] at hq
  exact Function.Surjective.of_comp hq

def word (w : List (Fin (m+m))) := (w.map FreeGroup.of).prod

def inverse (x : Fin (m+m) → E) : Prop :=
  ∀ i, x (Fin.natAdd m i) = -((q (FreeGroup.of i))⁻¹ • x (Fin.castAdd m i))

theorem replace (E : Type*) [AddCommGroup E] [DistribMulAction G E] (w : FreeGroup (Fin m)) :
    ∃ l : List (Fin (m+m)), doubled q (word l) = q w ∧
      ∀ x : Fin (m+m) → E, inverse q x →
        fox (doubled q) x (word l) = fox q (fun i => x (Fin.castAdd m i)) w := by
  induction w using FreeGroup.induction_on with
  | C1 => exact ⟨[],by simp [word],fun _ _ => by simp [word,fox_one]⟩
  | of i => exact ⟨[Fin.castAdd m i],by simp [word,first],fun _ _ => by simp [word]⟩
  | inv_of i _ =>
    refine ⟨[Fin.natAdd m i],by simp only [word,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,second,map_inv],fun x hx => ?_⟩
    simp only [word,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
      fox_inv,map_inv,fox_of]
    exact hx i
  | mul a b ha hb =>
    obtain ⟨l,hl,h⟩ := ha
    obtain ⟨k,hk,e⟩ := hb
    have eq : word (l ++ k) = word l * word k := by simp [word]
    refine ⟨l ++ k,by rw [eq,map_mul,hl,hk,map_mul],fun x hx => ?_⟩
    rw [eq,fox_mul,fox_mul,h x hx,e x hx,hl]

def pair (i : Fin m) := [Fin.natAdd m i,Fin.castAdd m i]

theorem pair_word (i : Fin m) : doubled q (word (pair i)) = 1 := by
  simp only [word,pair,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    map_mul,first,second,inv_mul_cancel]

theorem pair_fox (x : Fin (m+m) → E) (i : Fin m) :
    fox (doubled q) x (word (pair i)) = 0 ↔
    x (Fin.natAdd m i) = -((q (FreeGroup.of i))⁻¹ • x (Fin.castAdd m i)) := by
  simp only [word,pair,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    fox_mul,fox_of,second,eq_neg_iff_add_eq_zero]

end Microstates.PositiveRelators
