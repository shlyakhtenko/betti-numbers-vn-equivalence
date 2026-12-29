import Microstates.StageBase
import Microstates.StageProduct
import Microstates.LocalInclusion

namespace Microstates.NextAmalgam
open StageModel StagePairs StageBase CommonStage Transvection SemidirectProduct
noncomputable section
variable (n : ℕ)

def young (_ : Fin 3) := D (n+4) (n+1)
abbrev together := StageUnion.both (fresh n) (young n)
abbrev localFamily := StageProduct.family (Flips n) LocalWords.family

def merge : Stage (together n) →* G (n+1) :=
  liftStage (together n) inr (Sum.elim (kept (n+1)) (old (n+1))) (by
    rintro (j|j) d hd
    · exact relation (subgroups (n+1)) (j,true) hd
    · exact relation (subgroups (n+1)) (j,false) hd)

def separate : G (n+1) →* Stage (together n) :=
  liftStage (subgroups (n+1)) inr
    (fun i => letter (together n) (if i.2 then .inl i.1 else .inr i.1)) (by
      rintro ⟨j,_|_⟩ d hd
      · exact relation (together n) (.inr j) hd
      · exact relation (together n) (.inl j) hd)

theorem undo : (separate n).comp (merge n) = MonoidHom.id _ := by
  apply StageModel.unique
  · intro k
    rw [MonoidHom.comp_apply,merge,lift_base,separate,lift_base]; rfl
  · rintro (j|j) <;> simp only [MonoidHom.comp_apply,merge,lift_letter,
      Sum.elim_inl,Sum.elim_inr,kept,old,separate] <;> rfl

theorem redo : (merge n).comp (separate n) = MonoidHom.id _ := by
  apply StageModel.unique
  · intro k
    rw [MonoidHom.comp_apply,separate,lift_base,merge,lift_base]; rfl
  · rintro ⟨j,b⟩
    rw [MonoidHom.comp_apply,separate,lift_letter,merge,lift_letter]
    cases b <;> rfl

theorem bijective : Function.Bijective (merge n) :=
  ⟨Function.LeftInverse.injective (g := separate n) (fun x => DFunLike.congr_fun (undo n) x),
   Function.RightInverse.surjective (g := separate n) (fun x => DFunLike.congr_fun (redo n) x)⟩

def left : P n →* G (n+1) :=
  (merge n).comp (StageUnion.left (fresh n) (young n))

def aux := StagePushout.includeRight (fresh n) (localFamily n) (young n) (inc n)
  (StageBase.injective n) (fun _ => StageBase.mapped n)

abbrev Side := Flips n × LocalWords.G
abbrev join := StageProduct.join (Flips n) LocalWords.family

def right : Side n →* G (n+1) := ((merge n).comp (aux n)).comp (join n)

theorem embeddings : Function.Injective (left n) ∧ Function.Injective (right n) :=
  ⟨(bijective n).1.comp (StageUnion.left_injective _ _),
    ((bijective n).1.comp (show Function.Injective (aux n) from
      StagePushout.injective _ _ _ _ _ _)).comp (StageProduct.bijective _ _).1⟩

theorem left_base (k : A (n+1)) : left n (inr k) = inr k := by
  rw [left,MonoidHom.comp_apply,StageUnion.left_base,merge,lift_base]

theorem left_letter (j : Fin 3) : left n (letter (fresh n) j) = kept (n+1) j := by
  rw [left,MonoidHom.comp_apply,StageUnion.left_letter,merge,lift_letter]; rfl

theorem right_base (d : Flips n) (k : LocalWords.K) :
    right n (d,inr k) = inr (inc n (d,k)) := by
  rw [right,MonoidHom.comp_apply,join,StageProduct.base,MonoidHom.comp_apply,aux,
    StagePushout.agrees,StageUnion.left_base,merge,lift_base]

theorem right_letter (j : Fin 3) :
    right n (1,letter LocalWords.family j) = old (n+1) j := by
  rw [right,MonoidHom.comp_apply,join,StageProduct.generator,MonoidHom.comp_apply,aux,
    StagePushout.includeRight,MonoidHom.comp_apply,StagePushout.generator,
    StageUnion.right_letter,merge,lift_letter]; rfl

theorem universal {L : Type*} [Group L] (p : P n →* L) (q : Side n →* L)
    (hc : ∀ d k, p (inr (inc n (d,k))) = q (d,inr k)) :
    ∃! a : G (n+1) →* L, a.comp (left n) = p ∧ a.comp (right n) = q := by
  let e := StageProduct.equiv (Flips n) LocalWords.family
  let b := q.comp e.symm.toMonoidHom
  have eq (x : Side n) : b (join n x) = q x := congrArg q (e.symm_apply_apply x)
  have hb : ∀ x : Base n, p (inr (inc n x)) = b (inr x) := by
    rintro ⟨d,k⟩
    rw [hc,← eq (d,inr k),join,StageProduct.base]
  obtain ⟨a,⟨ha,hb'⟩,hu⟩ := StagePushout.universal (fresh n) (localFamily n) (young n)
    (inc n) (StageBase.injective n) (fun _ => StageBase.mapped n) p b hb
  have cancel (x) : separate n (merge n x) = x := DFunLike.congr_fun (undo n) x
  refine ⟨a.comp (separate n),⟨?_,?_⟩,?_⟩
  · apply MonoidHom.ext
    intro x
    rw [left,MonoidHom.comp_apply,MonoidHom.comp_apply,MonoidHom.comp_apply,cancel]
    exact DFunLike.congr_fun ha x
  · apply MonoidHom.ext
    intro x
    simp only [right,MonoidHom.comp_apply,cancel]
    exact (DFunLike.congr_fun hb' (join n x)).trans (eq x)
  · rintro u ⟨hp,hq⟩
    have h : u.comp (merge n) = a := by
      apply hu
      refine ⟨hp,?_⟩
      apply MonoidHom.ext
      intro y
      obtain ⟨x,rfl⟩ := (StageProduct.bijective (Flips n) LocalWords.family).2 y
      exact (DFunLike.congr_fun hq x).trans (eq x).symm
    apply MonoidHom.ext
    intro x
    obtain ⟨y,rfl⟩ := (bijective n).2 x
    rw [MonoidHom.comp_apply,cancel]
    exact DFunLike.congr_fun h y

end
end Microstates.NextAmalgam
