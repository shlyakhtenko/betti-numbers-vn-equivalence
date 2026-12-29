import Microstates.PairAmalgam
import Microstates.CommonAmalgam
import Mathlib.GroupTheory.FreeGroup.Reduce

namespace Microstates.StageDiagram
open Transvection StageModel StagePairs StageBase CommonStage SemidirectProduct PairAmalgam
open scoped Classical
noncomputable section
variable (n : ℕ)

theorem count {K I : Type} [Group K] [Finite K] [Finite I] (D : I → Subgroup K) :
    Countable (Stage D) := by
  refine Function.Injective.countable (f := fun x : Stage D => (x.left.toWord,x.right)) ?_
  intro x y h
  exact SemidirectProduct.ext (FreeGroup.toWord_injective (congrArg Prod.fst h))
    (congrArg Prod.snd h)

theorem joint : Countable JointStage.J := by
  letI := count JointStage.family
  exact JointStage.equiv.injective.countable

def a : Base n →* P n := inr.comp (inc n)
def b : Base n →* NextAmalgam.Side n :=
  (MonoidHom.id (Flips n)).prodMap inr
def c : Base n →* CommonAmalgam.Side n :=
  (MonoidHom.id (Flips n)).prodMap (JointStage.incl.comp inr)

theorem injA : Function.Injective (a n) :=
  inr_injective.comp (StageBase.injective n)

theorem injC : Function.Injective (c n) := by
  intro x y h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  exact Prod.ext h₁ (inr_injective (Monoid.Coprod.inl_injective h₂))

def nextDiagram : Diagram (Base n) (P n) (NextAmalgam.Side n) (G (n+1)) where
  a := a n
  b := b n
  p := NextAmalgam.left n
  q := NextAmalgam.right n
  agree := by
    rintro ⟨d,k⟩
    exact (NextAmalgam.left_base n _).trans (NextAmalgam.right_base n d k).symm
  glue := fun p q h => NextAmalgam.universal n p q (fun d k => h (d,k))

theorem commonDiagram (r : G n →* G (n+1))
    (ha : ∀ k : A n, r (inr k) = inr (StageInclusion.iota n k)) :
    ∃ m : Diagram (Base n) (P n) (CommonAmalgam.Side n) (common n),
      m.a = a n ∧ m.b = c n ∧ m.p = includeP n ∧ Function.Injective m.q ∧
      (∀ j, m.q (1,JointStage.incl (letter LocalWords.family j)) = includeOld n (kept n j)) ∧
      (∀ j, m.q (1,JointStage.noise j) = FreshStage.noise n r j) := by
  obtain ⟨f,hf,hb,hl,hn,hu⟩ := CommonAmalgam.substitution n r ha
  exact ⟨⟨a n,c n,includeP n,f,fun d => (hb d.1 d.2).symm,
    fun p q h => hu p q (fun d k => h (d,k))⟩,rfl,rfl,rfl,hf,hl,hn⟩

end
end Microstates.StageDiagram
