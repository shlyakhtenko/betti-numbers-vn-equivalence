import Microstates.FreeShuffle
import Microstates.PairAmalgam
import Mathlib.GroupTheory.Coprod.Basic

namespace Microstates.ShuffleDiagram
open Monoid.Coprod PairAmalgam Filter
noncomputable section
abbrev T (B : Type) [Group B] := Monoid.Coprod B (FreeGroup ℕ)
variable {B : Type} [Group B] (l : ℕ)

def slot (i : ℕ → ℕ ⊕ ℕ) : ℕ → ℕ := (FreeShuffle.shuffle l).symm ∘ i
def side (i : ℕ → ℕ ⊕ ℕ) : T B →* T B :=
  Monoid.Coprod.map (MonoidHom.id _) (FreeGroup.map (slot l i))

theorem old (x : T B) : ∀ᶠ n in atTop, side n Sum.inl x = x := by
  induction x using induction_on with
  | inl b => exact Eventually.of_forall fun _ => rfl
  | inr w =>
    have h : ∀ᶠ n in atTop, FreeGroup.map (slot n Sum.inl) w = w := by
      induction w using FreeGroup.induction_on with
      | C1 => simp
      | of i =>
        filter_upwards [eventually_gt_atTop i] with n hn
        simp [FreeGroup.map.of,slot,← FreeShuffle.initial hn]
      | inv_of i =>
        filter_upwards [eventually_gt_atTop i] with n hn
        simp [FreeGroup.map.of,slot,← FreeShuffle.initial hn]
      | mul a b ha hb =>
        filter_upwards [ha,hb] with n e f
        rw [map_mul,e,f]
    filter_upwards [h] with n hn
    rw [side,map_apply_inr,hn]
  | mul x y hx hy =>
    filter_upwards [hx,hy] with n e f
    rw [map_mul,e,f]

variable {L : Type} [Group L]

def letter (i : ℕ) : T B := inr (FreeGroup.of i)

theorem unique (u v : T B →* L) (ha : ∀ b : B, u (inl b) = v (inl b))
    (hx : ∀ i, u (letter i) = v (letter i)) : u = v :=
  hom_ext (MonoidHom.ext ha) (FreeGroup.ext_hom _ _ hx)

theorem image (i : ℕ → ℕ ⊕ ℕ) (j : ℕ) :
    side l i (letter j : T B) = letter (slot l i j) := by
  rw [letter,side,map_apply_inr,FreeGroup.map.of]; rfl

def diagram (B : Type) [Group B] : Diagram B (T B) (T B) (T B) where
  a := inl
  b := inl
  p := side l Sum.inr
  q := side l Sum.inl
  agree _ := rfl
  glue := by
    intro L _ u v h
    let f := Sum.elim (fun i => v (letter i)) (fun i => u (letter i))
    let r := lift (u.comp inl) (FreeGroup.lift (f ∘ FreeShuffle.shuffle l))
    have onLetter (i) : r (letter i) = f (FreeShuffle.shuffle l i) := by
      unfold r
      rw [letter,lift_apply_inr,FreeGroup.lift_apply_of]; rfl
    refine ⟨r,⟨unique _ _ (fun _ => rfl) ?_,unique _ _ h ?_⟩,?_⟩
    · intro i
      rw [MonoidHom.comp_apply,image,onLetter,slot,Function.comp_apply,Equiv.apply_symm_apply]
      rfl
    · intro i
      rw [MonoidHom.comp_apply,image,onLetter,slot,Function.comp_apply,Equiv.apply_symm_apply]
      rfl
    · rintro t ⟨ht,hs⟩
      apply unique
      · exact fun b => DFunLike.congr_fun ht (inl b)
      · intro i
        rw [onLetter]
        obtain ⟨j,rfl⟩ := (FreeShuffle.shuffle l).symm.surjective i
        rw [Equiv.apply_symm_apply]
        cases j with
        | inl k =>
          have e := DFunLike.congr_fun hs (letter k)
          rw [MonoidHom.comp_apply,image] at e
          exact e
        | inr k =>
          have e := DFunLike.congr_fun ht (letter k)
          rw [MonoidHom.comp_apply,image] at e
          exact e

end
end Microstates.ShuffleDiagram
