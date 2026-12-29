import Microstates.WickExpansion

namespace Microstates.FieldWick
open FreeConjugation WickChain WickExpansion
noncomputable section
variable {I A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    {τ : A →ₗ[ℂ] ℂ} {D : Option I → StarSubalgebra ℂ A} {S : I → A}
    (h1 : τ 1 = 1) (hf : Free τ D) (hs : ∀ j, S j ∈ D (some j))
    (hw : ∀ j, Standard τ (S j))
    (t : Finset I) (a : I → ℂ)

def field (S : I → A) := ∑ i ∈ t, a i • S i

theorem sum_pair {j : I} (s : Finset I) (x y : I → A)
    (h : ∀ i ∈ s, Pair τ D j (S j) (x i) (y i)) :
    Pair τ D j (S j) (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Pair.smul (τ := τ) (D := D) (j := j) (s := S j) 0 .vac)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact .add (h i (Finset.mem_insert_self _ _)) (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

include h1 hf hs hw in
theorem step {j : I} (hj : j ∈ t) {x y : A} (h : Pair τ D j (S j) x y) :
    Pair τ D j (S j) (field t a S * x)
      (field t a S * y + a j • τ x • (1 : A)) := by
  classical
  have p (i : I) (_ : i ∈ t) : Pair τ D j (S j) (a i • S i * x)
      (a i • S i * y + if i = j then a i • τ x • (1 : A) else 0) := by
    rw [smul_mul_assoc,smul_mul_assoc]
    split_ifs with e
    · subst i
      rw [← smul_add]
      exact .smul _ (special h1 hf (hs _) (hw _) h)
    rw [add_zero]
    exact .smul _ (other h1 (by simpa using e) (hs i) h)
  simpa only [field,Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_ite_eq',if_pos hj]
    using sum_pair t _ _ p

include h1 hf hs hw in
theorem first (j : I) (hj : j ∈ t) :
    Pair τ D j (S j) (field t a S) (a j • (1 : A)) := by
  simpa [h1] using step h1 hf hs hw t a hj .vac

include h1 hf hs hw in
theorem standard (hn : ∑ i ∈ t, a i ^ 2 = 1) : Standard τ (field t a S) := by
  let X := field t a S
  have aux (n : ℕ) : τ (wick X (n+1)) = 0 ∧
      ∀ j ∈ t, Pair τ D j (S j) (wick X (n+1)) (a j • wick X n) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have hp (j : I) (hj : j ∈ t) :
          Pair τ D j (S j) (wick X (n+1)) (a j • wick X n) := by
        cases n with
        | zero => exact first h1 hf hs hw t a j hj
        | succ n =>
          have h := step h1 hf hs hw t a hj ((ih n (by omega)).2 j hj)
          rw [(ih n (by omega)).1,zero_smul,smul_zero,add_zero,mul_smul_comm] at h
          cases n with
          | zero =>
            simpa [X,wick,sub_eq_add_neg] using Pair.add h (Pair.smul (-1) .vac)
          | succ n =>
            have p := Pair.add h (Pair.smul (-1) ((ih n (by omega)).2 j hj))
            simpa only [neg_one_smul,← sub_eq_add_neg,← smul_sub,wick] using p
      refine ⟨?_,hp⟩
      cases n with
      | zero =>
        change τ (∑ i ∈ t, a i • S i) = 0
        simp [map_sum,centered (hw _)]
      | succ n =>
        rw [wick,map_sub,sub_eq_zero]
        have e (i : I) (hi : i ∈ t) :
            τ (a i • S i * wick X (n+1)) = a i ^ 2 • τ (wick X n) := by
          rw [smul_mul_assoc,map_smul,WickExpansion.trace hf (hs i) (hw i)
            ((ih n (by omega)).2 i hi),map_smul,smul_smul,sq]
        change τ ((∑ i ∈ t, a i • S i) * wick X (n+1)) = _
        rw [Finset.sum_mul,map_sum,Finset.sum_congr rfl e,← Finset.sum_smul,hn,one_smul]
  exact fun n => (aux n).1

end
end Microstates.FieldWick
