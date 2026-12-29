import Mathlib.GroupTheory.Complement
import Mathlib.Logic.Denumerable
import Mathlib.GroupTheory.Perm.Basic

/-! A permutation action detecting reduced amalgamated words.
One countable set of labels suffices for both factors. -/
namespace Microstates.PingLabels
open scoped Classical
noncomputable section

abbrev Label := Option Bool × ℕ
abbrev Other (i : Bool) := {x : Label // x.1 ≠ some i}

variable (i : Bool) {T : Type} (o : T)

theorem infinite_other : Infinite (Other i) :=
  Infinite.of_injective (fun n : ℕ => (⟨(none,n),by simp⟩ : Other i))
    (fun _ _ e => congrArg (fun x : Other i => x.val.2) e)

theorem label_equiv [Countable T] (h : ∃ t, t ≠ o) :
    ∃ e : T × Other i ≃ Label,
      (∀ x, e (o,x) = x.val) ∧ ∀ t, t ≠ o → ∀ x, (e (t,x)).1 = some i := by
  letI := infinite_other i
  letI : Nonempty {t : T // t ≠ o} := ⟨⟨h.choose,h.choose_spec⟩⟩
  let u : {t : T // t ≠ o} × Other i ≃ ℕ := nonempty_equiv_of_countable.some
  let f : T × Other i → Label := fun x =>
    if e : x.1 = o then x.2.val else (some i,u (⟨x.1,e⟩,x.2))
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨a,x⟩ ⟨b,y⟩ he
      by_cases ha : a = o <;> by_cases hb : b = o
      · simp only [f,ha,hb,dif_pos] at he
        exact Prod.ext (ha.trans hb.symm) (Subtype.ext he)
      · simp only [f,dif_pos ha,dif_neg hb] at he
        exact (x.property (congrArg Prod.fst he)).elim
      · simp only [f,dif_neg ha,dif_pos hb] at he
        exact (y.property (congrArg Prod.fst he.symm)).elim
      · simp only [f,dif_neg ha,dif_neg hb,Prod.mk.injEq,true_and] at he
        have eq := u.injective he
        exact Prod.ext (congrArg (fun z => z.1.val) eq) (congrArg (fun z : {t : T // t ≠ o} × Other i => z.2) eq)
    · rintro ⟨j,n⟩
      by_cases hj : j = some i
      · subst j
        obtain ⟨⟨⟨a,ha⟩,x⟩,hx⟩ := u.surjective n
        exact ⟨(a,x),by simp only [f,dif_neg ha,hx]⟩
      · exact ⟨(o,⟨(j,n),hj⟩),by simp [f]⟩
  refine ⟨Equiv.ofBijective f hf,?_,?_⟩
  · intro x
    change f (o,x) = _
    simp [f]
  · intro t ht x
    change (f (t,x)).1 = _
    simp [f,ht]

end
end Microstates.PingLabels
