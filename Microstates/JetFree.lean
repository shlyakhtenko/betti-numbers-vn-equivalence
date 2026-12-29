import Microstates.JetAction
import Microstates.FreeConjugation

/-! On every mixed reduced word, at least one exterior factor at each cut
is orthogonal to the algebra in which the cut is taken. -/
namespace Microstates.JetFree
open FreeConjugation JetNormal CutJet
noncomputable section
variable {A : Type} [CStarAlgebra A] {τ : A →ₗ[ℂ] ℂ}
    {P : Option Unit → StarSubalgebra ℂ A} {R : Bool → A → Cuts A → Prop}

def side : Bool → Option Unit
  | false => none
  | true => some ()

theorem diff {i j : Bool} (ne : i ≠ j) : side i ≠ side j := by
  cases i <;> cases j <;> simp_all [side]

structure LocalCuts (P : Option Unit → StarSubalgebra ℂ A)
    (τ : A →ₗ[ℂ] ℂ) (R : Bool → A → Cuts A → Prop) : Prop where
  mem : ∀ ⦃i x d⦄, R i x d → x ∈ P (side i)
  left : ∀ ⦃i x d⦄, R i x d → ∀ n a b, (∀ z ∈ P (side i), τ (a*z) = 0) → d n a b = 0
  right : ∀ ⦃i x d⦄, R i x d → ∀ n a b, (∀ z ∈ P (side i), τ (z*b) = 0) → d n a b = 0

variable {i j : Bool} {x y : A} {d e : Cuts A}

theorem forget (l : LocalCuts P τ R) (w : Red τ R i x d) : Reduced τ P (side i) x := by
  induction w with
  | single a z => exact .single (l.mem a) z
  | cons a z ne _ ih => exact .cons (l.mem a) z (diff ne) ih

theorem before (u : τ 1 = 1) (hf : Free τ P) {k m : Option Unit}
    (ne : k ≠ m) (w : Reduced τ P m y) (x : A) (hx : x ∈ P k) : τ (x*y) = 0 := by
  have hc := (P k).sub_mem hx ((P k).smul_mem (P k).one_mem (τ x))
  have hz : τ (x - τ x • (1 : A)) = 0 := by simp [u]
  have h := hf (.cons hc hz ne w)
  simpa [sub_mul, hf w] using h

def Prefix (P : Option Unit → StarSubalgebra ℂ A) (τ : A →ₗ[ℂ] ℂ) (i : Bool) (a : A) :=
  τ a = 0 ∧ ∀ ⦃z⦄, Reduced τ P (side i) z → τ (a*z) = 0

theorem skip (l : LocalCuts P τ R) (u : τ 1 = 1) (w : Red τ R i x d)
    (n : ℕ) (a : A) (ha : Prefix P τ i a) : d n a 1 = 0 := by
  have step {k : Bool} {b : A} (hb : Prefix P τ k b) : ∀ z ∈ P (side k), τ (b*z) = 0 := by
    intro z hz
    have hc := (P (side k)).sub_mem hz ((P (side k)).smul_mem (P (side k)).one_mem (τ z))
    have z0 : τ (z - τ z • (1 : A)) = 0 := by simp [u]
    simpa [mul_sub, hb.1] using hb.2 (.single hc z0)
  induction w generalizing a with
  | single r _ => exact l.left r _ _ _ (step ha)
  | cons r z ne _ ih =>
    rw [prod, l.left r _ _ _ (step ha), zero_add]
    apply ih
    refine ⟨ha.2 (.single (l.mem r) z), ?_⟩
    intro b hb
    rw [mul_assoc]
    exact ha.2 (.cons (l.mem r) z (diff ne) hb)

theorem mixed (l : LocalCuts P τ R) (u : τ 1 = 1) (hf : Free τ P)
    (r : R i x d) (z : τ x = 0) (ne : i ≠ j) (w : Red τ R j y e) (n : ℕ) :
    prod x y d e n 1 1 = 0 := by
  rw [prod, mul_one, one_mul, l.right r _ _ _ (before u hf (diff ne) (forget l w)), zero_add]
  exact skip l u w n x ⟨z, fun _ b => hf (.cons (l.mem r) z (diff ne) b)⟩

theorem extend {B : Set A} {s : ℕ → A} {K : Cuts A}
    (h : Closed τ R) (l : LocalCuts P τ R) (hf : Free τ P)
    (hb : ∀ b ∈ B, ∃ i, R i b 0) (hs : ∀ m, ∃ i, R i (s m) (atom K m))
    (hz : ∀ n, τ (s n) = 0)
    (law : ∀ ⦃i x d⦄, R i x d → ∀ n, τ (s n*x) = d n 1 1) : Law τ B s K := by
  intro x d jet n
  have w := JetAction.reduce h hb hs jet
  clear jet
  induction w with
  | unit => simp [hz]
  | add _ _ ih ig => simp [mul_add, ih, ig]
  | scale c _ ih => simp [ih]
  | @word i _ _ word =>
    cases word with
    | single r _ => exact law r n
    | @cons _ j x y d e r z ne tail =>
      rw [mixed l h.unit hf r z ne tail n]
      obtain ⟨k, hk⟩ := hs n
      by_cases eq : k = i
      · subst k
        rw [← mul_assoc]
        exact before h.unit hf (diff ne) (forget l tail) _ ((P _).mul_mem (l.mem hk) (l.mem r))
      · exact hf (.cons (l.mem hk) (hz n) (diff eq) (forget l (.cons r z ne tail)))

end
end Microstates.JetFree
