import FreeComplements.Group.IncrementNormalization
import CStarAbsorption.SignedBlocks

/-! # P01: concrete signed increment blocks and their free-family criterion -/

namespace FreeComplements
open CStarAbsorption
variable {I : Type*}

def incrementRunBody (a h : I) (f b : ℤ) (middle : List (I × ℤ)) (sign : Bool) :
    List (I × ℤ) :=
  cond sign ((a, 1) :: (h, f) :: middle) ((h, -b) :: (a, -1) :: inverseRuns middle)

def incrementRunTail (a h : I) (f b : ℤ) (sign : Bool) : List (I × ℤ) :=
  cond sign [(a, 1), (h, b)] [(h, -f), (a, -1)]

def signedIncrementRuns (a h : I) (f b : ℤ) (middle : List (I × ℤ)) (sign : Bool) :
    List (I × ℤ) := incrementRunBody a h f b middle sign ++ incrementRunTail a h f b sign

theorem signedIncrementRuns_inverse (a h : I) (f b : ℤ) (middle : List (I × ℤ)) :
    signedIncrementRuns a h f b middle false =
      inverseRuns (signedIncrementRuns a h f b middle true) := by
  simp [signedIncrementRuns, incrementRunBody, incrementRunTail, inverseRuns,
    negateRun, List.map_append]

theorem signedIncrementRuns_eval (a h : I) (f b : ℤ) (middle : List (I × ℤ)) (sign : Bool) :
    powerRunEval (signedIncrementRuns a h f b middle sign) =
      cond sign (powerRunEval (signedIncrementRuns a h f b middle true))
        (powerRunEval (signedIncrementRuns a h f b middle true))⁻¹ := by
  cases sign
  · exact (congrArg powerRunEval (signedIncrementRuns_inverse a h f b middle)).trans
      (powerRunEval_inverseRuns _)
  · rfl

theorem signedIncrementRuns_chain (a h : I) (f b : ℤ) (middle : List (I × ℤ))
    (hc : (signedIncrementRuns a h f b middle true).IsChain (fun x y => x.1 ≠ y.1))
    (sign : Bool) : (signedIncrementRuns a h f b middle sign).IsChain (fun x y => x.1 ≠ y.1) := by
  cases sign
  · rw [signedIncrementRuns_inverse]
    exact inverseRuns_chain _ hc
  · exact hc

theorem signedIncrementRuns_nonzero (a h : I) (f b : ℤ) (middle : List (I × ℤ))
    (hn : ∀ x ∈ signedIncrementRuns a h f b middle true, x.2 ≠ 0) (sign : Bool) :
    ∀ x ∈ signedIncrementRuns a h f b middle sign, x.2 ≠ 0 := by
  cases sign
  · rw [signedIncrementRuns_inverse]
    exact inverseRuns_nonzero _ hn
  · exact hn

theorem incrementRunTail_ne_nil (a h : I) (f b : ℤ) (sign : Bool) :
    incrementRunTail a h f b sign ≠ [] := by
  cases sign <;> simp [incrementRunTail]

theorem twoRun_boundary_normalize_suffix (l r tail : List (I × ℤ)) (u a b : I × ℤ)
    (hl : (l ++ [u, a]).IsChain (fun x y => x.1 ≠ y.1))
    (hr : (b :: (r ++ tail)).IsChain (fun x y => x.1 ≠ y.1))
    (hnl : ∀ x ∈ l ++ [u, a], x.2 ≠ 0)
    (hnr : ∀ x ∈ b :: (r ++ tail), x.2 ≠ 0)
    (hab : a.1 = b.1 → a.2 + b.2 ≠ 0) :
    ∃ q : List (I × ℤ), (q ++ tail).IsChain (fun x y => x.1 ≠ y.1) ∧
      (∀ x ∈ q ++ tail, x.2 ≠ 0) ∧
      powerRunEval (q ++ tail) = powerRunEval (l ++ [u, a]) * powerRunEval (b :: (r ++ tail)) := by
  simpa only [List.append_assoc, List.singleton_append] using
    powerRun_boundary_normalize_suffix (l ++ [u]) r tail a b
      (by simpa only [List.append_assoc, List.singleton_append] using hl) hr
      (by simpa only [List.append_assoc, List.singleton_append] using hnl) hnr hab

theorem signedIncrement_normalize {B : Type*} (a h : I) (hah : a ≠ h)
    (first last : B → ℤ) (middle : B → List (I × ℤ))
    (hfirst : Function.Injective first) (hlast : Function.Injective last)
    (hc : ∀ i, (signedIncrementRuns a h (first i) (last i) (middle i) true).IsChain
      (fun x y => x.1 ≠ y.1))
    (hn : ∀ i x, x ∈ signedIncrementRuns a h (first i) (last i) (middle i) true → x.2 ≠ 0)
    (i j : B × Bool) (hij : i.1 = j.1 → i.2 = j.2) (acc : List (I × ℤ))
    (ha : (acc ++ incrementRunTail a h (first i.1) (last i.1) i.2).IsChain
      (fun x y => x.1 ≠ y.1))
    (han : ∀ x ∈ acc ++ incrementRunTail a h (first i.1) (last i.1) i.2, x.2 ≠ 0) :
    ∃ q : List (I × ℤ),
      (q ++ incrementRunTail a h (first j.1) (last j.1) j.2).IsChain
        (fun x y => x.1 ≠ y.1) ∧
      (∀ x ∈ q ++ incrementRunTail a h (first j.1) (last j.1) j.2, x.2 ≠ 0) ∧
      powerRunEval (q ++ incrementRunTail a h (first j.1) (last j.1) j.2) =
        powerRunEval (acc ++ incrementRunTail a h (first i.1) (last i.1) i.2) *
          powerRunEval (signedIncrementRuns a h (first j.1) (last j.1) (middle j.1) j.2) := by
  rcases i with ⟨i, s⟩
  rcases j with ⟨j, t⟩
  have hcj := signedIncrementRuns_chain a h (first j) (last j) (middle j) (hc j) t
  have hnj := signedIncrementRuns_nonzero a h (first j) (last j) (middle j) (hn j) t
  cases s <;> cases t <;>
    simp only [signedIncrementRuns, incrementRunBody, incrementRunTail, Bool.cond_false,
      Bool.cond_true, List.cons_append] at ha han hcj hnj ⊢
  · exact twoRun_boundary_normalize_suffix acc ((a, -1) :: inverseRuns (middle j))
      [(h, -first j), (a, -1)] (h, -first i) (a, -1) (h, -last j)
      ha hcj han hnj (fun he => False.elim (hah he))
  · apply negative_positive_increment_suffix acc (middle j) [(a, 1), (h, last j)]
      a h (first i) (first j) _ ha hcj han hnj
    intro he
    exact Bool.noConfusion (hij (hfirst he))
  · apply twoRun_boundary_normalize_suffix acc ((a, -1) :: inverseRuns (middle j))
      [(h, -first j), (a, -1)] (a, 1) (h, last i) (h, -last j) ha hcj han hnj
    intro _ hz
    have he : last i = last j := by change last i + -last j = 0 at hz; omega
    exact Bool.noConfusion (hij (hlast he))
  · exact twoRun_boundary_normalize_suffix acc ((h, first j) :: middle j)
      [(a, 1), (h, last j)] (a, 1) (h, last i) (a, 1)
      ha hcj han hnj (fun he => False.elim (hah he.symm))

theorem signedIncrements_ne_one {B : Type*} (a h : I) (hah : a ≠ h)
    (first last : B → ℤ) (middle : B → List (I × ℤ))
    (hfirst : Function.Injective first) (hlast : Function.Injective last)
    (hc : ∀ i, (signedIncrementRuns a h (first i) (last i) (middle i) true).IsChain
      (fun x y => x.1 ≠ y.1))
    (hn : ∀ i x, x ∈ signedIncrementRuns a h (first i) (last i) (middle i) true → x.2 ≠ 0)
    (word : List (B × Bool)) (hw : word ≠ [])
    (hr : word.IsChain (fun i j => i.1 = j.1 → i.2 = j.2)) :
    (word.map (fun b => powerRunEval
      (signedIncrementRuns a h (first b.1) (last b.1) (middle b.1) b.2))).prod ≠ 1 := by
  cases word with
  | nil => exact False.elim (hw rfl)
  | cons b rest =>
    apply suffixBlocks_acc_ne_one
      (fun b : B × Bool => signedIncrementRuns a h (first b.1) (last b.1) (middle b.1) b.2)
      (fun b : B × Bool => incrementRunTail a h (first b.1) (last b.1) b.2)
      (fun i j : B × Bool => i.1 = j.1 → i.2 = j.2)
      (fun b => incrementRunTail_ne_nil a h (first b.1) (last b.1) b.2)
      (fun i j hij acc ha han =>
        signedIncrement_normalize a h hah first last middle hfirst hlast hc hn i j hij acc ha han)
      rest b (incrementRunBody a h (first b.1) (last b.1) (middle b.1) b.2) hr
    · exact signedIncrementRuns_chain a h (first b.1) (last b.1) (middle b.1) (hc b.1) b.2
    · exact signedIncrementRuns_nonzero a h (first b.1) (last b.1) (middle b.1) (hn b.1) b.2

theorem incrementBlocks_lift_injective {B : Type*} (a h : I) (hah : a ≠ h)
    (first last : B → ℤ) (middle : B → List (I × ℤ))
    (hfirst : Function.Injective first) (hlast : Function.Injective last)
    (hc : ∀ i, (signedIncrementRuns a h (first i) (last i) (middle i) true).IsChain
      (fun x y => x.1 ≠ y.1))
    (hn : ∀ i x, x ∈ signedIncrementRuns a h (first i) (last i) (middle i) true → x.2 ≠ 0) :
    Function.Injective (FreeGroup.lift (fun i =>
      powerRunEval (signedIncrementRuns a h (first i) (last i) (middle i) true))) := by
  classical
  apply (injective_iff_map_eq_one _).mpr
  intro g hg
  by_contra hne
  have hw : g.toWord ≠ [] := fun he => hne (FreeGroup.toWord_eq_nil_iff.mp he)
  have hh := signedIncrements_ne_one a h hah first last middle hfirst hlast hc hn
    g.toWord hw FreeGroup.isReduced_toWord
  apply hh
  let z : B → FreeGroup I := fun i =>
    powerRunEval (signedIncrementRuns a h (first i) (last i) (middle i) true)
  have he : g.toWord.map (fun b => powerRunEval
      (signedIncrementRuns a h (first b.1) (last b.1) (middle b.1) b.2)) =
      g.toWord.map (fun b => cond b.2 (z b.1) (z b.1)⁻¹) :=
    List.map_congr_left (fun b _ => signedIncrementRuns_eval a h (first b.1)
      (last b.1) (middle b.1) b.2)
  rw [he, ← FreeGroup.lift_mk, FreeGroup.mk_toWord]
  exact hg
end FreeComplements
