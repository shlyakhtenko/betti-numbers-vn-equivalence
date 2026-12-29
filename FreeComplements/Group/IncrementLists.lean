import FreeComplements.Group.SignedIncrements

/-! # P01: exponent-list products and transport through a freely generating pair -/

namespace FreeComplements
open CStarAbsorption
variable {I : Type*}

def incrementPowerRuns (a h : I) (qs : List ℤ) : List (I × ℤ) :=
  qs.flatMap (fun q => [(a, 1), (h, q)])

theorem incrementPowerRuns_eval (a h : I) (qs : List ℤ) :
    powerRunEval (incrementPowerRuns a h qs) =
      (qs.map (fun q => FreeGroup.of a * FreeGroup.of h ^ q)).prod := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [incrementPowerRuns, List.flatMap_cons, powerRunEval_append,
      List.map_cons, List.prod_cons] at *
    simpa [powerRunEval, mul_assoc] using congrArg (fun x =>
      (FreeGroup.of a * FreeGroup.of h ^ q) * x) ih

theorem incrementPowerRuns_split (a h : I) (f b : ℤ) (qs : List ℤ) :
    incrementPowerRuns a h (f :: (qs ++ [b])) =
      signedIncrementRuns a h f b (incrementPowerRuns a h qs) true := by
  simp [incrementPowerRuns, signedIncrementRuns, incrementRunBody, incrementRunTail,
    List.flatMap_append]

theorem incrementPowerRuns_chain (a h : I) (hah : a ≠ h) (qs : List ℤ) :
    (incrementPowerRuns a h qs).IsChain (fun x y => x.1 ≠ y.1) := by
  induction qs with
  | nil => simp [incrementPowerRuns]
  | cons q qs ih =>
    cases qs with
    | nil => simp [incrementPowerRuns, List.isChain_cons_cons, hah]
    | cons p qs =>
      exact List.isChain_cons_cons.mpr ⟨hah,
        List.isChain_cons_cons.mpr ⟨hah.symm, ih⟩⟩

theorem incrementPowerRuns_nonzero (a h : I) (qs : List ℤ)
    (hq : ∀ q ∈ qs, q ≠ 0) : ∀ x ∈ incrementPowerRuns a h qs, x.2 ≠ 0 := by
  intro x hx
  obtain ⟨q, hqm, hx⟩ := List.mem_flatMap.mp hx
  simp only [List.mem_cons] at hx
  rcases hx with rfl | rfl | hx
  · norm_num
  · exact hq q hqm
  · exact False.elim (List.not_mem_nil hx)

theorem incrementLists_lift_injective {B : Type*} (a h : I) (hah : a ≠ h)
    (first last : B → ℤ) (middle : B → List ℤ)
    (hfirst : Function.Injective first) (hlast : Function.Injective last)
    (hn : ∀ i q, q ∈ first i :: (middle i ++ [last i]) → q ≠ 0) :
    Function.Injective (FreeGroup.lift (fun i =>
      ((first i :: (middle i ++ [last i])).map
        (fun q => FreeGroup.of a * FreeGroup.of h ^ q)).prod)) := by
  have hc (i : B) :
      (signedIncrementRuns a h (first i) (last i) (incrementPowerRuns a h (middle i)) true).IsChain
        (fun x y => x.1 ≠ y.1) := by
    rw [← incrementPowerRuns_split]
    exact incrementPowerRuns_chain a h hah _
  have hnon (i : B) : ∀ x ∈ signedIncrementRuns a h (first i) (last i)
      (incrementPowerRuns a h (middle i)) true, x.2 ≠ 0 := by
    rw [← incrementPowerRuns_split]
    exact incrementPowerRuns_nonzero a h _ (hn i)
  have hh := incrementBlocks_lift_injective a h hah first last
    (fun i => incrementPowerRuns a h (middle i)) hfirst hlast hc hnon
  have he (i : B) : powerRunEval (signedIncrementRuns a h (first i) (last i)
      (incrementPowerRuns a h (middle i)) true) =
      ((first i :: (middle i ++ [last i])).map
        (fun q => FreeGroup.of a * FreeGroup.of h ^ q)).prod := by
    rw [← incrementPowerRuns_split, incrementPowerRuns_eval]
  simpa only [he] using hh

theorem incrementLists_lift_injective_of_free_pair {G B : Type*} [Group G]
    (a h : G) (hpair : Function.Injective (FreeGroup.lift (fun b : Bool => cond b a h)))
    (first last : B → ℤ) (middle : B → List ℤ)
    (hfirst : Function.Injective first) (hlast : Function.Injective last)
    (hn : ∀ i q, q ∈ first i :: (middle i ++ [last i]) → q ≠ 0) :
    Function.Injective (FreeGroup.lift (fun i =>
      ((first i :: (middle i ++ [last i])).map (fun q => a * h ^ q)).prod)) := by
  let F := FreeGroup.lift (fun b : Bool => cond b a h)
  have hi := incrementLists_lift_injective true false (by decide) first last middle
    hfirst hlast hn
  have he : FreeGroup.lift (fun i =>
      ((first i :: (middle i ++ [last i])).map (fun q => a * h ^ q)).prod) =
      F.comp (FreeGroup.lift (fun i => ((first i :: (middle i ++ [last i])).map
        (fun q => FreeGroup.of true * FreeGroup.of false ^ q)).prod)) := by
    apply FreeGroup.ext_hom
    intro i
    simp [F, map_list_prod, List.map_map, Function.comp_def]
  rw [he]
  exact hpair.comp hi
end FreeComplements
