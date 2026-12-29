import CStarAbsorption.VacuumState
import Mathlib.Tactic.NoncommRing

/-! # Reflection and right-hand operators on the nonempty-list model

The reflection reverses the word and inverts each group entry. Complex conjugation
will be added separately for the tracial antiunitary. Reflection alone is linear.
-/

namespace CStarAbsorption

open Complementation

def wordList {G : Type*} (w : ListWord G) : List G := w.1 :: w.2

theorem wordList_injective (G : Type*) : Function.Injective (wordList (G := G)) := by
  intro x y h
  simpa [wordList, Prod.ext_iff] using h

def wordOfList {G : Type*} (l : List G) (h : l ≠ []) : ListWord G :=
  (l.head h, l.tail)

theorem wordList_wordOfList {G : Type*} (l : List G) (h : l ≠ []) :
    wordList (wordOfList l h) = l := List.cons_head_tail h

def reflectWord {G : Type*} [Group G] (w : ListWord G) : ListWord G :=
  wordOfList ((wordList w).reverse.map Inv.inv) (by simp [wordList])

theorem wordList_reflectWord {G : Type*} [Group G] (w : ListWord G) :
    wordList (reflectWord w) = (wordList w).reverse.map Inv.inv :=
  wordList_wordOfList _ _

theorem reflectWord_involutive (G : Type*) [Group G] :
    Function.Involutive (reflectWord (G := G)) := by
  intro w
  apply wordList_injective G
  simp [wordList_reflectWord, List.map_reverse, List.map_map]

def wordReflection (G : Type*) [Group G] : ListWord G ≃ ListWord G :=
  (reflectWord_involutive G).toPerm

noncomputable def reflection (G : Type*) [Group G] : ListHilbert G ≃ₗᵢ[ℂ] ListHilbert G :=
  hilbertPermutation (wordReflection G)

theorem reflection_delta {G : Type*} [Group G] (w : ListWord G) :
    reflection G (groupDelta w) = groupDelta (reflectWord w) :=
  hilbertPermutation_delta _ _

theorem reflectWord_singleton {G : Type*} [Group G] (g : G) :
    reflectWord (g, []) = (g⁻¹, []) := by
  rfl

theorem reflection_vacuum (G : Type*) [Group G] : reflection G (vacuum G) = vacuum G := by
  simp [vacuum, reflection_delta, reflectWord_singleton]

theorem reflection_symm_delta {G : Type*} [Group G] (w : ListWord G) :
    (reflection G).symm (groupDelta w) = groupDelta (reflectWord w) := by
  apply (reflection G).injective
  rw [LinearIsometryEquiv.apply_symm_apply, reflection_delta, reflectWord_involutive]

def appendIdentity {G : Type*} [One G] (w : ListWord G) : ListWord G :=
  (w.1, w.2 ++ [1])

theorem reflect_prepend_reflect {G : Type*} [Group G] (w : ListWord G) :
    reflectWord (prependIdentity (reflectWord w)) = appendIdentity w := by
  apply wordList_injective G
  rw [wordList_reflectWord]
  change ((1 :: wordList (reflectWord w)).reverse.map Inv.inv) = wordList (appendIdentity w)
  rw [wordList_reflectWord]
  simp [List.reverse_cons, List.map_reverse, List.map_map, appendIdentity, wordList]

noncomputable def rightCreation (G : Type*) [Group G] :
    ListHilbert G →L[ℂ] ListHilbert G :=
  (reflection G).conjStarAlgEquiv (creation G)

theorem rightCreation_delta {G : Type*} [Group G] (w : ListWord G) :
    rightCreation G (groupDelta w) = groupDelta (appendIdentity w) := by
  simp only [rightCreation, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    reflection_symm_delta, creation_delta, reflection_delta, reflect_prepend_reflect]

noncomputable def listRight (G : Type*) [Group G] (g : G) :
    ListHilbert G →L[ℂ] ListHilbert G :=
  (reflection G).conjStarAlgEquiv (listLeft G g)

noncomputable def rightSemicircular (G : Type*) [Group G] :
    ListHilbert G →L[ℂ] ListHilbert G :=
  rightCreation G + star (rightCreation G)

theorem rightSemicircular_eq_conjugate (G : Type*) [Group G] :
    rightSemicircular G = (reflection G).conjStarAlgEquiv (semicircularOperator G) := by
  simp only [rightSemicircular, semicircularOperator, map_add, map_star, rightCreation]

theorem rightAnnihilation_singleton {G : Type*} [Group G] (g : G) :
    star (rightCreation G) (groupDelta (g, [])) = 0 := by
  simp only [rightCreation, ← map_star, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    reflection_symm_delta, reflectWord_singleton, annihilation_singleton, map_zero]


theorem left_right_creation_commute (G : Type*) [Group G] :
    creation G * rightCreation G = rightCreation G * creation G := by
  apply listOperator_ext
  intro w
  simp only [ContinuousLinearMap.mul_apply, rightCreation_delta, creation_delta]
  rfl

theorem annihilation_identity_head {G : Type*} [One G] (h : G) (t : List G) :
    star (creation G) (groupDelta (1, h :: t)) = groupDelta (h, t) :=
  annihilation_prepend (h, t)

noncomputable def vacuumProjection (G : Type*) [One G] :
    ListHilbert G →L[ℂ] ListHilbert G :=
  InnerProductSpace.rankOne ℂ (vacuum G) (vacuum G)

theorem vacuumProjection_delta {G : Type*} [One G] [DecidableEq G] (w : ListWord G) :
    vacuumProjection G (groupDelta w) = if w = (1, []) then vacuum G else 0 := by
  classical
  simp only [vacuumProjection, InnerProductSpace.rankOne_apply, vacuum, groupDelta_inner]
  simp [groupDelta_eq_single, lp.single_apply, Pi.single_apply, eq_comm]

theorem vacuumProjection_star (G : Type*) [One G] :
    star (vacuumProjection G) = vacuumProjection G := by
  simp only [vacuumProjection, ContinuousLinearMap.star_eq_adjoint,
    InnerProductSpace.adjoint_rankOne]

theorem annihilation_rightCreation_boundary (G : Type*) [Group G] :
    star (creation G) * rightCreation G - rightCreation G * star (creation G) =
      vacuumProjection G := by
  classical
  apply listOperator_ext
  rintro ⟨g, t⟩
  by_cases hg : g = 1
  · subst g
    cases t with
    | nil => simp [ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply,
        rightCreation_delta, appendIdentity, annihilation_identity_head,
        annihilation_singleton, vacuumProjection_delta, vacuum]
    | cons h t => simp [ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply,
        rightCreation_delta, appendIdentity, annihilation_identity_head,
        vacuumProjection_delta]
  · simp [ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply,
      rightCreation_delta, appendIdentity, annihilation_nonidentity _ hg,
      vacuumProjection_delta, hg]

theorem semicircular_rightSemicircular_commute (G : Type*) [Group G] :
    semicircularOperator G * rightSemicircular G =
      rightSemicircular G * semicircularOperator G := by
  have hc := left_right_creation_commute G
  have ha := congrArg star hc
  simp only [star_mul] at ha
  have hb := congrArg star (annihilation_rightCreation_boundary G)
  simp only [star_sub, star_mul, star_star, vacuumProjection_star] at hb
  have hm := sub_eq_sub_iff_add_eq_add.mp
    ((annihilation_rightCreation_boundary G).trans hb.symm)
  calc
    semicircularOperator G * rightSemicircular G =
        creation G * rightCreation G +
          (star (creation G) * rightCreation G + creation G * star (rightCreation G)) +
          star (creation G) * star (rightCreation G) := by
      simp only [semicircularOperator, rightSemicircular]
      noncomm_ring
    _ = rightCreation G * creation G +
          (star (rightCreation G) * creation G + rightCreation G * star (creation G)) +
          star (rightCreation G) * star (creation G) := by rw [hc, hm, ha.symm]
    _ = rightSemicircular G * semicircularOperator G := by
      simp only [semicircularOperator, rightSemicircular]
      noncomm_ring

theorem listLeft_rightCreation_commute {G : Type*} [Group G] (g : G) :
    listLeft G g * rightCreation G = rightCreation G * listLeft G g := by
  apply listOperator_ext
  intro w
  simp only [ContinuousLinearMap.mul_apply, rightCreation_delta, listLeft_delta]
  rfl

theorem listLeft_rightAnnihilation_commute {G : Type*} [Group G] (g : G) :
    listLeft G g * star (rightCreation G) = star (rightCreation G) * listLeft G g := by
  have h := congrArg star (listLeft_rightCreation_commute g⁻¹)
  simpa only [star_mul, listLeft_star, inv_inv] using h.symm

theorem listLeft_rightSemicircular_commute {G : Type*} [Group G] (g : G) :
    listLeft G g * rightSemicircular G = rightSemicircular G * listLeft G g := by
  simp only [rightSemicircular, mul_add, add_mul, listLeft_rightCreation_commute,
    listLeft_rightAnnihilation_commute]

end CStarAbsorption
