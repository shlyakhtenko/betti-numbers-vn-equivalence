import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Microstates.AlgebraAction

/-! Polynomial left and right actions on the tracial GNS space. -/
namespace Microstates.TracialAction
open scoped ComplexOrder
open UniformSpace PolynomialAction MicrostateProfile AlgebraAction
noncomputable section
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b) = τ (b*a))

def embed : A →ₗ[ℂ] τ.GNS :=
  (UniformSpace.Completion.toComplL : τ.PreGNS →L[ℂ] τ.GNS).toLinearMap.comp τ.toPreGNS.toLinearMap

theorem norm_sq (a : A) : ‖embed τ a‖^2 = (τ (star a * a)).re := by
  change ‖(τ.toPreGNS a : τ.GNS)‖^2 = _
  rw [UniformSpace.Completion.norm_coe, τ.preGNS_norm_def, τ.ofPreGNS_toPreGNS]
  exact Real.sq_sqrt (τ.map_nonneg (star_mul_self_nonneg a)).1

theorem left (a b : A) : τ.gnsStarAlgHom a (embed τ b) = embed τ (a*b) := by
  change τ.gnsNonUnitalStarAlgHom a (τ.toPreGNS b : τ.GNS) = _
  rw [τ.gnsNonUnitalStarAlgHom_apply_coe]
  rfl

def preStar (u : τ.PreGNS) := τ.toPreGNS (star (τ.ofPreGNS u))

include htr in
theorem isometry_preStar : Isometry (preStar τ) := by
  apply Isometry.of_dist_eq
  intro u v
  rw [dist_eq_norm, dist_eq_norm, preStar, preStar, ← map_sub, ← star_sub,
    ← map_sub, τ.preGNS_norm_def, τ.preGNS_norm_def, τ.ofPreGNS_toPreGNS,
    star_star, htr]

def conjugate : τ.GNS → τ.GNS :=
  Completion.extension fun u : τ.PreGNS => (preStar τ u : τ.GNS)

theorem continuous_conjugate : Continuous (conjugate τ) := Completion.continuous_extension

include htr in
theorem conjugate_embed (a : A) : conjugate τ (embed τ a) = embed τ (star a) := by
  exact Completion.extension_coe
    ((Completion.uniformContinuous_coe τ.PreGNS).comp (isometry_preStar τ htr).uniformContinuous)
    (τ.toPreGNS a)

def right (b : A) (u : τ.GNS) := conjugate τ (τ.gnsStarAlgHom (star b) (conjugate τ u))

theorem continuous_right (b : A) : Continuous (right τ b) :=
  (continuous_conjugate τ).comp ((τ.gnsStarAlgHom (star b)).continuous.comp (continuous_conjugate τ))

include htr in
theorem right_embed (a b : A) : right τ b (embed τ a) = embed τ (a*b) := by
  rw [right, conjugate_embed τ htr, left, conjugate_embed τ htr, star_mul, star_star, star_star]

variable {n m l : ℕ} (X : Fin n → A)

def action : List (Term n m l) → (Fin m → τ.GNS) → Fin l → τ.GNS
  | [], _, _ => 0
  | p :: P, u, i =>
    (if i = p.i then p.z • right τ (word X p.b) (τ.gnsStarAlgHom (word X p.a) (u p.j))
     else 0) + action P u i

theorem continuous_action (P : List (Term n m l)) : Continuous (action τ X P) := by
  induction P with
  | nil => exact continuous_pi fun i => continuous_const
  | cons p P ih =>
    apply continuous_pi
    intro i
    simp only [action]
    refine Continuous.add ?_ ((continuous_apply i).comp ih)
    by_cases h : i = p.i
    · simp only [if_pos h]
      exact continuous_const.smul ((continuous_right τ _).comp
        ((τ.gnsStarAlgHom _).continuous.comp (continuous_apply _)))
    · simp only [if_neg h]
      exact continuous_const

include htr in
theorem action_embed (P : List (Term n m l)) (u : Fin m → A) :
    action τ X P (fun j => embed τ (u j)) = fun i => embed τ (act X P u i) := by
  induction P with
  | nil => funext i; simp [act,action]
  | cons p P ih =>
    funext i
    rw [action, ih, cons, Pi.add_apply, map_add, left, right_embed τ htr]
    by_cases h : i = p.i <;> simp [single,h]

end
end Microstates.TracialAction
