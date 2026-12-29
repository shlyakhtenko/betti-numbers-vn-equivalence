import Microstates.CornerShift

namespace Microstates.CornerCuts
open CutJet CutCovariance CornerShift
noncomputable section
variable {A : Type} [CStarAlgebra A] (p : A) (τ : A →ₗ[ℂ] ℂ)

def part (m : ℕ) : Cuts A := fun n a b =>
  if n = m then τ (a*p) * τ (p*b) else 0

variable {B : Set A} {s : ℕ → A}

theorem extract (hp : p ∈ B) (m : ℕ) :
    Jet B s (scalar τ) (cut p (s m)) (part p τ m) := by
  convert sandwich (s := s) (K := scalar τ) (.letter m) hp using 1

theorem same (h : p*p = p) (tr : ∀ a b, τ (a*b) = τ (b*a))
    (m n : ℕ) (a b : A) : outer p (part p τ m) n a b = part p τ m n a b := by
  have cycle (x y z : A) : τ (x*y*z) = τ (y*(z*x)) := by
    rw [mul_assoc,tr x,mul_assoc]
  have flip (x y z : A) : τ (x*(y*z)) = τ ((z*x)*y) := by
    rw [← mul_assoc,tr _ z,← mul_assoc]
  by_cases e : n = m
  · simp only [outer,part,if_pos e]
    rw [cycle p a p,flip p b p,h]
  · simp [outer,part,e]

theorem scalarCut (tr : ∀ a b, τ (a*b) = τ (b*a))
    (m n : ℕ) (a b : A) : outer p (atom (scalar τ) m) n a b = part p τ m n a b := by
  by_cases e : n = m <;> simp [outer,part,scalar,atom,e,tr p a,tr b p]

theorem first (h : p*p = p) (tr : ∀ a b, τ (a*b) = τ (b*a)) :
    route p (part p τ 0) = 0 := by
  funext n a b
  change part p τ 0 n a b - outer p (part p τ 0) n a b +
    outer p (part p τ 0) (n+1) a b = 0
  rw [same p τ h tr,same p τ h tr,sub_self,zero_add]
  simp [part]

theorem next (h : p*p = p) (tr : ∀ a b, τ (a*b) = τ (b*a))
    (hp : p ∈ B) (m : ℕ) :
    ∃ d, Jet B s (scalar τ) (tail p s m) d ∧ route p d = atom (scalar τ) m := by
  refine ⟨_,.add (.sub (.letter m) (extract p τ hp m)) (extract p τ hp (m+1)),?_⟩
  rw [(route p).map_add,(route p).map_sub]
  funext n a b
  simp only [Pi.add_apply,Pi.sub_apply,route,LinearMap.coe_mk,AddHom.coe_mk,
    same p τ h tr,scalarCut p τ tr]
  have e : part p τ (m+1) (n+1) a b = part p τ m n a b := by simp [part]
  rw [e]
  abel

end
end Microstates.CornerCuts
