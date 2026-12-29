import Microstates.EdgeShift

namespace Microstates.EdgeCuts
open CutJet CutCovariance EdgeShift
noncomputable section
variable {A : Type} [CStarAlgebra A] (p q : A) (τ : A →ₗ[ℂ] ℂ)

def part (m : ℕ) : Cuts A := fun n a b =>
  if n = m then τ (a*p) * τ (q*b) + τ (a*q) * τ (p*b) else 0

variable {B : Set A} {s : ℕ → A}

theorem cross {x d} (j : Jet B s (scalar τ) x d) (hp : p ∈ B) (hq : q ∈ B) :
    Jet B s (scalar τ) (p*x*q) (fun n a b => d n (a*p) (q*b)) := by
  convert (Jet.mul (Jet.mul (Jet.base hp) j) (Jet.base hq)) using 1
  funext n a b
  simp [prod]

theorem extract (hp : p ∈ B) (hq : q ∈ B) (m : ℕ) :
    Jet B s (scalar τ) (edge p q (s m)) (part p q τ m) := by
  convert Jet.add (cross p q τ (Jet.letter m) hp hq) (cross q p τ (Jet.letter m) hq hp) using 1
  funext n a b
  by_cases e : n = m <;> simp [atom,part,scalar,e]

theorem same (h : Pair p q) (tr : ∀ a b, τ (a*b) = τ (b*a))
    (m n : ℕ) (a b : A) : outer p q (part p q τ m) n a b = part p q τ m n a b := by
  have cycle (x y z : A) : τ (x*y*z) = τ (y*(z*x)) := by
    rw [mul_assoc,tr x,mul_assoc]
  have flip (x y z : A) : τ (x*(y*z)) = τ ((z*x)*y) := by
    rw [← mul_assoc,tr _ z,← mul_assoc]
  by_cases e : n = m
  · simp only [outer,part,if_pos e]
    rw [cycle p a p,flip q b q,cycle p a q,flip p b q,
        cycle q a p,flip q b p,cycle q a q,flip p b p]
    simp [h.pp,h.qq,h.pq,h.qp]
  · simp [outer,part,e]

theorem scalarCut (tr : ∀ a b, τ (a*b) = τ (b*a))
    (m n : ℕ) (a b : A) : outer p q (atom (scalar τ) m) n a b = part p q τ m n a b := by
  by_cases e : n = m <;> simp [outer,part,scalar,atom,e,tr p a,tr q a,tr b q,tr b p]

theorem first (h : Pair p q) (tr : ∀ a b, τ (a*b) = τ (b*a)) :
    route p q (part p q τ 0) = 0 := by
  funext n a b
  change part p q τ 0 n a b - outer p q (part p q τ 0) n a b +
    outer p q (part p q τ 0) (n+1) a b = 0
  rw [same p q τ h tr,same p q τ h tr,sub_self,zero_add]
  simp [part]

theorem next (h : Pair p q) (tr : ∀ a b, τ (a*b) = τ (b*a))
    (hp : p ∈ B) (hq : q ∈ B) (m : ℕ) :
    ∃ d, Jet B s (scalar τ) (tail p q s m) d ∧ route p q d = atom (scalar τ) m := by
  refine ⟨_,.add (.sub (.letter m) (extract p q τ hp hq m)) (extract p q τ hp hq (m+1)),?_⟩
  rw [(route p q).map_add,(route p q).map_sub]
  funext n a b
  simp only [Pi.add_apply,Pi.sub_apply,route,LinearMap.coe_mk,AddHom.coe_mk,
    same p q τ h tr,scalarCut p q τ tr]
  have e : part p q τ (m+1) (n+1) a b = part p q τ m n a b := by simp [part]
  rw [e]
  abel

end
end Microstates.EdgeCuts
