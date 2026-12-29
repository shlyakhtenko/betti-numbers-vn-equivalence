import Microstates.SignPolar
import Microstates.EdgeFoldLaw

namespace Microstates.EdgeUnit
open CStarAbsorption EdgeShift EdgeInterval EdgeBound WickCalculus SignLimit SignPolar
  MomentClosure
open scoped ComplexOrder
noncomputable section
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {τ : FaithfulTracialState A} {F : D →⋆ₐ[ℂ] A} {p q u : A}

theorem entries (h : Pair p q) (a : Polar τ F p q u) :
    (p*u)*star (p*u) = p ∧ star (p*u)*(p*u) = q ∧ p*u + star (p*u) = u := by
  have e : u*(p+q) = u := by
    simpa only [star_mul,star_add,h.adjp,h.adjq,a.adj] using congrArg star a.supp
  rw [star_mul,h.adjp,a.adj]
  refine ⟨?_,?_,?_⟩
  · rw [← mul_assoc,mul_assoc p,a.sq,mul_add,h.pp,h.pq,add_zero,h.pp]
  · rw [mul_assoc u,← mul_assoc p,h.pp,a.swap,← mul_assoc,a.sq,add_mul,h.pq,h.qq,zero_add]
  · rw [a.swap,add_comm,← mul_add,e]

theorem back (h : Pair p q) (a : Polar τ F p q u)
    (comm : p * F folded = F folded * p) (supp : (p+q)*F semicircleComplexCoordinate =
      F semicircleComplexCoordinate)
    (M : StarSubalgebra ℂ A) (hp : p ∈ M) (hv : p*u ∈ M) (hx : p*F folded ∈ M) :
    F semicircleComplexCoordinate ∈ close τ M := by
  have hu : u ∈ M := (entries h a).2.2 ▸ M.add_mem hv (M.star_mem' hv)
  let N := BoundedClosure.algebra τ M
  have m : p*F magnitude ∈ N :=
    WickJoint.normClose τ M (EdgeRecovery.recover F p h.pp comm M hp hx)
  have n : u ∈ N := BoundedClosure.inc τ M hu
  have eq : u*(p*F magnitude)*u = q*F magnitude := by
    rw [mul_assoc,mul_assoc p,← a.comm,← mul_assoc p,a.swap,← mul_assoc,← mul_assoc u u,a.sq,
      add_mul,h.pq,h.qq,zero_add]
  have mq : q*F magnitude ∈ N := eq ▸ N.mul_mem (N.mul_mem n m) n
  have z := N.mul_mem n (N.add_mem m mq)
  have e : u*(p+q) = u := by
    simpa only [star_mul,star_add,h.adjp,h.adjq,a.adj] using congrArg star a.supp
  rw [← add_mul,← mul_assoc,e,a.recover,supp] at z
  exact z

variable [Nontrivial A] {x : A}

theorem data (L : Law τ p q x) :
    Data τ (calcHom L.adj (EdgeBound.bound τ L)) (p+q) := by
  have h := L.pair
  constructor
  · rw [star_add,h.adjp,h.adjq,add_mul,mul_add,mul_add,h.pp,h.qq,h.pq,h.qp,add_zero,zero_add]
  · intro f
    rw [add_mul,map_add,EdgeCalculus.continuousTrace τ L (.inl rfl),
      EdgeCalculus.continuousTrace τ L (.inr rfl),← add_mul,← map_add]
    exact congrArg (τ.positiveMap (p+q) * ·)
      (semicircularComplexCalculus_vacuum_restrict PUnit.{1} f)

theorem split (L : Law τ p q x) (hp : p*x = x*q) (hq : q*x = x*p)
    (c : WickLimit.Complete τ) :
    ∃ v y : A, v*star v = p ∧ star v*v = q ∧ p*v = v ∧ v*q = v ∧ star y = y ∧ p*y = y*p ∧
      (∀ k, τ.positiveMap (p * WickChain.wick y (k+1)) = 0) ∧
      (∀ M : StarSubalgebra ℂ A, p ∈ M → q ∈ M → x ∈ M →
        v ∈ close τ M ∧ y ∈ close τ M) ∧
      ∀ M : StarSubalgebra ℂ A, p ∈ M → v ∈ M → p*y ∈ M → x ∈ close τ M := by
  let G := calcHom L.adj (EdgeBound.bound τ L)
  have co : G semicircleComplexCoordinate = x := coordinate _ _
  have m : p*G semicircleComplexCoordinate = G semicircleComplexCoordinate*q := by rwa [co]
  have n : q*G semicircleComplexCoordinate = G semicircleComplexCoordinate*p := by rwa [co]
  obtain ⟨u,a⟩ := exists_polar τ G p q L.pair m n (data L) c
  have b := entries L.pair a
  have comm := (cuts G m n folded).1 symmetric
  refine ⟨p*u,G folded,b.1,b.2.1,
    by rw [← mul_assoc,L.pair.pp],by rw [a.swap,mul_assoc,L.pair.qq],EdgeFoldLaw.adjoint G,comm,
    EdgeFoldLaw.centered τ L (.inl rfl),?_,?_⟩
  · intro M i j k
    have t : G semicircleComplexCoordinate ∈ M := by rwa [co]
    exact ⟨(BoundedClosure.algebra τ M).mul_mem (BoundedClosure.inc τ M i) (a.mem M i j t),
      WickJoint.normClose τ M (EdgeRecovery.belongs G M t _)⟩
  · intro M i j k
    rw [← co]
    exact back L.pair a comm (by rw [co]; exact L.supp) M i j k

end
end Microstates.EdgeUnit
