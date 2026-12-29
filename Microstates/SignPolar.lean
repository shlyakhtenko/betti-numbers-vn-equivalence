import Microstates.SignLimit
import Microstates.EdgeRecovery

namespace Microstates.SignPolar
open CStarAbsorption MeasureTheory Filter EdgeInterval EdgeShift SignLimit SignApprox MomentClosure
open scoped Topology ComplexOrder CStarAlgebra
noncomputable section
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A) (F : D →⋆ₐ[ℂ] A) (p q : A)
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)
local notation "r" => (p+q)
local notation "V" => SignLimit.seq F (p+q)

structure Polar (u : A) : Prop where
  adj : star u = u
  sq : u*u = p+q
  swap : p*u = u*q
  supp : (p+q)*u = u
  comm : ∀ f, u*F f = F f*u
  recover : u*F magnitude = (p+q)*F semicircleComplexCoordinate
  mem : ∀ M : StarSubalgebra ℂ A, p ∈ M → q ∈ M →
    F semicircleComplexCoordinate ∈ M → u ∈ close τ M

theorem exists_polar (h : Pair p q)
    (hp : p * F semicircleComplexCoordinate = F semicircleComplexCoordinate * q)
    (hq : q * F semicircleComplexCoordinate = F semicircleComplexCoordinate * p)
    (data : Data τ F r) (c : WickLimit.Complete τ) :
    ∃ u : A, Polar τ F p q u := by
  have idm : r*r = r := by
    rw [add_mul,mul_add,mul_add,h.pp,h.qq,h.pq,h.qp,add_zero,zero_add]
  have comm (f : D) : r*F f = F f*r := (mirror F hp hq f).1
  have supp (n : ℕ) : r*V n = V n := by rw [SignLimit.seq,← mul_assoc,idm]
  have adj (n : ℕ) : star (V n) = V n := by
    rw [SignLimit.seq,star_mul,star_add,h.adjp,h.adjq,← map_star,← map_star,SignApprox.adj,comm]
  have swap (n : ℕ) : p*V n = V n*q := by
    have e : flip (res (approx n)) = -res (approx n) := by
      apply ContinuousMap.ext
      intro t
      exact SignApprox.odd n t.val
    rw [SignLimit.seq,← mul_assoc,mul_add,h.pp,h.pq,add_zero,
      (cuts F hp hq _).2 e,comm,mul_assoc,add_mul,h.pq,h.qq,zero_add]
  obtain ⟨u,_,lim⟩ := c V ‖r‖ (norm_nonneg _) (SignLimit.bound F r) (cauchy τ F r data)
  have a : Tendsto (fun n => J (V n)) atTop (𝓝 (J u)) := by simpa using lim 1
  have left (b : A) : Tendsto (fun n => J (b*V n)) atTop (𝓝 (J (b*u))) :=
    CircleProduct.times τ (fun _ => le_rfl) (a := fun _ => b)
      (x := b) tendsto_const_nhds a
  have uniq {f : ℕ → _} {x y : A}
      (b : Tendsto f atTop (𝓝 (J x))) (d : Tendsto f atTop (𝓝 (J y))) : x = y :=
    traceHilbertInclusion_injective _ (tendsto_nhds_unique b d)
  refine ⟨u,⟨?_,?_,?_,?_,?_,uniq (lim (F magnitude)) (timesAbs τ F r data),?_⟩⟩
  · apply uniq (CircleProduct.adjoint τ a)
    simpa only [adj] using a
  · apply uniq (CircleProduct.times τ (SignLimit.bound F r) a a)
    have right (n : ℕ) : V n*r = V n := by
      rw [SignLimit.seq,mul_assoc,← comm,← mul_assoc,idm]
    have e (n : ℕ) : V n*V n = V n * F (res (approx n)) := by
      conv_lhs => rhs; unfold SignLimit.seq
      rw [← mul_assoc,right]
    simp_rw [e]
    exact squares τ F r data
  · apply uniq (left p)
    simpa only [swap] using lim q
  · apply uniq (left r)
    simpa only [supp] using a
  · intro f
    apply uniq (lim (F f))
    have eq (n : ℕ) : V n*F f = F f*V n := by
      rw [SignLimit.seq,mul_assoc,← map_mul,mul_comm _ f,map_mul,← mul_assoc,comm,mul_assoc]
    simp_rw [eq]
    exact left (F f)
  · intro M m k g
    apply (BoundedClosure.mem τ M).mpr
    apply isClosed_closure.mem_of_tendsto a
    refine .of_forall fun n => (BoundedClosure.mem τ M).mp ?_
    exact (BoundedClosure.algebra τ M).mul_mem
      (BoundedClosure.inc τ M (M.add_mem m k))
      (WickJoint.normClose τ M (EdgeRecovery.belongs F M g _))

end
end Microstates.SignPolar
