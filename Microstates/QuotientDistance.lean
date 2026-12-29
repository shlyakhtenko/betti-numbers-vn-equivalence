import Microstates.StochasticRecovery

namespace Microstates.QuotientDistance

open Laplacian TraceDistance TraceProjection
open scoped CStarAlgebra Matrix Microstates.ProductOrder
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1000000

variable {G A : Type*} [Group G] [CStarAlgebra A]
  {τ : A →ₗ[ℂ] ℂ} {D : StarSubalgebra ℂ A} {E : A → A}
  {V : G → A} {μ : G → ℝ} {K : ℝ} {F : Finset G}

def Law (τ : A →ₗ[ℂ] ℂ) (D : StarSubalgebra ℂ A) (V : G → A) : Prop :=
  ∀ g h, distanceSq τ D (star (V g) * V h) = distanceSq τ D (V (g⁻¹ * h))

variable (ht : FaithfulTrace τ) (hE : IsExpectation τ D E)
    (hu : ∀ g, V g ∈ unitary A) (hv : Law τ D V)

include ht hE hu hv

theorem coefficient (g h : G) :
    1 - distanceSq τ D (V (g⁻¹ * h)) = square τ (E (star (V g) * V h)) := by
  rw [← hv g h, distanceSq_unitary hE ht.nonneg ht.one
    (mul_mem (Unitary.star_mem (hu g)) (hu h)), sub_sub_cancel]

theorem identity : V 1 ∈ D := by
  have he := hv 1 1
  rw [inv_one, one_mul, (Unitary.mem_iff.mp (hu 1)).1] at he
  exact (distanceSq_eq_zero_iff hE ht.nonneg ht.faithful _).mp
    (he.symm.trans ((distanceSq_eq_zero_iff hE ht.nonneg ht.faithful _).mpr D.one_mem))

theorem estimate (hD : IsClosed (D : Set A)) (hs : Summable μ)
    (h : weighted μ ≤ K • generators F) :
    (∀ g, distanceSq τ D (V g⁻¹) = distanceSq τ D (V g)) ∧
    Summable (fun g => μ g * distanceSq τ D (V g)) ∧
    (∑' g, μ g * distanceSq τ D (V g)) ≤ K * ∑ g ∈ F, distanceSq τ D (V g) := by
  refine DistanceTest.estimate hs h (fun g => distanceSq τ D (V g))
    ((distanceSq_eq_zero_iff hE ht.nonneg ht.faithful _).mpr (identity ht hE hu hv)) ?_
  simp_rw [coefficient ht hE hu hv]
  exact GramTrace.posSemidef ht.trace ht.nonneg _
    (ExpectationGram.factor hD hE ht.nonneg ht.faithful V)

theorem propagate (hgen : Subgroup.closure (F : Set G) = ⊤)
    (hsym : ∀ g ∈ F, g⁻¹ ∈ F) (hz : ∀ g ∈ F, distanceSq τ D (V g) = 0)
    (g : G) : V g ∈ D := by
  have hg : g ∈ Subgroup.closure (F : Set G) := by rw [hgen]; exact Subgroup.mem_top _
  have hm (x : G) (hx : x ∈ F) : V x ∈ D :=
    (distanceSq_eq_zero_iff hE ht.nonneg ht.faithful _).mp (hz x hx)
  refine Subgroup.closure_induction'' (p := fun x _ => V x ∈ D)
    hm (fun x hx => hm _ (hsym x hx)) (identity ht hE hu hv) ?_ hg
  intro x y _ _ hx hy
  have he := hv x (x*y)
  rw [inv_mul_cancel_left] at he
  have hxy := (distanceSq_eq_zero_iff hE ht.nonneg ht.faithful _).mp
    (he.trans ((distanceSq_eq_zero_iff hE ht.nonneg ht.faithful _).mpr hy))
  have h := D.mul_mem hx hxy
  rw [← mul_assoc, (Unitary.mem_iff.mp (hu x)).2, one_mul] at h
  exact h

end Microstates.QuotientDistance
