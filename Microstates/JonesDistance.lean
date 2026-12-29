import Microstates.ExpectationGram
import Microstates.CPGram
import Microstates.GramTrace
import Microstates.TraceDistance
import Microstates.DistanceTest

/-! The Jones projection estimate via its cyclic kernel. The kernel is the
squared trace norm of the conditional expectation applied entrywise to the
Gram matrix of V. This proof does not require a semifinite trace. -/

namespace Microstates.JonesDistance

open Laplacian TraceDistance
open scoped CStarAlgebra Matrix Microstates.ProductOrder
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

variable {G A : Type*} [Group G] [CStarAlgebra A]
  {τ : A →ₗ[ℂ] ℂ} {D : StarSubalgebra ℂ A} {E : A → A}
  {α : G → (A ≃⋆ₐ[ℂ] A)} {V : G → A} {μ : G → ℝ} {K : ℝ} {F : Finset G}

theorem quotient (hu : ∀ g, V g ∈ unitary A)
    (hv : ∀ g h, V (g * h) = V g * α g (V h)) (g h : G) :
    star (V g) * V h = α g (V (g⁻¹ * h)) := by
  have he := hv g (g⁻¹ * h)
  rw [mul_inv_cancel_left] at he
  exact (congrArg (star (V g) * ·) he).trans
    (by rw [← mul_assoc, (Unitary.mem_iff.mp (hu g)).1, one_mul])

theorem at_one (hu : ∀ g, V g ∈ unitary A)
    (hv : ∀ g h, V (g * h) = V g * α g (V h)) : V 1 = 1 := by
  apply (α 1).injective
  simpa only [inv_one, mul_one, (Unitary.mem_iff.mp (hu 1)).1, map_one]
    using (quotient hu hv 1 1).symm

theorem normalized (hp : ∀ x, 0 ≤ square τ x)
    (hu : ∀ g, V g ∈ unitary A) (hv : ∀ g h, V (g * h) = V g * α g (V h)) :
    distanceSq τ D (V 1) = 0 := by
  rw [at_one hu hv]
  apply le_antisymm _ (distanceSq_nonneg _ hp _)
  have hb : BddBelow (Set.range fun d : D => square τ (1 - d.val)) :=
    ⟨0, by rintro _ ⟨d,rfl⟩; exact hp _⟩
  exact (ciInf_le hb (1 : D)).trans (by simp [square])

theorem coefficient (hE : IsExpectation τ D E) (hp : ∀ x, 0 ≤ square τ x)
    (h1 : τ 1 = 1) (hα : ∀ g x, τ (α g x) = τ x)
    (hinv : ∀ g x, α g x ∈ D ↔ x ∈ D) (hu : ∀ g, V g ∈ unitary A)
    (hv : ∀ g h, V (g * h) = V g * α g (V h)) (g h : G) :
    1 - distanceSq τ D (V (g⁻¹ * h)) = square τ (E (star (V g) * V h)) := by
  rw [quotient hu hv, expectation_invariant hE hp _ (hα g) (hinv g),
    distanceSq_unitary hE hp h1 (hu _), sub_sub_cancel]

theorem kernel (hE : IsExpectation τ D E) (hp : ∀ x, 0 ≤ square τ x)
    (htr : ∀ x y, τ (x * y) = τ (y * x)) (h1 : τ 1 = 1)
    (hα : ∀ g x, τ (α g x) = τ x) (hinv : ∀ g x, α g x ∈ D ↔ x ∈ D)
    (hu : ∀ g, V g ∈ unitary A) (hv : ∀ g h, V (g * h) = V g * α g (V h))
    (hf : ∀ s : Finset G, ∃ Y : Matrix s s A,
      (Matrix.of fun g h => E (star (V g) * V h)).submatrix Subtype.val Subtype.val = Yᴴ * Y) :
    (Matrix.of fun g h => 1 - distanceSq τ D (V (g⁻¹ * h))).PosSemidef := by
  simp_rw [coefficient hE hp h1 hα hinv hu hv]
  exact GramTrace.posSemidef htr hp _ hf

/-- Lemma 3.3 for an inclusion equipped with a tracial CP expectation. -/
theorem estimate [PartialOrder A] [StarOrderedRing A] {P : A →CP A}
    (hs : Summable μ) (h : weighted μ ≤ K • generators F)
    (hP : IsExpectation τ D P) (hp : ∀ x, 0 ≤ square τ x)
    (htr : ∀ x y, τ (x * y) = τ (y * x)) (h1 : τ 1 = 1)
    (hα : ∀ g x, τ (α g x) = τ x) (hinv : ∀ g x, α g x ∈ D ↔ x ∈ D)
    (hu : ∀ g, V g ∈ unitary A) (hv : ∀ g h, V (g * h) = V g * α g (V h)) :
    (∀ g, distanceSq τ D (V g⁻¹) = distanceSq τ D (V g)) ∧
    Summable (fun g => μ g * distanceSq τ D (V g)) ∧
    (∑' g, μ g * distanceSq τ D (V g)) ≤ K * ∑ g ∈ F, distanceSq τ D (V g) :=
  DistanceTest.estimate hs h (fun g => distanceSq τ D (V g)) (normalized hp hu hv)
    (kernel hP hp htr h1 hα hinv hu hv (CPGram.factor P V))

/-- For a faithful trace the bimodule identities suffice. -/
theorem faithful (hD : IsClosed (D : Set A)) (hf : ∀ x, square τ x = 0 → x = 0)
    (hs : Summable μ) (h : weighted μ ≤ K • generators F)
    (hP : IsExpectation τ D E) (hp : ∀ x, 0 ≤ square τ x)
    (htr : ∀ x y, τ (x * y) = τ (y * x)) (h1 : τ 1 = 1)
    (hα : ∀ g x, τ (α g x) = τ x) (hinv : ∀ g x, α g x ∈ D ↔ x ∈ D)
    (hu : ∀ g, V g ∈ unitary A) (hv : ∀ g h, V (g * h) = V g * α g (V h)) :
    (∀ g, distanceSq τ D (V g⁻¹) = distanceSq τ D (V g)) ∧
    Summable (fun g => μ g * distanceSq τ D (V g)) ∧
    (∑' g, μ g * distanceSq τ D (V g)) ≤ K * ∑ g ∈ F, distanceSq τ D (V g) :=
  DistanceTest.estimate hs h (fun g => distanceSq τ D (V g)) (normalized hp hu hv)
    (kernel hP hp htr h1 hα hinv hu hv (ExpectationGram.factor hD hP hp hf V))

end Microstates.JonesDistance
