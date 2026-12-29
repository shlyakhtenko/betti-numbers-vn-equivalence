import Microstates.FrameTuple

namespace Microstates.FrameOrbit
open MatrixTuple MatrixFlatten JointTrace JointSequence PolynomialModel ModelBlocks
  MatrixCut CompressedColumns CornerChart BlockDecode Filter Topology MicrostateProfile
  CornerSequence CornerMoments RectangularDefect FrameCoding FrameIntertwiner
  OrbitInvariant OrbitRate UniformLift
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder
noncomputable section
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    {B C : Type} [CStarAlgebra B] [CStarAlgebra C] [Nontrivial C]
    [PartialOrder B] [StarOrderedRing B]
    {p q : A} (D : Chart B A p) (E : Chart C A q) {n r m l K : ℕ}
    (v : Fin n → A) (u : Fin r → A)
    (vp : ∀ i, v i*p = v i) (vq : ∀ i, q*v i = v i) (vs : ∑ i, v i*star (v i) = q)
    (up : ∀ a, p*u a = u a) (uq : ∀ a, u a*q = u a) (us : ∑ a, u a*star (u a) = p)
    {φ : B →ₚ[ℂ] ℂ} {σ : C →ₗ[ℂ] ℂ} {X : Fin l → B} {Z : Fin m → C} [PartialOrder C] [StarOrderedRing C] {ψ : C →ₚ[ℂ] ℂ}

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 120000

include up uq us in
theorem transfer (h1 : φ 1 = 1) (ht : ∀ x y, φ (x*y) = φ (y*x))
    (hx : ∀ i, IsSelfAdjoint (X i)) (hg : Generates φ X)
    (hz : ∀ i, IsSelfAdjoint (Z i)) (hgZ : Generates ψ Z)
    (hn : 0 < ‖mass (FrameRange.chart D E v vp vq vs) φ.toLinearMap 1‖)
    (hs : ∀ y, σ y = mass (FrameRange.chart D E v vp vq vs) φ.toLinearMap y /
      mass (FrameRange.chart D E v vp vq vs) φ.toLinearMap 1)
    (hb : ∀ {d : ℕ} (Y : Fin d → C), (∀ i, IsSelfAdjoint (Y i)) → Generates ψ Y →
      Bounded σ Y) : Bounded φ.toLinearMap X := by
  haveI : NeZero n := ⟨by
    intro he
    subst n
    simp [mass] at hn⟩
  obtain ⟨k,hk⟩ := exists_nat_gt (2 / ‖mass (FrameRange.chart D E v vp vq vs) φ.toLinearMap 1‖)
  let w : Fin (r+k) → A := Fin.append u (fun _ => 0)
  have wp (i) : p*w i = w i := by
    cases i using Fin.addCases <;> simp [w,up]
  have wq (i) : w i*q = w i := by
    cases i using Fin.addCases <;> simp [w,uq]
  have ws : ∑ i, w i*star (w i) = p := by
    rw [Fin.sum_univ_add]
    simp [w,us]
  obtain ⟨d,Y,hy,gy,a,b,he⟩ := FrameTuple.mark hz hgZ (fun i => forward E D w (X i))
  refine FrameSequence.transfer D E v w vp vq vs wp wq ws h1 ht hx hg hy a b he hn ?_ hs
    (fun s => hb _ (CornerCutoff.selfadj hy s) (gy s))
  exact ((div_lt_iff₀ hn).mp hk).le.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast Nat.le_add_left k r) hn.le)

end
end Microstates.FrameOrbit
