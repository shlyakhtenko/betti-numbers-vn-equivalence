import Microstates.CornerLift

namespace Microstates.FrameSequence
open MatrixTuple MatrixFlatten JointTrace JointSequence PolynomialModel ModelBlocks
  MatrixCut CompressedColumns CornerChart BlockDecode Filter Topology MicrostateProfile
  CornerSequence CornerMoments RectangularDefect FrameCoding FrameIntertwiner
  OrbitInvariant OrbitRate UniformLift
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder
noncomputable section
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    {B C : Type} [CStarAlgebra B] [CStarAlgebra C] [Nontrivial C]
    [PartialOrder B] [StarOrderedRing B]
    {p q : A} (D : Chart B A p) (E : Chart C A q) {n r m l K : ℕ} [NeZero n]
    (v : Fin n → A) (u : Fin r → A)
    (vp : ∀ i, v i*p = v i) (vq : ∀ i, q*v i = v i) (vs : ∑ i, v i*star (v i) = q)
    (up : ∀ a, p*u a = u a) (uq : ∀ a, u a*q = u a) (us : ∑ a, u a*star (u a) = p)
    {φ : B →ₚ[ℂ] ℂ} {σ : C →ₗ[ℂ] ℂ} {X : Fin l → B} {Y : Fin m → C}

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 120000

include up uq us in
theorem transfer (h1 : φ 1 = 1) (ht : ∀ x y, φ (x*y) = φ (y*x))
    (hx : ∀ i, IsSelfAdjoint (X i)) (hg : Generates φ X)
    (hy : ∀ i, IsSelfAdjoint (Y i)) (a b : Fin l → Fin r → Fin r → Fin m)
    (he : ∀ i j k, Y (a i j k) + Complex.I • Y (b i j k) = forward E D u (X i) j k)
    (hn : 0 < ‖mass (FrameRange.chart D E v vp vq vs) φ.toLinearMap 1‖)
    (hr : 2 ≤ (r:ℝ)*‖mass (FrameRange.chart D E v vp vq vs) φ.toLinearMap 1‖)
    (hs : ∀ y, σ y = mass (FrameRange.chart D E v vp vq vs) φ.toLinearMap y /
      mass (FrameRange.chart D E v vp vq vs) φ.toLinearMap 1)
    (hb : ∀ s : ℝ, Bounded σ (CornerCutoff.enlarge Y s)) :
    Bounded φ.toLinearMap X := by
  let H := FrameRange.chart D E v vp vq vs
  let P := forward D E v 1
  let S := Set.range (fun i : Fin n × Fin n => P i.1 i.2) ∪
    Set.range (fun i : Fin r × Fin n => column D v u i.1 i.2) ∪
    Set.range (fun i : Fin m × Fin n × Fin n => H.inc (Y i.1) i.2.1 i.2.2)
  have hf : S.Finite := ((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)
  obtain ⟨R,_,hR⟩ := JointSequence.uniform h1 ht hx hg hf
  obtain ⟨K,hK⟩ := exists_nat_gt ‖mass H φ.toLinearMap 1‖
  have hk : 1 ≤ K := by exact_mod_cast hn.trans hK
  have hr' : 1 ≤ r := by
    by_contra! h
    rw [show r = 0 by omega,Nat.cast_zero,zero_mul] at hr
    norm_num at hr
  refine CornerSequence.transfer _ _ _ _ _ hr' hk
    (BlockDecode.continuous (CornerLift.shift a) (CornerLift.shift b)) ?_ (hb (n*(n*R)))
  intro d hd t J M hm x hm'
  obtain ⟨f,T,hf',hn',ht',hw,hm''⟩ := hR M hm x hm'
  letI : ∀ i, NeZero ((M ∘ f) i) := fun i => ⟨(hn' i).ne'⟩
  have hP : IsStarProjection P := by
    constructor
    · change H.inc 1 * H.inc 1 = H.inc 1
      rw [← H.mul,one_mul]
    · change star (H.inc 1) = H.inc 1
      rw [← H.adj,star_one]
  have hT : ∀ i j, Has T (P i j) := by
    intro i j
    obtain ⟨z,hz,_⟩ := hm'' (P i j) (Or.inl (Or.inl ⟨(i,j),rfl⟩))
    exact ⟨z,hz⟩
  obtain ⟨L,c,hc⟩ := ModelProjection.realize ht' hP hT
  have hgood := ModelClosure.good ht'
  have hsub := ModelClosure.contains ht'
  have hcol : ∀ i j, Has (ModelClosure.close T) (column D v u i j) := by
    intro i j
    obtain ⟨z,hz,_⟩ := hm'' _ (Or.inl (Or.inr ⟨(i,j),rfl⟩))
    exact ⟨z,hsub hz⟩
  obtain ⟨W,hW,hi⟩ := FrameRecovery.construct D E v u vp vs up uq us hgood hc hcol
  have hY : ∀ i j k, Within (ModelClosure.close T) R (H.inc (Y i) j k) := by
    intro i j k
    obtain ⟨z,hz,hb'⟩ := hm'' _ (Or.inr ⟨(i,j,k),rfl⟩)
    exact ⟨z,hsub hz,hb'⟩
  have hz (i) : star (forward E D u (X i)) = forward E D u (X i) := by
    rw [← FrameCoding.adj E D u uq,(hx i).star_eq]
  obtain ⟨i,hh⟩ := CornerLift.realize H hgood hc (hm.comp hf') hn hr hK hs hy hY a b
    hz he (fun k => x (f k)) (C := Jung.cutoff X) (fun k => (hm' (f k)).1)
    W hW (fun i => hi _ _ (hsub (hw i))) hd t J
  exact ⟨f i,hh⟩

end
end Microstates.FrameSequence
