import Microstates.BoundedModel
import Mathlib.Analysis.Matrix.Order

/-! A single bounded polynomial approximant for a prescribed tolerance. -/
namespace Microstates.ClippedModel
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder
open MatrixTuple PolynomialModel PolynomialClip TracialAction BoundedModel
  TraceClip UniformLift Polynomial
noncomputable section

variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {n : ℕ} {M : ℕ → ℕ} {X : Fin n → A} {S : ℕ → A} {x : ∀ k, Space n (M k)}
    {s : ∀ k, ℕ → selfAdjoint (Mat (M k))} {R : ℝ} {φ : A →ₚ[ℂ] ℂ}

def core (φ : A →ₚ[ℂ] ℂ) (X : Fin n → A) (S : ℕ → A) : Set φ.GNS :=
  closure (embed φ '' (Algebra.adjoin ℂ (Set.range X ∪ Set.range S) : Set A))

omit [PartialOrder A] [StarOrderedRing A] in
theorem hermitian_pair (hx : ∀ i, IsSelfAdjoint (X i)) (hs : ∀ j, IsSelfAdjoint (S j))
    {a : A} (ha : a ∈ Algebra.adjoin ℂ (Set.range X ∪ Set.range S)) :
    ∃ b : ∀ k, selfAdjoint (Mat (M k)), JointTrace.paired (model X S x s)
      ((2 : ℂ)⁻¹ • (a + star a)) (fun k => (b k).val) := by
  obtain ⟨v,hv⟩ := lift x s ha
  have hb (k : ℕ) : IsSelfAdjoint ((2 : ℂ)⁻¹ • (v k + star (v k))) := by
    unfold IsSelfAdjoint
    simp [star_smul,add_comm]
  refine ⟨fun k => ⟨_,hb k⟩,?_⟩
  exact (model X S x s).smul_mem (add_mem hv (BoundedModel.star_mem hx hs hv)) (2 : ℂ)⁻¹

local instance matCStar (N : ℕ) : CStarAlgebra (Mat N) where

theorem matrix_bound {r C δ : ℝ} {p : Polynomial ℝ} (hp : good r C δ p)
    (hd : 0 ≤ δ) (hr : 0 ≤ r) {N : ℕ} (v : selfAdjoint (Mat N)) (hv : ‖v.val‖ ≤ C) :
    ‖aeval v.val p‖ ≤ r + δ :=
  PolynomialClip.bounded hp hd hr (show IsSelfAdjoint v.val from v.property) hv

theorem matrix_sa {N : ℕ} (v : selfAdjoint (Mat N)) (p : Polynomial ℝ) :
    IsSelfAdjoint (aeval v.val p) :=
  selfadjoint (show IsSelfAdjoint v.val from v.property) p

set_option maxHeartbeats 400000 in
theorem approx {Rin : ℝ} (hφ : φ 1 = 1) (htr : ∀ a b, φ (a*b) = φ (b*a))
    (hx : ∀ i, IsSelfAdjoint (X i)) (hs : ∀ j, IsSelfAdjoint (S j))
    (hi : Improves φ.toLinearMap X S Rin M x s)
    {y : A} (hy : IsSelfAdjoint y) (hn : ‖y‖ < R) (hc : embed φ y ∈ core φ X S)
    {ε : ℝ} (he : 0 < ε) :
    ∃ (a : A) (b : ∀ k, selfAdjoint (Mat (M k))),
      JointTrace.paired (model X S x s) a (fun k => (b k).val) ∧
      IsSelfAdjoint a ∧ ‖a‖ ≤ R ∧ (∀ k, ‖(b k).val‖ ≤ R) ∧
      dist (embed φ a) (embed φ y) < ε := by
  obtain ⟨_,⟨u,hu,rfl⟩,hnear⟩ := Metric.mem_closure_iff.mp hc (ε/2) (by positivity)
  obtain ⟨v,hv⟩ := hermitian_pair (x := x) (s := s) hx hs hu
  let w := (2 : ℂ)⁻¹ • (u + star u)
  have hw : IsSelfAdjoint w := by simp [w,IsSelfAdjoint,star_smul,add_comm]
  obtain ⟨C,hC⟩ := BoundedModel.bounded (z := (w,fun k => (v k).val)) hi hv
  let δ := min (ε/2) (R-‖y‖)
  have hd : 0 < δ := lt_min (by positivity) (sub_pos.mpr hn)
  obtain ⟨p,hp⟩ := exists_good ‖y‖ (max C ‖w‖) hd
  have hmax : ‖y‖ + δ ≤ R := by linarith [show δ ≤ R-‖y‖ from min_le_right _ _]
  refine ⟨aeval w p,fun k => ⟨aeval (v k).val p,matrix_sa (v k) p⟩, polynomial hv p,
    selfadjoint hw p, (PolynomialClip.bounded hp hd.le (norm_nonneg _) hw (le_max_right _ _)).trans hmax,
    fun k => (matrix_bound hp hd.le (norm_nonneg _) (v k)
      ((hC k).trans (le_max_left _ _))).trans hmax,?_⟩
  rw [dist_eq_norm, ← map_sub]
  have h₁ := (embed_norm_le φ hφ _).trans (near hp hd.le hw (le_max_right _ _))
  have h₂ := selfAdjointClip_traceL2_le φ htr ‖y‖ y w hy hw le_rfl
  have h₃ : ‖embed φ (w-y)‖ < ε/2 := by
    rw [map_sub, norm_sub_rev]
    exact (ComplexRows.contract φ htr y u hy).trans_lt (by rwa [dist_eq_norm] at hnear)
  rw [show aeval w p - y = (aeval w p - selfAdjointClip ‖y‖ w) +
    (selfAdjointClip ‖y‖ w - y) by abel, map_add]
  exact (norm_add_le _ _).trans_lt (by linarith [show δ ≤ ε/2 from min_le_left _ _])

end
end Microstates.ClippedModel
