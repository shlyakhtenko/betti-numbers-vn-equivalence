import Microstates.SoficBlocks
import Microstates.LogModels

namespace Microstates.SoficDeterminant
open Filter Topology SoficNet SoficPairs SoficBlocks MatrixTuple PositiveMatrix FunctionalCutoff
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
variable {G : Type} [Group G] [DecidableEq G] {M : Models G} {n k : ℕ}

theorem models (M : Models G) (D : Matrix (Fin k) (Fin n) (MonoidAlgebra ℤ G)) :
    ∃ A : Rect M k n, ∀ i l, Match M (IntegralRows.evaluate (D i l)) (part A i l) := by
  choose a ha using fun i l => SoficPairs.model (M := M) (D i l)
  exact ⟨fun j => Matrix.of fun r s => a r.1 s.1 j r.2 s.2, ha⟩

omit [DecidableEq G] in
theorem normalized (B : Rect M n n) (j : Index G) :
    (M.N j : ℝ)⁻¹ * (B j).trace.re = ∑ i, (tr (part B i i j)).re := by
  simp only [tr,Matrix.trace,Matrix.diag_apply,part,Matrix.of_apply,
    Fintype.sum_prod_type,Complex.re_sum,Complex.div_natCast_re]
  simp only [div_eq_inv_mul, Finset.mul_sum]

variable {D : Matrix (Fin k) (Fin n) (MonoidAlgebra ℤ G)} {A : Rect M k n}
    (ha : ∀ i l, Match M (IntegralRows.evaluate (D i l)) (part A i l))

include ha in
theorem moments (p : ℕ) :
    Tendsto (fun j => (M.N j : ℝ)⁻¹ * (((A j)ᴴ * A j)^p).trace.re) atTop
      (𝓝 (∑ i, (⟪FoxSpectral.basis G n i,
        (gram (op D)^p) (FoxSpectral.basis G n i)⟫_ℂ).re)) := by
  simp_rw [normalized (M := M) (fun j => ((A j)ᴴ * A j)^p)]
  refine tendsto_finsetSum _ fun i _ => ?_
  rw [← SoficGram.diagonal]
  exact Complex.continuous_re.continuousAt.tendsto.comp (SoficPairs.limit (powers ha p i i))

include ha in
theorem integer (j : Index G) :
    ∃ B : Matrix (Fin n × Fin (M.N j)) (Fin n × Fin (M.N j)) ℤ,
      B.map (Int.castRingHom ℂ) = (A j)ᴴ * A j := by
  choose b hb using fun (r s : Fin n × Fin (M.N j)) =>
    SoficPairs.integral (SoficBlocks.square ha r.1 s.1) j r.2 s.2
  refine ⟨Matrix.of b,?_⟩
  ext r s
  exact hb r s

theorem logIntegrable (hs : Sofic.IsSofic G) : FoxSpectral.LogIntegrable G := by
  obtain ⟨M⟩ := exists_models hs
  intro n k D
  obtain ⟨A,hA⟩ := models M D
  exact LogModels.gram (L := atTop) (op D) (FoxSpectral.basis G n)
    (fun j => (A j)ᴴ * A j) (fun j => Matrix.posSemidef_conjTranspose_mul_self _)
    (integer hA) (fun j => (M.N j : ℝ)⁻¹) (fun j => by positivity) (moments hA)

end
end Microstates.SoficDeterminant
