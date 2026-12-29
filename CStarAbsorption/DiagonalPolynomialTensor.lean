import CStarAbsorption.ReducedPolynomialCore
import CStarAbsorption.FiniteSupportCocycle

/-! # Diagonal tensors for finitely supported real cocycles -/
namespace CStarAbsorption

open MulOpposite
open scoped TensorProduct

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

theorem polynomialRegular_mul {G : Type*} [Group G] (g h : G) :
    polynomialRegular (g*h) = polynomialRegular g * polynomialRegular h := by
  apply Subtype.val_injective
  exact (regularElementMonoidHom G).map_mul g h

theorem polynomialRegular_one (G : Type*) [Group G] : polynomialRegular (1 : G) = 1 := by
  apply Subtype.val_injective
  exact (regularElementMonoidHom G).map_one

theorem polynomialRegular_star {G : Type*} [Group G] (g : G) :
    star (polynomialRegular g) = polynomialRegular g⁻¹ := by
  apply Subtype.val_injective
  exact regularElement_star g

noncomputable def diagonalPolynomialTensor (G : Type*) [Group G] :
    G →* CoarseTensor (reducedPolynomialCore G) where
  toFun g := polynomialRegular g ⊗ₜ[ℂ] op (polynomialRegular g⁻¹)
  map_one' := by simp [polynomialRegular_one, Algebra.TensorProduct.one_def]
  map_mul' g h := by
    rw [coarseTensor_mul (reducedPolynomialCore G),
      ← polynomialRegular_mul g h, ← polynomialRegular_mul h⁻¹ g⁻¹]
    simp only [mul_inv_rev]

theorem diagonalPolynomialTensor_dagger {G : Type*} [Group G] (g : G) :
    coarseDagger (reducedPolynomialCore G) (diagonalPolynomialTensor G g) =
      diagonalPolynomialTensor G g := by
  change coarseDagger _ (polynomialRegular g ⊗ₜ[ℂ] op (polynomialRegular g⁻¹)) = _
  simp [coarseDagger_tmul, polynomialRegular_star, diagonalPolynomialTensor]

noncomputable def finiteDiagonalTensor (G : Type*) [Group G] :
    (G →₀ ℝ) →ₗ[ℝ] CoarseTensor (reducedPolynomialCore G) :=
  Finsupp.linearCombination ℝ (diagonalPolynomialTensor G)

theorem finiteDiagonalTensor_single {G : Type*} [Group G] (g : G) (a : ℝ) :
    finiteDiagonalTensor G (Finsupp.single g a) = a • diagonalPolynomialTensor G g := by
  simp [finiteDiagonalTensor]

attribute [irreducible] diagonalPolynomialTensor finiteDiagonalTensor

theorem finiteRegularAction_single {G : Type*} [Group G] (g h : G) (a : ℝ) :
    finiteRegularAction G g (Finsupp.single h a) = Finsupp.single (g*h) a := by
  classical
  ext k
  simp only [finiteRegularAction_apply, Finsupp.single_apply]
  congr 1
  exact propext (eq_inv_mul_iff_mul_eq)

theorem finiteDiagonalTensor_translate {G : Type*} [Group G] (g : G) (x : G →₀ ℝ) :
    finiteDiagonalTensor G (finiteRegularAction G g x) =
      diagonalPolynomialTensor G g * finiteDiagonalTensor G x := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, mul_add]
  | single h a =>
    exact (congrArg (finiteDiagonalTensor G) (finiteRegularAction_single g h a)).trans
      ((finiteDiagonalTensor_single (g*h) a).trans
        ((congrArg (fun U : CoarseTensor (reducedPolynomialCore G) => a • U)
          ((diagonalPolynomialTensor G).map_mul g h)).trans
          ((mul_smul_comm a (diagonalPolynomialTensor G g) (diagonalPolynomialTensor G h)).symm.trans
            (congrArg (fun U => diagonalPolynomialTensor G g * U)
              (finiteDiagonalTensor_single h a).symm))))

theorem finiteDiagonalTensor_dagger {G : Type*} [Group G] (x : G →₀ ℝ) :
    coarseDagger (reducedPolynomialCore G) (finiteDiagonalTensor G x) = finiteDiagonalTensor G x := by
  classical
  induction x using Finsupp.induction_linear with
  | zero =>
    exact (congrArg (coarseDagger (reducedPolynomialCore G)) (map_zero (finiteDiagonalTensor G))).trans
      ((map_zero (coarseDagger (reducedPolynomialCore G))).trans (map_zero (finiteDiagonalTensor G)).symm)
  | add x y hx hy => simp only [map_add, hx, hy]
  | single h a =>
    have hs : coarseDagger (reducedPolynomialCore G) (a • diagonalPolynomialTensor G h) =
        a • coarseDagger (reducedPolynomialCore G) (diagonalPolynomialTensor G h) := by
      change coarseDagger _ ((a : ℂ) • diagonalPolynomialTensor G h) =
        (a : ℂ) • coarseDagger _ (diagonalPolynomialTensor G h)
      exact (map_smulₛₗ (coarseDagger (reducedPolynomialCore G)) (a : ℂ)
        (diagonalPolynomialTensor G h)).trans
          (congrArg (fun c : ℂ => c • coarseDagger (reducedPolynomialCore G)
            (diagonalPolynomialTensor G h)) (Complex.conj_ofReal a))
    exact (congrArg (coarseDagger (reducedPolynomialCore G)) (finiteDiagonalTensor_single h a)).trans
      (hs.trans ((congrArg (fun U : CoarseTensor (reducedPolynomialCore G) => a • U)
        (diagonalPolynomialTensor_dagger h)).trans (finiteDiagonalTensor_single h a).symm))

theorem finiteDiagonalTensor_mul_skew {G : Type*} [Group G] (x : G →₀ ℝ)
    (K : CoarseTensor (reducedPolynomialCore G))
    (hK : coarseDagger (reducedPolynomialCore G) K = -K) :
    coarseDagger (reducedPolynomialCore G) (finiteDiagonalTensor G x * K) =
      -(finiteDiagonalTensor G x * K) := by
  have hn : finiteDiagonalTensor G x * (-K) = -(finiteDiagonalTensor G x * K) :=
    mul_neg (finiteDiagonalTensor G x) K
  exact (coarseDagger_mul (reducedPolynomialCore G) (finiteDiagonalTensor G x) K).trans
    ((congrArg₂ (fun U V : CoarseTensor (reducedPolynomialCore G) => U*V)
      (finiteDiagonalTensor_dagger x) hK).trans hn)

theorem finiteDiagonalTensor_cocycle {ι : Type*} (v : ι → FreeGroup ι →₀ ℝ)
    (g h : FreeGroup ι) :
    finiteDiagonalTensor (FreeGroup ι) (finiteSupportFreeCocycle v (g*h)) =
      finiteDiagonalTensor (FreeGroup ι) (finiteSupportFreeCocycle v g) +
      diagonalPolynomialTensor (FreeGroup ι) g *
        finiteDiagonalTensor (FreeGroup ι) (finiteSupportFreeCocycle v h) := by
  exact (congrArg (finiteDiagonalTensor (FreeGroup ι)) (finiteSupportFreeCocycle_mul v g h)).trans
    ((map_add (finiteDiagonalTensor (FreeGroup ι)) _ _).trans
      (congrArg (fun U => finiteDiagonalTensor (FreeGroup ι) (finiteSupportFreeCocycle v g) + U)
        (finiteDiagonalTensor_translate g (finiteSupportFreeCocycle v h))))

end CStarAbsorption
