import Microstates.VelocityModule
import Microstates.DiagonalOrbit
import Mathlib.Tactic.Module

namespace Microstates.VelocityPair
open TracialAction RightAction RowOrbit DiagonalOrbit DiagonalNoise Complementation
open scoped ComplexOrder
noncomputable section
variable {H : Type*} [AddCommGroup H] [Module ℂ H] {m : ℕ}

def parts (z w : Fin m → H) : Fin (m+m) → H :=
  Fin.append (fun i => (1/2 : ℂ) • (z i + w i))
    (fun i => (-Complex.I/2 : ℂ) • (z i - w i))

theorem recover (z w : Fin m → H) (i : Fin m) :
    parts z w (Fin.castAdd m i) + Complex.I • parts z w (Fin.natAdd m i) = z i := by
  rw [parts, Fin.append_left, Fin.append_right, smul_smul]
  rw [show Complex.I * (-Complex.I / 2) = 1/2 by
    rw [← mul_div_assoc,mul_neg,Complex.I_mul_I,neg_neg]]
  module

theorem mem (K : Submodule ℂ H) {z w : Fin m → H}
    (hz : ∀ i, z i ∈ K) (hw : ∀ i, w i ∈ K) (j) : parts z w j ∈ K := by
  cases j using Fin.addCases with
  | left i =>
    rw [parts, Fin.append_left]
    exact K.smul_mem _ (K.add_mem (hz i) (hw i))
  | right i =>
    rw [parts, Fin.append_right]
    exact K.smul_mem _ (K.sub_mem (hz i) (hw i))

variable {G A : Type} [Group G] [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (φ : A →ₚ[ℂ] ℂ) (ht : ∀ a b, φ (a*b) = φ (b*a))
  (u : G →* A) (s : Fin m → G) (D : Fin m → φ.GNS)

def Z (i : Fin m) := Complex.I • op φ ht (u (s i)) (D i)
def adjZ (i : Fin m) := (-Complex.I) • φ.gnsStarAlgHom (u (s i)⁻¹) (D i)
def velocity := parts (Z φ ht u s D) (adjZ φ u s D)

variable {n : ℕ} (X : Fin n → A) (hx : ∀ i, IsSelfAdjoint (X i))
  (gen : ∀ g, u g ∈ Algebra.adjoin ℂ (Set.range X))

include hx gen in
theorem contains (i : Fin m) : D i ∈ bimodule φ ht X (velocity φ ht u s D) := by
  let V := velocity φ ht u s D
  let K := bimodule φ ht X V
  have h (j) : V j ∈ K := VelocityModule.generator φ ht X V hx j
  have z : Z φ ht u s D i ∈ K := by
    rw [← recover (Z φ ht u s D) (adjZ φ u s D) i]
    exact K.add_mem (h _) (K.smul_mem _ (h _))
  have a := (VelocityModule.stable φ ht X V hx (gen (s i)⁻¹) _ z).2
  have one : op φ ht 1 = 1 := by simpa using VelocityModule.op_scalar φ ht 1
  rw [Z, map_smul, ← ContinuousLinearMap.mul_apply, ← op_mul, ← map_mul u,
    mul_inv_cancel, map_one, one, ContinuousLinearMap.one_apply] at a
  have b := K.smul_mem (-Complex.I) a
  rwa [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] at b

include hx gen in
theorem forward {k : ℕ} (S : Fin k → φ.GNS) (hd : ∀ i, D i ∈ bimodule φ ht X S)
    (j) : velocity φ ht u s D j ∈ bimodule φ ht X S :=
  mem _ (fun i => Submodule.smul_mem _ _ (VelocityModule.stable φ ht X S hx
    (gen (s i)) _ (hd i)).2)
    (fun i => Submodule.smul_mem _ _ (VelocityModule.stable φ ht X S hx
      (gen (s i)⁻¹) _ (hd i)).1) j

end
end Microstates.VelocityPair
