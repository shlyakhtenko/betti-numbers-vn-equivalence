import Microstates.Repack

namespace Microstates.DiagonalMap
open CStarAbsorption Repack
open scoped ComplexOrder Classical
noncomputable section
variable {I A C : Type} [Fintype I] [CStarAlgebra A] [CStarAlgebra C]
    (p : I → A)

def expand (f : I → ℂ) := ∑ i, f i • p i

theorem cut (h : Blocks p) (f : I → ℂ) (i : I) :
    p i * expand p f = f i • p i := by
  rw [expand,Finset.mul_sum,Finset.sum_eq_single i]
  · rw [mul_smul_comm,h.idem]
  · intro j _ ne
    rw [mul_smul_comm,h.orth i j ne.symm,smul_zero]
  · simp

def embed (h : Blocks p) (one : ∑ i, p i = 1) : (I → ℂ) →⋆ₐ[ℂ] A where
  toFun := expand p
  map_zero' := by simp [expand]
  map_one' := by simpa [expand] using one
  map_add' f g := by simp [expand,add_smul,Finset.sum_add_distrib]
  map_mul' f g := by
    change _ = expand p f * expand p g
    change ∑ i, (f*g) i • p i = (∑ i, f i • p i) * expand p g
    rw [Finset.sum_mul]
    simp only [smul_mul_assoc,cut p h,smul_smul,Pi.mul_apply]
  commutes' c := by
    change ∑ i, c • p i = _
    rw [← Finset.smul_sum,one,Algebra.smul_def,mul_one]
  map_star' f := by simp [expand,star_sum,star_smul,h.adj]

def atom (i : I) : I → ℂ := fun j => if j = i then 1 else 0

theorem hits (h : Blocks p) (one : ∑ i, p i = 1) (i : I) :
    embed p h one (atom i) = p i := by
  change expand p (atom i) = _
  simp [expand,atom,ite_smul]

theorem decompose (e : C ≃⋆ₐ[ℂ] (I → ℂ)) (x : C) :
    x = ∑ i, e x i • e.symm (atom i) := by
  apply e.injective
  change e x = e (∑ i, e x i • e.symm (atom i))
  simp only [map_sum,map_smul,StarAlgEquiv.apply_symm_apply]
  funext i
  simp [Pi.smul_apply,Finset.sum_apply,atom,smul_eq_mul]

variable [PartialOrder C] [StarOrderedRing C]
theorem weights (e : C ≃⋆ₐ[ℂ] (I → ℂ)) (γ : FaithfulTracialState C) :
    ∃ w : I → ℝ, (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧
      ∀ x, γ.positiveMap x = ∑ i, e x i * (w i : ℂ) := by
  let q := fun i => e.symm (atom i)
  have proj (i : I) : star (q i) * q i = q i := by
    apply e.injective
    change e (star (q i) * q i) = e (q i)
    simp only [q,map_mul,map_star,StarAlgEquiv.apply_symm_apply]
    funext j
    by_cases hj : j = i <;> simp [atom,hj]
  have pos (i : I) : 0 < γ.positiveMap (q i) := by
    have a : 0 ≤ γ.positiveMap (q i) :=
      γ.positiveMap.map_nonneg (by rw [← proj i]; exact star_mul_self_nonneg _)
    refine lt_of_le_of_ne a fun hz => ?_
    have t := γ.faithful (q i) (by rw [proj i,hz])
    have k := congrArg (fun y => e y i) t
    simp [q,atom] at k
  let w := fun i => (γ.positiveMap (q i)).re
  have re (i : I) : (w i : ℂ) = γ.positiveMap (q i) :=
    Complex.ext rfl (Complex.nonneg_iff.mp (pos i).le).2
  have formula (x : C) : γ.positiveMap x = ∑ i, e x i * (w i : ℂ) := by
    conv_lhs => rw [decompose e x]
    simp only [map_sum,map_smul,smul_eq_mul,re,q]
  refine ⟨w,fun i => (Complex.pos_iff.mp (pos i)).1,?_,formula⟩
  have r := formula 1
  rw [γ.normalized] at r
  apply Complex.ofReal_injective
  simpa using r.symm

end
end Microstates.DiagonalMap
