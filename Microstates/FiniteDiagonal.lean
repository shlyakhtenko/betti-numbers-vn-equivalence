import Microstates.FiniteMasa
import Microstates.DiagonalMap
import Mathlib.LinearAlgebra.Complex.Module

namespace Microstates.FiniteDiagonal
open Repack DiagonalMap CStarAbsorption
open scoped ComplexStarModule ComplexOrder Classical
noncomputable section
variable {A I : Type} [CStarAlgebra A] [Fintype I]

theorem minimal {D : StarSubalgebra ℂ A}
    (hd : Maximal (fun B : StarSubalgebra ℂ A => IsMulCommutative B) D)
    (p : A) (hp : p ∈ D) (pp : p*p = p) (adj : star p = p)
    (cut : ∀ b ∈ D, ∃ c : ℂ, p*b = c • p) (x : A) :
    ∃ c : ℂ, p*x*p = c • p := by
  letI : IsMulCommutative D := hd.1
  have f (y : selfAdjoint A) : ∃ c : ℂ, p*(y : A)*p = c • p := by
    have m : p*(y : A)*p ∈ D := by
      apply FiniteMasa.contains hd
      · rw [star_mul,star_mul,adj,y.property,mul_assoc]
      intro b hb
      obtain ⟨c,hc⟩ := cut b hb
      rw [mul_assoc p (y : A) p, mul_assoc, mul_assoc (y : A), hc,
        ← mul_assoc b p, ← setLike_mul_comm hp hb, hc, smul_mul_assoc,
        mul_smul_comm,mul_smul_comm]
    simpa only [← mul_assoc,pp] using cut _ m
  obtain ⟨a,ha⟩ := f (ℜ x)
  obtain ⟨b,hb⟩ := f (ℑ x)
  refine ⟨a + Complex.I * b,?_⟩
  conv_lhs => rw [← realPart_add_I_smul_imaginaryPart x]
  rw [mul_add,add_mul,mul_smul_comm,smul_mul_assoc,ha,hb,smul_smul,add_smul]

theorem split [FiniteDimensional ℂ A] :
    ∃ (J : Type) (_ : Fintype J) (p : J → A), Blocks p ∧ (∑ i, p i = 1) ∧
      (∀ i, p i ≠ 0) ∧ ∀ i x, ∃ c : ℂ, p i*x*p i = c • p i := by
  obtain ⟨D,hd⟩ := FiniteMasa.exists_max A
  obtain ⟨J,fin,⟨e⟩⟩ := FiniteMasa.diagonal D hd.1
  let l := D.subtype.comp (e.symm : (J → ℂ) →⋆ₐ[ℂ] D)
  let p := fun i => l (atom i)
  have h : Blocks p := by
    constructor
    · intro i
      dsimp only [p]
      rw [← map_mul]
      congr 1
      funext j
      by_cases hj : j = i <;> simp [atom,hj]
    · intro i j ne
      dsimp only [p]
      rw [← map_mul,← map_zero l]
      congr 1
      funext k
      by_cases hk : k = i
      · subst k; simp [atom,ne]
      · simp [atom,hk]
    · intro i
      dsimp only [p]
      rw [← map_star]
      congr 1
      funext j
      by_cases hj : j = i <;> simp [atom,hj]
  refine ⟨J,fin,p,h,?_,?_,?_⟩
  · have a : ∑ i : J, atom i = 1 := by
      funext j
      simp [Finset.sum_apply,atom]
    dsimp only [p]
    rw [← map_sum,a,map_one]
  · intro i hi
    have z : e.symm (atom i) = 0 := Subtype.ext hi
    have k := congrArg (fun y => e y i) z
    simp [atom] at k
  · intro i
    apply minimal hd _ (e.symm (atom i)).property (h.idem i) (h.adj i)
    intro b hb
    let y : D := ⟨b,hb⟩
    have r : p i*l (e y) = e y i • p i := by
      dsimp only [p]
      rw [← map_mul,← map_smul]
      congr 1
      funext j
      by_cases hj : j = i <;> simp [atom,hj]
    refine ⟨e y i,?_⟩
    change p i * (e.symm (e y) : D).val = _ at r
    rw [e.symm_apply_apply] at r
    exact r

end
end Microstates.FiniteDiagonal
