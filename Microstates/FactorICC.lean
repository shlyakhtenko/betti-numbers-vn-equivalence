import Microstates.StageFactor
import Microstates.RightCommutant
import Microstates.StageIdentification

namespace Microstates.FactorICC
open CStarAbsorption Complementation StageIdentification CanonicalTrace FreeICC
open scoped Classical
noncomputable section
variable {G : Type} [Group G]

local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)

set_option maxHeartbeats 1400000

theorem free (x : FreeGroup (Fin 2)) (hx : x ≠ 1) : (conjugates x).Infinite :=
  fun h => hx (FreeICC.trivial x (fun i => FreeICC.power h (FreeGroup.of i)))

def u (g : G) : Alg G := (regular G g).val

theorem prod (g h : G) : u (g*h) = u g * u h := by rw [u,map_mul]; rfl

theorem scalar (e : Iso G (FreeGroup (Fin 2))) (x : Alg G)
    (h : ∀ g, u g * x = x * u g) :
    x = (state G).positiveMap x • (1 : Alg G) := by
  have cent (a : Alg G) : a*x = x*a := by
    apply Subtype.ext
    exact RightCommutant.commute (groupVonNeumann_commutes_right a.property)
      (fun g => congrArg Subtype.val (h g))
  have hc : (e.e x).val ∈ (groupVonNeumannAlgebra (FreeGroup (Fin 2))).commutant := by
    apply VonNeumannAlgebra.mem_commutant_iff.mpr
    intro T hT
    have surj : Function.Surjective e.e := e.e.surjective
    obtain ⟨a,ha⟩ := surj ⟨T,hT⟩
    have hh := congrArg e.e (cent a)
    rw [map_mul,map_mul,ha] at hh
    exact congrArg (fun a : Alg (FreeGroup (Fin 2)) => a.val) hh
  have inj : Function.Injective e.e := e.e.injective
  apply inj
  have hsm (r : ℂ) (a : Alg G) : e.e (r • a) = r • e.e a := e.e.map_smul' r a
  rw [hsm,map_one]
  apply Subtype.ext
  have s := StageFactor.scalar free _ (e.e x).property hc
  rw [e.trace] at s
  exact s

def conj (x g : G) : conjugates x ≃ conjugates x where
  toFun y := ⟨g*y.val*g⁻¹,by
    obtain ⟨k,hk⟩ := y.property
    exact ⟨g*k,by simp only [← hk,mul_inv_rev,mul_assoc]⟩⟩
  invFun y := ⟨g⁻¹*y.val*g,by
    obtain ⟨k,hk⟩ := y.property
    exact ⟨g⁻¹*k,by simp only [← hk,mul_inv_rev,inv_inv,mul_assoc]⟩⟩
  left_inv y := Subtype.ext (by change g⁻¹*(g*y.val*g⁻¹)*g = _; simp [mul_assoc])
  right_inv y := Subtype.ext (by change g*(g⁻¹*y.val*g)*g⁻¹ = _; simp [mul_assoc])

theorem icc (e : Iso G (FreeGroup (Fin 2))) (x : G) (hx : x ≠ 1) :
    (conjugates x).Infinite := by
  intro hf
  letI := hf.fintype
  let a := ∑ y : conjugates x, u y.val
  have h (g : G) : u g * a = a * u g := by
    unfold a
    rw [Finset.mul_sum,Finset.sum_mul]
    refine Fintype.sum_equiv (conj x g) _ _ ?_
    intro y
    rw [← prod,← prod,show (conj x g y).val = g*y.val*g⁻¹ from rfl,inv_mul_cancel_right]
  let τ := (state G).positiveMap
  have tr (g : G) : τ (u g) = if g = 1 then 1 else 0 := character G g
  have hz : τ a = 0 := by
    unfold a
    rw [map_sum]
    apply Finset.sum_eq_zero
    rintro ⟨_,k,rfl⟩ _
    rw [tr,if_neg]
    simpa using hx
  have ha := scalar e a h
  change a = τ a • (1 : Alg G) at ha
  rw [hz,zero_smul] at ha
  let z : conjugates x := ⟨x,1,by simp⟩
  have he : τ (u x⁻¹ * a) = 1 := by
    unfold a
    rw [Finset.mul_sum,map_sum,Finset.sum_eq_single z]
    · rw [← prod,tr,if_pos (show x⁻¹*z.val = 1 from inv_mul_cancel x)]
    · intro y _ ne
      rw [← prod,tr,if_neg]
      exact fun eq => ne (Subtype.ext (eq_of_inv_mul_eq_one eq).symm)
    · simp
  rw [ha,mul_zero,map_zero] at he
  exact zero_ne_one he

end
end Microstates.FactorICC
