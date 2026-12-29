import Microstates.CosetFibres
import Microstates.RegularCopy
import Microstates.StageIdentification
import Mathlib.GroupTheory.Complement

namespace Microstates.SubgroupCopy
open Complementation StageIdentification RegularCopy CosetFibres CanonicalTrace
open scoped Classical
noncomputable section
variable {G H I : Type} [Group G] [Group H] (f : G →* H)

theorem intertwine (e : G × I ≃ H) (he : ∀ g k i, e (g*k,i) = f g * e (k,i)) (g : G) :
    regularMap (equiv e) (leftRegularOperator g) = leftRegularOperator (f g) := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext h
  obtain ⟨⟨k,i⟩,rfl⟩ := e.surjective h
  rw [copy_apply,apply_pair]
  change x (e (g⁻¹*k,i)) = x ((f g)⁻¹ * e (k,i))
  rw [he,map_inv]

theorem vector (e : G × I ≃ H) (i : I) (he : ∀ g, e (g,i) = f g)
    (hf : Function.Injective f) :
    (equiv e).symm (groupDelta (1 : H)) i = groupDelta (1 : G) := by
  apply lp.ext
  funext g
  change groupDelta (1 : H) (e (g,i)) = groupDelta (1 : G) g
  rw [he]
  by_cases hg : g = 1
  · subst g
    rw [map_one]
    simp [groupDelta_eq_single]
  · have ne : f g ≠ 1 := fun h => hg (hf (h.trans (map_one f).symm))
    simp [groupDelta_eq_single,hg,ne]

theorem embedding (hf : Function.Injective f) :
    ∃ θ : Alg G →⋆ₐ[ℂ] Alg H, Function.Injective θ ∧
      (∀ a, groupVectorFunctional (θ a).val = groupVectorFunctional a.val) ∧
      ∀ g, θ (regular G g).val = (regular H (f g)).val := by
  obtain ⟨T,hT,ho⟩ := f.range.exists_isComplement_right 1
  let i : T := ⟨1,ho⟩
  letI : Nonempty T := ⟨i⟩
  let u : G ≃ f.range := (MonoidHom.ofInjective hf).toEquiv
  let e : G × T ≃ H := (u.prodCongr (Equiv.refl T)).trans hT.equiv.symm
  have val (g : G) (t : T) : e (g,t) = f g * t.val := rfl
  have he (g) : e (g,i) = f g := mul_one _
  have eq := intertwine f e (fun g k t => by rw [val,val,map_mul,mul_assoc])
  have mem (g) : regularMap (equiv e) (leftRegularOperator g) ∈ groupVonNeumannAlgebra H := by
    rw [eq]
    exact leftRegularOperator_mem_groupVonNeumann _
  refine ⟨RegularCopy.embedding (equiv e) mem,embedding_injective _ _,?_,
    fun g => Subtype.ext (eq g)⟩
  intro a
  change groupVectorFunctional (regularMap (equiv e) a.val) = groupVectorFunctional a.val
  rw [groupVectorFunctional,groupVectorFunctional,groupDelta_inner,groupDelta_inner,copy_apply]
  have h := apply_pair e (Amplification.amplify T a.val ((equiv e).symm (groupDelta 1))) 1 i
  rw [he,map_one] at h
  rw [h]
  change a.val ((equiv e).symm (groupDelta 1) i) 1 = _
  rw [vector f e i he hf]

end
end Microstates.SubgroupCopy
