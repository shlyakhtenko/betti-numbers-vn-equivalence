import Microstates.FibreRoute
import Microstates.Amplification

namespace Microstates.FibreSpatial
open FibreRoute Complementation Fubini
open scoped Classical
noncomputable section
variable {G H K I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

def lift (G : Type*) (e : H ≃ₗᵢ[ℂ] K) : Space G H ≃ₗᵢ[ℂ] Space G K where
  toFun x := ⟨fun g => e (x g),by
    apply memℓp_gen
    simp only [ENNReal.toReal_ofNat,Real.rpow_two,LinearIsometryEquiv.norm_map]
    exact (FibreRoute.mass x).summable⟩
  invFun x := ⟨fun g => e.symm (x g),by
    apply memℓp_gen
    simp only [ENNReal.toReal_ofNat,Real.rpow_two,LinearIsometryEquiv.norm_map]
    exact (FibreRoute.mass x).summable⟩
  left_inv x := lp.ext (funext fun g => e.symm_apply_apply (x g))
  right_inv x := lp.ext (funext fun g => e.apply_symm_apply (x g))
  map_add' x y := lp.ext (funext fun g => e.map_add (x g) (y g))
  map_smul' c x := lp.ext (funext fun g => e.map_smul c (x g))
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    refine HasSum.unique (FibreRoute.mass _) ?_
    change HasSum (fun g => ‖e (x g)‖ ^ 2) (‖x‖ ^ 2)
    simpa only [LinearIsometryEquiv.norm_map] using FibreRoute.mass x

variable (G) (e : H ≃ₗᵢ[ℂ] GroupHilbert I)

def arrange := (lift G e).trans (Fubini.swap G I)

theorem apply (x : Space G H) (i : I) (g : G) : arrange G e x i g = e (x g) i := rfl

variable [CompleteSpace H]

def amplify : (GroupHilbert G →L[ℂ] GroupHilbert G) →⋆ₐ[ℂ] (Space G H →L[ℂ] Space G H) :=
  ((arrange G e).symm.conjStarAlgEquiv : _ →⋆ₐ[ℂ] _).comp (Amplification.amplify I)

theorem coord (T : GroupHilbert G →L[ℂ] GroupHilbert G) (x : Space G H) (i : I) (g : G) :
    e (amplify G e T x g) i = T (arrange G e x i) g := by
  rw [← apply]
  change arrange G e ((arrange G e).symm (Amplification.amplify I T (arrange G e x))) i g = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

theorem entry [Group G] (T : GroupHilbert G →L[ℂ] GroupHilbert G) (x : H) :
    amplify G e T (lp.single 2 1 x) 1 = T (groupDelta 1) 1 • x := by
  apply e.injective
  apply lp.ext
  funext i
  rw [coord,map_smul]
  have eq : arrange G e (lp.single 2 1 x) i = e x i • groupDelta (1 : G) := by
    apply lp.ext
    funext g
    rw [apply,groupDelta_eq_single]
    by_cases h : g = 1
    · subst g
      simp
    · simp [Pi.single_eq_of_ne h]
      rfl
  rw [eq,map_smul]
  exact mul_comm _ _

end
end Microstates.FibreSpatial
