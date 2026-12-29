import Microstates.Amplification
import Microstates.MinimalTrace

/-! The countable amplification as the commutant of the amplified right
translations, with its coordinate corners. -/
namespace Microstates.Stabilization
open Complementation ContinuousLinearMap MinimalTrace Fubini Amplification
open scoped InnerProductSpace
noncomputable section
abbrev Space (G : Type*) := Fibres ℕ G
abbrev Op (G : Type*) := Space G →L[ℂ] Space G

def algebra (G : Type*) [Group G] : StarSubalgebra ℂ (Op G) :=
  StarSubalgebra.centralizer ℂ (Set.range (fun g : G => amplify ℕ (rightRegularOperator g)))

abbrev Stable (G : Type*) [Group G] := ↥(algebra G)

def Equivalent (G H : Type*) [Group G] [Group H] : Prop :=
  Nonempty (Stable G ≃⋆ₐ[ℂ] Stable H)

variable {G : Type*} [Group G]

def inc (i : ℕ) : GroupHilbert G →L[ℂ] Space G :=
  lp.singleContinuousLinearMap ℂ (fun _ : ℕ => GroupHilbert G) 2 i

omit [Group G] in
theorem proj (i : ℕ) (x : Space G) : adjoint (inc i) x = x i := by
  apply ext_inner_right ℂ
  intro y
  rw [adjoint_inner_left,inc,lp.singleContinuousLinearMap_apply,lp.inner_single_right]

omit [Group G] in
theorem cancel (i : ℕ) (x : GroupHilbert G) : adjoint (inc i) (inc i x) = x := by
  rw [proj,inc,lp.singleContinuousLinearMap_apply,lp.single_apply_self]

def entry (i : ℕ) (a : Stable G) : M G :=
  ⟨(adjoint (inc i)).comp (a.val.comp (inc i)),by
    apply RightCommutant.mem_iff.mpr
    intro g
    apply ContinuousLinearMap.ext
    intro x
    have e := ((StarSubalgebra.mem_centralizer_iff (R := ℂ)).mp a.property _
      (Set.mem_range_self g)).1
    have d := DFunLike.congr_fun e (lp.single 2 i x)
    rw [mul_apply,mul_apply,Amplification.single] at d
    simp only [mul_apply,comp_apply,proj]
    exact congrArg (fun v : Space G => v i) d.symm⟩

def put (i : ℕ) (a : M G) : Stable G :=
  ⟨(inc i).comp (a.val.comp (adjoint (inc i))),by
    apply (StarSubalgebra.mem_centralizer_iff (R := ℂ)).mpr
    rintro _ ⟨g,rfl⟩
    have h (k : G) : amplify ℕ (rightRegularOperator k) *
        ((inc i).comp (a.val.comp (adjoint (inc i)))) =
        ((inc i).comp (a.val.comp (adjoint (inc i)))) * amplify ℕ (rightRegularOperator k) := by
      apply ContinuousLinearMap.ext
      intro x
      simp only [mul_apply,comp_apply,proj]
      simp only [inc,lp.singleContinuousLinearMap_apply,
        Amplification.single,coord]
      rw [← mul_apply, ← groupVonNeumann_commutes_right a.property, mul_apply]
    refine ⟨h g,?_⟩
    rw [← map_star,star_eq_adjoint,rightRegularOperator_adjoint]
    exact h _⟩

end
end Microstates.Stabilization
