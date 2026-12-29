import Microstates.FCCenter

namespace Microstates.StableCenter
open FCCenter Stabilization MinimalTrace Complementation ContinuousLinearMap Amplification
noncomputable section
variable {G H : Type*} [Group G] [Group H]

abbrev Center (G : Type*) [Group G] := ↥(Subalgebra.center ℂ (Stable G))

def block (i j : ℕ) (a : Stable G) : M G :=
  ⟨(adjoint (inc i)).comp (a.val.comp (inc j)),by
    apply RightCommutant.mem_iff.mpr
    intro g
    apply ContinuousLinearMap.ext
    intro x
    have e := ((StarSubalgebra.mem_centralizer_iff (R := ℂ)).mp a.property _
      (Set.mem_range_self g)).1
    have d := DFunLike.congr_fun e (lp.single 2 j x)
    rw [mul_apply,mul_apply,Amplification.single] at d
    simp only [mul_apply,comp_apply,proj]
    exact congrArg (fun v : Space G => v i) d.symm⟩

def diagonal (a : M G) : Stable G :=
  ⟨amplify ℕ a.val,by
    apply (StarSubalgebra.mem_centralizer_iff (R := ℂ)).mpr
    rintro _ ⟨g,rfl⟩
    have h (k : G) : amplify ℕ (rightRegularOperator k) * amplify ℕ a.val =
        amplify ℕ a.val * amplify ℕ (rightRegularOperator k) := by
      rw [← map_mul,← map_mul,groupVonNeumann_commutes_right a.property]
    refine ⟨h g,?_⟩
    rw [← map_star,star_eq_adjoint,rightRegularOperator_adjoint]
    exact h _⟩

theorem central (a : Z G) : diagonal a.val ∈ Subalgebra.center ℂ (Stable G) := by
  apply Subalgebra.mem_center_iff.mpr
  intro b
  apply Subtype.ext
  change b.val * amplify ℕ a.val.val = amplify ℕ a.val.val * b.val
  apply lp.ext_continuousLinearMap (by norm_num)
  intro j
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext i
  have he := congrArg (fun c : M G => c.val x)
    (Subalgebra.mem_center_iff.mp a.property (block i j b))
  change (block i j b).val (a.val.val x) = a.val.val ((block i j b).val x) at he
  simp only [block,comp_apply,proj] at he
  simp only [inc,lp.singleContinuousLinearMap_apply] at he
  simp only [comp_apply,mul_apply,lp.singleContinuousLinearMap_apply,Amplification.single,coord]
  exact he

def embed (G : Type*) [Group G] : Z G →ₗ[ℂ] Center G where
  toFun a := ⟨diagonal a.val,central a⟩
  map_add' a b := Subtype.ext (Subtype.ext (map_add (amplify ℕ) a.val.val b.val.val))
  map_smul' r a := Subtype.ext (Subtype.ext (map_smul (amplify ℕ) r a.val.val))

theorem faithful (G : Type*) [Group G] : Function.Injective (embed G) := by
  intro a b h
  exact Subtype.ext (Subtype.ext (Amplification.injective (I := ℕ)
    (congrArg (fun c : Center G => c.val.val) h)))

def row (i : ℕ) : Stable G :=
  ⟨(inc 0).comp (adjoint (inc i)),by
    apply (StarSubalgebra.mem_centralizer_iff (R := ℂ)).mpr
    rintro _ ⟨g,rfl⟩
    have h (k : G) : amplify ℕ (rightRegularOperator k) *
        ((inc 0).comp (adjoint (inc i))) =
        ((inc 0).comp (adjoint (inc i))) * amplify ℕ (rightRegularOperator k) := by
      apply ContinuousLinearMap.ext
      intro x
      simp only [mul_apply,comp_apply,proj]
      simp only [inc,lp.singleContinuousLinearMap_apply,Amplification.single,coord]
    refine ⟨h g,?_⟩
    rw [← map_star,star_eq_adjoint,rightRegularOperator_adjoint]
    exact h _⟩

theorem recover (a : Center G) (x : Space G) (i : ℕ) :
    a.val.val x i = (entry 0 a.val).val (x i) := by
  have h := congrArg (fun b : Stable G => b.val x)
    (Subalgebra.mem_center_iff.mp a.property (row i))
  change inc 0 (adjoint (inc i) (a.val.val x)) = a.val.val (inc 0 (adjoint (inc i) x)) at h
  rw [proj,proj] at h
  change _ = adjoint (inc 0) (a.val.val (inc 0 (x i)))
  rw [← h,cancel]

def compress (G : Type*) [Group G] : Center G →ₗ[ℂ] Z G where
  toFun a := ⟨entry 0 a.val, by
    apply Subalgebra.mem_center_iff.mpr
    intro b
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    have he := congrArg (fun c : Stable G => c.val (inc 0 x) 0)
      (Subalgebra.mem_center_iff.mp a.property (diagonal b))
    change b.val (a.val.val (inc 0 x) 0) = a.val.val ((diagonal b).val (inc 0 x)) 0 at he
    rw [recover,recover] at he
    have hh : inc (G := G) 0 x 0 = x := by rw [← proj,cancel]
    change b.val ((entry 0 a.val).val (inc 0 x 0)) =
      (entry 0 a.val).val (b.val (inc 0 x 0)) at he
    rw [hh] at he
    exact he⟩
  map_add' a b := by
    apply Subtype.ext
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    exact map_add (adjoint (inc 0)) (a.val.val (inc 0 x)) (b.val.val (inc 0 x))
  map_smul' r a := by
    apply Subtype.ext
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    exact map_smul (adjoint (inc 0)) r (a.val.val (inc 0 x))

theorem injective (G : Type*) [Group G] : Function.Injective (compress G) := by
  intro a b h
  have hh : entry 0 a.val = entry 0 b.val := congrArg Subtype.val h
  apply Subtype.ext
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext i
  rw [recover,recover,hh]

set_option maxHeartbeats 1600000
def transport {A B : Type*} [Ring A] [Ring B] [StarRing A] [StarRing B]
    [Algebra ℂ A] [Algebra ℂ B] (e : A ≃⋆ₐ[ℂ] B) :
    Subalgebra.center ℂ A →ₗ[ℂ] Subalgebra.center ℂ B where
  toFun a := ⟨e a.val,by
    apply Subalgebra.mem_center_iff.mpr
    intro b
    obtain ⟨c,rfl⟩ := e.surjective b
    change e c * e a.val = e a.val * e c
    rw [← map_mul,← map_mul,Subalgebra.mem_center_iff.mp a.property c]⟩
  map_add' a b := Subtype.ext (map_add e _ _)
  map_smul' r a := Subtype.ext (map_smul e r _)

theorem transfer (e : Equivalent G H) (h : FiniteDimensional ℂ (Z H)) :
    FiniteDimensional ℂ (Z G) := by
  obtain ⟨f⟩ := e
  have ht : Function.Injective (transport f) := by
    intro a b h
    exact Subtype.ext (f.injective (congrArg Subtype.val h))
  letI := h
  exact FiniteDimensional.of_injective
    ((compress H).comp ((transport f).comp (embed G)))
    ((injective H).comp (ht.comp (faithful G)))

theorem reduction [Group.FG H] (e : Equivalent G H) (hn : Betti.betaOne H ≠ 0) :
    FiniteDimensional ℂ (Z G) ∧ FiniteDimensional ℂ (Z H) :=
  ⟨transfer e (FCCenter.reduction hn),FCCenter.reduction hn⟩

end
end Microstates.StableCenter
