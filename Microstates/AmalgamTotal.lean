import Microstates.AmalgamForm
import Microstates.WordAAP

namespace Microstates.AmalgamTotal
open CStarAbsorption WordAAP StageTests ThreeSteps AmalgamForm
open scoped ComplexOrder
noncomputable section
variable {G H A : Type} [Group G] [Group H] [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (τ : FaithfulTracialState A) (v : G →* unitary A) (w : H →* unitary A)
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)
local notation "L" => TraceHilbert (faithfulTraceOfState τ)

theorem push (M : Submodule ℂ L) (cl : IsClosed (M : Set L))
    (a b : unitary A) (x : A) (hx : ∀ ε : ℝ, 0 < ε → ∃ c, gap τ (eval w c) x < ε)
    (hm : ∀ h, J (a.val * (w h).val * b.val) ∈ M) :
    J (a.val * x * b.val) ∈ M := by
  change _ ∈ (M : Set L)
  rw [← cl.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨c,hc⟩ := hx ε he
  refine ⟨J (a.val * eval w c * b.val),?_,?_⟩
  · change _ ∈ M
    simp only [eval,Finsupp.sum,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,
      smul_mul_assoc,map_sum,map_smul]
    exact Submodule.sum_mem _ (fun h _ => Submodule.smul_mem _ _ (hm h))
  · rw [dist_comm,dist_eq_norm,← map_sub,← sub_mul,← mul_sub,StageTests.right]
    exact (WordFlow.left_unitary τ a.val a.property _).trans_lt hc

theorem total {F : Bool → Type} [∀ i, Group (F i)] (j : ∀ i, F i →* G)
    (gen : Subgroup.closure (letters j) = ⊤)
    (hd : denseIn τ v Set.univ)
    (hw : ∀ i, denseIn τ w (Set.range fun x => (v (j i x)).val)) :
    (Submodule.span ℂ (Set.range (fun h => J (w h).val))).topologicalClosure = ⊤ := by
  let M := (Submodule.span ℂ (Set.range (fun h => J (w h).val))).topologicalClosure
  have cl : IsClosed (M : Set L) := isClosed_closure
  have mem (h : H) : J (w h).val ∈ M :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨h,rfl⟩)
  let P := fun g => ∀ h : H, J ((w h).val * (v g).val) ∈ M
  have step (i) (u : F i) (x : G) (h : P x) : P (j i u*x) := by
    intro k
    rw [map_mul v]
    change J ((w k).val * ((v (j i u)).val * (v x).val)) ∈ M
    rw [← mul_assoc]
    apply push τ w M cl _ _ _ (hw i _ ⟨u,rfl⟩)
    intro y
    have e : (w k).val * (w y).val = (w (k*y)).val := congrArg Subtype.val (map_mul w k y).symm
    rw [e]
    exact h _
  have all (x : G) : P x := by
    have hx : x ∈ Subgroup.closure (letters j) := by rw [gen]; exact Subgroup.mem_top _
    refine Subgroup.closure_induction_left (p := fun g _ => P g) ?_ ?_ ?_ hx
    · intro h
      rw [map_one]
      change J ((w h).val * 1) ∈ M
      rw [mul_one]
      exact mem h
    · rintro _ ⟨i,u,rfl⟩ g _ h
      exact step i u g h
    · rintro _ ⟨i,u,rfl⟩ g _ h
      rw [← map_inv]
      exact step i _ g h
  have basis (x : G) : J (v x).val ∈ M := by
    have h := all x 1
    rw [map_one] at h
    change J (1 * (v x).val) ∈ M at h
    rwa [one_mul] at h
  apply top_unique
  intro z _
  refine closure_minimal ?_ cl (traceHilbertInclusion_dense (faithfulTraceOfState τ) z)
  rintro _ ⟨a,rfl⟩
  have h := push τ v M cl 1 1 a (hd a (Set.mem_univ _)) (fun x => by
    change J (1 * (v x).val * 1) ∈ M
    simpa using basis x)
  change J (1 * a * 1) ∈ M at h
  simpa using h

end
end Microstates.AmalgamTotal
