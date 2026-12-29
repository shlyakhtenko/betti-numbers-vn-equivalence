import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Equal Gram matrices identify closed spans, without linear independence. -/
namespace Microstates.GramEquivalence
open scoped InnerProductSpace
noncomputable section
variable {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  (x : ι → E) (y : ι → F)

abbrev closedSpan {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (z : ι → V) :=
  (Submodule.span ℂ (Set.range z)).topologicalClosure

theorem gen {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (z : ι → V) (i : ι) :
    z i ∈ closedSpan z :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self i))

theorem equal_norm (h : ∀ i j, ⟪x i,x j⟫_ℂ = ⟪y i,y j⟫_ℂ)
    {u : E × F} (hu : u ∈ closedSpan (fun i => (x i,y i))) : ‖u.1‖ = ‖u.2‖ := by
  refine closure_minimal (s := (Submodule.span ℂ (Set.range fun i => (x i,y i)) : Set (E × F)))
    (t := {v | ‖v.1‖ = ‖v.2‖}) ?_ (isClosed_eq continuous_fst.norm continuous_snd.norm) hu
  intro a ha
  have gram (b : E × F) (hb : b ∈ Submodule.span ℂ (Set.range fun i => (x i,y i))) :
      ⟪a.1,b.1⟫_ℂ = ⟪a.2,b.2⟫_ℂ := by
    induction ha using Submodule.span_induction with
    | mem p hp =>
      obtain ⟨i,rfl⟩ := hp
      induction hb using Submodule.span_induction with
      | mem q hq => obtain ⟨j,rfl⟩ := hq; exact h i j
      | zero => simp
      | add a b _ _ ha hb => simp only [Prod.fst_add,Prod.snd_add,inner_add_right,ha,hb]
      | smul c a _ ha => simp only [Prod.smul_fst,Prod.smul_snd,inner_smul_right,ha]
    | zero => simp
    | add a b _ _ ha hb => simp only [Prod.fst_add,Prod.snd_add,inner_add_left,ha,hb]
    | smul c a _ ha => simp only [Prod.smul_fst,Prod.smul_snd,inner_smul_left,ha]
  change ‖a.1‖ = ‖a.2‖
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),gram a ha,← norm_eq_sqrt_re_inner]

theorem coord {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
    (z : ι → Z) (f : Z →L[ℂ] E) (hn : ∀ a ∈ closedSpan z, ‖f a‖ = ‖a‖)
    (hf : ∀ i, f (z i) = x i) :
    ∃ e : closedSpan z ≃ₗᵢ[ℂ] closedSpan x, ∀ a, (e a : E) = f a := by
  let g : closedSpan z →ₗᵢ[ℂ] E :=
    { toLinearMap := f.toLinearMap.comp (closedSpan z).subtype
      norm_map' := fun a => hn a a.property }
  have eq : LinearMap.range g.toLinearMap = closedSpan x := by
    apply le_antisymm
    · rintro _ ⟨a,rfl⟩
      have h : closedSpan z ≤ (closedSpan x).comap f.toLinearMap := by
        apply Submodule.topologicalClosure_minimal
        · refine Submodule.span_le.mpr ?_
          rintro _ ⟨i,rfl⟩
          exact show f (z i) ∈ closedSpan x by rw [hf]; exact gen x i
        · exact (Submodule.isClosed_topologicalClosure _).preimage f.continuous
      exact h a.property
    · apply Submodule.topologicalClosure_minimal
      · refine Submodule.span_le.mpr ?_
        rintro _ ⟨i,rfl⟩
        exact ⟨⟨z i,gen z i⟩,hf i⟩
      · exact g.isometry.isClosedEmbedding.isClosed_range
  exact ⟨g.equivRange.trans (LinearIsometryEquiv.ofEq _ _ eq),fun _ => rfl⟩

theorem equivalence [CompleteSpace E] [CompleteSpace F]
    (h : ∀ i j, ⟪x i,x j⟫_ℂ = ⟪y i,y j⟫_ℂ) :
    ∃ e : closedSpan x ≃ₗᵢ[ℂ] closedSpan y, ∀ i, (e ⟨x i,gen x i⟩ : F) = y i := by
  let z := fun i => (x i,y i)
  obtain ⟨a,ha⟩ := coord x z (ContinuousLinearMap.fst ℂ E F)
    (fun u hu => by change ‖u.1‖ = ‖u‖; rw [Prod.norm_def,equal_norm x y h hu,max_self])
    (fun _ => rfl)
  obtain ⟨b,hb⟩ := coord y z (ContinuousLinearMap.snd ℂ E F)
    (fun u hu => by change ‖u.2‖ = ‖u‖; rw [Prod.norm_def,equal_norm x y h hu,max_self])
    (fun _ => rfl)
  refine ⟨a.symm.trans b,fun i => ?_⟩
  have he : a ⟨z i,gen z i⟩ = ⟨x i,gen x i⟩ := Subtype.ext (ha _)
  rw [LinearIsometryEquiv.trans_apply,← he,a.symm_apply_apply]
  exact hb _

end
end Microstates.GramEquivalence
