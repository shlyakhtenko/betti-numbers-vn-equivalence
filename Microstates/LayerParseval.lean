import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

namespace Microstates.LayerParseval
open Submodule Filter
noncomputable section
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (V : ι → Submodule ℂ H)
    (ho : ∀ i j, i ≠ j → ∀ x ∈ V i, ∀ y ∈ V j, inner ℂ x y = 0)

def cut (s : Finset ι) := (⨆ i ∈ s, V i).topologicalClosure

instance (s : Finset ι) : CompleteSpace (cut V s) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

omit [CompleteSpace H] in
theorem mono : Monotone (cut V) := by
  intro s t h
  exact topologicalClosure_mono (iSup₂_mono' fun i hi => ⟨i,h hi,le_rfl⟩)

omit [CompleteSpace H] in
theorem full : (⨆ s, cut V s).topologicalClosure = (iSup V).topologicalClosure := by
  apply le_antisymm
  · refine topologicalClosure_minimal _ (iSup_le fun s => ?_) (isClosed_topologicalClosure _)
    exact topologicalClosure_mono (iSup₂_le fun i _ => le_iSup V i)
  refine topologicalClosure_mono (iSup_le fun i => ?_)
  exact le_trans (b := cut V {i})
    ((le_biSup (f := V) (Finset.mem_singleton_self i)).trans (le_topologicalClosure _))
    (le_iSup (cut V) {i})

theorem pair (K : Submodule ℂ H) (x : H) :
    (inner ℂ x (K.topologicalClosure.starProjection x)).re =
      ‖K.topologicalClosure.starProjection x‖ ^ 2 := by
  have e := starProjection_inner_eq_zero x _ (K.topologicalClosure.starProjection_apply_mem x)
  rw [inner_sub_left, sub_eq_zero] at e
  rw [e]
  exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) _).symm

include ho

theorem project (s : Finset ι) (x : H) :
    (cut V s).starProjection x = ∑ i ∈ s, (V i).topologicalClosure.starProjection x := by
  classical
  let p (i : ι) := (V i).topologicalClosure.starProjection x
  apply eq_starProjection_of_mem_of_inner_eq_zero
  · refine sum_mem fun i hi => ?_
    exact SetLike.le_def.mp (topologicalClosure_mono (le_biSup (f := V) hi))
      ((V i).topologicalClosure.starProjection_apply_mem x)
  have he (i : ι) (hi : i ∈ s) (w : H) (hw : w ∈ V i) :
      inner ℂ (x - ∑ j ∈ s, p j) w = 0 := by
    rw [inner_sub_left, sum_inner, Finset.sum_eq_single_of_mem i hi]
    · rw [← inner_sub_left]
      exact starProjection_inner_eq_zero x _ ((V i).le_topologicalClosure hw)
    intro j _ hji
    exact closure_minimal (s := (V j : Set H)) (t := {z | inner ℂ z w = 0})
      (fun z hz => ho j i hji z hz w hw)
      (isClosed_eq (continuous_id.inner continuous_const) continuous_const)
      ((V j).topologicalClosure.starProjection_apply_mem x)
  have hd : ∀ w ∈ (⨆ i ∈ s, V i), inner ℂ (x - ∑ j ∈ s, p j) w = 0 := by
    intro w hw
    refine iSup_induction (motive := fun z => inner ℂ (x - ∑ j ∈ s, p j) z = 0) _ hw (fun i v hv => ?_) (by simp)
      (fun a b ha hb => by dsimp only at *; rw [inner_add_right, ha, hb, add_zero])
    exact iSup_induction (motive := fun z => inner ℂ (x - ∑ j ∈ s, p j) z = 0) _ hv (fun hi u hu => he i hi u hu) (by simp)
      (fun a b ha hb => by dsimp only at *; rw [inner_add_right, ha, hb, add_zero])
  intro w hw
  exact closure_minimal (s := ((⨆ i ∈ s, V i : Submodule ℂ H) : Set H))
    (t := {z | inner ℂ (x - ∑ j ∈ s, p j) z = 0}) (fun z hz => hd z hz)
    (isClosed_eq (continuous_const.inner continuous_id) continuous_const) hw

theorem parseval (x : H) :
    HasSum (fun i => ‖(V i).topologicalClosure.starProjection x‖ ^ 2)
      (‖(iSup V).topologicalClosure.starProjection x‖ ^ 2) := by
  have h := starProjection_tendsto_closure_iSup (cut V) (mono V) x
  have eq (K L : Submodule ℂ H) [K.HasOrthogonalProjection] [L.HasOrthogonalProjection]
      (e : K = L) : K.starProjection x = L.starProjection x := by subst L; rfl
  rw [eq _ _ (full V)] at h
  have hh := (Complex.continuous_re.tendsto _).comp (tendsto_const_nhds (x := x) |>.inner (𝕜 := ℂ) h)
  simp only [Function.comp_def] at hh
  simp_rw [project V ho, inner_sum, Complex.re_sum, pair] at hh
  exact hh

end
end Microstates.LayerParseval
