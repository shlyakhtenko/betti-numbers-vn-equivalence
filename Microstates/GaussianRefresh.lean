import Microstates.GUE
import Mathlib.MeasureTheory.Integral.Prod

namespace Microstates.GaussianRefresh
open MeasureTheory ProbabilityTheory GUE
noncomputable section
variable {N : ℕ}

def refresh (i : Labels N) (z : Sample N × ℝ) := Function.update z.1 i z.2

theorem measurable (i : Labels N) : Measurable (refresh i) := by
  apply measurable_pi_lambda
  intro j
  by_cases h : j = i
  · subst j
    simpa only [refresh,Function.update_self] using
      (measurable_snd : Measurable (Prod.snd : Sample N × ℝ → ℝ))
  · simp only [refresh,Function.update_of_ne h]
    fun_prop

theorem preserves (i : Labels N) :
    MeasurePreserving (refresh i) ((law N).prod (gaussianReal 0 1)) (law N) := by
  refine ⟨measurable i,?_⟩
  unfold law
  apply Measure.eq_infinitePi
  intro s t ht
  rw [Measure.map_apply (measurable i) (MeasurableSet.pi s.countable_toSet (fun j _ => ht j))]
  by_cases h : i ∈ s
  · have he : refresh i ⁻¹' Set.pi (s : Set (Labels N)) t =
        Set.pi (↑(s.erase i) : Set (Labels N)) t ×ˢ t i := by
      ext z
      constructor
      · intro hz
        refine ⟨fun j hj => ?_,?_⟩
        obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
        simpa only [refresh,Function.update_of_ne hne] using hz j hj
        simpa only [refresh,Function.update_self] using hz i h
      · intro hz j hj
        by_cases hij : j = i
        · subst j
          simpa only [refresh,Function.update_self] using hz.2
        simpa only [refresh,Function.update_of_ne hij] using hz.1 j (Finset.mem_erase.mpr ⟨hij,hj⟩)
    rw [he,Measure.prod_prod,Measure.infinitePi_pi _ (fun j _ => ht j),
      Finset.prod_erase_mul _ _ h]
  · have he : refresh i ⁻¹' Set.pi (s : Set (Labels N)) t =
        Set.pi (s : Set (Labels N)) t ×ˢ (Set.univ : Set ℝ) := by
      ext z
      have hn (j : Labels N) (hj : j ∈ s) : refresh i z j = z.1 j :=
        Function.update_of_ne (show j ≠ i from fun he => h (he ▸ hj)) _ _
      constructor
      · intro hz
        exact ⟨fun j hj => hn j hj ▸ hz j hj,Set.mem_univ _⟩
      · intro hz j hj
        rw [hn j hj]
        exact hz.1 j hj
    rw [he,Measure.prod_prod,Measure.infinitePi_pi _ (fun j _ => ht j),measure_univ,mul_one]

end
end Microstates.GaussianRefresh
