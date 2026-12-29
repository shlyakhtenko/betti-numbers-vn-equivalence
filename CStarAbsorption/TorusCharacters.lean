import CStarAbsorption.CircleTent
import Mathlib.Analysis.Fourier.AddCircle

/-! # Two-variable character polynomials -/
namespace CStarAbsorption

open Set ContinuousMap

noncomputable def torusCharacter (n : ℤ × ℤ) : C(UnitAddCircle × UnitAddCircle, ℂ) :=
  ((fourier n.1).comp ⟨Prod.fst, continuous_fst⟩) *
    ((fourier n.2).comp ⟨Prod.snd, continuous_snd⟩)

theorem torusCharacter_apply (n : ℤ × ℤ) (z : UnitAddCircle × UnitAddCircle) :
    torusCharacter n z = fourier n.1 z.1 * fourier n.2 z.2 := rfl

theorem torusCharacter_zero : torusCharacter 0 = 1 := by
  ext z
  simp [torusCharacter_apply]

theorem torusCharacter_add (m n : ℤ × ℤ) :
    torusCharacter (m+n) = torusCharacter m * torusCharacter n := by
  ext z
  simp only [torusCharacter_apply, Prod.fst_add, Prod.snd_add, fourier_add,
    ContinuousMap.mul_apply]
  ring

theorem torusCharacter_neg (n : ℤ × ℤ) : torusCharacter (-n) = star (torusCharacter n) := by
  ext z
  simp [torusCharacter_apply, star_mul, mul_comm]

noncomputable def torusCharacterAlgebra : StarSubalgebra ℂ C(UnitAddCircle × UnitAddCircle, ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (range torusCharacter)
  star_mem' := by
    change Algebra.adjoin ℂ (range torusCharacter) ≤ star (Algebra.adjoin ℂ (range torusCharacter))
    refine Algebra.adjoin_le ?_
    rintro _ ⟨n,rfl⟩
    exact Algebra.subset_adjoin ⟨-n, torusCharacter_neg n⟩

theorem torusCharacter_first_injective :
    Function.Injective (fun z : UnitAddCircle => fourier 1 z) := by
  intro x y h
  simp only [fourier_one, Subtype.coe_inj] at h
  exact AddCircle.injective_toCircle (by norm_num : (1 : ℝ) ≠ 0) h

theorem torusCharacterAlgebra_separatesPoints : torusCharacterAlgebra.SeparatesPoints := by
  intro x y hxy
  by_cases h : x.1 = y.1
  · refine ⟨_, ⟨torusCharacter (0,1), Algebra.subset_adjoin ⟨(0,1),rfl⟩, rfl⟩, ?_⟩
    intro he
    have he' : fourier 1 x.2 = fourier 1 y.2 := by
      simpa [torusCharacter_apply, fourier_zero] using he
    exact hxy (Prod.ext h (torusCharacter_first_injective he'))
  · refine ⟨_, ⟨torusCharacter (1,0), Algebra.subset_adjoin ⟨(1,0),rfl⟩, rfl⟩, ?_⟩
    intro he
    apply h
    apply torusCharacter_first_injective
    simpa [torusCharacter_apply, fourier_zero] using he

theorem torusCharacterAlgebra_closure_eq_top : torusCharacterAlgebra.topologicalClosure = ⊤ :=
  ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
    torusCharacterAlgebra torusCharacterAlgebra_separatesPoints

theorem torusCharacterAlgebra_span :
    torusCharacterAlgebra.toSubalgebra.toSubmodule =
      Submodule.span ℂ (range torusCharacter) := by
  apply Algebra.adjoin_eq_span_of_subset
  refine Subset.trans ?_ Submodule.subset_span
  intro x hx
  refine Submonoid.closure_induction (fun _ => id) ⟨0, torusCharacter_zero⟩ ?_ hx
  rintro _ _ _ _ ⟨m,rfl⟩ ⟨n,rfl⟩
  exact ⟨m+n, torusCharacter_add m n⟩

theorem torusCharacter_approximation (f : C(UnitAddCircle × UnitAddCircle, ℂ))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ p ∈ torusCharacterAlgebra, ‖f-p‖ < ε := by
  have h : f ∈ torusCharacterAlgebra.topologicalClosure := by
    rw [torusCharacterAlgebra_closure_eq_top]
    trivial
  change f ∈ closure (torusCharacterAlgebra : Set C(UnitAddCircle × UnitAddCircle, ℂ)) at h
  obtain ⟨p,hp,he⟩ := Metric.mem_closure_iff.mp h ε hε
  exact ⟨p,hp,by simpa only [dist_eq_norm] using he⟩

theorem torusCharacter_finite_approximation (f : C(UnitAddCircle × UnitAddCircle, ℂ))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ c : (ℤ × ℤ) →₀ ℂ, ‖f-c.sum (fun n a => a • torusCharacter n)‖ < ε := by
  obtain ⟨p,hp,he⟩ := torusCharacter_approximation f ε hε
  have hm : p ∈ torusCharacterAlgebra.toSubalgebra.toSubmodule := hp
  rw [torusCharacterAlgebra_span] at hm
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hm
  exact ⟨c, by rw [hc]; exact he⟩

end CStarAbsorption
