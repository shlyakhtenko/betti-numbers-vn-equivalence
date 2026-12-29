import CStarAbsorption.MultiplicationODE
import Mathlib.Analysis.CStarAlgebra.Basic

/-! # Compatibility of local multiplication ODE solutions -/
namespace CStarAbsorption
open scoped NNReal
variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [StarRing B]

theorem multiplicationODE_local_cocycle (α : ℝ → B →⋆ₐ[ℂ] B)
    (hadd : ∀ s t, α (s + t) = α s * α t) (hcont : ∀ s, Continuous (α s))
    (H : B) (K : ℝ≥0) (hK : ∀ t, ‖α t H‖ ≤ K)
    (U : ℝ → B) (ε : ℝ) (hU0 : U 0 = 1)
    (hU : ∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt U (α t H * U t) t)
    (s t : ℝ) (hst : |s| + |t| < ε) : U (s + t) = α s (U t) * U s := by
  have hs : |s| < ε := lt_of_le_of_lt (le_add_of_nonneg_right (abs_nonneg t)) hst
  let Fℂ : B →L[ℂ] B := { (α s).toLinearMap with cont := hcont s }
  let F := Fℂ.restrictScalars ℝ
  have hu (u : ℝ) (hu : u ∈ Set.Ioo (-ε + |s|) (ε - |s|)) :
      u ∈ Set.Ioo (-ε) ε ∧ s + u ∈ Set.Ioo (-ε) ε := by
    constructor <;> constructor <;> linarith [neg_abs_le s, le_abs_self s, abs_nonneg s, hu.1, hu.2]
  have hzero : (0 : ℝ) ∈ Set.Ioo (-ε + |s|) (ε - |s|) := by
    constructor <;> linarith
  have ht : t ∈ Set.Ioo (-ε + |s|) (ε - |s|) := by
    constructor <;> linarith [neg_abs_le t, le_abs_self t]
  apply ODE_solution_unique_of_mem_Ioo
    (v := fun u x => α (s + u) H * x) (s := fun _ => Set.univ) (K := K)
    (f := fun u => U (s + u)) (g := fun u => α s (U u) * U s)
    (fun u _ => (multiplication_lipschitz (α (s + u) H) K (hK (s + u))).lipschitzOnWith)
    hzero _ _ _ ht
  · intro u hui
    refine ⟨?_, Set.mem_univ _⟩
    simpa only [one_smul] using (hU (s + u) (hu u hui).2).scomp_of_eq u
      ((hasDerivAt_id u).const_add s) rfl
  · intro u hui
    refine ⟨?_, Set.mem_univ _⟩
    have hd := (F.hasFDerivAt.comp_hasDerivAt u (hU u (hu u hui).1)).mul_const (U s)
    change HasDerivAt (fun u => α s (U u) * U s) (α s (α u H * U u) * U s) u at hd
    have he : α (s + u) H = α s (α u H) := congrArg
      (fun f : B →⋆ₐ[ℂ] B => f H) (hadd s u)
    change HasDerivAt (fun u => α s (U u) * U s) (α (s + u) H * (α s (U u) * U s)) u
    rw [he]
    simpa only [map_mul, mul_assoc] using hd
  · simp [hU0]

end CStarAbsorption
