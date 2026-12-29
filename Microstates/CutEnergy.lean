import Microstates.Density
import Microstates.CutNorm
import Microstates.MatrixEnergy

/-! The Bessel vectors are the group basis vectors restricted to intersections
of cuts. Each column of Q is square integrable even on the infinite base. -/
namespace Microstates.CutEnergy
open MeasureTheory Complementation ProjectionIntegral MatrixTrace Blocks CutNorm
open scoped InnerProductSpace
noncomputable section
variable {G F Ω : Type*} [Group G] [Fintype F] [MeasurableSpace Ω]
local notation "W" => PiLp 2 (fun _ : F => GroupHilbert G)
local notation "M" => (W →L[ℂ] W)
variable (a : CutAction.Data G Ω)

theorem finite_inter (g : G) : a.μ (a.S g ∩ a.S 1) ≠ ⊤ :=
  ne_top_of_le_ne_top (a.finite g) (measure_mono Set.inter_subset_left)

def v (g : G) : Lp (GroupHilbert G) 2 a.μ :=
  indicatorConstLp 2 ((a.meas g).inter (a.meas 1)) (finite_inter a g) (groupDelta g)

theorem orthogonal : Pairwise fun g h => ⟪v a g, v a h⟫_ℂ = 0 := by
  intro g h hne
  rw [v, v, L2.inner_indicatorConstLp_indicatorConstLp _ _
    (finite_inter a g) (finite_inter a h), (groupDelta_orthonormal G).2 hne, smul_zero]

theorem norm_sq (g : G) : ‖v a g‖ ^ 2 = a.q g := by
  rw [@norm_sq_eq_re_inner ℂ, v, L2.inner_indicatorConstLp_indicatorConstLp _ _
    (finite_inter a g) (finite_inter a g), Set.inter_self, inner_self_eq_norm_sq_to_K, groupDelta_norm]
  simp [CutAction.Data.q]

variable {a} {Q : Ω → PiLp 2 (fun _ : F => GroupHilbert G) →L[ℂ] PiLp 2 (fun _ : F => GroupHilbert G)}
  (b : Bound a.μ Q)

include b in
theorem mem (i j : F) : MemLp (fun ω => block (Q ω) i j (groupDelta (1 : G))) 2 a.μ := by
  classical
  simp_rw [block_apply]
  exact (PiLp.proj 2 (𝕜 := ℂ) (fun _ : F => GroupHilbert G) i).comp_memLp'
    (b.mem (PiLp.single 2 j (groupDelta 1)))

def x (ij : F × F) : Lp (GroupHilbert G) 2 a.μ := (mem b ij.1 ij.2).toLp _

theorem x_norm (i j : F) : ‖x b (i,j)‖ ^ 2 =
    ∫ ω, ‖block (Q ω) i j (groupDelta (1 : G))‖ ^ 2 ∂a.μ := by
  rw [@norm_sq_eq_re_inner ℂ, L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) _ _)]
  apply integral_congr_ae
  filter_upwards [(mem b i j).coeFn_toLp] with ω hw
  simp only [x, hw, ← norm_sq_eq_re_inner]

theorem x_mass : ∑ k, ‖x b k‖ ^ 2 = tr b.X := by
  have hi (i j : F) := (mem b i j).norm.integrable_sq
  have htr (ω : Ω) : tr (Q ω) = ∑ j, ∑ i, ‖block (Q ω) i j (groupDelta (1 : G))‖ ^ 2 := by
    rw [← tr_star_mul_self, (b.proj ω).isSelfAdjoint.star_eq, (b.proj ω).isIdempotentElem.eq]
  rw [Fintype.sum_prod_type, Finset.sum_comm, Density.tr_X b]
  simp_rw [htr]
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun i _ => hi i j))]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_finsetSum _ (fun i _ => hi i j)]
  exact Finset.sum_congr rfl fun i _ => x_norm b i j

variable (h : ∀ ω, Q ω * diag a F ω = Q ω)
include b h in
theorem support (i j : F) (g : G) (ω : Ω) (ho : ω ∉ a.S g ∩ a.S 1) :
    block (Q ω) i j (groupDelta 1) g = 0 := by
  classical
  rw [block_apply]
  by_cases hw : ω ∈ a.S 1
  · have h' : diag a F ω * Q ω = Q ω := by
      have hd : IsStarProjection (diag a F ω) := DiagonalCut.isStarProjection _ _
      simpa only [star_mul, hd.isSelfAdjoint.star_eq, (b.proj ω).isSelfAdjoint.star_eq]
        using congrArg star (h ω)
    rw [← h', ContinuousLinearMap.mul_apply]
    exact DiagonalCut.projection_apply_of_notMem F (S := {k | ω ∈ a.S k})
      (fun hg => ho ⟨hg,hw⟩) _ _
  · rw [← h ω, ContinuousLinearMap.mul_apply, diag, cut, DiagonalCut.projection_single,
      Set.indicator_of_notMem (show (1 : G) ∉ {k | ω ∈ a.S k} from hw), map_zero]
    rfl

include h in
theorem pairing (g : G) (i j : F) :
    ⟪v a g, x b (i,j)⟫_ℂ = block b.X i j (groupDelta 1) g := by
  rw [v, L2.inner_indicatorConstLp_eq_setIntegral_inner, ← integral_indicator
    ((a.meas g).inter (a.meas 1)), Density.coeff_X]
  apply integral_congr_ae
  filter_upwards [(mem b i j).coeFn_toLp] with ω hw
  by_cases he : ω ∈ a.S g ∩ a.S 1
  · simp only [Set.indicator_of_mem he, x, hw, groupDelta_inner]
  · rw [Set.indicator_of_notMem he, support b h i j g ω he]

include h in
theorem exponential {P : M} (hp : IsStarProjection P) (hs : ∀ ω, Q ω * P = Q ω)
    {ψ : G → ℝ} (hψ : ∀ g, 0 ≤ ψ g) (hq : ∀ g, a.q g ≤ Real.exp (-ψ g)) :
    (∑' g, (Real.exp (ψ g) - 1) * OneVector.mass (MatrixL2.coeff b.X) g) ≤ tr (b.X - b.X ^ 2) ∧
      tr (b.X - b.X ^ 2) ≤ tr (P - b.X) :=
  MatrixEnergy.exponential_energy (orthogonal a) (fun g => (norm_sq a g).le.trans (hq g))
    (pairing b h) (x_mass b) hp b.nonneg (b.le_projection hp hs) hψ

include h in
theorem linear {P : M} (hp : IsStarProjection P) (hs : ∀ ω, Q ω * P = Q ω)
    {ψ : G → ℝ} (hψ : ∀ g, 0 ≤ ψ g) (hq : ∀ g, a.q g ≤ Real.exp (-ψ g)) :
    (∑' g, ψ g * OneVector.mass (MatrixL2.coeff b.X) g) ≤ tr (P - b.X) :=
  MatrixEnergy.linear_energy (orthogonal a) (fun g => (norm_sq a g).le.trans (hq g))
    (pairing b h) (x_mass b) hp b.nonneg (b.le_projection hp hs) hψ

end
end Microstates.CutEnergy
