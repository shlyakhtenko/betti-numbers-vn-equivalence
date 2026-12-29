import Microstates.StageFinite
import Microstates.WordFlow
import Microstates.ThreeSteps

/-! From generators to finite group-ring tests in Lemma 5.2. -/
namespace Microstates.StageTests
open StageModel SemidirectProduct ThreeSteps CStarAbsorption Filter
open scoped Topology ComplexOrder
noncomputable section
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A)
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)

theorem right (u : unitary A) (x : A) : ‖J (x * u.val)‖ = ‖J x‖ := by
  have e : τ.positiveMap (star (x * u.val) * (x * u.val)) = τ.positiveMap (star x * x) := by
    rw [star_mul,mul_assoc,τ.tracial,← mul_assoc (star x),mul_assoc (star x * x), u.property.2,mul_one]
  simp only [norm_eq_sqrt_re_inner (𝕜 := ℂ),traceHilbertInclusion_inner]
  exact congrArg (fun z : ℂ => Real.sqrt z.re) e

def d (u v : unitary A) := gap τ u.val v.val

theorem product (u v a b : unitary A) :
    d τ (u*v) (a*b) ≤ d τ u a + d τ v b := by
  change ‖J (u.val * v.val - a.val * b.val)‖ ≤ _
  have e : u.val * v.val - a.val * b.val =
      (u.val-a.val)*v.val + a.val*(v.val-b.val) := by rw [sub_mul,mul_sub,sub_add_sub_cancel]
  rw [e,map_add]
  apply (norm_add_le _ _).trans
  rw [right]
  exact le_of_eq (congrArg (‖J (u.val-a.val)‖ + ·)
    (WordFlow.left_unitary τ a.val a.property (v.val-b.val)))

theorem inverse (u a : unitary A) : d τ u⁻¹ a⁻¹ = d τ u a := by
  change ‖J ((u⁻¹ : unitary A).val - (a⁻¹ : unitary A).val)‖ = _
  rw [← right τ a]
  let z := ((u⁻¹ : unitary A).val - (a⁻¹ : unitary A).val) * a.val
  have h : ‖J (u.val*z)‖ = ‖J z‖ := WordFlow.left_unitary τ u.val u.property z
  rw [← h]
  unfold z
  change ‖J (u.val * ((star u.val - star a.val) * a.val))‖ = _
  rw [sub_mul,a.property.1,mul_sub,← mul_assoc,u.property.2,one_mul,mul_one,
    ← neg_sub u.val a.val,map_neg,norm_neg]
  rfl

variable {G : Type*} [Group G] (π : ℕ → G →* unitary A) (σ : G →* unitary A)

def good : Subgroup G where
  carrier := {g | Tendsto (fun l => d τ (π l g) (σ g)) atTop (𝓝 0)}
  one_mem' := by simp [d,gap]
  inv_mem' := by
    intro g hg
    simp only [Set.mem_setOf_eq,map_inv,inverse] at *
    exact hg
  mul_mem' := by
    intro g h hg hh
    simp only [Set.mem_setOf_eq,map_mul] at *
    exact squeeze_zero (fun l => norm_nonneg _) (fun l => product τ _ _ _ _)
      (by simpa only [add_zero] using hg.add hh)

def eval (f : G →* unitary A) (c : G →₀ ℂ) : A :=
  c.sum fun g z => z • (f g).val

theorem algebra (h : good τ π σ = ⊤) (c : G →₀ ℂ) :
    Tendsto (fun l => J (eval (π l) c)) atTop (𝓝 (J (eval σ c))) := by
  simp only [eval,Finsupp.sum,map_sum,map_smul]
  refine tendsto_finsetSum _ fun g _ => ?_
  apply Tendsto.const_smul
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [← map_sub]
  exact show g ∈ good τ π σ from h.symm ▸ Subgroup.mem_top g

variable {K I : Type*} [Group K] (D : I → Subgroup K)

theorem finite (ρ : ℕ → Stage D →* unitary A) (ψ : Stage D →* unitary A)
    (ha : ∀ g : K, ∀ l, ρ l (inr g) = ψ (inr g))
    (hl : ∀ i, Tendsto (fun l => d τ (ρ l (letter D i)) (ψ (letter D i))) atTop (𝓝 0))
    (E : Set (Stage D →₀ ℂ)) (hE : E.Finite) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ l in atTop, ∀ c ∈ E, gap τ (eval (ρ l) c) (eval ψ c) < ε := by
  have e : good τ ρ ψ = ⊤ := StageFinite.generated D _ (fun g => by
    simp [good,ha,d,gap]) hl
  refine (eventually_all_finite hE).mpr fun c _ => ?_
  simp only [gap,map_sub]
  exact (tendsto_iff_norm_sub_tendsto_zero.mp (algebra τ ρ ψ e c)).eventually
    (gt_mem_nhds he)

end
end Microstates.StageTests
