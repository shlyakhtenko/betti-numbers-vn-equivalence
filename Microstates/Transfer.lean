import Microstates.OneVector
import Microstates.WordBound

/-! From the normalized overlap estimates to a simultaneous test, then to the
two applications of the Jones estimate. No C*-completion is used in this step. -/
namespace Microstates.Transfer
open Displacement OneVector WordBound
universe u
variable {G : Type u} [Group G] {I : Type*} [Fintype I]
local notation "L₂" => lp (fun _ : G × I => ℂ) 2

omit [Group G] in
theorem mass_summable (x : L₂) : Summable (mass x) := by
  have hs : Summable (fun p : G × I => ‖x p‖ ^ 2) := by
    simpa using (lp.hasSum_norm (by norm_num : 0 < (2 : ENNReal).toReal) x).summable
  simpa only [tsum_fintype, mass] using hs.prod

/-- The coefficient-space form of the inequality, before arranging full support. -/
theorem from_normalized {F Y : Finset G} (hF : Subgroup.closure (F : Set G) = ⊤)
    {K r : ℝ} (hK : 0 < K) (hr : 0 ≤ r) (A : Set L₂) (loss : L₂ → ℝ)
    (base : A) (hp : loss base = 0)
    (hc : IsCompact (toWeakSpace ℝ L₂ '' {x ∈ A | loss x ≤ constant F Y r ^ 2 / K}))
    (hcv : Convex ℝ {x ∈ A | loss x ≤ constant F Y r ^ 2 / K})
    (hinput : ∀ ψ : G → ℝ, IsTest ψ → (∑ g ∈ F, ψ g) = constant F Y r ^ 2 / K ^ 2 →
      ∃ x ∈ A, ∃ q : G → ℝ, (∀ g ∈ Y, 1 - q g ≤ Real.sqrt (2 * ψ g)) ∧
        loss x ≤ r * ∑ g ∈ Y, (1 - q g) ∧ (∑' g, ψ g * mass x g) ≤ loss x) :
    ∃ x ∈ A, loss x ≤ constant F Y r ^ 2 / K ∧
      ∀ ψ : G → ℝ, IsTest ψ → (∑' g, ψ g * mass x g) ≤ K * ∑ h ∈ F, ψ h := by
  suffices h : ∀ ψ : G → ℝ, IsTest ψ →
      ∃ x ∈ {x ∈ A | loss x ≤ constant F Y r ^ 2 / K},
        (∑' g, ψ g * mass x g) ≤ K * ∑ g ∈ F, ψ g by
    obtain ⟨x, ⟨hx, hl⟩, hall⟩ := simultaneous F K hc hcv h
    exact ⟨x, hx, hl, hall⟩
  rintro ψ ⟨H,N,P,C,ρ,ξ,hξ⟩
  have he : ψ = displacement ρ ξ := funext hξ
  rw [he]
  have h := vector_test_of_normalized ρ ξ (Y := Y) hF hr hK
    (fun x : A => loss x) (fun x : A => mass x.val) base hp
  apply Exists.elim (h ?_)
  · exact fun x hx => ⟨x.val, ⟨x.property, hx.1⟩, hx.2.2⟩
  intro η hη
  have ht : IsTest (displacement ρ η) := ⟨H,N,P,C,ρ,η,fun _ => rfl⟩
  obtain ⟨x,hx,q,hq,hl,he'⟩ := hinput _ ht hη
  refine ⟨⟨x,hx⟩, q,hq,hl,?_,he'⟩
  exact (Displacement.summable (mass_summable x)
    (fun g => Finset.sum_nonneg fun i _ => sq_nonneg _) ht).congr fun _ => mul_comm _ _

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Forget the complex scalar multiplication without changing the vector norm. -/
noncomputable def realAction (ρ : G →* H ≃ₗᵢ[ℂ] H) : G →* H ≃ₗᵢ[ℝ] H where
  toFun g := { (ρ g).toLinearEquiv.restrictScalars ℝ with norm_map' := (ρ g).norm_map }
  map_one' := by
    ext x
    change ρ 1 x = x
    rw [map_one]
    rfl
  map_mul' g h := by
    ext x
    change ρ (g*h) x = ρ g (ρ h x)
    rw [map_mul]
    rfl

theorem to_jones [CompleteSpace H] {F : Finset G} {K : ℝ} (x : L₂)
    (hall : ∀ ψ : G → ℝ, IsTest ψ → (∑' g, ψ g * mass x g) ≤ K * ∑ h ∈ F, ψ h)
    {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    (D : Submodule ℂ B) [D.HasOrthogonalProjection] (V : G → B)
    (ρ : G →* H ≃ₗᵢ[ℂ] H) (e : H) (hV : ∀ g, ‖V g‖ = 1) (he : ‖e‖ = 1)
    (corr : ∀ g, RCLike.re (inner ℂ (ρ g e) e) = ‖D.starProjection (V g)‖ ^ 2) :
    Summable (fun g => mass x g * Metric.infDist (V g) (D : Set B) ^ 2) ∧
      (∑' g, mass x g * Metric.infDist (V g) (D : Set B) ^ 2) ≤
        K * ∑ g ∈ F, Metric.infDist (V g) (D : Set B) ^ 2 := by
  refine Jones.estimate D V ρ e hV he corr (mass_summable x)
    (fun g => Finset.sum_nonneg fun i _ => sq_nonneg _) F K ?_
  intro z
  letI := InnerProductSpace.complexToReal (G := H)
  have h := hall (fun g => ‖ρ g z - z‖ ^ 2) ⟨H, inferInstance, inferInstance,
    inferInstance, realAction ρ, z, fun _ => rfl⟩
  exact le_trans (le_of_eq (tsum_congr fun g => mul_comm _ _)) h

end Microstates.Transfer
