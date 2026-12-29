import Microstates.OrbitCover
import Microstates.OrbitFiber

namespace Microstates.CornerRate
open MatrixTuple OrbitRate OrbitCover OrbitAction AsymptoticPacking Real Filter MicrostateProfile
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {n m N M k : ℕ}

/-- A model at rank M determines a block up to a change of basis,
uniformly over a small orbital ball in the model space. -/
def Reads (D : Space m M → Space n (k*M)) (E : Set (Space m M))
    (d δ : ℝ) (x : Space n N) : Prop :=
  ∃ h : N ≤ k*M, ∃ y ∈ E, ∀ z ∈ E, ∀ u : unitary (Mat M),
    dist y (act u z) < δ → Near (Fin.castLEEmb h) d x (D z)

theorem fixed [NeZero N] (hm : 0 < M) (hk : 1 ≤ k) {C : ℝ} (hc : 1 ≤ C)
    (hl : ((k*M:ℕ):ℝ) ≤ C*N) {r d δ B : ℝ} (hd : 0 < δ) (hr : n*(4*C)*(2*d) < r)
    {S : Finset (Space n N)} (sep : Separated r S)
    (D : Space m M → Space n (k*M)) (E : Set (Space m M))
    (hb : ∀ T : Finset (Space m M), (T : Set _) ⊆ E → Separated δ T → normalized M T.card ≤ B)
    (h : ∀ x ∈ S, Reads D E d δ x) :
    normalized N S.card ≤ (B + log 289)*C^2 := by
  classical
  haveI : NeZero (k*M) := ⟨(Nat.mul_pos hk hm).ne'⟩
  choose i y hy hy' using fun x : ↥S => h x.val x.property
  let F := Finset.univ.image y
  obtain ⟨T,hT,ht,hh⟩ := OrbitNet.maximal F hd
  have he : (T : Set _) ⊆ E := by
    intro b hbt
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp (hT hbt)
    exact hy x
  refine BlockRate.scale (NeZero.pos N) (Nat.mul_pos hk hm) hl
    ((OrbitFiber.enlarge hm (Nat.le_mul_of_pos_left M hk)).trans (hb T he ht)) ?_
  rcases S.eq_empty_or_nonempty with h0 | ⟨a,ha⟩
  · simp only [h0,Finset.card_empty,Nat.cast_zero]; positivity
  apply packing (Fin.castLEEmb (i ⟨a,ha⟩)) hc hl hr sep T D
  intro b hbs
  obtain ⟨z,hz,u,hu⟩ := hh (y ⟨b,hbs⟩) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  exact ⟨z,hz,hy' ⟨b,hbs⟩ z (he hz) u hu⟩

variable {A B : Type*} [NormedRing A] [Algebra ℂ A] [NormedRing B] [Algebra ℂ B]
    (τ : A →ₗ[ℂ] ℂ) (X : Fin n → A) (σ : B →ₗ[ℂ] ℂ) (Y : Fin m → B)

def Lift (k K : ℕ) : Prop :=
  ∀ d > (0:ℝ), ∃ δ > (0:ℝ), ∀ t : Tolerance, ∀ J : ℕ, ∃ s : Tolerance,
    ∀ᶠ N : ℕ in atTop, ∃ D : ∀ M, Space m M → Space n (k*M),
      ∀ x ∈ microstates τ X (Jung.cutoff X) s N, ∃ M ≤ K*N, J ≤ M ∧
        Reads (D M) (microstates σ Y (Jung.cutoff Y) t M) d δ x

theorem transfer {K : ℕ} (hk : 1 ≤ k) (hK : 1 ≤ K)
    (hl : Lift τ X σ Y k K) (hb : Bounded σ Y) : Bounded τ X := by
  obtain ⟨b,hb⟩ := hb
  let C : ℝ := (k:ℝ)*K
  have hc : 1 ≤ C := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hk) (by exact_mod_cast hK)
  refine ⟨(b+log 289)*C^2+K,fun r hr => ?_⟩
  let d := r / (n*(4*C)*2+1)
  have hc' := one_pos.trans_le hc
  have hd : 0 < d := by unfold d; positivity
  have heq : d*(n*(4*C)*2+1) = r := div_mul_cancel₀ _ (by positivity)
  have hsmall : n*(4*C)*(2*d) < r := by linarith
  obtain ⟨δ,hδ,h⟩ := hl d hd
  obtain ⟨t,ht⟩ := hb δ hδ
  obtain ⟨J,hJ⟩ := eventually_atTop.1 ht
  obtain ⟨s,hs⟩ := h t (J+1)
  refine ⟨s,?_⟩
  filter_upwards [hs,eventually_gt_atTop 0] with N hN hn
  haveI : NeZero N := ⟨hn.ne'⟩
  obtain ⟨D,hD⟩ := hN
  intro S hS sep
  obtain ⟨M,hm,T,hT,ht',card⟩ := OrbitFiber.largest S (K*N)
    (fun M x => J+1 ≤ M ∧ Reads (D M) (microstates σ Y (Jung.cutoff Y) t M) d δ x)
    (fun x hx => hD x (hS hx))
  refine (OrbitFiber.count hn card).trans (add_le_add_left ?_ _)
  rcases T.eq_empty_or_nonempty with h0 | ⟨a,ha⟩
  · have hb' := (normalized_nonneg (J+1) 0).trans (hJ (J+1) (by omega) ∅
      (by simp) (by simp [Separated]))
    rw [h0,Finset.card_empty,normalized_zero]
    have : 0 ≤ log 289 := log_nonneg (by norm_num)
    positivity
  have hj := (ht' a ha).1
  have hu : ((k*M:ℕ):ℝ) ≤ C*N := by
    unfold C
    rw [Nat.cast_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hm) (by positivity)
  exact fixed (by omega : 0 < M) hk hc hu hδ hsmall
    (fun x hx y hy => sep x (hT hx) y (hT hy)) (D M) _ (hJ M (by omega))
    (fun x hx => (ht' x hx).2)

end
end Microstates.CornerRate
