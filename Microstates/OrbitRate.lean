import Microstates.OneBounded
import Microstates.OrbitPacking

namespace Microstates.OrbitRate
open Filter Topology MatrixTuple MicrostateProfile AsymptoticPacking Real Clouds
open scoped Matrix.Norms.L2Operator
noncomputable section

theorem cancel {N m n : ℕ} {r C B : ℝ} (hn : 0 < N) (hr : 0 < r) (hs : r < 1)
    (hc : 0 < C) (hu : normalized N n ≤ |log r| + B)
    (h : (m : ℝ) * (1/2) ≤ (n : ℝ) * (C*r)^(N^2)) :
    normalized N m ≤ max 0 (B + log C + log 2) := by
  rcases Nat.eq_zero_or_pos m with h0|hm
  · simp [h0]
  apply le_trans _ (le_max_right _ _)
  have hh : 1/2 * (C⁻¹ / r) ^ ((1:ℝ) * (N : ℝ)^2) * m ≤ (n : ℝ) := by
    rw [one_mul,← Nat.cast_pow,Real.rpow_natCast,show C⁻¹ / r = (C*r)⁻¹ by
      rw [div_eq_mul_inv,mul_inv],inv_pow,mul_right_comm, mul_comm (1/2 : ℝ),← div_eq_mul_inv]
    exact (div_le_iff₀ (by positivity)).mpr h
  have hl := log_bound hn hm (inv_pos.mpr hc) hr hh
  rw [log_div (by positivity) hr.ne',log_inv,one_div,log_inv] at hl
  rw [abs_of_neg (log_neg hr hs)] at hu
  have hd : 1 ≤ (N : ℝ)^2 := one_le_pow₀ (by exact_mod_cast hn)
  have he := div_le_self (log_nonneg (by norm_num : (1:ℝ) ≤ 2)) hd
  rw [neg_div] at hl
  linarith

variable {n N : ℕ}

def Conjugate (x y : Space n N) : Prop :=
  ∃ u : unitary (Mat N), ∀ i, matrix y i = (u : Mat N) * matrix x i * star (u : Mat N)

def Separated (r : ℝ) (S : Finset (Space n N)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ z w, Conjugate x z → Conjugate y w → r ≤ dist z w

variable {A : Type*} [NormedRing A] [Algebra ℂ A] (τ : A →ₗ[ℂ] ℂ) (X : Fin n → A)

def Bounded : Prop :=
  ∃ B : ℝ, ∀ δ > 0, ∃ t : Tolerance, ∀ᶠ N : ℕ in atTop, ∀ S : Finset (Space n N),
    (S : Set _) ⊆ microstates τ X (Jung.cutoff X) t N → Separated δ S → normalized N S.card ≤ B

theorem scale (hne : Approximable τ X (Jung.cutoff X)) {r B : ℝ} (hr : 0 < r)
    (hb : Jung.packing τ X r ≤ |log r| + B) :
    ∃ t : Tolerance, ∀ᶠ N : ℕ in atTop,
      rate (microstates τ X (Jung.cutoff X)) r t N ≤ |log r| + (B+1) := by
  rw [Jung.packing_eq τ X hne hr] at hb
  have he : ∃ t : Tolerance, limsup (rate (microstates τ X (Jung.cutoff X)) r t) atTop <
      |log r| + (B+1) := by
    by_contra! h
    have hl : |log r| + (B+1) ≤ MicrostateProfile.profile τ X (Jung.cutoff X) r := le_ciInf h
    linarith
  obtain ⟨t,ht⟩ := he
  exact ⟨t,(eventually_lt_of_limsup_lt ht (MicrostateProfile.bounded τ X
    (le_trans (by norm_num) (Jung.cutoff_ge X)) hr t)).mono fun _ h => h.le⟩


theorem preserve {x y : Space n N} {R : ℝ} {t : Tolerance}
    (hx : x ∈ microstates τ X R t N) (h : Conjugate x y) :
    y ∈ microstates τ X R t N := by
  obtain ⟨u,hu⟩ := h
  let f := Unitary.conjStarAlgAut ℂ (Mat N) u
  have he (i : Fin n) : matrix y i = f (matrix x i) := hu i
  refine ⟨fun i => ?_,?_⟩
  · rw [hu,show star (u : Mat N) = ((star u : unitary (Mat N)) : Mat N) from rfl,
      CStarRing.norm_mul_coe_unitary,CStarRing.norm_coe_unitary_mul]
    exact hx.1 i
  intro p hp hlen
  have hw : word (matrix y) p = f (word (matrix x) p) := by
    simp only [word,map_list_prod,List.map_map]
    rw [show matrix y = f ∘ matrix x from funext he]
  have ht (b : Mat N) : tr (f b) = tr b := by
    rw [tr,tr,show f b = (u : Mat N) * b * star (u : Mat N) from rfl,
      Matrix.trace_mul_comm,← mul_assoc,u.property.1,one_mul]
  rw [hw,ht]
  exact hx.2 p hp hlen

open GUE OrbitGaussian MeasureTheory

def Spread : Prop :=
  ∃ C > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ t : Tolerance, ∀ᶠ N : ℕ in atTop,
    ∃ Z : Space n N → Sample N → Space n N,
      ∀ x ∈ microstates τ X (Jung.cutoff X) t N,
        (∀ ω ∈ good N, Conjugate x (Z x ω)) ∧
        ∀ z, (law N).real {ω | ω ∈ good N ∧ dist (Z x ω) z < 2*r} ≤ (C*r)^(N^2)

theorem bounded (hne : Approximable τ X (Jung.cutoff X))
    (hb : OneBounded.Tuple τ X) (hp : Spread τ X) : Bounded τ X := by
  obtain ⟨C,hC,hp⟩ := hp
  obtain ⟨B,hB⟩ := hb
  refine ⟨max 0 (B + 1 + log C + log 2),?_⟩
  intro δ hδ
  have hl : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < min 1 (δ/4) :=
    (gt_mem_nhds (by positivity : 0 < min 1 (δ/4))).filter_mono nhdsWithin_le_nhds
  obtain ⟨r,hr,hs,hb',t,ht⟩ := (eventually_mem_nhdsWithin.and (hl.and (hB.and hp))).exists
  obtain ⟨u,hu⟩ := scale τ X hne hr hb'
  let v : Tolerance := ⟨max t.m u.m,min t.γ u.γ,lt_min t.pos u.pos⟩
  refine ⟨v,?_⟩
  filter_upwards [ht,hu,eventually_gt_atTop 0] with N hN hu' hn
  obtain ⟨Z,hZ⟩ := hN
  intro S hS hsep
  have h₁ (x) (hx : x ∈ S) := hZ x (MicrostateProfile.mono τ X (Jung.cutoff X)
    (i := t) (j := v) (le_max_left _ _) (min_le_left _ _) (hS hx))
  have h₂ (x) (hx : x ∈ S) := MicrostateProfile.mono τ X (Jung.cutoff X)
    (i := u) (j := v) (le_max_right _ _) (min_le_right _ _) (hS hx)
  have hR : 0 ≤ Jung.cutoff X := le_trans (by norm_num) (Jung.cutoff_ge X)
  have he := (isCompact_closedBall _ _).totallyBounded.subset (cutoff_ball τ X hR u N)
  apply cancel hn hr (lt_min_iff.mp hs).1 hC hu'
  apply OrbitPacking.compare hC.le hn hr he S Z
  · exact fun x hx ω hω => preserve τ X (h₂ x hx) ((h₁ x hx).1 ω hω)
  · intro x hx y hy hxy ω hω η hη
    have hd := (lt_min_iff.mp hs).2
    exact le_trans (by linarith : 4*r ≤ δ)
      (hsep x hx y hy hxy _ _ ((h₁ x hx).1 ω hω) ((h₁ y hy).1 η hη))
  · exact fun x hx => (h₁ x hx).2

end
end Microstates.OrbitRate
