import FreeComplements.Operator.SupportNormalization

/-!
# Analytic convolution injectivity for locally indicable groups

Blueprint AZ05: strong induction on finite support cardinality in the fixed
ambient group, using exact degree coefficients and the extreme-coefficient theorem.
-/

namespace FreeComplements
open Complementation CStarAbsorption
variable {G : Type*} [Group G]

def LocallyIndicable (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, H.FG → H ≠ ⊥ →
    ∃ φ : H →* Multiplicative ℤ, Function.Surjective φ

theorem exists_support_nonzero_degree (p : G →₀ ℂ)
    (hp : Subgroup.closure (p.support : Set G) = ⊤)
    (φ : G →* Multiplicative ℤ) (hφ : Function.Surjective φ) :
    ∃ g ∈ p.support, φ g ≠ 1 := by
  by_contra hn
  push Not at hn
  have hk : Subgroup.closure (p.support : Set G) ≤ φ.ker :=
    (Subgroup.closure_le φ.ker).2 hn
  rw [hp] at hk
  obtain ⟨t, ht⟩ := hφ (Multiplicative.ofAdd 1)
  have he : φ t = 1 := hk (Subgroup.mem_top t)
  rw [ht] at he
  have : (1 : ℤ) = 0 := Multiplicative.ofAdd.injective he
  omega

theorem exists_support_degree_extrema (p : G →₀ ℂ) (h1 : 1 ∈ p.support)
    (hp : Subgroup.closure (p.support : Set G) = ⊤)
    (φ : G →* Multiplicative ℤ) (hφ : Function.Surjective φ) :
    ∃ a b : ℤ, a < b ∧
      (∀ g ∈ p.support, Multiplicative.toAdd (φ g) ∈ Finset.Icc a b) ∧
      (∃ g ∈ p.support, φ g = Multiplicative.ofAdd a) ∧
      (∃ g ∈ p.support, φ g = Multiplicative.ofAdd b) := by
  classical
  let s := p.support.image (fun g => Multiplicative.toAdd (φ g))
  have h0 : 0 ∈ s := Finset.mem_image.mpr ⟨1, h1, by simp⟩
  have hs : s.Nonempty := ⟨0, h0⟩
  obtain ⟨g, hg, hdeg⟩ := exists_support_nonzero_degree p hp φ hφ
  have hd : Multiplicative.toAdd (φ g) ∈ s := Finset.mem_image.mpr ⟨g, hg, rfl⟩
  have hn : Multiplicative.toAdd (φ g) ≠ 0 := hdeg
  have hab : s.min' hs < s.max' hs := by
    have hmin0 := s.min'_le 0 h0
    have hmax0 := s.le_max' 0 h0
    have hming := s.min'_le _ hd
    have hmaxg := s.le_max' _ hd
    omega
  refine ⟨s.min' hs, s.max' hs, hab, ?_, ?_, ?_⟩
  · intro k hk
    have hm : Multiplicative.toAdd (φ k) ∈ s := Finset.mem_image.mpr ⟨k, hk, rfl⟩
    exact Finset.mem_Icc.mpr ⟨s.min'_le _ hm, s.le_max' _ hm⟩
  · obtain ⟨k, hk, he⟩ := Finset.mem_image.mp (s.min'_mem hs)
    exact ⟨k, hk, congrArg Multiplicative.ofAdd he⟩
  · obtain ⟨k, hk, he⟩ := Finset.mem_image.mp (s.max'_mem hs)
    exact ⟨k, hk, congrArg Multiplicative.ofAdd he⟩

theorem groupRingConvolution_injective_of_locallyIndicable (hG : LocallyIndicable G)
    (p : G →₀ ℂ) (hp : p ≠ 0) : Function.Injective (groupRingConvolution p) := by
  classical
  suffices ∀ n (q : G →₀ ℂ), q.support.card = n → q ≠ 0 →
      Function.Injective (groupRingConvolution q) from this _ p rfl hp
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p hcard hp
    by_cases hs : p.support.card ≤ 1
    · exact groupRingConvolution_injective_of_card_le_one p hp hs
    obtain ⟨r, hr1, hrcard, hrinj⟩ := exists_identity_support_normalization p hp
    apply hrinj.mp
    let H := Subgroup.closure (r.support : Set G)
    obtain ⟨q, hq, hqcard⟩ := groupPolynomial_subgroup_lift H r
      (fun g hg => Subgroup.subset_closure hg)
    have hq1 : 1 ∈ q.support := by
      apply Finsupp.mem_support_iff.mpr
      have he := Finsupp.mapDomain_apply H.subtype_injective q 1
      rw [hq] at he
      exact he.symm.trans_ne (Finsupp.mem_support_iff.mp hr1)
    obtain ⟨φ, hφ⟩ := hG H (groupPolynomial_support_closure_fg r)
      (groupPolynomial_support_closure_ne_bot r (by omega))
    obtain ⟨t, ht⟩ := hφ (Multiplicative.ofAdd 1)
    have hgen := groupPolynomial_subgroup_generates H r rfl q hq
    obtain ⟨a, b, hab, hbounds, ha, hb⟩ := exists_support_degree_extrema q hq1 hgen φ hφ
    rw [← hq]
    apply (subgroup_groupRingConvolution_injective_iff H q).mpr
    have hc (j : ℤ) (hj : ∃ g ∈ q.support, φ g = Multiplicative.ofAdd j)
        (hother : ∃ g ∈ q.support, φ g ≠ Multiplicative.ofAdd j) :
        Function.Injective (groupRingConvolution (degreeCoefficient φ t q j)) := by
      let c := degreeCoefficient φ t q j
      let cH := c.mapDomain φ.ker.subtype
      let cG := cH.mapDomain H.subtype
      have hcn : c ≠ 0 := degreeCoefficient_ne_zero φ t ht q j hj
      have hcGn : cG ≠ 0 := by
        intro hz
        apply hcn
        apply Finsupp.mapDomain_injective φ.ker.subtype_injective
        apply Finsupp.mapDomain_injective H.subtype_injective
        simpa only [Finsupp.mapDomain_zero] using hz
      have hcGcard : cG.support.card < n := by
        rw [groupPolynomial_mapDomain_card H.subtype H.subtype_injective,
          groupPolynomial_mapDomain_card φ.ker.subtype φ.ker.subtype_injective]
        change (degreeCoefficient φ t q j).support.card < n
        have hlt := degreeCoefficient_support_card_lt φ t ht q j hother
        omega
      have hi := ih _ hcGcard cG rfl hcGn
      exact (subgroup_groupRingConvolution_injective_iff φ.ker c).mp
        ((subgroup_groupRingConvolution_injective_iff H cH).mp hi)
    apply groupRingConvolution_injective_of_degree_expansion φ t ht q
      (degreeCoefficient φ t q) a b hab
      (degreeCoefficient_expansion φ t ht q (Finset.Icc a b) hbounds)
    · apply hc a ha
      obtain ⟨g, hg, he⟩ := hb
      refine ⟨g, hg, ?_⟩
      intro heq
      have hba : b = a := Multiplicative.ofAdd.injective (he.symm.trans heq)
      omega
    · apply hc b hb
      obtain ⟨g, hg, he⟩ := ha
      refine ⟨g, hg, ?_⟩
      intro heq
      have hab' : a = b := Multiplicative.ofAdd.injective (he.symm.trans heq)
      omega

end FreeComplements
