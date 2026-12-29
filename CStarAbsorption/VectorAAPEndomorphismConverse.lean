import CStarAbsorption.VectorAAPConverse

/-! A range-exact endomorphism limit gives nearby vector-state isomorphisms. -/
namespace CStarAbsorption
open Filter
open scoped Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem vectorStateEndomorphism_injective
    (M : StarSubalgebra ℂ (H →L[ℂ] H)) (Ω : H)
    (hsep : Function.Injective (fun a : M => a.val Ω)) (ρ : M →⋆ₐ[ℂ] M)
    (ht : ∀ a, inner ℂ Ω ((ρ a).val Ω) = inner ℂ Ω (a.val Ω)) :
    Function.Injective ρ := by
  intro a b hab
  exact hsep (dist_eq_zero.mp ((vectorStateHom_dist M Ω Ω (M.subtype.comp ρ) ht a b).symm.trans
    (by change dist ((ρ a).val Ω) ((ρ b).val Ω) = 0; rw [hab, dist_self])))

noncomputable def vectorEndomorphismRangeEquiv
    (M P : StarSubalgebra ℂ (H →L[ℂ] H)) (hPM : P ≤ M)
    (ρ : M →⋆ₐ[ℂ] M) (hr : Set.range ρ = {x : M | x.val ∈ P})
    (hi : Function.Injective ρ) : M ≃⋆ₐ[ℂ] P :=
  StarAlgEquiv.ofBijective
    ((M.subtype.comp ρ).codRestrict P
      (fun b => (Set.ext_iff.mp hr (ρ b)).mp (Set.mem_range_self b)))
    ⟨fun _ _ h => hi (Subtype.ext (congrArg (fun x : P => x.val) h)),
      fun a => Exists.elim
        (show StarSubalgebra.inclusion hPM a ∈ Set.range ρ from
          (Set.ext_iff.mp hr _).mpr a.property)
        (fun b hb => ⟨b, Subtype.ext (congrArg (fun x : M => x.val) hb)⟩)⟩

theorem vectorEndomorphismLimit_fixed
    (M Q : StarSubalgebra ℂ (H →L[ℂ] H)) (Ω : H)
    (hsep : Function.Injective (fun a : M => a.val Ω)) (ρ : M →⋆ₐ[ℂ] M)
    (α : ℕ → M ≃⋆ₐ[ℂ] M) (hf : ∀ n (a : M), a.val ∈ Q → α n a = a)
    (hc : ∀ a, Tendsto (fun n => (α n a).val Ω) atTop (𝓝 ((ρ a).val Ω)))
    (a : M) (ha : a.val ∈ Q) : ρ a = a :=
  hsep (tendsto_nhds_unique (hc a)
    (tendsto_const_nhds.congr' (Eventually.of_forall (fun n =>
      congrArg (fun b : M => b.val Ω) (hf n a ha).symm))))

theorem vectorEndomorphismLimit_isomorphism_sequence
    (M P Q : StarSubalgebra ℂ (H →L[ℂ] H)) (hPM : P ≤ M) (Ω : H)
    (hsep : Function.Injective (fun a : M => a.val Ω)) (ρ : M →⋆ₐ[ℂ] M)
    (α : ℕ → M ≃⋆ₐ[ℂ] M) (hr : Set.range ρ = {x : M | x.val ∈ P})
    (htρ : ∀ a, inner ℂ Ω ((ρ a).val Ω) = inner ℂ Ω (a.val Ω))
    (ht : ∀ n a, inner ℂ Ω ((α n a).val Ω) = inner ℂ Ω (a.val Ω))
    (hf : ∀ n (a : M), a.val ∈ Q → α n a = a)
    (hc : ∀ a, Tendsto (fun n => (α n a).val Ω) atTop (𝓝 ((ρ a).val Ω))) :
    ∃ Φ : ℕ → P ≃⋆ₐ[ℂ] M,
      (∀ n a, inner ℂ Ω ((Φ n a).val Ω) = inner ℂ Ω (a.val Ω)) ∧
      (∀ n (a : P), a.val ∈ Q → Φ n a = StarSubalgebra.inclusion hPM a) ∧
      (∀ a : P, Tendsto (fun n => (Φ n a).val Ω) atTop (𝓝 (a.val Ω))) :=
  let hi := vectorStateEndomorphism_injective M Ω hsep ρ htρ
  let e := vectorEndomorphismRangeEquiv M P hPM ρ hr hi
  let he : ∀ a : P, ρ (e.symm a) = StarSubalgebra.inclusion hPM a :=
    fun a => Subtype.ext (congrArg (fun x : P => x.val) (e.apply_symm_apply a))
  let hfix := vectorEndomorphismLimit_fixed M Q Ω hsep ρ α hf hc
  let hinv : ∀ a : P, a.val ∈ Q → e.symm a = StarSubalgebra.inclusion hPM a :=
    fun a ha => e.injective ((e.apply_symm_apply a).trans
      (Subtype.ext (congrArg (fun x : M => x.val)
        (hfix (StarSubalgebra.inclusion hPM a) ha).symm)))
  ⟨fun n => e.symm.trans (α n),
    fun n a => (ht n _).trans ((htρ _).symm.trans
      (congrArg (fun x : M => inner ℂ Ω (x.val Ω)) (he a))),
    fun n a ha => (congrArg (α n) (hinv a ha)).trans (hf n _ ha),
    fun a => by simpa only [he a] using hc (e.symm a)⟩

theorem vectorNearbyIsomorphisms_of_isomorphism_sequence
    (M P Q : StarSubalgebra ℂ (H →L[ℂ] H)) (hPM : P ≤ M) (Ω : H)
    (Φ : ℕ → P ≃⋆ₐ[ℂ] M)
    (ht : ∀ n a, inner ℂ Ω ((Φ n a).val Ω) = inner ℂ Ω (a.val Ω))
    (hf : ∀ n (a : P), a.val ∈ Q → Φ n a = StarSubalgebra.inclusion hPM a)
    (hc : ∀ a : P, Tendsto (fun n => (Φ n a).val Ω) atTop (𝓝 (a.val Ω))) :
    RelativeVectorIsomorphismApprox Ω M P Q hPM :=
  fun F hF _ ε hε =>
    let hfin : ((StarSubalgebra.inclusion hPM) ⁻¹' F).Finite :=
      Set.Finite.preimage (StarSubalgebra.inclusion_injective hPM).injOn hF
    let hall := hfin.eventually_all.mpr (fun a _ =>
      (Metric.tendsto_nhds.mp (hc a) ε hε).mono (fun n hn =>
        (show ‖((Φ n a).val - a.val) Ω‖ < ε from by
          simpa only [dist_eq_norm, ContinuousLinearMap.sub_apply] using hn)))
    match hall.exists with
    | ⟨n, hn⟩ => ⟨Φ n, ht n, hf n, hn⟩

theorem vectorNearbyIsomorphisms_of_endomorphismLimit
    (M P Q : StarSubalgebra ℂ (H →L[ℂ] H)) (hPM : P ≤ M) (Ω : H)
    (hsep : Function.Injective (fun a : M => a.val Ω)) (ρ : M →⋆ₐ[ℂ] M)
    (α : ℕ → M ≃⋆ₐ[ℂ] M) (hr : Set.range ρ = {x : M | x.val ∈ P})
    (htρ : ∀ a, inner ℂ Ω ((ρ a).val Ω) = inner ℂ Ω (a.val Ω))
    (ht : ∀ n a, inner ℂ Ω ((α n a).val Ω) = inner ℂ Ω (a.val Ω))
    (hf : ∀ n (a : M), a.val ∈ Q → α n a = a)
    (hc : ∀ a, Tendsto (fun n => (α n a).val Ω) atTop (𝓝 ((ρ a).val Ω))) :
    RelativeVectorIsomorphismApprox Ω M P Q hPM :=
  match vectorEndomorphismLimit_isomorphism_sequence M P Q hPM Ω hsep ρ α hr htρ ht hf hc with
  | ⟨Φ, hΦt, hΦf, hΦc⟩ => vectorNearbyIsomorphisms_of_isomorphism_sequence M P Q hPM Ω Φ hΦt hΦf hΦc

end CStarAbsorption
