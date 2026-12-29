import CStarAbsorption.GeneratedSeparability

/-! Actual stages for a standalone finite family, without an infinite extension. -/
namespace CStarAbsorption
variable {C : Type*} [CStarAlgebra C] {m : ℕ}

noncomputable def finiteFamilyAlgebra (B : StarSubalgebra ℂ C) (X : Fin m → C)
    (n : ℕ) : StarSubalgebra ℂ C :=
  (StarAlgebra.adjoin ℂ ((B : Set C) ∪ X '' {j | j.val < n})).topologicalClosure

noncomputable def finiteFamilyFactorAlgebra (B : StarSubalgebra ℂ C) (X : Fin m → C) :
    Option (Fin m) → StarSubalgebra ℂ C :=
  fun i => i.elim B (fun j => StarAlgebra.elemental ℂ (X j))

theorem finiteFamilyAlgebra_isClosed (B : StarSubalgebra ℂ C) (X : Fin m → C) (n : ℕ) :
    IsClosed (finiteFamilyAlgebra B X n : Set C) := isClosed_closure

theorem finiteFamilyAlgebra_base_le (B : StarSubalgebra ℂ C) (X : Fin m → C) (n : ℕ) :
    B ≤ finiteFamilyAlgebra B X n :=
  fun _ hx => subset_closure (StarAlgebra.subset_adjoin ℂ _ (Or.inl hx))

theorem finiteFamilyAlgebra_generator_mem (B : StarSubalgebra ℂ C) (X : Fin m → C)
    {j : Fin m} {n : ℕ} (hj : j.val < n) : X j ∈ finiteFamilyAlgebra B X n :=
  subset_closure (StarAlgebra.subset_adjoin ℂ _ (Or.inr ⟨j, hj, rfl⟩))

theorem finiteFamilyAlgebra_mono (B : StarSubalgebra ℂ C) (X : Fin m → C) :
    Monotone (finiteFamilyAlgebra B X) :=
  fun _ _ h => StarSubalgebra.topologicalClosure_mono (StarAlgebra.adjoin_mono
    (Set.union_subset_union_right _ (Set.image_mono (fun _ hj => lt_of_lt_of_le hj h))))

theorem finiteFamilyAlgebra_le (B T : StarSubalgebra ℂ C) (X : Fin m → C) (n : ℕ)
    (hB : B ≤ T) (hX : ∀ j, j.val < n → X j ∈ T) (hT : IsClosed (T : Set C)) :
    finiteFamilyAlgebra B X n ≤ T :=
  StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le (fun _ hx =>
    hx.elim (fun hx => hB hx) (fun ⟨j, hj, he⟩ => he ▸ hX j hj))) hT


theorem finiteFamilyAlgebra_zero (B : StarSubalgebra ℂ C) (X : Fin m → C)
    (hB : IsClosed (B : Set C)) : finiteFamilyAlgebra B X 0 = B :=
  le_antisymm (finiteFamilyAlgebra_le B B X 0 le_rfl
    (fun j hj => (Nat.not_lt_zero j.val hj).elim) hB) (finiteFamilyAlgebra_base_le B X 0)

theorem finiteFamilyAlgebra_succ (B : StarSubalgebra ℂ C) (X : Fin m → C)
    (n : ℕ) (hn : n < m) :
    finiteFamilyAlgebra B X (n + 1) =
      (StarAlgebra.adjoin ℂ ((finiteFamilyAlgebra B X n : Set C) ∪ {X ⟨n, hn⟩})).topologicalClosure :=
  le_antisymm
    (finiteFamilyAlgebra_le B _ X (n + 1)
      (fun _ hx => subset_closure (StarAlgebra.subset_adjoin ℂ _
        (Or.inl (finiteFamilyAlgebra_base_le B X n hx))))
      (fun j hj => (Nat.lt_succ_iff_lt_or_eq.mp hj).elim
        (fun hjn => subset_closure (StarAlgebra.subset_adjoin ℂ _
          (Or.inl (finiteFamilyAlgebra_generator_mem B X hjn))))
        (fun hjn => (show j = ⟨n, hn⟩ from Fin.ext hjn).symm ▸
          subset_closure (StarAlgebra.subset_adjoin ℂ _ (Or.inr rfl)))) isClosed_closure)
    (StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le (fun _ hx =>
      hx.elim (fun hx => finiteFamilyAlgebra_mono B X (Nat.le_succ n) hx)
        (fun hx => hx.symm ▸ finiteFamilyAlgebra_generator_mem B X (Nat.lt_succ_self n))))
      (finiteFamilyAlgebra_isClosed B X (n + 1)))

theorem finiteFamilyAlgebra_full (B : StarSubalgebra ℂ C) (X : Fin m → C) :
    finiteFamilyAlgebra B X m =
      (StarAlgebra.adjoin ℂ ((B : Set C) ∪ Set.range X)).topologicalClosure :=
  le_antisymm
    (finiteFamilyAlgebra_le B _ X m
      (fun _ hx => subset_closure (StarAlgebra.subset_adjoin ℂ _ (Or.inl hx)))
      (fun j _ => subset_closure (StarAlgebra.subset_adjoin ℂ _ (Or.inr ⟨j, rfl⟩)))
      isClosed_closure)
    (StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le (fun _ hx =>
      hx.elim (fun hx => finiteFamilyAlgebra_base_le B X m hx)
        (fun ⟨j, hj⟩ => hj ▸ finiteFamilyAlgebra_generator_mem B X j.isLt)))
      (finiteFamilyAlgebra_isClosed B X m))

theorem finiteFamilyAlgebra_eq_grouped (B : StarSubalgebra ℂ C) (X : Fin m → C) (n : ℕ) :
    finiteFamilyAlgebra B X n =
      (StarAlgebra.adjoin ℂ {a | ∃ i : {r : Option (Fin m) | r.elim True (fun k => k.val < n)},
        a ∈ finiteFamilyFactorAlgebra B X i.val}).topologicalClosure := by
  apply le_antisymm
  · exact finiteFamilyAlgebra_le B _ X n
      (fun _ hx => subset_closure (StarAlgebra.subset_adjoin ℂ _ ⟨⟨none, trivial⟩, hx⟩))
      (fun k hk => subset_closure (StarAlgebra.subset_adjoin ℂ _
        ⟨⟨some k, hk⟩, StarAlgebra.elemental.self_mem ℂ (X k)⟩)) isClosed_closure
  · apply StarSubalgebra.topologicalClosure_minimal _ (finiteFamilyAlgebra_isClosed B X n)
    apply StarAlgebra.adjoin_le
    rintro a ⟨⟨r, hr⟩, ha⟩
    cases r with
    | none => exact finiteFamilyAlgebra_base_le B X n ha
    | some k =>
      exact StarAlgebra.elemental.le_of_mem (finiteFamilyAlgebra_isClosed B X n)
        (finiteFamilyAlgebra_generator_mem B X hr) ha


theorem finiteFamilyAlgebra_free_next (B : StarSubalgebra ℂ C) (X : Fin m → C)
    (φ : C →L[ℂ] ℂ) (hφ : φ 1 = 1)
    (hf : FreeFactorFamily (fun i => (finiteFamilyFactorAlgebra B X i).toSubalgebra) φ.toLinearMap)
    (n : ℕ) (hn : n < m) : FreeFactorFamily (fun b : Bool => if b then
      (finiteFamilyAlgebra B X n).toSubalgebra
      else (StarAlgebra.elemental ℂ (X ⟨n, hn⟩)).toSubalgebra) φ.toLinearMap :=
  let hc : (finiteFamilyFactorAlgebra B X (some ⟨n, hn⟩)).topologicalClosure =
      StarAlgebra.elemental ℂ (X ⟨n, hn⟩) :=
    SetLike.coe_injective (StarAlgebra.elemental.isClosed ℂ (X ⟨n, hn⟩)).closure_eq
  (congrArg₂ (fun P Q : StarSubalgebra ℂ C => FreeFactorFamily
    (fun b : Bool => if b then P.toSubalgebra else Q.toSubalgebra) φ.toLinearMap)
    (finiteFamilyAlgebra_eq_grouped B X n).symm hc).mp
      (freeFactorFamily_grouped_with_singleton (finiteFamilyFactorAlgebra B X) φ hφ hf
        {r : Option (Fin m) | r.elim True (fun j => j.val < n)}
        (some ⟨n, hn⟩) (Nat.lt_irrefl n))

theorem finiteFamilyAlgebra_caap_zero (τ : C → ℂ)
    (B Q R : StarSubalgebra ℂ C) (X : Fin m → C) (hB : IsClosed (B : Set C)) :
    RelativeNormCAAPWithImplementation
      (fun a : finiteFamilyAlgebra B X 0 => τ a.val)
      (B.comap (finiteFamilyAlgebra B X 0).subtype)
      (Q.comap (finiteFamilyAlgebra B X 0).subtype)
      (R.comap (finiteFamilyAlgebra B X 0).subtype) := by
  letI := finiteFamilyAlgebra_isClosed B X 0
  have ht : B.comap (finiteFamilyAlgebra B X 0).subtype = ⊤ :=
    SetLike.ext fun (a : finiteFamilyAlgebra B X 0) =>
      iff_of_true ((congrArg (fun T : StarSubalgebra ℂ C => a.val ∈ T)
        (finiteFamilyAlgebra_zero B X hB)).mp a.property) trivial
  exact (congrArg (fun A : StarSubalgebra ℂ (finiteFamilyAlgebra B X 0) =>
    RelativeNormCAAPWithImplementation (fun a => τ a.val) A
      (Q.comap (finiteFamilyAlgebra B X 0).subtype)
      (R.comap (finiteFamilyAlgebra B X 0).subtype)) ht).mpr
        (relativeNormCAAPWithImplementation_top _ _ _)

open scoped CStarAlgebra

theorem generatedFamily_separable {A J : Type*} [CStarAlgebra A]
    [TopologicalSpace.SeparableSpace A] [Countable J] (k : A →⋆ₐ[ℂ] C) (X : J → C)
    (hgen : (StarAlgebra.adjoin ℂ ((k.range : Set C) ∪ Set.range X)).topologicalClosure = ⊤) :
    TopologicalSpace.SeparableSpace C :=
  TopologicalSpace.isSeparable_univ_iff.mp ((congrArg
    (fun S : StarSubalgebra ℂ C => TopologicalSpace.IsSeparable (S : Set C)) hgen).mp
      (separable_star_adjoin_closure
        ((TopologicalSpace.isSeparable_range (f := k) (map_continuous k)).union
          (Set.countable_range X).isSeparable)))

theorem relativeNormCAAPWithImplementation_stage_eq_top (τ : C → ℂ)
    (N : StarSubalgebra ℂ C) [IsClosed (N : Set C)] (hN : N = ⊤)
    (A Q R : StarSubalgebra ℂ C)
    (h : RelativeNormCAAPWithImplementation (fun a : N => τ a.val)
      (A.comap N.subtype) (Q.comap N.subtype) (R.comap N.subtype)) :
    RelativeNormCAAPWithImplementation τ A Q R :=
  let e : N ≃⋆ₐ[ℂ] C := StarAlgEquiv.ofBijective N.subtype
    ⟨Subtype.val_injective, fun x => ⟨⟨x,
      (congrArg (fun T : StarSubalgebra ℂ C => x ∈ T) hN).mpr trivial⟩, rfl⟩⟩
  relativeNormCAAPWithImplementation_transport_comap e (fun a : N => τ a.val) τ
    (fun _ => rfl) A Q R h

open Complementation
open scoped ComplexOrder CStarAlgebra
set_option maxHeartbeats 800000
variable [PartialOrder C] [StarOrderedRing C] [TopologicalSpace.SeparableSpace C]

theorem freeGroup_finite_family_stage_caap {ι : Type} [DecidableEq ι]
    (k : reducedGroupAlgebra (FreeGroup ι) →⋆ₐ[ℂ] C) [IsClosed (k.range : Set C)]
    (l : Fin m → C(SemicircleInterval, ℂ) →⋆ₐ[ℂ] C) (ψ : FaithfulTracialState C)
    (hk : ∀ a, ψ.positiveMap (k a) = canonicalTrace (FreeGroup ι) a)
    (hl : ∀ n f, ψ.positiveMap (l n f) = semicircleIntervalComplexIntegral f)
    (hf : FreeFactorFamily (fun a =>
      (finiteFamilyFactorAlgebra k.range (fun n => l n semicircleComplexCoordinate) a).toSubalgebra)
      ψ.positiveMap.toLinearMap)
    (i j : ι) (hij : i ≠ j) (n : ℕ) (hn : n ≤ m) :
    let D := finiteFamilyAlgebra k.range (fun n => l n semicircleComplexCoordinate) n
    RelativeNormCAAPWithImplementation (fun a : D => ψ.positiveMap a.val)
      (k.range.comap D.subtype)
      (((StarAlgebra.adjoin ℂ (Set.range (fun a : {a : ι // a ≠ i} =>
        k (regularElement (FreeGroup.of a.val))))).topologicalClosure).comap D.subtype)
      ((StarAlgebra.elemental ℂ (k (regularElement (FreeGroup.of i)))).comap D.subtype) := by
  induction n with
  | zero => exact finiteFamilyAlgebra_caap_zero ψ.positiveMap k.range _ _ _ (inferInstance)
  | succ n ih =>
    have hnm : n < m := Nat.lt_of_succ_le hn
    let X := fun n => l n semicircleComplexCoordinate
    let φ : C →L[ℂ] ℂ := { ψ.positiveMap.toLinearMap with cont := map_continuous ψ.positiveMap }
    letI := finiteFamilyAlgebra_isClosed k.range X n
    letI := finiteFamilyAlgebra_isClosed k.range X (n + 1)
    refine freeGroup_generated_stage_caap_successor k
      (finiteFamilyAlgebra k.range X n) (finiteFamilyAlgebra k.range X (n + 1))
      (finiteFamilyAlgebra_base_le k.range X n) (l ⟨n, hnm⟩) ψ hk (hl ⟨n, hnm⟩) ?_
      (finiteFamilyAlgebra_succ k.range X n hnm).symm i j hij (ih (Nat.le_of_succ_le hn))
    refine freeFactorFamily_pullback (AlgHom.id ℂ C) _ _ ψ.positiveMap.toLinearMap ?_
      (finiteFamilyAlgebra_free_next k.range X φ ψ.normalized hf n hnm)
    intro b a ha
    cases b
    · exact semicircleHom_range_le_elemental (l ⟨n, hnm⟩) ha
    · exact ha

omit [TopologicalSpace.SeparableSpace C] in
theorem freeGroup_finite_family_relative_caap_generated {ι : Type} [DecidableEq ι] [Countable ι]
    (k : reducedGroupAlgebra (FreeGroup ι) →⋆ₐ[ℂ] C)
    (l : Fin m → C(SemicircleInterval, ℂ) →⋆ₐ[ℂ] C) (ψ : FaithfulTracialState C)
    (hk : ∀ a, ψ.positiveMap (k a) = canonicalTrace (FreeGroup ι) a)
    (hl : ∀ n f, ψ.positiveMap (l n f) = semicircleIntervalComplexIntegral f)
    (hf : FreeFactorFamily (fun a =>
      (finiteFamilyFactorAlgebra k.range (fun n => l n semicircleComplexCoordinate) a).toSubalgebra)
      ψ.positiveMap.toLinearMap)
    (hgen : (StarAlgebra.adjoin ℂ ((k.range : Set C) ∪ Set.range (fun n => l n semicircleComplexCoordinate))).topologicalClosure = ⊤)
    (i j : ι) (hij : i ≠ j) :
    RelativeNormCAAPWithImplementation ψ.positiveMap k.range
      (StarAlgebra.adjoin ℂ (Set.range (fun a : {a : ι // a ≠ i} =>
        k (regularElement (FreeGroup.of a.val))))).topologicalClosure
      (StarAlgebra.elemental ℂ (k (regularElement (FreeGroup.of i)))) :=
  let X := fun n => l n semicircleComplexCoordinate
  letI := generatedFamily_separable k X hgen
  letI := reducedGroup_traceHom_closed_range k ψ.positiveMap.toLinearMap hk
  letI := finiteFamilyAlgebra_isClosed k.range X m
  relativeNormCAAPWithImplementation_stage_eq_top ψ.positiveMap
    (finiteFamilyAlgebra k.range X m) ((finiteFamilyAlgebra_full k.range X).trans hgen)
    k.range
    (StarAlgebra.adjoin ℂ (Set.range (fun a : {a : ι // a ≠ i} =>
      k (regularElement (FreeGroup.of a.val))))).topologicalClosure
    (StarAlgebra.elemental ℂ (k (regularElement (FreeGroup.of i))))
    (freeGroup_finite_family_stage_caap k l ψ hk hl hf i j hij m le_rfl)

omit [TopologicalSpace.SeparableSpace C] in
theorem freeGroup_finite_family_trace_isomorphism {ι : Type} [DecidableEq ι] [Countable ι]
    (k : reducedGroupAlgebra (FreeGroup ι) →⋆ₐ[ℂ] C)
    (l : Fin m → C(SemicircleInterval, ℂ) →⋆ₐ[ℂ] C) (ψ : FaithfulTracialState C)
    (hk : ∀ a, ψ.positiveMap (k a) = canonicalTrace (FreeGroup ι) a)
    (hl : ∀ n f, ψ.positiveMap (l n f) = semicircleIntervalComplexIntegral f)
    (hf : FreeFactorFamily (fun a =>
      (finiteFamilyFactorAlgebra k.range (fun n => l n semicircleComplexCoordinate) a).toSubalgebra)
      ψ.positiveMap.toLinearMap)
    (hgen : (StarAlgebra.adjoin ℂ ((k.range : Set C) ∪ Set.range (fun n => l n semicircleComplexCoordinate))).topologicalClosure = ⊤)
    (i j : ι) (hij : i ≠ j) :
    ∃ Φ : reducedGroupAlgebra (FreeGroup ι) ≃⋆ₐ[ℂ] C,
      ∀ a, ψ.positiveMap (Φ a) = canonicalTrace (FreeGroup ι) a := by
  haveI : TopologicalSpace.SeparableSpace C := generatedFamily_separable k
    (fun n => l n semicircleComplexCoordinate) hgen
  haveI : IsClosed (k.range : Set C) :=
    reducedGroup_traceHom_closed_range k ψ.positiveMap.toLinearMap hk
  obtain ⟨θ, T, ht, hq, hr⟩ := relativeNormCAAPWithImplementation_coefficientEquiv
    ψ.positiveMap (map_continuous ψ.positiveMap) k.range
    (StarAlgebra.adjoin ℂ (Set.range (fun a : {a : ι // a ≠ i} =>
      k (regularElement (FreeGroup.of a.val))))).topologicalClosure
    (StarAlgebra.elemental ℂ (k (regularElement (FreeGroup.of i))))
    (freeGroup_finite_family_relative_caap_generated k l ψ hk hl hf hgen i j hij)
  exact ⟨(StarAlgEquiv.ofInjective k
    (reducedGroup_traceHom_injective k ψ.positiveMap.toLinearMap hk)).trans θ,
    fun a => (ht (k.rangeRestrict a)).trans (hk a)⟩

end CStarAbsorption
