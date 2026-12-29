import CStarAbsorption.FreeFactorNormClosure

/-! The concrete finite-stage chain of norm-closed generated star algebras. -/
namespace CStarAbsorption
variable {C : Type*} [CStarAlgebra C]

noncomputable def finiteExtensionAlgebra (B : StarSubalgebra ℂ C) (X : ℕ → C) (n : ℕ) :
    StarSubalgebra ℂ C :=
  (StarAlgebra.adjoin ℂ ((B : Set C) ∪ X '' Set.Iio n)).topologicalClosure

noncomputable def countableExtensionAlgebra (B : StarSubalgebra ℂ C) (X : ℕ → C) :
    StarSubalgebra ℂ C :=
  (StarAlgebra.adjoin ℂ ((B : Set C) ∪ Set.range X)).topologicalClosure

theorem finiteExtensionAlgebra_isClosed (B : StarSubalgebra ℂ C) (X : ℕ → C) (n : ℕ) :
    IsClosed (finiteExtensionAlgebra B X n : Set C) := isClosed_closure

theorem finiteExtensionAlgebra_base_le (B : StarSubalgebra ℂ C) (X : ℕ → C) (n : ℕ) :
    B ≤ finiteExtensionAlgebra B X n :=
  fun _ hx => subset_closure (StarAlgebra.subset_adjoin ℂ _ (Or.inl hx))

theorem finiteExtensionAlgebra_generator_mem (B : StarSubalgebra ℂ C) (X : ℕ → C)
    {k n : ℕ} (hkn : k < n) : X k ∈ finiteExtensionAlgebra B X n :=
  subset_closure (StarAlgebra.subset_adjoin ℂ _ (Or.inr ⟨k, hkn, rfl⟩))

theorem finiteExtensionAlgebra_mono (B : StarSubalgebra ℂ C) (X : ℕ → C) :
    Monotone (finiteExtensionAlgebra B X) :=
  fun _ _ h => StarSubalgebra.topologicalClosure_mono (StarAlgebra.adjoin_mono
    (Set.union_subset_union_right _ (Set.image_mono (Set.Iio_subset_Iio h))))

theorem finiteExtensionAlgebra_zero (B : StarSubalgebra ℂ C) (X : ℕ → C)
    (hB : IsClosed (B : Set C)) : finiteExtensionAlgebra B X 0 = B := by
  simp only [finiteExtensionAlgebra,
    show Set.Iio (0 : ℕ) = ∅ from
      Set.eq_empty_iff_forall_notMem.mpr (fun k => Nat.not_lt_zero k), Set.image_empty, Set.union_empty,
    StarAlgebra.adjoin_eq]
  exact SetLike.coe_injective hB.closure_eq

theorem finiteExtensionAlgebra_le (B T : StarSubalgebra ℂ C) (X : ℕ → C) (n : ℕ)
    (hB : B ≤ T) (hX : ∀ k < n, X k ∈ T) (hT : IsClosed (T : Set C)) :
    finiteExtensionAlgebra B X n ≤ T :=
  StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le (fun _ hx =>
    hx.elim (fun hx => hB hx) (fun ⟨k, hk, he⟩ => he ▸ hX k hk))) hT

/-- The successor is obtained by adjoining exactly the next generator to the previous stage. -/
theorem finiteExtensionAlgebra_succ (B : StarSubalgebra ℂ C) (X : ℕ → C) (n : ℕ) :
    finiteExtensionAlgebra B X (n + 1) =
      (StarAlgebra.adjoin ℂ ((finiteExtensionAlgebra B X n : Set C) ∪ {X n})).topologicalClosure :=
  le_antisymm
    (finiteExtensionAlgebra_le B _ X (n + 1)
      (fun _ hx => subset_closure (StarAlgebra.subset_adjoin ℂ _
        (Or.inl (finiteExtensionAlgebra_base_le B X n hx))))
      (fun _ hk => (Nat.lt_succ_iff_lt_or_eq.mp hk).elim
        (fun hkn => subset_closure (StarAlgebra.subset_adjoin ℂ _
          (Or.inl (finiteExtensionAlgebra_generator_mem B X hkn))))
        (fun hkn => hkn.symm ▸ subset_closure (StarAlgebra.subset_adjoin ℂ _ (Or.inr rfl))))
      isClosed_closure)
    (StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le (fun _ hx =>
      hx.elim (fun hx => finiteExtensionAlgebra_mono B X (Nat.le_succ n) hx)
        (fun hx => hx.symm ▸ finiteExtensionAlgebra_generator_mem B X (Nat.lt_succ_self n))))
      (finiteExtensionAlgebra_isClosed B X (n + 1)))

theorem finiteExtensionAlgebra_le_countable (B : StarSubalgebra ℂ C) (X : ℕ → C) (n : ℕ) :
    finiteExtensionAlgebra B X n ≤ countableExtensionAlgebra B X :=
  finiteExtensionAlgebra_le B _ X n
    (fun _ hx => subset_closure (StarAlgebra.subset_adjoin ℂ _ (Or.inl hx)))
    (fun k _ => subset_closure (StarAlgebra.subset_adjoin ℂ _ (Or.inr ⟨k, rfl⟩))) isClosed_closure

theorem countableExtensionAlgebra_le_of_stages (B T : StarSubalgebra ℂ C) (X : ℕ → C)
    (hT : IsClosed (T : Set C)) (hN : ∀ n, finiteExtensionAlgebra B X n ≤ T) :
    countableExtensionAlgebra B X ≤ T :=
  StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le (fun _ hx =>
    hx.elim (fun hx => hN 0 (finiteExtensionAlgebra_base_le B X 0 hx))
      (fun ⟨k, he⟩ => he ▸ hN (k + 1)
        (finiteExtensionAlgebra_generator_mem B X (Nat.lt_succ_self k))))) hT

theorem countableExtensionAlgebra_eq_closed_iSup (B : StarSubalgebra ℂ C) (X : ℕ → C) :
    countableExtensionAlgebra B X = (⨆ n, finiteExtensionAlgebra B X n).topologicalClosure :=
  le_antisymm
    (countableExtensionAlgebra_le_of_stages B _ X isClosed_closure (fun n =>
      (le_iSup (finiteExtensionAlgebra B X) n).trans (StarSubalgebra.le_topologicalClosure _)))
    (StarSubalgebra.topologicalClosure_minimal
      (iSup_le (finiteExtensionAlgebra_le_countable B X)) isClosed_closure)

/-- The norm-closed union of the finite stages is exactly the countable generated algebra. -/
theorem finiteExtensionAlgebra_closure_union (B : StarSubalgebra ℂ C) (X : ℕ → C) :
    closure (⋃ n, (finiteExtensionAlgebra B X n : Set C)) = (countableExtensionAlgebra B X : Set C) :=
  (congrArg closure (StarSubalgebra.coe_iSup_of_directed
    (finiteExtensionAlgebra_mono B X).directed_le).symm).trans
      (congrArg (fun S : StarSubalgebra ℂ C => (S : Set C))
        (countableExtensionAlgebra_eq_closed_iSup B X).symm)

theorem finiteExtensionAlgebra_union_dense (B : StarSubalgebra ℂ C) (X : ℕ → C)
    (hgen : countableExtensionAlgebra B X = ⊤) :
    Dense (⋃ n, (finiteExtensionAlgebra B X n : Set C)) :=
  dense_iff_closure_eq.mpr ((finiteExtensionAlgebra_closure_union B X).trans
    (congrArg (fun S : StarSubalgebra ℂ C => (S : Set C)) hgen))

/-- The distinguished coefficient factor and each singly generated C*-factor. -/
noncomputable def sequenceFactorAlgebra (B : StarSubalgebra ℂ C) (X : ℕ → C) :
    Option ℕ → StarSubalgebra ℂ C :=
  fun i => i.elim B (fun k => StarAlgebra.elemental ℂ (X k))

theorem finiteExtensionAlgebra_eq_grouped (B : StarSubalgebra ℂ C) (X : ℕ → C) (n : ℕ) :
    finiteExtensionAlgebra B X n =
      (StarAlgebra.adjoin ℂ {a | ∃ i : {r : Option ℕ | r.elim True (fun k => k < n)},
        a ∈ sequenceFactorAlgebra B X i.val}).topologicalClosure := by
  apply le_antisymm
  · exact finiteExtensionAlgebra_le B _ X n
      (fun _ hx => subset_closure (StarAlgebra.subset_adjoin ℂ _ ⟨⟨none, trivial⟩, hx⟩))
      (fun k hk => subset_closure (StarAlgebra.subset_adjoin ℂ _
        ⟨⟨some k, hk⟩, StarAlgebra.elemental.self_mem ℂ (X k)⟩)) isClosed_closure
  · apply StarSubalgebra.topologicalClosure_minimal _ (finiteExtensionAlgebra_isClosed B X n)
    apply StarAlgebra.adjoin_le
    rintro a ⟨⟨r, hr⟩, ha⟩
    cases r with
    | none => exact finiteExtensionAlgebra_base_le B X n ha
    | some k =>
      exact StarAlgebra.elemental.le_of_mem (finiteExtensionAlgebra_isClosed B X n)
        (finiteExtensionAlgebra_generator_mem B X hr) ha

/-- The actual finite-stage algebra is free from the next singly generated C*-factor. -/
theorem finiteExtensionAlgebra_free_next (B : StarSubalgebra ℂ C) (X : ℕ → C)
    (φ : C →L[ℂ] ℂ) (hφ : φ 1 = 1)
    (hf : FreeFactorFamily (fun i => (sequenceFactorAlgebra B X i).toSubalgebra) φ.toLinearMap)
    (n : ℕ) : FreeFactorFamily (fun b : Bool => if b then
      (finiteExtensionAlgebra B X n).toSubalgebra
      else (StarAlgebra.elemental ℂ (X n)).toSubalgebra) φ.toLinearMap :=
  let hn : (sequenceFactorAlgebra B X (some n)).topologicalClosure =
      StarAlgebra.elemental ℂ (X n) :=
    SetLike.coe_injective (StarAlgebra.elemental.isClosed ℂ (X n)).closure_eq
  (congrArg₂ (fun P Q : StarSubalgebra ℂ C => FreeFactorFamily
    (fun b : Bool => if b then P.toSubalgebra else Q.toSubalgebra) φ.toLinearMap)
    (finiteExtensionAlgebra_eq_grouped B X n).symm hn).mp
      (freeFactorFamily_initial_and_next (sequenceFactorAlgebra B X) φ hφ hf n)

end CStarAbsorption
