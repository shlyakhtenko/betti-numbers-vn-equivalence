import CStarAbsorption.FiniteExtensionAlgebras
import CStarAbsorption.SemicircularCAAPStep

/-! Norm generation transported into the actual closed stage subalgebras. -/
namespace CStarAbsorption
variable {C : Type*} [CStarAlgebra C]

theorem subtype_map_closed_adjoin (N : StarSubalgebra ℂ C)
    (hN : IsClosed (N : Set C)) (s : Set N) :
    ((StarAlgebra.adjoin ℂ s).topologicalClosure).map N.subtype =
      (StarAlgebra.adjoin ℂ (N.subtype '' s)).topologicalClosure := by
  rw [← StarSubalgebra.topologicalClosure_map _ N.subtype
    hN.isClosedMap_subtype_val continuous_subtype_val, StarAlgHom.map_adjoin]

theorem intrinsic_closed_generation (L N : StarSubalgebra ℂ C)
    (hN : IsClosed (N : Set C)) (hLN : L ≤ N) (x : N)
    (hgen : (StarAlgebra.adjoin ℂ ((L : Set C) ∪ {x.val})).topologicalClosure = N) :
    (StarAlgebra.adjoin ℂ ((L.comap N.subtype : Set N) ∪ {x})).topologicalClosure = ⊤ := by
  apply StarSubalgebra.map_injective (f := N.subtype) Subtype.val_injective
  rw [subtype_map_closed_adjoin N hN, Set.image_union, Set.image_singleton,
    ← StarSubalgebra.coe_map, subtype_map_comap_of_le N L hLN,
    ← StarAlgHom.range_eq_map_top, starSubalgebra_subtype_range]
  exact hgen

theorem subtype_elemental_eq_comap (N : StarSubalgebra ℂ C)
    (hN : IsClosed (N : Set C)) (x : N) :
    StarAlgebra.elemental ℂ x = (StarAlgebra.elemental ℂ x.val).comap N.subtype := by
  apply StarSubalgebra.map_injective (f := N.subtype) Subtype.val_injective
  rw [subtype_map_comap_of_le N _ (StarAlgebra.elemental.le_of_mem hN x.property)]
  simpa only [Set.image_singleton] using subtype_map_closed_adjoin N hN {x}

theorem finiteExtensionAlgebra_intrinsic_generation
    (B : StarSubalgebra ℂ C) (X : ℕ → C) (n : ℕ) :
    (StarAlgebra.adjoin ℂ
      (( (finiteExtensionAlgebra B X n).comap (finiteExtensionAlgebra B X (n + 1)).subtype :
        Set (finiteExtensionAlgebra B X (n + 1))) ∪
      {⟨X n, finiteExtensionAlgebra_generator_mem B X (Nat.lt_succ_self n)⟩})).topologicalClosure = ⊤ :=
  intrinsic_closed_generation _ _ (finiteExtensionAlgebra_isClosed B X (n + 1))
    (finiteExtensionAlgebra_mono B X (Nat.le_succ n)) _
    (finiteExtensionAlgebra_succ B X n).symm

theorem freeFactorFamily_subtype_comap {ι : Type*} (N : StarSubalgebra ℂ C)
    (S : ι → StarSubalgebra ℂ C) (φ : C →ₗ[ℂ] ℂ)
    (hf : FreeFactorFamily (fun i => (S i).toSubalgebra) φ) :
    FreeFactorFamily (fun i => ((S i).comap N.subtype).toSubalgebra)
      (φ.comp N.subtype.toAlgHom.toLinearMap) :=
  freeFactorFamily_pullback N.subtype.toAlgHom _ _ φ (fun _ _ ha => ha) hf

theorem finiteExtensionAlgebra_intrinsic_free_next
    (B : StarSubalgebra ℂ C) (X : ℕ → C) (φ : C →L[ℂ] ℂ) (hφ : φ 1 = 1)
    (hf : FreeFactorFamily (fun i => (sequenceFactorAlgebra B X i).toSubalgebra) φ.toLinearMap)
    (n : ℕ) :
    FreeFactorFamily (fun b : Bool => if b then
      ((finiteExtensionAlgebra B X n).comap (finiteExtensionAlgebra B X (n + 1)).subtype).toSubalgebra
      else (StarAlgebra.elemental ℂ
        (⟨X n, finiteExtensionAlgebra_generator_mem B X (Nat.lt_succ_self n)⟩ :
          finiteExtensionAlgebra B X (n + 1))).toSubalgebra)
      (φ.toLinearMap.comp (finiteExtensionAlgebra B X (n + 1)).subtype.toAlgHom.toLinearMap) := by
  rw [subtype_elemental_eq_comap _ (finiteExtensionAlgebra_isClosed B X (n + 1))]
  exact freeFactorFamily_pullback (finiteExtensionAlgebra B X (n + 1)).subtype.toAlgHom
    _ _ φ.toLinearMap (fun b a ha => by cases b <;> exact ha)
    (finiteExtensionAlgebra_free_next B X φ hφ hf n)

end CStarAbsorption
