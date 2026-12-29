import Microstates.RowGraph

namespace Microstates.AttachmentGraph
open CStarAbsorption PairedLaw ProjectionCorner CornerRepresentation MatrixFrame SummandFree
  MomentClosure DensePair
open scoped ComplexOrder
noncomputable section
variable {A B C M G I J : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [CStarAlgebra C] [CStarAlgebra M] [Group G] [Fintype I] [Fintype J] [Nonempty J]
    (τ : FaithfulTracialState A) (σ : FaithfulTracialState B)
    (l : C →⋆ₐ[ℂ] A) (j : C →⋆ₐ[ℂ] B) (f : I → M →ₗ[ℂ] A)

omit [PartialOrder A] [PartialOrder B] [StarOrderedRing A] [StarOrderedRing B] in
theorem ranges :
    (PairedLaw.left (l.prod j).range).range = l.range ∧
    (PairedLaw.right (l.prod j).range).range = j.range := by
  constructor
  · apply le_antisymm
    · rintro _ ⟨⟨_,⟨x,rfl⟩⟩,rfl⟩
      exact ⟨x,rfl⟩
    · rintro _ ⟨x,rfl⟩
      exact ⟨⟨_,⟨x,rfl⟩⟩,rfl⟩
  · apply le_antisymm
    · rintro _ ⟨⟨_,⟨x,rfl⟩⟩,rfl⟩
      exact ⟨x,rfl⟩
    · rintro _ ⟨x,rfl⟩
      exact ⟨⟨_,⟨x,rfl⟩⟩,rfl⟩

omit [Fintype I] [PartialOrder B] [StarOrderedRing B] in
theorem dense (h : FamilyExtension.Model τ l f) (r : ∀ i, Rep (G := G) (f i 1))
    (hr : ∀ i, Set.range (f i) ⊆ CornerGroupClosure.space τ (r i))
    (E : StarSubalgebra ℂ (A × B)) (sub : (l.prod j).range ≤ E)
    (mem : ∀ i g, (r i).val g ∈ (PairedLaw.left E).range) :
    DenseImage τ (PairedLaw.left E) := by
  let P := (PairedLaw.left E).range
  let Q := BoundedClosure.algebra τ P
  have base : Set.range l ⊆ Q := by
    rintro _ ⟨x,rfl⟩
    exact BoundedClosure.inc τ P ⟨⟨_,sub ⟨x,rfl⟩⟩,rfl⟩
  have rows (i) : Set.range (f i) ⊆ Q := by
    intro x hx ε he
    obtain ⟨a,ha,eq⟩ := hr i hx ε he
    have k : Submodule.span ℂ (Set.range (r i).val) ≤ P.toSubalgebra.toSubmodule :=
      Submodule.span_le.mpr (by rintro _ ⟨g,rfl⟩; exact mem i g)
    exact ⟨a,k ha,eq⟩
  intro x ε he
  obtain ⟨_,⟨y,rfl⟩,hy⟩ := WickJoint.twice τ P (h.generate Q base rows x) ε he
  exact ⟨y,hy⟩

set_option maxHeartbeats 1200000 in
theorem realize (e : G ≃* FreeGroup (J × Unit)) (h : FamilyExtension.Model τ l f)
    (hp : ∀ i, f i 1 ∈ l.range) (fr : Frame σ j.range)
    (matchBase : ∀ c, τ.positiveMap (l c) = σ.positiveMap (j c))
    (r : ∀ i, Rep (G := G) (f i 1))
    (hz : ∀ i g, g ≠ 1 → τ.positiveMap ((r i).val g) = 0)
    (inc : ∀ i g, (r i).val g ∈ Set.range (f i))
    (hr : ∀ i, Set.range (f i) ⊆ CornerGroupClosure.space τ (r i)) :
    ∃ E : StarSubalgebra ℂ (A × B), (l.prod j).range ≤ E ∧ Matches τ σ E ∧
      DenseImage τ (PairedLaw.left E) ∧ Frame σ (PairedLaw.right E).range := by
  let D := (l.prod j).range
  have old : Matches τ σ D := by
    rintro _ ⟨c,rfl⟩
    exact matchBase c
  let p : I → Support A := fun i => ⟨f i 1,idem (r i),adjoint (r i),
    fun eq => h.weight i (by rw [eq,map_zero])⟩
  obtain ⟨L,R⟩ := ranges l j
  obtain ⟨E,sub,ok,m,mem,_⟩ := RowGraph.realize τ σ D p r e old (R.symm ▸ fr)
    (fun i => L.symm ▸ hp i) hz (compressed l.range f) h.free
    (fun i g _ => inc i g) (rest l.range f)
    (by rw [L]; exact fun _ _ hx => StarAlgebra.subset_adjoin ℂ _ (Or.inl hx))
    (fun i k ne g => StarAlgebra.subset_adjoin ℂ _ (Or.inr ⟨k,ne,inc k g⟩))
    (fun i x hx => ⟨x,hx,rfl⟩) Finset.univ
  exact ⟨E,sub,ok,dense τ l j f h r hr E sub (fun i => mem i (Finset.mem_univ _)),m⟩

end
end Microstates.AttachmentGraph
