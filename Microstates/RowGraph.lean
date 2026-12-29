import Microstates.TowerGraph

namespace Microstates.RowGraph
open CStarAbsorption PairedLaw ProjectionCorner CornerRepresentation RepMatch TowerGraph
  MatrixFrame RankFrame
open scoped ComplexOrder
noncomputable section
variable {A B G I J : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Group G] [Fintype J] [Nonempty J]
  (τ : FaithfulTracialState A) (σ : FaithfulTracialState B) (D : StarSubalgebra ℂ (A × B))
  (p : I → Support A) (r : ∀ i, Rep (G := G) (p i).p)

theorem realize (e : G ≃* FreeGroup (J × Unit)) (old : Matches τ σ D)
    (fr : Frame σ (PairedLaw.right D).range) (hp : ∀ i, (p i).p ∈ (PairedLaw.left D).range)
    (hz : ∀ i g, g ≠ 1 → τ.positiveMap ((r i).val g) = 0)
    (S : I → Bool → Set A) (hf : ∀ i, CornerWord.Free τ (S i))
    (hr : ∀ i g, g ≠ 1 → (r i).val g ∈ S i true)
    (Q : I → StarSubalgebra ℂ A) (hq : ∀ i, (PairedLaw.left D).range ≤ Q i)
    (other : ∀ i j, j ≠ i → ∀ g, (r j).val g ∈ Q i)
    (cut : ∀ i x, x ∈ Q i → (p i).p*x*(p i).p ∈ S i false)
    (l : Finset I) :
    ∃ E : StarSubalgebra ℂ (A × B), D ≤ E ∧ Matches τ σ E ∧
      Frame σ (PairedLaw.right E).range ∧
      (∀ i ∈ l, ∀ g, (r i).val g ∈ (PairedLaw.left E).range) ∧
      ∀ N : StarSubalgebra ℂ A, (PairedLaw.left D).range ≤ N →
        (∀ i ∈ l, ∀ g, (r i).val g ∈ N) → (PairedLaw.left E).range ≤ N := by
  classical
  induction l using Finset.induction_on with
  | empty => exact ⟨D,le_rfl,old,fr,by simp,fun _ h _ => h⟩
  | @insert k l hk ih =>
    obtain ⟨E,sub,law,m,mem,gen⟩ := ih
    have hs : (p k).p ∈ (PairedLaw.left E).range := by
      obtain ⟨x,hx⟩ := hp k
      exact ⟨⟨x.val,sub x.property⟩,hx⟩
    obtain ⟨t,ht⟩ := support τ σ E law (p k) hs
    have hq' : t.p ∈ (PairedLaw.right E).range := ⟨⟨_,ht⟩,rfl⟩
    obtain ⟨u,T,hu,free,b,a,next⟩ := RankFrame.attach σ t _ e hq' m
    let F := extendBase E (both (r k) u)
    have inc : E ≤ F := fun _ h => StarAlgebra.subset_adjoin ℂ _ (Or.inl h)
    have L : (PairedLaw.left F).range = extendBase (PairedLaw.left E).range (r k) :=
      projection E (StarAlgHom.fst ℂ A B) (both (r k) u) (r k) (fun _ => rfl)
    have R : (PairedLaw.right F).range = extendBase (PairedLaw.right E).range u :=
      projection E (StarAlgHom.snd ℂ A B) (both (r k) u) u (fun _ => rfl)
    refine ⟨F,sub.trans inc,?_,R.symm ▸ next,?_,?_⟩
    · have incl := gen (Q k) (hq k) (fun j hj => other k j (fun h => hk (h ▸ hj)))
      exact agree τ σ (r k) u E ht (CornerTrace.positive (p k) τ).ne' law (hz k) hu
        (hf k) free (fun x hx => cut k _ (incl ⟨⟨x,hx⟩,rfl⟩))
        (fun x hx => b _ ⟨⟨x,hx⟩,rfl⟩) (hr k) a
    · rw [L]
      intro i hi g
      rcases Finset.mem_insert.mp hi with rfl|h
      · exact StarAlgebra.subset_adjoin ℂ _ (Or.inr ⟨g,rfl⟩)
      · exact StarAlgebra.subset_adjoin ℂ _ (Or.inl (mem i h g))
    · rw [L]
      intro N base rows
      have h := gen N base (fun i hi => rows i (by simp [hi]))
      apply StarAlgebra.adjoin_le
      rintro _ (hx|⟨g,rfl⟩)
      · exact h hx
      · exact rows k (by simp) g

end
end Microstates.RowGraph
