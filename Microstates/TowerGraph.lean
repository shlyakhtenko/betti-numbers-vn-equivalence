import Microstates.RepMatch
import Microstates.RankFrame

namespace Microstates.TowerGraph
open CStarAbsorption PairedLaw ProjectionCorner CornerRepresentation RepMatch FrameTransfer
open scoped ComplexOrder
noncomputable section
variable {A B C : Type} [CStarAlgebra A] [CStarAlgebra B] [CStarAlgebra C]

theorem projection {G : Type} [Group G] (D : StarSubalgebra ℂ A) (f : A →⋆ₐ[ℂ] B)
    {p : A} {q : B} (r : Rep (G := G) p) (u : Rep (G := G) q)
    (e : ∀ g, f (r.val g) = u.val g) :
    (f.comp (RankFrame.extendBase D r).subtype).range = RankFrame.extendBase (f.comp D.subtype).range u := by
  apply le_antisymm
  · have sub : RankFrame.extendBase D r ≤ (RankFrame.extendBase (f.comp D.subtype).range u).comap f := by
      apply StarAlgebra.adjoin_le
      rintro x (hx|⟨g,rfl⟩)
      · exact StarAlgebra.subset_adjoin ℂ _ (Or.inl ⟨⟨x,hx⟩,rfl⟩)
      · exact StarAlgebra.subset_adjoin ℂ _ (Or.inr ⟨g,(e g).symm⟩)
    rintro _ ⟨x,rfl⟩
    exact sub x.property
  · apply StarAlgebra.adjoin_le
    rintro _ (⟨x,rfl⟩|⟨g,rfl⟩)
    · exact ⟨⟨x.val,StarAlgebra.subset_adjoin ℂ _ (Or.inl x.property)⟩,rfl⟩
    · exact ⟨⟨r.val g,StarAlgebra.subset_adjoin ℂ _ (Or.inr ⟨g,rfl⟩)⟩,e g⟩

variable [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]
  (τ : FaithfulTracialState A) (σ : FaithfulTracialState B) (D : StarSubalgebra ℂ (A × B))

omit [StarOrderedRing A] [StarOrderedRing B] in
theorem support (old : Matches τ σ D) (s : Support A) (hp : s.p ∈ (left D).range) :
    ∃ t : Support B, (s.p,t.p) ∈ D := by
  obtain ⟨x,hx⟩ := hp
  change PairedLaw.left D x = s.p at hx
  have eq : right D (x*x-x) = 0 := (zero τ σ D old _).mp (by
    rw [map_sub,map_mul,hx,s.idem,sub_self])
  rw [map_sub,map_mul,sub_eq_zero] at eq
  have adj : right D (star x-x) = 0 := (zero τ σ D old _).mp (by
    rw [map_sub,map_star,hx,s.adj,sub_self])
  rw [map_sub,map_star,sub_eq_zero] at adj
  have ne : right D x ≠ 0 := fun h => s.ne (hx.symm.trans ((zero τ σ D old x).mpr h))
  refine ⟨⟨right D x,eq,adj,ne⟩,?_⟩
  rw [← hx]
  exact x.property

theorem realize {M N : StarSubalgebra ℂ A} {l : List (Support A)}
    (tower : Tower τ l M N) (old : Matches τ σ D)
    (eq : (PairedLaw.left D).range = M) (fr : MatrixFrame.Frame σ (PairedLaw.right D).range) :
    ∃ E : StarSubalgebra ℂ (A × B), D ≤ E ∧ Matches τ σ E ∧
      (PairedLaw.left E).range = N ∧ MatrixFrame.Frame σ (PairedLaw.right E).range := by
  induction tower generalizing D with
  | nil => exact ⟨D,le_rfl,old,eq,fr⟩
  | @cons M N l s r hp hz hf _ ih =>
    subst M
    obtain ⟨t,ht⟩ := support τ σ D old s hp
    have hq : t.p ∈ (PairedLaw.right D).range := ⟨⟨_,ht⟩,rfl⟩
    obtain ⟨u,hu,free,next⟩ := attach σ _ t hq fr
    let E := enlarge D (both r u)
    have incl : D ≤ E := fun _ h => StarAlgebra.subset_adjoin ℂ _ (Or.inl h)
    have law : Matches τ σ E := by
      refine agree τ σ r u D ht (CornerTrace.positive s τ).ne' old hz hu hf free ?_ ?_
        (fun g ng => ⟨g,ng,rfl⟩) (fun g ng => ⟨g,ng,rfl⟩)
      · exact fun x hx => ⟨x.1,⟨⟨x,hx⟩,rfl⟩,rfl⟩
      · exact fun x hx => ⟨x.2,⟨⟨x,hx⟩,rfl⟩,rfl⟩
    have L : (PairedLaw.left E).range = enlarge (PairedLaw.left D).range r :=
      projection D (StarAlgHom.fst ℂ A B) (both r u) r (fun _ => rfl)
    have R : (PairedLaw.right E).range = enlarge (PairedLaw.right D).range u :=
      projection D (StarAlgHom.snd ℂ A B) (both r u) u (fun _ => rfl)
    obtain ⟨F,sub,ok,a,b⟩ := ih E law L (R.symm ▸ next)
    exact ⟨F,incl.trans sub,ok,a,b⟩

end
end Microstates.TowerGraph
