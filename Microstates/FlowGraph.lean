import Microstates.FlowPair
import Microstates.FreeComparison

namespace Microstates.FlowGraph
open FlowModel PairedLaw
open CStarAbsorption FreeConjugation WickChain
open scoped ComplexOrder Classical
noncomputable section
variable {G A B : Type} [Group G]
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  {τ : FaithfulTracialState A} {σ : FaithfulTracialState B}
  {u : G →* A} {v : G →* B} {S : ℕ → A} {T : ℕ → B}

def graph (u : G →* A) (v : G →* B) (S : ℕ → A) (T : ℕ → B) :=
  StarAlgebra.adjoin ℂ {a | ∃ i, a ∈ paired u v S T i}

local notation "Graph" => graph u v S T

omit [PartialOrder A] [PartialOrder B] [StarOrderedRing A] [StarOrderedRing B] in
theorem base (g : G) : (u g,v g) ∈ Graph := by
  apply StarAlgebra.subset_adjoin
  exact ⟨none,StarAlgebra.subset_adjoin ℂ (component (u.prod v) (fun n => (S n,T n)) none)
    (show (u g,v g) ∈ Set.range (u.prod v) from ⟨g,rfl⟩)⟩

omit [PartialOrder A] [PartialOrder B] [StarOrderedRing A] [StarOrderedRing B] in
theorem noise (n : ℕ) : (S n,T n) ∈ Graph := by
  apply StarAlgebra.subset_adjoin
  exact ⟨some n,StarAlgebra.subset_adjoin ℂ ({(S n,T n)} : Set (A × B)) rfl⟩

theorem dense (M : Model τ u S) {R : Type} [Ring R] [StarRing R] [Algebra ℂ R]
    (f : R →⋆ₐ[ℂ] A) (hg : ∀ g, u g ∈ f.range) (hs : ∀ n, S n ∈ f.range) :
    DensePair.DenseImage τ f := by
  intro a ε he
  obtain ⟨_,⟨x,rfl⟩,h⟩ := M.total f.range hg hs a ε he
  exact ⟨x,h⟩

variable (M : Model τ u S) (N : Model σ v T)
include M N

theorem agreeLaw : Matches τ σ Graph := by
  intro a ha
  refine FreeComparison.compare (D := paired u v S T)
    (StarAlgHom.fst ℂ A B) (StarAlgHom.snd ℂ A B)
    τ.normalized σ.normalized M.free N.free ?_ ?_ ?_ ha
  · rintro (_|n) x hx
    · exact FlowPair.group M N hx
    · exact FlowPair.noise M N n hx
  · exact fun i _ hx => project M (StarAlgHom.fst ℂ A B) (w := u.prod v)
      (R := fun n => (S n,T n)) (fun _ => rfl) (fun _ => rfl) i hx
  · exact fun i _ hx => project N (StarAlgHom.snd ℂ A B) (w := u.prod v)
      (R := fun n => (S n,T n)) (fun _ => rfl) (fun _ => rfl) i hx

theorem identify :
    ∃ e : A ≃⋆ₐ[ℂ] B, (∀ a, σ.positiveMap (e a) = τ.positiveMap a) ∧
      (∀ g, e (u g) = v g) ∧ ∀ n, e (S n) = T n := by
  have l := dense M (left Graph) (fun g => ⟨⟨_,base g⟩,rfl⟩) (fun n => ⟨⟨_,noise n⟩,rfl⟩)
  have r := dense N (right Graph) (fun g => ⟨⟨_,base g⟩,rfl⟩) (fun n => ⟨⟨_,noise n⟩,rfl⟩)
  obtain ⟨e,tr,agree⟩ := DenseExtension.extend τ σ (left Graph) (right Graph)
    M.onto N.onto l r (fun x => agreeLaw M N _ x.property)
  exact ⟨e,tr,fun g => agree ⟨_,base g⟩,fun n => agree ⟨_,noise n⟩⟩

end
end Microstates.FlowGraph
