import Microstates.FrameLaw
import Microstates.SupportedHaar

namespace Microstates.FrameTransfer
open ProjectionCorner CStarAbsorption MatrixFrame BoundedClosure MomentClosure
  CornerRepresentation SupportedHaar
open scoped ComplexOrder
noncomputable section
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A) (B C : StarSubalgebra ℂ A)

theorem transfer (fr : Frame τ B) (h : C ≤ algebra τ B) (k : B ≤ algebra τ C) :
    Frame τ C := by
  obtain ⟨X,L,sa,gen⟩ := fr
  have hf := WickJoint.freeClosure τ _ (WickOutput.free τ.normalized τ.tracial sa L)
  have hw := HigherWick.standard τ.normalized B.one_mem L
  refine ⟨X,FrameLaw.law τ.normalized hf h ?_ hw,sa,?_⟩
  · intro i
    exact inc τ (WickSpan.sides B X (some i))
      (StarAlgebra.subset_adjoin ℂ {X i} (Set.mem_singleton _))
  · intro M sub hm x
    apply WickJoint.twice τ M
    apply gen _ _ (fun i => inc τ M (hm i))
    intro b hb ε he
    obtain ⟨c,hc,e⟩ := (show b ∈ close τ C from k hb) ε he
    exact ⟨c,sub hc,e⟩

def enlarge {p : A} (r : Rep (G := FreeGroup Unit) p) :=
  StarAlgebra.adjoin ℂ ((B : Set A) ∪ Set.range r.val)

theorem attach (s : Support A) (hp : s.p ∈ B) (fr : Frame τ B) :
    ∃ r : Rep (G := FreeGroup Unit) s.p,
      (∀ g, g ≠ 1 → τ.positiveMap (r.val g) = 0) ∧
      CornerWord.Free τ (CyclicHaar.letters (compressed s B) r) ∧
      Frame τ (enlarge B r) := by
  obtain ⟨r,y,hz,hf,inside,back,next⟩ := extract s τ B hp fr
  refine ⟨r,hz,hf,transfer τ _ _ next ?_ ?_⟩
  · let M := StarAlgebra.adjoin ℂ (insert y (B : Set A))
    have sub : B ≤ M := fun _ h => StarAlgebra.subset_adjoin ℂ _ (Or.inr h)
    apply StarAlgebra.adjoin_le
    rintro _ (h|⟨g,rfl⟩)
    · exact inc τ M (sub h)
    · exact inside M (sub hp) (StarAlgebra.subset_adjoin ℂ _ (Or.inl rfl)) g
  · apply StarAlgebra.adjoin_le
    rintro _ (rfl|h)
    · exact back (enlarge B r) (fun g => StarAlgebra.subset_adjoin ℂ _ (Or.inr ⟨g,rfl⟩))
    · exact inc τ (enlarge B r) (StarAlgebra.subset_adjoin ℂ _ (Or.inl h))

/-- Successive adjunctions, allowing repeated supports. -/
inductive Tower : List (Support A) → StarSubalgebra ℂ A → StarSubalgebra ℂ A → Prop
  | nil (M) : Tower [] M M
  | cons {M N l} (s : Support A) (r : Rep (G := FreeGroup Unit) s.p)
      (hp : s.p ∈ M) (hz : ∀ g, g ≠ 1 → τ.positiveMap (r.val g) = 0)
      (hf : CornerWord.Free τ (CyclicHaar.letters (compressed s M) r))
      (tail : Tower l (enlarge M r) N) : Tower (s :: l) M N

theorem iterate (l : List (Support A)) (hp : ∀ s ∈ l, s.p ∈ B) (fr : Frame τ B) :
    ∃ M, Tower τ l B M ∧ Frame τ M := by
  induction l generalizing B with
  | nil => exact ⟨B,.nil _,fr⟩
  | cons s l ih =>
    have h := hp s List.mem_cons_self
    obtain ⟨r,hz,hf,next⟩ := attach τ B s h fr
    have sub : B ≤ enlarge B r := fun _ hb => StarAlgebra.subset_adjoin ℂ _ (Or.inl hb)
    obtain ⟨M,t,f⟩ := ih _ (fun a ha => sub (hp a (List.mem_cons_of_mem _ ha))) next
    exact ⟨M,.cons s r h hz hf t,f⟩

end
end Microstates.FrameTransfer
