import Microstates.FrameTransfer

namespace Microstates.FiniteHaar
open CStarAbsorption MatrixFrame CornerRepresentation ProjectionCorner FrameTransfer
  SupportedHaar JointCornerWord CommonFreeness
open scoped ComplexOrder
noncomputable section
variable {A I : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A) (s : Support A) (B : StarSubalgebra ℂ A)

abbrev Row := Rep (G := FreeGroup Unit) s.p

def family (r : I → Row s) : Option I → Set A
  | none => compressed s B
  | some i => {x | ∃ g, g ≠ 1 ∧ (r i).val g = x}

omit [PartialOrder A] [StarOrderedRing A] in
theorem mul (hp : s.p ∈ B) (a b : A) (ha : a ∈ compressed s B) (hb : b ∈ compressed s B) :
    a*b ∈ compressed s B := by
  obtain ⟨a,ha,rfl⟩ := ha
  obtain ⟨b,hb,rfl⟩ := hb
  refine ⟨a*s.p*b,B.mul_mem (B.mul_mem ha hp) hb,?_⟩
  simp only [← mul_assoc]
  rw [mul_assoc (s.p*a) s.p s.p,s.idem]

theorem build (hp : s.p ∈ B) (fr : Frame τ B) (l : Finset I) :
    ∃ (r : I → Row s) (M : StarSubalgebra ℂ A), Frame τ M ∧ B ≤ M ∧
      (∀ i ∈ l, ∀ g, (r i).val g ∈ M) ∧
      (∀ N : StarSubalgebra ℂ A, B ≤ N → (∀ i ∈ l, ∀ g, (r i).val g ∈ N) → M ≤ N) ∧
      (∀ i ∈ l, ∀ g, g ≠ 1 → τ.positiveMap ((r i).val g) = 0) ∧
      ∀ v : I → Row s, (∀ i ∈ l, v i = r i) → Joint τ (family s B v) (tags l) := by
  classical
  induction l using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => ⟨fun _ => s.p,rfl,fun _ _ => s.idem.symm,fun _ => s.adj⟩,
      B,fr,le_rfl,by simp,fun _ h _ => h,by simp,?_⟩
    intro v _ i x hx
    have e {j : Option I} (h : j ∈ tags (∅ : Finset I)) : j = none := by
      cases j with
      | none => rfl
      | some a => exact (Finset.notMem_empty a (h a rfl)).elim
    cases hx with
    | single _ _ z => exact z
    | cons hi _ _ ne tail => exact (ne ((e hi).trans (e (first tail)).symm)).elim
  | @insert k l hk ih =>
    obtain ⟨r,M,m,sub,mem,gen,z,joint⟩ := ih
    obtain ⟨u,hu,hf,next⟩ := attach τ M s (sub hp) m
    let w := Function.update r k u
    have wk : w k = u := Function.update_self _ _ _
    have wl (i) (hi : i ∈ l) : w i = r i :=
      Function.update_of_ne (fun (e : i = k) => hk (e ▸ hi)) _ _
    have inc : M ≤ enlarge M u := fun _ h => StarAlgebra.subset_adjoin ℂ _ (Or.inl h)
    refine ⟨w,enlarge M u,next,sub.trans inc,?_,?_,?_,?_⟩
    · intro i hi g
      rcases Finset.mem_insert.mp hi with rfl|h
      · rw [wk]; exact StarAlgebra.subset_adjoin ℂ _ (Or.inr ⟨g,rfl⟩)
      · rw [wl i h]; exact inc (mem i h g)
    · intro N h a
      have t := gen N h (fun i hi g => by rw [← wl i hi]; exact a i (by simp [hi]) g)
      apply StarAlgebra.adjoin_le
      rintro _ (b|⟨g,rfl⟩)
      · exact t b
      · rw [← wk]; exact a k (by simp) g
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl|h
      · rw [wk]; exact hu
      · rw [wl i h]; exact z i h
    · intro v hv
      have eq (i) (hi : i ∈ l) : v i = r i := (hv i (by simp [hi])).trans (wl i hi)
      have e : tags (insert k l) = insert (some k) (tags l) := by
        ext i
        cases i <;> simp [tags]
      rw [e]
      refine insertFree (joint v eq) hf ?_ ?_ (mul s M (sub hp))
      · rintro _ ⟨g,ne,rfl⟩
        rw [show v k = u from (hv k (by simp)).trans wk]
        exact ⟨g,ne,rfl⟩
      · rintro (_|i) hi x hx
        · obtain ⟨a,ha,rfl⟩ := hx
          exact ⟨a,sub ha,rfl⟩
        · obtain ⟨g,_,rfl⟩ := hx
          have h := hi i rfl
          rw [eq i h]
          exact ⟨_,mem i h g,by rw [CornerRepresentation.left,CornerRepresentation.right]⟩

end
end Microstates.FiniteHaar
