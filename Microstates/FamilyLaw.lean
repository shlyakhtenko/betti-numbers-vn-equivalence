import Microstates.AttachmentLaw

/-! Simultaneous comparison of finitely many freely attached corners.
A single identity projection gives the ordinary free product case. -/
namespace Microstates.FamilyLaw
open CStarAbsorption CornerWord PairedLaw AttachmentLaw SummandFree
open scoped ComplexOrder
noncomputable section
variable {A B M I : Type} [CStarAlgebra A] [PartialOrder A] [CStarAlgebra B] [PartialOrder B]
    [CStarAlgebra M] (f : I → M →ₗ[ℂ] A) (g : I → M →ₗ[ℂ] B)
    (D : StarSubalgebra ℂ (A × B))

def paired (s : Finset I) := StarAlgebra.adjoin ℂ
  {x | x ∈ D ∨ ∃ i ∈ s, ∃ a, (f i a,g i a) = x}

omit [PartialOrder A] [PartialOrder B] in
theorem projects {C : Type} [CStarAlgebra C] (P : StarSubalgebra ℂ C)
    (r : I → M →ₗ[ℂ] C) (π : A × B →⋆ₐ[ℂ] C)
    (hd : ∀ x ∈ D, π x ∈ P) (hr : ∀ i x, π (f i x,g i x) = r i x)
    {s : Finset I} {k : I} (hk : k ∉ s) {x} (hx : x ∈ paired f g D s) :
    π x ∈ rest P r k := by
  suffices h : paired f g D s ≤ (rest P r k).comap π from h hx
  apply StarAlgebra.adjoin_le
  rintro x (h | ⟨i,hi,a,rfl⟩)
  · exact StarAlgebra.subset_adjoin ℂ _ (Or.inl (hd x h))
  · change π (f i a,g i a) ∈ rest P r k
    rw [hr]
    exact StarAlgebra.subset_adjoin ℂ _ (Or.inr ⟨i,fun e => hk (e ▸ hi),a,rfl⟩)

variable (τ : FaithfulTracialState A) (σ : FaithfulTracialState B)
    (P : StarSubalgebra ℂ A) (Q : StarSubalgebra ℂ B)

theorem agree (hl : ∀ x ∈ D, x.1 ∈ P) (hr : ∀ x ∈ D, x.2 ∈ Q)
    (mf : ∀ i x y, f i (x*y) = f i x * f i y) (mg : ∀ i x y, g i (x*y) = g i x * g i y)
    (sf : ∀ i x, f i (star x) = star (f i x)) (sg : ∀ i x, g i (star x) = star (g i x))
    (hp : ∀ i, (f i 1,g i 1) ∈ D) (hn : ∀ i, τ.positiveMap (f i 1) ≠ 0)
    (hold : Matches τ σ D) (hnew : ∀ i x, τ.positiveMap (f i x) = σ.positiveMap (g i x))
    (hf : ∀ i, Free τ (compressed P f i)) (hg : ∀ i, Free σ (compressed Q g i))
    (s : Finset I) : Matches τ σ (paired f g D s) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h : paired f g D ∅ ≤ D := by
      apply StarAlgebra.adjoin_le
      rintro x (h | ⟨i,hi,_⟩)
      · exact h
      · simp at hi
    exact fun x hx => hold x (h hx)
  | @insert i s hi ih =>
    have inc : D ≤ paired f g D s :=
      fun _ hx => StarAlgebra.subset_adjoin ℂ _ (Or.inl hx)
    have h : paired f g D (insert i s) ≤ joint (f i) (g i) (paired f g D s) := by
      apply StarAlgebra.adjoin_le
      rintro x (hx | ⟨j,hj,a,rfl⟩)
      · exact StarAlgebra.subset_adjoin ℂ _ (Or.inl (inc hx))
      rcases Finset.mem_insert.mp hj with rfl | h
      · exact StarAlgebra.subset_adjoin ℂ _ (Or.inr ⟨a,rfl⟩)
      · have hy : (f j a,g j a) ∈ paired f g D s :=
          StarAlgebra.subset_adjoin ℂ _ (Or.inr ⟨j,h,a,rfl⟩)
        exact StarAlgebra.subset_adjoin ℂ _ (Or.inl hy)
    intro x hx
    refine matchLaw _ _ _ τ σ (mf i) (mg i) (sf i) (sg i) (inc (hp i)) (hn i)
      ih (hnew i) (hf i) (hg i) ?_ ?_ (fun a => ⟨a,rfl⟩) (fun a => ⟨a,rfl⟩) x (h hx)
    · exact fun a ha => ⟨a.1,projects f g D P f (StarAlgHom.fst ℂ A B) hl
        (fun _ _ => rfl) hi ha,rfl⟩
    · exact fun a ha => ⟨a.2,projects f g D Q g (StarAlgHom.snd ℂ A B) hr
        (fun _ _ => rfl) hi ha,rfl⟩

end
end Microstates.FamilyLaw
