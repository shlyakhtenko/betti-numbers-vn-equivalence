import Microstates.FiniteHaar

namespace Microstates.RankFrame
open CStarAbsorption MatrixFrame CornerRepresentation ProjectionCorner
  SupportedHaar JointCornerWord CommonFreeness FiniteHaar CombinedRepresentation
open scoped ComplexOrder
noncomputable section
variable {A I G : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [Group G] [Fintype I] [Nonempty I] (τ : FaithfulTracialState A)
  (s : Support A) (B : StarSubalgebra ℂ A)

def extendBase {p : A} (r : Rep (G := G) p) :=
  StarAlgebra.adjoin ℂ ((B : Set A) ∪ Set.range r.val)

omit [PartialOrder A] [StarOrderedRing A] [Fintype I] in
theorem contains (r : I → Row s) (M : StarSubalgebra ℂ A) (hp : s.p ∈ M)
    (hm : ∀ i g, (r i).val g ∈ M) (g : FreeGroup (I × Unit)) :
    (combine r).val g ∈ M := by
  by_cases h : g = 1
  · rw [h,(combine r).one]; exact hp
  obtain ⟨i,e⟩ := FreeBlocks.decompose h
  clear h
  induction e with
  | single i _ => rw [onRow]; exact hm _ _
  | cons _ _ _ ih =>
    rw [(combine r).mul,onRow]
    exact M.mul_mem (hm _ _) ih

theorem attach (e : G ≃* FreeGroup (I × Unit)) (hp : s.p ∈ B) (fr : Frame τ B) :
    ∃ (u : Rep (G := G) s.p) (T : Bool → Set A),
      (∀ g, g ≠ 1 → τ.positiveMap (u.val g) = 0) ∧
      CornerWord.Free τ T ∧ (∀ x ∈ B, s.p*x*s.p ∈ T false) ∧
      (∀ g, g ≠ 1 → u.val g ∈ T true) ∧ Frame τ (extendBase B u) := by
  obtain ⟨r,M,m,sub,mem,gen,z,j⟩ := build τ s B hp fr (Finset.univ : Finset I)
  have h := j r (fun _ _ => rfl)
  rw [show tags (Finset.univ : Finset I) = Set.univ by ext; simp [tags]] at h
  obtain ⟨hz,hf⟩ := CombinedLaw.law τ (family s B r) r
    (fun i g ne => ⟨⟨g,ne,rfl⟩,z i (Finset.mem_univ _) g ne⟩) h
  let u : Rep (G := G) s.p := {
    val := fun g => (combine r).val (e g)
    one := by rw [map_one,(combine r).one]
    mul := fun g k => by rw [map_mul,(combine r).mul]
    adj := fun g => by rw [map_inv,(combine r).adj] }
  have ne (g : G) (hg : g ≠ 1) : e g ≠ 1 := fun a => hg (e.injective (a.trans (map_one e).symm))
  refine ⟨u,_,fun g hg => hz _ (ne g hg),hf,fun x hx => ⟨x,hx,rfl⟩,
    fun g hg => ⟨e g,ne g hg,rfl⟩,?_⟩
  have eq : extendBase B u = M := by
    apply le_antisymm
    · apply StarAlgebra.adjoin_le
      rintro _ (h|⟨g,rfl⟩)
      · exact sub h
      · exact contains s r M (sub hp) (fun i => mem i (Finset.mem_univ _)) (e g)
    · apply gen _ (fun _ hx => StarAlgebra.subset_adjoin ℂ _ (Or.inl hx))
      intro i _ g
      obtain ⟨a,ha⟩ := e.surjective (FreeBlocks.row i g)
      exact StarAlgebra.subset_adjoin ℂ _ (Or.inr ⟨a,by
        change (combine r).val (e a) = _
        rw [ha,onRow]⟩)
  rw [eq]
  exact m

end
end Microstates.RankFrame
