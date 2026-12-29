import Microstates.CornerLink
import Microstates.MatrixAssembly

namespace Microstates.MatrixData
open CStarAbsorption Repack MatrixAssembly CornerLink
open scoped ComplexOrder Classical
noncomputable section
variable {A I : Type} [CStarAlgebra A] [Fintype I]

structure System (o : I → I) (p v : I → A) : Prop where
  blocks : Blocks p
  one : ∑ i, p i = 1
  ne : ∀ i, p i ≠ 0
  link : ∀ i, Link p o i (v i)
  anchor : ∀ i, o i = i → v i = p i

variable [PartialOrder A] [StarOrderedRing A] (τ : FaithfulTracialState A)

theorem extract [FiniteDimensional ℂ A] :
    ∃ (J : Type) (_ : Fintype J) (o : J → J) (p v : J → A) (w : J → ℝ),
      System o p v ∧ (∀ i, o (o i) = o i) ∧ (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧
      (∀ i, w (o i) = w i) ∧ (∀ i, τ.positiveMap (p i) = (w i : ℂ)) ∧
      (∀ i x, ∃ c : ℂ, p i*x*p i = c • p i) ∧
      ∀ i j, o i ≠ o j → ∀ x, p i*x*p j = 0 := by
  obtain ⟨J,fin,p,h,one,ne,mini⟩ := FiniteDiagonal.split (A := A)
  obtain ⟨o,root,link,same⟩ := roots h
  have units (i : J) : ∃ v, Link p o i v ∧ (o i = i → v = p i) := by
    by_cases hi : o i = i
    · exact ⟨p i,⟨by rw [hi,h.adj,h.idem],by rw [h.adj,h.idem],
        by rw [hi,h.idem],h.idem i⟩,fun _ => rfl⟩
    obtain ⟨v,l,r,a,b⟩ := link i
    exact ⟨v,⟨l,r,a,b⟩,fun he => (hi he).elim⟩
  choose v hv anchor using units
  let w := fun i => (τ.positiveMap (p i)).re
  have pt (i : J) : τ.positiveMap (p i) = (w i : ℂ) :=
    by symm; exact Complex.ext rfl (Complex.nonneg_iff.mp (positive τ h ne i).le).2
  refine ⟨J,fin,o,p,v,w,⟨h,one,ne,hv,anchor⟩,root,
    fun i => (Complex.pos_iff.mp (positive τ h ne i)).1,?_,?_,pt,mini,?_⟩
  · apply Complex.ofReal_injective
    rw [Complex.ofReal_sum,Complex.ofReal_one]
    simp only [← pt,← map_sum,one,τ.normalized]
  · intro i
    apply Complex.ofReal_injective
    rw [← pt,← pt,← (hv i).left,← (hv i).right,τ.tracial]
  · intro i j hij x
    by_contra hn
    exact hij (same i j (connect τ h ne mini x hn))

end
end Microstates.MatrixData
