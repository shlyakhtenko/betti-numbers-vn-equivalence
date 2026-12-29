import Microstates.CornerAction

/-! Shifting diagonal blocks over a finite abelian base. -/
namespace Microstates.AbelianShift
open FreeConjugation WickChain JetRepack Repack CutJet CutCovariance
noncomputable section
variable {A I : Type} [CStarAlgebra A] [Fintype I] (p : I → A) (τ : A →ₗ[ℂ] ℂ)
    (s : ℕ → A)

theorem repack (P : Option Unit → StarSubalgebra ℂ A)
    (D : Option ℕ → StarSubalgebra ℂ A) (B : Set A)
    (u : τ 1 = 1) (tr : ∀ a b, τ (a*b) = τ (b*a))
    (hf : Free τ P) (hg : Free τ D) (hb : B ⊆ P none)
    (hu : 1 ∈ B) (hz : 0 ∈ B) (hp : ∀ i, p i ∈ B)
    (h : Blocks p) (partition : ∑ i, p i = 1)
    (weights : ∀ b ∈ B, ∀ i, ∃ c : ℂ, p i*b = c • p i)
    (hc : ∀ i, p i*s 0 = s 0*p i) (hx : s 0 ∈ P none)
    (mom : CornerWick.Centered p τ (s 0)) (hs : ∀ n, s (n+1) ∈ P (some ()))
    (hd : ∀ n, s (n+1) ∈ D (some n)) (hw : ∀ n, Standard τ (s (n+1)))
    (sa : ∀ n, star (s n) = s n) :
    Law τ B (shift p s) (scalar τ) ∧
    (∀ n, star (shift p s n) = shift p s n) ∧
    ∀ M : StarSubalgebra ℂ A, B ⊆ M → ((∀ n, shift p s n ∈ M) ↔ ∀ n, s n ∈ M) := by
  refine ⟨?_, adjoint p h s sa, ?_⟩
  · let C : Bool → Set A := fun i => if i then {1} else B
    have sub : ∀ i, C i ⊆ P (JetFree.side i) := by
      rintro (_ | _)
      · exact hb
      · exact Set.singleton_subset_iff.mpr (P _).one_mem
    have units : ∀ i, 1 ∈ C i := by rintro (_ | _); exact hu; rfl
    have eq : C false ∪ C true = B :=
      Set.union_eq_self_of_subset_right (Set.singleton_subset_iff.mpr hu)
    have out := equations p τ P C s u tr hf sub units hz hp h hx hs (by
      rintro (_ | _)
      · exact CornerAction.firstLaw h hc mom weights partition
      · exact JetWick.tailLaw p u hg (Set.singleton_subset_iff.mpr (D none).one_mem) hd hw)
    rwa [eq] at out
  · intro M hm
    apply generates p h s _ M (fun i => hm (hp i))
    calc
      diag p (s 0) = ∑ i, s 0 * p i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hc, mul_assoc, h.idem]
      _ = s 0 := by rw [← Finset.mul_sum, partition, mul_one]

end
end Microstates.AbelianShift
