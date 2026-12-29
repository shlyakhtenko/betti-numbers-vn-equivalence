import Microstates.SignedGram
import Microstates.FoxEntropy

namespace Microstates.SignedFrame
open GroupLetters GroupWords SignedGram TracialAction RightAction JacobianSecant
open Complementation GramEquivalence FreeConjugation DiagonalNoise PositiveRelators
open scoped InnerProductSpace ComplexOrder
noncomputable section
variable {G A : Type} [Group G] [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (φ : A →ₚ[ℂ] ℂ) (ht : ∀ a b, φ (a*b) = φ (b*a)) {m : ℕ}
    (q : FreeGroup (Fin m) →* G) (u : G →* A) (S : Fin (m+m) → A)

def frame (i : Fin (m+m) × G) :=
  c • GroupWords.rotate φ ht u i.2 (direction φ ht q u (lift φ S) i.1)

theorem expand (i : Fin (m+m)) (a : G) :
    frame φ ht q u S (i,a) = c • signed
      (fun j => embed φ (u a * S j * u ((doubled q (FreeGroup.of i))⁻¹ * a⁻¹))) i := by
  unfold frame GroupWords.rotate direction
  dsimp only
  cases i using Fin.addCases <;>
    simp only [signed,Fin.append_left,Fin.append_right,lift,WithLp.ofLp_toLp,
      map_add,map_smul,op_embed,TracialAction.left,map_mul,mul_assoc]

theorem isometry [DecidableEq G] {D : Option (Fin (m+m)) → StarSubalgebra ℂ A}
    (hτ : φ 1 = 1) (hf : Free φ.toLinearMap D) (hs : ∀ i, S i ∈ D (some i))
    (hz : ∀ i, φ (S i) = 0) (hv : ∀ i, φ (S i * S i) = 1)
    (hsa : ∀ i, IsSelfAdjoint (S i)) (hu : ∀ g, u g ∈ D none)
    (inv : ∀ g, star (u g) = u g⁻¹) (reg : ∀ g, φ (u g) = if g = 1 then 1 else 0) :
    ∃ L : PositiveMatrix.W G (m+m) →ₗᵢ[ℂ] φ.GNS, ∀ i, L (basic i) = frame φ ht q u S i := by
  have gram (i j : Fin (m+m) × G) :
      ⟪basic i,basic j⟫_ℂ = ⟪frame φ ht q u S i,frame φ ht q u S j⟫_ℂ := by
    obtain ⟨i,g⟩ := i
    obtain ⟨j,h⟩ := j
    let a := (doubled q (FreeGroup.of i))⁻¹ * g⁻¹
    let b := (doubled q (FreeGroup.of j))⁻¹ * h⁻¹
    rw [basic_pair,expand,expand,SignedGram.pair _ _ (φ (star (u g) * u h) * φ (star (u a) * u b))]
    · by_cases e : i = j
      · subst j
        by_cases gh : g = h
        · subst h
          rw [inv,inv,← map_mul u,← map_mul u,reg,reg]
          simp [a,b]
        · rw [inv,← map_mul u,reg]
          simp [inv_mul_eq_one,gh]
      · simp [e]
    · intro l r
      rw [CoarseGram.gram φ hτ ht hf hs hz hv hsa l r (hu _) (hu _) (hu _) (hu _),
        CoarseGram.pairing]
  obtain ⟨e,he⟩ := equivalence basic (frame φ ht q u S) gram
  let l : PositiveMatrix.W G (m+m) →ₗᵢ[ℂ] closedSpan basic :=
    { toFun := fun x => ⟨x, by rw [full]; trivial⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      norm_map' := fun _ => rfl }
  exact ⟨(closedSpan (frame φ ht q u S)).subtypeₗᵢ.comp (e.toLinearIsometry.comp l),he⟩

end
end Microstates.SignedFrame
