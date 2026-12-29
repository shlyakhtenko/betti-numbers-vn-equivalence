import Microstates.CoarseIsometry
import Microstates.MatrixLimit

/-! The inverse index convention makes the left columns of a real
self-adjoint group matrix correspond to the rows of its diagonal image. -/
namespace Microstates.DiagonalNoise
open Complementation GramEquivalence TracialAction FreeConjugation
open scoped ComplexOrder InnerProductSpace
noncomputable section
variable {G : Type} [Group G] {m : ℕ}
local notation "W" => PiLp 2 (fun _ : Fin m => GroupHilbert G)

def basic (i : Fin m × G) : W := PiLp.single 2 i.1 (groupDelta i.2)

omit [Group G] in
theorem full : closedSpan (basic (G := G) (m := m)) = ⊤ := by
  have e : Set.range (basic (G := G) (m := m)) = MatrixLimit.basisSet (Fin m) G := by
    ext x
    constructor
    · rintro ⟨⟨i,g⟩,rfl⟩
      exact ⟨i,g,rfl⟩
    · rintro ⟨i,g,rfl⟩
      exact ⟨(i,g),rfl⟩
  unfold closedSpan
  rw [e]
  exact Submodule.dense_iff_topologicalClosure_eq_top.mp (MatrixLimit.dense_basis _ _)

omit [Group G] in
theorem basic_pair [DecidableEq G] (i j : Fin m) (g h : G) :
    ⟪basic (i,g),basic (j,h)⟫_ℂ = if i = j then (if g = h then 1 else 0) else 0 := by
  rw [PiLp.inner_apply, Fintype.sum_eq_single i]
  · simp only [basic]
    rw [PiLp.single_eq_same]
    split_ifs with e f
    · subst j h
      rw [PiLp.single_eq_same, inner_self_eq_norm_sq_to_K, groupDelta_norm]
      simp
    · subst j
      rw [PiLp.single_eq_same]
      exact (groupDelta_orthonormal G).2 f
    · rw [PiLp.single_eq_of_ne _ e, inner_zero_right]
  · intro k ne
    simp only [basic]
    rw [PiLp.single_eq_of_ne _ ne, inner_zero_left]

variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (φ : A →ₚ[ℂ] ℂ) (u : G →* A) (S : Fin m → A)

def orbit (i : Fin m × G) := embed φ (u i.2⁻¹ * S i.1 * u i.2)

theorem diagonal [DecidableEq G] {D : Option (Fin m) → StarSubalgebra ℂ A}
    (hτ : φ 1 = 1) (ht : ∀ a b, φ (a*b) = φ (b*a))
    (hf : Free φ.toLinearMap D) (hs : ∀ i, S i ∈ D (some i))
    (hz : ∀ i, φ (S i) = 0) (hv : ∀ i, φ (S i * S i) = 1)
    (hsa : ∀ i, IsSelfAdjoint (S i)) (hu : ∀ g, u g ∈ D none)
    (inv : ∀ g, star (u g) = u g⁻¹) (reg : ∀ g, φ (u g) = if g = 1 then 1 else 0) :
    ∃ L : W →ₗᵢ[ℂ] φ.GNS, ∀ i, L (basic i) = orbit φ u S i := by
  have gram (i j : Fin m × G) :
      ⟪basic i,basic j⟫_ℂ = ⟪orbit φ u S i,orbit φ u S j⟫_ℂ := by
    obtain ⟨i,g⟩ := i
    obtain ⟨j,h⟩ := j
    rw [basic_pair]
    change _ = ⟪embed φ (u g⁻¹ * S i * u g),embed φ (u h⁻¹ * S j * u h)⟫_ℂ
    rw [CoarseGram.gram φ hτ ht hf hs hz hv hsa i j (hu _) (hu _) (hu _) (hu _),
      CoarseGram.pairing, inv, inv, ← map_mul u, ← map_mul u, reg, reg, inv_inv]
    by_cases gh : g = h <;> simp [mul_inv_eq_one,inv_mul_eq_one,gh]
  obtain ⟨e,he⟩ := equivalence basic (orbit φ u S) gram
  let l : W →ₗᵢ[ℂ] closedSpan basic :=
    { toFun := fun x => ⟨x, by rw [full]; trivial⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      norm_map' := fun _ => rfl }
  exact ⟨(closedSpan (orbit φ u S)).subtypeₗᵢ.comp (e.toLinearIsometry.comp l),he⟩

end
end Microstates.DiagonalNoise
