import Microstates.JetFree

namespace Microstates.JetSupport
open JetLinear CutJet
noncomputable section
variable {A : Type} [CStarAlgebra A] {P : StarSubalgebra ℂ A} {τ : A →ₗ[ℂ] ℂ}

structure Supported (P : StarSubalgebra ℂ A) (τ : A →ₗ[ℂ] ℂ) (d : Cuts A) : Prop where
  bi : Bi d
  left : ∀ n a b, (∀ z ∈ P, τ (a*z) = 0) → d n a b = 0
  right : ∀ n a b, (∀ z ∈ P, τ (z*b) = 0) → d n a b = 0

variable {d e : Cuts A}

theorem zero : Supported P τ 0 :=
  ⟨JetLinear.zero, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem Supported.add (hd : Supported P τ d) (he : Supported P τ e) :
    Supported P τ (d+e) := by
  refine ⟨hd.bi.add he.bi, ?_, ?_⟩
  · intro n a b h
    simp [hd.left n a b h, he.left n a b h]
  · intro n a b h
    simp [hd.right n a b h, he.right n a b h]

theorem Supported.scale (hd : Supported P τ d) (c : ℂ) :
    Supported P τ (c • d) := by
  refine ⟨hd.bi.scale c, ?_, ?_⟩
  · intro n a b h
    simp [hd.left n a b h]
  · intro n a b h
    simp [hd.right n a b h]

theorem Supported.product (hd : Supported P τ d) (he : Supported P τ e)
    {x y : A} (hx : x ∈ P) (hy : y ∈ P) : Supported P τ (prod x y d e) := by
  refine ⟨hd.bi.product he.bi _ _, ?_, ?_⟩
  · intro n a b h
    rw [prod, hd.left _ _ _ h, zero_add]
    apply he.left
    intro z hz
    rw [mul_assoc, h _ (P.mul_mem hx hz)]
  · intro n a b h
    rw [prod, he.right _ _ _ h, add_zero]
    apply hd.right
    intro z hz
    rw [← mul_assoc, h _ (P.mul_mem hz hy)]

theorem localize {B : Set A} {s : ℕ → A} {K : Cuts A} (hb : B ⊆ P)
    (hs : ∀ n, s n ∈ P) (hk : Supported P τ K) {x : A} (j : Jet B s K x d) :
    x ∈ P ∧ Supported P τ d := by
  induction j with
  | base b => exact ⟨hb b, zero⟩
  | letter m =>
    refine ⟨hs m, hk.bi.single m, ?_, ?_⟩
    · intro n a b h
      simp [atom, hk.left n a b h]
    · intro n a b h
      simp [atom, hk.right n a b h]
  | add _ _ ih ig => exact ⟨P.add_mem ih.1 ig.1, ih.2.add ig.2⟩
  | sub _ _ ih ig =>
    exact ⟨P.sub_mem ih.1 ig.1, by
      simpa only [neg_one_smul, sub_eq_add_neg] using ih.2.add (ig.2.scale (-1))⟩
  | smul c _ ih => exact ⟨P.smul_mem ih.1 c, ih.2.scale c⟩
  | mul _ _ ih ig => exact ⟨P.mul_mem ih.1 ig.1, ih.2.product ig.2 ih.1 ig.1⟩

end
end Microstates.JetSupport
