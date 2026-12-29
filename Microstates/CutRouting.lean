import Microstates.Repack
import Microstates.CutJet

namespace Microstates.CutRouting
open Repack CutJet
noncomputable section
variable {A I : Type} [CStarAlgebra A] [Fintype I] (p : I → A)

def outer (d : Cuts A) (n : ℕ) (a b : A) : ℂ :=
  ∑ i, d n (p i * a) (b * p i)

def route : Cuts A →ₗ[ℂ] Cuts A where
  toFun d n a b := outer p d n a b + (d (n+1) a b - outer p d (n+1) a b)
  map_add' d e := by
    funext n a b
    simp only [outer, Pi.add_apply, Finset.sum_add_distrib]
    abel
  map_smul' c d := by
    funext n a b
    simp [outer, Finset.mul_sum, mul_add, mul_sub]

theorem product (x y : A) (d e : Cuts A) :
    route p (prod x y d e) = prod x y (route p d) (route p e) := by
  funext n a b
  simp only [route, LinearMap.coe_mk, AddHom.coe_mk, outer, prod, mul_assoc,
    Finset.sum_add_distrib]
  abel

variable {B : Set A} {s : ℕ → A} {K L : Cuts A}

theorem substitution (ht : ∀ m, ∃ d, Jet B s K (shift p s m) d ∧ route p d = atom L m)
    {x d} (j : Jet B (shift p s) L x d) : ∃ e, Jet B s K x e ∧ route p e = d := by
  induction j with
  | base h => exact ⟨0, .base h, (route p).map_zero⟩
  | letter m => exact ht m
  | add _ _ ih ig =>
    obtain ⟨e,he,rfl⟩ := ih
    obtain ⟨f,hf,rfl⟩ := ig
    exact ⟨_, .add he hf, (route p).map_add _ _⟩
  | sub _ _ ih ig =>
    obtain ⟨e,he,rfl⟩ := ih
    obtain ⟨f,hf,rfl⟩ := ig
    exact ⟨_, .sub he hf, (route p).map_sub _ _⟩
  | smul c _ ih =>
    obtain ⟨e,he,rfl⟩ := ih
    exact ⟨_, .smul c he, (route p).map_smul _ _⟩
  | mul _ _ ih ig =>
    obtain ⟨e,he,rfl⟩ := ih
    obtain ⟨f,hf,rfl⟩ := ig
    exact ⟨_, .mul he hf, product p _ _ _ _⟩

theorem transfer (τ : A →ₗ[ℂ] ℂ) (tr : ∀ a b, τ (a*b) = τ (b*a))
    (hp : ∀ i, p i ∈ B) (law : Law τ B s K)
    (ht : ∀ m, ∃ d, Jet B s K (shift p s m) d ∧ route p d = atom L m) :
    Law τ B (shift p s) L := by
  intro x d j n
  obtain ⟨e,he,rfl⟩ := substitution p ht j
  have hd (m : ℕ) : τ (diag p (s m) * x) = outer p e m 1 1 := by
    rw [diag, Finset.sum_mul, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_assoc, mul_assoc, tr (p i), ← mul_assoc (s m), mul_assoc (s m),
      mul_assoc (s m), law (sandwich he (hp i)), one_mul, mul_one]
  change _ = outer p e n 1 1 + (e (n+1) 1 1 - outer p e (n+1) 1 1)
  rw [shift, add_mul, sub_mul, map_add, map_sub, hd, hd, law he]

end
end Microstates.CutRouting
