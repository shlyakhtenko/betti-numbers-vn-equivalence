import Microstates.AlternatingTrace

namespace Microstates.AmalgamCenter
open CStarAbsorption WordAAP
open scoped Classical ComplexOrder
noncomputable section
variable {A B G : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [Group B] [Fintype B] [Group G] (τ : FaithfulTracialState A)
    (f : B →* G) (v : G →* unitary A)
local notation "t" => (τ.positiveMap)
local notation "U" => (fun g => (v g : A))

def part (y : A) := ∑ b : B, t (y * U (f b)) • U ((f b)⁻¹)

omit [StarOrderedRing A] in
theorem pairing (hv : ∀ g, g ≠ 1 → t (U g) = 0) (y : A) (g : G) :
    t (part τ f v y * U g) = ∑ b : B, if f b = g then t (y * U (f b)) else 0 := by
  rw [part,Finset.sum_mul,map_sum]
  apply Finset.sum_congr rfl
  intro b _
  have e : U ((f b)⁻¹) * U g = U ((f b)⁻¹ * g) :=
    congrArg Subtype.val (map_mul v _ _).symm
  rw [smul_mul_assoc,map_smul,e]
  by_cases h : f b = g
  · subst g
    rw [inv_mul_cancel,if_pos rfl]
    change _ • t (v 1).val = _
    rw [map_one]
    change _ • t 1 = _
    rw [τ.normalized,smul_eq_mul,mul_one]
  · rw [if_neg h,hv _ (fun he => h (eq_of_inv_mul_eq_one he)),smul_zero]

theorem off_base (hf : Function.Injective f) (hv : ∀ g, g ≠ 1 → t (U g) = 0)
    {S : Set A} (hd : denseIn τ v S) {x : A} (hx : x ∈ S)
    (hc : ∀ b, t (U (f b) * x) = 0)
    (y : A) (h : ∀ g, g ∉ f.range → t (y * U g) = 0) : t (y * x) = 0 := by
  have e := AlternatingTrace.vanish τ v hd hx (y - part τ f v y) (by
    intro g
    rw [sub_mul,map_sub,pairing τ f v hv]
    by_cases hg : g ∈ f.range
    · obtain ⟨b,rfl⟩ := hg
      simp [hf.eq_iff]
    · have ne : ∀ b, f b ≠ g := fun b e => hg ⟨b,e⟩
      simp [ne,h g hg])
  have z : t (part τ f v y * x) = 0 := by
    rw [part,Finset.sum_mul,map_sum]
    apply Finset.sum_eq_zero
    intro b _
    rw [smul_mul_assoc,map_smul,← map_inv f,hc,smul_zero]
  rwa [sub_mul,map_sub,z,sub_zero] at e

end
end Microstates.AmalgamCenter
