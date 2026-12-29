import Microstates.PermParts

/-! Joint moments of the Cartesian generators agree in arbitrary
realizations of the regular character, including tracial quotients. -/
namespace Microstates.RegularMoments
open MicrostateProfile CartesianTuple VelocityPair
noncomputable section
variable {A B G : Type} [Group G] [CStarAlgebra A] [CStarAlgebra B]
    {m : ℕ} (φ : A →ₗ[ℂ] ℂ) (σ : B →ₗ[ℂ] ℂ) (u : G →* A) (v : G →* B)
    (z : Fin m → G) (hu : ∀ g, star (u g) = u g⁻¹)
    (hv : ∀ g, star (v g) = v g⁻¹) (he : ∀ g, σ (v g) = φ (u g))

include hu in
theorem bounded (j : Fin (m+m)) : ‖tuple (fun i => u (z i)) j‖ ≤ 1 := by
  have hn (g : G) : ‖u g‖ ≤ 1 := by
    obtain h0 | h0 := subsingleton_or_nontrivial A
    · rw [Subsingleton.elim (u g) 0,norm_zero]; exact zero_le_one
    have h : ‖star (u g) * u g‖ = ‖u g‖ * ‖u g‖ := CStarRing.norm_star_mul_self
    rw [hu, ← map_mul, inv_mul_cancel, map_one,norm_one] at h
    nlinarith
  cases j using Fin.addCases with
  | left i =>
    rw [tuple,parts,Fin.append_left,norm_smul,norm_div,norm_one,Complex.norm_ofNat]
    have h := norm_add_le (u (z i)) (star (u (z i)))
    rw [norm_star] at h
    linarith [hn (z i)]
  | right i =>
    rw [tuple,parts,Fin.append_right,norm_smul,norm_div,norm_neg,Complex.norm_I,Complex.norm_ofNat]
    have h := norm_sub_le (u (z i)) (star (u (z i)))
    rw [norm_star] at h
    linarith [hn (z i)]

include hu hv he in
theorem suffix (w : List (Fin (m+m))) (g : G) :
    σ (word (tuple (fun i => v (z i))) w * v g) =
    φ (word (tuple (fun i => u (z i))) w * u g) := by
  induction w using List.reverseRecOn generalizing g with
  | nil => simpa using he g
  | append_singleton w j ih =>
    change σ (word (PermParts.coords (fun i => v (z i))) (w ++ [j]) * v g) =
      φ (word (PermParts.coords (fun i => u (z i))) (w ++ [j]) * u g)
    rw [PermParts.append, PermParts.append]
    apply sub_eq_zero.mp
    apply norm_le_zero_iff.mp
    apply PermParts.combine
    intro i
    simp only [PermParts.test,LinearMap.coe_mk,AddHom.coe_mk,hv,hu,← map_mul]
    change ‖σ (word (tuple (fun i => v (z i))) w * v (z i*g)) -
      φ (word (tuple (fun i => u (z i))) w * u (z i*g))‖ ≤ 0 ∧
      ‖σ (word (tuple (fun i => v (z i))) w * v ((z i)⁻¹*g)) -
      φ (word (tuple (fun i => u (z i))) w * u ((z i)⁻¹*g))‖ ≤ 0
    simp only [ih,sub_self,norm_zero,le_refl,and_self]

include hu hv he in
theorem law (w : List (Fin (m+m))) :
    σ (word (tuple (fun i => v (z i))) w) = φ (word (tuple (fun i => u (z i))) w) := by
  simpa only [map_one,mul_one] using suffix φ σ u v z hu hv he w 1

end
end Microstates.RegularMoments
