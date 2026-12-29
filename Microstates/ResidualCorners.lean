import Microstates.MaxIntertwiner

/-! The unmatched projections have identical characters by cyclicity. -/
namespace Microstates.ResidualCorners
variable {A B : Type*} [Ring A] [StarRing A] [Group B]

theorem finish (τ : A →+ ℂ) (tr : ∀ x y, τ (x*y) = τ (y*x))
    (faith : ∀ x, τ (star x*x) = 0 → x = 0)
    (u v : B →* unitary A) (chr : ∀ b, τ (u b).val = τ (v b).val)
    (V : A) (hv : V * star V * V = V) (he : ∀ b, V * (u b).val = (v b).val * V)
    (hm : ∀ D : A, (∀ b, D * (u b).val = (v b).val * D) →
      D * star V = 0 → star D * V = 0 → D = 0)
    (corner : ∀ p q : A, p*p=p → q*q=q → star p=p →
      (∀ b, (u b).val*p = p*(u b).val) → (∀ b, (v b).val*q = q*(v b).val) →
      (∀ b, τ (star ((v b).val*q)) = τ (star ((u b).val*p))) → τ p ≠ 0 →
      ∃ D : A, D ≠ 0 ∧ q*D = D ∧ D*p = D ∧ ∀ b, (v b).val*D = D*(u b).val) :
    V ∈ unitary A := by
  let p := 1 - star V * V
  let q := 1 - V * star V
  have hs : star p = p := by simp [p]
  have ht : star q = q := by simp [q]
  have hp : V*p = 0 := by unfold p; rw [mul_sub,mul_one,← mul_assoc,hv,sub_self]
  have hq : q*V = 0 := by simp only [q,sub_mul,one_mul,hv,sub_self]
  have pp : p*p = p := by
    calc
      _ = (1-star V*V)*p := rfl
      _ = p := by rw [sub_mul,one_mul,mul_assoc,hp,mul_zero,sub_zero]
  have qq : q*q = q := by
    calc
      _ = q*(1-V*star V) := rfl
      _ = q := by rw [mul_sub,mul_one,← mul_assoc,hq,zero_mul,sub_zero]
  have rev (b : B) : (u b).val * star V = star V * (v b).val := by
    have e := congrArg star (he b⁻¹)
    rw [star_mul,star_mul,show (u b⁻¹).val = star (u b).val by rw [map_inv]; rfl,
      show (v b⁻¹).val = star (v b).val by rw [map_inv]; rfl,star_star,star_star] at e
    exact e
  have hc (b : B) : (u b).val*p = p*(u b).val := by
    unfold p
    rw [mul_sub,sub_mul,mul_one,one_mul,← mul_assoc,rev,mul_assoc,← he,← mul_assoc]
  have hd (b : B) : (v b).val*q = q*(v b).val := by
    unfold q
    rw [mul_sub,sub_mul,mul_one,one_mul,← mul_assoc,← he,mul_assoc,rev,← mul_assoc]
  have htau (b : B) : τ (q*(v b).val) = τ (p*(u b).val) := by
    unfold p q
    rw [sub_mul,sub_mul,one_mul,one_mul,map_sub,map_sub,chr,
      mul_assoc,tr V,← rev,mul_assoc,tr (u b).val]

  have chars (b : B) : τ (star ((v b).val*q)) = τ (star ((u b).val*p)) := by
    rw [star_mul,star_mul,hs,ht]
    simpa only [map_inv] using htau b⁻¹
  have zero : τ p = 0 := by
    by_contra hn
    obtain ⟨D,ne,l,r,h⟩ := corner p q pp qq hs hc hd chars hn
    apply ne
    apply hm D (fun b => (h b).symm)
    · have e := congrArg star hp
      rw [star_mul,hs,star_zero] at e
      rw [← r,mul_assoc,e,mul_zero]
    · rw [← l,star_mul,ht,mul_assoc,hq,mul_zero]
  have zp := faith p (by rw [hs,pp,zero])
  have zq := faith q (by rw [ht,qq]; simpa using (htau 1).trans (by simp [zero]))
  exact ⟨(sub_eq_zero.mp zp).symm,(sub_eq_zero.mp zq).symm⟩

end Microstates.ResidualCorners
