import Microstates.CutSource
import Microstates.CutSandwich

namespace Microstates.CutDefect
open CutPolar CutSupport CutTranslate
open scoped ComplexOrder
variable {A I : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {D u x p F P Q X : A} (T : A → ℂ) (φ : A →ₚ[ℂ] ℂ)
    (cycle : ∀ a b, T (a * p * b) = φ (b * a))

include cycle in
theorem estimate (Y : Finset I) (v b : I → A) (q : I → ℝ)
    (hu : ∀ i, star (v i)*v i = 1) (hv : ∀ i, v i*star (v i) = 1)
    (hp : IsStarProjection p)
    (c : ∀ i, Commute p (v i*p*star (v i)))
    (d : ∀ i j, Commute (v i*p*star (v i)) (v j*p*star (v j)))
    (hb : ∀ i, Commute (b i) (v i*p*star (v i)))
    (hd : D = ∑ i ∈ Y, b i*v i) (h : Supports D u) (k : Supports (D*p) x)
    (hf : IsStarProjection F) (src : D*F = D) (hc : Commute F p)
    (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (ker : ∀ a, P*a = a ↔ F*a = a ∧ D*a = 0)
    (inf : ∀ a, Q*a = a ↔ p*a = a ∧ P*a = a)
    (density : φ X = T Q)
    (tr : φ (u*star u) = φ (star u*u))
    (shift : ∀ i, φ (star (v i)*(u*star u)*v i) = φ ((u*star u)*v i*star (v i)))
    (overlap : ∀ i, T (u*star u*p*v i*p*star (v i)) = (q i : ℂ)*φ (u*star u)) :
    (φ (P-X)).re ≤ (φ (F-P)).re * ∑ i ∈ Y, (1-q i) := by
  obtain ⟨e,f⟩ := CutSource.identify hf src hc hp h k hP hQ ker inf
  have mass : φ (u*star u) = ((φ (F-P)).re : ℂ) := by
    rw [tr,e,sub_sub_cancel]
    have hn := φ.monotone (sourceProj h).nonneg
    have hn' : 0 ≤ φ (star u*u) := (map_zero φ).symm.le.trans hn
    exact Complex.ext rfl ((Complex.le_def.mp hn').2.symm.trans (Complex.ofReal_im _).symm)
  have hs := CutSandwich.loss T φ cycle Y v hp (fun i => translated hp (hu i)) c d
    (cut hp k) (below h k) (annihilate Y v b hu hp hb hd k) q _ mass
    (fun i => by rw [shift,mul_assoc (u*star u),hv,mul_one,mass])
    (fun i => by rw [overlap,mass])
  have hq : Q*p = Q := by
    rw [f,sub_mul,mul_assoc F,hp.isIdempotentElem.eq,mul_assoc,cut hp k]
  have h1 := cycle Q 1
  rw [hq,mul_one,one_mul] at h1
  have h2 := cycle F 1
  rw [mul_one,one_mul] at h2
  have h3 := cycle (F*p) 1
  rw [mul_assoc F,hp.isIdempotentElem.eq,mul_one,one_mul,h2] at h3
  rw [map_sub,density,h1,f,map_sub,← h3,Complex.sub_re,Complex.sub_re]
  rw [map_sub,Complex.sub_re] at hs ⊢
  linarith

end Microstates.CutDefect
