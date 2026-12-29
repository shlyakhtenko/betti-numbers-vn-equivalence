import CStarAbsorption.TorusCharacters

/-! # Real antisymmetric projection of character polynomials -/
namespace CStarAbsorption

noncomputable def torusSwap (p : C(UnitAddCircle × UnitAddCircle, ℂ)) :
    C(UnitAddCircle × UnitAddCircle, ℂ) := p.comp ⟨Prod.swap, continuous_swap⟩

theorem torusSwap_character (n : ℤ × ℤ) :
    torusSwap (torusCharacter n) = torusCharacter n.swap := by
  ext z
  simp [torusSwap, torusCharacter_apply, mul_comm]

theorem torusSwap_mem {p : C(UnitAddCircle × UnitAddCircle, ℂ)}
    (hp : p ∈ torusCharacterAlgebra) : torusSwap p ∈ torusCharacterAlgebra := by
  have hm : p ∈ torusCharacterAlgebra.toSubalgebra.toSubmodule := hp
  rw [torusCharacterAlgebra_span] at hm
  clear hp
  induction hm using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨n,rfl⟩ := hp
    rw [torusSwap_character]
    exact Algebra.subset_adjoin ⟨n.swap,rfl⟩
  | zero => exact torusCharacterAlgebra.zero_mem
  | add a b ha hb iha ihb => exact torusCharacterAlgebra.add_mem iha ihb
  | smul a p hp ih => exact torusCharacterAlgebra.smul_mem ih a

noncomputable def realAntisymmetricPart (p : C(UnitAddCircle × UnitAddCircle, ℂ)) :
    C(UnitAddCircle × UnitAddCircle, ℂ) :=
  (1/4 : ℂ) • (p+star p-torusSwap p-star (torusSwap p))

theorem realAntisymmetricPart_mem {p : C(UnitAddCircle × UnitAddCircle, ℂ)}
    (hp : p ∈ torusCharacterAlgebra) : realAntisymmetricPart p ∈ torusCharacterAlgebra := by
  exact torusCharacterAlgebra.smul_mem
    (torusCharacterAlgebra.sub_mem
      (torusCharacterAlgebra.sub_mem
        (torusCharacterAlgebra.add_mem hp (torusCharacterAlgebra.star_mem' hp)) (torusSwap_mem hp))
      (torusCharacterAlgebra.star_mem' (torusSwap_mem hp))) _

theorem realAntisymmetricPart_apply (p : C(UnitAddCircle × UnitAddCircle, ℂ))
    (z : UnitAddCircle × UnitAddCircle) :
    realAntisymmetricPart p z = (((p z).re-(p z.swap).re)/2 : ℝ) := by
  apply Complex.ext
  · simp [realAntisymmetricPart, torusSwap, Complex.mul_re]
    ring
  · simp [realAntisymmetricPart, torusSwap, Complex.mul_im]

theorem realAntisymmetricPart_real (p : C(UnitAddCircle × UnitAddCircle, ℂ))
    (z : UnitAddCircle × UnitAddCircle) : (realAntisymmetricPart p z).im = 0 := by
  rw [realAntisymmetricPart_apply]
  exact Complex.ofReal_im _

theorem realAntisymmetricPart_antisymmetric (p : C(UnitAddCircle × UnitAddCircle, ℂ))
    (z : UnitAddCircle × UnitAddCircle) :
    realAntisymmetricPart p z.swap = -realAntisymmetricPart p z := by
  simp only [realAntisymmetricPart_apply, Prod.swap_swap, ← Complex.ofReal_neg]
  congr 1
  ring

theorem realAntisymmetricPart_error (p : C(UnitAddCircle × UnitAddCircle, ℂ))
    (f : UnitAddCircle × UnitAddCircle → ℝ) (ha : ∀ z, f z.swap = -f z)
    (ε : ℝ) (he : ∀ z, ‖p z-(f z : ℂ)‖ < ε)
    (z : UnitAddCircle × UnitAddCircle) :
    |(realAntisymmetricPart p z).re-f z| < ε := by
  have h₁ : |(p z).re-f z| < ε := by
    simpa only [Complex.sub_re, Complex.ofReal_re] using
      (Complex.abs_re_le_norm (p z-(f z : ℂ))).trans_lt (he z)
  have h₂ : |(p z.swap).re+f z| < ε := by
    simpa only [Complex.sub_re, Complex.ofReal_re, ha z, sub_neg_eq_add] using
      (Complex.abs_re_le_norm (p z.swap-(f z.swap : ℂ))).trans_lt (he z.swap)
  rw [realAntisymmetricPart_apply, Complex.ofReal_re]
  apply abs_lt.mpr
  have h₁' := abs_lt.mp h₁
  have h₂' := abs_lt.mp h₂
  constructor <;> linarith

theorem realAntisymmetric_character_approximation
    (f : C(UnitAddCircle × UnitAddCircle, ℝ)) (ha : ∀ z, f z.swap = -f z)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ p ∈ torusCharacterAlgebra,
      (∀ z, (p z).im = 0) ∧ (∀ z, p z.swap = -p z) ∧
      ∀ z, |(p z).re-f z| < ε := by
  let fc : C(UnitAddCircle × UnitAddCircle, ℂ) :=
    ⟨fun z => (f z : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  obtain ⟨p,hp,he⟩ := torusCharacter_approximation fc ε hε
  refine ⟨realAntisymmetricPart p, realAntisymmetricPart_mem hp,
    realAntisymmetricPart_real p, realAntisymmetricPart_antisymmetric p, ?_⟩
  apply realAntisymmetricPart_error p f ha ε
  intro z
  have hb := (fc-p).norm_coe_le_norm z
  have hv : ‖(f z : ℂ)-p z‖ < ε := hb.trans_lt he
  simpa only [norm_sub_rev] using hv

end CStarAbsorption
