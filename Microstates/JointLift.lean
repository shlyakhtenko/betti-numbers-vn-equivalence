import Microstates.JointTrace

/-! Joint moment lifts suffice for both metric inequalities in the packing argument. -/
namespace Microstates.JointLift
open scoped ComplexOrder Matrix.Norms.L2Operator
open Filter Topology MatrixTuple MicrostateProfile UniformLift TracialAction
  PolynomialAction AlgebraAction RowTest JointTrace PackingReduction
noncomputable section

variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {n m : ℕ} {φ : A →ₚ[ℂ] ℂ} {X Y : Fin n → A} {S : ℕ → A} {R : ℝ}
  {Ω : ℕ → Type*} (Z : ∀ N, Ω N → ℕ → selfAdjoint (Mat N))

def liftable (φ : A →ₚ[ℂ] ℂ) (X : Fin n → A) (S : ℕ → A) (R : ℝ) (Y : Fin n → A) : Prop :=
  ∀ (M : ℕ → ℕ), Tendsto M atTop atTop →
    ∀ (x : ∀ k, Space n (M k)) (s : ∀ k, ℕ → selfAdjoint (Mat (M k))),
    Improves φ.toLinearMap X S R M x s →
    ∃ (f : Filter ℕ) (y : ∀ k, Space n (M k)) (D : Subalgebra ℂ (A × (∀ k, Mat (M k)))),
      f.NeBot ∧ traceLimit D φ.toLinearMap f ∧
      (∀ i, paired D (X i) (fun k => matrix (x k) i)) ∧
      (∀ j, paired D (S j) (fun k => (s k j).val)) ∧
      (∀ i, paired D (Y i) (fun k => matrix (y k) i)) ∧
      ∀ᶠ k in f, ∀ i, ‖matrix (y k) i‖ ≤ R

theorem transfer {P : List (Term n m n)} {Q : GaussianPacking.Family n m}
    {ε C L c b : ℝ} (hp : represents P Q)
    (hx : ∀ i, IsSelfAdjoint (X i)) (hy : ∀ i, IsSelfAdjoint (Y i))
    (hr : ∀ i, IsSelfAdjoint (act X P (fun j => S j.val) i))
    (hc : 0 ≤ c) (hb : 0 ≤ b)
    (h₁ : ∀ i, ‖embed φ (Y i) - embed φ (X i) -
      ε • RowApproximation.eval φ X (fun j => S j.val) P i‖ ≤ c)
    (h₂ : ∀ i, ‖embed φ (Y i) - embed φ (X i)‖ ≤ b)
    (hc' : Real.sqrt n * c < (C + 2)*ε^2) (hb' : Real.sqrt n * b < L * ε)
    (i : Tolerance) {M : ℕ → ℕ} (x y : ∀ k, Space n (M k)) (ω : ∀ k, Ω (M k))
    {f : Filter ℕ} [f.NeBot] {D : Subalgebra ℂ (A × (∀ k, Mat (M k)))}
    (ht : traceLimit D φ.toLinearMap f)
    (hXm : ∀ j, paired D (X j) (fun k => matrix (x k) j))
    (hSm : ∀ j, paired D (S j) (fun k => (Z (M k) (ω k) j).val))
    (hYm : ∀ j, paired D (Y j) (fun k => matrix (y k) j))
    (hmem : ∀ᶠ k in f, y k ∈ microstates φ.toLinearMap X R i (M k)) :
    ∃ k, ω k ∈ success φ.toLinearMap X R (fun N z ω => Q N z (first Z m N ω))
      L C ε i (M k) (x k) := by
  let s (k : ℕ) := first Z m (M k) (ω k)
  let W := act X P (fun j => S j.val)
  have hw := model D (s := s) (S := fun j : Fin m => S j.val) hXm (fun j => hSm j.val) hp
  have hdiff := diff D hYm hXm
  have ht₂ := eventual_bound ht (Y := Y-X) (y := fun k => y k - x k)
    hdiff (fun j => (hy j).sub (hx j)) hb
    (fun j => by rw [Pi.sub_apply, map_sub]; exact h₂ j) hb'
  have hres (j : Fin n) : paired D (Y j - X j - (ε : ℂ) • W j)
      (fun k => matrix (y k - x k - ε • Q (M k) (x k) (s k)) j) := by
    simp only [matrix_sub, matrix_smul, ← Complex.coe_smul ε]
    exact D.sub_mem (hdiff j) (D.smul_mem (hw j) (ε : ℂ))
  have ht₁ := eventual_bound ht (Y := fun j => Y j - X j - (ε : ℂ) • W j)
    (y := fun k => y k - x k - ε • Q (M k) (x k) (s k)) hres
    (fun j => ((hy j).sub (hx j)).sub (by
      unfold IsSelfAdjoint
      rw [star_smul, Complex.star_def, Complex.conj_ofReal, (hr j).star_eq]))
    hc (fun j => by rw [map_sub, map_sub, map_smul, Complex.coe_smul]; exact h₁ j) hc'
  apply Eventually.exists (f := f)
  filter_upwards [hmem,ht₁,ht₂] with k hk ha hb₀
  exact ⟨y k,hk,ha,hb₀⟩

theorem sequential {P : List (Term n m n)} {Q : GaussianPacking.Family n m}
    {ε C L c b : ℝ} (hp : represents P Q) (hl : liftable φ X S R Y)
    (hlaw : ∀ w, φ (word Y w) = φ (word X w))
    (hx : ∀ i, IsSelfAdjoint (X i)) (hy : ∀ i, IsSelfAdjoint (Y i))
    (hr : ∀ i, IsSelfAdjoint (act X P (fun j => S j.val) i))
    (hc : 0 ≤ c) (hb : 0 ≤ b)
    (h₁ : ∀ i, ‖embed φ (Y i) - embed φ (X i) -
      ε • RowApproximation.eval φ X (fun j => S j.val) P i‖ ≤ c)
    (h₂ : ∀ i, ‖embed φ (Y i) - embed φ (X i)‖ ≤ b)
    (hc' : Real.sqrt n * c < (C + 2)*ε^2) (hb' : Real.sqrt n * b < L * ε)
    (i : Tolerance) :
    SequentialLift φ.toLinearMap X S R Z (fun N x ω => Q N x (first Z m N ω)) L C ε i := by
  intro M hM x ω hi
  obtain ⟨f,y,D,hf,ht,hXm,hSm,hYm,hcut⟩ := hl M hM x _ hi
  haveI := hf
  have hmem := eventually_microstates φ.toLinearMap X R i y hcut (fun p _ => by
    change Tendsto _ _ (𝓝 (φ (word X p)))
    rw [← hlaw p]
    exact ht _ _ (word_mem D (x := fun k => matrix (y k)) hYm p))
  exact transfer Z hp hx hy hr hc hb h₁ h₂ hc' hb' i x y ω ht hXm hSm hYm hmem

end
end Microstates.JointLift
