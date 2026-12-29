import Microstates.CornerWick

namespace Microstates.CornerAction
open CutJet JetLinear Repack CutCovariance CornerWick JetRepack JetUnion
noncomputable section
variable {A I : Type} [CStarAlgebra A] {p : I → A} {τ : A →ₗ[ℂ] ℂ}
    {x w r : A} {d e : Cuts A}

def Acts (p : I → A) (τ : A →ₗ[ℂ] ℂ) (x w : A) (d : Cuts A) :=
  Bi d ∧ ∀ ⦃y f⦄, Bi f → Good p τ x y f → Good p τ x (w*y) (prod w y d f)

theorem plus (a : Acts p τ x w d) (b : Acts p τ x r e) :
    Acts p τ x (w+r) (d+e) := by
  refine ⟨a.1.add b.1, ?_⟩
  intro y f hf g i k
  rw [add_mul, mul_add, map_add, a.2 hf g i k, b.2 hf g i k]
  simp only [prod, Pi.add_apply, mul_add, hf.addL]
  abel

theorem scale (c : ℂ) (a : Acts p τ x w d) :
    Acts p τ x (c • w) (c • d) := by
  refine ⟨a.1.scale c, ?_⟩
  intro y f hf g i k
  rw [smul_mul_assoc, mul_smul_comm, map_smul, a.2 hf g i k]
  simp [prod, hf.scaleL, mul_add]

theorem times (a : Acts p τ x w d) (b : Acts p τ x r e) :
    Acts p τ x (w*r) (prod w r d e) := by
  refine ⟨a.1.product b.1 _ _, ?_⟩
  intro y f hf g
  rw [mul_assoc, JetLinear.assoc]
  exact a.2 (b.1.product hf _ _) (b.2 hf g)

theorem constant (hw : ∀ i, ∃ c : ℂ, p i*w = c • p i)
    (h : Blocks p) (hc : ∀ i, p i*x = x*p i) : Acts p τ x w 0 := by
  refine ⟨JetLinear.zero, ?_⟩
  intro y f hf g i k
  obtain ⟨c,eq⟩ := hw i
  have step (m : ℕ) : q p τ x i m * w = c • q p τ x i m := by
    have t : q p τ x i m * p i = q p τ x i m := by simp [right p τ x h hc]
    calc
      _ = q p τ x i m * (p i*w) := by rw [← mul_assoc, t]
      _ = _ := by rw [eq, mul_smul_comm, t]
  rw [← mul_assoc, step, smul_mul_assoc, map_smul, g i k, prod, step, hf.scaleL]
  simp

variable [Fintype I]

theorem action {B : Set A} {s : ℕ → A}
    (h : Blocks p) (hc : ∀ i, p i*s 0 = s 0*p i) (hz : Centered p τ (s 0))
    (hb : ∀ b ∈ B, ∀ i, ∃ c : ℂ, p i*b = c • p i)
    (j : Jet B (part color s false) (part color (initial p τ) false) w d) :
    Acts p τ (s 0) w d := by
  induction j with
  | base b => exact constant (hb _ b) h hc
  | add _ _ a b => exact plus a b
  | sub _ _ a b => simpa only [neg_one_smul, sub_eq_add_neg] using plus a (scale (-1) b)
  | smul c _ a => exact scale c a
  | mul _ _ a b => exact times a b
  | letter m =>
    have hk := (supports p τ (fun _ => ⊤) (by simp) false).bi.single m
    refine ⟨hk, ?_⟩
    intro y f hf g
    cases m with
    | zero => exact raise p τ (s 0) h hc hz hf g _ (fun _ _ => rfl)
    | succ k =>
      intro i n
      have z : f 0 0 1 = 0 := by simpa using hf.scaleL 0 0 0 1
      simp [part, color, prod, atom, z]

theorem firstLaw {B : Set A} {s : ℕ → A}
    (h : Blocks p) (hc : ∀ i, p i*s 0 = s 0*p i) (hz : Centered p τ (s 0))
    (hb : ∀ b ∈ B, ∀ i, ∃ c : ℂ, p i*b = c • p i) (hu : ∑ i, p i = 1) :
    Law τ B (part color s false) (part color (initial p τ) false) := by
  intro y f j n
  cases n with
  | succ k =>
    rw [JetWick.inactive j (k+1) (fun _ _ => rfl)]
    simp [part, color]
  | zero =>
    have a := action h hc hz hb j
    have t : Good p τ (s 0) 1 0 := by intro i k; simpa using hz i k
    have g (i : I) : τ (p i*s 0*y) = f 0 (p i) 1 := by
      simpa [prod, q] using a.2 JetLinear.zero t i 0
    have aux (l : Finset I) : τ ((∑ i ∈ l, p i)*s 0*y) = f 0 (∑ i ∈ l, p i) 1 := by
      classical
      induction l using Finset.induction_on with
      | empty =>
        have z : f 0 0 1 = 0 := by simpa using a.1.scaleL 0 0 0 1
        simp [z]
      | @insert i l hi ih =>
        rw [Finset.sum_insert hi, add_mul, add_mul, map_add, g, ih, a.1.addL]
    simpa [hu, part, color] using aux Finset.univ

end
end Microstates.CornerAction
