import Microstates.TraceProjection

/-!
# Inverting an adapted unitary rotation in Lemma 3.4

For two adapted processes with centered increments, the squared errors of
the forward and inverse integral sums agree on each partition. This gives
the reverse approximation without any extra integration hypothesis. Once
the unitaries belong to the smaller filtration, the two filtrations agree.
-/

namespace Microstates.InverseRotation

open TraceDistance TraceProjection
noncomputable section

variable {A G J : Type*} [CStarAlgebra A] {τ : A →ₗ[ℂ] ℂ}
  {W B : ℝ → StarSubalgebra ℂ A} {D : StarSubalgebra ℂ A} {E : A → A}
  {u : ℕ → ℝ} {n : ℕ} {t : ℝ}

/-- A finite subdivision encoded by the first `n + 1` values of a monotone sequence. -/
structure Partition (u : ℕ → ℝ) (n : ℕ) (t : ℝ) : Prop where
  zero : u 0 = 0
  last : u n = t
  mono : Monotone u

theorem Partition.nonneg (p : Partition u n t) (k : ℕ) : 0 ≤ u k :=
  p.zero.symm.le.trans (p.mono (Nat.zero_le _))

theorem Partition.le_end (p : Partition u n t) {k : ℕ} (hk : k ≤ n) : u k ≤ t :=
  (p.mono hk).trans p.last.le

def Adapted (W : ℝ → StarSubalgebra ℂ A) (X : ℝ → A) : Prop :=
  ∀ s ≥ 0, X s ∈ W s

/-- Increments have zero pairing with the past. -/
def Centered (τ : A →ₗ[ℂ] ℂ) (W : ℝ → StarSubalgebra ℂ A) (X : ℝ → A) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a ≤ b → ∀ d ∈ W a, τ (d * (X b - X a)) = 0

def increment (X : ℝ → A) (u : ℕ → ℝ) (i : ℕ) := X (u (i + 1)) - X (u i)

def step (V X : ℝ → A) (u : ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, V (u i) * increment X u i * star (V (u i))

def error (V X Y : ℝ → A) (u : ℕ → ℝ) (i : ℕ) :=
  increment Y u i - V (u i) * increment X u i * star (V (u i))

/-- Approximation at `t` by left-endpoint sums for `dY = V dX V*`. -/
def Approximable (τ : A →ₗ[ℂ] ℂ) (V X Y : ℝ → A) (t : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n u, Partition u n t ∧ square τ (Y t - step V X u n) < ε

private theorem square_conj (ht : FaithfulTrace τ) {v : A} (hv : v ∈ unitary A) (x : A) :
    square τ (v * x * star v) = square τ x := by
  have h := (Unitary.mem_iff.mp hv).1
  rw [square, star_mul, star_star, star_mul, mul_assoc v, ht.trace v]
  simp only [mul_assoc, h, mul_one, show ∀ z : A, star v * (v * z) = z from
    fun z ↦ by rw [← mul_assoc, h, one_mul], square]

private theorem square_one_error (ht : FaithfulTrace τ) {v : A} (hv : v ∈ unitary A)
    (x y : A) : square τ (y - v * x * star v) = square τ (x - star v * y * v) := by
  have h := (Unitary.mem_iff.mp hv).2
  rw [← square_conj ht hv (x - star v * y * v), mul_sub, sub_mul,
    ← mul_assoc v (star v * y) v, ← mul_assoc v (star v) y, h, one_mul, mul_assoc y, h,
    mul_one, ← neg_sub y (v * x * star v)]
  simp only [square, star_neg, neg_mul_neg]

private theorem square_add (ht : FaithfulTrace τ) {x y : A} (h : τ (star x * y) = 0) :
    square τ (x + y) = square τ x + square τ y := by
  have h' := congrArg star h
  rw [← ht.star_eq, star_mul, star_star, star_zero] at h'
  rw [square, star_add, add_mul, mul_add, mul_add, map_add, map_add, map_add, h, h',
    add_zero, zero_add, Complex.add_re]
  rfl

private theorem square_sum (ht : FaithfulTrace τ) (R : ℕ → A)
    (h : ∀ i j, i < j → τ (star (R i) * R j) = 0) (m : ℕ) :
    square τ (∑ i ∈ Finset.range m, R i) = ∑ i ∈ Finset.range m, square τ (R i) := by
  induction m with
  | zero => simp [square]
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, square_add ht, ih]
    rw [star_sum, Finset.sum_mul, map_sum]
    exact Finset.sum_eq_zero fun i hi ↦ h i m (Finset.mem_range.mp hi)

variable {V X Y : ℝ → A}

private theorem orthogonal (ht : FaithfulTrace τ) (hW : Monotone W)
    (hV : Adapted W V) (hX : Adapted W X) (hY : Adapted W Y)
    (hcX : Centered τ W X) (hcY : Centered τ W Y) (p : Partition u n t)
    (i j : ℕ) (h : i < j) : τ (star (error V X Y u i) * error V X Y u j) = 0 := by
  have hi := hW (p.mono h.le)
  have hi' := hW (p.mono (show i + 1 ≤ j from h))
  have hv := hi (hV _ (p.nonneg i))
  have hd : star (error V X Y u i) ∈ W (u j) :=
    star_mem (sub_mem (sub_mem (hi' (hY _ (p.nonneg _))) (hi (hY _ (p.nonneg _))))
      (mul_mem (mul_mem hv (sub_mem (hi' (hX _ (p.nonneg _))) (hi (hX _ (p.nonneg _)))))
        (star_mem hv)))
  have hj := hV _ (p.nonneg j)
  have hle := p.mono (Nat.le_succ j)
  let d := star (error V X Y u i)
  change τ (d * (increment Y u j - V (u j) * increment X u j * star (V (u j)))) = 0
  rw [mul_sub, map_sub, show τ (d * increment Y u j) = 0 from hcY _ _ (p.nonneg j) hle d hd,
    ← mul_assoc d, ← mul_assoc d, ht.trace _ (star (V (u j))), ← mul_assoc]
  rw [show τ (star (V (u j)) * (d * V (u j)) * increment X u j) = 0 from
    hcX _ _ (p.nonneg j) hle _ (mul_mem (star_mem hj) (mul_mem hd hj)), sub_self]

theorem square_error_sum (ht : FaithfulTrace τ) (hW : Monotone W)
    (hV : Adapted W V) (hX : Adapted W X) (hY : Adapted W Y)
    (hcX : Centered τ W X) (hcY : Centered τ W Y) (p : Partition u n t) :
    square τ (Y t - Y 0 - step V X u n) =
      ∑ i ∈ Finset.range n, square τ (error V X Y u i) := by
  have hh := square_sum ht _ (orthogonal ht hW hV hX hY hcX hcY p) n
  have he : ∑ i ∈ Finset.range n, error V X Y u i = Y t - Y 0 - step V X u n := by
    unfold error
    rw [Finset.sum_sub_distrib]
    have hy := Finset.sum_range_sub (fun i ↦ Y (u i)) n
    rw [p.zero, p.last] at hy
    exact congrArg (fun y ↦ y - step V X u n) hy
  rw [he] at hh
  exact hh

/-- The squared errors are equal even before passing to a limit. -/
theorem square_error_eq (ht : FaithfulTrace τ) (hW : Monotone W)
    (hV : Adapted W V) (hX : Adapted W X) (hY : Adapted W Y)
    (hcX : Centered τ W X) (hcY : Centered τ W Y)
    (hu : ∀ s ≥ 0, V s ∈ unitary A) (p : Partition u n t) :
    square τ (Y t - Y 0 - step V X u n) =
      square τ (X t - X 0 - step (fun s ↦ star (V s)) Y u n) := by
  have hv' : Adapted W (fun s ↦ star (V s)) := fun s hs ↦ star_mem (hV s hs)
  rw [square_error_sum ht hW hV hX hY hcX hcY p,
    square_error_sum ht hW hv' hY hX hcY hcX p]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [error, star_star]
  exact square_one_error ht (hu _ (p.nonneg i)) _ _

theorem inverse_approx (ht : FaithfulTrace τ) (hW : Monotone W)
    (hV : Adapted W V) (hX : Adapted W X) (hY : Adapted W Y)
    (hcX : Centered τ W X) (hcY : Centered τ W Y)
    (hu : ∀ s ≥ 0, V s ∈ unitary A) (hx : X 0 = 0) (hy : Y 0 = 0)
    (ha : Approximable τ (fun s ↦ star (V s)) Y X t) :
    Approximable τ V X Y t := by
  intro ε hε
  obtain ⟨n, u, p, he⟩ := ha ε hε
  have hh := square_error_eq ht hW hV hX hY hcX hcY hu p
  rw [hx, hy, sub_zero, sub_zero] at hh
  exact ⟨n, u, p, hh.trans_lt he⟩

/-- Conditional expectation makes membership stable under tracial approximations. -/
theorem mem_of_approx (ht : FaithfulTrace τ) (hE : IsExpectation τ D E) {x : A}
    (h : ∀ ε : ℝ, 0 < ε → ∃ y ∈ D, square τ (x - y) < ε) : x ∈ D := by
  have he : square τ (x - E x) = 0 := by
    refine le_antisymm (le_of_not_gt fun hp ↦ ?_) (ht.nonneg _)
    obtain ⟨y, hy, hh⟩ := h _ hp
    exact (best hE ht.nonneg x hy).not_gt hh
  exact (sub_eq_zero.mp (ht.faithful _ he)).symm ▸ hE.mem x

theorem step_mem (hB : Monotone B) (p : Partition u n t)
    (hV : ∀ s ≥ 0, s ≤ t → V s ∈ B s)
    (hX : ∀ s ≥ 0, s ≤ t → X s ∈ B s) : step V X u n ∈ B t := by
  refine sum_mem fun i hi ↦ ?_
  have hi' := Finset.mem_range.mp hi
  have hv := hB (p.le_end hi'.le) (hV _ (p.nonneg _) (p.le_end hi'.le))
  have hx := hB (p.le_end hi'.le) (hX _ (p.nonneg _) (p.le_end hi'.le))
  have hx' := hB (p.le_end hi') (hX _ (p.nonneg _) (p.le_end hi'))
  exact mul_mem (mul_mem hv (sub_mem hx' hx)) (star_mem hv)

theorem mem_of_rotation (ht : FaithfulTrace τ) (hB : Monotone B)
    (hE : IsExpectation τ (B t) E)
    (hV : ∀ s ≥ 0, s ≤ t → V s ∈ B s)
    (hX : ∀ s ≥ 0, s ≤ t → X s ∈ B s)
    (ha : Approximable τ V X Y t) : Y t ∈ B t := by
  refine mem_of_approx ht hE fun ε hε ↦ ?_
  obtain ⟨n, u, p, he⟩ := ha _ hε
  exact ⟨_, step_mem hB p hV hX, he⟩

/-- The unital star algebra of increments up to time `t` is dense for the trace square. -/
def GeneratedBy (τ : A →ₗ[ℂ] ℂ) (D : StarSubalgebra ℂ A) (T : ℝ → G → J → A)
    (t : ℝ) : Prop :=
  ∀ x ∈ D, ∀ ε : ℝ, 0 < ε → ∃ y ∈ StarAlgebra.adjoin ℂ
    {z : A | ∃ (g : G) (j : J) (a b : ℝ),
      0 ≤ a ∧ a ≤ b ∧ b ≤ t ∧ z = T b g j - T a g j}, square τ (x - y) < ε

section Filtrations
variable {S T : ℝ → G → J → A} {U : ℝ → G → A}

/-- `T` denotes the original driving process and `S` its rotation by `U*`. -/
theorem filtration_eq (ht : FaithfulTrace τ) (hB : Monotone B) (hin : B t ≤ W t)
    (hE : IsExpectation τ (B t) E) (hgen : GeneratedBy τ (W t) T t)
    (hU : ∀ s ≥ 0, s ≤ t → ∀ g, U s g ∈ B s)
    (hS : ∀ s ≥ 0, s ≤ t → ∀ g j, S s g j ∈ B s)
    (ha : ∀ s ≥ 0, s ≤ t → ∀ g j, Approximable τ (fun r ↦ U r g)
      (fun r ↦ S r g j) (fun r ↦ T r g j) s) :
    W t = B t := by
  have hT (s : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (g : G) (j : J) : T s g j ∈ B t := by
    refine mem_of_approx ht hE fun ε hε ↦ ?_
    obtain ⟨n, u, p, he⟩ := ha s hs hst g j ε hε
    exact ⟨_, hB hst (step_mem hB p (V := fun r ↦ U r g) (X := fun r ↦ S r g j)
      (fun r hr hrs ↦ hU r hr (hrs.trans hst) g)
      (fun r hr hrs ↦ hS r hr (hrs.trans hst) g j)), he⟩
  refine le_antisymm (fun x hx ↦ mem_of_approx ht hE fun ε hε ↦ ?_) hin
  obtain ⟨y, hy, he⟩ := hgen x hx ε hε
  refine ⟨y, StarAlgebra.adjoin_le (S := B t) (s := _) ?_ hy, he⟩
  rintro z ⟨g, j, a, b, ha, hab, hb, rfl⟩
  exact sub_mem (hT b (ha.trans hab) hb g j) (hT a ha (hab.trans hb) g j)

/-- Equality of the filtrations starting only with sums for the forward rotation.
Centered increments of both processes are relative to the larger filtration. -/
theorem filtration_eq_of_forward (ht : FaithfulTrace τ) (hW : Monotone W) (hB : Monotone B)
    (hin : ∀ s ≥ 0, B s ≤ W s) (ht0 : 0 ≤ t)
    (hE : IsExpectation τ (B t) E) (hgen : GeneratedBy τ (W t) T t)
    (hU : ∀ s ≥ 0, ∀ g, U s g ∈ B s) (hu : ∀ s ≥ 0, ∀ g, U s g ∈ unitary A)
    (hS : ∀ s ≥ 0, ∀ g j, S s g j ∈ B s) (hT : ∀ s ≥ 0, ∀ g j, T s g j ∈ W s)
    (hs0 : ∀ g j, S 0 g j = 0) (ht' : ∀ g j, T 0 g j = 0)
    (hcS : ∀ g j, Centered τ W (fun r ↦ S r g j))
    (hcT : ∀ g j, Centered τ W (fun r ↦ T r g j))
    (ha : ∀ s ≥ 0, s ≤ t → ∀ g j, Approximable τ (fun r ↦ star (U r g))
      (fun r ↦ T r g j) (fun r ↦ S r g j) s) :
    W t = B t := by
  refine filtration_eq (U := U) (S := S) ht hB (hin t ht0) hE hgen
    (fun s hs _ ↦ hU s hs) (fun s hs _ ↦ hS s hs) ?_
  intro s hs hst g j
  exact inverse_approx ht hW (fun r hr ↦ hin r hr (hU r hr g))
    (fun r hr ↦ hin r hr (hS r hr g j)) (fun r hr ↦ hT r hr g j)
    (hcS g j) (hcT g j) (fun r hr ↦ hu r hr g) (hs0 g j) (ht' g j) (ha s hs hst g j)

end Filtrations
end
end Microstates.InverseRotation
