import Microstates.ChaosPiece

namespace Microstates.ChaosStep
open TraceDistance TraceProjection InverseRotation StepIsometry
noncomputable section
variable {A I : Type*} [CStarAlgebra A] {τ : A →ₗ[ℂ] ℂ}
  {W : ℝ → StarSubalgebra ℂ A} {S : ℝ → I → A}
  {a b c d : ℝ} {x y r s : A} {i j : I}

open ChaosWord ChaosInterval ChaosParseval ChaosPosition ChaosTruncate Filter
open scoped Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (J : A →ₗ[ℂ] H) (hJ : ∀ x y, inner ℂ (J x) (J y) = τ (star x * y))
    [DecidableEq I] (ht : FaithfulTrace τ) (hs : Increments τ W S)
    {t : ℝ} {n m : ℕ}

variable {U V : ℝ → I → A} {u : ℕ → ℝ} {q : ℕ}

omit [CompleteSpace H] in
include hJ in
theorem square_eq (x : A) : square τ x = ‖J x‖ ^ 2 := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),hJ]
  rfl

include ht hs hJ

theorem isometry (F : Finset I) (w : ℝ → I → ℂ) (n m : ℕ)
    (hU : StepIsometry.Adapted W U) (hV : StepIsometry.Adapted W V)
    (p : Partition u q t) :
    energy J (position S t n m) (J (integral F S w U V u q)) =
      ∑ k ∈ Finset.range q, (u (k+1) - u k) *
        ∑ i ∈ F, ‖w (u k) i‖ ^ 2 *
          (energy J (layer S (u k) n) (J (U (u k) i)) *
           energy J (layer S (u k) m) (J (V (u k) i))) := by
  choose X hx lx using fun a i => ChaosApprox.approximate J (layer S a n) (U a i)
  choose Y hy ly using fun a i => ChaosApprox.approximate J (layer S a m) (V a i)
  let f := fun l => integral F S w (fun a i => X a i l) (fun a i => Y a i l) u q
  have hlim : Tendsto (fun l => J (f l)) atTop
      (𝓝 (proj J (position S t n m) (J (integral F S w U V u q)))) := by
    simp only [f,integral,slice,piece,map_sum,map_smul]
    apply tendsto_finsetSum
    intro k hk
    apply tendsto_finsetSum
    intro i _
    exact tendsto_const_nhds.smul (ChaosPiece.limit (i := i) J hJ ht hs
      (p.nonneg k) (p.mono (Nat.le_succ k)) (p.le_end (Finset.mem_range.mp hk))
      (hU _ (p.nonneg k) i) (hV _ (p.nonneg k) i) (hx _ i) (hy _ i) (lx _ i) (ly _ i))
  refine tendsto_nhds_unique (hlim.norm.pow 2) ?_
  have eq (l : ℕ) : ‖J (f l)‖ ^ 2 =
      ∑ k ∈ Finset.range q, (u (k+1) - u k) *
        ∑ i ∈ F, ‖w (u k) i‖ ^ 2 *
          (‖J (X (u k) i l)‖ ^ 2 * ‖J (Y (u k) i l)‖ ^ 2) := by
    have e := integral_square (U := fun a i => X a i l) (V := fun a i => Y a i l)
      F w ht hs (fun a _ i => adaptedLayer hs (hx a i l))
      (fun a _ i => adaptedLayer hs (hy a i l)) p
    simp only [square_eq J hJ] at e
    exact e
  simp_rw [eq]
  exact tendsto_finsetSum _ fun k _ => tendsto_const_nhds.mul
    (tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul
      (((lx (u k) i).norm.pow 2).mul ((ly (u k) i).norm.pow 2)))

end
end Microstates.ChaosStep
