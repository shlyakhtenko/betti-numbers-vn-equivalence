import Microstates.ChaosApprox

namespace Microstates.ChaosPiece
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

open ChaosApprox
include ht hs hJ

theorem limit (ha : 0 ≤ a) (hab : a ≤ b) (hbt : b ≤ t) (hx : x ∈ W a) (hy : y ∈ W a)
    {X Y : ℕ → A} (hx' : ∀ k, X k ∈ layer S a n) (hy' : ∀ k, Y k ∈ layer S a m)
    (lx : Tendsto (fun k => J (X k)) atTop (𝓝 (proj J (layer S a n) (J x))))
    (ly : Tendsto (fun k => J (Y k)) atTop (𝓝 (proj J (layer S a m) (J y)))) :
    Tendsto (fun k => J (inc S a b i (X k) (Y k))) atTop
      (𝓝 (proj J (position S t n m) (J (inc S a b i x y)))) := by
  have ax := fun k => adaptedLayer hs (hx' k)
  have ay := fun k => adaptedLayer hs (hy' k)
  let F := fun k => J (inc S a b i (X k) (Y k))
  have cf : CauchySeq F := by
    obtain ⟨z,hz⟩ := ChaosCovariance.factor ht hs ha hab ha hab i i
    apply cauchy (z := z) lx ly
    intro p q
    unfold F
    rw [hJ,hJ,hJ]
    exact hz _ (ax p) _ (ay p) _ (ax q) _ (ay q)
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete cf
  suffices e : proj J (position S t n m) (J (inc S a b i x y)) = v by rw [e]; exact hv
  apply characterize J
  · apply (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hv
    exact Eventually.of_forall fun k => Submodule.le_topologicalClosure _
      ⟨_,piece_mem (i := i) ha hab hbt (hx' k) (hy' k),rfl⟩
  intro w hw
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨c,d,j,r,s,hc,hcd,hdt,hr,hs',rfl⟩ := hw
    rw [inner_sub_left, sub_eq_zero]
    have hl := pairing_limit (i := i) (j := j) J hJ ht hs ha hab hc hcd ax ay lx ly
      (ChaosWord.adapted hs hr) (ChaosWord.adapted hs hs')
      (test J hJ ht hs ha (hab.trans hbt) (hcd.trans hdt) hx hr)
      (test J hJ ht hs ha (hab.trans hbt) (hcd.trans hdt) hy hs') hx hy
    exact tendsto_nhds_unique hl (hv.inner tendsto_const_nhds)
  | zero => simp
  | add _ _ _ _ h1 h2 => simp [inner_add_right,h1,h2]
  | smul _ _ _ h => simp [inner_smul_right,h]

end
end Microstates.ChaosPiece
