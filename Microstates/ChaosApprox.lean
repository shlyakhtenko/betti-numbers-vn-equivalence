import Microstates.ChaosCovariance

namespace Microstates.ChaosApprox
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

omit [CompleteSpace H] in
theorem cauchy {X Y F : ℕ → H} {u v : H} {z : ℂ}
    (hx : Tendsto X atTop (𝓝 u)) (hy : Tendsto Y atTop (𝓝 v))
    (hf : ∀ p q, inner ℂ (F p) (F q) = z * (inner ℂ (X p) (X q) * inner ℂ (Y p) (Y q))) :
    CauchySeq F := by
  let L := z * (inner ℂ u u * inner ℂ v v)
  have h (p q : ℕ × ℕ → ℕ) (hp : Tendsto p atTop atTop) (hq : Tendsto q atTop atTop) :
      Tendsto (fun k => inner ℂ (F (p k)) (F (q k))) atTop (𝓝 L) := by
    simp_rw [hf]
    exact tendsto_const_nhds.mul (((hx.comp hp).inner (hx.comp hq)).mul
      ((hy.comp hp).inner (hy.comp hq)))
  have f : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]; exact tendsto_fst
  have g : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]; exact tendsto_snd
  have e := ((h _ _ f f).sub (h _ _ f g)).sub ((h _ _ g f).sub (h _ _ g g))
  simp only [sub_self] at e
  rw [cauchySeq_iff_tendsto_dist_atTop_0]
  simp_rw [dist_eq_norm, norm_eq_sqrt_re_inner (𝕜 := ℂ),inner_sub_left,inner_sub_right]
  simpa [Function.comp_def] using (Complex.continuous_re.continuousAt.tendsto.comp e).sqrt

theorem approximate (D : Submodule ℂ A) (x : A) :
    ∃ X : ℕ → A, (∀ k, X k ∈ D) ∧
      Tendsto (fun k => J (X k)) atTop (𝓝 (proj J D (J x))) := by
  have hp : proj J D (J x) ∈ closure (D.map J : Set H) :=
    Submodule.starProjection_apply_mem (D.map J).topologicalClosure (J x)
  obtain ⟨u,hu,h⟩ := mem_closure_iff_seq_limit.mp hp
  choose X hx he using (show ∀ k, ∃ z ∈ D, J z = u k from hu)
  exact ⟨X,hx,by simp_rw [he]; exact h⟩

include ht hs hJ

omit [CompleteSpace H] in
theorem pairing_limit {X Y : ℕ → A} {u v : H}
    (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 ≤ c) (hcd : c ≤ d)
    (hx : ∀ k, X k ∈ W a) (hy : ∀ k, Y k ∈ W a)
    (lx : Tendsto (fun k => J (X k)) atTop (𝓝 u))
    (ly : Tendsto (fun k => J (Y k)) atTop (𝓝 v))
    (hr : r ∈ W c) (hs' : s ∈ W c)
    (ex : inner ℂ u (J r) = inner ℂ (J x) (J r))
    (ey : inner ℂ v (J s) = inner ℂ (J y) (J s)) (hxa : x ∈ W a) (hya : y ∈ W a) :
    Tendsto (fun k => inner ℂ (J (inc S a b i (X k) (Y k))) (J (inc S c d j r s))) atTop
      (𝓝 (inner ℂ (J (inc S a b i x y)) (J (inc S c d j r s)))) := by
  obtain ⟨z,hz⟩ := ChaosCovariance.factor ht hs ha hab hc hcd i j
  have h := (tendsto_const_nhds (x := z)).mul
    ((lx.inner (tendsto_const_nhds (x := J r))).mul (ly.inner (tendsto_const_nhds (x := J s))))
  simp_rw [ex,ey,hJ] at h
  simp_rw [hJ, fun k => hz _ (hx k) _ (hy k) _ hr _ hs', hz _ hxa _ hya _ hr _ hs']
  exact h

theorem test (ha : 0 ≤ a) (hat : a ≤ t) (hct : c ≤ t) (hx : x ∈ W a)
    (hr : Word S c n r) :
    inner ℂ (proj J (layer S a n) (J x)) (J r) = inner ℂ (J x) (J r) := by
  rw [← stable ht hs J hJ ha hat hx n]
  have hm : J r ∈ ((layer S t n).map J).topologicalClosure :=
    Submodule.le_topologicalClosure _ ⟨_,Submodule.subset_span (later hr hct),rfl⟩
  exact (sub_eq_zero.mp ((inner_sub_left (𝕜 := ℂ) _ _ _).symm.trans
    (Submodule.starProjection_inner_eq_zero (J x) _ hm))).symm

end
end Microstates.ChaosApprox
