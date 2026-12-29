import Microstates.Jung

namespace Microstates.PackingScale
open Filter Topology Real Packing Clouds Metric

theorem transfer {U V : Type} [MetricSpace U] [MetricSpace V]
    {E : Set U} {F : Set V} (he : TotallyBounded E) (hf : TotallyBounded F)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (f : U → V) (hm : Set.MapsTo f E F)
    (hd : ∀ x ∈ E, ∀ y ∈ E, dist (f x) (f y) < 2*b → dist x y < a) :
    number a E ≤ number b F := by
  classical
  obtain ⟨S,hS,hs⟩ := exists_largest he ha
  have far (x) (hx : x ∈ S) (y) (hy : y ∈ S) (hne : x ≠ y) : 2*b ≤ dist (f x) (f y) := by
    by_contra! h
    exact Set.disjoint_left.mp (hS.2 hx hy hne) (mem_ball_self ha)
      (mem_ball.mpr (hd x (hS.1 hx) y (hS.1 hy) h))
  have hi : Set.InjOn f (S : Set U) := by
    intro x hx y hy eq
    by_contra hne
    have H := far x hx y hy hne
    rw [eq,dist_self] at H
    linarith
  rw [← hs,← Finset.card_image_of_injOn hi]
  apply card_le_number hf hb
  constructor
  · rw [Finset.coe_image]
    exact Set.image_subset_iff.mpr fun _ hx => hm (hS.1 hx)
  · intro u hu v hv ne
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hv
    apply Set.disjoint_left.mpr
    intro z hz hw
    have h := dist_triangle (f x) z (f y)
    linarith only [h,mem_ball'.mp hz,mem_ball.mp hw,far x hx y hy (fun e => ne (congrArg f e))]

theorem slope_le {P Q : ℝ → ℝ} {C : ℝ} (hc : 0 < C)
    (h : ∀ r > 0, P (C*r) ≤ Q r)
    (hp : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 ≤ slope P x)
    (hq : IsBoundedUnder (· ≤ ·) (𝓝[>] (0:ℝ)) (slope Q)) :
    limsup (slope P) (𝓝[>] 0) ≤ limsup (slope Q) (𝓝[>] 0) := by
  by_contra! hh
  obtain ⟨a,ha,ha'⟩ := exists_between hh
  obtain ⟨b,hb,hb'⟩ := exists_between ha'
  have hf := frequently_lt_of_lt_limsup (isCoboundedUnder_le_of_eventually_le _ hp) hb'
  have hu := eventually_lt_of_limsup_lt ha hq
  have hd : Tendsto (fun x : ℝ => x / C) (𝓝[>] 0) (𝓝[>] 0) := by
    have h0 : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using h0.div_const C, ?_⟩
    filter_upwards [eventually_mem_nhdsWithin] with x hx using div_pos hx hc
  have hl := tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot 0)
  have ht := (tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero).eventually
    (eventually_gt_atTop (a * log C / (b-a)))
  obtain ⟨x,hx,hp',hlx,htx,hlc,hq'⟩ :=
    (hf.and_eventually (eventually_mem_nhdsWithin.and (hl.and (ht.and (hd.eventually
      (hl.and hu)))))).exists
  change 0 < x at hp'
  have he := h (x/C) (div_pos hp' hc)
  rw [mul_div_cancel₀ x hc.ne'] at he
  rw [slope,abs_of_neg hlx,lt_div_iff₀ (neg_pos.mpr hlx)] at hx
  rw [slope,abs_of_neg hlc,div_lt_iff₀ (neg_pos.mpr hlc),log_div hp'.ne' hc.ne'] at hq'
  have hz := (div_lt_iff₀ (sub_pos.mpr hb)).mp htx
  change a * log C < -log x * (b-a) at hz
  linarith only [hz,hx,hq',he]

end Microstates.PackingScale
