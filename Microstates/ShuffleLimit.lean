import Microstates.FreeShuffle
import CStarAbsorption.TracialIsomorphismApprox

/-! Passing from algebraic agreement on a free complement and the base
to pointwise approximation for the trace norm of order two. -/
namespace Microstates.ShuffleLimit
open CStarAbsorption Filter
noncomputable section
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A) (N B : StarSubalgebra ℂ A)
    (φ : ℕ → N ≃⋆ₐ[ℂ] A)
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)

def stable : StarSubalgebra ℂ N where
  carrier := {x | ∀ᶠ l in atTop, φ l x = (x : A)}
  zero_mem' := by simp
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    filter_upwards [hx,hy] with l h k
    rw [map_mul,h,k]; rfl
  add_mem' := by
    intro x y hx hy
    filter_upwards [hx,hy] with l h k
    rw [map_add,h,k]; rfl
  algebraMap_mem' := by
    intro z
    filter_upwards with l
    rw [AlgHomClass.commutes]
    rfl
  star_mem' := by
    intro x hx
    filter_upwards [hx] with l h
    rw [map_star,h]; rfl

def core (u : ℕ → N) :=
  StarAlgebra.adjoin ℂ ({x : N | x.val ∈ B} ∪ Set.range u)

theorem approx (u : ℕ → N) (v : ℕ ⊕ ℕ → A) (hv : ∀ j, v (.inl j) = u j)
    (ht : ∀ l a, τ.positiveMap (φ l a) = τ.positiveMap a.val)
    (hb : ∀ l, ∀ a : N, a.val ∈ B → φ l a = a.val)
    (hu : ∀ l j, φ l (u j) = v (FreeShuffle.shuffle l j))
    (hd : ∀ a : N, ∀ ε : ℝ, 0 < ε → ∃ b ∈ core N B u, ‖J (a.val - b.val)‖ < ε) :
    RelativeTracialIsomorphismApprox τ N B := by
  have hc : core N B u ≤ stable N φ := by
    apply StarAlgebra.adjoin_le
    rintro a (ha | ⟨j,rfl⟩)
    · exact Eventually.of_forall (fun l => hb l _ ha)
    · change ∀ᶠ l in atTop, φ l (u j) = _
      filter_upwards [eventually_gt_atTop j] with l h
      rw [hu,FreeShuffle.initial h,hv]
  intro F hF hFN ε he
  have h (a : A) (ha : a ∈ F) : ∀ᶠ l in atTop, ‖J (φ l ⟨a,hFN ha⟩ - a)‖ < ε := by
    let z : N := ⟨a,hFN ha⟩
    obtain ⟨b,hb',he'⟩ := hd z (ε/2) (by positivity)
    have ev : ∀ᶠ l in atTop, φ l b = b.val := hc hb'
    filter_upwards [ev] with l hl
    have norm : ‖J (φ l (z-b))‖ = ‖J (z.val-b.val)‖ := by
      have e := ht l (star (z-b) * (z-b))
      rw [map_mul,map_star] at e
      simp only [norm_eq_sqrt_re_inner (𝕜 := ℂ),traceHilbertInclusion_inner]
      exact congrArg (fun t : ℂ => Real.sqrt t.re) e
    rw [map_sub,hl] at norm
    change ‖J (φ l z - z.val)‖ < ε
    rw [← sub_add_sub_cancel (φ l z) b.val z.val,map_add]
    apply (norm_add_le _ _).trans_lt
    rw [norm,← neg_sub z.val b.val,map_neg,norm_neg]
    linarith
  letI := hF.fintype
  have all : ∀ᶠ l in atTop, ∀ a : F, ‖J (φ l ⟨a.val,hFN a.property⟩ - a.val)‖ < ε :=
    eventually_all.mpr fun a => h a.val a.property
  obtain ⟨l,hl⟩ := all.exists
  exact ⟨φ l,ht l,hb l,fun a ha => hl ⟨a.val,ha⟩⟩

end
end Microstates.ShuffleLimit
