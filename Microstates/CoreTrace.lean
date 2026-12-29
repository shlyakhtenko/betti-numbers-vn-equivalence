import Microstates.WordReduction

namespace Microstates.CoreTrace
open CyclicTrace WordReduction CyclicCancellation FreeConjugation CocycleDerivative
  Complementation RealCocycle
noncomputable section
variable {G A : Type*} [Group G] [Ring A] [Algebra ℂ A] (u : G →* A) (V : Subalgebra ℂ A)

theorem generated (T : A →ₗ[ℂ] ℂ) (hw : ∀ l, T (word u V l) = 0)
    {z : A} (hz : z ∈ Algebra.adjoin ℂ (Set.range u ∪ (V : Set A))) : T z = 0 := by
  change z ∈ (Algebra.adjoin ℂ (Set.range u ∪ (V : Set A))).toSubmodule at hz
  rw [Algebra.adjoin_eq_span] at hz
  suffices Submodule.span ℂ (↑(Submonoid.closure (Set.range u ∪ (V : Set A))) : Set A) ≤
      LinearMap.ker T from this hz
  apply Submodule.span_le.mpr
  intro a ha
  change a ∈ Submonoid.closure _ at ha
  suffices ∃ l, word u V l = a by
    obtain ⟨l,rfl⟩ := this
    exact hw l
  induction ha using Submonoid.closure_induction with
  | one => exact ⟨[],rfl⟩
  | mem x h =>
    rcases h with ⟨g,rfl⟩|hx
    · exact ⟨[(g,1)],by simp [word]⟩
    · exact ⟨[(1,⟨x,hx⟩)],by simp [word]⟩
  | mul a b _ _ ha hb =>
    obtain ⟨p,rfl⟩ := ha
    obtain ⟨q,rfl⟩ := hb
    exact ⟨p ++ q,append u V p q⟩

variable [StarRing A] [StarModule ℂ A] (τ : A →ₗ[ℂ] ℂ) (B : Option Unit → StarSubalgebra ℂ A)
    (hf : Free τ B) (ht : τ 1 = 1) (tr : ∀ a b, τ (a*b) = τ (b*a))
    (hm : ∀ g, u g ∈ B none) (hg : ∀ g, g ≠ 1 → τ (u g) = 0)
    {s : A} (hs : s ∈ B (some ())) (ts : τ s = 0)
    {c : G → GroupHilbert G} (hc : ∀ g, finite (c g))
include hf ht tr hm hg hs ts hc

theorem group (g : G) : τ (D u s c g) = 0 := by
  rw [D,expansion u s (hc g),Finset.sum_mul,map_sum]
  apply Finset.sum_eq_zero
  intro k _
  rw [smul_mul_assoc,map_smul,mul_assoc,mul_assoc,tr (u k),mul_assoc,mul_assoc,
    ← map_mul u g k,← map_mul]
  by_cases e : k⁻¹ * (g*k) = 1
  · rw [e,map_one,mul_one,ts,smul_zero]
  rw [first hf ht hs (FreeConjugation.Reduced.single (hm _) (hg _ e)),smul_zero]

theorem trace_zero (hv : ∀ x ∈ V, x ∈ B (some ()))
    (gen : Algebra.adjoin ℂ (Set.range u ∪ (V : Set A)) = ⊤)
    (d : A →ₗ[ℂ] A) (hd : ∀ a l, d (a*l) = a*d l + d a*l)
    (dv : ∀ x ∈ V, d x = 0) (du : ∀ g, d (u g) = D u s c g) (a : A) :
    τ (d a) = 0 := by
  have cyc (x y : A) : τ (d (x*y)) = τ (d (y*x)) := by
    rw [hd,hd,map_add,map_add,tr x,tr (d x),add_comm]
  apply generated u V (τ.comp d) _ (show a ∈ Algebra.adjoin ℂ (Set.range u ∪ (V : Set A))
    from gen.symm ▸ Algebra.mem_top)
  apply vanish u V τ _ cyc _ _ ht
  · exact fun _ hz => reduced τ B u V hf ht tr hm hg hs ts hc hv d hd dv du hz
  · intro g
    rw [LinearMap.comp_apply,du]
    exact group u τ B hf ht tr hm hg hs ts hc g
  · intro x
    rw [LinearMap.comp_apply,dv x x.property,map_zero]

end
end Microstates.CoreTrace
