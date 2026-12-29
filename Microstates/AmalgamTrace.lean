import Microstates.AmalgamForm
import Microstates.AmalgamCenter

namespace Microstates.AmalgamTrace
open AmalgamColor AmalgamForm CStarAbsorption WordAAP
open scoped ComplexOrder
noncomputable section
variable {A B G H : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [Group B] [Fintype B] [Group G] [Group H]
    {F K : Bool → Type} [∀ i, Group (F i)] [∀ i, Group (K i)]
    (τ : FaithfulTracialState A)
    (f : ∀ i, B →* F i) (j : ∀ i, F i →* G)
    (k : ∀ i, B →* K i) (l : ∀ i, K i →* H)
    (v : G →* unitary A) (w : H →* unitary A)
local notation "t" => (τ.positiveMap)
local notation "V" => (fun g => (v g : A))
local notation "W" => (fun g => (w g : A))

theorem transfer {c : G → Option Bool} (hc : Detects f j c)
    (hf : ∀ i, Function.Injective (f i)) (hj : ∀ i, Function.Injective (j i))
    (hv : ∀ x, x ≠ 1 → t (V x) = 0)
    (hw : ∀ i x, x ≠ 1 → t (W (l i x)) = 0)
    (agree : ∀ i d, v (j i (f i d)) = w (l i (k i d)))
    (hd : ∀ i, denseIn τ (v.comp (j i)) (Set.range fun x => W (l i x)))
    (b : B →* H) (hb : ∀ i d, l i (k i d) = b d)
    (gen : Subgroup.closure (letters l) = ⊤) :
    ∀ x : H, x ≠ 1 → t (W x) = 0 := by
  have mul (x y : G) : V (x*y) = V x * V y := congrArg Subtype.val (map_mul v x y)
  have prod (x y : H) : W (x*y) = W x * W y := congrArg Subtype.val (map_mul w x y)
  have step (i : Bool) (u : F i) (hu : u ∉ (f i).range)
      (y : G) (hy : c y⁻¹ ≠ some i) : c (y * j i u)⁻¹ = some i := by
    rw [mul_inv_rev,← map_inv]
    exact hc.2 i _ (fun e => hu ((f i).range.inv_mem_iff.mp e)) _ hy
  have centered (i : Bool) (u : K i) (hu : u ∉ (k i).range) (d : B) :
      t (V (j i (f i d)) * W (l i u)) = 0 := by
    change t ((v (j i (f i d))).val * W (l i u)) = 0
    rw [agree,← prod,← map_mul]
    exact hw i _ (fun he => hu ⟨d⁻¹,by rw [map_inv]; exact (inv_eq_of_mul_eq_one_right he)⟩)
  have vanish (i : Bool) (x : F i) (hx : x ≠ 1) : t (V (j i x)) = 0 :=
    hv _ (fun e => hx (hj i (e.trans (map_one _).symm)))
  have aux {i x} (r : Reduced k l i x) : ∀ y, c y⁻¹ ≠ some i → t (V y * W x) = 0 := by
    induction r with
    | single i u hu =>
      intro y hy
      refine AmalgamCenter.off_base τ (f i) (v.comp (j i)) (hf i) (vanish i)
        (hd i) ⟨u,rfl⟩ (centered i u hu) _ ?_
      intro z hz
      change t (V y * V (j i z)) = 0
      rw [← mul]
      apply hv
      intro e
      have h := step i z hz y hy
      rw [e,inv_one,hc.1] at h
      contradiction
    | @cons i a x u hu ne _ ih =>
      intro y hy
      rw [prod,← mul_assoc,τ.tracial,← mul_assoc]
      refine AmalgamCenter.off_base τ (f i) (v.comp (j i)) (hf i) (vanish i)
        (hd i) ⟨u,rfl⟩ (centered i u hu) _ ?_
      intro z hz
      change t (W x * V y * V (j i z)) = 0
      rw [mul_assoc,← mul,τ.tracial]
      exact ih _ (by rw [step i z hz y hy]; exact fun e => ne (Option.some.inj e))
  intro x hx
  rcases normal k l b hb gen x with ⟨d,rfl⟩ | ⟨i,r⟩
  · rw [← hb false] at hx ⊢
    exact hw _ _ (fun e => hx (by rw [e,map_one]))
  · have e := aux r 1 (by rw [inv_one,hc.1]; simp)
    change t ((v 1).val * W x) = 0 at e
    rw [map_one] at e
    change t (1 * W x) = 0 at e
    rwa [one_mul] at e

end
end Microstates.AmalgamTrace
