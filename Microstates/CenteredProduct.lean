import Microstates.AmalgamCenter
import Microstates.AmalgamColor

/-! Vanishing of all base coefficients of a centered alternating product. -/
namespace Microstates.CenteredProduct
open CStarAbsorption AmalgamColor WordAAP
open scoped ComplexOrder
variable {A B G : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [Group B] [Fintype B] [Group G] {F : Bool → Type} [∀ i, Group (F i)]
    (τ : FaithfulTracialState A) (f : ∀ i, B →* F i) (j : ∀ i, F i →* G)
    (v : G →* unitary A) (S : Bool → Set A)
local notation "t" => (τ.positiveMap)
local notation "V" => (fun g => (v g : A))

inductive Word : Bool → A → Prop
  | single (i) (x : A) (hx : x ∈ S i) (hc : ∀ b, t (V (j i (f i b)) * x) = 0) :
      Word i x
  | cons {i k w} (x : A) (hx : x ∈ S i) (hc : ∀ b, t (V (j i (f i b)) * x) = 0)
      (hne : i ≠ k) (tail : Word k w) : Word i (x*w)

theorem vanish {c : G → Option Bool} (hc : Detects f j c)
    (hf : ∀ i, Function.Injective (f i)) (hj : ∀ i, Function.Injective (j i))
    (hv : ∀ g, g ≠ 1 → t (V g) = 0) (hd : ∀ i, denseIn τ (v.comp (j i)) (S i))
    {i w} (hw : Word τ f j v S i w) (b : B) : t (V (j i (f i b)) * w) = 0 := by
  let good := fun (k : Bool) (y : G) =>
    ∀ a : F k, a ∉ (f k).range → c (y * j k a)⁻¹ = some k
  have step (k : Bool) (y : G) (hy : c y⁻¹ ≠ some k) : good k y := by
    intro a ha
    rw [mul_inv_rev,← map_inv]
    exact hc.2 k _ (fun h => ha ((f k).range.inv_mem_iff.mp h)) _ hy
  have mul (g h : G) : V (g*h) = V g * V h := congrArg Subtype.val (map_mul v g h)
  have trace (k : Bool) (a : F k) (ha : a ≠ 1) : t (V (j k a)) = 0 :=
    hv _ (fun e => ha (hj k (e.trans (map_one _).symm)))
  have aux {k z} (h : Word τ f j v S k z) : ∀ y, good k y → t (V y * z) = 0 := by
    induction h with
    | single k x hx hcent =>
      intro y hy
      apply AmalgamCenter.off_base τ (f k) (v.comp (j k)) (hf k) (trace k)
        (hd k) hx hcent
      intro a ha
      change t (V y * V (j k a)) = 0
      rw [← mul]
      apply hv
      intro e
      have hm := hy a ha
      rw [e,inv_one,hc.1] at hm
      contradiction
    | @cons k l z x hx hcent ne _ ih =>
      intro y hy
      rw [← mul_assoc,τ.tracial,← mul_assoc]
      apply AmalgamCenter.off_base τ (f k) (v.comp (j k)) (hf k) (trace k) (hd k) hx hcent
      intro a ha
      change t (z * V y * V (j k a)) = 0
      rw [mul_assoc,← mul,τ.tracial]
      apply ih
      exact step l _ (by rw [hy a ha]; exact fun e => ne (Option.some.inj e))
  apply aux hw
  intro a ha
  rw [← map_mul]
  have hn : f i b * a ∉ (f i).range := fun h =>
    ha (((f i).range.mul_mem_cancel_left ⟨b,rfl⟩).mp h)
  simpa only [one_mul] using step i 1 (by rw [inv_one,hc.1]; simp) _ hn

end Microstates.CenteredProduct
