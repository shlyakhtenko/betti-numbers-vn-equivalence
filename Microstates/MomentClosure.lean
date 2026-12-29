import Microstates.CornerWord
import Microstates.AlternatingTrace

/-! Extend alternating moments separately in each letter by trace duality.
No uniform operator norm bounds on approximating sequences are needed. -/
namespace Microstates.MomentClosure
open CStarAbsorption ThreeSteps CornerWord
open scoped ComplexOrder
noncomputable section
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A)
local notation "trc" => τ.positiveMap
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)

def close (S : Set A) : Set A :=
  {x | ∀ ε : ℝ, 0 < ε → ∃ a ∈ S, gap τ a x < ε}

theorem test {S : Set A} {x : A} (hx : x ∈ close τ S) (y : A)
    (h : ∀ a ∈ S, trc (y*a) = 0) : trc (y*x) = 0 := by
  let T := {z : TraceHilbert (faithfulTraceOfState τ) | inner ℂ (J (star y)) z = 0}
  have cl : IsClosed T := isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have eq (b : A) : inner ℂ (J (star y)) (J b) = trc (y*b) := by
    rw [traceHilbertInclusion_inner,star_star]
    rfl
  rw [← eq]
  change J x ∈ T
  rw [← cl.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨a,ha,hd⟩ := hx ε he
  refine ⟨J a,?_,?_⟩
  · exact (eq a).trans (h a ha)
  · rw [dist_comm,dist_eq_norm,← map_sub]; exact hd

def CanCenter (S : Set A) (p : A) : Prop :=
  trc p ≠ 0 ∧ ∀ x ∈ S, ∀ c : ℂ, x - c • p ∈ S

theorem centered {S : Set A} {p x : A} (hp : CanCenter τ S p)
    (hx : x ∈ close τ S) (hz : trc x = 0) (y : A)
    (h : ∀ a ∈ S, trc a = 0 → trc (y*a) = 0) : trc (y*x) = 0 := by
  have a := test τ hx (y - (trc (y*p) / trc p) • (1 : A)) (by
    intro b hb
    have z := h _ (hp.2 b hb (trc b / trc p)) (by
      rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hp.1,sub_self])
    rw [mul_sub,mul_smul_comm,map_sub,map_smul,smul_eq_mul] at z
    rw [sub_mul,smul_mul_assoc,one_mul,map_sub,map_smul,smul_eq_mul]
    convert z using 1
    ring)
  rwa [sub_mul,smul_mul_assoc,one_mul,map_sub,map_smul,hz,smul_zero,sub_zero] at a

theorem extend {S : Bool → Set A} (hf : Free τ S) (hc : ∀ i, ∃ p, CanCenter τ (S i) p) :
    Free τ (fun i => close τ (S i)) := by
  intro i w hw
  suffices h : ∀ y, (∀ a, Alternating τ S i a → trc (y*a) = 0) → trc (y*w) = 0 by
    simpa using h 1 (fun a ha => by rw [one_mul]; exact hf ha)
  clear hf
  induction hw with
  | single i x hx z =>
    intro y hy
    exact centered τ (hc i).choose_spec hx z y (fun a ha az => hy a (.single i a ha az))
  | @cons i j w x hx z ne _ ih =>
    intro y hy
    rw [← mul_assoc]
    apply ih
    intro a ha
    rw [τ.tracial,← mul_assoc]
    apply centered τ (hc i).choose_spec hx z
    intro b hb bz
    rw [mul_assoc,τ.tracial a, mul_assoc]
    exact hy _ (.cons b hb bz ne ha)

end
end Microstates.MomentClosure
