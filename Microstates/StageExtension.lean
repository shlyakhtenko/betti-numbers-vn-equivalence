import Microstates.StageModel
import Microstates.CrossedCocycle
import FreeComplements.Group.RegularCocycle

namespace Microstates.StageExtension
open StageModel SemidirectProduct Complementation FreeComplements CStarAbsorption
noncomputable section
variable {K I : Type*} [Group K] (D : I → Subgroup K)

def regular (G : Type*) [Group G] : G →* AddAut (GroupHilbert G) where
  toFun g := (leftRegular g).toLinearEquiv.toAddEquiv
  map_one' := by apply DFunLike.ext; intro x; exact leftRegular_one x
  map_mul' g h := by
    apply DFunLike.ext
    intro x
    exact leftRegular_mul g h x

variable (v : I → GroupHilbert (Stage D))
    (hv : ∀ i, ∀ d ∈ D i, leftRegular (inr d : Stage D) (v i) = v i)

include hv in
theorem descends (i : I) (a b : K) (he : (a : K ⧸ D i) = ↑b) :
    leftRegular (inr a : Stage D) (v i) = leftRegular (inr b : Stage D) (v i) := by
  have e := congrArg (leftRegular (inr a : Stage D)) (hv i _ (QuotientGroup.eq.mp he))
  rw [← leftRegular_mul,← map_mul,mul_inv_cancel_left] at e
  exact e.symm

def onLabel (p : Labels D) : GroupHilbert (Stage D) :=
  Quotient.lift (fun a : K => leftRegular (inr a : Stage D) (v p.1))
    (fun a b e => descends D v hv p.1 a b (Quotient.sound e)) p.2

include hv in
theorem extend :
    ∃ c : Stage D → GroupHilbert (Stage D), IsRegularCocycle c ∧
      (∀ k, c (inr k) = 0) ∧ (∀ i, c (letter D i) = v i) := by
  let ρ := regular (Stage D)
  have h (k : K) (p : Labels D) :
      freeCocycle (ρ.comp inl) (onLabel D v hv) (action D k (FreeGroup.of p)) =
        ρ (inr k) (onLabel D v hv p) := by
    obtain ⟨i,z⟩ := p
    induction z using QuotientGroup.induction_on with
    | _ a =>
      rw [on_basis,freeCocycle_of]
      change leftRegular (inr (k*a) : Stage D) (v i) =
        leftRegular (inr k : Stage D) (leftRegular (inr a : Stage D) (v i))
      rw [map_mul,leftRegular_mul]
  obtain ⟨hc,hk,hi⟩ := CrossedCocycle.extension (action D) ρ (onLabel D v hv) h
  refine ⟨_,hc,hk,fun i => ?_⟩
  rw [letter,hi]
  change leftRegular (inr (1:K) : Stage D) (v i) = _
  rw [map_one,leftRegular_one]

end
end Microstates.StageExtension
