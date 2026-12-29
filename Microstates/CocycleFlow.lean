import Microstates.WordMovement
import Microstates.CoreDerivation

namespace Microstates.CocycleFlow
open CStarAbsorption FreeConjugation CocycleDerivative RealCocycle Complementation
  NormedSpace FreeComplements
open scoped ComplexOrder
noncomputable section
variable {G A : Type*} [Group G] [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A) (S : StarSubalgebra ℂ A)
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)

def restrictTrace : S →ₗ[ℂ] ℂ :=
  τ.positiveMap.toLinearMap.comp S.subtype.toAlgHom.toLinearMap

omit [StarOrderedRing A] in
theorem restrictFree (B : Option Unit → StarSubalgebra ℂ A)
    (hf : Free τ.positiveMap.toLinearMap B) :
    Free (restrictTrace τ S) (fun i => (B i).comap S.subtype) := by
  intro i x hx
  suffices Reduced τ.positiveMap.toLinearMap B i (x : A) from hf this
  induction hx with
  | single h t => exact .single h t
  | cons h t ne _ ih => exact .cons h t ne ih

def ambient (u : G →* S) : G →* A := S.subtype.toAlgHom.toMonoidHom.comp u

theorem flow (u : G →* S) (hu : ∀ g, star (u g) = u g⁻¹)
    (B : Option Unit → StarSubalgebra ℂ A) (hf : Free τ.positiveMap.toLinearMap B)
    (hm : ∀ g, (u g : A) ∈ B none) (hg : ∀ g, g ≠ 1 → τ.positiveMap (u g : A) = 0)
    (hS : DenseRange S.subtype) (hfg : ∃ t : Set S, t.Finite ∧ Algebra.adjoin ℂ t = ⊤)
    (s : S) (hs : (s : A) ∈ B (some ())) (ts : τ.positiveMap (s : A) = 0)
    (sk : star s = -s) (V : StarSubalgebra ℂ S)
    (hv : ∀ x ∈ V, (x : A) ∈ B (some ())) (vs : s ∈ V)
    (gen : Algebra.adjoin ℂ (Set.range u ∪ (V : Set S)) = ⊤)
    {c : G → GroupHilbert G} (hc : IsRegularCocycle c) (fin : ∀ g, finite (c g))
    (real : ∀ g k, (c g k).im = 0) :
    ∃ θ : A ≃⋆ₐ[ℂ] A, (∀ a, τ.positiveMap (θ a) = τ.positiveMap a) ∧
      (∀ x : S, x ∈ V → θ x = x) ∧ (∀ g, c g = 0 → θ (u g) = u g) ∧
      (∀ g, ‖J (θ (u g) - u g)‖ ≤ ‖J s‖ * ‖c g‖) ∧
      ∀ g, ‖J (θ (u g) - exp (s : A) * u g)‖ ≤ ‖J s‖ * ‖c g - groupDelta 1‖ := by
  obtain ⟨d,hd,hτ,du,dv,hstar⟩ := CoreDerivation.construct u s hc fin V.toSubalgebra
    (restrictTrace τ S) _ (restrictFree τ S B hf) τ.normalized
    (fun x y => τ.tracial x y) hm hg hs ts hv gen
    (fun x h => Subtype.ext (τ.faithful x h)) hu sk real (fun x h => by
      change star x ∈ V
      change x ∈ V at h
      exact star_mem h)
  obtain ⟨θ,t,fix,hk,m,e⟩ := WordMovement.move τ (ambient S u) (fun g => congrArg Subtype.val (hu g))
    B hf hm hg S hS hfg s hs ts (congrArg Subtype.val sk) (fun g => (u g).property)
    c fin d hd hstar hτ (dv s vs) (by
    intro g
    change S.subtype (d (u g)) = _
    rw [du,D,D,expansion _ _ (fin g),expansion _ _ (fin g)]
    rw [map_mul,map_sum]
    simp only [map_smul,map_mul]
    rfl)
  exact ⟨θ,t,fun x hx => fix x (dv x hx),hk,m,e⟩

end
end Microstates.CocycleFlow
