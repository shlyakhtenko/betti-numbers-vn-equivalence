import Microstates.FieldLaw

namespace Microstates.FieldClosure
open CStarAbsorption FreeConjugation WickChain WickExpansion Filter Topology FieldSeries
open scoped ComplexOrder InnerProductSpace
noncomputable section
variable {I A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A) {D : Option I → StarSubalgebra ℂ A} {S : I → A}
    (hf : Free τ.positiveMap.toLinearMap D) (hs : ∀ j, S j ∈ D (some j))
    (hw : ∀ j, Standard τ.positiveMap.toLinearMap (S j)) (ha : ∀ j, IsSelfAdjoint (S j))

def graph (D : Option I → StarSubalgebra ℂ A) (S : I → A) (j : I) : Submodule ℂ (A × A) where
  carrier := {p | Pair τ.positiveMap.toLinearMap D j (S j) p.1 p.2}
  zero_mem' := by simpa using (Pair.smul (τ := τ.positiveMap.toLinearMap)
    (D := D) (j := j) (s := S j) 0 .vac)
  add_mem' := fun h k => Pair.add h k
  smul_mem' := fun c _ h => Pair.smul c h

def P (D : Option I → StarSubalgebra ℂ A) (S : I → A) (j : I) :=
  (graph τ D S j).topologicalClosure

variable {j : I} {x y : A}
local notation "t" => (τ.positiveMap)

omit [StarOrderedRing A] in
theorem vac (D : Option I → StarSubalgebra ℂ A) (S : I → A) (j : I) :
    (1,0) ∈ P τ D S j := (graph τ D S j).le_topologicalClosure Pair.vac

omit [StarOrderedRing A] in
theorem base (h : (x,y) ∈ P τ D S j) {b : A} (hb : b ∈ D none) :
    (b*x,b*y) ∈ P τ D S j := by
  let f : A × A → A × A := fun p => (b*p.1,b*p.2)
  have sub : (graph τ D S j : Set (A × A)) ⊆ f ⁻¹' (P τ D S j : Set (A × A)) :=
    fun p hp => (graph τ D S j).le_topologicalClosure
      (other τ.normalized (by simp) hb (show Pair _ _ j (S j) p.1 p.2 from hp))
  exact closure_minimal sub ((graph τ D S j).isClosed_topologicalClosure.preimage
    (show Continuous f by unfold f; fun_prop)) h

include hf hs hw in
theorem trace (h : (x,y) ∈ P τ D S j) : t (S j * x) = t y := by
  have sub : (graph τ D S j : Set (A × A)) ⊆ {p | t (S j * p.1) = t p.2} :=
    fun p hp => WickExpansion.trace hf (hs j) (hw j) hp
  exact closure_minimal sub (isClosed_eq
    ((map_continuous τ.positiveMap).comp (continuous_const.mul continuous_fst))
    ((map_continuous τ.positiveMap).comp continuous_snd)) h

include hf hs hw ha in
theorem field (h : (x,y) ∈ P τ D S j) (a : Space I) :
    (FieldSeries.map τ hf hs hw ha a * x,
     FieldSeries.map τ hf hs hw ha a * y + (a j : ℂ) • t x • (1 : A)) ∈ P τ D S j := by
  let z := FieldSeries.map τ hf hs hw ha a
  let f : A × A → A × A := fun p => (z*p.1,z*p.2 + (a j : ℂ) • t p.1 • (1 : A))
  have sub : (graph τ D S j : Set (A × A)) ⊆ f ⁻¹' (P τ D S j : Set (A × A)) := by
    intro p hp
    have hl : Tendsto (fun s : Finset I => FieldBound.sum s a S) atTop (𝓝 z) :=
      FieldSeries.hasSum τ hf hs hw ha a
    refine (graph τ D S j).isClosed_topologicalClosure.mem_of_tendsto
      ((hl.mul_const p.1).prodMk_nhds ((hl.mul_const p.2).add_const
        ((a j : ℂ) • t p.1 • (1 : A)))) ?_
    classical
    filter_upwards [eventually_ge_atTop ({j} : Finset I)] with s hj
    apply (graph τ D S j).le_topologicalClosure
    have e := FieldWick.step τ.normalized hf hs hw s (fun i => (a i : ℂ))
      (hj (Finset.mem_singleton_self j)) (show Pair _ _ j (S j) p.1 p.2 from hp)
    simpa only [FieldWick.field,Complex.coe_smul] using e
  have hc : Continuous f := by
    have ht := map_continuous τ.positiveMap
    unfold f
    fun_prop
  exact closure_minimal sub ((graph τ D S j).isClosed_topologicalClosure.preimage hc) h

end
end Microstates.FieldClosure
