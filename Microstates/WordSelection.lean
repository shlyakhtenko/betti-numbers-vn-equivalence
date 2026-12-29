import Microstates.WordCapture

namespace Microstates.WordSelection
open LocalWords WordCapture StageModel FreeComplements Complementation Filter
open scoped Topology
noncomputable section
local notation "W" => GroupHilbert G

def small (c : G → W) (ε : ℝ) : Prop := ∀ i, ‖c (letter family i)‖ < ε

def controlled : Subgroup G where
  carrier := {g | ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ c, Good c → small c δ → ‖c g‖ < ε}
  one_mem' := by
    intro ε he
    exact ⟨1,one_pos,fun c h _ => by rwa [regularCocycle_one h.cocycle,norm_zero]⟩
  inv_mem' := by
    intro g hg ε he
    obtain ⟨δ,hδ,h⟩ := hg ε he
    exact ⟨δ,hδ,fun c hc hs => by
      rw [regularCocycle_inv hc.cocycle,norm_neg,LinearIsometryEquiv.norm_map]
      exact h c hc hs⟩
  mul_mem' := by
    intro g k hg hk ε he
    obtain ⟨u,hu,h⟩ := hg _ (half_pos he)
    obtain ⟨v,hv,l⟩ := hk _ (half_pos he)
    refine ⟨min u v,lt_min hu hv,fun c hc hs => ?_⟩
    rw [hc.cocycle]
    apply (norm_add_le _ _).trans_lt
    rw [LinearIsometryEquiv.norm_map]
    exact (add_lt_add (h c hc (fun i => (hs i).trans_le (min_le_left _ _)))
      (l c hc (fun i => (hs i).trans_le (min_le_right _ _)))).trans_eq (add_halves ε)

theorem control (g : G) (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c, Good c → small c δ → ‖c g‖ < ε := by
  have top : controlled = ⊤ := by
    apply StageFinite.generated family
    · intro k t ht
      exact ⟨1,one_pos,fun c hc _ => by rwa [hc.base,norm_zero]⟩
    · intro i t ht
      exact ⟨t,ht,fun _ _ hs => hs i⟩
  exact (show g ∈ controlled from top.symm ▸ Subgroup.mem_top g) ε he

theorem three
    (supply : ∀ ε : ℝ, 0 < ε → ∃ w c, Good c ∧ small c ε ∧ ‖c w - groupDelta 1‖ < ε)
    (ε : ℝ) (he : 0 < ε) :
    ∃ (w : Fin 3 → G) (c : Fin 3 → G → W), (∀ i, Good (c i)) ∧
      (∀ i, small (c i) ε) ∧ (∀ i, ‖c i (w i) - groupDelta 1‖ < ε) ∧
      ∀ i j, j < i → ‖c i (w j)‖ < ε := by
  obtain ⟨w₀,c₀,h₀,s₀,e₀⟩ := supply ε he
  obtain ⟨δ,hδ,k₀⟩ := control w₀ ε he
  obtain ⟨w₁,c₁,h₁,s₁,e₁⟩ := supply _ (lt_min he hδ)
  obtain ⟨η,hη,k₁⟩ := control w₁ ε he
  obtain ⟨w₂,c₂,h₂,s₂,e₂⟩ := supply _ (lt_min (lt_min he hδ) hη)
  have d : small c₂ (min ε δ) := fun i => (s₂ i).trans_le (min_le_left _ _)
  refine ⟨![w₀,w₁,w₂],![c₀,c₁,c₂],?_,?_,?_,?_⟩
  · intro i; fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
  · intro i; fin_cases i
    · exact s₀
    · exact fun j => (s₁ j).trans_le (min_le_left _ _)
    · exact fun j => (d j).trans_le (min_le_left _ _)
  · intro i; fin_cases i
    · exact e₀
    · exact e₁.trans_le (min_le_left _ _)
    · exact e₂.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [Fin.lt_def] at hij
    · exact k₀ c₁ h₁ (fun j => (s₁ j).trans_le (min_le_right _ _))
    · exact k₀ c₂ h₂ (fun j => (d j).trans_le (min_le_right _ _))
    · exact k₁ c₂ h₂ (fun j => (s₂ j).trans_le (min_le_right _ _))

end
end Microstates.WordSelection
