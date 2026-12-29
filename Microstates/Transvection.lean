import Microstates.SurjectiveStep

/-! Precomposition by a triangular change of generators in (5.4). -/
namespace Microstates.Transvection
open StageModel StagePairs SemidirectProduct
noncomputable section
variable (n : ℕ)

abbrev old (j : Fin 3) := letter (subgroups n) (j,false)
abbrev kept (j : Fin 3) := letter (subgroups n) (j,true)
def fixedPart : Subgroup (G n) :=
  Subgroup.closure (Set.range (inr : A n →* G n) ∪ Set.range (kept n))

def admissible (w : Fin 3 → G n) : Prop :=
  ∀ j, w j ∈ fixedPart n ∧ ∀ d ∈ D (n+3) n, Commute (inr d) (w j)

variable (w : Fin 3 → G n) (hw : admissible n w)

def change : G n →* G n :=
  liftStage (subgroups n) inr
    (fun i => if i.2 then kept n i.1 else w i.1 * old n i.1) (by
      rintro ⟨j,_|_⟩ d hd
      · exact ((hw j).2 d hd).mul_right (relation _ _ hd)
      · exact relation _ _ hd)

theorem first (j : Fin 3) : change n w hw (old n j) = w j * old n j :=
  lift_letter _ _ _ _ (j,false)

theorem second (j : Fin 3) : change n w hw (kept n j) = kept n j :=
  lift_letter _ _ _ _ (j,true)

theorem base (g : A n) : change n w hw (inr g) = inr g :=
  lift_base _ _ _ _ _

theorem fixes {g : G n} (hg : g ∈ fixedPart n) : change n w hw g = g := by
  apply (show Set.EqOn (change n w hw) (MonoidHom.id _) (fixedPart n) from ?_) hg
  refine MonoidHom.eqOn_closure ?_
  rintro _ (⟨d,rfl⟩|⟨j,rfl⟩)
  · exact base n w hw d
  · exact second n w hw j

theorem undo (v : Fin 3 → G n) (hv : admissible n v) (h : ∀ j, v j * w j = 1) :
    (change n w hw).comp (change n v hv) = MonoidHom.id _ := by
  apply StageModel.unique
  · intro g
    rw [MonoidHom.comp_apply,base,base]; rfl
  rintro ⟨j,_|_⟩
  · change change n w hw (change n v hv (old n j)) = old n j
    rw [first,map_mul,fixes _ _ _ (hv j).1,first,← mul_assoc,h,one_mul]
  · exact (congrArg (change n w hw) (second n v hv j)).trans (second n w hw j)

theorem bijective : Function.Bijective (change n w hw) := by
  let v := fun j => (w j)⁻¹
  have hv : admissible n v := fun j =>
    ⟨(fixedPart n).inv_mem (hw j).1,fun d hd => ((hw j).2 d hd).inv_right⟩
  have left := undo n v hv w hw (fun j => mul_inv_cancel _)
  have right := undo n w hw v hv (fun j => inv_mul_cancel _)
  exact ⟨Function.LeftInverse.injective (g := change n v hv)
    (fun g => DFunLike.congr_fun left g),fun g => ⟨_,DFunLike.congr_fun right g⟩⟩

theorem both :
    Function.Surjective ((SurjectiveStep.step n).comp (change n w hw)) ∧
    Function.Injective ((InjectiveStep.step n).comp (change n w hw)) ∧
    ¬Function.Surjective ((InjectiveStep.step n).comp (change n w hw)) := by
  obtain ⟨hi,hs⟩ := bijective n w hw
  obtain ⟨he,hp⟩ := InjectiveStep.embedding n
  exact ⟨(SurjectiveStep.surjective n).comp hs,he.comp hi,fun h => hp fun y => by
    obtain ⟨x,hx⟩ := h y
    exact ⟨change n w hw x,hx⟩⟩

end
end Microstates.Transvection
