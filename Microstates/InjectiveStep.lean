import Microstates.CosetEmbedding
import Microstates.StageBridge

namespace Microstates.InjectiveStep
open StageModel StagePairs StageBridge StageInclusion SemidirectProduct
noncomputable section

variable {K I : Type*} [Group K] (D E : I → Subgroup K)
    (p : I → I) (hp : ∀ i, D i = E (p i))

def relabel : Stage D →* Stage E :=
  liftStage D inr (fun i => letter E (p i)) (by
    intro i g hg
    apply relation
    rwa [hp] at hg)

theorem relabel_base (g : K) : relabel D E p hp (inr g) = inr g :=
  lift_base _ _ _ _ _

theorem relabel_letter (i : I) : relabel D E p hp (letter D i) = letter E (p i) :=
  lift_letter _ _ _ _ _

theorem relabel_bijective (hi : Function.Involutive p) :
    Function.Bijective (relabel D E p hp) := by
  have hr (i : I) : E i = D (p i) := by rw [hp,hi]
  have e : (relabel E D p hr).comp (relabel D E p hp) = MonoidHom.id _ := by
    apply StageModel.unique
    · intro g; rw [MonoidHom.comp_apply,relabel_base,relabel_base]; rfl
    · intro i; rw [MonoidHom.comp_apply,relabel_letter,relabel_letter,hi]; rfl
  have e' : (relabel D E p hp).comp (relabel E D p hr) = MonoidHom.id _ := by
    apply StageModel.unique
    · intro g; rw [MonoidHom.comp_apply,relabel_base,relabel_base]; rfl
    · intro i; rw [MonoidHom.comp_apply,relabel_letter,relabel_letter,hi]; rfl
  exact ⟨Function.LeftInverse.injective (g := relabel E D p hr) (fun g => DFunLike.congr_fun e g),
    fun g => ⟨_,DFunLike.congr_fun e' g⟩⟩

abbrev J := Fin 3 × Bool
def flip (i : J) : J := (i.1,!i.2)
theorem twice : Function.Involutive flip := by
  rintro ⟨j,b⟩
  simp [flip]

variable (n : ℕ)
def next (i : J) := subgroups (n+1) (flip i)
def twist (i : J) : A (n+1) := if i.2 then 1 else bridge n

theorem match_cosets (i : J) (g : A n) :
    g ∈ subgroups n i ↔ (twist n i)⁻¹ * iota n g * twist n i ∈ next n i := by
  rcases i with ⟨j,_|_⟩
  · exact intersection n g
  · simpa [subgroups,next,flip,twist] using reflected n (n+1) (by omega) g

def raw := CosetEmbedding.hom (subgroups n) (next n) (iota n) (twist n) (match_cosets n)
def changeLabels := relabel (next n) (subgroups (n+1)) flip (fun _ => rfl)
def step : G n →* G (n+1) := (changeLabels n).comp (raw n)

theorem embedding : Function.Injective (step n) ∧ ¬Function.Surjective (step n) := by
  have h : Function.Bijective (changeLabels n) :=
    relabel_bijective _ _ _ _ twice
  have hi : Function.Injective (raw n) :=
    CosetEmbedding.injective _ _ _ _ _ (iota_injective n)
  refine ⟨h.1.comp hi,fun hs => CosetEmbedding.proper _ _ _ _ (match_cosets n) (proper n) ?_⟩
  intro y
  obtain ⟨x,hx⟩ := hs (changeLabels n y)
  exact ⟨x,h.1 hx⟩

theorem base (g : A n) : step n (inr g) = inr (iota n g) := by
  rw [step,MonoidHom.comp_apply,raw,CosetEmbedding.hom,SemidirectProduct.map_inr,
    changeLabels,relabel_base]

theorem generators (i : J) :
    step n (letter (subgroups n) i) =
      inr (twist n i) * letter (subgroups (n+1)) (flip i) * (inr (twist n i))⁻¹ := by
  rw [step,MonoidHom.comp_apply,raw,CosetEmbedding.generator,map_mul,map_mul,map_inv,
    changeLabels,relabel_base,relabel_letter]

end
end Microstates.InjectiveStep
