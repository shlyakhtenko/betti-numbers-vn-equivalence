import Microstates.LimitModels
import Microstates.Passage
import Microstates.RestrictionRank

namespace Microstates.StageImage
open StageModel StagePairs SemidirectProduct StageChain LimitModels Passage
  MatrixTrace FiniteRestriction Filter
open scoped Classical
noncomputable section
variable (r : ∀ n, Step n) (hr : ∀ n, agrees n (r n))

def base (n : ℕ) : A n →* Limit r := (stage (maps r) n).comp inr

include hr in
theorem injective (n : ℕ) : Function.Injective (base r n) := by
  intro a b h
  obtain ⟨k,hk,_,e⟩ := Quotient.exact h
  change n ≤ k at hk
  change maps r n k hk (inr a) = maps r n k hk (inr b) at e
  suffices ∀ m (hm : n ≤ m), ∃ f : A n → A m, Function.Injective f ∧
      ∀ g, maps r n m hm (inr g) = inr (f g) by
    obtain ⟨f,hf,hg⟩ := this k hk
    rw [hg,hg] at e
    exact hf (inr_injective e)
  intro m hm
  induction hm with
  | refl => exact ⟨id,Function.injective_id,fun g => DirectedSystem.map_self' (maps r) _⟩
  | @step m hm ih =>
    obtain ⟨f,hf,hg⟩ := ih
    refine ⟨StageInclusion.iota m ∘ f,(StageInclusion.iota_injective m).comp hf,?_⟩
    intro g
    have he := DirectedSystem.map_map' (maps r) hm (Nat.le_succ m) (inr g)
    rw [successor,hg,hr] at he
    exact he.symm

def index : Fin 6 ≃ Fin 3 × Bool := Fintype.equivOfCardEq (by simp)
def six (n : ℕ) (i : Fin 6) := stage (maps r) n (letter (subgroups n) (index i))
def flips (n : ℕ) := (base r n).comp (D (n+3) n).subtype

theorem commute (n : ℕ) (d : (flips r n).range) (i : Fin 6) :
    Commute (d.val) (six r n i) := by
  obtain ⟨_,k,rfl⟩ := d
  have hk : k.val ∈ subgroups n (index i) := by
    unfold subgroups
    split
    · exact StageInclusion.nested (Nat.le_succ n) (by omega) k.property
    · exact k.property
  exact (relation (subgroups n) (index i) hk).map (stage (maps r) n)

theorem generate (n : ℕ) : (stage (maps r) n).range ≤
    Subgroup.closure (((base r n).range : Set (Limit r)) ∪ Set.range (six r n)) := by
  let S := Subgroup.closure (((base r n).range : Set (Limit r)) ∪ Set.range (six r n))
  have eq : S.comap (stage (maps r) n) = ⊤ := by
    apply StageFinite.generated
    · intro g
      exact Subgroup.subset_closure (Or.inl ⟨g,rfl⟩)
    · intro j
      obtain ⟨i,rfl⟩ := index.surjective j
      exact Subgroup.subset_closure (Or.inr ⟨i,rfl⟩)
  rintro _ ⟨x,rfl⟩
  change x ∈ S.comap (stage (maps r) n)
  rw [eq]
  exact Subgroup.mem_top _

include hr in
theorem bound {F : Type} [Fintype F] (y : F → Limit r) (n : ℕ)
    (hy : ∀ i, y i ∈ (stage (maps r) n).range) :
    tr (space y).topologicalClosure.starProjection ≤ 1 + 6 * ((2 : ℝ)^n)⁻¹ := by
  have hi : Function.Injective (flips r n) := (injective r hr n).comp Subtype.val_injective
  let e := MonoidHom.ofInjective hi
  letI : Finite (flips r n).range := Finite.of_equiv _ e.toEquiv
  letI : Fintype (flips r n).range := Fintype.ofFinite _
  letI : Fintype (base r n).range := (Set.finite_range (base r n)).fintype
  refine RestrictionRank.estimate (flips r n).range n ?_ (base r n).range (six r n)
    ?_ (commute r n) y (fun i => generate r n (hy i))
  · rw [← Nat.card_eq_fintype_card,← Nat.card_congr e.toEquiv]
    exact StagePairs.order (by omega)
  · rintro _ ⟨k,rfl⟩
    exact ⟨k.val,rfl⟩

end
end Microstates.StageImage
