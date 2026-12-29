import Microstates.WordAAP
import Microstates.LocalWords
import Microstates.WordAssembly

namespace Microstates.JointAAP
open WordAAP LocalWords StageTests StageDensity ThreeSteps Filter CStarAbsorption NielsenShear
  Monoid.Coprod
open scoped Topology ComplexOrder
noncomputable section
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A) (N Q : StarSubalgebra ℂ A)
    (v : Joint G →* unitary A)

def restrict : G →* unitary A := v.comp inl

def replace (w : Fin 3 → G) : Joint G →* unitary A :=
  (restrict v).comp (Monoid.Coprod.lift (MonoidHom.id G) (FreeGroup.lift w))

omit [PartialOrder A] [StarOrderedRing A] in
theorem replace_fresh (w : Fin 3 → G) (j : Fin 3) :
    replace v w (fresh j) = restrict v (w j) := by
  rw [replace,MonoidHom.comp_apply,fresh,lift_apply_inr,FreeGroup.lift_apply_of]

theorem criterion (hu : denseIn τ (restrict v) N) (hv : denseIn τ v Set.univ)
    (mem : ∀ g, (restrict v g).val ∈ N)
    (θ : ℕ → A ≃⋆ₐ[ℂ] A) (w : ℕ → Fin 3 → G)
    (ht : ∀ n x, τ.positiveMap (θ n x) = τ.positiveMap x)
    (hq : ∀ n, Set.EqOn (θ n) id Q)
    (hk : ∀ n (k : K), θ n (restrict v (SemidirectProduct.inr k)).val =
      (restrict v (SemidirectProduct.inr k)).val)
    (hx : ∀ j, Tendsto (fun n => gap τ (θ n (restrict v (StageModel.letter family j)).val)
      (restrict v (StageModel.letter family j)).val) atTop (𝓝 0))
    (hy : ∀ j, Tendsto (fun n => gap τ (θ n (restrict v (w n j)).val)
      (v (fresh j)).val) atTop (𝓝 0)) :
    RelativeTracialAAP τ N Q := by
  have h : good τ (fun n => transport (θ n) (restrict v)) (restrict v) = ⊤ := by
    apply StageFinite.generated family _ _ hx
    intro k
    change Tendsto (fun n => gap τ (θ n (restrict v (SemidirectProduct.inr k)).val)
      (restrict v (SemidirectProduct.inr k)).val) atTop (𝓝 0)
    simp [gap,hk]
  refine relative τ N Q (restrict v) v θ ht hq hu hv h (fun n => replace v (w n))
    (fun n a => mem _) ?_
  let L := good τ (fun n => transport (θ n) (replace v (w n))) v
  have old : ∀ g : G, inl g ∈ L := by
    intro g
    have e : g ∈ good τ (fun n => transport (θ n) (restrict v)) (restrict v) := by simp [h]
    exact e
  have new : (⊤ : Subgroup (FreeGroup (Fin 3))) ≤ L.comap inr := by
    rw [← FreeGroup.closure_range_of,Subgroup.closure_le]
    rintro _ ⟨j,rfl⟩
    change Tendsto (fun n => gap τ (θ n (replace v (w n) (fresh j)).val)
      (v (fresh j)).val) atTop (𝓝 0)
    simp only [replace_fresh]
    exact hy j
  apply top_unique
  intro a _
  exact Monoid.Coprod.induction_on (C := fun g => g ∈ L) a old
    (fun b => new (Subgroup.mem_top b)) (fun _ _ => L.mul_mem)

end
end Microstates.JointAAP
