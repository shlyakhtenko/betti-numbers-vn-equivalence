import CStarAbsorption.FreeCocycle

/-! Extension of equivariant data on a free basis across a semidirect product. -/
namespace Microstates.CrossedCocycle
open CStarAbsorption SemidirectProduct
noncomputable section
variable {K I V : Type*} [Group K] [AddCommGroup V]
  (α : K →* MulAut (FreeGroup I))
  (ρ : (FreeGroup I ⋊[α] K) →* AddAut V) (v : I → V)

def value (g : FreeGroup I ⋊[α] K) := freeCocycle (ρ.comp inl) v g.left

theorem equivariant (k : K)
    (h : ∀ i, freeCocycle (ρ.comp inl) v (α k (FreeGroup.of i)) = ρ (inr k) (v i))
    (g : FreeGroup I) :
    freeCocycle (ρ.comp inl) v (α k g) = ρ (inr k) (freeCocycle (ρ.comp inl) v g) := by
  let σ := (ρ.comp inl).comp (α k).toMonoidHom
  have eq := freeCocycle_unique σ (fun i => ρ (inr k) (v i))
    (fun x => freeCocycle (ρ.comp inl) v (α k x))
    (by simp [freeCocycle_one]) (fun a b => by dsimp only; rw [map_mul,freeCocycle_mul]; rfl) h
  rw [congrFun eq g]
  symm
  apply freeCocycle_map (ρ.comp inl) σ (ρ (inr k)).toAddMonoidHom
  intro a x
  change ρ (inr k) (ρ (inl a) x) = ρ (inl (α k a)) (ρ (inr k) x)
  have e : (inl (α k a) : FreeGroup I ⋊[α] K) * inr k = inr k * inl a := by
    rw [inl_aut, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
  change (ρ (inr k) * ρ (inl a)) x = (ρ (inl (α k a)) * ρ (inr k)) x
  rw [← map_mul, ← map_mul,e]

theorem extension (h : ∀ k i, freeCocycle (ρ.comp inl) v (α k (FreeGroup.of i)) =
    ρ (inr k) (v i)) :
    (∀ g g', value α ρ v (g*g') = value α ρ v g + ρ g (value α ρ v g')) ∧
    (∀ k, value α ρ v (inr k) = 0) ∧
    (∀ i, value α ρ v (inl (FreeGroup.of i)) = v i) := by
  refine ⟨?_,fun k => freeCocycle_one _ _,fun i => freeCocycle_of _ _ _⟩
  intro g g'
  simp only [value,mul_left,freeCocycle_mul,equivariant α ρ v g.right (h g.right)]
  have e : ρ (inl g.left) * ρ (inr g.right) = ρ g := by
    rw [← map_mul, inl_left_mul_inr_right]
  exact congrArg (fun u : AddAut V => freeCocycle (ρ.comp inl) v g.left +
    u (freeCocycle (ρ.comp inl) v g'.left)) e

end
end Microstates.CrossedCocycle
