import Microstates.ChaosParseval

namespace Microstates.ChaosShift
open ChaosWord ChaosInterval
noncomputable section
variable {A I : Type*} [CStarAlgebra A] {S : ℝ → I → A}
    {D : StarSubalgebra ℂ A} (R : ℝ → I → D)
    (e : ∀ a i, (R a i).val = S a i)
    (α : D ≃⋆ₐ[ℂ] D) (f : I → I)
    (h : ∀ a ≥ 0, ∀ i, α (R a i) = R a (f i))
    {t : ℝ} {n : ℕ} {x : A}

include e h

theorem word (hx : Word S t n x) :
    ∃ y : D, y.val = x ∧ Word S t n (α y).val := by
  induction hx with
  | scalar t =>
    refine ⟨1,rfl,?_⟩
    rw [map_one]
    exact Word.scalar t
  | @node a b t n m x y i ha hab hbt hx hy ix iy =>
    obtain ⟨u,rfl,hu⟩ := ix
    obtain ⟨v,rfl,hv⟩ := iy
    refine ⟨u * (R b i - R a i) * v,?_,?_⟩
    · change u.val * ((R b i).val - (R a i).val) * v.val = _
      rw [e,e]; rfl
    rw [map_mul,map_mul,map_sub,h b (ha.trans hab),h a ha]
    change Word S t _ ((α u).val * ((R b (f i)).val - (R a (f i)).val) * (α v).val)
    rw [e,e]
    exact Word.node (f i) ha hab hbt hu hv

theorem lift (hx : x ∈ layer S t n) :
    ∃ y : D, y.val = x ∧ (α y).val ∈ layer S t n := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y,hy,hw⟩ := word R e α f h hx
    exact ⟨y,hy,Submodule.subset_span hw⟩
  | zero => exact ⟨0,rfl,by rw [map_zero]; exact zero_mem _⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨u,rfl,hu⟩ := hx
    obtain ⟨v,rfl,hv⟩ := hy
    exact ⟨u+v,rfl,by rw [map_add]; exact add_mem hu hv⟩
  | smul z _ _ hx =>
    obtain ⟨u,rfl,hu⟩ := hx
    exact ⟨z • u,rfl,by rw [map_smul]; exact Submodule.smul_mem _ _ hu⟩

end
end Microstates.ChaosShift
