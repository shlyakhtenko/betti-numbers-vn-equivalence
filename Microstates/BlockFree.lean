import Microstates.BlockSpan

namespace Microstates.BlockFree
open CStarAbsorption JointCornerWord FreeConjugation BlockSpan
open scoped ComplexOrder
noncomputable section
variable {A I J : Type} [CStarAlgebra A] [PartialOrder A]
    (τ : FaithfulTracialState A) (D : Option I → StarSubalgebra ℂ A)
local notation "t" => τ.positiveMap

def heads (s : Set (Option I)) :=
  Submodule.span ℂ {x : A | ∃ i ∈ s, Reduced τ.positiveMap.toLinearMap D i x}

variable {s r : Set (Option I)}

theorem reduce {i x} (h : Word τ (fun j => D j) s i x) :
    Reduced τ.positiveMap.toLinearMap D i x := by
  induction h with
  | single _ ha ta => exact .single ha ta
  | cons _ ha ta ne _ ih => exact .cons ha ta ne ih

theorem append (hd : Disjoint s r) {i j x y} (h : Word τ (fun k => D k) s i x)
    (hj : j ∈ r) (hy : Reduced τ.positiveMap.toLinearMap D j y) :
    Reduced τ.positiveMap.toLinearMap D i (x*y) := by
  induction h with
  | @single i x hi ha ta =>
    exact .cons ha ta (fun e => Set.disjoint_left.mp hd hi (e.symm ▸ hj)) hy
  | cons _ ha ta ne _ ih => rw [mul_assoc]; exact .cons ha ta ne ih

theorem center (hf : Free τ.positiveMap.toLinearMap D)
    (P : Submodule ℂ A) (h : ∀ i x, Word τ (fun k => D k) s i x → x ∈ P)
    {x} (hx : x ∈ blockAlg D s) (tx : t x = 0) : x ∈ P := by
  suffices x - t x • (1:A) ∈ P by simpa [tx] using this
  have e := normal τ D s hx
  unfold BlockSpan.span at e
  clear hx tx
  induction e using Submodule.span_induction with
  | zero => simp
  | mem z hz =>
    rcases hz with rfl|⟨i,hi⟩
    · simp [τ.normalized]
    have ht : t z = 0 := hf (reduce τ D hi)
    simpa [ht] using h i z hi
  | add a b _ _ ha hb =>
    rw [map_add,add_smul,add_sub_add_comm]
    exact P.add_mem ha hb
  | smul c a _ ha =>
    rw [map_smul,smul_eq_mul,← smul_smul,← smul_sub]
    exact P.smul_mem c ha

theorem free (hf : Free τ.positiveMap.toLinearMap D)
    (b : Option J → Set (Option I)) (hd : Pairwise (fun i j => Disjoint (b i) (b j))) :
    Free τ.positiveMap.toLinearMap (fun i => blockAlg D (b i)) := by
  intro i x hx
  suffices x ∈ heads τ D (b i) by
    have le : heads τ D (b i) ≤ LinearMap.ker τ.positiveMap.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro z ⟨_,_,hz⟩
      exact hf hz
    exact le this
  induction hx with
  | @single i x hx tx =>
    apply center τ D hf _ _ hx tx
    exact fun k z hz => Submodule.subset_span ⟨k,first hz,reduce τ D hz⟩
  | @cons i j x y hx tx ne prev ih =>
    let P := (heads τ D (b i)).comap (LinearMap.mulRight ℂ y)
    change x ∈ P
    refine center τ D hf P ?_ hx tx
    intro k z hz
    change z*y ∈ heads τ D (b i)
    clear prev P
    unfold heads at ih
    induction ih using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ ha hb => rw [mul_add]; exact add_mem ha hb
    | smul c _ _ ha => rw [mul_smul_comm]; exact (heads τ D (b i)).smul_mem c ha
    | mem w hw =>
      obtain ⟨l,hl,hw⟩ := hw
      exact Submodule.subset_span ⟨k,first hz,append τ D (hd ne) hz hl hw⟩

end
end Microstates.BlockFree
