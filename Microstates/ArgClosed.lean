import Microstates.ArgLimit
import Microstates.CanonicalTrace
import Microstates.JointLogs

namespace Microstates.ArgClosed
open CStarAbsorption ArgOperator ArgLimit Filter NormedSpace
open scoped Topology
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => H →L[ℂ] H
local instance (V : VonNeumannAlgebra H) :
    IsClosed (V.toStarSubalgebra : Set (Op)) := vonNeumann_norm_isClosed V

local instance (V : VonNeumannAlgebra H) : StarOrderedRing V.toStarSubalgebra :=
  vonNeumannStarOrderedRing V

theorem natural {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (f : A →⋆ₐ[ℂ] B) (hf : Continuous f) (w : unitary A) (v : unitary B)
    (e : f w = (v : B)) {δ : ℝ} (hδ : 0 < δ) :
    f (cut w δ) = cut v δ := by
  have hn : IsStarNormal (f w) := by rw [e]; cfc_tac
  unfold cut
  rw [StarAlgHomClass.map_cfc f _ _ (cont w hδ) hf (by cfc_tac) hn,e]

theorem belongs (V : VonNeumannAlgebra H) (u : unitary (Op)) (hu : (u : Op) ∈ V)
    {δ : ℝ} (hδ : 0 < δ) : cut (A := Op) u δ ∈ V := by
  let C := V.toStarSubalgebra
  let w : unitary C := ⟨⟨u,hu⟩,Subtype.ext u.property.1,Subtype.ext u.property.2⟩
  have he := natural C.subtype continuous_subtype_val w u rfl hδ
  rw [← he]
  exact (cut w δ).property

def vector (x : H) : (Op) →ₗ[ℂ] ℂ where
  toFun T := inner ℂ x (T x)
  map_add' _ _ := inner_add_right _ _ _
  map_smul' _ _ := inner_smul_right _ _ _

theorem realize [Nontrivial H] (V W : VonNeumannAlgebra H) (u : unitary (Op))
    (hv : (u : Op) ∈ V) (hw : (u : Op) ∈ W)
    (hd : DenseRange (1 + (u : Op) : Op)) (x : H) (e : H ≃ₗᵢ[ℂ] H)
    (he : e x = x) (hu : e.conjStarAlgEquiv (u : Op) = star (u : Op)) :
    ∃ X : V.toStarSubalgebra, X.val ∈ W ∧ inner ℂ x (X.val x) = 0 ∧
      star X = -X ∧ (exp X).val = (u : Op) := by
  obtain ⟨X,hs,hx,h⟩ := exists_log u hd
  let T := fun n => cut (A := Op) u (radius n)
  have m (P : VonNeumannAlgebra H) (hp : (u : Op) ∈ P) : X ∈ P :=
    vonNeumann_strong_limit_mem P T X atTop (fun n => belongs P u hp (pos n)) h
  let a : V.toStarSubalgebra := ⟨X,m V hv⟩
  refine ⟨a,m W hw,?_,Subtype.ext hs,(JointLogs.exp_sub _ a).trans hx⟩
  have ht (b : Op) : vector x (e.conjStarAlgEquiv b) = vector x b := by
    change inner ℂ x (e (b (e.symm x))) = inner ℂ x (b x)
    rw [← he,LinearIsometryEquiv.symm_apply_apply,e.inner_map_map,he]
  have h0 (n : ℕ) : inner ℂ x (T n x) = 0 :=
    centered u (pos n) (vector x) e.conjStarAlgEquiv ht hu
  exact tendsto_nhds_unique (tendsto_const_nhds.inner (h x))
    (show Tendsto (fun n => inner ℂ x (T n x)) atTop (𝓝 0) by simp only [h0]; exact tendsto_const_nhds)

end
end Microstates.ArgClosed
