import Microstates.CoarseIsometry

/-! The action of a polynomial tensor on a row. On the right factor
multiplication appends letters, as required by the opposite algebra. -/
namespace Microstates.CoarseAction
open CoarseGram CoarseIsometry GramEquivalence TracialAction RightAction RowOrbit
open MicrostateProfile
open scoped ComplexOrder
noncomputable section
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {φ : A →ₚ[ℂ] ℂ} {n m : ℕ} {X : Fin n → A} {S : Fin m → A}

def basic (φ : A →ₚ[ℂ] ℂ) (X : Fin n → A) (p : Index n m) : coarse φ X m :=
  ⟨tensor φ X p,gen _ p⟩

def shift (a b : List (Fin n)) (p : Index n m) : Index n m :=
  (p.1,a ++ p.2.1,p.2.2 ++ b)

def acts (a b : List (Fin n)) (T : coarse φ X m →L[ℂ] coarse φ X m) :=
  ∀ p, T (basic φ X p) = basic φ X (shift a b p)

theorem dense (φ : A →ₚ[ℂ] ℂ) (X : Fin n → A) (m : ℕ) :
    closedSpan (basic φ X (m := m)) = ⊤ := by
  let Z := coarse φ X m
  let W := closedSpan (basic φ X (m := m))
  have sub : Z ≤ W.map Z.subtype := by
    apply Submodule.topologicalClosure_minimal
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨p,rfl⟩
      exact ⟨basic φ X p,gen _ p,rfl⟩
    · exact Z.subtypeₗᵢ.isometry.isClosedEmbedding.isClosedMap _
        (Submodule.isClosed_topologicalClosure _)
  apply top_unique
  intro x _
  obtain ⟨y,hy,he⟩ := sub x.property
  exact (show y = x from Subtype.ext he) ▸ hy

theorem unique {a b : List (Fin n)} {T U : coarse φ X m →L[ℂ] coarse φ X m}
    (h : acts a b T) (k : acts a b U) : T = U := by
  have hle : closedSpan (basic φ X (m := m)) ≤ (T - U).ker := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (ContinuousLinearMap.isClosed_ker _)
    rintro _ ⟨p,rfl⟩
    exact sub_eq_zero.mpr ((h p).trans (k p).symm)
  rw [dense] at hle
  exact ContinuousLinearMap.ext fun x => sub_eq_zero.mp (hle (Submodule.mem_top : x ∈ ⊤))

def realize (e : coarse φ X m ≃ₗᵢ[ℂ] firstSpace φ X S) :=
  (firstSpace φ X S).subtypeₗᵢ.comp e.toLinearIsometry

variable (ht : ∀ a b, φ (a*b) = φ (b*a))
  (e : coarse φ X m ≃ₗᵢ[ℂ] firstSpace φ X S)
  (he : ∀ p, (e (basic φ X p) : φ.GNS) = noise φ X S p)

def mult (φ : A →ₚ[ℂ] ℂ) (ht : ∀ a b, φ (a*b) = φ (b*a)) (X : Fin n → A)
    (a b : List (Fin n)) := (op φ ht (word X b)).comp (φ.gnsStarAlgHom (word X a))

theorem on_noise (a b : List (Fin n)) (p : Index n m) :
    mult φ ht X a b (noise φ X S p) = noise φ X S (shift a b p) := by
  simp only [mult,noise,shift,ContinuousLinearMap.comp_apply,left,op_embed]
  simp [word,mul_assoc]

theorem preserves (a b : List (Fin n)) :
    ∀ v ∈ firstSpace φ X S, mult φ ht X a b v ∈ firstSpace φ X S := by
  have h : firstSpace φ X S ≤ (firstSpace φ X S).comap (mult φ ht X a b).toLinearMap := by
    apply Submodule.topologicalClosure_minimal
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨p,rfl⟩
      exact show mult φ ht X a b (noise φ X S p) ∈ firstSpace φ X S by
        rw [on_noise]; exact gen _ _
    · exact (Submodule.isClosed_topologicalClosure _).preimage (mult φ ht X a b).continuous
  exact fun _ hv => h hv

include he in
theorem implement (a b : List (Fin n)) :
    ∃ T : coarse φ X m →L[ℂ] coarse φ X m, acts a b T ∧
      ∀ v, realize e (T v) = mult φ ht X a b (realize e v) := by
  let L := (mult φ ht X a b).restrict (preserves (S := S) ht a b)
  let T := e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (L.comp e.toContinuousLinearEquiv.toContinuousLinearMap)
  have eq (v) : realize e (T v) = mult φ ht X a b (realize e v) := by
    change (e (e.symm (L (e v))) : φ.GNS) = _
    rw [e.apply_symm_apply]
    rfl
  refine ⟨T,fun p => (realize e).injective ?_,eq⟩
  rw [eq]
  change mult φ ht X a b (e (basic φ X p)) = (e (basic φ X _) : φ.GNS)
  rw [he,he,on_noise]

end
end Microstates.CoarseAction
