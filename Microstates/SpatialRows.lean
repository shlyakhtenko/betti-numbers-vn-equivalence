import Microstates.CoarseSupport

/-! Spatial tensor matrices in the product-trace representation. The
rectangular matrix acts on the right. Strong closure is pointwise norm
closure of the operators considered as functions. -/
namespace Microstates.SpatialRows
open CoarseIsometry CoarseAction CoarseSupport
open scoped ComplexOrder
noncomputable section
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {φ : A →ₚ[ℂ] ℂ} {n m k : ℕ} {X : Fin n → A}

structure UnitTerm (n k m : ℕ) where
  i : Fin k
  j : Fin m
  a : List (Fin n)
  b : List (Fin n)

def elementary (T : coarse φ X k →L[ℂ] coarse φ X m) : Prop :=
  ∃ t : UnitTerm n k m, ∀ p : Index n k, T (basic φ X p) =
    if p.1 = t.i then basic φ X (t.j,p.2.1 ++ t.a,t.b ++ p.2.2) else 0

/-- Strong operator closure of the span of rectangular polynomial tensors. -/
def spatial (T : coarse φ X k →L[ℂ] coarse φ X m) : Prop :=
  (⇑T : coarse φ X k → coarse φ X m) ∈ closure
    ((fun U : coarse φ X k →L[ℂ] coarse φ X m => ⇑U) ''
      (Submodule.span ℂ {U : coarse φ X k →L[ℂ] coarse φ X m | elementary U} : Set (coarse φ X k →L[ℂ] coarse φ X m)))

theorem on_term {T : coarse φ X k →L[ℂ] coarse φ X m} (h : elementary T)
    {a b : List (Fin n)} {L : coarse φ X m →L[ℂ] coarse φ X m} (hl : acts a b L)
    (i : Fin k) : L (rows T i) = T (basic φ X (i,a,b)) := by
  obtain ⟨t,ht⟩ := h
  rw [rows,ht,ht]
  by_cases e : i = t.i
  · simp [e,hl _,shift]
  · simp [e]

theorem on_span {T : coarse φ X k →L[ℂ] coarse φ X m}
    (h : T ∈ Submodule.span ℂ {U | elementary U})
    {a b : List (Fin n)} {L : coarse φ X m →L[ℂ] coarse φ X m} (hl : acts a b L)
    (i : Fin k) : L (rows T i) = T (basic φ X (i,a,b)) := by
  induction h using Submodule.span_induction with
  | mem u hu => exact on_term hu hl i
  | zero => simp [rows]
  | add u v _ _ hu hv => simp only [rows,ContinuousLinearMap.add_apply,map_add] at *; rw [hu,hv]
  | smul c u _ hu => simp only [rows,ContinuousLinearMap.smul_apply,map_smul] at *; rw [hu]

theorem right_matrix {T : coarse φ X k →L[ℂ] coarse φ X m} (h : spatial T)
    {S : Fin m → A} (ht : ∀ a b, φ (a*b) = φ (b*a))
    (e : coarse φ X m ≃ₗᵢ[ℂ] firstSpace φ X S)
    (he : ∀ p, (e (basic φ X p) : φ.GNS) = noise φ X S p) : RightMatrix T := by
  intro i a b
  obtain ⟨L,hL,_⟩ := implement ht e he a b
  refine ⟨L,hL,?_⟩
  have hc : IsClosed {f : coarse φ X k → coarse φ X m |
      L (f (basic φ X (i,[],[]))) = f (basic φ X (i,a,b))} :=
    isClosed_eq (L.continuous.comp (continuous_apply _)) (continuous_apply _)
  refine closure_minimal ?_ hc h
  rintro _ ⟨U,hU,rfl⟩
  exact on_span hU hL i

end
end Microstates.SpatialRows
