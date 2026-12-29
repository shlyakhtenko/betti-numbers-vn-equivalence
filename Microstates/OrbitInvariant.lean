import Microstates.OrbitChange

namespace Microstates.OrbitInvariant
open TracialAction OrbitChange OrbitRate MicrostateProfile
open scoped ComplexOrder
noncomputable section
variable {A B : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {φ : A →ₚ[ℂ] ℂ} {ψ : B →ₚ[ℂ] ℂ} {n m : ℕ} {X : Fin n → A} {Y : Fin m → B}

def Generates (φ : A →ₚ[ℂ] ℂ) (X : Fin n → A) : Prop :=
  ∀ a, embed φ a ∈ closure (embed φ '' (Algebra.adjoin ℂ (Set.range X) : Set A))

def FiniteOrbit (φ : A →ₚ[ℂ] ℂ) : Prop :=
  ∃ n, ∃ X : Fin n → A, (∀ i, IsSelfAdjoint (X i)) ∧ Generates φ X ∧ Bounded φ.toLinearMap X

theorem criterion (h1 : φ 1 = 1) (ht : ∀ a b, φ (a*b) = φ (b*a))
    (hx : ∀ i, IsSelfAdjoint (X i)) (hX : Generates φ X) :
    FiniteOrbit φ ↔ Bounded φ.toLinearMap X := by
  refine ⟨?_,fun hb => ⟨n,X,hx,hX,hb⟩⟩
  rintro ⟨m,Z,hz,hZ,hb⟩
  exact OrbitChange.bounded h1 ht hx hz (fun i => hX _) (fun i => hZ _) hb

variable (e : A ≃⋆ₐ[ℂ] B) (he : ∀ a, ψ (e a) = φ a)
include he

theorem generates (hX : Generates φ X) : Generates ψ (e ∘ X) := by
  intro b
  obtain ⟨a,rfl⟩ := e.surjective b
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨_,⟨c,hc,rfl⟩,hd⟩ := Metric.mem_closure_iff.mp (hX a) ε hε
  refine ⟨_,⟨e c,?_,rfl⟩,?_⟩
  · change e c ∈ Algebra.adjoin ℂ (Set.range (e.toAlgEquiv.toAlgHom ∘ X))
    rw [Set.range_comp,← AlgHom.map_adjoin]
    exact ⟨c,hc,rfl⟩
  change dist (embed ψ (e a)) (embed ψ (e c)) < ε
  rw [dist_eq_norm,← map_sub,← map_sub]
  rw [dist_eq_norm,← map_sub] at hd
  have h : ‖embed ψ (e (a-c))‖ = ‖embed φ (a-c)‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [TracialAction.norm_sq,TracialAction.norm_sq,← map_star,← map_mul,he]
  exact h.trans_lt hd

theorem forward (h : FiniteOrbit φ) : FiniteOrbit ψ := by
  obtain ⟨l,Z,hz,hZ,hb⟩ := h
  refine ⟨l,e ∘ Z,fun i => by
    change star (e (Z i)) = e (Z i)
    rw [← map_star,(hz i).star_eq],generates e he hZ,?_⟩
  have hw (w : List (Fin l)) : ψ.toLinearMap (word (e ∘ Z) w) = φ.toLinearMap (word Z w) := by
    have hh : word (e ∘ Z) w = e (word Z w) := by
      induction w with
      | nil => rw [word_nil,word_nil,map_one]
      | cons i w ih => rw [word_cons,word_cons,ih,map_mul]; rfl
    rw [hh]
    exact he _
  have hc : Jung.cutoff (e ∘ Z) = Jung.cutoff Z := by
    unfold Jung.cutoff
    congr 1
    exact le_antisymm
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i =>
        (StarAlgEquiv.norm_map e (Z i)).le.trans (norm_le_pi_norm Z i))
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i =>
        (StarAlgEquiv.norm_map e (Z i)).ge.trans (norm_le_pi_norm (e ∘ Z) i))
  simpa only [Bounded,hc,microstates,hw] using hb

theorem invariant : FiniteOrbit φ ↔ FiniteOrbit ψ :=
  ⟨forward e he,forward e.symm (fun b => by rw [← he,e.apply_symm_apply])⟩

end
end Microstates.OrbitInvariant
