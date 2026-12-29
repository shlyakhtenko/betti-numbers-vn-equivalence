import Microstates.SplitWick
import Microstates.AbelianBasis
import Microstates.MatrixFrame

namespace Microstates.FirstCoordinate
open CountableWick SplitWick Repack
open CStarAbsorption Complementation StageIdentification CanonicalTrace CyclicFamily
  MomentClosure FreeConjugation
open scoped ComplexOrder Classical
noncomputable section
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)
set_option maxHeartbeats 1800000
local notation "τ" => (state F)

variable {C I : Type} [CStarAlgebra C] [Fintype I]
    (p : I → Alg F) (l : C →⋆ₐ[ℂ] Alg F) (x : Alg F)

theorem frame (B : StarSubalgebra ℂ (Alg F)) (hb : B ≤ P none)
    (hp : ∀ i, p i ∈ B)
    (h : Blocks p) (partition : ∑ i, p i = 1)
    (weights : ∀ b ∈ B, ∀ i, ∃ c : ℂ, p i*b = c • p i)
    (hc : ∀ i, p i*x = x*p i) (hx : x ∈ P none)
    (mom : CornerWick.Centered p (state F).positiveMap.toLinearMap x)
    (sa : IsSelfAdjoint x)
    (recov : ∀ M : StarSubalgebra ℂ (Alg F), B ≤ M → x ∈ M →
      (u 0).val ∈ close τ M) :
    MatrixFrame.Frame τ B := by
  letI : Nontrivial (Alg F) := ⟨⟨1,0,fun e => by
    have a := congrArg (state F).positiveMap e
    rw [(state F).normalized,map_zero] at a
    exact one_ne_zero a⟩⟩
  obtain ⟨s,adj,law,mem,equiv,_⟩ := family
  let w : ℕ → Alg F := fun n => if n = 0 then x else s n
  have zero : w 0 = x := if_pos rfl
  have succ (n : ℕ) : w (n+1) = s (n+1) := if_neg (Nat.succ_ne_zero _)
  suffices ∀ n, w (n+1) ∈ P (some ()) by
    have hd (n : ℕ) : w (n+1) ∈ BoundedClosure.algebra τ (D (some n)) := by
      rw [succ]
      exact mem (some n)
    have hw (n : ℕ) : WickChain.Standard (state F).positiveMap.toLinearMap (w (n+1)) := by
      rw [succ]
      exact law _
    have adjw : ∀ n, star (w n) = w n := by
      rintro (_ | n)
      · rw [zero]; exact sa
      · rw [succ]; exact adj _
    obtain ⟨law',adj',gen'⟩ := AbelianShift.repack p (state F).positiveMap.toLinearMap w P
      (fun i => BoundedClosure.algebra τ (D i)) (B : Set (Alg F)) (state F).normalized
      (state F).tracial SplitWick.independent CountableWick.independent hb B.one_mem B.zero_mem
      hp h partition weights (by rwa [zero]) (by rwa [zero]) (by rwa [zero]) this hd hw adjw
    refine ⟨shift p w,law',adj',?_⟩
    intro M hm hv
    have hw := (gen' M hm).mp hv
    apply GeneratorDensity.test
    rintro (_ | n)
    · exact recov M hm (zero ▸ hw 0)
    · apply (equiv _ M).mp
      apply BoundedClosure.inc
      rw [← succ]
      exact hw _
  intro n
  rw [succ]
  exact (equiv _ (SplitWick.block (some ()))).mpr (remaining n)

theorem presents (fr : MatrixFrame.Frame τ l.range) :
    ∃ r : F →* unitary (Alg F), FreeBasis.Presents τ l r := by
  letI : Nontrivial (Alg F) := ⟨⟨1,0,fun e => by
    have a := congrArg (state F).positiveMap e
    rw [(state F).normalized,map_zero] at a
    exact one_ne_zero a⟩⟩
  obtain ⟨v,law,adj,gen⟩ := fr
  exact WickBasis.exists_group τ l v adj
    (HigherWick.standard (state F).normalized l.range.one_mem law)
    (WickOutput.free (state F).normalized (state F).tracial adj law) gen

end
end Microstates.FirstCoordinate
