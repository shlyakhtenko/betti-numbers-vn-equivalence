import Microstates.FiniteConjugacy
import Microstates.RelativeStage
import Microstates.Prime

/-! The two applications of the finite-base shuffle only need abstract tracial
isomorphisms. No compatibility on the embedded finite groups is assumed. -/
namespace Microstates.AbsoluteStage
open StageModel StagePairs StageInclusion CommonStage SemidirectProduct
  StageIdentification ShuffleDiagram FreeICC

theorem fresh_icc (n : ℕ) (x : P n) (hx : x ≠ 1) : (conjugates x).Infinite := by
  haveI : Nontrivial (Labels (fresh n)) :=
    ⟨⟨⟨0,↑(1 : A (n+1))⟩,⟨1,↑(1 : A (n+1))⟩,fun he =>
      (by decide : (0 : Fin 3) ≠ 1) (congrArg (fun t => t.1) he)⟩⟩
  apply StageICC.icc (fresh n) _ x hx
  intro k hk
  letI := StageCosets.faithful (show n+2 < n+4 by omega)
  apply FaithfulSMul.eq_of_smul_eq_smul (α := A (n+1) ⧸ StagePairs.D (n+4) (n+2))
  intro z
  rw [one_smul]
  have he := hk ⟨0,z⟩
  exact (Sigma.mk.inj he).2 |> eq_of_heq

def Models : Prop :=
  ∀ n, Nonempty (Iso (T (A n)) (P n)) ∧ Nonempty (Iso (T (A n)) (G n))

theorem fixed {B L : Type} [Group B] [Group L] [Fintype B]
    (icc : ∀ g : L, g ≠ 1 → (conjugates g).Infinite)
    (a : B →* L) (ha : Function.Injective a) (p : Iso (T B) L) :
    ∃ f : Iso (T B) L, ShuffleExtension.Fixed a f :=
  FiniteConjugacy.align (K := T B) icc Monoid.Coprod.inl a Monoid.Coprod.inl_injective ha p

set_option maxHeartbeats 2200000 in
theorem relative (h : Models) : RelativeStage.Complements := by
  intro n
  letI : Fintype (A n) := Fintype.ofFinite _
  obtain ⟨⟨p⟩,⟨q⟩⟩ := h n
  constructor
  · exact fixed (B := A n) (L := P n) (fresh_icc n)
      (RelativeStage.diagram n).a
      (inr_injective.comp (iota_injective n)) p
  · exact fixed (B := A n) (L := G n) (StageICC.stages n)
      (RelativeStage.diagram n).b inr_injective q

theorem connecting (h : Models) (init : Iso (G 0) Passage.FreeTwo) :
    ConnectingResult.Statement :=
  RelativeStage.connecting (relative h) init

theorem pair (h : Models) (init : Iso (G 0) Passage.FreeTwo)
    (inv : Presentation.Invariance) : Examples.TheoremBPrime :=
  Prime.pair (connecting h init) inv

end Microstates.AbsoluteStage
