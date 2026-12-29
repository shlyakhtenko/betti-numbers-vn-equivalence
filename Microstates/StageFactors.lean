import Microstates.StageAttachment
import Microstates.TracialDiagram
import Microstates.StageDiagram

namespace Microstates.StageFactors
open AttachFree StageAttachment StagePairs StageModel TracialDiagram
variable {D P G I : Type} [Group D] [Group P] [Group G]
    {a : D →* P} {p : P →* G} {x : I → G}

theorem attached [Finite D] [Countable P] [Countable I]
    (h : Attaches a p x) (ha : Function.Injective a) : Realized (diagram h) := by
  letI : Fintype D := Fintype.ofFinite _
  letI : Countable (FreeGroup I) := by unfold FreeGroup; infer_instance
  obtain ⟨hp,hq⟩ := embeddings h ha
  exact realize (diagram h) ha (fun _ _ he => congrArg Prod.fst he) hp hq

theorem abelian (n k : ℕ) (a b : StagePairs.D n k) : Commute a b := by
  obtain ⟨a,⟨x,rfl⟩⟩ := a
  obtain ⟨b,⟨y,rfl⟩⟩ := b
  apply Subtype.ext
  exact (Commute.all x y).map (flips n k)

theorem fresh (n : ℕ) : Realized (freshDiagram n) :=
  attached (freshBlock n) (StagePairs.D (n+4) (n+2)).subtype_injective

theorem initial (n : ℕ) : Realized (firstDiagram n) :=
  attached (firstBlock n) (StagePairs.D (n+3) n).subtype_injective

theorem secondStage (n : ℕ) : Realized (secondDiagram n) := by
  letI : Countable (Mid n) := StageDiagram.count (first n)
  exact attached (addSecond n) (base_injective n)

end Microstates.StageFactors
