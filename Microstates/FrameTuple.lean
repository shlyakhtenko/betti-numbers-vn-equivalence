import Microstates.FrameSequence
import Microstates.CartesianTuple

namespace Microstates.FrameTuple
open OrbitInvariant
open scoped ComplexOrder
variable {C : Type} [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    {ψ : C →ₚ[ℂ] ℂ} {m l r : ℕ} {Z : Fin m → C}

theorem mark (hz : ∀ i, IsSelfAdjoint (Z i)) (hg : Generates ψ Z)
    (T : Fin l → Matrix (Fin r) (Fin r) C) :
    ∃ m', ∃ Y : Fin m' → C, (∀ i, IsSelfAdjoint (Y i)) ∧
      (∀ s : ℝ, Generates ψ (CornerCutoff.enlarge Y s)) ∧
      ∃ a b : Fin l → Fin r → Fin r → Fin m',
        ∀ i j k, Y (a i j k) + Complex.I • Y (b i j k) = T i j k := by
  classical
  let e := Fintype.equivFin (Fin l × Fin r × Fin r)
  let U := fun i => T (e.symm i).1 (e.symm i).2.1 (e.symm i).2.2
  let Y := Fin.append Z (CartesianTuple.tuple U)
  refine ⟨_,Y,?_,?_,fun i j k => Fin.natAdd m (Fin.castAdd _ (e (i,j,k))),
    fun i j k => Fin.natAdd m (Fin.natAdd _ (e (i,j,k))),?_⟩
  · intro i
    cases i using Fin.addCases with
    | left j => simpa [Y] using hz j
    | right j => simpa [Y] using CartesianTuple.symmetric U j
  · intro s x
    refine closure_mono (Set.image_mono (Algebra.adjoin_mono ?_)) (hg x)
    rintro _ ⟨i,rfl⟩
    exact ⟨(Fin.castAdd _ i).succ,by simp [CornerCutoff.enlarge,Y]⟩
  · intro i j k
    simp only [Y,Fin.append_right,CartesianTuple.tuple,VelocityPair.recover]
    simp [U]

end Microstates.FrameTuple
