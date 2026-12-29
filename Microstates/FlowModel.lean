import Microstates.WickSpan
import Microstates.RegularSpan
import Microstates.DenseExtension
import Microstates.PairedLaw

namespace Microstates.FlowModel
open CStarAbsorption FreeConjugation WickChain
open scoped ComplexOrder Classical
noncomputable section
variable {G A B : Type} [Group G]
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  {τ : FaithfulTracialState A} {σ : FaithfulTracialState B}
  {u : G →* A} {v : G →* B} {S : ℕ → A} {T : ℕ → B}

structure Model (τ : FaithfulTracialState A) (u : G →* A) (S : ℕ → A) where
  adj : ∀ g, star (u g) = u g⁻¹
  trace : ∀ g, τ.positiveMap (u g) = if g = 1 then 1 else 0
  symmetric : ∀ n, IsSelfAdjoint (S n)
  standard : ∀ n, Standard τ.positiveMap.toLinearMap (S n)
  pieces : Option ℕ → StarSubalgebra ℂ A
  free : Free τ.positiveMap.toLinearMap pieces
  base : ∀ g, u g ∈ pieces none
  noise : ∀ n, S n ∈ pieces (some n)
  total : ∀ D : StarSubalgebra ℂ A, (∀ g, u g ∈ D) → (∀ n, S n ∈ D) →
    ∀ a, a ∈ MomentClosure.close τ D
  onto : Function.Surjective (traceGNSInclusion τ)

def component (u : G →* A) (S : ℕ → A) : Option ℕ → Set A
  | none => Set.range u
  | some n => {S n}

theorem included (M : Model τ u S) (i : Option ℕ) :
    component u S i ⊆ M.pieces i := by
  cases i with
  | none => rintro _ ⟨g,rfl⟩; exact M.base g
  | some n => intro a ha; rw [show a = S n from ha]; exact M.noise n

def paired (u : G →* A) (v : G →* B) (S : ℕ → A) (T : ℕ → B) :=
  fun i => StarAlgebra.adjoin ℂ (component (u.prod v) (fun n => (S n,T n)) i)

omit [PartialOrder B] [StarOrderedRing B] in
theorem project (M : Model τ u S) (π : B →⋆ₐ[ℂ] A)
    {w : G →* B} {R : ℕ → B} (hw : ∀ g, π (w g) = u g) (hr : ∀ n, π (R n) = S n)
    (i : Option ℕ) : StarAlgebra.adjoin ℂ (component w R i) ≤ (M.pieces i).comap π := by
  apply StarAlgebra.adjoin_le
  intro a ha
  change π a ∈ M.pieces i
  cases i with
  | none => obtain ⟨g,rfl⟩ := ha; rw [hw]; exact M.base g
  | some n => rw [show a = R n from ha,hr]; exact M.noise n

end
end Microstates.FlowModel
