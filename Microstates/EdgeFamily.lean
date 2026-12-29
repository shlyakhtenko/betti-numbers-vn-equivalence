import Microstates.EdgeLaw
import Microstates.WickJoint

namespace Microstates.EdgeFamily
open CutJet CutCovariance EdgeShift EdgeLaw FreeConjugation WickChain
noncomputable section
variable {A : Type} [CStarAlgebra A] {p q : A} {τ : A →ₗ[ℂ] ℂ}
    {B : StarSubalgebra ℂ A} {s : ℕ → A}

theorem split (h : Pair p q) (u : τ 1 = 1) (tr : ∀ a b, τ (a*b) = τ (b*a))
    (hp : p ∈ B) (hq : q ∈ B) (sa : ∀ n, star (s n) = s n)
    (L : Law τ B s (scalar τ)) :
    (∀ n, star (tail p q s n) = tail p q s n) ∧
    (∀ n, Standard τ (tail p q s n)) ∧
    Free τ (WickSpan.sides (enlarged p q B s) (tail p q s)) ∧
    ∀ M : StarSubalgebra ℂ A, B ≤ M →
      ((∀ n, s n ∈ M) ↔ enlarged p q B s ≤ M ∧ ∀ n, tail p q s n ∈ M) := by
  have l := law h tr hp hq (sa 0) L
  have a (n : ℕ) : star (tail p q s n) = tail p q s n := by
    rw [tail,star_add,star_sub,adjoint p q h (sa n),adjoint p q h (sa (n+1)),sa]
  refine ⟨a,HigherWick.standard u (enlarged p q B s).one_mem l,
    WickOutput.free u tr a l,fun M m => ?_⟩
  rw [generates p q h s M (m hp) (m hq)]
  refine and_congr_left fun _ => ⟨fun hx => ?_,fun le => ?_⟩
  · exact StarAlgebra.adjoin_le (Set.insert_subset hx m)
  · exact le (StarAlgebra.subset_adjoin ℂ _ (Set.mem_insert _ _))

end
end Microstates.EdgeFamily
