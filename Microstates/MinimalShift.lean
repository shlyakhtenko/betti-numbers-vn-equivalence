import Microstates.MinimalLaw
import Microstates.EdgeUnit

namespace Microstates.MinimalShift
open FreeConjugation WickChain JetRepack Repack CutJet CutCovariance MinimalAction
noncomputable section
variable {A : Type} [CStarAlgebra A] {p y : A} {τ : A →ₗ[ℂ] ℂ} {c : ℂ}

theorem scaleWick (pp : p*p = p) (hc : p*y = y*p) (eq : c*c = τ p) (k : ℕ) :
    W p τ (c • (p*y)) k = c^k • (p * wick y k) := by
  have comm (m : ℕ) : p*wick y m = wick y m*p := by
    induction m using Nat.twoStepInduction with
    | zero => simp [wick]
    | one => exact hc
    | more n a b =>
      rw [wick,mul_sub,← mul_assoc,hc,mul_assoc,b,a,← mul_assoc,← sub_mul]
  unfold W
  induction k using Nat.twoStepInduction with
  | zero => simp [CornerWick.q,wick,single]
  | one => simp [CornerWick.q,single,← mul_assoc,pp,wick]
  | more n a b =>
    rw [CornerWick.q,b,a,smul_mul_assoc,mul_smul_comm,smul_smul,
      ← mul_assoc, mul_assoc p _ p, ← comm,← mul_assoc,pp,mul_assoc,
      HigherWick.comm,← pow_succ]
    rw [wick,smul_smul,single,← eq,mul_sub,smul_sub]
    congr 2
    ring

theorem centered (pp : p*p = p) (hc : p*y = y*p) (eq : c*c = τ p)
    (hz : ∀ k, τ (p*wick y (k+1)) = 0) :
    CornerWick.Centered (single p) τ (c • (p*y)) := by
  rintro ⟨⟩ k
  change τ (W p τ (c • (p*y)) (k+1)) = 0
  rw [scaleWick pp hc eq,map_smul,hz,smul_zero]

theorem repack (s : ℕ → A) (P : Option Unit → StarSubalgebra ℂ A)
    (D : Option ℕ → StarSubalgebra ℂ A) (B : StarSubalgebra ℂ A)
    (u : τ 1 = 1) (tr : ∀ a b, τ (a*b) = τ (b*a))
    (hf : Free τ P) (hg : Free τ D) (hb : B ≤ P none)
    (hp : p ∈ B) (h : Blocks (single p))
    (mini : ∀ b ∈ B, ∃ c : ℂ, p*b*p = c • p)
    (left : p*s 0 = s 0) (hc : p*s 0 = s 0*p) (hx : s 0 ∈ P none)
    (mom : CornerWick.Centered (single p) τ (s 0)) (hs : ∀ n, s (n+1) ∈ P (some ()))
    (hd : ∀ n, s (n+1) ∈ D (some n)) (hw : ∀ n, Standard τ (s (n+1)))
    (sa : ∀ n, star (s n) = s n) :
    Law τ B (shift (single p) s) (scalar τ) ∧
    (∀ n, star (shift (single p) s n) = shift (single p) s n) ∧
    ∀ M : StarSubalgebra ℂ A, B ≤ M →
      ((∀ n, shift (single p) s n ∈ M) ↔ ∀ n, s n ∈ M) := by
  refine ⟨?_,adjoint _ h s sa,?_⟩
  · let C : Bool → Set A := fun i => if i then {1} else B
    have sub : ∀ i, C i ⊆ P (JetFree.side i) := by
      rintro (_ | _)
      · exact hb
      · exact Set.singleton_subset_iff.mpr (P _).one_mem
    have units : ∀ i, 1 ∈ C i := by rintro (_ | _); exact B.one_mem; rfl
    have eq : C false ∪ C true = (B : Set A) :=
      Set.union_eq_self_of_subset_right (Set.singleton_subset_iff.mpr B.one_mem)
    have out := equations (single p) τ P C s u tr hf sub units B.zero_mem
      (fun _ => hp) h hx hs (by
        rintro (_ | _)
        · exact MinimalLaw.first h tr left hc mom mini
        · exact JetWick.tailLaw _ u hg (Set.singleton_subset_iff.mpr (D none).one_mem) hd hw)
    rwa [eq] at out
  · intro M hm
    apply generates _ h s _ M (fun _ => hm hp)
    simp only [diag,Fintype.sum_unique,single,left,← hc]

end
end Microstates.MinimalShift
