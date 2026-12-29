import Microstates.JetSupport

/-! Free extension of separate integration by parts identities. -/
namespace Microstates.JetUnion
open JetSupport CutJet JetFree FreeConjugation
noncomputable section
variable {A : Type} [CStarAlgebra A]

def part {E : Type} [Zero E] (c : ℕ → Bool) (s : ℕ → E) (i : Bool) (n : ℕ) :=
  if c n = i then s n else 0

theorem combine (τ : A →ₗ[ℂ] ℂ) (P : Option Unit → StarSubalgebra ℂ A)
    (B : Bool → Set A) (s : ℕ → A) (K : Cuts A) (c : ℕ → Bool)
    (u : τ 1 = 1) (hf : Free τ P) (hb : ∀ i, B i ⊆ P (side i))
    (hu : ∀ i, 1 ∈ B i) (hs : ∀ n, s n ∈ P (side (c n)))
    (hk : ∀ i, Supported (P (side i)) τ (part c K i))
    (law : ∀ i, Law τ (B i) (part c s i) (part c K i)) :
    Law τ (B false ∪ B true) s K := by
  let R := fun i => Jet (B i) (part c s i) (part c K i)
  have loc (i : Bool) {x d} (j : R i x d) : x ∈ P (side i) ∧ Supported (P (side i)) τ d := by
    apply localize (hb i) _ (hk i) j
    intro n
    unfold part
    split
    · next e => rw [← e]; exact hs n
    · exact (P _).zero_mem
  have h : JetNormal.Closed τ R := by
    refine ⟨u, fun i _ _ j => (loc i j).2.bi, ?_, fun _ _ _ _ _ a b => .mul a b⟩
    intro i x d j
    simpa using Jet.sub j (Jet.smul (τ x) (Jet.base (hu i)))
  have l : LocalCuts P τ R := ⟨fun i _ _ j => (loc i j).1,
    fun i _ _ j => (loc i j).2.left, fun i _ _ j => (loc i j).2.right⟩
  have hz (n : ℕ) : τ (s n) = 0 := by
    simpa [part] using law (c n) (.base (hu _)) n
  apply JetFree.extend h l hf _ _ hz
  · intro i x d j n
    have a := law i j n
    by_cases eq : c n = i
    · simpa [part, eq] using a
    · have t := before u hf (diff eq)
        (Reduced.single ((P (side i)).sub_mem (loc i j).1
          ((P (side i)).smul_mem (P (side i)).one_mem (τ x))) (by simp [u])) (s n) (hs n)
      simpa [part, eq, mul_sub, hz, show τ (s n*x) = 0 by simpa [mul_sub, hz] using t] using a
  · rintro x (hx | hx)
    · exact ⟨false, .base hx⟩
    · exact ⟨true, .base hx⟩
  · intro n
    have eq : atom (part c K (c n)) n = atom K n := by
      funext m a b
      by_cases e : m = n <;> simp [atom, e, part]
    refine ⟨c n, ?_⟩
    have a : R (c n) (part c s (c n) n) (atom (part c K (c n)) n) := .letter n
    rw [eq] at a
    simpa only [part, if_true] using a

end
end Microstates.JetUnion
