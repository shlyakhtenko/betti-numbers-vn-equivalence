import Microstates.JetUnion

/-! The corner kernel lives on the first side. Each scalar kernel lives on the second. -/
namespace Microstates.JetRepack
open JetLinear JetFree JetUnion JetSupport CutJet CutCovariance FreeConjugation Repack
noncomputable section
variable {A I : Type} [CStarAlgebra A] [Fintype I] (p : I → A) (τ : A →ₗ[ℂ] ℂ)

def color : ℕ → Bool
  | 0 => false
  | _+1 => true

theorem supports (P : Option Unit → StarSubalgebra ℂ A) (hp : ∀ i, p i ∈ P none)
    (i : Bool) : Supported (P (side i)) τ (part color (initial p τ) i) := by
  have h := input p τ
  constructor
  · constructor <;> intros <;> unfold part <;> split
    all_goals first | exact h.addL _ _ _ _ | exact h.addR _ _ _ _ |
      exact h.scaleL _ _ _ _ | exact h.scaleR _ _ _ _ | simp
  · intro n a b z
    cases n with
    | zero =>
      cases i with
      | false =>
        change corner p τ a b = 0
        exact Finset.sum_eq_zero fun j _ => by rw [z _ (hp j), zero_mul]
      | true => rfl
    | succ k =>
      have v := z _ (P _).one_mem
      rw [mul_one] at v
      cases i <;> simp [part, initial, color, v]
  · intro n a b z
    cases n with
    | zero =>
      cases i with
      | false =>
        change corner p τ a b = 0
        exact Finset.sum_eq_zero fun j _ => by rw [z _ (hp j), mul_zero]
      | true => rfl
    | succ k =>
      have v := z _ (P _).one_mem
      rw [one_mul] at v
      cases i <;> simp [part, initial, color, v]

theorem equations (P : Option Unit → StarSubalgebra ℂ A) (B : Bool → Set A)
    (s : ℕ → A) (u : τ 1 = 1) (tr : ∀ a b, τ (a*b) = τ (b*a)) (hf : Free τ P)
    (hb : ∀ i, B i ⊆ P (side i)) (hu : ∀ i, 1 ∈ B i) (hz : 0 ∈ B false)
    (hp : ∀ i, p i ∈ B false) (h : Blocks p) (hx : s 0 ∈ P none)
    (hs : ∀ n, s (n+1) ∈ P (some ()))
    (law : ∀ i, Law τ (B i) (part color s i) (part color (initial p τ) i)) :
    Law τ (B false ∪ B true) (shift p s) (scalar τ) := by
  apply recombine p τ h tr (fun i => Or.inl (hp i)) (Or.inl hz)
  apply combine τ P B s _ color u hf hb hu _ (supports p τ P (fun i => hb false (hp i))) law
  rintro (_ | n)
  · exact hx
  · exact hs n

end
end Microstates.JetRepack
