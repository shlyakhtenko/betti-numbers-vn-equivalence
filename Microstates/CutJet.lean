import Microstates.FreeBasis

/-! Scalar Schwinger–Dyson equations. A jet records the evaluations of all
word cuts against two arbitrary exterior factors. No algebraic independence
of the variables is needed to define this relation. -/
namespace Microstates.CutJet
noncomputable section
variable {A : Type} [CStarAlgebra A]

abbrev Cuts (A : Type) := ℕ → A → A → ℂ

def atom (K : Cuts A) (m : ℕ) : Cuts A :=
  fun n a b => if n = m then K n a b else 0

def prod (x y : A) (d e : Cuts A) : Cuts A :=
  fun n a b => d n a (y*b) + e n (a*x) b

inductive Jet (B : Set A) (s : ℕ → A) (K : Cuts A) : A → Cuts A → Prop
  | base {x} : x ∈ B → Jet B s K x 0
  | letter (m) : Jet B s K (s m) (atom K m)
  | add {x y d e} : Jet B s K x d → Jet B s K y e → Jet B s K (x+y) (d+e)
  | sub {x y d e} : Jet B s K x d → Jet B s K y e → Jet B s K (x-y) (d-e)
  | smul (c : ℂ) {x d} : Jet B s K x d → Jet B s K (c • x) (c • d)
  | mul {x y d e} : Jet B s K x d → Jet B s K y e → Jet B s K (x*y) (prod x y d e)

variable {B : Set A} {s : ℕ → A} {K : Cuts A}

def Law (τ : A →ₗ[ℂ] ℂ) (B : Set A) (s : ℕ → A) (K : Cuts A) : Prop :=
  ∀ ⦃x d⦄, Jet B s K x d → ∀ n, τ (s n * x) = d n 1 1

theorem sandwich {x d} (j : Jet B s K x d) {p : A} (hp : p ∈ B) :
    Jet B s K (p*x*p) (fun n a b => d n (a*p) (p*b)) := by
  convert (Jet.mul (Jet.mul (Jet.base hp) j) (Jet.base hp)) using 1
  funext n a b
  simp [prod]

theorem sum {I : Type} [Fintype I] (h0 : (0 : A) ∈ B) (f : I → A) (d : I → Cuts A)
    (h : ∀ i, Jet B s K (f i) (d i)) :
    Jet B s K (∑ i, f i) (∑ i, d i) := by
  classical
  suffices ∀ t : Finset I, Jet B s K (∑ i ∈ t, f i) (∑ i ∈ t, d i) from this _
  intro t
  induction t using Finset.induction_on with
  | empty => simpa using (Jet.base (s := s) (K := K) h0)
  | @insert i t hi ih => simpa [hi] using Jet.add (h i) ih

end
end Microstates.CutJet
