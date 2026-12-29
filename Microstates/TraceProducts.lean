import Microstates.RightAction
import Microstates.JointProbability
import Microstates.SecondMoment
import Microstates.RealPolynomial

namespace Microstates.TraceProducts
open MeasureTheory Filter Topology MatrixTuple MicrostateProfile UniformLift GUE JointProbability
open scoped ComplexConjugate ComplexOrder
noncomputable section
variable {n N : ℕ} {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

def product {B : Type*} [Monoid B] (τ : B → ℂ) (X : Fin n → B)
    (p : List (List (Fin n))) : ℂ := (p.map fun w => τ (word X w)).prod

def random (r : ℕ) (x : Space n N) (p : List (List (Fin (n+r)))) (ω : Sample N) : ℂ :=
  product tr (matrix (combine x (sampleMatrix N ω) r)) p

def factorizes (φ : A →ₚ[ℂ] ℂ) (X : Fin n → A) (S : ℕ → A) (R : ℝ) : Prop :=
  ∀ (M : ℕ → ℕ), Tendsto M atTop atTop → ∀ (x : ∀ k, Space n (M k)),
    converges φ.toLinearMap X R M x → ∀ r (p : List (List (Fin (n+r)))),
      (∀ k, Integrable (random r (x k) p) (law (M k))) ∧
      Tendsto (fun k => ∫ ω, random r (x k) p ω ∂law (M k)) atTop
        (𝓝 (product φ (joint X S r) p))

theorem matrix_reverse (x : Space n N) (p : List (Fin n)) :
    tr (word (matrix x) p.reverse) = conj (tr (word (matrix x) p)) := by
  rw [RealPolynomial.word_reverse (X := matrix x) (fun i => hermitian x i), tr, tr,
    map_div₀, map_natCast, ← Complex.star_def, ← Matrix.trace_conjTranspose]
  rfl

theorem random_pair (r : ℕ) (x : Space n N) (p : List (Fin (n+r))) :
    random r x [p,p.reverse] = fun ω => random r x [p] ω * conj (random r x [p] ω) := by
  funext ω
  simp only [random,product,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    matrix_reverse]

theorem mixed_of_products {φ : A →ₚ[ℂ] ℂ} {X : Fin n → A} {S : ℕ → A} {R : ℝ}
    (hx : ∀ i, IsSelfAdjoint (X i)) (hs : ∀ i, IsSelfAdjoint (S i))
    (h : factorizes φ X S R) : mixed φ.toLinearMap X S R := by
  intro M ht x hi r p _ δ hd
  have ha := h M ht x hi r [p]
  have hb := h M ht x hi r [p,p.reverse]
  have hu (i : Fin (n+r)) : IsSelfAdjoint (joint X S r i) := by
    cases i using Fin.addCases with
    | left i => simpa only [joint, Fin.append_left] using hx i
    | right i => simpa only [joint, Fin.append_right] using hs i
  have he : φ (word (joint X S r) p.reverse) = conj (φ (word (joint X S r) p)) := by
    rw [RealPolynomial.word_reverse hu]
    have hstar := inner_conj_symm (𝕜 := ℂ)
      (TracialAction.embed φ (word (joint X S r) p)) (TracialAction.embed φ 1)
    simp only [RightAction.inner_embed,star_one,one_mul,mul_one] at hstar
    exact hstar.symm
  simp only [random_pair,product,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    mul_one,he] at ha hb
  simpa only [random,product,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] using SecondMoment.probability ha.1 hb.1 ha.2 hb.2 hd

end
end Microstates.TraceProducts
