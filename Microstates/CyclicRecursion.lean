import Microstates.RecursiveProducts

namespace Microstates.CyclicRecursion
open MeasureTheory MatrixTuple MicrostateProfile UniformLift GUE TraceProducts TraceRecursion
  TraceLimit RecursiveProducts
open scoped ComplexOrder
variable {n r N : ℕ} {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {φ : A →ₚ[ℂ] ℂ} {X : Fin n → A} {S : ℕ → A}

def initial (F : Family n r) (c : ℂ) : Prop :=
  ∀ (j : Fin r) (w : List (Fin (n+r))) (p : Words (Fin (n+r))),
    F ((Fin.natAdd n j :: w) :: p) = ((split (Fin.natAdd n j) w p).map F).sum +
      c * ((join (Fin.natAdd n j) w p).map F).sum

theorem rotate {F : Family n r} {c : ℂ} (h : initial (n := n) (r := r) F c)
    (ht : ∀ a b p, F ((a ++ b) :: p) = F ((b ++ a) :: p)) :
    recursion (n := n) (r := r) F c := by
  intro j a b p
  rw [ht,List.cons_append,h]

theorem cyclic {B : Type*} [Monoid B] {τ : B → ℂ} (h : ∀ a b, τ (a*b) = τ (b*a))
    (x : Fin n → B) (a b : List (Fin n)) (p : Words (Fin n)) :
    product τ x ((a ++ b) :: p) = product τ x ((b ++ a) :: p) := by
  simp only [product,List.map_cons,List.prod_cons,word,List.map_append,List.prod_append]
  rw [h]

def matrixRule (n : ℕ) : Prop :=
  ∀ (N : ℕ), 0 < N → ∀ (r : ℕ) (x : Space n N),
    initial (n := n) (r := r) (expect r x) ((N : ℂ)⁻¹ ^ 2)

theorem gaussian (hg : matrixRule n) : gaussianRule n := by
  intro N hN r x
  refine rotate (hg N hN r x) fun a b p => ?_
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun ω => cyclic (τ := tr)
    (fun a b : Mat N => by rw [tr,tr,Matrix.trace_mul_comm]) _ a b p

def semicircularRule (φ : A →ₚ[ℂ] ℂ) (X : Fin n → A) (S : ℕ → A) : Prop :=
  ∀ (r : ℕ) (j : Fin r) (w : List (Fin (n+r))),
    φ (S j * word (joint X S r) w) =
      ((cuts (Fin.natAdd n j) w).map fun q =>
        φ (word (joint X S r) q.1) * φ (word (joint X S r) q.2)).sum

omit [PartialOrder A] [StarOrderedRing A] in
theorem expand (τ : A → ℂ) (x : Fin n → A) (p : Words (Fin n))
    (l : List (List (Fin n) × List (Fin n))) :
    ((l.map fun q => q.1 :: q.2 :: p).map (product τ x)).sum =
      (l.map fun q => τ (word x q.1) * τ (word x q.2)).sum * product τ x p := by
  induction l with
  | nil => simp
  | cons q l ih =>
    simp only [List.map_cons,List.sum_cons,ih,add_mul]
    simp only [product,List.map_cons,List.prod_cons,mul_assoc]

omit [StarOrderedRing A] in
theorem free (htr : ∀ a b, φ (a*b) = φ (b*a)) (hs : semicircularRule φ X S) : freeRule φ X S := by
  intro r
  refine rotate ?_ (cyclic htr (joint X S r))
  intro j w p
  rw [zero_mul,add_zero,split,expand,← hs]
  change φ (word (joint X S r) (Fin.natAdd n j :: w)) * _ = _
  rw [word_cons]
  simp only [joint,Fin.append_right]
  rfl

end Microstates.CyclicRecursion
