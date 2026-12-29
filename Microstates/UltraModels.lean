import Microstates.MatrixTower
import Microstates.Jung

/-! Extracting microstates from a trace-preserving embedding into a tracial
ultrapower. The proof only uses surjectivity of the quotient on bounded
sequences and its trace formula. -/
namespace Microstates.UltraModels
open Filter Topology MatrixTower MicrostateProfile MatrixTuple QuotientLift
open scoped ProductOrder ENNReal ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {A R U : Type*} [CStarAlgebra A] [CStarAlgebra R] [CStarAlgebra U]
    [PartialOrder R] [StarOrderedRing R] [Nontrivial R]
    {τ : R →ₚ[ℂ] ℂ} {n : ℕ} {X : Fin n → A} {φ : A →ₗ[ℂ] ℂ}

theorem mapped_word {C B : Type*} [Ring C] [Ring B] [StarRing C] [StarRing B]
    [Algebra ℂ C] [Algebra ℂ B] (q : C →⋆ₐ[ℂ] B) (x : Fin n → C) (w : List (Fin n)) :
    q (word x w) = word (fun i => q (x i)) w := by
  induction w with
  | nil => exact map_one _
  | cons i w ih => rw [word_cons,map_mul,ih,word_cons]

omit [Nontrivial R] in
theorem extract (D : Tower τ) (ht : ∀ a b, τ (a*b) = τ (b*a))
    (f : Filter ℕ) [f.NeBot] (Y : ℕ → Fin n → R)
    (hs : ∀ k i, IsSelfAdjoint (Y k i)) (hb : ∀ k i, ‖Y k i‖ ≤ Jung.cutoff X)
    (hl : ∀ w, Tendsto (fun k => τ (word (Y k) w)) f (𝓝 (φ (word X w)))) :
    Approximable φ X (Jung.cutoff X) := by
  intro t
  have h : ∀ᶠ k in f, ∀ w ∈ {w : List (Fin n) | w.length ≤ t.m},
      ‖τ (word (Y k) w) - φ (word X w)‖ < t.γ := by
    refine (eventually_all_finite (List.finite_length_le (Fin n) t.m)).mpr fun w _ => ?_
    simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp (hl w) t.γ t.pos
  obtain ⟨k,hk⟩ := h.exists
  obtain ⟨x,hx,hm⟩ := MatrixTower.moments D ht (Y k) (hs k)
  have hw : ∀ᶠ j in atTop, ∀ w ∈ {w : List (Fin n) | w.length ≤ t.m},
      ‖tr (word (matrix (x j)) w) - φ (word X w)‖ < t.γ := by
    refine (eventually_all_finite (List.finite_length_le (Fin n) t.m)).mpr fun w he => ?_
    exact ((hm w).sub_const (φ (word X w))).norm.eventually (gt_mem_nhds (hk w he))
  refine frequently_atTop.mpr fun N => ?_
  obtain ⟨j,hj,hn⟩ := (hw.and (D.grows.eventually (eventually_ge_atTop N))).exists
  exact ⟨D.size j,hn,x j,fun i => (hx j i).trans (hb k i),fun w _ he => hj w he⟩

theorem at_cutoff (D : Tower τ) (ht : ∀ a b, τ (a*b) = τ (b*a))
    (f : Filter ℕ) [f.NeBot] (q : Seq R →⋆ₐ[ℂ] U) (hq : Function.Surjective q)
    (σ : U →ₗ[ℂ] ℂ) (hu : ∀ z : Seq R, Tendsto (fun k => τ (z k)) f (𝓝 (σ (q z))))
    (Z : Fin n → U) (hs : ∀ i, IsSelfAdjoint (Z i)) (hb : ∀ i, ‖Z i‖ ≤ Jung.cutoff X)
    (hl : ∀ w, σ (word Z w) = φ (word X w)) :
    Approximable φ X (Jung.cutoff X) := by
  choose b he hv using fun i => QuotientLift.sequence q hq (hs i)
  refine extract D ht f (fun k i => b i k) (fun k i => (hv i k).1)
    (fun k i => (hv i k).2.trans (hb i)) ?_
  intro w
  have h := hu (word b w)
  rw [mapped_word q,show (fun i => q (b i)) = Z from funext he,hl] at h
  have e (k : ℕ) : word b w k = word (fun i => b i k) w :=
    mapped_word (ProductOrder.eval k) b w
  simpa only [e] using h

theorem approximable (D : Tower τ) (ht : ∀ a b, τ (a*b) = τ (b*a))
    (f : Filter ℕ) [f.NeBot] (q : Seq R →⋆ₐ[ℂ] U) (hq : Function.Surjective q)
    (σ : U →ₗ[ℂ] ℂ) (hu : ∀ z : Seq R, Tendsto (fun k => τ (z k)) f (𝓝 (σ (q z))))
    (Z : Fin n → U) (hs : ∀ i, IsSelfAdjoint (Z i)) (hb : ∀ i, ‖Z i‖ ≤ ‖X i‖)
    (hl : ∀ w, σ (word Z w) = φ (word X w)) :
    Approximable φ X (Jung.cutoff X) :=
  at_cutoff D ht f q hq σ hu Z hs (fun i => (hb i).trans (Jung.cutoff_lt X i).le) hl

/-- Only the restriction of the embedding to a closed unital star algebra
containing X is needed. In particular no semicircular variable has to lift. -/
theorem of_embedding (D : Tower τ) (ht : ∀ a b, τ (a*b) = τ (b*a))
    (f : Filter ℕ) [f.NeBot] (q : Seq R →⋆ₐ[ℂ] U) (hq : Function.Surjective q)
    (σ : U →ₗ[ℂ] ℂ) (hu : ∀ z : Seq R, Tendsto (fun k => τ (z k)) f (𝓝 (σ (q z))))
    (M : StarSubalgebra ℂ A) [IsClosed (M : Set A)]
    (π : M →⋆ₐ[ℂ] U) (hp : ∀ a : M, σ (π a) = φ a)
    (hx : ∀ i, X i ∈ M) (hs : ∀ i, IsSelfAdjoint (X i)) :
    Approximable φ X (Jung.cutoff X) := by
  letI : CStarAlgebra M := StarSubalgebra.cstarAlgebra M
  let x : Fin n → M := fun i => ⟨X i,hx i⟩
  refine approximable D ht f q hq σ hu (fun i => π (x i)) ?_ ?_ ?_
  · intro i
    have h : star (x i) = x i := Subtype.ext (hs i).star_eq
    rw [IsSelfAdjoint,← map_star,h]
  · intro i
    exact NonUnitalStarAlgHom.norm_apply_le π (x i)
  · intro w
    rw [← mapped_word π x,hp]
    exact congrArg φ (mapped_word M.subtype x w)

end
end Microstates.UltraModels
