import Microstates.BimodulePacking

/-! Quantitative tensor polynomial approximation in the noise bimodule. -/
namespace Microstates.RowApproximation
open scoped ComplexOrder
open TracialAction PolynomialRows ComplexRows RowOrbit AlgebraAction RowTest
  PolynomialAction RealPolynomial Filter Topology
attribute [local instance] GNSPacking.realGNS
noncomputable section
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (φ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, φ (a*b) = φ (b*a)) {n m l : ℕ}
    (X : Fin n → A) (S : Fin m → A)

def realCore : Set φ.GNS := closure (embed φ '' {a | IsSelfAdjoint a})

theorem in_rows (hx : ∀ i, IsSelfAdjoint (X i)) (hs : ∀ j, IsSelfAdjoint (S j))
    (v : φ.GNS) (hv : v ∈ bimodule φ htr X (embed φ ∘ S)) (hr : v ∈ realCore φ) :
    v ∈ (rows φ X (embed φ ∘ S)).topologicalClosure := by
  let C := closedRows φ X (embed φ ∘ S)
  let D := (rows φ X (embed φ ∘ S)).topologicalClosure
  have hc : v ∈ C := by rwa [← row_eq φ htr X _ hx] at hv
  have he : C.starProjection v = D.starProjection v := by
    have hclosed : IsClosed {w : φ.GNS | C.starProjection w = D.starProjection w} :=
      isClosed_eq C.starProjection.continuous D.starProjection.continuous
    refine closure_minimal ?_ hclosed hr
    rintro _ ⟨a,ha,rfl⟩
    exact projection_eq φ X (embed φ ∘ S) htr ha hx (u := fun _ => S)
      (fun _ => hs) tendsto_const_nhds
  exact D.starProjection_eq_self_iff.mp (he.symm.trans (C.starProjection_eq_self_iff.mpr hc))

def eval (P : List (Term n m l)) := fun i => embed φ (act X P S i)

theorem approximate (hx : ∀ i, IsSelfAdjoint (X i)) (hs : ∀ j, IsSelfAdjoint (S j))
    (V : Fin l → φ.GNS) (hv : ∀ i, V i ∈ bimodule φ htr X (embed φ ∘ S))
    (hr : ∀ i, V i ∈ realCore φ) {ε : ℝ} (he : 0 < ε) :
    ∃ P : Tests n m l, dist (eval φ X S P.val) V < ε := by
  have hd := PolynomialRows.dense φ X (embed φ ∘ S) V
    (fun i => in_rows φ htr X S hx hs (V i) (hv i) (hr i))
  obtain ⟨_,⟨P,rfl⟩,hp⟩ := Metric.mem_closure_iff.mp hd ε he
  refine ⟨P,?_⟩
  rw [dist_comm] at hp
  exact (show action φ X P.val (embed φ ∘ S) = eval φ X S P.val from
    action_embed φ htr X P.val S) ▸ hp

theorem family (hx : ∀ i, IsSelfAdjoint (X i)) (hs : ∀ j, IsSelfAdjoint (S j))
    (V : Fin n → φ.GNS) (hv : ∀ i, V i ∈ bimodule φ htr X (embed φ ∘ S))
    (hr : ∀ i, V i ∈ realCore φ) :
    ∃ (P : ℝ → List (Term n m n)) (Q : ℝ → GaussianPacking.Family n m),
      (∀ ε, real (P ε)) ∧ (∀ ε, represents (P ε) (Q ε)) ∧
      (∀ ε : ℝ, 0 < ε → dist (eval φ X S (P ε)) V < ε) ∧
      Tendsto (fun ε => eval φ X S (P ε)) (𝓝[>] (0 : ℝ)) (𝓝 V) := by
  have hw (ε : ℝ) : ∃ P : Tests n m n, 0 < ε → dist (eval φ X S P.val) V < ε := by
    by_cases h : 0 < ε
    · obtain ⟨P,hP⟩ := approximate φ htr X S hx hs V hv hr h
      exact ⟨P,fun _ => hP⟩
    · exact ⟨⟨[],real_nil⟩,fun h' => (h h').elim⟩
  choose P hp using hw
  choose Q hq using fun ε => represented (P ε).property
  refine ⟨fun ε => (P ε).val,Q,fun ε => (P ε).property,hq,hp,?_⟩
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hδ)] with ε he hεδ
  exact (hp ε he).trans hεδ

end
end Microstates.RowApproximation
