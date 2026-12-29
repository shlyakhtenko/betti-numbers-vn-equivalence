import Microstates.GridLaw
import Microstates.RotationCauchy

namespace Microstates.NormPair
open CStarAbsorption FreeConjugation NormedSpace Filter
open scoped ComplexOrder Topology
noncomputable section
variable {A I : Type} [CStarAlgebra A] {D : Option I → StarSubalgebra ℂ A} {u : I → unitary A}
    {x y z w : A}

def Pair (D : Option I → StarSubalgebra ℂ A) (u : I → unitary A) (x y : A) :=
  (x,y) ∈ closure {p : A × A | Paired D u p.1 p.2}

theorem lift (h : Paired D u x y) : Pair D u x y := subset_closure h

theorem unit : Pair D u 1 1 := lift (Paired.letter (i := none) (one_mem _))
theorem zero : Pair D u 0 0 := lift (Paired.letter (i := none) (zero_mem _))

theorem Pair.seq (h : Pair D u x y) :
    ∃ a b : ℕ → A, (∀ n, Paired D u (a n) (b n)) ∧
      Tendsto a atTop (𝓝 x) ∧ Tendsto b atTop (𝓝 y) := by
  obtain ⟨p,hp,lim⟩ := mem_closure_iff_seq_limit.mp h
  rw [nhds_prod_eq] at lim
  exact ⟨fun n => (p n).1,fun n => (p n).2,hp,lim.fst,lim.snd⟩

theorem pass {K : Type} {l : Filter K} [l.NeBot] {a b : K → A}
    (h : ∀ i, Pair D u (a i) (b i)) (ha : Tendsto a l (𝓝 x)) (hb : Tendsto b l (𝓝 y)) :
    Pair D u x y :=
  isClosed_closure.mem_of_tendsto (ha.prodMk_nhds hb) (Eventually.of_forall h)

theorem Pair.add (h : Pair D u x y) (k : Pair D u z w) : Pair D u (x+z) (y+w) := by
  obtain ⟨a,b,e,ha,hb⟩ := h.seq
  obtain ⟨c,d,r,hc,hd⟩ := k.seq
  exact pass (fun i => lift ((e i).add (r i))) (ha.add hc) (hb.add hd)

theorem Pair.mul (h : Pair D u x y) (k : Pair D u z w) : Pair D u (x*z) (y*w) := by
  obtain ⟨a,b,e,ha,hb⟩ := h.seq
  obtain ⟨c,d,r,hc,hd⟩ := k.seq
  exact pass (fun i => lift ((e i).mul (r i))) (ha.mul hc) (hb.mul hd)

theorem Pair.smul (h : Pair D u x y) (c : ℂ) : Pair D u (c • x) (c • y) := by
  obtain ⟨a,b,e,ha,hb⟩ := h.seq
  exact pass (fun i => lift (.smul c (e i))) (ha.const_smul c) (hb.const_smul c)

theorem Pair.sub (h : Pair D u x y) (k : Pair D u z w) : Pair D u (x-z) (y-w) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using h.add (k.smul (-1))

theorem sum {K : Type} {a b : K → A} (s : Finset K) (h : ∀ i, Pair D u (a i) (b i)) :
    Pair D u (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact zero
  | insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi]; exact (h i).add ih

theorem Pair.exponential (h : Pair D u x y) : Pair D u (exp x) (exp y) := by
  refine pass (fun s => sum s ?_) (exp_series_hasSum_exp' (𝕂 := ℂ) x)
    (exp_series_hasSum_exp' (𝕂 := ℂ) y)
  intro i
  have e : Pair D u (x^i) (y^i) := by
    induction i with
    | zero => rw [pow_zero,pow_zero]; exact unit
    | succ i ih => rw [pow_succ,pow_succ]; exact ih.mul h
  exact e.smul _

variable [PartialOrder A] [StarOrderedRing A] (τ : FaithfulTracialState A)
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)

theorem Pair.distance (h : Pair D u x y) (k : Pair D u z w)
    (tr : ∀ {a b}, Paired D u a b → τ.positiveMap b = τ.positiveMap a) :
    dist (J y) (J w) = dist (J x) (J z) := by
  obtain ⟨a,b,e,ha,hb⟩ := (h.sub k).seq
  have ct := traceHilbertInclusion_continuous _ (faithfulTraceOfState_continuous τ)
  have eq (n : ℕ) : ‖J (b n)‖ = ‖J (a n)‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← RotationCauchy.sq,← RotationCauchy.sq]
    exact congrArg Complex.re (tr ((e n).star_pair.mul (e n)))
  rw [dist_eq_norm,dist_eq_norm,← map_sub,← map_sub]
  exact tendsto_nhds_unique (((ct.tendsto _).comp hb).norm.congr'
    (Eventually.of_forall eq)) ((ct.tendsto _).comp ha).norm

end
end Microstates.NormPair
