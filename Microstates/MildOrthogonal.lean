import Microstates.MildDamping
import CStarAbsorption.TraceCoreDensity

namespace Microstates.MildOrthogonal
open CStarAbsorption BlockProduct BlockPast SplitRefinement NormedSpace MildDamping FreeConjugation
open scoped ComplexOrder
noncomputable section
variable {A I : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A)
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)

def partialU (X : ℕ → A) := product (fun i => exp (X i))

def term (X : ℕ → A) (a : ℝ) (z : ℕ → ℂ) (i : ℕ) :=
  z i • (remainder τ (X i) a * partialU X i)

theorem orthogonal (D : Option I → StarSubalgebra ℂ A)
    (hf : Free τ.positiveMap.toLinearMap D) (b : ℕ → Set (Option I))
    (hd : Pairwise (fun i j => Disjoint (b i) (b j)))
    (X : ℕ → A) (hx : ∀ i, X i ∈ block τ D (b i)) (hz : ∀ i, τ.positiveMap (X i) = 0)
    (a : ℝ) (z : ℕ → ℂ) {i j : ℕ} (hij : i < j) :
    inner ℂ (J (term τ X a z i)) (J (term τ X a z j)) = 0 := by
  let past (n : ℕ) := {k | ∃ l < n, k ∈ b l}
  have hU (n : ℕ) : partialU X n ∈ block τ D (past n) :=
    before τ D (fun k => exp (X k)) b n (fun k _ => exponential τ D (hx k))
  have hr (n : ℕ) : remainder τ (X n) a ∈ block τ D (b n) :=
    sub_mem (sub_mem (exponential τ D (hx n))
      ((block τ D (b n)).smul_mem (block τ D (b n)).one_mem _))
      ((block τ D (b n)).smul_mem (hx n) _)
  have hi : term τ X a z i ∈ block τ D (past j) := by
    apply (block τ D (past j)).smul_mem
    refine mul_mem (BlockPast.mono τ D (r := past j) (fun k hk => ⟨i,hij,hk⟩) (hr i))
      (BlockPast.mono τ D (r := past j) ?_ (hU i))
    rintro k ⟨l,hl,hk⟩
    exact ⟨l,hl.trans hij,hk⟩
  have sep : Disjoint (b j) (past j) := by
    apply Set.disjoint_left.mpr
    rintro k hk ⟨l,hl,hk'⟩
    exact Set.disjoint_left.mp (hd hl.ne') hk hk'
  rw [traceHilbertInclusion_inner]
  change τ.positiveMap (star (term τ X a z i) *
    (z j • (remainder τ (X j) a * partialU X j))) = 0
  rw [mul_smul_comm,map_smul,τ.tracial, mul_assoc,
    BlockPast.factor τ D hf sep (hr j) (mul_mem (hU j) (star_mem hi)),
    centered τ (hz j),zero_mul,smul_zero]

theorem pythagoras {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Y : ℕ → H) (ho : ∀ i j, i < j → inner ℂ (Y i) (Y j) = 0) (n : ℕ) :
    ‖∑ i ∈ Finset.range n, Y i‖^2 = ∑ i ∈ Finset.range n, ‖Y i‖^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : inner ℂ (∑ i ∈ Finset.range n, Y i) (Y n) = 0 := by
      rw [sum_inner]
      exact Finset.sum_eq_zero fun i hi => ho i n (Finset.mem_range.mp hi)
    rw [Finset.sum_range_succ,Finset.sum_range_succ,sq,norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ e,← sq,← sq,ih]

def embedding : A →L[ℂ] TraceHilbert (faithfulTraceOfState τ) :=
  ⟨J,traceHilbertInclusion_continuous _ (faithfulTraceOfState_continuous τ)⟩

end
end Microstates.MildOrthogonal
