import Microstates.JointRotation

namespace Microstates.PastLaw
open CStarAbsorption FreeConjugation TraceSequence TimeRestriction Filter
open scoped ComplexOrder Topology
noncomputable section
variable {A I K : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A) (D : ℕ → Option K → StarSubalgebra ℂ A)
    (u : ℕ → K → unitary A)

def Pair (x y : A) := ∃ f : ℕ → A, Converges τ f y ∧ ∀ n, Paired (D n) (u n) x (f n)

variable {τ D u} {x y z w : A}

theorem base (hx : ∀ n, x ∈ D n none) : Pair τ D u x x :=
  ⟨_,TraceSequence.const τ x,fun n => Paired.letter (i := none) (hx n)⟩

theorem Pair.adj (h : Pair τ D u x y) : Pair τ D u (star x) (star y) := by
  obtain ⟨f,hf,p⟩ := h
  exact ⟨_,hf.adj,fun n => (p n).star_pair⟩

theorem Pair.add (h : Pair τ D u x y) (k : Pair τ D u z w) : Pair τ D u (x+z) (y+w) := by
  obtain ⟨f,hf,p⟩ := h
  obtain ⟨l,hl,q⟩ := k
  exact ⟨_,hf.add hl,fun n => (p n).add (q n)⟩

theorem Pair.mul (h : Pair τ D u x y) (k : Pair τ D u z w) : Pair τ D u (x*z) (y*w) := by
  obtain ⟨f,hf,p⟩ := h
  obtain ⟨l,hl,q⟩ := k
  exact ⟨_,hf.mul hl,fun n => (p n).mul (q n)⟩

variable (htr : ∀ n a b, Paired (D n) (u n) a b → τ.positiveMap b = τ.positiveMap a)
    {B : StarSubalgebra ℂ A} {X Y : I → A} (hb : ∀ n, B ≤ D n none)
    (hp : ∀ i, Pair τ D u (X i) (Y i))

include htr in
theorem trace (h : Pair τ D u x y) : τ.positiveMap y = τ.positiveMap x := by
  obtain ⟨f,hf,p⟩ := h
  apply tendsto_nhds_unique hf.trace
  exact tendsto_const_nhds.congr' (Eventually.of_forall fun n => (htr n _ _ (p n)).symm)

include hb hp in
theorem lift (i : Option I) (hy : y ∈ sides B Y i) :
    ∃ x ∈ sides B X i, Pair τ D u x y := by
  cases i with
  | none => exact ⟨y,hy,base (fun n => hb n hy)⟩
  | some i =>
    simp only [sides] at hy ⊢
    induction hy using StarAlgebra.adjoin_induction with
    | mem a h =>
      obtain rfl := Set.mem_singleton_iff.mp h
      exact ⟨X i,StarAlgebra.subset_adjoin ℂ {X i} (Set.mem_singleton _),hp i⟩
    | algebraMap r => exact ⟨_,StarSubalgebra.algebraMap_mem _ r,
        base (fun n => (D n none).algebraMap_mem r)⟩
    | star _ _ h =>
      obtain ⟨a,ha,e⟩ := h
      exact ⟨_,star_mem ha,e.adj⟩
    | add _ _ _ _ h k =>
      obtain ⟨a,ha,e⟩ := h
      obtain ⟨b,hb,d⟩ := k
      exact ⟨_,add_mem ha hb,e.add d⟩
    | mul _ _ _ _ h k =>
      obtain ⟨a,ha,e⟩ := h
      obtain ⟨b,hb,d⟩ := k
      exact ⟨_,mul_mem ha hb,e.mul d⟩

include hb hp htr in
theorem free (hf : Free τ.positiveMap.toLinearMap (sides B X)) :
    Free τ.positiveMap.toLinearMap (sides B Y) := by
  intro i y hy
  suffices ∃ x, Reduced τ.positiveMap.toLinearMap (sides B X) i x ∧ Pair τ D u x y by
    obtain ⟨x,hx,p⟩ := this
    exact (trace htr p).trans (hf hx)
  induction hy with
  | single hm he =>
    obtain ⟨a,ha,p⟩ := lift hb hp _ hm
    exact ⟨a,.single ha ((trace htr p).symm.trans he),p⟩
  | cons hm he ne _ ih =>
    obtain ⟨a,ha,p⟩ := lift hb hp _ hm
    obtain ⟨b,hb,q⟩ := ih
    exact ⟨_,.cons ha ((trace htr p).symm.trans he) ne hb,p.mul q⟩

end
end Microstates.PastLaw
