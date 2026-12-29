import Microstates.NormPair
import Microstates.TraceGraph
import Microstates.TraceSequence

namespace Microstates.PairTest
open CStarAbsorption FreeConjugation NormPair TraceGraph TraceSequence Filter
open scoped ComplexOrder Topology
noncomputable section
variable {A I : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A) (D : ℕ → Option I → StarSubalgebra ℂ A)
    (u : ℕ → I → unitary A) {S : StarSubalgebra ℂ A} (f : S →⋆ₐ[ℂ] A)
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)

def Test (x : A) := ∃ y : A, Maps f x y ∧ ∃ b : ℕ → A,
  Converges τ b y ∧ ∀ᶠ n in atTop, Pair (D n) (u n) x (b n)

variable {τ D u f} {x z : A}

theorem Test.add (h : Test τ D u f x) (k : Test τ D u f z) :
    Test τ D u f (x+z) := by
  obtain ⟨y,hy,b,hb,p⟩ := h
  obtain ⟨w,hw,d,hd,q⟩ := k
  refine ⟨_,hy.add hw,_,hb.add hd,?_⟩
  filter_upwards [p,q] with n hn kn
  exact hn.add kn

theorem Test.mul (h : Test τ D u f x) (k : Test τ D u f z) :
    Test τ D u f (x*z) := by
  obtain ⟨y,hy,b,hb,p⟩ := h
  obtain ⟨w,hw,d,hd,q⟩ := k
  refine ⟨_,hy.mul hw,_,hb.mul hd,?_⟩
  filter_upwards [p,q] with n hn kn
  exact hn.mul kn

theorem Test.adj (h : Test τ D u f x) : Test τ D u f (star x) := by
  obtain ⟨y,hy,b,hb,p⟩ := h
  refine ⟨_,hy.adj,_,hb.adj,?_⟩
  filter_upwards [p] with n hn
  obtain ⟨a,d,e,ha,hd⟩ := hn.seq
  exact NormPair.pass (fun i => lift (e i).star_pair) ha.star hd.star

theorem span {Y : Set A} (h : ∀ a ∈ Y, Test τ D u f a)
    (hx : x ∈ StarAlgebra.adjoin ℂ Y) : Test τ D u f x := by
  induction hx using StarAlgebra.adjoin_induction with
  | mem a ha => exact h a ha
  | algebraMap r =>
    refine ⟨algebraMap ℂ A r,⟨algebraMap ℂ S r,rfl,f.commutes r⟩,_,
      TraceSequence.const τ _,Eventually.of_forall fun n => ?_⟩
    rw [Algebra.algebraMap_eq_smul_one]
    exact NormPair.unit.smul r
  | star _ _ ih => exact ih.adj
  | add _ _ _ _ a b => exact a.add b
  | mul _ _ _ _ a b => exact a.mul b

end
end Microstates.PairTest
