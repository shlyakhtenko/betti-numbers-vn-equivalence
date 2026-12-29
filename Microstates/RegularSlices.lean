import Microstates.CyclicRoot
import Microstates.CyclicSlices

namespace Microstates.RegularSlices
open CStarAbsorption Complementation StageIdentification CanonicalTrace Multiplicative
  CyclicRoot CopyDensity MomentClosure StageTests
open scoped ComplexOrder Classical
noncomputable section
attribute [-instance] groupOperatorStarOrderedRing groupOperatorSpectralOrder
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)
variable {G : Type} [Group G] (g : G) (d : G →* Z) (hd : d g = gen)
    (n : ℕ) [NeZero n]
set_option maxHeartbeats 2200000

include hd in
theorem existsUnit : ∃ v : unitary (Alg G), v^n = 1 ∧
    ∀ k : ℕ, 0 < k → k < n → (state G).positiveMap (v.val ^ k) = 0 := by
  let f := zpowersHom G (g^n)
  obtain ⟨θ,_,ht,hθ⟩ := SubgroupCopy.embedding f (inject g d hd n)
  obtain ⟨u,hu⟩ := root n
  let a := (regular G g).val
  let U := Set.range (eval (units θ))
  have dense (x : Alg Z) : θ x ∈ close (state G) U := by
    intro ε he
    obtain ⟨c,hc⟩ := CopyDensity.total (state G) θ ht (Set.Subset.refl _) (θ x) ⟨x,rfl⟩ ε he
    exact ⟨_,⟨c,rfl⟩,hc⟩
  have rep (i : Z) : (units θ i).val = (regular G (f i)).val := hθ i
  have hcomm : Commute a (θ u.val) := by
    apply commuteClosure (state G) (dense u.val)
    rintro _ ⟨c,rfl⟩
    change a * eval (units θ) c = eval (units θ) c * a
    simp only [eval,Finsupp.sum,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,rep]
    apply Finset.sum_congr rfl
    intro i _
    have h : Commute g (f i) := ((Commute.refl g).pow_right n).zpow_right i.toAdd
    exact congrArg (fun x => c i • x)
      (congrArg Subtype.val (show regular G g * regular G (f i) = regular G (f i) * regular G g by
        rw [← map_mul,← map_mul,h.eq]))
  let b : unitary (Alg G) := ⟨θ u.val,by
    constructor <;> rw [← map_star,← map_mul] <;> simp [u.property.1,u.property.2]⟩
  let v := regular G g * b
  have eq (k : ℕ) : v.val ^ k = (regular G (g^k)).val * θ (u.val^k) := by
    change (a * θ u.val)^k = _
    rw [hcomm.mul_pow,map_pow,map_pow]
    rfl
  refine ⟨v,Subtype.ext ?_,?_⟩
  · change v.val ^ n = (1 : Alg G)
    rw [eq,hu,hθ]
    have e : f gen⁻¹ = (g^n)⁻¹ := by simp [f,gen]
    rw [e,map_inv]
    exact (regular G (g^n)).property.2
  · intro k hk hn
    rw [eq]
    apply MomentClosure.test (state G) (dense _)
    rintro _ ⟨c,rfl⟩
    simp only [eval,Finsupp.sum,Finset.mul_sum,mul_smul_comm,rep,map_sum,map_smul]
    apply Finset.sum_eq_zero
    intro i _
    have he : (regular G (g^k)).val * (regular G (f i)).val =
        (regular G (g^k * f i)).val := by rw [map_mul]; rfl
    rw [he,character,if_neg (outside g d hd n k hk hn i),smul_zero]

include hd in
theorem slices (I : Type) [Fintype I] [Nonempty I] :
    Nonempty (CyclicSlices.Partition (state G).positiveMap.toLinearMap I) := by
  obtain ⟨u,hu,h⟩ := existsUnit g d hd (Fintype.card I)
  exact CyclicSlices.partition _ (state G).normalized I u hu h

end
end Microstates.RegularSlices
