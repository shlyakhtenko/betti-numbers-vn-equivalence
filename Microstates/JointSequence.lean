import Microstates.JointExtension
import Microstates.CartesianTuple
import Microstates.NearModels

namespace Microstates.JointSequence
open MatrixTuple MicrostateProfile UniformLift Filter Topology JointTrace
  TracialAction PolynomialModel OrbitInvariant JointExtension
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {φ : A →ₚ[ℂ] ℂ} {m n : ℕ} {X : Fin n → A} {Y : Fin m → A}
  {M : ℕ → ℕ}

structure Good (D : Subalgebra ℂ (Pair A M)) (τ : A →ₗ[ℂ] ℂ) : Prop where
  moments : traceLimit D τ atTop
  adj : ∀ z ∈ D, star z ∈ D
  bound : ∀ z ∈ D, ∃ C : ℝ, ∀ i, ‖z.2 i‖ ≤ C

def Has (D : Subalgebra ℂ (Pair A M)) (a : A) := ∃ y, paired D a y

def Within (D : Subalgebra ℂ (Pair A M)) (R : ℝ) (a : A) :=
  ∃ y, paired D a y ∧ ∀ k, ‖y k‖ ≤ R

set_option maxHeartbeats 1200000
theorem extract (h1 : φ 1 = 1) (ht : ∀ a b, φ (a*b) = φ (b*a))
    (hx : ∀ i, IsSelfAdjoint (X i)) (hg : Generates φ X)
    (hM : Tendsto M atTop atTop) (x : ∀ k, Space n (M k))
    (hm : ∀ k, x k ∈ microstates φ.toLinearMap X (Jung.cutoff X) (accuracy k) (M k))
    (hy : ∀ j, IsSelfAdjoint (Y j)) :
    ∃ (f : ℕ → ℕ) (D : Subalgebra ℂ (Pair A (M ∘ f))), Tendsto f atTop atTop ∧
      (∀ i, 0 < M (f i)) ∧ Good D φ.toLinearMap ∧
      (∀ i, paired D (X i) (fun k => matrix (x (f k)) i)) ∧ ∀ j, Within D (max (Jung.cutoff X) (Jung.cutoff Y)) (Y j) := by
  let R := max (Jung.cutoff X) (Jung.cutoff Y)
  have hr : 0 ≤ R := le_trans (by norm_num : (0:ℝ) ≤ 16)
    ((Jung.cutoff_ge X).trans (le_max_left _ _))
  have pick (i : ℕ) := ((eventually_join x h1 ht hx hg hM hm hy (le_max_left _ (Jung.cutoff Y))
    (fun j => (Jung.cutoff_lt Y j).trans_le (le_max_right _ _)) (accuracy i)).and
    ((eventually_ge_atTop i).and (hM.eventually (eventually_gt_atTop 0)))).exists
  choose f h hf hn using pick
  choose b hb using h
  let Z := Fin.append X Y
  let z (i : ℕ) : Space (n+m) ((M ∘ f) i) := join (x (f i)) (b i)
  have hi : Improves φ.toLinearMap Z 0 R (M ∘ f) z 0 :=
    improves_of_diagonal fun i => OrbitModel.extend _ _ i hr (hb i)
  have hs (i) : IsSelfAdjoint (Z i) := by
    cases i using Fin.addCases with
    | left j => simpa [Z] using hx j
    | right j => simpa [Z] using hy j
  have hf' := tendsto_atTop_mono hf tendsto_id
  refine ⟨f,model Z 0 z 0,hf',hn,⟨PolynomialModel.limit Z 0 z 0 h1 (hM.comp hf') hi,
    fun _ h => BoundedModel.star_mem hs (fun _ => IsSelfAdjoint.zero _) h,
    fun _ h => BoundedModel.bounded hi h⟩,?_,?_⟩
  · intro i
    simpa only [Z,z,Fin.append_left,first] using PolynomialModel.input Z 0 z 0 (Fin.castAdd m i)
  intro j
  refine ⟨fun k => matrix (b k) j,?_,fun k => ?_⟩
  simpa only [Z,z,Fin.append_right,JointExtension.last] using
    PolynomialModel.input Z 0 z 0 (Fin.natAdd n j)
  simpa only [JointExtension.last] using (hb k).1 (Fin.natAdd n j)

theorem uniform (h1 : φ 1 = 1) (ht : ∀ a b, φ (a*b) = φ (b*a))
    (hx : ∀ i, IsSelfAdjoint (X i)) (hg : Generates φ X)
    {S : Set A} (hs : S.Finite) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (M : ℕ → ℕ), Tendsto M atTop atTop →
    ∀ x : ∀ k, Space n (M k),
    (∀ k, x k ∈ microstates φ.toLinearMap X (Jung.cutoff X) (accuracy k) (M k)) →
    ∃ (f : ℕ → ℕ) (D : Subalgebra ℂ (Pair A (M ∘ f))), Tendsto f atTop atTop ∧
      (∀ i, 0 < M (f i)) ∧ Good D φ.toLinearMap ∧
      (∀ i, paired D (X i) (fun k => matrix (x (f k)) i)) ∧ ∀ a ∈ S, Within D R a := by
  classical
  letI := hs.fintype
  let e := Fintype.equivFin S
  let U := fun i => (e.symm i).val
  let R := max (Jung.cutoff X) (Jung.cutoff (CartesianTuple.tuple U))
  have hr : 0 ≤ R := le_trans (by norm_num : (0:ℝ) ≤ 16)
    ((Jung.cutoff_ge X).trans (le_max_left _ _))
  refine ⟨R+R,add_nonneg hr hr,fun M hM x hm => ?_⟩
  obtain ⟨f,D,hf,hn,hd,hi,hy⟩ := extract h1 ht hx hg hM x hm (CartesianTuple.symmetric U)
  refine ⟨f,D,hf,hn,hd,hi,fun a ha => ?_⟩
  let j := e ⟨a,ha⟩
  obtain ⟨y,hy',by'⟩ := hy (Fin.castAdd _ j)
  obtain ⟨z,hz,bz⟩ := hy (Fin.natAdd _ j)
  have he : CartesianTuple.tuple U (Fin.castAdd _ j) +
      Complex.I • CartesianTuple.tuple U (Fin.natAdd _ j) = a := by
    rw [CartesianTuple.tuple,VelocityPair.recover]
    simp [U,j]
  rw [← he]
  refine ⟨y + Complex.I • z, D.add_mem hy' (D.smul_mem hz Complex.I),fun k => ?_⟩
  simp only [Pi.add_apply,Pi.smul_apply]
  refine (norm_add_le _ _).trans (add_le_add (by' k) ?_)
  rw [norm_smul,Complex.norm_I,one_mul]
  exact bz k

theorem finite (h1 : φ 1 = 1) (ht : ∀ a b, φ (a*b) = φ (b*a))
    (hx : ∀ i, IsSelfAdjoint (X i)) (hg : Generates φ X)
    (hM : Tendsto M atTop atTop) (x : ∀ k, Space n (M k))
    (hm : ∀ k, x k ∈ microstates φ.toLinearMap X (Jung.cutoff X) (accuracy k) (M k))
    {S : Set A} (hs : S.Finite) :
    ∃ (f : ℕ → ℕ) (D : Subalgebra ℂ (Pair A (M ∘ f))), Tendsto f atTop atTop ∧
      (∀ i, 0 < M (f i)) ∧ Good D φ.toLinearMap ∧
      (∀ i, paired D (X i) (fun k => matrix (x (f k)) i)) ∧ ∀ a ∈ S, Has D a := by
  obtain ⟨R,_,h⟩ := uniform h1 ht hx hg hs
  obtain ⟨f,D,hf,hn,hd,hi,hy⟩ := h M hM x hm
  refine ⟨f,D,hf,hn,hd,hi,fun a ha => ?_⟩
  obtain ⟨y,hyp,_⟩ := hy a ha
  exact ⟨y,hyp⟩

end
end Microstates.JointSequence
