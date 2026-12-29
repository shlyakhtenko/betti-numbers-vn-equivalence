import CStarAbsorption.IncreasingCAAPRecursion
import CStarAbsorption.IncreasingRangeLimit
import CStarAbsorption.IncreasingTargets

/-! The implemented C*-isomorphism obtained from consecutive CAAP along a dense chain. -/
namespace CStarAbsorption
open Filter
open scoped Topology
variable {B : Type*} [CStarAlgebra B]

/-- Construct the limit isomorphism, retaining explicit summable budgets. -/
theorem increasingCAAP_isomorphism_of_budgets [TopologicalSpace.SeparableSpace B]
    (τ : B → ℂ) (hτ : Continuous τ) (N : ℕ → StarSubalgebra ℂ B)
    [∀ n, IsClosed (N n : Set B)] (hN : Monotone N) (Q E : StarSubalgebra ℂ B)
    (h : ∀ n, RelativeNormCAAPWithImplementation (fun x : N (n + 1) => τ x)
      ((N n).comap (N (n + 1)).subtype) (Q.comap (N (n + 1)).subtype)
      (E.comap (N (n + 1)).subtype))
    (F : Set (N 0)) (hF : F.Finite) (a : ℕ → N 0) (ha : DenseRange a)
    (H : ℕ → Set B) (hH : ∀ n, (H n).Finite) (hHm : Monotone H)
    (hHN : ∀ n, H n ⊆ N n) (hHd : Dense (⋃ n, H n))
    (d k : ℕ → ℝ) (hd : Summable d) (hk : Summable k)
    (hdpos : ∀ n, 0 < d n) (hkpos : ∀ n, 0 < k n) :
    ∃ Φ : N 0 ≃⋆ₐ[ℂ] B, ∃ U : B,
      (∀ x, τ (Φ x) = τ x) ∧
      (∀ x : N 0, (x : B) ∈ Q → Φ x = x) ∧
      (∀ x ∈ F, ‖Φ x - (x : B)‖ ≤ ∑' n, d n) ∧
      star U * U = 1 ∧ U * star U = 1 ∧ ‖U - 1‖ ≤ ∑' n, k n ∧
      (∀ x : N 0, (x : B) ∈ E → Φ x = U * x * star U) :=
  match increasingCAAPSequence_exists τ hτ N hN Q E h F hF a H hH hHN d k hdpos hkpos with
  | ⟨s, hs0, hs⟩ =>
    let f : ℕ → N 0 →⋆ₐ[ℂ] B := fun n => (N n).subtype.comp ((s n).map : N 0 →⋆ₐ[ℂ] N n)
    let hb : ∀ n, ‖((s n).unitary : B) - 1‖ ≤ ∑' j, k j := fun n =>
      (show ‖((s n).unitary : B) - 1‖ ≤ ∑ j ∈ Finset.range n, k j from by
        simpa [hs0, initialIncreasingCAAPStage] using
          increasingCAAPSequence_unitary_bound s a H d k hs n).trans
        (Summable.sum_le_tsum (Finset.range n) (fun j _ => (hkpos j).le) hk)
    match persistentControl_implementedEquiv f
      (fun n => isometry_subtype_coe.comp (StarAlgEquiv.isometry (s n).map))
      (fun n => (s n).control) (increasingCAAPSequence_control_mono s a H d k hs)
      d hd (fun n x hx => by
        simpa only [dist_eq_norm, norm_sub_rev] using
          ((hs n).2.2.1 x (Set.mem_insert_of_mem (a n) hx)).le)
      (Set.range a) ha (increasingCAAPSequence_source_control s a H d k hs)
      (⋃ n, H n) hHd (increasingCAAPSequence_target_control s a H hHm d k hs)
      (fun x : N 0 => τ x) τ hτ (fun n => (s n).trace)
      (fun x : N 0 => (x : B)) ((N 0).subtype ⁻¹' (Q : Set B))
      ((N 0).subtype ⁻¹' (E : Set B)) (fun n => (s n).fixed)
      (fun n => ((s n).unitary : B)) (fun n => d n + k n) (hd.add hk)
      (fun n => by simpa only [dist_eq_norm, norm_sub_rev] using (hs n).2.2.2.1.le)
      (fun n => congrArg Subtype.val (Unitary.mem_iff.mp (s n).isUnitary).1)
      (fun n => congrArg Subtype.val (Unitary.mem_iff.mp (s n).isUnitary).2)
      (∑' n, k n) hb (fun n => (s n).implemented) with
    | ⟨Φ, U, _, _, ht, hf, hl, hr, hU, hi, htail⟩ =>
      ⟨Φ, U, ht, hf,
        (fun x hx =>
          let hzero : f 0 x = (x : B) := congrArg
            (fun t : IncreasingCAAPStage τ (N 0) (N 0) Q E => (t.map x : B)) hs0
          show ‖Φ x - (x : B)‖ ≤ ∑' n, d n from
            calc
              ‖Φ x - (x : B)‖ = dist (x : B) (Φ x) := (dist_eq_norm' _ _).symm
              _ = dist (f 0 x) (Φ x) := congrArg (fun b : B => dist b (Φ x)) hzero.symm
              _ ≤ ∑' n, d n := by
                simpa only [Nat.zero_add] using
                  htail 0 x (show x ∈ (s 0).control from hs0.symm ▸ hx)),
        hl, hr, hU, hi⟩

/-- Consecutive implemented CAAP yields arbitrarily close isomorphisms onto the dense union. -/
theorem increasingCAAP_nearby [TopologicalSpace.SeparableSpace B]
    (τ : B → ℂ) (hτ : Continuous τ) (N : ℕ → StarSubalgebra ℂ B)
    [∀ n, IsClosed (N n : Set B)] (hN : Monotone N)
    (hunion : Dense (⋃ n, (N n : Set B))) (Q E : StarSubalgebra ℂ B)
    (h : ∀ n, RelativeNormCAAPWithImplementation (fun x : N (n + 1) => τ x)
      ((N n).comap (N (n + 1)).subtype) (Q.comap (N (n + 1)).subtype)
      (E.comap (N (n + 1)).subtype)) :
    RelativeNormIsomorphismApproxWithImplementation τ (N 0) Q E :=
  fun F hF _ ε κ hε hκ =>
    match TopologicalSpace.exists_dense_seq (N 0),
      increasingFiniteTargets_exists N hN hunion with
    | ⟨a, ha⟩, ⟨H, hH, hHm, hHN, hHd⟩ =>
      match increasingCAAP_isomorphism_of_budgets τ hτ N hN Q E h
        ((N 0).subtype ⁻¹' F) (hF.preimage Subtype.val_injective.injOn) a ha H hH hHm hHN hHd
        (fun n => (ε / 2) / 2 / 2 ^ n) (fun n => (κ / 2) / 2 / 2 ^ n)
        (summable_geometric_two' (ε / 2)) (summable_geometric_two' (κ / 2))
        (fun n => by positivity) (fun n => by positivity) with
      | ⟨Φ, U, ht, hf, hm, hl, hr, hb, hi⟩ =>
        ⟨Φ, U, ht, hf,
          fun x hx => (hm x hx).trans_lt (by
            simpa only [tsum_geometric_two'] using half_lt_self hε),
          hl, hr, hb.trans_lt (by
            simpa only [tsum_geometric_two'] using half_lt_self hκ), hi⟩

/-- Proposition 1.11(2), implemented C*-case, starting at the first level. -/
theorem relativeNormCAAPWithImplementation_increasing_zero [TopologicalSpace.SeparableSpace B]
    (τ : B → ℂ) (hτ : Continuous τ) (N : ℕ → StarSubalgebra ℂ B)
    [∀ n, IsClosed (N n : Set B)] (hN : Monotone N)
    (hunion : Dense (⋃ n, (N n : Set B))) (Q E : StarSubalgebra ℂ B)
    (hQ : Q ≤ N 0) (hE : E ≤ N 0)
    (h : ∀ n, RelativeNormCAAPWithImplementation (fun x : N (n + 1) => τ x)
      ((N n).comap (N (n + 1)).subtype) (Q.comap (N (n + 1)).subtype)
      (E.comap (N (n + 1)).subtype)) :
    RelativeNormCAAPWithImplementation τ (N 0) Q E :=
  relativeNormCAAPWithImplementation_of_nearbyIsomorphisms τ (N 0) Q E hQ hE
    (increasingCAAP_nearby τ hτ N hN hunion Q E h)

/-- Proposition 1.11(2), implemented C*-case at every starting level. -/
theorem relativeNormCAAPWithImplementation_increasing [TopologicalSpace.SeparableSpace B]
    (τ : B → ℂ) (hτ : Continuous τ) (N : ℕ → StarSubalgebra ℂ B)
    [∀ n, IsClosed (N n : Set B)] (hN : Monotone N)
    (hunion : Dense (⋃ n, (N n : Set B))) (Q E : StarSubalgebra ℂ B)
    (hQ : Q ≤ N 0) (hE : E ≤ N 0)
    (h : ∀ n, RelativeNormCAAPWithImplementation (fun x : N (n + 1) => τ x)
      ((N n).comap (N (n + 1)).subtype) (Q.comap (N (n + 1)).subtype)
      (E.comap (N (n + 1)).subtype)) (m : ℕ) :
    RelativeNormCAAPWithImplementation τ (N m) Q E :=
  relativeNormCAAPWithImplementation_increasing_zero τ hτ (fun n => N (m + n))
    (fun _ _ hij => hN (Nat.add_le_add_left hij m))
    (hunion.mono (fun _ hx => match Set.mem_iUnion.mp hx with
      | ⟨j, hj⟩ => Set.mem_iUnion.mpr ⟨j, hN (Nat.le_add_left j m) hj⟩))
    Q E (hQ.trans (hN (Nat.zero_le m))) (hE.trans (hN (Nat.zero_le m)))
    (fun n => h (m + n))

/-- Scalars in a unital subalgebra are precisely the pullback of ambient scalars. -/
theorem subtype_comap_bot (N : StarSubalgebra ℂ B) :
    (⊥ : StarSubalgebra ℂ B).comap N.subtype = ⊥ :=
  SetLike.ext (fun (x : N) =>
    ⟨(fun hx => match StarSubalgebra.mem_bot.mp
        (show (x : B) ∈ (⊥ : StarSubalgebra ℂ B) from hx) with
      | ⟨c, hc⟩ => StarSubalgebra.mem_bot.mpr ⟨c, Subtype.ext hc⟩),
      (fun hx => match StarSubalgebra.mem_bot.mp hx with
      | ⟨c, hc⟩ => show (x : B) ∈ (⊥ : StarSubalgebra ℂ B) from
          StarSubalgebra.mem_bot.mpr ⟨c, congrArg Subtype.val hc⟩)⟩)

/-- Proposition 1.11(2), ordinary C*-case at every starting level. -/
theorem relativeNormCAAP_increasing [TopologicalSpace.SeparableSpace B]
    (τ : B → ℂ) (hτ : Continuous τ) (N : ℕ → StarSubalgebra ℂ B)
    [∀ n, IsClosed (N n : Set B)] (hN : Monotone N)
    (hunion : Dense (⋃ n, (N n : Set B))) (Q : StarSubalgebra ℂ B)
    (hQ : Q ≤ N 0)
    (h : ∀ n, RelativeNormCAAP (fun x : N (n + 1) => τ x)
      ((N n).comap (N (n + 1)).subtype) (Q.comap (N (n + 1)).subtype))
    (m : ℕ) : RelativeNormCAAP τ (N m) Q :=
  let hi := relativeNormCAAPWithImplementation_increasing τ hτ N hN hunion Q ⊥ hQ bot_le
    (fun n => (congrArg
      (fun E' : StarSubalgebra ℂ (N (n + 1)) =>
        RelativeNormCAAPWithImplementation (fun x : N (n + 1) => τ x)
          ((N n).comap (N (n + 1)).subtype) (Q.comap (N (n + 1)).subtype) E')
      (subtype_comap_bot (N (n + 1)))).mpr
        (relativeNormCAAP_withImplementation_bot (fun x : N (n + 1) => τ x)
          ((N n).comap (N (n + 1)).subtype) (Q.comap (N (n + 1)).subtype) (h n))) m
  fun F hF hFN z η ε hη hε =>
    match hi F hF hFN z η ε 1 hη hε zero_lt_one with
    | ⟨α, _, ht, hf, hm, hw, _⟩ => ⟨α, ht, hf, hm, hw⟩

end CStarAbsorption
