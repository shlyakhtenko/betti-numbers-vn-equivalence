import CStarAbsorption.ConcreteGNSEquivalence

/-! Joint concrete C*- and GNS-absorption sequences, with the same implementing unitaries. -/
namespace CStarAbsorption
open Complementation Filter
open scoped Topology
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

structure FreeGroupJointSequence {ι : Type} (i : ι) where
  cstarIso : ℕ → reducedGroupAlgebra (FreeGroup ι) ≃⋆ₐ[ℂ] extensionAlgebra (FreeGroup ι)
  implementing : ℕ → extensionAlgebra (FreeGroup ι)
  trace_preserving : ∀ n a, extensionState (FreeGroup ι) (cstarIso n a) =
    canonicalTrace (FreeGroup ι) a
  cstar_fixed : ∀ n a, reducedInclusion (FreeGroup ι) a ∈ freeGroupFixedCStar i →
    cstarIso n a = reducedInclusion (FreeGroup ι) a
  cstar_tendsto : ∀ a, Tendsto (fun n => cstarIso n a) atTop
    (𝓝 (reducedInclusion (FreeGroup ι) a))
  unitary_identities : ∀ n, star (implementing n) * implementing n = 1 ∧
    implementing n * star (implementing n) = 1
  implementing_tendsto : Tendsto implementing atTop (𝓝 1)
  cstar_inner : ∀ n a, reducedInclusion (FreeGroup ι) a ∈ freeGroupCyclicCStar i →
    cstarIso n a = implementing n * reducedInclusion (FreeGroup ι) a * star (implementing n)
  gnsIso : ℕ → (groupVonNeumannAlgebra (FreeGroup ι)).toStarSubalgebra ≃⋆ₐ[ℂ]
    (operatorBicommutant (extensionAlgebra (FreeGroup ι))).toStarSubalgebra
  gns_spatial : ∀ n T, (gnsIso n T).val =
    (concreteGNSUnitary (FreeGroup ι) (cstarIso n) (trace_preserving n)).conjStarAlgEquiv T.val
  gns_state : ∀ n T, inner ℂ (vacuum (FreeGroup ι)) ((gnsIso n T).val (vacuum (FreeGroup ι))) =
    inner ℂ (groupDelta (1 : FreeGroup ι)) (T.val (groupDelta (1 : FreeGroup ι)))
  extends_cstar : ∀ n a, (gnsIso n
    ⟨a.val, reducedGroupAlgebra_le_vonNeumann (FreeGroup ι) a.property⟩).val = (cstarIso n a).val
  gns_fixed : ∀ n T, T.val ∈ Set.centralizer (Set.centralizer
    (Set.range (fun k : {k : ι // k ≠ i} => leftRegularOperator (FreeGroup.of k.val)))) →
    gnsIso n T = groupVonNeumannInclusion (FreeGroup ι) T
  gns_tendsto : ∀ T, Tendsto (fun n => ‖((gnsIso n T).val -
    (groupVonNeumannInclusion (FreeGroup ι) T).val) (vacuum (FreeGroup ι))‖) atTop (𝓝 0)
  gns_inner : ∀ n T, T.val ∈ Set.centralizer (Set.centralizer
    ({leftRegularOperator (FreeGroup.of i)} : Set _)) →
    (gnsIso n T).val = (implementing n).val *
      (groupVonNeumannInclusion (FreeGroup ι) T).val * star (implementing n).val

noncomputable def freeGroupJointSequence {ι : Type} [DecidableEq ι] [Countable ι]
    (i j : ι) (hij : i ≠ j) : FreeGroupJointSequence i := by
  let H := freeGroup_canonical_isomorphism_sequence i j hij
  let Φ := Classical.choose H
  let HU := Classical.choose_spec H
  let U := Classical.choose HU
  have h := Classical.choose_spec HU
  exact {
    cstarIso := Φ
    implementing := U
    trace_preserving := h.1
    cstar_fixed := h.2.1
    cstar_tendsto := h.2.2.1
    unitary_identities := h.2.2.2.1
    implementing_tendsto := h.2.2.2.2.1
    cstar_inner := h.2.2.2.2.2
    gnsIso := fun n => concreteGroupGNSEquiv (FreeGroup ι) (Φ n) (h.1 n)
    gns_spatial := fun n T => concreteGroupGNSEquiv_apply (FreeGroup ι) (Φ n) (h.1 n) T
    gns_state := fun n T => concreteGroupGNSEquiv_vacuum_state (FreeGroup ι) (Φ n) (h.1 n) T
    extends_cstar := fun n a => concreteGroupGNSEquiv_reduced (FreeGroup ι) (Φ n) (h.1 n) a
    gns_fixed := fun n T hT => freeGroup_GNSEquiv_fixed i (Φ n) (h.1 n) (h.2.1 n) T hT
    gns_tendsto := fun T => concreteGroupGNSEquiv_vacuum_norm_tendsto
      (FreeGroup ι) atTop Φ h.1 h.2.2.1 T
    gns_inner := fun n T hT => freeGroup_GNSEquiv_inner i (Φ n) (h.1 n) (U n)
      (h.2.2.2.1 n) (h.2.2.2.2.2 n) T hT }

theorem freeGroup_joint_sequence_exists {ι : Type} [DecidableEq ι] [Countable ι]
    (i j : ι) (hij : i ≠ j) : Nonempty (FreeGroupJointSequence i) :=
  ⟨freeGroupJointSequence i j hij⟩

noncomputable def finiteRankJointSequence (m : ℕ) :
    FreeGroupJointSequence (0 : Fin (m + 2)) :=
  freeGroupJointSequence (0 : Fin (m + 2)) ⟨1, by omega⟩
    (fun h => Nat.zero_ne_one (congrArg Fin.val h))

theorem jointSequence_implementing_norm_tendsto {ι : Type} {i : ι}
    (d : FreeGroupJointSequence i) :
    Tendsto (fun n => ‖d.implementing n - 1‖) atTop (𝓝 0) := by
  simpa only [sub_self, norm_zero] using (d.implementing_tendsto.sub_const 1).norm

theorem jointSequence_gns_wot_tendsto {ι : Type} {i : ι}
    (d : FreeGroupJointSequence i) (n : ℕ) {I : Type*} {l : Filter I}
    {f : I → (groupVonNeumannAlgebra (FreeGroup ι)).toStarSubalgebra}
    {T : (groupVonNeumannAlgebra (FreeGroup ι)).toStarSubalgebra}
    (h : Tendsto (fun k => ContinuousLinearMapWOT.ofCLM (f k).val) l
      (𝓝 (ContinuousLinearMapWOT.ofCLM T.val))) :
    Tendsto (fun k => ContinuousLinearMapWOT.ofCLM (d.gnsIso n (f k)).val) l
      (𝓝 (ContinuousLinearMapWOT.ofCLM (d.gnsIso n T).val)) := by
  simpa only [d.gns_spatial, spatialWOT] using
    spatialWOT_tendsto (concreteGNSUnitary (FreeGroup ι) (d.cstarIso n)
      (d.trace_preserving n)) h

theorem jointSequence_gns_symm_apply {ι : Type} {i : ι}
    (d : FreeGroupJointSequence i) (n : ℕ)
    (T : (operatorBicommutant (extensionAlgebra (FreeGroup ι))).toStarSubalgebra) :
    ((d.gnsIso n).symm T).val =
      (concreteGNSUnitary (FreeGroup ι) (d.cstarIso n)
        (d.trace_preserving n)).conjStarAlgEquiv.symm T.val := by
  have h := congrArg Subtype.val ((d.gnsIso n).apply_symm_apply T)
  rw [d.gns_spatial] at h
  simpa only [(concreteGNSUnitary (FreeGroup ι) (d.cstarIso n)
    (d.trace_preserving n)).conjStarAlgEquiv.symm_apply_apply] using
    congrArg (concreteGNSUnitary (FreeGroup ι) (d.cstarIso n)
      (d.trace_preserving n)).conjStarAlgEquiv.symm h

theorem jointSequence_gns_symm_wot_tendsto {ι : Type} {i : ι}
    (d : FreeGroupJointSequence i) (n : ℕ) {I : Type*} {l : Filter I}
    {f : I → (operatorBicommutant (extensionAlgebra (FreeGroup ι))).toStarSubalgebra}
    {T : (operatorBicommutant (extensionAlgebra (FreeGroup ι))).toStarSubalgebra}
    (h : Tendsto (fun k => ContinuousLinearMapWOT.ofCLM (f k).val) l
      (𝓝 (ContinuousLinearMapWOT.ofCLM T.val))) :
    Tendsto (fun k => ContinuousLinearMapWOT.ofCLM ((d.gnsIso n).symm (f k)).val) l
      (𝓝 (ContinuousLinearMapWOT.ofCLM ((d.gnsIso n).symm T).val)) := by
  simpa only [jointSequence_gns_symm_apply,
    LinearIsometryEquiv.symm_conjStarAlgEquiv, spatialWOT] using
    spatialWOT_tendsto (concreteGNSUnitary (FreeGroup ι) (d.cstarIso n)
      (d.trace_preserving n)).symm h

end CStarAbsorption
