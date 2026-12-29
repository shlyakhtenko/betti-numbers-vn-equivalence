import CStarAbsorption.VectorAAPStep

/-! Recursive vector-L2 approximation with persistent witnesses and norm-controlled unitaries. -/
namespace CStarAbsorption
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

structure VectorApproximationStage (M : VonNeumannAlgebra H) (Ω : H)
    (N Q E : StarSubalgebra ℂ (H →L[ℂ] H)) where
  map : M.toStarSubalgebra ≃⋆ₐ[ℂ] M.toStarSubalgebra
  unitary : M.toStarSubalgebra
  control : Set M.toStarSubalgebra
  control_finite : control.Finite
  control_subset : ∀ a ∈ control, a.val ∈ N
  normal : OperatorWOTContinuous M.toStarSubalgebra map
  trace : ∀ a, inner ℂ Ω ((map a).val Ω) = inner ℂ Ω (a.val Ω)
  fixed : ∀ a : M.toStarSubalgebra, a.val ∈ Q → map a = a
  unitary_left : star unitary * unitary = 1
  unitary_right : unitary * star unitary = 1
  implemented : ∀ a : M.toStarSubalgebra, a.val ∈ E → map a = unitary * a * star unitary

noncomputable def initialVectorApproximationStage (M : VonNeumannAlgebra H) (Ω : H)
    (N Q E : StarSubalgebra ℂ (H →L[ℂ] H))
    (F : Set M.toStarSubalgebra) (hF : F.Finite) (hFN : ∀ a ∈ F, a.val ∈ N) :
    VectorApproximationStage M Ω N Q E where
  map := StarAlgEquiv.refl
  unitary := 1
  control := F
  control_finite := hF
  control_subset := hFN
  normal := continuous_subtype_val
  trace _ := rfl
  fixed _ _ := rfl
  unitary_left := by simp
  unitary_right := by simp
  implemented _ _ := by simp

def VectorApproximationTransition {M : VonNeumannAlgebra H} {Ω : H}
    {N Q E : StarSubalgebra ℂ (H →L[ℂ] H)}
    (s t : VectorApproximationStage M Ω N Q E) (a z : M.toStarSubalgebra) (d k : ℝ) : Prop :=
  s.control ⊆ t.control ∧ a ∈ t.control ∧
  (∀ b ∈ insert a s.control, ‖((t.map b).val - (s.map b).val) Ω‖ < d) ∧
  ‖t.unitary - s.unitary‖ < k ∧
  ∃ y : M.toStarSubalgebra, y.val ∈ N ∧ y ∈ t.control ∧ ‖((t.map y).val - z.val) Ω‖ < d

theorem vectorApproximationStage_successor (M : VonNeumannAlgebra H) (Ω : H)
    (N Q E : StarSubalgebra ℂ (H →L[ℂ] H))
    (h : RelativeVectorAAPWithImplementation Ω M.toStarSubalgebra N Q E)
    (s : VectorApproximationStage M Ω N Q E) (a z : M.toStarSubalgebra) (ha : a.val ∈ N)
    (d k : ℝ) (hd : 0 < d) (hk : 0 < k) :
    ∃ t : VectorApproximationStage M Ω N Q E, VectorApproximationTransition s t a z d k := by
  obtain ⟨γ, W, hn, ht, hf, hm, ⟨y, hy, he⟩, hWl, hWr, hW, hi⟩ :=
    relativeVectorAAPWithImplementation_step M Ω N Q E h s.map s.unitary s.normal
      s.unitary_left s.unitary_right s.trace s.fixed s.implemented
      (insert a s.control) (s.control_finite.insert a)
      (fun b hb => by rcases hb with rfl | hb; exact ha; exact s.control_subset b hb)
      z d d k hd hd hk
  let t : VectorApproximationStage M Ω N Q E :=
    { map := γ
      unitary := W
      control := insert y (insert a s.control)
      control_finite := (s.control_finite.insert a).insert y
      control_subset := by
        intro b hb
        rcases hb with rfl | rfl | hb
        · exact hy
        · exact ha
        · exact s.control_subset b hb
      normal := hn
      trace := ht
      fixed := hf
      unitary_left := hWl
      unitary_right := hWr
      implemented := hi }
  refine ⟨t, ?_, ?_, hm, hW, y, hy, ?_, he⟩
  · intro b hb
    exact Set.mem_insert_of_mem y (Set.mem_insert_of_mem a hb)
  · exact Set.mem_insert_of_mem y (Set.mem_insert a s.control)
  · exact Set.mem_insert y (insert a s.control)

theorem vectorApproximationSequence_exists (M : VonNeumannAlgebra H) (Ω : H)
    (N Q E : StarSubalgebra ℂ (H →L[ℂ] H))
    (h : RelativeVectorAAPWithImplementation Ω M.toStarSubalgebra N Q E)
    (F : Set M.toStarSubalgebra) (hF : F.Finite) (hFN : ∀ a ∈ F, a.val ∈ N)
    (a z : ℕ → M.toStarSubalgebra) (ha : ∀ n, (a n).val ∈ N)
    (d k : ℕ → ℝ) (hd : ∀ n, 0 < d n) (hk : ∀ n, 0 < k n) :
    ∃ s : ℕ → VectorApproximationStage M Ω N Q E,
      s 0 = initialVectorApproximationStage M Ω N Q E F hF hFN ∧
      ∀ n, VectorApproximationTransition (s n) (s (n + 1)) (a n) (z n) (d n) (k n) := by
  choose next hnext using fun n (s : VectorApproximationStage M Ω N Q E) =>
    vectorApproximationStage_successor M Ω N Q E h s (a n) (z n) (ha n) (d n) (k n)
      (hd n) (hk n)
  let s : ℕ → VectorApproximationStage M Ω N Q E :=
    Nat.rec (initialVectorApproximationStage M Ω N Q E F hF hFN) next
  exact ⟨s, rfl, fun n => hnext n (s n)⟩

theorem vectorApproximationSequence_control_mono {M : VonNeumannAlgebra H} {Ω : H}
    {N Q E : StarSubalgebra ℂ (H →L[ℂ] H)}
    (s : ℕ → VectorApproximationStage M Ω N Q E) (a z : ℕ → M.toStarSubalgebra)
    (d k : ℕ → ℝ)
    (hs : ∀ n, VectorApproximationTransition (s n) (s (n + 1)) (a n) (z n) (d n) (k n)) :
    Monotone (fun n => (s n).control) :=
  monotone_nat_of_le_succ (fun n => (hs n).1)

end CStarAbsorption
