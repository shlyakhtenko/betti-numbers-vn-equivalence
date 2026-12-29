import Microstates.FinitePast

namespace Microstates.PastEndpoints
open FinitePast
open scoped Classical
noncomputable section
variable (u : Finset ℝ)

def prev (s : u) : ℝ :=
  (insert 0 (u.filter (· < (s:ℝ)))).max' (Finset.insert_nonempty _ _)

theorem lower (s : u) : 0 ≤ prev u s :=
  Finset.le_max' _ _ (Finset.mem_insert_self _ _)

theorem casesPrev (s : u) : prev u s = 0 ∨ prev u s ∈ u ∧ prev u s < s.val :=
  (Finset.mem_insert.mp (Finset.max'_mem _ (Finset.insert_nonempty _ _))).imp_right
    Finset.mem_filter.mp

theorem le {s t : u} (h : s < t) : s.val ≤ prev u t :=
  Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨s.property,h⟩))

theorem lt {a : ℝ} (hu : (↑u : Set ℝ) ⊆ Set.Ioc 0 a) (s : u) : prev u s < s.val := by
  rcases casesPrev u s with h|h
  · rw [h]; exact (hu s.property).1
  exact h.2

theorem past {A I : Type} [CStarAlgebra A] (S : ℝ → I → A) (hz : ∀ i, S 0 i = 0)
    (B : StarSubalgebra ℂ A) (h : ∀ (s : u) i, S s.val i - S (prev u s) i ∈ B) :
    alg S u ≤ B := by
  apply StarAlgebra.adjoin_le
  rintro _ ⟨r,hr,i,rfl⟩
  suffices ∀ s : u, S s.val i ∈ B from this ⟨r,hr⟩
  intro s
  have wf : WellFounded ((· < ·) : (↥u) → (↥u) → Prop) := wellFounded_lt
  induction s using wf.induction with
  | h s ih =>
    have he : S (prev u s) i ∈ B := by
      rcases casesPrev u s with e|⟨e,d⟩
      · rw [e,hz]; exact B.zero_mem
      exact ih ⟨_,e⟩ d
    simpa using B.add_mem (h s i) he

end
end Microstates.PastEndpoints
