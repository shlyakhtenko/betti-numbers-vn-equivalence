import Microstates.WordAAP

namespace Microstates.LogCore
noncomputable section
variable {A G I : Type*} [CStarAlgebra A] [Group G]
    (u : G →* A) (s : I → A)

def core := StarAlgebra.adjoin ℂ (Set.range u ∪ Set.range s)

def units : G →* core u s :=
  u.codRestrict (core u s).toSubalgebra.toSubsemiring.toSubmonoid
    (fun g => StarAlgebra.subset_adjoin ℂ _ (Or.inl ⟨g,rfl⟩))

def logs (i : I) : core u s := ⟨s i,StarAlgebra.subset_adjoin ℂ _ (Or.inr ⟨i,rfl⟩)⟩

theorem generated (hu : ∀ g, star (u g) = u g⁻¹) (hs : ∀ j, star (s j) = -s j) :
    Algebra.adjoin ℂ (Set.range (units u s) ∪ Set.range (logs u s)) = ⊤ := by
  let B := Algebra.adjoin ℂ (Set.range (units u s) ∪ Set.range (logs u s))
  let f := (core u s).toSubalgebra.val
  have h : Set.range u ∪ Set.range s ⊆ B.map f := by
    rintro _ (⟨g,rfl⟩|⟨i,rfl⟩)
    · exact ⟨units u s g,Algebra.subset_adjoin (Or.inl ⟨g,rfl⟩),rfl⟩
    · exact ⟨logs u s i,Algebra.subset_adjoin (Or.inr ⟨i,rfl⟩),rfl⟩
  have inc : (core u s).toSubalgebra ≤ B.map f := by
    refine Algebra.adjoin_le (s := (Set.range u ∪ Set.range s) ∪ star (Set.range u ∪ Set.range s)) ?_
    refine Set.union_subset h ?_
    intro x hx
    change star x ∈ Set.range u ∪ Set.range s at hx
    rw [← star_star x]
    rcases hx with ⟨g,hg⟩|⟨j,hj⟩
    · rw [← hg,hu]
      exact h (Or.inl ⟨_,rfl⟩)
    · rw [← hj,hs]
      exact (B.map f).neg_mem (h (Or.inr ⟨_,rfl⟩))
  apply top_unique
  intro x _
  obtain ⟨y,hy,e⟩ := inc x.property
  exact (show y = x from Subtype.ext e) ▸ hy

def closed := (core u s).topologicalClosure

instance isClosed : IsClosed (closed u s : Set A) := (core u s).isClosed_topologicalClosure

def liftUnits : G →* closed u s :=
  u.codRestrict (closed u s).toSubalgebra.toSubsemiring.toSubmonoid
    (fun g => (core u s).le_topologicalClosure (units u s g).property)

def liftLogs (i : I) : closed u s :=
  ⟨s i,(core u s).le_topologicalClosure (logs u s i).property⟩

theorem dense :
    DenseRange (core (liftUnits u s) (liftLogs u s)).subtype := by
  let T := core (liftUnits u s) (liftLogs u s)
  let f := (closed u s).subtype
  have h : core u s ≤ T.map f := by
    apply StarAlgebra.adjoin_le
    rintro _ (⟨g,rfl⟩|⟨j,rfl⟩)
    · exact ⟨liftUnits u s g,(units (liftUnits u s) (liftLogs u s) g).property,rfl⟩
    · exact ⟨liftLogs u s j,(logs (liftUnits u s) (liftLogs u s) j).property,rfl⟩
  intro x
  apply Metric.mem_closure_iff.mpr
  intro ε he
  have hx : x.val ∈ closure (core u s : Set A) := x.property
  obtain ⟨y,hy,e⟩ := Metric.mem_closure_iff.mp hx ε he
  obtain ⟨z,hz,rfl⟩ := h hy
  exact ⟨z,⟨⟨z,hz⟩,rfl⟩,e⟩

end
end Microstates.LogCore
