import Microstates.TimeFuture
import Microstates.GridFuture
import Microstates.CommonRefinement

namespace Microstates.FutureLaw
open CStarAbsorption FreeConjugation TimeFuture CommonRefinement GridFuture Filter
open scoped ComplexOrder
noncomputable section
variable {A I : Type} [CStarAlgebra A]

def eventual (D : Finset ℝ → StarSubalgebra ℂ A) : StarSubalgebra ℂ A where
  carrier := {x | ∀ᶠ f in atTop, x ∈ D f}
  algebraMap_mem' c := Eventually.of_forall fun f => (D f).algebraMap_mem c
  add_mem' := fun ha hb => (Eventually.and ha hb).mono fun _ h => add_mem h.1 h.2
  mul_mem' := fun ha hb => (Eventually.and ha hb).mono fun _ h => mul_mem h.1 h.2
  star_mem' := fun ha => Eventually.mono ha fun _ h => star_mem h

theorem transfer {L : A →ₗ[ℂ] ℂ} {D : Option Unit → StarSubalgebra ℂ A}
    (C : Finset ℝ → Option Unit → StarSubalgebra ℂ A) (hf : ∀ f, Free L (C f))
    (hin : ∀ i, D i ≤ eventual (fun f => C f i)) : Free L D := by
  intro i x hx
  have h : ∀ᶠ f in atTop, Reduced L (C f) i x := by
    induction hx with
    | @single i x hm e =>
      exact Eventually.mono (show ∀ᶠ f in atTop, x ∈ C f i from hin i hm)
        fun _ h => .single h e
    | @cons i j x y hm e ne _ ih =>
      exact ((show ∀ᶠ f in atTop, x ∈ C f i from hin i hm).and ih).mono
        fun _ h => .cons h.1 e ne h.2
  obtain ⟨f,hf'⟩ := h.exists
  exact hf f hf'

theorem mesh (s : ℝ) (f : Finset ℝ) :
    ∃ T : ℕ → ℝ, T 0 = s ∧ Monotone T ∧ ∀ r ∈ f, s ≤ r → r ∈ Set.range T := by
  classical
  let p (r : ℝ) := max (r-s) 0
  obtain ⟨g,hg⟩ := exists_grid (insert 0 (f.image p)) (by simp) (by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact le_rfl
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hx
    exact le_max_right _ _)
  refine ⟨fun n => g.time n + s,by simp [g.zero],fun _ _ h => add_le_add_left (g.mono h) _,?_⟩
  intro r hr he
  obtain ⟨n,hn⟩ := hg (p r) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem p hr))
  exact ⟨n,by simp [hn,p,max_eq_left (sub_nonneg.mpr he)]⟩

variable [PartialOrder A] (τ : FaithfulTracialState A) {W : ℝ → StarSubalgebra ℂ A}
    {S : ℝ → I → A}

theorem free (h : IncrementLaw.Law τ.positiveMap.toLinearMap W S) {s : ℝ} (hs : 0 ≤ s)
    (t : ℝ) : Free τ.positiveMap.toLinearMap (TimeFuture.pair S (W s) s t) := by
  classical
  choose T hz hm hr using mesh s
  apply transfer (fun f => blocks W S (T f))
    (fun f => GridFuture.free τ W S _ h (hm f) (hs.trans (hz f).ge))
  rintro (_|⟨⟩)
  · intro x hx
    refine Eventually.of_forall fun f => ?_
    apply inside W S (T f) (p := none) (by simp [tags])
    change x ∈ W (T f 0)
    rw [hz]
    exact hx
  · apply StarAlgebra.adjoin_le
    rintro x ⟨r,hst,i,rfl⟩
    refine (eventually_ge_atTop ({r} : Finset ℝ)).mono fun f hrf => ?_
    obtain ⟨n,hn⟩ := hr f r (hrf (Finset.mem_singleton_self r)) hst.1
    simpa only [hn,hz] using GridFuture.diff W S (T f) n i

theorem future [StarOrderedRing A] (h : IncrementLaw.Law τ.positiveMap.toLinearMap W S) :
    FutureProjection.Future τ.positiveMap.toLinearMap W (TimePast.W τ S) S :=
  fun s t hs hst => ⟨TimeFuture.pair S (W s) s t,rfl,free τ h hs t,
    TimeFuture.generates τ S _ hs hst,fun _ hr => TimeFuture.mem_inc S hr⟩

end
end Microstates.FutureLaw
