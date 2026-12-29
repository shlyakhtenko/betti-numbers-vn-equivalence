import Microstates.MatrixPersistence

namespace Microstates.MatrixAssembly
open MatrixRow MatrixEdge EdgeShift MatrixFrame MatrixPersistence Repack CStarAbsorption
open scoped ComplexOrder Classical
noncomputable section
variable {A I : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]
    (τ : FaithfulTracialState A) (D : StarSubalgebra ℂ A) (p : I → A) (o : I → I)

structure Link (i : I) (v : A) : Prop where
  left : v*star v = p (o i)
  right : star v*v = p i
  target : p (o i)*v = v
  source : v*p i = v

structure Stage (s : Finset I) (B : StarSubalgebra ℂ A) (v : I → A) : Prop where
  frame : Frame τ B
  inc : D ≤ B
  mini : ∀ i, Minimal B (p (o i))
  iso : ∀ i, o i ≠ i → i ∉ s → Isolated B (p i)
  links : ∀ i ∈ s, Link p o i (v i) ∧ v i ∈ B
  gen : ∀ M : StarSubalgebra ℂ A, D ≤ M → (∀ i ∈ s, v i ∈ M) → B ≤ M

theorem construct (complete : WickLimit.Complete τ) (fr : Frame τ D) (h : Blocks p)
    (mem : ∀ i, p i ∈ D) (iso : ∀ i, Isolated D (p i))
    (ne : ∀ i, p i ≠ 0) (root : ∀ i, o (o i) = o i)
    (eq : ∀ i, τ.positiveMap (p (o i)) = τ.positiveMap (p i))
    (s : Finset I) (hs : ∀ i ∈ s, o i ≠ i) :
    ∃ B v, Stage τ D p o s B v := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨D,p,fr,le_rfl,?_,fun i _ _ => iso i,by simp,fun _ a _ => a⟩
    intro i b hb
    obtain ⟨z,e⟩ := iso (o i) b hb
    exact ⟨z,by rw [e,smul_mul_assoc,h.idem]⟩
  | @insert i s hi ih =>
    obtain ⟨B,v,b⟩ := ih (fun j hj => hs j (Finset.mem_insert_of_mem hj))
    have ni := hs i (Finset.mem_insert_self _ _)
    have pair : Pair (p (o i)) (p i) :=
      ⟨h.idem _,h.idem _,h.orth _ _ ni,h.orth _ _ ni.symm,h.adj _,h.adj _⟩
    have fresh := b.iso i ni hi
    have old := b.inc (mem (o i))
    obtain ⟨u,l,r,t,a,_,g⟩ := attach τ complete b.frame pair old
      (b.inc (mem i)) (eq i) (ne _) (b.mini i) fresh
    have sub : B ≤ extend B u := fun _ hx => StarAlgebra.subset_adjoin ℂ _ (Or.inr hx)
    have ui : u ∈ extend B u := StarAlgebra.subset_adjoin ℂ _ (Set.mem_insert _ _)
    have diff (j : I) : o j ≠ i := by
      intro e; apply ni; rw [← e,root]
    let w := Function.update v i u
    have wi : w i = u := Function.update_self ..
    have wj (j : I) (hj : j ∈ s) : w j = v j :=
      Function.update_of_ne (show j ≠ i from by rintro rfl; contradiction) _ _
    refine ⟨extend B u,w,g,b.inc.trans sub,?_,?_,?_,?_⟩
    · intro j
      exact minimal pair (b.mini j) fresh old (h.orth _ _ (diff j))
        (h.orth _ _ (diff j).symm) l t a
    · intro j nj hj
      simp only [Finset.mem_insert,not_or] at hj
      obtain ⟨d,k⟩ := hj
      have d' : j ≠ o i := by intro e;apply nj;rw [e,root]
      exact isolated pair (b.iso j nj k) (h.orth _ _ d') (h.orth _ _ d) t a
    · intro j hj
      rcases Finset.mem_insert.mp hj with e | k
      · subst j;rw [wi];exact ⟨⟨l,r,t,a⟩,ui⟩
      · rw [wj j k];exact ⟨(b.links j k).1,sub (b.links j k).2⟩
    · intro M m z
      apply StarAlgebra.adjoin_le
      apply Set.insert_subset
      · rw [← wi];exact z i (Finset.mem_insert_self _ _)
      · apply b.gen M m
        intro j hj
        rw [← wj j hj];exact z j (Finset.mem_insert_of_mem hj)

theorem assemble [Fintype I] (complete : WickLimit.Complete τ) (fr : Frame τ D)
    (h : Blocks p) (mem : ∀ i, p i ∈ D) (iso : ∀ i, Isolated D (p i))
    (ne : ∀ i, p i ≠ 0) (root : ∀ i, o (o i) = o i)
    (eq : ∀ i, τ.positiveMap (p (o i)) = τ.positiveMap (p i)) :
    ∃ (B : StarSubalgebra ℂ A) (v : I → A), Frame τ B ∧ D ≤ B ∧
      (∀ i, Link p o i (v i) ∧ v i ∈ B) ∧ (∀ i, o i = i → v i = p i) ∧
      ∀ M : StarSubalgebra ℂ A, D ≤ M → (∀ i, v i ∈ M) → B ≤ M := by
  let s := Finset.univ.filter (fun i => o i ≠ i)
  have e (i : I) : i ∈ s ↔ o i ≠ i := by simp [s]
  obtain ⟨B,v,b⟩ := construct τ D p o complete fr h mem iso ne root eq s
    (fun i hi => (e i).mp hi)
  refine ⟨B,fun i => if o i = i then p i else v i,b.frame,b.inc,?_,?_,?_⟩
  · intro i
    dsimp only
    split
    · next r =>
      refine ⟨?_,b.inc (mem _)⟩
      constructor <;> simp [r,h.adj,h.idem]
    · next r => exact b.links i ((e i).mpr r)
  · intro i hi;exact if_pos hi
  · intro M m k
    apply b.gen M m
    intro i hi
    simpa only [if_neg ((e i).mp hi)] using k i

end
end Microstates.MatrixAssembly
