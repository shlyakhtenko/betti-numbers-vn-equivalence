import Microstates.MatrixFrame

namespace Microstates.MatrixEdge
open CStarAbsorption FreeConjugation WickChain Repack CutJet CutCovariance
  MatrixFrame MomentClosure BoundedClosure EdgeShift EdgeLaw
open scoped ComplexOrder
noncomputable section
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]
    (τ : FaithfulTracialState A) (B : StarSubalgebra ℂ A)
local notation "t" => τ.positiveMap.toLinearMap

def extend (v : A) := StarAlgebra.adjoin ℂ (insert v (B : Set A))

theorem step (complete : WickLimit.Complete τ) (frame : Frame τ B)
    {p q : A} (h : Pair p q) (hp : p ∈ B) (hq : q ∈ B)
    (equal : τ.positiveMap p = τ.positiveMap q) (ne : p ≠ 0) :
    ∃ v : A, v*star v = p ∧ star v*v = q ∧ p*v = v ∧ v*q = v ∧
      ((∀ b ∈ extend B v, ∃ z : ℂ, p*b*p = z • p) → Frame τ (extend B v)) := by
  obtain ⟨s,law,sa,gen⟩ := frame
  have pos : 0 < τ.positiveMap p := by
    have a : star p*p = p := by rw [h.adjp,h.pp]
    refine lt_of_le_of_ne (τ.positiveMap.map_nonneg (by rw [← a]; exact star_mul_self_nonneg _)) ?_
    intro e
    exact ne (τ.faithful p (by rw [a,e]))
  let c : ℂ := Real.sqrt (τ.positiveMap p).re
  have ac : star c = c := by simp [c]
  have nz : c ≠ 0 := by
    unfold c
    exact_mod_cast (Real.sqrt_pos.mpr (Complex.pos_iff.mp pos).1).ne'
  have eq : c*c = τ.positiveMap p := by
    unfold c
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt (Complex.pos_iff.mp pos).1.le]
    exact Complex.ext rfl (Complex.nonneg_iff.mp pos.le).2
  have cp : c⁻¹*c⁻¹*τ.positiveMap p = 1 := by rw [← eq]; field_simp
  let x := c⁻¹ • edge p q (s 0)
  have L : EdgeBound.Law τ p q x := EdgeCalculus.normalized τ h hp hq law (sa 0)
    (by rw [star_inv₀,ac]) cp (by rw [← equal]; exact cp)
  have a : p*x = x*q := by
    unfold x
    rw [mul_smul_comm,smul_mul_assoc,edge,mul_add,add_mul,← mul_assoc,← mul_assoc,
      h.pp,← mul_assoc p (q*s 0),← mul_assoc p q,h.pq,zero_mul,zero_mul,add_zero,mul_assoc _ q q,h.qq,mul_assoc _ p q,h.pq,
      mul_zero,add_zero]
  have b : q*x = x*p := by
    have k := congrArg star a
    rwa [star_mul,star_mul,L.adj.star_eq,h.adjp,h.adjq,eq_comm] at k
  obtain ⟨v,y,vp,vq,pv,vq',ay,comm,mom,inside,recover⟩ := EdgeUnit.split L a b complete
  refine ⟨v,vp,vq,pv,vq',?_⟩
  intro mini
  let E := enlarged p q B s
  have sub : B ≤ E := fun z hz => StarAlgebra.subset_adjoin ℂ _ (Or.inr hz)
  have hx : x ∈ E := E.smul_mem (StarAlgebra.subset_adjoin ℂ _
    (Set.mem_insert _ _)) _
  obtain ⟨vin,yin⟩ := inside E (sub hp) (sub hq) hx
  obtain ⟨adj,hw,fr,g⟩ := EdgeFamily.split h τ.normalized τ.tracial hp hq sa law
  let D := WickSpan.sides E (tail p q s)
  let G := fun i => algebra τ (D i)
  have free := WickJoint.freeClosure τ D fr
  have inc : extend B v ≤ G none := by
    exact StarAlgebra.adjoin_le (Set.insert_subset vin (fun z hz => BoundedClosure.inc τ E (sub hz)))
  have base : B ≤ extend B v := fun z hz => StarAlgebra.subset_adjoin ℂ _ (Or.inr hz)
  apply MatrixFrame.absorb τ _ G (tail p q s) p y c free inc (base hp) h.pp h.adjp
    mini yin ay comm mom ac eq nz _ hw adj
  · intro M hm m n
    have hv : v ∈ M := hm (StarAlgebra.subset_adjoin ℂ _ (Set.mem_insert _ _))
    have k := recover M (hm (base hp)) hv m
    let N := algebra τ M
    have edgeMem : edge p q (s 0) ∈ N := by
      have z : x ∈ N := k
      simpa only [x,smul_inv_smul₀ nz] using N.smul_mem z c
    have old : B ≤ N := fun z hz => BoundedClosure.inc τ M (hm (base hz))
    have e : E ≤ N := StarAlgebra.adjoin_le (Set.insert_subset edgeMem old)
    have all := (g N old).mpr ⟨e,fun i => BoundedClosure.inc τ M (n i)⟩
    exact fun z => WickJoint.twice τ M (gen N old all z)
  · intro i
    exact BoundedClosure.inc τ (D (some i))
      (StarAlgebra.subset_adjoin ℂ ({tail p q s i} : Set A) rfl)

end
end Microstates.MatrixEdge
