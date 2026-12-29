import Microstates.FieldClosure
import Microstates.WickOutput

namespace Microstates.FieldJet
open CStarAbsorption FreeConjugation WickChain Filter Topology FieldSeries FieldClosure CutJet
open scoped ComplexOrder InnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000
variable {I A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A) {D : Option I → StarSubalgebra ℂ A} {S : I → A}
    (hf : Free τ.positiveMap.toLinearMap D) (hs : ∀ j, S j ∈ D (some j))
    (hw : ∀ j, Standard τ.positiveMap.toLinearMap (S j)) (ha : ∀ j, IsSelfAdjoint (S j))
    (v : ℕ → Space I) (ho : Orthonormal ℝ v)
local notation "t" => (τ.positiveMap)
local notation "X" => (FieldSeries.map τ hf hs hw ha)

include ho in
theorem cov (n m : ℕ) :
    HasSum (fun i => (v n i : ℂ) * (v m i : ℂ)) (if n = m then 1 else 0 : ℂ) := by
  have h := lp.hasSum_inner (𝕜 := ℝ) (v n) (v m)
  rw [orthonormal_iff_ite.mp ho n m] at h
  simpa [Real.inner_apply,mul_comm,apply_ite Complex.ofReal] using h.ofReal

include ho in
theorem action {x : A} {d : Cuts A}
    (p : Jet (D none : Set A) (fun i => X (v i)) (CutCovariance.scalar τ.positiveMap.toLinearMap) x d)
    (y : A) (b : I → A) (hb : ∀ i, (y,b i) ∈ P τ D S i) :
    ∃ z : I → A, (∀ i, (x*y,x*b i + z i) ∈ P τ D S i) ∧
      ∀ n a, HasSum (fun i => (v n i : ℂ) * t (a * z i)) (d n a y) := by
  induction p generalizing y b with
  | base h =>
    refine ⟨fun _ => 0,fun i => by simpa using FieldClosure.base τ (hb i) h,?_⟩
    intro n a
    simp
  | letter m =>
    refine ⟨fun i => (v m i : ℂ) • t y • (1 : A),
      fun i => FieldClosure.field τ hf hs hw ha (hb i) (v m),?_⟩
    intro n a
    have h := (cov v ho n m).mul_right (t y * t a)
    simp only [atom,CutCovariance.scalar,mul_smul_comm,mul_one,map_smul,smul_eq_mul]
    split_ifs with e
    · simpa only [if_pos e,one_mul,mul_assoc,mul_comm (t y) (t a)] using h
    simpa only [if_neg e,zero_mul,mul_assoc] using h
  | add _ _ l r =>
    obtain ⟨z,hz,hl⟩ := l y b hb
    obtain ⟨w,hw',hr⟩ := r y b hb
    refine ⟨fun i => z i + w i,fun i => ?_,fun n a => ?_⟩
    · simpa only [Prod.mk_add_mk,add_mul,add_add_add_comm] using (P τ D S i).add_mem (hz i) (hw' i)
    simpa only [mul_add,map_add] using (hl n a).add (hr n a)
  | sub _ _ l r =>
    obtain ⟨z,hz,hl⟩ := l y b hb
    obtain ⟨w,hw',hr⟩ := r y b hb
    refine ⟨fun i => z i - w i,fun i => ?_,fun n a => ?_⟩
    · simpa only [Prod.mk_sub_mk,sub_mul,add_sub_add_comm] using (P τ D S i).sub_mem (hz i) (hw' i)
    simpa only [mul_sub,map_sub] using (hl n a).sub (hr n a)
  | smul c _ ih =>
    obtain ⟨z,hz,hl⟩ := ih y b hb
    refine ⟨fun i => c • z i,fun i => ?_,fun n a => ?_⟩
    · simpa only [Prod.smul_mk,smul_mul_assoc,smul_add] using (P τ D S i).smul_mem c (hz i)
    simpa only [mul_smul_comm,map_smul] using (hl n a).const_smul c
  | @mul x u d e _ _ l r =>
    obtain ⟨w,hw',hr⟩ := r y b hb
    obtain ⟨z,hz,hl⟩ := l _ _ hw'
    refine ⟨fun i => z i + x*w i,fun i => ?_,fun n a => ?_⟩
    · simpa only [mul_add,mul_assoc,add_assoc,add_comm (x*w i)] using hz i
    simpa only [mul_add,map_add,mul_assoc,prod] using (hl n a).add (hr n (a*x))

include ho in
theorem law : Law τ.positiveMap.toLinearMap (D none : Set A) (fun i => X (v i))
    (CutCovariance.scalar τ.positiveMap.toLinearMap) := by
  intro x d p n
  obtain ⟨z,hz,hd⟩ := action τ hf hs hw ha v ho p 1 (fun _ => 0)
    (FieldClosure.vac τ D S)
  have h (i : I) : t (S i * x) = t (z i) := by
    apply FieldClosure.trace τ hf hs hw
    simpa using hz i
  have hs' := (FieldSeries.hasSum τ hf hs hw ha (v n)).mul_right x
  let T : A →L[ℂ] ℂ := ⟨τ.positiveMap.toLinearMap,map_continuous τ.positiveMap⟩
  have k := hs'.map T T.continuous
  apply HasSum.unique _ (hd n 1)
  change HasSum (fun i => t ((v n i • S i) * x)) (t (X (v n) * x)) at k
  simpa only [one_mul,smul_mul_assoc,← Complex.coe_smul,map_smul,smul_eq_mul,h] using k

include ho in
theorem free : Free τ.positiveMap.toLinearMap (WickSpan.sides (D none) (fun i => X (v i))) :=
  WickOutput.free τ.normalized τ.tracial
    (fun n => (FieldSeries.symmetric τ hf hs hw ha (v n)).star_eq) (law τ hf hs hw ha v ho)

end
end Microstates.FieldJet
