import Microstates.EntryTransport

namespace Microstates.EntryLaw
open ProjectionCorner EntryPair CornerTrace CutJet CutCovariance CStarAbsorption EntryCuts
  EntryTransport
open scoped ComplexOrder
noncomputable section
variable {A I : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {s : Support A} {B : StarSubalgebra ℂ A} {u : I → A} (h : Units s B u)
  (τ : FaithfulTracialState A) (X : ℕ → A) (e : ℕ ≃ ℕ × I × I)
local notation "t" => τ.positiveMap
local notation "c" => (scale s τ : ℂ)

theorem transfer (hp : s.p ∈ B) {x d}
    (j : Jet (CornerJet.base s B hp) (family h τ X e)
      (scalar (state s τ).positiveMap.toLinearMap) x d) :
    Rel (B := B) (u := u) τ X e x d := by
  induction j with
  | base hx => exact ⟨0,.base hx,by intros; simp [readCut,sample]⟩
  | letter m => exact letter h τ X e m
  | add _ _ ih ik =>
    obtain ⟨w,a,p⟩ := ih
    obtain ⟨v,b,q⟩ := ik
    refine ⟨_,.add a b,fun n y z => ?_⟩
    rw [Pi.add_apply,Pi.add_apply,Pi.add_apply,mul_add,← p,← q]
    simp [readCut,sample]; ring
  | sub _ _ ih ik =>
    obtain ⟨w,a,p⟩ := ih
    obtain ⟨v,b,q⟩ := ik
    refine ⟨_,.sub a b,fun n y z => ?_⟩
    rw [Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,mul_sub,← p,← q]
    simp [readCut,sample]; ring
  | smul k _ ih =>
    obtain ⟨w,a,p⟩ := ih
    refine ⟨_,.smul k a,fun n y z => ?_⟩
    rw [Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,mul_left_comm _ k,← p]
    simp [readCut,sample]; ring
  | mul _ _ ih ik =>
    obtain ⟨w,a,p⟩ := ih
    obtain ⟨v,b,q⟩ := ik
    refine ⟨_,.mul a b,fun n y z => ?_⟩
    rw [readCut,EntryCuts.product]
    simp only [prod,mul_add,← p,← q,readCut]

omit [StarOrderedRing A] in
theorem test (L : Law τ.positiveMap.toLinearMap B X (scalar τ.positiveMap.toLinearMap))
    (m : ℕ) (i j : I) (x : space s) (w : Cuts A)
    (hx : Jet B X (scalar τ.positiveMap.toLinearMap) x.val w) :
    t ((entry h i j (X m)).val*x.val) = w m (star (u j)) (u i) := by
  have eq := L (Jet.mul (Jet.mul (Jet.base (B.star_mem' (h.mem j))) hx)
    (Jet.base (h.mem i))) m
  change t (u i*X m*star (u j)*x.val) = _
  rw [mul_assoc (u i),mul_assoc (u i),τ.tracial (u i)]
  simpa [prod,mul_assoc] using eq

theorem law (hp : s.p ∈ B)
    (L : Law τ.positiveMap.toLinearMap B X (scalar τ.positiveMap.toLinearMap)) :
    Law (state s τ).positiveMap.toLinearMap (CornerJet.base s B hp)
      (family h τ X e) (scalar (state s τ).positiveMap.toLinearMap) := by
  intro x d j n
  obtain ⟨w,hw,r⟩ := transfer h τ X e hp j
  have g := r n 1 1
  have q (i) : star (u i)*s.p = star (u i) := by rw [← s.adj,← star_mul,h.supp]
  change a*w (e n).1 (star (u (e n).2.2)*s.p) (s.p*u (e n).2.1) +
    b*w (e n).1 (star (u (e n).2.1)*s.p) (s.p*u (e n).2.2) = _ at g
  simp only [q,h.supp] at g
  apply mul_left_cancel₀ (positive s τ).ne'
  change t s.p * (state s τ).positiveMap (family h τ X e n*x) = _
  rw [← restore]
  change t ((c⁻¹ • (a • (entry h (e n).2.1 (e n).2.2 (X (e n).1)).val +
    b • (entry h (e n).2.2 (e n).2.1 (X (e n).1)).val))*x.val) = _
  simp only [smul_mul_assoc,add_mul,map_smul,map_add,smul_eq_mul,test h τ X L _ _ _ x w hw]
  rw [g]
  have nz : c ≠ 0 := Complex.ofReal_ne_zero.mpr (scale_pos s τ).ne'
  field_simp

end
end Microstates.EntryLaw
