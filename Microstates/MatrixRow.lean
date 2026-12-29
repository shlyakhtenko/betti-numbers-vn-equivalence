import Microstates.MatrixEdge

namespace Microstates.MatrixRow
open CStarAbsorption EdgeShift MatrixEdge MatrixFrame
open scoped ComplexOrder
noncomputable section
variable {A : Type} [CStarAlgebra A] {B : StarSubalgebra ℂ A} {p q v : A}

def Minimal (B : StarSubalgebra ℂ A) (p : A) :=
  ∀ b ∈ B, ∃ z : ℂ, p*b*p = z • p

def Isolated (B : StarSubalgebra ℂ A) (q : A) :=
  ∀ b ∈ B, ∃ z : ℂ, q*b = z • q

def Row (B : StarSubalgebra ℂ A) (p v y : A) :=
  ∃ b ∈ B, ∃ z : ℂ, y = p*b + z • v

theorem one (B : StarSubalgebra ℂ A) (p v : A) : Row B p v p :=
  ⟨1,B.one_mem,0,by simp⟩

theorem old {y b : A} (iso : Isolated B q) (vq : v*q = v)
    (r : Row B p v y) (hb : b ∈ B) : Row B p v (y*b) := by
  obtain ⟨a,ha,c,rfl⟩ := r
  obtain ⟨d,e⟩ := iso b hb
  have z : v*b = d • v := by
    calc
      _ = v*(q*b) := by rw [← mul_assoc,vq]
      _ = _ := by rw [e,mul_smul_comm,vq]
  exact ⟨a*b,B.mul_mem ha hb,c*d,by rw [add_mul,smul_mul_assoc,z,smul_smul,mul_assoc]⟩

theorem fresh {y : A} (h : Pair p q) (mini : Minimal B p)
    (pv : p*v = v) (vq : v*q = v) (r : Row B p v y) : Row B p v (y*v) := by
  obtain ⟨a,ha,c,rfl⟩ := r
  obtain ⟨d,e⟩ := mini a ha
  have z : p*a*v = d • v := by
    calc
      _ = p*a*p*v := by rw [mul_assoc (p*a),pv]
      _ = _ := by rw [e,smul_mul_assoc,pv]
  have zero : v*v = 0 := by
    calc
      _ = v*q*(p*v) := by rw [vq,pv]
      _ = _ := by rw [mul_assoc,← mul_assoc q,h.qp,zero_mul,mul_zero]
  exact ⟨0,B.zero_mem,d,by rw [add_mul,z,smul_mul_assoc,zero];simp⟩

theorem back {y : A} (h : Pair p q) (iso : Isolated B q)
    (vv : v*star v = p) (vq : v*q = v) (r : Row B p v y) : Row B p v (y*star v) := by
  obtain ⟨a,ha,c,rfl⟩ := r
  obtain ⟨d,e⟩ := iso (star a) (B.star_mem' ha)
  have z : a*q = star d • q := by
    simpa only [star_mul,star_star,h.adjq,star_smul] using congrArg star e
  have eq : q*star v = star v := by simpa only [star_mul,h.adjq] using congrArg star vq
  have zero : p*a*star v = 0 := by
    calc
      _ = p*a*q*star v := by rw [mul_assoc (p*a),eq]
      _ = _ := by rw [mul_assoc p,z,mul_smul_comm,h.pq,smul_zero,zero_mul]
  exact ⟨c • (1:A),B.smul_mem B.one_mem c,0,by
    rw [add_mul,zero,smul_mul_assoc,vv,mul_smul_comm];simp⟩

theorem stays (h : Pair p q) (mini : Minimal B p) (iso : Isolated B q)
    (vv : v*star v = p) (pv : p*v = v) (vq : v*q = v) :
    Minimal (extend B v) p := by
  intro x hx
  change x ∈ (StarAlgebra.adjoin ℂ (insert v (B : Set A))).toSubalgebra.toSubmodule at hx
  rw [StarAlgebra.adjoin_eq_span] at hx
  induction hx using Submodule.span_induction with
  | zero => exact ⟨0,by simp⟩
  | add _ _ _ _ i j =>
    obtain ⟨a,e⟩ := i
    obtain ⟨b,f⟩ := j
    exact ⟨a+b,by rw [mul_add,add_mul,e,f,add_smul]⟩
  | smul c _ _ i =>
    obtain ⟨a,e⟩ := i
    exact ⟨c*a,by rw [mul_smul_comm,smul_mul_assoc,e,smul_smul]⟩
  | mem x hx =>
    have step : ∀ y, Row B p v y → Row B p v (y*x) := by
      induction hx using Submonoid.closure_induction with
      | one => simp
      | mul a b _ _ f g => intro y r;rw [← mul_assoc];exact g _ (f _ r)
      | mem z hz =>
        intro y r
        rcases hz with (rfl | b) | k
        · exact fresh h mini pv vq r
        · exact old iso vq r b
        · have w : star z ∈ insert v (B : Set A) := k
          rcases w with e | b
          · have eq : z = star v := by simpa using congrArg star e
            rw [eq]; exact back h iso vv vq r
          · exact old iso vq r (by simpa using B.star_mem' b)
    obtain ⟨a,ha,c,e⟩ := step p (one B p v)
    obtain ⟨d,f⟩ := mini a ha
    have z : v*p = 0 := by
      calc
        _ = v*q*p := by rw [vq]
        _ = _ := by rw [mul_assoc,h.qp,mul_zero]
    exact ⟨d,by rw [e,add_mul,f,smul_mul_assoc,z,smul_zero,add_zero]⟩

variable [PartialOrder A] [StarOrderedRing A] [Nontrivial A]
theorem attach (τ : FaithfulTracialState A) (complete : WickLimit.Complete τ)
    (frame : Frame τ B) (h : Pair p q) (hp : p ∈ B) (hq : q ∈ B)
    (equal : τ.positiveMap p = τ.positiveMap q) (ne : p ≠ 0)
    (mini : Minimal B p) (iso : Isolated B q) :
    ∃ v : A, v*star v = p ∧ star v*v = q ∧ p*v = v ∧ v*q = v ∧
      Minimal (extend B v) p ∧ Frame τ (extend B v) := by
  obtain ⟨v,a,b,c,d,k⟩ := MatrixEdge.step τ B complete frame h hp hq equal ne
  have m := stays h mini iso a c d
  exact ⟨v,a,b,c,d,m,k m⟩

end
end Microstates.MatrixRow
