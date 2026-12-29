import Microstates.MatrixRow

namespace Microstates.MatrixPersistence
open MatrixRow MatrixEdge EdgeShift
noncomputable section
variable {A : Type} [CStarAlgebra A] {B : StarSubalgebra ℂ A} {p q v r : A}

theorem isolated (h : Pair p q) (a : Isolated B r) (rp : r*p = 0) (rq : r*q = 0)
    (pv : p*v = v) (vq : v*q = v) : Isolated (extend B v) r := by
  intro x hx
  change x ∈ (StarAlgebra.adjoin ℂ (insert v (B : Set A))).toSubalgebra.toSubmodule at hx
  rw [StarAlgebra.adjoin_eq_span] at hx
  induction hx using Submodule.span_induction with
  | zero => exact ⟨0,by simp⟩
  | add _ _ _ _ i j =>
    obtain ⟨c,e⟩ := i
    obtain ⟨d,f⟩ := j
    exact ⟨c+d,by rw [mul_add,e,f,add_smul]⟩
  | smul c _ _ i =>
    obtain ⟨d,e⟩ := i
    exact ⟨c*d,by rw [mul_smul_comm,e,smul_smul]⟩
  | mem x hx =>
    induction hx using Submonoid.closure_induction with
    | one => exact ⟨1,by simp⟩
    | mul _ _ _ _ i j =>
      obtain ⟨c,e⟩ := i
      obtain ⟨d,f⟩ := j
      exact ⟨c*d,by rw [← mul_assoc,e,smul_mul_assoc,f,smul_smul]⟩
    | mem z hz =>
      rcases hz with (rfl | b) | k
      · exact ⟨0,by rw [← pv,← mul_assoc,rp,zero_mul,zero_smul]⟩
      · exact a z b
      · have w : star z ∈ insert v (B : Set A) := k
        rcases w with e | b
        · have eq : q*z = z := by
            simpa only [← e,star_mul,star_star,h.adjq] using congrArg star vq
          exact ⟨0,by rw [← eq,← mul_assoc,rq,zero_mul,zero_smul]⟩
        · exact a z (by simpa using B.star_mem' b)

def RowSpace (B : StarSubalgebra ℂ A) (r v y : A) :=
  ∃ a ∈ B, ∃ b ∈ B, y = r*a + r*b*v

theorem propagate (h : Pair p q) (iso : Isolated B q) (hp : p ∈ B)
    (rq : r*q = 0) (vv : v*star v = p) (pv : p*v = v) (vq : v*q = v)
    {y : A} (m : RowSpace B r v y) {z : A}
    (hz : z ∈ insert v (B : Set A) ∪ star (insert v (B : Set A))) :
    RowSpace B r v (y*z) := by
  obtain ⟨a,ha,b,hb,rfl⟩ := m
  have old {t : A} (ht : t ∈ B) : RowSpace B r v ((r*a+r*b*v)*t) := by
    obtain ⟨c,e⟩ := iso _ ht
    have u : v*t = c • v := by
      calc
        _ = v*(q*t) := by rw [← mul_assoc,vq]
        _ = _ := by rw [e,mul_smul_comm,vq]
    exact ⟨a*t,B.mul_mem ha ht,c • b,B.smul_mem hb c,by
      rw [add_mul,mul_assoc,mul_assoc (r*b),u,mul_smul_comm,mul_smul_comm,smul_mul_assoc]⟩
  rcases hz with (e0 | b') | k
  · subst z
    have zero : v*v = 0 := by
      calc
        _ = v*q*(p*v) := by rw [vq,pv]
        _ = _ := by rw [mul_assoc,← mul_assoc q,h.qp,zero_mul,mul_zero]
    exact ⟨0,B.zero_mem,a,ha,by simp [add_mul,mul_assoc,zero]⟩
  · exact old b'
  · have w : star z ∈ insert v (B : Set A) := k
    rcases w with e | b'
    · have eq : z = star v := by simpa using congrArg star e
      obtain ⟨c,t⟩ := iso _ (B.star_mem' ha)
      have u : a*q = star c • q := by
        simpa only [star_mul,star_star,h.adjq,star_smul] using congrArg star t
      have qz : q*z = z := by simpa only [← e,star_mul,star_star,h.adjq] using congrArg star vq
      have zero : r*a*z = 0 := by
        rw [← qz,← mul_assoc,mul_assoc r a,u,mul_smul_comm,rq,smul_zero,zero_mul]
      exact ⟨b*p,B.mul_mem hb hp,0,B.zero_mem,by
        rw [add_mul,zero,zero_add,mul_assoc (r*b),eq,vv,mul_assoc,mul_zero,zero_mul,add_zero]⟩
    · exact old (by simpa using B.star_mem' b')

theorem minimal (h : Pair p q) (a : Minimal B r) (iso : Isolated B q) (hp : p ∈ B)
    (rq : r*q = 0) (qr : q*r = 0) (vv : v*star v = p) (pv : p*v = v) (vq : v*q = v) :
    Minimal (extend B v) r := by
  intro x hx
  change x ∈ (StarAlgebra.adjoin ℂ (insert v (B : Set A))).toSubalgebra.toSubmodule at hx
  rw [StarAlgebra.adjoin_eq_span] at hx
  induction hx using Submodule.span_induction with
  | zero => exact ⟨0,by simp⟩
  | add _ _ _ _ i j =>
    obtain ⟨c,e⟩ := i
    obtain ⟨d,f⟩ := j
    exact ⟨c+d,by rw [mul_add,add_mul,e,f,add_smul]⟩
  | smul c _ _ i =>
    obtain ⟨d,e⟩ := i
    exact ⟨c*d,by rw [mul_smul_comm,smul_mul_assoc,e,smul_smul]⟩
  | mem x hx =>
    have step : ∀ y, RowSpace B r v y → RowSpace B r v (y*x) := by
      induction hx using Submonoid.closure_induction with
      | one => simp
      | mul x y _ _ i j => intro z hz;rw [← mul_assoc];exact j _ (i _ hz)
      | mem z hz => exact fun _ hy => propagate h iso hp rq vv pv vq hy hz
    obtain ⟨b,hb,c,_,e⟩ := step r ⟨1,B.one_mem,0,B.zero_mem,by simp⟩
    obtain ⟨d,f⟩ := a b hb
    have zero : v*r = 0 := by rw [← vq,mul_assoc,qr,mul_zero]
    exact ⟨d,by rw [e,add_mul,f,mul_assoc (r*c),zero,mul_zero,add_zero]⟩

end
end Microstates.MatrixPersistence
