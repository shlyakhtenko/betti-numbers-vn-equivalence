import Microstates.OrbitDecoder
import Microstates.FiniteTolerance

namespace Microstates.OrbitModel
open MatrixTuple MicrostateProfile OrbitWord UniformLift Filter Topology JointTrace
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section
variable {A : Type} [CStarAlgebra A] {m n N : ℕ}

theorem polynomial (Y : Fin m → A) {a : A} (ha : a ∈ Algebra.adjoin ℂ (Set.range Y)) :
    ∃ p : Poly m, eval Y p = a := by
  change a ∈ (Algebra.adjoin ℂ (Set.range Y)).toSubmodule at ha
  rw [Algebra.adjoin_eq_span] at ha
  induction ha using Submodule.span_induction with
  | mem b hb =>
    change b ∈ Submonoid.closure (Set.range Y) at hb
    suffices ∃ w, word Y w = b by
      obtain ⟨w,rfl⟩ := this
      exact ⟨[(1,w)],by simp [eval]⟩
    induction hb using Submonoid.closure_induction_left with
    | one => exact ⟨[],rfl⟩
    | mul_left a ha b _ ih =>
      obtain ⟨i,rfl⟩ := ha
      obtain ⟨p,rfl⟩ := ih
      exact ⟨i::p,rfl⟩
  | zero => exact ⟨[],rfl⟩
  | add a b _ _ ha hb =>
    obtain ⟨p,rfl⟩ := ha
    obtain ⟨q,rfl⟩ := hb
    exact ⟨p++q,by simp [eval]⟩
  | smul c a hmem ha =>
    obtain ⟨p,rfl⟩ := ha
    refine ⟨p.map (fun t => (c*t.1,t.2)),?_⟩
    clear hmem
    induction p with
    | nil => simp [eval]
    | cons t p ih => rw [List.map_cons,OrbitWord.cons,OrbitWord.cons,ih,smul_add,smul_smul]

theorem extend (τ : A →ₗ[ℂ] ℂ) (X : Fin n → A) (r : ℕ)
    {R : ℝ} (hr : 0 ≤ R) {i : Tolerance} {x : Space n N}
    (hx : x ∈ microstates τ X R i N) : Joint τ X 0 R i r x 0 := by
  unfold Joint microstates
  simp only [Set.mem_setOf_eq,matrix_combine,Pi.zero_apply,ZeroMemClass.coe_zero]
  refine ⟨fun j => ?_,fun w h₁ h₂ => ?_⟩
  · cases j using Fin.addCases with
    | left j => simpa only [joint,Fin.append_left] using hx.1 j
    | right j => simpa only [joint,Fin.append_right,norm_zero] using hr
  have hp : (word (joint X 0 r) w = 0 ∧ word (joint (matrix x) 0 r) w = 0) ∨
      ∃ v : List (Fin n), v.length = w.length ∧ word (joint X 0 r) w = word X v ∧
        word (joint (matrix x) 0 r) w = word (matrix x) v := by
    clear h₁ h₂
    induction w with
    | nil => exact Or.inr ⟨[],rfl,rfl,rfl⟩
    | cons j w ih =>
      cases j using Fin.addCases with
      | right j => left; simp only [word_cons,joint,Fin.append_right,Pi.zero_apply,zero_mul,and_self]
      | left j =>
        rcases ih with ⟨ha,hb⟩|⟨v,hv,ha,hb⟩
        · left; simp [ha,hb]
        exact Or.inr ⟨j::v,by simp [hv],by rw [word_cons,ha,joint,Fin.append_left,word_cons],
          by rw [word_cons,hb,joint,Fin.append_left,word_cons]⟩
  change ‖tr (word (joint (matrix x) 0 r) w) - τ (word (joint X 0 r) w)‖ < i.γ
  rcases hp with ⟨ha,hb⟩|⟨v,hv,ha,hb⟩
  · simpa [ha,hb,tr] using i.pos
  rw [ha,hb]
  exact hx.2 v (by omega) (by omega)

end
end Microstates.OrbitModel
