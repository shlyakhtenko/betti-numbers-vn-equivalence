import Microstates.CornerBound
import Microstates.CornerCut
import Mathlib.Tactic.Linarith

namespace Microstates.CornerPeeling
open CornerMass
variable {A : Type*} [CStarAlgebra A] {p q : A} (τ : Trace q)

theorem decompose (sq : star q = q) (eq : q*q = q)
    (ε : ℝ) (he : 0 < ε)
    (step : ∀ r : A, star r = r → r*r = r → q*r = r →
      ∃ v : A, v*star v*v = v ∧ v*p = v ∧ r*v = v ∧
        (r = v*star v ∨ ε ≤ τ.mass (v*star v))) :
    ∃ n : ℕ, ∃ v : Fin n → A, (∀ i, v i*p = v i ∧ q*v i = v i) ∧
      ∑ i, v i*star (v i) = q := by
  have go (n : ℕ) (r : A) (sr : star r = r) (er : r*r = r) (hr : q*r = r)
      (small : τ.mass r < n*ε) :
      ∃ m : ℕ, ∃ v : Fin m → A, (∀ i, v i*p = v i ∧ q*v i = v i) ∧
        ∑ i, v i*star (v i) = r := by
    induction n generalizing r with
    | zero =>
      by_cases hn : r = 0
      · exact ⟨0,0,fun i => Fin.elim0 i,by simp [hn]⟩
      have hm := τ.pos r hr hn
      rw [sr,er] at hm
      rw [Nat.cast_zero,zero_mul] at small
      exact (lt_asymm hm small).elim
    | succ n ih =>
      obtain ⟨a,ha,hp,hr',h⟩ := step r sr er hr
      have hq : q*a = a := by rw [← hr',← mul_assoc,hr,hr']
      rcases h with h|h
      · exact ⟨1,fun _ => a,fun _ => ⟨hp,hq⟩,by simp [h]⟩
      have hs : star a*r = star a := by simpa only [star_mul,sr] using congrArg star hr'
      have sd : star (r-a*star a) = r-a*star a := by rw [star_sub,sr,star_mul,star_star]
      have ed : (r-a*star a)*(r-a*star a) = r-a*star a := by
        rw [sub_mul,mul_sub,er,← mul_assoc,hr',mul_sub,mul_assoc a (star a) r,hs,
          ← mul_assoc,ha,sub_self,sub_zero]
      have md := τ.add (r-a*star a) (a*star a)
      rw [sub_add_cancel] at md
      rw [Nat.cast_succ,add_mul,one_mul] at small
      obtain ⟨m,v,hv,sum⟩ := ih _ sd ed (by rw [mul_sub,hr,← mul_assoc,hq]) (by linarith)
      refine ⟨m+1,Fin.cons a v,?_,?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => simpa using And.intro hp hq
        | succ j => simpa using hv j
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ,sum,add_sub_cancel]
  obtain ⟨n,hn⟩ := exists_nat_gt (τ.mass q / ε)
  exact go n q sq eq eq ((div_lt_iff₀ he).mp hn)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem frame (N : VonNeumannAlgebra H)
    [IsClosed (N.toStarSubalgebra : Set (H →L[ℂ] H))] (fd : FiniteDimensional ℂ (Subalgebra.center ℂ N.toStarSubalgebra))
    (p q : N.toStarSubalgebra) (τ : Trace q)
    (sp : star p = p) (ep : p*p = p) (sq : star q = q) (eq : q*q = q)
    (full : ∀ t : N.toStarSubalgebra, t ∈ Subalgebra.center ℂ N.toStarSubalgebra →
      star t = t → t*t = t → t ≠ 0 → t*p ≠ 0) :
    ∃ n : ℕ, ∃ v : Fin n → N.toStarSubalgebra, (∀ i, v i*p = v i ∧ q*v i = v i) ∧
      ∑ i, v i*star (v i) = q := by
  obtain ⟨ε,he,h⟩ := @CornerBound.bound _ _ p q τ fd sq full
  apply decompose τ sq eq ε he
  intro r sr er hr
  obtain ⟨v,hv,hp,hq,h'⟩ := CornerCut.peel N p r sp sr ep er
  exact ⟨v,hv,hp,hq,h'.imp_right (h v hv (by rw [← hq,← mul_assoc,hr,hq]))⟩

end Microstates.CornerPeeling
