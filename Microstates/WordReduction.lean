import Microstates.CyclicTrace

namespace Microstates.WordReduction
open CyclicTrace
noncomputable section
variable {G A : Type*} [Group G] [Ring A] [Algebra ℂ A]
    (u : G →* A) (V : Subalgebra ℂ A)

def word (l : List (G × V)) := (l.map fun p => u p.1 * p.2.val).prod

theorem cons (g : G) (x : V) (l : List (G × V)) :
    word u V ((g,x)::l) = u g * x.val * word u V l := rfl

theorem append (p l : List (G × V)) :
    word u V (p ++ l) = word u V p * word u V l := by
  simp [word]

variable (τ T : A →ₗ[ℂ] ℂ) (tr : ∀ a d, T (a*d) = T (d*a))
    (tg : ∀ g, T (u g) = 0) (tv : ∀ x : V, T x = 0)
include tr tv in
theorem mergeV {l : List (G × V)}
    (ih : ∀ p : List (G × V), p.length = l.length → T (word u V p) = 0)
    (x : V) : T (x.val * word u V l) = 0 := by
  induction l using List.reverseRecOn with
  | nil => simpa [word] using tv x
  | append_singleton l a _ =>
    obtain ⟨g,y⟩ := a
    rw [tr,append,mul_assoc]
    convert ih (l ++ [(g,y*x)]) (by simp) using 1
    simp [word,mul_assoc]

include tg in
theorem mergeG {l : List (G × V)}
    (ih : ∀ p : List (G × V), p.length = l.length → T (word u V p) = 0)
    (g : G) : T (u g * word u V l) = 0 := by
  cases l with
  | nil => simpa [word] using tg g
  | cons a l =>
    obtain ⟨h,x⟩ := a
    rw [cons,← mul_assoc,← mul_assoc,← map_mul]
    exact ih ((g*h,x)::l) rfl

variable (ht : τ 1 = 1) (hb : ∀ z ∈ blocks τ u V, T z = 0)
include tr tg tv ht hb in
theorem vanish (l : List (G × V)) : T (word u V l) = 0 := by
  suffices ∀ n, ∀ p : List (G × V), p.length = n → T (word u V p) = 0 from this _ l rfl
  intro n
  induction n with
  | zero =>
    intro p hp
    rw [List.length_eq_zero_iff.mp hp]
    exact hb _ (blocks τ u V).one_mem
  | succ n ih =>
    suffices ∀ l p : List (G × V), l.length + p.length = n+1 →
        word u V p ∈ blocks τ u V → T (word u V l * word u V p) = 0 by
      intro p hp
      simpa [word] using this p [] (by simpa using hp) (blocks τ u V).one_mem
    intro l
    induction l with
    | nil =>
      intro p _ hp
      change T (1 * _) = 0
      rw [one_mul]
      exact hb _ hp
    | cons a l rec =>
      obtain ⟨g,x⟩ := a
      intro p len hp
      have sz : (l ++ p).length = n := by simp at len ⊢; omega
      have prev : ∀ q : List (G × V), q.length = (l ++ p).length → T (word u V q) = 0 :=
        fun q h => ih q (h.trans sz)
      rw [cons,mul_assoc,← append]
      by_cases he : g = 1
      · rw [he,map_one,one_mul]
        exact mergeV u V T tr tv prev x
      let y : V := x - τ x.val • (1 : V)
      have hy : τ y.val = 0 := by
        change τ (x.val - τ x.val • (1 : A)) = 0
        simp [ht]
      have mem : u g * y.val ∈ blocks τ u V :=
        Submonoid.subset_closure ⟨g,y.val,he,y.property,hy,rfl⟩
      have r := rec (p ++ [(g,y)]) (by simp at len ⊢; omega)
        (by rw [append]; exact (blocks τ u V).mul_mem hp (by simpa [word] using mem))
      rw [append,← mul_assoc,← append,tr] at r
      have e : word u V [(g,y)] = u g * x.val - τ x.val • u g := by
        rw [cons]
        change u g * (x.val - τ x.val • (1 : A)) * 1 = _
        rw [mul_one,mul_sub,mul_smul_comm,mul_one]
      rw [e,sub_mul,smul_mul_assoc,map_sub,map_smul,mergeG u V T tg prev g,smul_zero,sub_zero] at r
      exact r

end
end Microstates.WordReduction
