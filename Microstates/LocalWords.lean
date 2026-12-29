import Microstates.StageExtension

/-! The local group in (5.3), using 0,1,2 for the three points. -/
namespace Microstates.LocalWords
open StageModel SemidirectProduct Complementation FreeComplements
noncomputable section

abbrev K := Equiv.Perm (Fin 3)
def σ : K := Equiv.swap 1 2
abbrev H := MulAction.stabilizer K (0 : Fin 3)
def family : Fin 3 → Subgroup K := fun _ => H
abbrev G := Stage family
def x := letter family 0
def y := letter family 1
def b : G := inr (Equiv.swap (0:Fin 3) 1) * letter family 2 * (inr (Equiv.swap (0:Fin 3) 1))⁻¹
def a := x * b * y

theorem stabilizer (k : K) (hk : k ∈ H) : k = 1 ∨ k = σ := by
  have h : k 0 = 0 := hk
  have all : ∀ u : Equiv.Perm (Fin 3), u 0 = 0 → u = 1 ∨ u = Equiv.swap 1 2 := by decide
  exact all k h

def average (ξ : GroupHilbert G) : GroupHilbert G :=
  (2 : ℂ)⁻¹ • (ξ + leftRegular (inr σ : G) ξ)

theorem invariant (ξ : GroupHilbert G) (k : K) (hk : k ∈ H) :
    leftRegular (inr k : G) (average ξ) = average ξ := by
  rcases stabilizer k hk with rfl | rfl
  · rw [map_one,leftRegular_one]
  · rw [average,map_smul,map_add,← leftRegular_mul,← map_mul,
      show σ * σ = 1 by exact Equiv.swap_mul_self _ _,map_one,leftRegular_one,add_comm]

theorem prescribed (ξ ζ : GroupHilbert G) :
    ∃ c : G → GroupHilbert G, IsRegularCocycle c ∧ (∀ k : K, c (inr k) = 0) ∧
      c x = average ξ ∧ c y = average ζ ∧ c (letter family 2) = 0 ∧ c b = 0 ∧
      c a = average ξ + leftRegular (x*b) (average ζ) := by
  let v : Fin 3 → GroupHilbert G := fun i =>
    if i = 0 then average ξ else if i = 1 then average ζ else 0
  have hv : ∀ i, ∀ k ∈ family i, leftRegular (inr k : G) (v i) = v i := by
    intro i k hk
    unfold v
    split
    · exact invariant _ _ hk
    split
    · exact invariant _ _ hk
    · exact map_zero _
  obtain ⟨c,hc,hk,hl⟩ := StageExtension.extend family v hv
  have hx : c x = average ξ := hl 0
  have hy : c y = average ζ := hl 1
  have hz : c (letter family 2) = 0 := hl 2
  have hb : c b = 0 := by
    rw [b,← map_inv,hc,hc,hk,hk,hz,map_zero,map_zero,add_zero,add_zero]
  exact ⟨c,hc,hk,hx,hy,hz,hb,by rw [a,hc,hc,hx,hb,hy,map_zero,add_zero]⟩

end
end Microstates.LocalWords
