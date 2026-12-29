import Microstates.LocalModels
import Mathlib.Algebra.Colimit.DirectLimit

/-! The LEF argument in the proof of Theorem 5.1 works for both systems. -/
namespace Microstates.LimitModels
open Filter LocalModels
universe u
variable {G : ℕ → Type u} [∀ i, Group (G i)]
    (ρ : ∀ i j, i ≤ j → G i →* G j) [DirectedSystem G (ρ · · ·)]

def stage (i : ℕ) : G i →* DirectLimit G ρ where
  toFun x := ⟦⟨i,x⟩⟧
  map_one' := (DirectLimit.one_def (f := ρ) i).symm
  map_mul' x y := (DirectLimit.mul_def (f := ρ) i x y).symm

theorem lift_table (s : Set (DirectLimit G ρ)) (hs : s.Finite) :
    ∃ (n : ℕ) (f : DirectLimit G ρ → G n), Models s f := by
  classical
  have hall (x : DirectLimit G ρ) : ∀ᶠ n in atTop, ∃ y, stage ρ n y = x := by
    refine DirectLimit.induction ρ ?_ x
    intro i g
    filter_upwards [eventually_ge_atTop i] with n hn
    exact ⟨ρ i n hn g, (DirectLimit.eq_of_le (f := ρ) ⟨i,g⟩ n hn).symm⟩
  obtain ⟨n,hn⟩ := (hs.eventually_all.mpr (fun x _ => hall x)).exists
  let f (x : DirectLimit G ρ) : G n := if h : x ∈ s then (hn x h).choose else 1
  have hf (x) (h : x ∈ s) : stage ρ n (f x) = x := by
    simpa only [f,dif_pos h] using (hn x h).choose_spec
  have hp : ∀ᶠ m in atTop, ∀ x ∈ s, ∀ y ∈ s, x*y ∈ s → ∀ h : n ≤ m,
      ρ n m h (f (x*y)) = ρ n m h (f x * f y) := by
    refine hs.eventually_all.mpr fun x hx => hs.eventually_all.mpr fun y hy => ?_
    by_cases hxy : x*y ∈ s
    · have he : stage ρ n (f (x*y)) = stage ρ n (f x * f y) := by
        rw [map_mul,hf _ hx,hf _ hy,hf _ hxy]
      obtain ⟨k,hk,_,he'⟩ := Quotient.exact he
      change n ≤ k at hk
      change ρ n k hk (f (x*y)) = ρ n k hk (f x * f y) at he'
      filter_upwards [eventually_ge_atTop k] with m hm
      intro _ h
      rw [← DirectedSystem.map_map' ρ hk hm,← DirectedSystem.map_map' ρ hk hm,he']
    · exact Eventually.of_forall fun _ ht => (hxy ht).elim
  obtain ⟨m,hm,ht⟩ := ((eventually_ge_atTop n).and hp).exists
  refine ⟨m,fun x => ρ n m hm (f x),?_,fun x hx y hy hxy => ?_⟩
  · intro x hx y hy he
    have h (z) (hz : z ∈ s) : stage ρ m (ρ n m hm (f z)) = z :=
      (DirectLimit.eq_of_le (f := ρ) ⟨n,f z⟩ m hm).symm.trans (hf z hz)
    exact (h x hx).symm.trans ((congrArg (stage ρ m) he).trans (h y hy))
  · exact (ht x hx y hy hxy hm).trans (map_mul _ _ _)

theorem lef [∀ n, Group.ResiduallyFinite (G n)] : LEF (DirectLimit G ρ) := by
  apply of_residually_finite_models
  intro s hs
  obtain ⟨n,f,hf⟩ := lift_table ρ s hs
  exact ⟨G n,inferInstance,inferInstance,f,hf⟩

end Microstates.LimitModels
