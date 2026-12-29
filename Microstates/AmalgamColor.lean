import Microstates.PingAction

namespace Microstates.AmalgamColor
open PingLabels PingAction
noncomputable section
variable {B G : Type} [Group B] [Group G] {F : Bool → Type} [∀ i, Group (F i)]
variable (f : ∀ i, B →* F i) (j : ∀ i, F i →* G)

def Extends (L : Type) [Group L] : Prop :=
  ∀ a : ∀ i, F i →* L, (∀ b, a false (f false b) = a true (f true b)) →
    ∃ r : G →* L, ∀ i, r.comp (j i) = a i

def Detects (c : G → Option Bool) : Prop :=
  c 1 = none ∧ ∀ i (g : F i), g ∉ (f i).range → ∀ x : G, c x ≠ some i →
    c (j i g * x) = some i

theorem action {H : Type} [Group H] [Countable H] (u : B →* H)
    (hu : Function.Injective u) (i : Bool) :
    ∃ a : H →* Equiv.Perm (Space B),
      (∀ b x, a (u b) x = (b*x.1,x.2)) ∧
      ∀ g, g ∉ u.range → ∀ x : Space B, x.2.1 ≠ some i → (a g x).2.1 = some i := by
  by_cases hs : Function.Surjective u
  · let e := MulEquiv.ofBijective u ⟨hu,hs⟩
    let a : H →* Equiv.Perm (Space B) :=
      { toFun := fun h => (Equiv.mulLeft (e.symm h)).prodCongr (Equiv.refl _)
        map_one' := by
          ext x : 1
          change (e.symm 1 * x.1,x.2) = x
          rw [map_one,one_mul]
        map_mul' := by
          intro g h
          ext x : 1
          change (e.symm (g*h)*x.1,x.2) = (e.symm g*(e.symm h*x.1),x.2)
          rw [map_mul,mul_assoc] }
    refine ⟨a,?_,fun g hg => (hg (hs g)).elim⟩
    intro b x
    change (e.symm (e b)*x.1,x.2) = _
    rw [e.symm_apply_apply]
  · exact exists_action u i hu hs

theorem coloring [∀ i, Countable (F i)] (hf : ∀ i, Function.Injective (f i))
    (ext : Extends f j (Equiv.Perm (Space B))) :
    ∃ c, Detects f j c := by
  choose a ha hs using fun i => action (f i) (hf i) i
  obtain ⟨r,hr⟩ := ext a (fun b => Equiv.ext (fun x =>
    (ha false b x).trans (ha true b x).symm))
  let o : Space B := (1,none,0)
  refine ⟨fun g => (r g o).2.1,?_,?_⟩
  · change (r 1 o).2.1 = none
    rw [map_one]; rfl
  · intro i g hg x hx
    change (r (j i g * x) o).2.1 = _
    rw [map_mul,Equiv.Perm.mul_apply,← MonoidHom.comp_apply r (j i),hr]
    exact hs i g hg _ hx

inductive Reduced : Bool → G → Prop
  | single (i) (g : F i) (h : g ∉ (f i).range) : Reduced i (j i g)
  | cons {i k x} (g : F i) (h : g ∉ (f i).range) (ne : i ≠ k)
      (tail : Reduced k x) : Reduced i (j i g * x)

theorem nonidentity {c : G → Option Bool} (hc : Detects f j c)
    {i g} (h : Reduced f j i g) : g ≠ 1 := by
  have he : c g = some i := by
    induction h with
    | single i a ha =>
      simpa using hc.2 i a ha 1 (by rw [hc.1]; simp)
    | @cons i k x a ha ne _ ih =>
      exact hc.2 i a ha x (by rw [ih]; exact fun h => ne (Option.some.inj h).symm)
  intro eq
  rw [eq,hc.1] at he
  contradiction

end
end Microstates.AmalgamColor
