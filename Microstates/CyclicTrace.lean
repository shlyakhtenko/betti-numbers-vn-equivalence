import Microstates.CyclicCancellation

namespace Microstates.CyclicTrace
open CyclicCancellation CocycleDerivative FreeConjugation Complementation RealCocycle
noncomputable section
variable {G A : Type*} [Group G] [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    (τ : A →ₗ[ℂ] ℂ) (B : Option Unit → StarSubalgebra ℂ A) (u : G →* A)
    (V : Subalgebra ℂ A)

def blocks : Submonoid A := Submonoid.closure
  {z | ∃ g x, g ≠ 1 ∧ x ∈ V ∧ τ x = 0 ∧ z = u g * x}

theorem middle (hv : ∀ x ∈ V, x ∈ B (some ()))
    (hm : ∀ g, u g ∈ B none) (hg : ∀ g, g ≠ 1 → τ (u g) = 0)
    {z : A} (hz : z ∈ blocks τ u V) {x : A} (hx : x ∈ V) (tx : τ x = 0) :
    Middle τ B (x*z) := by
  let good := fun w : A => ∀ l ∈ V, τ l = 0 → Middle τ B (l*w)
  have step : ∀ w, good w → good (z*w) := by
    induction hz using Submonoid.closure_induction with
    | one => intro w hw; rwa [one_mul]
    | mul a d _ _ ha hd =>
      intro w hw
      rw [mul_assoc]
      exact ha _ (hd w hw)
    | mem a ha =>
      obtain ⟨g,l,ne,hl,tl,rfl⟩ := ha
      intro w hw r hr tr
      rw [mul_assoc (u g)]
      exact extend (hv r hr) tr (hm g) (hg g ne) (hw l hl tl)
  have h : good 1 := by
    intro r hr tr
    rw [mul_one]
    exact single (hv r hr) tr
  simpa using step 1 h x hx tx

omit [StarRing A] [StarModule ℂ A] in
theorem all_blocks (tr : ∀ a d, τ (a*d) = τ (d*a))
    (d : A →ₗ[ℂ] A) (hd : ∀ a l, d (a*l) = a*d l + d a*l)
    (dv : ∀ x ∈ V, d x = 0)
    (hc : ∀ g, g ≠ 1 → ∀ x ∈ V, τ x = 0 → ∀ w ∈ blocks τ u V, τ (d (u g)*(x*w)) = 0)
    {z : A} (hz : z ∈ blocks τ u V) : τ (d z) = 0 := by
  have h : ∀ w ∈ blocks τ u V, τ (d z * w) = 0 := by
    induction hz using Submonoid.closure_induction with
    | one =>
      have h1 := hd 1 1
      simp only [one_mul,mul_one] at h1
      have e : d 1 = 0 := add_left_cancel (show d 1 + d 1 = d 1 + 0 by rw [← h1,add_zero])
      simp [e]
    | mem a ha =>
      obtain ⟨g,l,ne,hl,tl,rfl⟩ := ha
      intro w hw
      rw [hd,dv _ hl,mul_zero,zero_add,mul_assoc]
      exact hc g ne l hl tl w hw
    | mul a l ha hl ia il =>
      intro w hw
      rw [hd,add_mul,map_add,mul_assoc,mul_assoc,tr a, mul_assoc,
        il _ ((blocks τ u V).mul_mem hw ha),ia _ ((blocks τ u V).mul_mem hl hw),add_zero]
  simpa using h 1 (blocks τ u V).one_mem

theorem reduced (hf : Free τ B) (ht : τ 1 = 1) (tr : ∀ a d, τ (a*d) = τ (d*a))
    (hm : ∀ g, u g ∈ B none) (hg : ∀ g, g ≠ 1 → τ (u g) = 0)
    {s : A} (hs : s ∈ B (some ())) (ts : τ s = 0)
    {c : G → GroupHilbert G} (hc : ∀ g, finite (c g))
    (hv : ∀ x ∈ V, x ∈ B (some ()))
    (d : A →ₗ[ℂ] A) (hd : ∀ a l, d (a*l) = a*d l + d a*l)
    (dv : ∀ x ∈ V, d x = 0) (du : ∀ g, d (u g) = D u s c g)
    {z : A} (hz : z ∈ blocks τ u V) : τ (d z) = 0 := by
  refine all_blocks τ u V tr d hd dv ?_ hz
  intro g ne x hx tx w hw
  rw [du]
  exact cancel hf ht tr u hm hg hs ts hc ne (middle τ B u V hv hm hg hw hx tx)

end
end Microstates.CyclicTrace
