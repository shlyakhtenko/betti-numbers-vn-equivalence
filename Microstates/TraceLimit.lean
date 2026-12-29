import Microstates.TraceRecursion
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Monoid

namespace Microstates.TraceLimit
open Filter Topology TraceRecursion
variable {n r : ℕ}
abbrev Family (n r : ℕ) := Words (Fin (n+r)) → ℂ

def recursion (F : Family n r) (c : ℂ) : Prop :=
  ∀ (j : Fin r) (a b : List (Fin (n+r))) (p : Words (Fin (n+r))),
    F ((a ++ Fin.natAdd n j :: b) :: p) =
      ((split (Fin.natAdd n j) (b ++ a) p).map F).sum +
        c * ((join (Fin.natAdd n j) (b ++ a) p).map F).sum

theorem limit (F : ℕ → Family n r) (G : Family n r) (c : ℕ → ℂ)
    (h : ∀ᶠ k in atTop, recursion (n := n) (r := r) (F k) (c k))
    (hg : recursion (n := n) (r := r) G 0)
    (hc : Tendsto c atTop (𝓝 0))
    (h₀ : Tendsto (fun k => F k []) atTop (𝓝 (G [])))
    (hd : ∀ (u : List (Fin n)) (p : Words (Fin (n+r))),
      Tendsto (fun k => F k p) atTop (𝓝 (G p)) →
      Tendsto (fun k => F k (u.map (Fin.castAdd r) :: p)) atTop
        (𝓝 (G (u.map (Fin.castAdd r) :: p)))) (p : Words (Fin (n+r))) :
    Tendsto (fun k => F k p) atTop (𝓝 (G p)) := by
  induction p using (measure cost).wf.induction with
  | h p ih =>
    cases p with
    | nil => exact h₀
    | cons w p =>
      rcases first_noise (n := n) (r := r) w with ⟨u,rfl⟩ | ⟨a,b,j,rfl⟩
      · apply hd
        apply ih
        change cost p < cost (_ :: p)
        rw [cost]
        omega
      have hs (l : List (Words (Fin (n+r)))) (hl : ∀ t ∈ l,
          cost t < cost ((Fin.natAdd n j :: (b ++ a)) :: p)) :
          Tendsto (fun k => (l.map (F k)).sum) atTop (𝓝 (l.map G).sum) := by
        refine tendsto_list_sum (f := fun t k => F k t) l fun t ht => ih t ?_
        change cost t < cost ((a ++ Fin.natAdd n j :: b) :: p)
        specialize hl t ht
        simp only [cost,List.length_append,List.length_cons] at *
        omega
      have h₁ := hs (split (Fin.natAdd n j) (b ++ a) p) (fun _ => split_size _ _ _)
      have h₂ := hs (join (Fin.natAdd n j) (b ++ a) p) (fun _ => join_size _ _ _)
      rw [hg j a b p]
      exact (h₁.add (hc.mul h₂)).congr' (h.mono fun k hk => (hk j a b p).symm)

end Microstates.TraceLimit
