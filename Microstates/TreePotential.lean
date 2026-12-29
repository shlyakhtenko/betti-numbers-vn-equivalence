import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Complex.Basic

namespace Microstates.TreePotential
open SimpleGraph

variable {G : Type*} {T : SimpleGraph G} (w : G → G → ℂ)

def integral {x y : G} (p : T.Walk x y) :=
  (p.darts.map (fun d => w d.fst d.snd)).sum

theorem append {x y z : G} (p : T.Walk x y) (h : T.Adj y z) :
    integral w (p.concat h) = integral w p + w y z := by
  simp [integral,Walk.darts_concat]

theorem potential (root : G) (ht : T.IsTree)
    (hw : ∀ x y, T.Adj x y → w y x = -w x y) :
    ∃ f : G → ℂ, ∀ x y, T.Adj x y → f y - f x = w x y := by
  choose p hp using fun x => (ht.existsUnique_path root x).exists
  refine ⟨fun x => integral w (p x),?_⟩
  intro x y h
  dsimp only
  by_cases hx : x ∈ (p y).support
  · rw [ht.isAcyclic.path_concat (hp x) (hp y) h hx,append,add_sub_cancel_left]
  · have hy := ht.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath (hp x) (hp y) h hx
    rw [ht.isAcyclic.path_concat (hp y) (hp x) h.symm hy,append,hw x y h]
    simp

end Microstates.TreePotential
