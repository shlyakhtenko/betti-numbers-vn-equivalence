import Mathlib.Data.List.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.SplitIfs

namespace Microstates.TraceRecursion
variable {ι : Type*} [DecidableEq ι]
abbrev Words (ι : Type*) := List (List ι)

/-- Keep multiplicities when different occurrences give the same term. -/
def cuts (j : ι) : List ι → List (List ι × List ι)
  | [] => []
  | i :: p =>
    (if i = j then [([],p)] else []) ++ (cuts j p).map (fun q => (i :: q.1,q.2))

def split (j : ι) (w : List ι) (p : Words ι) : List (Words ι) :=
  (cuts j w).map fun q => q.1 :: q.2 :: p

def join (j : ι) (w : List ι) : Words ι → List (Words ι)
  | [] => []
  | a :: p => (cuts j a).map (fun q => (w ++ q.2 ++ q.1) :: p) ++
    (join j w p).map (fun t => a :: t)

def cost {ι : Type*} : Words ι → ℕ
  | [] => 0
  | w :: p => w.length + 1 + cost p

theorem cut_size (j : ι) (w : List ι) {q : List ι × List ι} (h : q ∈ cuts j w) :
    q.1.length + q.2.length + 1 = w.length := by
  induction w generalizing q with
  | nil => simp [cuts] at h
  | cons i w ih =>
    rw [cuts,List.mem_append] at h
    rcases h with h | h
    · split_ifs at h
      · simp only [List.mem_singleton] at h
        subst q
        simp
      · simp at h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    simp only [List.length_cons]
    have := ih ha
    omega

theorem split_size (j : ι) (w : List ι) (p : Words ι) {t : Words ι}
    (h : t ∈ split j w p) : cost t < cost ((j :: w) :: p) := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
  have := cut_size _ _ ha
  simp only [cost,List.length_cons]
  omega

theorem join_size (j : ι) (w : List ι) (p : Words ι) {t : Words ι}
    (h : t ∈ join j w p) : cost t < cost ((j :: w) :: p) := by
  induction p generalizing t with
  | nil => simp [join] at h
  | cons a p ih =>
    rw [join,List.mem_append] at h
    rcases h with h | h
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
      have := cut_size _ _ hb
      simp only [cost,List.length_cons,List.length_append]
      omega
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
    specialize ih ht
    simp only [cost,List.length_cons] at *
    omega

theorem first_noise {n r : ℕ} (w : List (Fin (n+r))) :
    (∃ u : List (Fin n), w = u.map (Fin.castAdd r)) ∨
    ∃ (a b : List (Fin (n+r))) (j : Fin r), w = a ++ Fin.natAdd n j :: b := by
  induction w with
  | nil => exact Or.inl ⟨[],rfl⟩
  | cons i w ih =>
    cases i using Fin.addCases with
    | left i =>
      rcases ih with ⟨u,rfl⟩ | ⟨a,b,j,rfl⟩
      · exact Or.inl ⟨i :: u,rfl⟩
      · exact Or.inr ⟨Fin.castAdd r i :: a,b,j,rfl⟩
    | right j => exact Or.inr ⟨[],w,j,rfl⟩

end Microstates.TraceRecursion
