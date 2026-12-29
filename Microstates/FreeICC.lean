import Microstates.StageModel
import FreeComplements.Group.CyclicCentralizer
import Mathlib.Data.Fintype.Pigeonhole

namespace Microstates.FreeICC
open FreeComplements
open scoped Classical
noncomputable section
variable {G : Type*} [Group G]

def conjugates (x : G) := Set.range (fun g : G => g * x * g⁻¹)

theorem power {x : G} (h : (conjugates x).Finite) (g : G) :
    ∃ n : ℤ, n ≠ 0 ∧ x * g ^ n = g ^ n * x := by
  letI := h.fintype
  let f : ℤ → conjugates x := fun i => ⟨g^i*x*(g^i)⁻¹,⟨g^i,rfl⟩⟩
  obtain ⟨i,j,hij,e⟩ := Finite.exists_ne_map_eq_of_infinite f
  have eq : g^i*x*(g^i)⁻¹ = g^j*x*(g^j)⁻¹ := congrArg Subtype.val e
  refine ⟨i-j,sub_ne_zero.mpr hij,?_⟩
  rw [show i-j = -j+i by omega,zpow_add,zpow_neg]
  have he := congrArg (fun a => (g^j)⁻¹ * a * g^i) eq
  simp only [← mul_assoc,inv_mul_cancel,one_mul] at he
  simpa only [mul_assoc,inv_mul_cancel,mul_one] using he.symm

variable {I : Type*}

def coord (i : I) : FreeGroup I →* Multiplicative ℤ :=
  FreeGroup.lift (fun j => Multiplicative.ofAdd (if j = i then 1 else 0))

theorem coord_power (i j : I) (n : ℤ) :
    (coord i (FreeGroup.of j ^ n)).toAdd = if j = i then n else 0 := by
  by_cases h : j = i <;> simp [coord,h]

theorem separated {i j : I} {n : ℤ} (hn : n ≠ 0) (a : FreeGroup I)
    (h : a * FreeGroup.of j ^ n = FreeGroup.of i ^ n * a) : j = i := by
  have he := congrArg (coord i) h
  rw [map_mul,map_mul,mul_comm _ (coord i a)] at he
  have hh := congrArg Multiplicative.toAdd (mul_left_cancel he)
  by_contra hne
  rw [coord_power,coord_power,if_neg hne,if_pos rfl] at hh
  exact hn hh.symm

theorem trivial [Nontrivial I] (a : FreeGroup I)
    (h : ∀ i : I, ∃ n : ℤ, n ≠ 0 ∧ a * FreeGroup.of i ^ n = FreeGroup.of i ^ n * a) :
    a = 1 := by
  by_contra ha
  obtain ⟨r,_,_,_,hr⟩ := freeGroup_exists_centralizer_root ha
  have aux (i : I) : ∃ k : ℤ, ∃ n : ℤ, n ≠ 0 ∧ r^k = FreeGroup.of i ^ n := by
    obtain ⟨n,hn,hc⟩ := h i
    have hm : FreeGroup.of i ^ n ∈ Subgroup.zpowers r := by
      rw [hr,Subgroup.mem_centralizer_singleton_iff]
      exact hc.symm
    obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp hm
    exact ⟨k,n,hn,hk⟩
  obtain ⟨i,j,hij⟩ := exists_pair_ne I
  obtain ⟨k,n,hn,hk⟩ := aux i
  obtain ⟨l,m,hm,hl⟩ := aux j
  have z (s : I) (u : ℤ) : (coord s (r^u)).toAdd = u * (coord s r).toAdd := by
    simp
  have h1 := congrArg (fun x => (coord i x).toAdd) hk
  have h2 := congrArg (fun x => (coord i x).toAdd) hl
  have h3 := congrArg (fun x => (coord j x).toAdd) hl
  simp only [z,coord_power,ite_true,if_neg hij.symm] at h1 h2 h3
  rcases mul_eq_zero.mp h2 with hzero | hzero
  · exact hm (by rw [← h3,hzero,zero_mul])
  · exact hn (by rw [← h1,hzero,mul_zero])

end
end Microstates.FreeICC
