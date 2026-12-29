import Microstates.FiniteGelfand

namespace Microstates.FiniteMasa
noncomputable section
variable {A : Type} [CStarAlgebra A]

theorem exists_max (A : Type) [CStarAlgebra A] :
    ∃ D : StarSubalgebra ℂ A, Maximal (fun B : StarSubalgebra ℂ A => IsMulCommutative B) D := by
  let S := {B : StarSubalgebra ℂ A | IsMulCommutative B}
  have init : StarAlgebra.adjoin ℂ (∅ : Set A) ∈ S :=
    StarAlgebra.isMulCommutative_adjoin ℂ (by simp) (by simp)
  suffices ∀ c ⊆ S, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ b ∈ S, ∀ z ∈ c, z ≤ b by
    obtain ⟨D,_,hd⟩ := zorn_le_nonempty₀ S this _ init
    exact ⟨D,hd⟩
  intro c sub chain y hy
  letI : Nonempty c := ⟨⟨y,hy⟩⟩
  letI : ∀ i : c, IsMulCommutative i.val := fun i => sub i.property
  refine ⟨⨆ i : c, i.val,StarSubalgebra.isMulCommutative_iSup ?_,?_⟩
  · intro i j
    rcases chain.directedOn i.val i.property j.val j.property with ⟨z,hz,hi,hj⟩
    exact ⟨⟨z,hz⟩,hi,hj⟩
  · exact fun z hz => le_iSup (fun i : c => i.val) ⟨z,hz⟩

theorem contains {D : StarSubalgebra ℂ A}
    (hd : Maximal (fun B : StarSubalgebra ℂ A => IsMulCommutative B) D)
    {x : A} (sa : star x = x) (comm : ∀ b ∈ D, x*b = b*x) : x ∈ D := by
  letI : IsMulCommutative D := hd.1
  let S := insert x (D : Set A)
  have c : ∀ a ∈ S, ∀ b ∈ S, a*b = b*a := by
    rintro a (rfl|ha) b (rfl|hb)
    · rfl
    · exact comm _ hb
    · exact (comm _ ha).symm
    · exact setLike_mul_comm ha hb
  have s : ∀ b ∈ S, star b ∈ S := by
    rintro b (rfl|hb)
    · exact Or.inl sa
    · exact Or.inr (star_mem hb)
  have h := StarAlgebra.isMulCommutative_adjoin ℂ c (fun a ha b hb => c a ha _ (s b hb))
  have le : D ≤ StarAlgebra.adjoin ℂ S := fun _ hb =>
    StarAlgebra.subset_adjoin ℂ S (Or.inr hb)
  exact hd.2 h le (StarAlgebra.subset_adjoin ℂ S (Or.inl rfl))

theorem diagonal [FiniteDimensional ℂ A] (D : StarSubalgebra ℂ A)
    (h : IsMulCommutative D) :
    ∃ (I : Type) (_ : Fintype I), Nonempty (D ≃⋆ₐ[ℂ] (I → ℂ)) := by
  letI : IsClosed (D : Set A) := D.toSubalgebra.toSubmodule.closed_of_finiteDimensional
  letI : CommCStarAlgebra D := { (inferInstance : CStarAlgebra D) with
    mul_comm := fun a b => Subtype.ext (setLike_mul_comm a.property b.property) }
  letI : FiniteDimensional ℂ D := inferInstanceAs (FiniteDimensional ℂ D.toSubalgebra.toSubmodule)
  exact FiniteGelfand.diagonal D

end
end Microstates.FiniteMasa
