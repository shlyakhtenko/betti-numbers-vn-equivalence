import Microstates.BlockEntry

namespace Microstates.BlockMap
open MatrixData BlockEntry CStarAbsorption
open scoped ComplexOrder Classical
noncomputable section
variable {A B I : Type} [CStarAlgebra A] [CStarAlgebra B] [Fintype I]
    {o : I → I} {p v : I → A} {q u : I → B}

theorem transport (s : System o p v) (t : System o q u)
    (root : ∀ i, o (o i) = o i)
    (mini : ∀ i x, ∃ c : ℂ, p i*x*p i = c • p i)
    (sep : ∀ i j, o i ≠ o j → ∀ x, p i*x*p j = 0) :
    ∃ l : A →⋆ₐ[ℂ] B, (∀ x, ∃ c : I → I → ℂ, l x = realize u c) ∧
      ∀ x i j (a : ℂ), entry v x i j = a • p (o i) → entry u (l x) i j = a • q (o i) := by
  choose c e z using scalar s root mini sep
  let f := fun x => realize u (c x)
  have r (x : A) (i j : I) : entry u (f x) i j = c x i j • q (o i) :=
    realize_entry t _ (z x) i j
  have tr (x : A) (i j : I) (a : ℂ) (h : entry v x i j = a • p (o i)) :
      entry u (f x) i j = a • q (o i) := by
    rw [r,smul_left_injective ℂ (s.ne (o i)) ((e x i j).symm.trans h)]
  have sm (a : ℂ) (x : A) : f (a • x) = a • f x := by
    apply BlockEntry.ext t
    intro i j
    have lin {R : Type} [CStarAlgebra R] (w : I → R) (y : R) :
        entry w (a • y) i j = a • entry w y i j := by rw [entry,entry,mul_smul_comm,smul_mul_assoc]
    rw [lin u,r x,smul_smul]
    apply tr
    rw [lin v,e,smul_smul]
  have one : f 1 = 1 := by
    apply BlockEntry.ext t
    intro i j
    by_cases h : i = j
    · subst j
      rw [tr _ i i 1 (by rw [entry,mul_one,(s.link i).left,one_smul]),one_smul,
        entry,mul_one,(t.link i).left]
    · rw [tr _ i j 0 (by rw [entry,mul_one,delta s i j h,zero_smul]),zero_smul,
        entry,mul_one,delta t i j h]
  refine ⟨{ toFun := f
            map_one' := one
            map_zero' := by simpa using sm 0 1
            map_add' := ?_
            map_mul' := ?_
            map_star' := ?_
            commutes' := ?_ },fun x => ⟨c x,rfl⟩,tr⟩
  · intro x y
    apply BlockEntry.ext t
    intro i j
    have mul {R : Type} [CStarAlgebra R] (d : I → R) (idem : ∀ i, d i*d i = d i) (k : I) :
        (c x i k • d (o i)) * (c y k j • d (o k)) =
          (c x i k * c y k j) • d (o i) := by
      by_cases h : o i = o k
      · rw [← h,smul_mul_assoc,mul_smul_comm,idem,smul_smul]
      · rw [z x i k h,zero_smul,zero_mul,zero_mul,zero_smul]
    rw [product t]
    simp only [r x,r y,mul q t.blocks.idem,← Finset.sum_smul]
    apply tr
    rw [product s]
    simp only [e,mul p s.blocks.idem,Finset.sum_smul]
  · intro x y
    apply BlockEntry.ext t
    intro i j
    have add {R : Type} [CStarAlgebra R] (w : I → R) (a b : R) :
        entry w (a+b) i j = entry w a i j + entry w b i j := by rw [entry,mul_add,add_mul]; rfl
    rw [add u,r x,r y,← add_smul]
    apply tr
    rw [add v,e,e,add_smul]
  · intro a
    rw [Algebra.algebraMap_eq_smul_one,sm,one,Algebra.algebraMap_eq_smul_one]
  · intro x
    apply BlockEntry.ext t
    intro i j
    have adj {R : Type} [CStarAlgebra R] (w : I → R) (y : R) :
        entry w (star y) i j = star (entry w y j i) := by simp [entry,star_mul,mul_assoc]
    rw [adj u,r x,star_smul,t.blocks.adj]
    by_cases h : o j = o i
    · rw [h]
      apply tr
      rw [adj v,e,star_smul,s.blocks.adj,h]
    · rw [z x j i h,star_zero,zero_smul,← zero_smul ℂ (q (o i))]
      apply tr
      rw [adj v,e,z x j i h,zero_smul,star_zero,zero_smul]

theorem unit_entry (s : System o p v) (root : ∀ i, o (o i) = o i) (k i j : I) :
    entry v (v k) i j = (if k = j ∧ i = o k then (1 : ℂ) else 0) • p (o i) := by
  rw [entry,mul_assoc]
  by_cases h : k = j
  · subst j
    rw [(s.link k).left]
    by_cases hi : i = o k
    · subst i
      simp only [s.anchor _ (root k),s.blocks.idem,root,if_true,and_self,one_smul]
    · rw [if_neg (fun e => hi e.2),zero_smul]
      calc
        _ = v i*p i*p (o k) := by rw [(s.link i).source]
        _ = 0 := by rw [mul_assoc,s.blocks.orth _ _ hi,mul_zero]
  · rw [delta s k j h,mul_zero,if_neg (fun e => h e.1),zero_smul]

theorem identify [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]
    (τ : FaithfulTracialState A) (σ : FaithfulTracialState B)
    (s : System o p v) (t : System o q u)
    (root : ∀ i, o (o i) = o i)
    (mini : ∀ i x, ∃ c : ℂ, p i*x*p i = c • p i)
    (sep : ∀ i j, o i ≠ o j → ∀ x, p i*x*p j = 0)
    (eq : ∀ i, σ.positiveMap (q i) = τ.positiveMap (p i))
    (D : StarSubalgebra ℂ B) (mem : ∀ i, u i ∈ D)
    (gen : ∀ M : StarSubalgebra ℂ B, (∀ i, q i ∈ M) → (∀ i, u i ∈ M) → D ≤ M) :
    ∃ l : A →⋆ₐ[ℂ] B, l.range = D ∧ ∀ x, σ.positiveMap (l x) = τ.positiveMap x := by
  obtain ⟨l,range,tr⟩ := transport s t root mini sep
  have hit (k : I) : l (v k) = u k := by
    apply BlockEntry.ext t
    intro i j
    exact (tr _ i j _ (unit_entry s root k i j)).trans (unit_entry t root k i j).symm
  refine ⟨l,le_antisymm ?_ ?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    obtain ⟨c,hc⟩ := range x
    change l x ∈ D
    rw [hc]
    have adj (i : I) : star (u i) ∈ D := star_mem (mem i)
    exact D.sum_mem fun i _ => D.sum_mem fun j _ =>
      D.smul_mem (D.mul_mem (adj i) (mem j)) _
  · apply gen
    · intro i
      exact ⟨star (v i)*v i,by change l (star (v i)*v i) = q i; rw [map_mul,map_star,hit,(t.link i).right]⟩
    · exact fun i => ⟨v i,hit i⟩
  · intro x
    rw [BlockEntry.trace σ t,BlockEntry.trace τ s]
    apply Finset.sum_congr rfl
    intro i _
    obtain ⟨a,ha,_⟩ := scalar s root mini sep x i i
    rw [tr x i i a ha,ha,map_smul,map_smul,eq]

end
end Microstates.BlockMap
