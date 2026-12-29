import Microstates.BasisComparison

namespace Microstates.BasisShuffle
open CStarAbsorption FreeBasis ThreeSteps WordAAP Filter
open scoped ComplexOrder Classical
noncomputable section
variable {A B C : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [CStarAlgebra C]
    (τ : FaithfulTracialState A) (σ : FaithfulTracialState B)
    (l : C →⋆ₐ[ℂ] A) (r : FreeGroup ℕ →* unitary A)
    (s : FreeGroup (ℕ ⊕ ℕ) →* unitary B) (J : A →⋆ₐ[ℂ] B)

def stable (θ : ℕ → A ≃⋆ₐ[ℂ] B) : StarSubalgebra ℂ A where
  carrier := {x | ∀ᶠ n in atTop, θ n x = J x}
  algebraMap_mem' c := Eventually.of_forall fun n => by rw [AlgHomClass.commutes,AlgHomClass.commutes]
  add_mem' := by
    intro x y hx hy
    filter_upwards [hx,hy] with n a b
    rw [map_add,map_add,a,b]
  mul_mem' := by
    intro x y hx hy
    filter_upwards [hx,hy] with n a b
    rw [map_mul,map_mul,a,b]
  star_mem' := by
    intro x hx
    filter_upwards [hx] with n a
    rw [map_star,map_star,a]

theorem gap_map (ht : ∀ x, σ.positiveMap (J x) = τ.positiveMap x)
    (x y : A) : gap σ (J x) (J y) = gap τ x y := by
  rw [gap,gap,← map_sub,traceHilbertInclusion_norm_of_traceHom τ σ J ht]

set_option maxHeartbeats 1600000 in
theorem pointwise (ha : Function.Surjective (traceGNSInclusion τ))
    (hb : Function.Surjective (traceGNSInclusion σ))
    (ht : ∀ x, σ.positiveMap (J x) = τ.positiveMap x)
    (h : Presents τ l r) (k : Presents σ (J.comp l) s)
    (inc : ∀ g, J (r g).val = (s (FreeGroup.map Sum.inl g)).val) :
    ∃ θ : ℕ → A ≃⋆ₐ[ℂ] B, (∀ n x, σ.positiveMap (θ n x) = τ.positiveMap x) ∧
      (∀ n c, θ n (l c) = J (l c)) ∧
      ∀ x ε, 0 < ε → ∀ᶠ n in atTop, gap σ (θ n x) (J x) < ε := by
  choose θ tr base fresh using fun n => BasisComparison.compare τ σ l (J.comp l) r
    (s.comp (FreeShuffle.iso n).toMonoidHom) ha hb (fun x => (ht (l x)).symm) h
    (reindex σ _ s k (FreeShuffle.iso n))
  refine ⟨θ,tr,base,?_⟩
  have old : Set.range l ⊆ stable J θ := by
    rintro _ ⟨c,rfl⟩
    exact Eventually.of_forall (fun n => base n c)
  have new (g : FreeGroup ℕ) : (r g).val ∈ stable J θ := by
    change ∀ᶠ n in atTop, θ n (r g).val = J (r g).val
    filter_upwards [FreeShuffle.eventually g] with n hn
    rw [fresh,inc]
    exact congrArg (fun w => (s w).val) hn
  intro x ε he
  obtain ⟨y,hy,gy⟩ := h.generate _ old new x _ (half_pos he)
  change ∀ᶠ n in atTop, θ n y = J y at hy
  filter_upwards [hy] with n hn
  have a := gap_map τ σ (θ n : A →⋆ₐ[ℂ] B) (tr n) y x
  change gap σ (θ n y) (θ n x) = _ at a
  rw [hn] at a
  have b : gap σ (θ n x) (J y) = gap τ y x := by
    rw [← a,gap,gap,← neg_sub (θ n x),map_neg,norm_neg]
  apply (triangle _ _ (J y) _).trans_lt
  rw [b,gap_map τ σ J ht]
  exact (add_lt_add gy gy).trans_eq (add_halves ε)

end
end Microstates.BasisShuffle
