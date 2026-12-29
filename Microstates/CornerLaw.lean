import Microstates.CornerCuts
import Microstates.MatrixFrame

namespace Microstates.CornerLaw
open CutJet CutCovariance CornerShift CornerCuts
open scoped ComplexOrder
noncomputable section
variable {A : Type} [CStarAlgebra A] (p : A) (τ : A →ₗ[ℂ] ℂ)
    (B : StarSubalgebra ℂ A) (s : ℕ → A)

def lifted (x : A) (d : Cuts A) : Prop :=
  ∃ e, Jet B s (scalar τ) x e ∧ route p e = d

variable {p τ B s} {x y : A} {d e : Cuts A}

theorem base (h : x ∈ B) : lifted p τ B s x 0 :=
  ⟨0,.base h,(route p).map_zero⟩

theorem add (a : lifted p τ B s x d) (b : lifted p τ B s y e) :
    lifted p τ B s (x+y) (d+e) := by
  obtain ⟨u,hu,rfl⟩ := a
  obtain ⟨v,hv,rfl⟩ := b
  exact ⟨_,.add hu hv,(route p).map_add _ _⟩

theorem mul (a : lifted p τ B s x d) (b : lifted p τ B s y e) :
    lifted p τ B s (x*y) (prod x y d e) := by
  obtain ⟨u,hu,rfl⟩ := a
  obtain ⟨v,hv,rfl⟩ := b
  exact ⟨_,.mul hu hv,product p _ _ _ _⟩

theorem times (a : lifted p τ B s x 0) (b : lifted p τ B s y 0) :
    lifted p τ B s (x*y) 0 := by
  have eq : prod x y (0 : Cuts A) 0 = 0 := by funext n a b; simp [prod]
  exact eq ▸ mul a b

def constants (p : A) (τ : A →ₗ[ℂ] ℂ) (B : StarSubalgebra ℂ A) (s : ℕ → A) :
    StarSubalgebra ℂ A where
  carrier := {x | lifted p τ B s x 0 ∧ lifted p τ B s (star x) 0}
  algebraMap_mem' c := ⟨base (B.algebraMap_mem c),base (B.star_mem' (B.algebraMap_mem c))⟩
  add_mem' := by
    intro a b ha hb
    exact ⟨by simpa using add ha.1 hb.1,by rw [star_add]; simpa using add ha.2 hb.2⟩
  mul_mem' := by
    intro a b ha hb
    exact ⟨times ha.1 hb.1,by rw [star_mul]; exact times hb.2 ha.2⟩
  star_mem' := by
    intro a ha
    exact ⟨ha.2,by rw [star_star]; exact ha.1⟩

def enlarged (p : A) (B : StarSubalgebra ℂ A) (s : ℕ → A) :=
  StarAlgebra.adjoin ℂ (insert (cut p (s 0)) (B : Set A))

theorem liftJet (h : p*p = p) (tr : ∀ a b, τ (a*b) = τ (b*a))
    (hp : p ∈ B) (ap : star p = p) (sa : star (s 0) = s 0)
    (j : Jet (enlarged p B s) (tail p s) (scalar τ) x d) :
    lifted p τ B s x d := by
  induction j with
  | base a =>
    have le : enlarged p B s ≤ constants p τ B s := by
      apply StarAlgebra.adjoin_le
      rintro y (rfl | hy)
      · have k : lifted p τ B s (cut p (s 0)) 0 :=
          ⟨_,extract p τ hp 0,first p τ h tr⟩
        exact ⟨k,by rw [adjoint p ap sa]; exact k⟩
      · exact ⟨base hy,base (B.star_mem' hy)⟩
    exact (le a).1
  | letter m => exact CornerCuts.next p τ h tr hp m
  | add _ _ a b => exact add a b
  | mul _ _ a b => exact mul a b
  | sub _ _ a b =>
    obtain ⟨u,hu,rfl⟩ := a
    obtain ⟨v,hv,rfl⟩ := b
    exact ⟨_,.sub hu hv,(route p).map_sub _ _⟩
  | smul c _ a =>
    obtain ⟨u,hu,rfl⟩ := a
    exact ⟨_,.smul c hu,(route p).map_smul _ _⟩

theorem law (h : p*p = p) (tr : ∀ a b, τ (a*b) = τ (b*a))
    (hp : p ∈ B) (ap : star p = p) (sa : star (s 0) = s 0)
    (L : Law τ B s (scalar τ)) :
    Law τ (enlarged p B s) (tail p s) (scalar τ) := by
  intro x d j n
  obtain ⟨e,he,rfl⟩ := liftJet h tr hp ap sa j
  have v (m : ℕ) : τ (cut p (s m)*x) = outer p e m 1 1 := by
    rw [cut,outer,one_mul,mul_one,mul_assoc,mul_assoc,tr p,mul_assoc (s m),
      L (sandwich he hp),one_mul,mul_one]
  change _ = e n 1 1 - outer p e n 1 1 + outer p e (n+1) 1 1
  rw [tail,add_mul,sub_mul,map_add,map_sub,v,v,L he]

theorem preserve [PartialOrder A] [StarOrderedRing A]
    (γ : CStarAbsorption.FaithfulTracialState A)
    (h : p*p = p) (hp : p ∈ B) (ap : star p = p)
    (sa : ∀ n, star (s n) = s n)
    (L : Law γ.positiveMap.toLinearMap B s (scalar γ.positiveMap.toLinearMap))
    (gen : ∀ M : StarSubalgebra ℂ A, B ≤ M → (∀ n, s n ∈ M) →
      ∀ x, x ∈ MomentClosure.close γ M) :
    MatrixFrame.Frame γ (enlarged p B s) := by
  refine ⟨tail p s,law h γ.tracial hp ap (sa 0) L,?_,?_⟩
  · intro n
    rw [tail,star_add,star_sub,adjoint p ap (sa _),adjoint p ap (sa _),sa]
  · intro M le hm
    have sub : B ≤ M := fun _ hx => le (StarAlgebra.subset_adjoin ℂ _ (Or.inr hx))
    apply gen M sub
    exact (generates p h s M (sub hp)).mpr
      ⟨le (StarAlgebra.subset_adjoin ℂ _ (Or.inl rfl)),hm⟩

end
end Microstates.CornerLaw
