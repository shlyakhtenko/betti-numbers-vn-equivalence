import Microstates.EdgeCuts
import Microstates.WickOutput

namespace Microstates.EdgeLaw
open CutJet CutCovariance EdgeShift EdgeCuts
noncomputable section
variable {A : Type} [CStarAlgebra A] (p q : A) (τ : A →ₗ[ℂ] ℂ)
    (B : StarSubalgebra ℂ A) (s : ℕ → A)

def lifted (x : A) (d : Cuts A) : Prop :=
  ∃ e, Jet B s (scalar τ) x e ∧ route p q e = d

variable {p q τ B s} {x y : A} {d e : Cuts A}

theorem base (h : x ∈ B) : lifted p q τ B s x 0 :=
  ⟨0,.base h,(route p q).map_zero⟩

theorem add (a : lifted p q τ B s x d) (b : lifted p q τ B s y e) :
    lifted p q τ B s (x+y) (d+e) := by
  obtain ⟨u,hu,rfl⟩ := a
  obtain ⟨v,hv,rfl⟩ := b
  exact ⟨_,.add hu hv,(route p q).map_add _ _⟩

theorem mul (a : lifted p q τ B s x d) (b : lifted p q τ B s y e) :
    lifted p q τ B s (x*y) (prod x y d e) := by
  obtain ⟨u,hu,rfl⟩ := a
  obtain ⟨v,hv,rfl⟩ := b
  exact ⟨_,.mul hu hv,product p q _ _ _ _⟩

theorem times (a : lifted p q τ B s x 0) (b : lifted p q τ B s y 0) :
    lifted p q τ B s (x*y) 0 := by
  have eq : prod x y (0 : Cuts A) 0 = 0 := by funext n a b; simp [prod]
  exact eq ▸ mul a b

def constants (p q : A) (τ : A →ₗ[ℂ] ℂ) (B : StarSubalgebra ℂ A) (s : ℕ → A) :
    StarSubalgebra ℂ A where
  carrier := {x | lifted p q τ B s x 0 ∧ lifted p q τ B s (star x) 0}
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

def enlarged (p q : A) (B : StarSubalgebra ℂ A) (s : ℕ → A) :=
  StarAlgebra.adjoin ℂ (insert (edge p q (s 0)) (B : Set A))

theorem liftJet (h : Pair p q) (tr : ∀ a b, τ (a*b) = τ (b*a))
    (hp : p ∈ B) (hq : q ∈ B) (sa : star (s 0) = s 0)
    (j : Jet (enlarged p q B s) (tail p q s) (scalar τ) x d) :
    lifted p q τ B s x d := by
  induction j with
  | base a =>
    have le : enlarged p q B s ≤ constants p q τ B s := by
      apply StarAlgebra.adjoin_le
      rintro y (rfl | hy)
      · have k : lifted p q τ B s (edge p q (s 0)) 0 :=
          ⟨_,extract p q τ hp hq 0,first p q τ h tr⟩
        exact ⟨k,by rw [adjoint p q h sa]; exact k⟩
      · exact ⟨base hy,base (B.star_mem' hy)⟩
    exact (le a).1
  | letter m => exact EdgeCuts.next p q τ h tr hp hq m
  | add _ _ a b => exact add a b
  | mul _ _ a b => exact mul a b
  | sub _ _ a b =>
    obtain ⟨u,hu,rfl⟩ := a
    obtain ⟨v,hv,rfl⟩ := b
    exact ⟨_,.sub hu hv,(route p q).map_sub _ _⟩
  | smul c _ a =>
    obtain ⟨u,hu,rfl⟩ := a
    exact ⟨_,.smul c hu,(route p q).map_smul _ _⟩

theorem law (h : Pair p q) (tr : ∀ a b, τ (a*b) = τ (b*a))
    (hp : p ∈ B) (hq : q ∈ B) (sa : star (s 0) = s 0)
    (L : Law τ B s (scalar τ)) :
    Law τ (enlarged p q B s) (tail p q s) (scalar τ) := by
  intro x d j n
  obtain ⟨e,he,rfl⟩ := liftJet h tr hp hq sa j
  have v (m : ℕ) : τ (edge p q (s m)*x) = outer p q e m 1 1 := by
    rw [edge,add_mul,map_add,outer,one_mul,one_mul,mul_one,mul_one]
    rw [mul_assoc,mul_assoc,tr p,← mul_assoc (s m),mul_assoc (s m),mul_assoc (s m),
      L (cross q p τ he hq hp),mul_assoc q,mul_assoc,tr q,
      mul_assoc (s m),mul_assoc (s m),L (cross p q τ he hp hq),one_mul,mul_one,one_mul,mul_one,add_comm]
  change _ = e n 1 1 - outer p q e n 1 1 + outer p q e (n+1) 1 1
  rw [tail,add_mul,sub_mul,map_add,map_sub,v,v,L he]

end
end Microstates.EdgeLaw
