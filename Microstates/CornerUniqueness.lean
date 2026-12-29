import Microstates.CornerMarginal
import Microstates.TraceFromCorner

/-! Joint laws for two representations agreeing on the old algebra and
on the freely attached summand. -/
namespace Microstates.CornerUniqueness
open CornerMarginal CStarAbsorption CornerWord
open scoped ComplexOrder
noncomputable section
variable {R : Type} [Ring R] [Algebra ℂ R] {p : R}

def cut (P : Subalgebra ℂ R) (hp : p ∈ P) (he : p*p = p) : Piece p where
  space := {
    carrier := {x | x ∈ P ∧ p*x = x ∧ x*p = x}
    add_mem' := by
      rintro x y ⟨hx,l,r⟩ ⟨hy,u,v⟩
      exact ⟨P.add_mem hx hy,by rw [mul_add,l,u],by rw [add_mul,r,v]⟩
    zero_mem' := ⟨P.zero_mem,mul_zero _,zero_mul _⟩
    smul_mem' := by
      rintro c x ⟨hx,l,r⟩
      exact ⟨P.smul_mem hx c,by rw [mul_smul_comm,l],by rw [smul_mul_assoc,r]⟩ }
  unit := ⟨hp,he,he⟩
  mult := by
    rintro x y ⟨hx,l,_⟩ ⟨hy,_,r⟩
    exact ⟨P.mul_mem hx hy,by rw [← mul_assoc,l],by rw [mul_assoc,r]⟩
  supp := fun _ h => h.2

theorem compare (s : Bool → Piece p) (φ ψ : R →ₗ[ℂ] ℂ) (hn : φ p ≠ 0)
    (hm : ∀ i x, x ∈ (s i).space → φ x = ψ x)
    (hf : FreeFactorFamily (fun i => unital (s i)) (restrictTrace p φ))
    (hg : FreeFactorFamily (fun i => unital (s i)) (restrictTrace p ψ))
    (x : R) (hx : x ∈ Algebra.adjoin ℂ {x | ∃ i, x ∈ unital (s i)}) :
    φ (p*x) = ψ (p*x) := by
  have e := hm false p (s false).unit
  have h := free_marginal_state_unique _ _ _
    (by rw [restrict_apply,mul_one,inv_mul_cancel₀ hn])
    (by rw [restrict_apply,mul_one,← e,inv_mul_cancel₀ hn])
    (fun i a ha => by rw [restrict_apply,restrict_apply,← e,hm i _ ha.2]) hf hg hx
  rw [restrict_apply,restrict_apply,← e] at h
  exact mul_left_cancel₀ (inv_ne_zero hn) h

variable {A B : Type} [CStarAlgebra A] [PartialOrder A] [CStarAlgebra B] [PartialOrder B]
  (τ : FaithfulTracialState A) (σ : FaithfulTracialState B)
  (f : R →ₐ[ℂ] A) (g : R →ₐ[ℂ] B) (P : Subalgebra ℂ R) (N : Piece p)
local notation "t" => τ.positiveMap
local notation "u" => σ.positiveMap

def factors (hp : p ∈ P) : Bool → Piece p
  | false => cut P hp (N.supp p N.unit).1
  | true => N

theorem unique (hp : p ∈ P) (hn : t (f p) ≠ 0)
    (hold : ∀ x ∈ P, t (f x) = u (g x)) (hnew : ∀ x ∈ N.space, t (f x) = u (g x))
    {S : Bool → Set A} {T : Bool → Set B}
    (hf : Free τ S) (hg : Free σ T)
    (hs : ∀ i x, x ∈ (factors P N hp i).space → f x ∈ S i)
    (ht : ∀ i x, x ∈ (factors P N hp i).space → g x ∈ T i)
    {z : R} (hz : z ∈ Algebra.adjoin ℂ ((P : Set R) ∪ (N.space : Set R))) :
    t (f z) = u (g z) := by
  let φ := τ.positiveMap.toLinearMap.comp f.toLinearMap
  let ψ := σ.positiveMap.toLinearMap.comp g.toLinearMap
  have m : ∀ i x, x ∈ (factors P N hp i).space → φ x = ψ x := by
    rintro (_|_) x hx
    · exact hold x hx.1
    · exact hnew x hx
  have hn' : u (g p) ≠ 0 := (hold p hp) ▸ hn
  have h := compare (factors P N hp) φ ψ hn m
    (transfer τ f _ S hn hs hf) (transfer σ g _ T hn' ht hg)
  refine TraceFromCorner.recover (φ := φ) (ψ := ψ) ?_ ?_ hold h ?_ ?_ hz
  · intro x y; change t (f (x*y)) = t (f (y*x)); rw [map_mul f,map_mul f,τ.tracial]
  · intro x y; change u (g (x*y)) = u (g (y*x)); rw [map_mul g,map_mul g,σ.tracial]
  · intro x hx
    apply Algebra.subset_adjoin
    refine ⟨false,includePiece _ ?_⟩
    have e := (N.supp p N.unit).1
    exact ⟨P.mul_mem (P.mul_mem hp hx) hp,by rw [← mul_assoc,← mul_assoc,e],
      by rw [mul_assoc _ p,e]⟩
  · intro x hx
    exact ⟨Algebra.subset_adjoin ⟨true,includePiece N hx⟩,N.supp x hx⟩

end
end Microstates.CornerUniqueness
