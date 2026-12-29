import Microstates.CornerAction

namespace Microstates.MinimalAction
open CutJet CornerWick JetLinear Repack CutCovariance JetUnion JetRepack
noncomputable section
variable {A : Type} [CStarAlgebra A] (p : A) (τ : A →ₗ[ℂ] ℂ)
    (B : StarSubalgebra ℂ A) (x : A)

def single (p : A) (_ : Unit) := p
def W (n : ℕ) := q (single p) τ x () n

def Test (y : A) (f : Cuts A) : Prop :=
  ∀ b ∈ B, ∀ k, τ (W p τ x (k+1)*b*y) = f 0 (W p τ x k*b) 1

def Acts (w : A) (d : Cuts A) : Prop :=
  Bi d ∧ ∀ ⦃y f⦄, Bi f → Test p τ B x y f → Test p τ B x (w*y) (prod w y d f)

variable {p τ B x} {w z : A} {d e : Cuts A}

theorem plus (a : Acts p τ B x w d) (b : Acts p τ B x z e) :
    Acts p τ B x (w+z) (d+e) := by
  refine ⟨a.1.add b.1,?_⟩
  intro y f hf g v hv k
  rw [add_mul,mul_add,map_add,a.2 hf g v hv k,b.2 hf g v hv k]
  simp only [prod,Pi.add_apply,mul_add,hf.addL]
  abel

theorem scale (c : ℂ) (a : Acts p τ B x w d) :
    Acts p τ B x (c • w) (c • d) := by
  refine ⟨a.1.scale c,?_⟩
  intro y f hf g v hv k
  rw [smul_mul_assoc,mul_smul_comm,map_smul,a.2 hf g v hv k]
  simp [prod,hf.scaleL,mul_add]

theorem times (a : Acts p τ B x w d) (b : Acts p τ B x z e) :
    Acts p τ B x (w*z) (prod w z d e) := by
  refine ⟨a.1.product b.1 _ _,?_⟩
  intro y f hf g
  rw [mul_assoc,JetLinear.assoc]
  exact a.2 (b.1.product hf _ _) (b.2 hf g)

theorem constant (h : w ∈ B) : Acts p τ B x w 0 := by
  refine ⟨JetLinear.zero,?_⟩
  intro y f hf g v hv k
  rw [← mul_assoc,mul_assoc _ v w,g _ (B.mul_mem hv h),prod,mul_assoc _ v w]
  simp

theorem block (pp : p*p = p) (sa : star p = p) : Blocks (single p) :=
  ⟨fun _ => pp,fun i j h => (h (Subsingleton.elim i j)).elim,fun _ => sa⟩

theorem cut (h : Blocks (single p)) (hc : p*x = x*p) {b : A} {c : ℂ}
    (hb : p*b*p = c • p) (k : ℕ) : W p τ x k*b*p = c • W p τ x k := by
  have eq : W p τ x k*p = W p τ x k := by
    simpa only [if_true] using right (single p) τ x h (fun _ => hc) () () k
  calc
    _ = W p τ x k*(p*b*p) := by rw [← mul_assoc,← mul_assoc,eq]
    _ = _ := by rw [hb,mul_smul_comm,eq]

theorem start (h : Blocks (single p)) (hc : p*x = x*p)
    (hz : Centered (single p) τ x) (tr : ∀ a b, τ (a*b) = τ (b*a))
    (mini : ∀ b ∈ B, ∃ c : ℂ, p*b*p = c • p) :
    Test p τ B x 1 0 := by
  intro b hb k
  obtain ⟨c,eq⟩ := mini b hb
  have l (n : ℕ) : p*W p τ x n = W p τ x n := by
    unfold W
    induction n using Nat.twoStepInduction with
    | zero => exact h.idem ()
    | one => rw [q,← mul_assoc]; exact congrArg (· * x) (h.idem ())
    | more n a d => rw [q,mul_sub,← mul_assoc,d,mul_smul_comm,a]
  have m := congrArg τ (cut (τ := τ) h hc eq (k+1))
  rw [tr _ p,← mul_assoc,l,map_smul,show τ (W p τ x (k+1)) = 0 from hz () k,smul_zero] at m
  rw [mul_one]
  exact m

end
end Microstates.MinimalAction
