import Microstates.MinimalAction

namespace Microstates.MinimalLaw
open CutJet CornerWick JetLinear Repack CutCovariance JetUnion JetRepack MinimalAction
noncomputable section
variable {A : Type} [CStarAlgebra A] {p x : A} {τ : A →ₗ[ℂ] ℂ}
    {B : StarSubalgebra ℂ A} {s : ℕ → A} {w : A} {d : Cuts A}

theorem letter (h : Blocks (single p)) (hs : p*x = x) (hc : p*x = x*p)
    (hz : Centered (single p) τ x)
    (mini : ∀ b ∈ B, ∃ c : ℂ, p*b*p = c • p)
    (bi : Bi d) (hd : ∀ a b, d 0 a b = corner (single p) τ a b) :
    Acts p τ B x x d := by
  refine ⟨bi,?_⟩
  intro y f hf g b hb k
  obtain ⟨c,eq⟩ := mini b hb
  have red (n : ℕ) : W p τ x n*b*x = c • (W p τ x n*x) := by
    calc
      _ = W p τ x n*b*(p*x) := by rw [hs]
      _ = _ := by rw [← mul_assoc,cut h hc eq,smul_mul_assoc]
  have good : Good (single p) τ x y f := by
    intro i m
    cases i
    simpa only [mul_one,W] using g 1 B.one_mem m
  have a := raise (single p) τ x h (fun _ => hc) hz hf good d hd () k
  change τ (W p τ x (k+1)*(x*y)) = prod x y d f 0 (W p τ x k) 1 at a
  have z : d 0 (W p τ x k*b) (y*1) = c*d 0 (W p τ x k) (y*1) := by
    have m : W p τ x k*p = W p τ x k := by
      simpa only [if_true] using right (single p) τ x h (fun _ => hc) () () k
    rw [hd,hd]
    simp only [corner,Fintype.sum_unique,single,cut h hc eq,m,map_smul,smul_eq_mul,mul_assoc]
  rw [← mul_assoc,red,smul_mul_assoc,mul_assoc,map_smul,a,prod,prod,z,red,hf.scaleL,
    smul_eq_mul,mul_add]

theorem action (h : Blocks (single p)) (hs : p*s 0 = s 0) (hc : p*s 0 = s 0*p)
    (hz : Centered (single p) τ (s 0))
    (mini : ∀ b ∈ B, ∃ c : ℂ, p*b*p = c • p)
    (j : Jet B (part color s false) (part color (initial (single p) τ) false) w d) :
    Acts p τ B (s 0) w d := by
  induction j with
  | base b => exact constant b
  | add _ _ a b => exact plus a b
  | sub _ _ a b => simpa only [neg_one_smul,sub_eq_add_neg] using plus a (scale (-1) b)
  | smul c _ a => exact scale c a
  | mul _ _ a b => exact times a b
  | letter m =>
    have hk := (supports (single p) τ (fun _ => ⊤) (by simp) false).bi.single m
    cases m with
    | zero => exact letter h hs hc hz mini hk (fun _ _ => rfl)
    | succ k =>
      refine ⟨hk,?_⟩
      intro y f hf g b _ n
      have z : f 0 0 1 = 0 := by simpa using hf.scaleL 0 0 0 1
      simp [part,color,prod,atom,z]

theorem absorb (h : Blocks (single p)) (tr : ∀ a b, τ (a*b) = τ (b*a))
    (j : Jet B (part color s false) (part color (initial (single p) τ) false) w d) :
    ∀ a b, d 0 (p*a) b = d 0 a b := by
  induction j with
  | base => intros; rfl
  | add _ _ i k => intros; simp only [Pi.add_apply,i,k]
  | sub _ _ i k => intros; simp only [Pi.sub_apply,i,k]
  | smul _ _ i => intros; simp only [Pi.smul_apply,i]
  | mul _ _ i k =>
    intro a b
    rw [prod,prod,i,mul_assoc,k]
  | letter m =>
    intro a b
    cases m with
    | succ m => simp [atom]
    | zero =>
      have pp : p*p = p := h.idem ()
      change corner (single p) τ (p*a) b = corner (single p) τ a b
      simp only [corner,Fintype.sum_unique,single]
      rw [mul_assoc,tr p, mul_assoc,pp]

theorem first (h : Blocks (single p)) (tr : ∀ a b, τ (a*b) = τ (b*a))
    (hs : p*s 0 = s 0) (hc : p*s 0 = s 0*p)
    (hz : Centered (single p) τ (s 0))
    (mini : ∀ b ∈ B, ∃ c : ℂ, p*b*p = c • p) :
    Law τ B (part color s false) (part color (initial (single p) τ) false) := by
  intro y f j n
  cases n with
  | succ k =>
    rw [JetWick.inactive j (k+1) (fun _ _ => rfl)]
    simp [part,color]
  | zero =>
    have a := action h hs hc hz mini j
    have z := a.2 JetLinear.zero (start h hc hz tr mini) 1 B.one_mem 0
    have e := absorb h tr j 1 1
    rw [mul_one] at e
    simpa [W,q,single,mul_one,prod,hs,part,color,e] using z

end
end Microstates.MinimalLaw
