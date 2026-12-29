import Microstates.CornerChart

namespace Microstates.FrameCoding
open CornerChart FrameMatrix
variable {A B C : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [Ring B] [StarRing B] [Algebra ℂ B] [Ring C] [StarRing C] [Algebra ℂ C]
    {p q : A} (D : Chart B A p) (E : Chart C A q) {n : ℕ} (v : Fin n → A)
noncomputable section
local notation "Mat" => Matrix (Fin n) (Fin n)

def forward : C →ₗ[ℂ] Mat B where
  toFun a := (encode v (E.inc a)).map D.read
  map_add' a b := by
    ext i j
    simp [encode,FrameEntries.entry,mul_add,add_mul]
  map_smul' c a := by
    ext i j
    simp [encode,FrameEntries.entry]

def back : Mat B →ₗ[ℂ] C where
  toFun b := E.read (decode v (b.map D.inc))
  map_add' a b := by
    simp [decode,mul_add,add_mul,Finset.sum_add_distrib]
  map_smul' c a := by
    simp [decode,← Finset.smul_sum]

variable (hp : ∀ i, v i*p = v i) (hq : ∀ i, q*v i = v i) (h : ∑ i, v i*star (v i) = q)

include hp in
theorem lift (a : C) :
    (forward D E v a).map D.inc = encode v (E.inc a) := by
  ext i j
  exact (D.right _).trans (FrameEntries.corner v (symm D) hp _ i j)

include hp h in
theorem left (a : C) : back D E v (forward D E v a) = a := by
  change E.read (decode v ((forward D E v a).map D.inc)) = a
  rw [lift D E v hp,recover v h _ (by rw [(support E a).1,(support E a).2]),E.left]

include hp in
theorem at_entry (a : C) (i j : Fin n) :
    D.inc (forward D E v a i j) = FrameEntries.entry v (E.inc a) i j :=
  congrArg (fun b => b i j) (lift D E v hp a)

include hp h in
theorem mul (a b : C) :
    forward D E v (a*b) = forward D E v a * forward D E v b := by
  ext i j
  apply faithful D
  rw [at_entry D E v hp,E.mul,FrameEntries.product v h _ _ (support E a).2,
    Matrix.mul_apply,map_sum]
  simp only [D.mul,at_entry D E v hp]

include hp in
theorem adj (a : C) : forward D E v (star a) = star (forward D E v a) := by
  ext i j
  apply faithful D
  change D.inc _ = D.inc (star (forward D E v a j i))
  rw [D.adj,at_entry D E v hp,at_entry D E v hp,E.adj,FrameEntries.adj]

end
end Microstates.FrameCoding
