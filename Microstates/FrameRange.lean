import Microstates.FrameCoding

namespace Microstates.FrameRange
open CornerChart FrameMatrix FrameCoding
variable {A B C : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [Ring B] [StarRing B] [Algebra ℂ B] [Ring C] [StarRing C] [Algebra ℂ C]
    {p q : A} (D : Chart B A p) (E : Chart C A q) {n : ℕ} (v : Fin n → A)
noncomputable section
local notation "Mat" => Matrix (Fin n) (Fin n)

theorem matrix_mul (a b : Mat B) :
    (a*b).map D.inc = a.map D.inc * b.map D.inc := by
  ext i j
  simp only [Matrix.map_apply,Matrix.mul_apply,map_sum,D.mul]

theorem right (hp : ∀ i, v i*p = v i) (hq : ∀ i, q*v i = v i) (b : Mat B) :
    forward D E v (back D E v b) = forward D E v 1 * b * forward D E v 1 := by
  suffices e : (forward D E v (back D E v b)).map D.inc =
      (forward D E v 1 * b * forward D E v 1).map D.inc by
    ext i j
    apply faithful D
    exact congrArg (fun a : Mat A => a i j) e
  rw [lift D E v hp,matrix_mul D,matrix_mul D,lift D E v hp,E.unit]
  change encode v (E.inc (E.read (decode v (b.map D.inc)))) = _
  rw [E.right,supported v _ hq (symm E),project v _ hq (symm E)]

def chart (hp : ∀ i, v i*p = v i) (hq : ∀ i, q*v i = v i) (h : ∑ i, v i*star (v i) = q) :
    Chart C (Mat B) (forward D E v 1) where
  inc := forward D E v
  read := back D E v
  left := left D E v hp h
  right := right D E v hp hq
  unit := rfl
  mul := mul D E v hp h
  adj := adj D E v hp

end
end Microstates.FrameRange
