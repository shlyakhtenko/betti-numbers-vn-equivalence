import Microstates.FrameEntries
import Mathlib.LinearAlgebra.Matrix.Hermitian

namespace Microstates.FrameMatrix
open FrameEntries
variable {A : Type*} [Ring A] [StarRing A] {n : ℕ} (v : Fin n → A) {q : A}

def encode (a : A) : Matrix (Fin n) (Fin n) A := Matrix.of (entry v a)

def decode (b : Matrix (Fin n) (Fin n) A) : A := ∑ i, ∑ j, v i*b i j*star (v j)

theorem recover (h : ∑ i, v i*star (v i) = q) (a : A) (ha : q*a*q = a) :
    decode v (encode v a) = a := FrameEntries.recover v h a ha

theorem project (b : Matrix (Fin n) (Fin n) A) (hv : ∀ i, q*v i = v i) (sq : star q = q) :
    encode v (decode v b) = encode v q * b * encode v q := by
  have hs (i) : star (v i)*q = star (v i) := by simpa only [star_mul,sq] using congrArg star (hv i)
  ext i j
  simp only [encode,decode,entry,Matrix.of_apply,Matrix.mul_apply,hs,Finset.sum_mul,
    Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

theorem supported (b : Matrix (Fin n) (Fin n) A) (hv : ∀ i, q*v i = v i) (sq : star q = q) :
    q*decode v b*q = decode v b := by
  have hs (i) : star (v i)*q = star (v i) := by simpa only [star_mul,sq] using congrArg star (hv i)
  simp only [decode,Finset.mul_sum,Finset.sum_mul,← mul_assoc,hv]
  simp only [mul_assoc,hs]

end Microstates.FrameMatrix
