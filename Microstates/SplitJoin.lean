import Microstates.TraceContraction

namespace Microstates.SplitJoin
open MatrixTuple WordDerivative TraceDerivative TraceProducts TraceRecursion MicrostateProfile
open TraceContraction
noncomputable section
variable {n r N : ℕ} (Y : Fin (n+r) → Mat N) (j : Fin r)
    (w : List (Fin (n+r))) (p : Words (Fin (n+r)))

theorem first :
    avg (N := N) (fun a b => derivative Y j a b w b a * product tr Y p) =
      ((TraceRecursion.split (Fin.natAdd n j) w p).map (product tr Y)).sum := by
  unfold derivative TraceRecursion.split
  induction cuts (Fin.natAdd n j) w with
  | nil => simp [avg]
  | cons q l ih =>
    simp only [List.map_cons,List.sum_cons,Matrix.add_apply,add_mul]
    rw [TraceContraction.add,ih,scale,TraceContraction.split]
    simp only [product,List.map_cons,List.prod_cons,mul_assoc]

theorem second (v : List (Fin (n+r))) :
    avg (fun a b => word Y w b a * (tr (derivative Y j a b v) * product tr Y p)) =
      (N:ℂ)⁻¹ ^ 2 * (((cuts (Fin.natAdd n j) v).map
        (fun q => (w ++ q.2 ++ q.1) :: p)).map (product tr Y)).sum := by
  unfold derivative
  induction cuts (Fin.natAdd n j) v with
  | nil => simp [avg,tr]
  | cons q l ih =>
    have ha (A B : Mat N) : tr (A+B) = tr A + tr B := by simp [tr,add_div]
    simp only [List.map_cons,List.sum_cons,ha,add_mul,mul_add]
    rw [TraceContraction.add,ih]
    congr 1
    simp_rw [← mul_assoc]
    rw [scale,TraceContraction.join]
    simp only [product,List.map_cons,List.prod_cons,word,List.map_append,List.prod_append,mul_assoc]

theorem prepend (v : List (Fin (n+r))) (l : List (Words (Fin (n+r)))) :
    ((l.map (fun t => v :: t)).map (product tr Y)).sum =
      tr (word Y v) * (l.map (product tr Y)).sum := by
  induction l with
  | nil => simp
  | cons q l ih =>
    simp only [List.map_cons,List.sum_cons,ih,mul_add]
    rfl

theorem rest :
    avg (fun a b => word Y w b a * variation Y j a b p) =
      (N:ℂ)⁻¹ ^ 2 * ((TraceRecursion.join (Fin.natAdd n j) w p).map (product tr Y)).sum := by
  induction p with
  | nil => simp [variation,TraceRecursion.join,avg]
  | cons v p ih =>
    simp only [variation,TraceRecursion.join,List.map_append,List.sum_append,mul_add]
    rw [TraceContraction.add,second,prepend]
    congr 1
    simp_rw [mul_left_comm (word Y w _ _) (tr (word Y v)),mul_comm (tr (word Y v))]
    rw [scale,ih]
    ring

theorem contract :
    avg (fun a b => term Y j a b w p) =
      ((TraceRecursion.split (Fin.natAdd n j) w p).map (product tr Y)).sum +
      (N:ℂ)⁻¹ ^ 2 * ((TraceRecursion.join (Fin.natAdd n j) w p).map (product tr Y)).sum := by
  unfold term
  rw [TraceContraction.add,first,rest]

end
end Microstates.SplitJoin
