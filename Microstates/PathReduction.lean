import Microstates.CornerPath

/-! Stability of the path span under multiplication by old blocks and
by all other summands. -/
namespace Microstates.PathReduction
open CornerPath
open CStarAbsorption CornerWord
open scoped ComplexOrder
noncomputable section
variable {A I : Type} [CStarAlgebra A] [PartialOrder A]
    {τ : FaithfulTracialState A}
local notation "trc" => τ.positiveMap
variable {F : Family τ I} {i j k : I} {x y : A}

omit [PartialOrder A] in
private theorem recover {S : Submodule ℂ A} (hy : y ∈ S) (h : x-y ∈ S) : x ∈ S := by
  simpa using S.add_mem h hy

theorem terminal (h : Block F i k x) : x ∈ normal F k i := by
  by_cases ne : i = k
  · subst i
    let c := trc x / trc (F.p k)
    have e := F.supp k _ (F.unit k)
    have h' : Block F k k (x - c • F.p k) :=
      ⟨F.P.sub_mem h.1 (F.P.smul_mem (F.old k) c),
        by rw [mul_sub,h.2.1,mul_smul_comm,e.1],
        by rw [sub_mul,h.2.2,smul_mul_assoc,e.1]⟩
    exact recover ((normal F k k).smul_mem c (base F k))
      (mem (.last h' (center F k x)))
  · exact mem (.last h (off h ne))

theorem prepend (h : Block F i j x) (g : Path F k j true y) : x*y ∈ normal F k i := by
  by_cases ne : i = j
  · subst j
    let c := trc x / trc (F.p i)
    have e := F.supp i _ (F.unit i)
    have h' : Block F i i (x - c • F.p i) :=
      ⟨F.P.sub_mem h.1 (F.P.smul_mem (F.old i) c),
        by rw [mul_sub,h.2.1,mul_smul_comm,e.1],
        by rw [sub_mul,h.2.2,smul_mul_assoc,e.1]⟩
    have a := mem (Path.old h' (center F i x) g)
    rw [sub_mul,smul_mul_assoc,support g] at a
    exact recover ((normal F k i).smul_mem c (mem g)) a
  · exact mem (.old h (off h ne) g)

theorem insertNew (ne : i ≠ k) (h : x ∈ F.N i) (g : Path F k i false y) :
    x*y ∈ normal F k i := by
  let c := trc x / trc (F.p i)
  have h' := (F.N i).sub_mem h ((F.N i).smul_mem c (F.unit i))
  have a := mem (Path.fresh ne h' (center F i x) g)
  rw [sub_mul,smul_mul_assoc,support g] at a
  exact recover ((normal F k i).smul_mem c (mem g)) a

theorem old (h : Block F i j x) (g : y ∈ normal F k j) : x*y ∈ normal F k i := by
  unfold normal at g
  induction g using Submodule.span_induction with
  | mem z hz =>
    rcases hz with ⟨rfl,rfl⟩ | ⟨b,hb⟩
    · rw [h.2.2]; exact terminal h
    cases hb with
    | last a _ => exact terminal (join h a)
    | old a _ tail => rw [← mul_assoc]; exact prepend (join h a) tail
    | fresh ne a z tail => exact prepend h (.fresh ne a z tail)
  | zero => rw [mul_zero]; exact zero_mem _
  | add _ _ _ _ a b => rw [mul_add]; exact add_mem a b
  | smul c _ _ a => rw [mul_smul_comm]; exact Submodule.smul_mem _ c a

theorem fresh (ne : i ≠ k) (h : x ∈ F.N i) (g : y ∈ normal F k i) :
    x*y ∈ normal F k i := by
  unfold normal at g
  induction g using Submodule.span_induction with
  | mem z hz =>
    rcases hz with ⟨eq,_⟩ | ⟨b,hb⟩
    · exact (ne eq).elim
    cases hb with
    | last a z => exact insertNew ne h (.last a z)
    | old a z tail => exact insertNew ne h (.old a z tail)
    | fresh _ a _ tail =>
      rw [← mul_assoc]; exact insertNew ne (F.mult _ _ _ h a) tail
  | zero => rw [mul_zero]; exact zero_mem _
  | add _ _ _ _ a b => rw [mul_add]; exact add_mem a b
  | smul c _ _ a => rw [mul_smul_comm]; exact Submodule.smul_mem _ c a

end
end Microstates.PathReduction
