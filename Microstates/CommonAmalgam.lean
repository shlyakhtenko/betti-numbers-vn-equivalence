import Microstates.NextAmalgam
import Microstates.JointStage
import Microstates.StageTwist

namespace Microstates.CommonAmalgam
open StageModel StagePairs StageBase CommonStage Transvection SemidirectProduct
noncomputable section
variable (n : ℕ)

abbrev family := StageProduct.family (Flips n) JointStage.family
abbrev Side := Flips n × JointStage.J

theorem mapped (i : Fin 3 × Bool) : (family n i).map (inc n) = previous n i := by
  rcases i with ⟨j,_|_⟩
  · rw [show previous n (j,false) = D (n+4) n from rfl,← StageInclusion.iota_D (by omega : n ≤ n+3),
      inc,← Subgroup.map_map]
    congr 1
    apply le_antisymm
    · rintro _ ⟨⟨d,k⟩,hk,rfl⟩
      have e : k = 1 := hk
      subst k
      simp [combine]
    · intro d hd
      exact ⟨(⟨d,hd⟩,1),(⊥ : Subgroup LocalWords.K).one_mem,by simp [combine]⟩
  · exact StageBase.mapped n

def aux := StagePushout.includeRight (fresh n) (family n) (previous n) (inc n)
  (StageBase.injective n) (mapped n)

def join : Side n ≃* Stage (family n) :=
  ((MulEquiv.refl (Flips n)).prodCongr JointStage.equiv).trans
    (StageProduct.equiv (Flips n) JointStage.family)

theorem join_base (d : Flips n) (k : LocalWords.K) :
    join n (d,JointStage.incl (inr k)) = inr (d,k) := by
  change StageProduct.join (Flips n) JointStage.family
    (d,JointStage.toStage (JointStage.incl (inr k))) = _
  rw [JointStage.on_base,StageProduct.base]

variable (w : Fin 3 → G (n+1))
  (h : ∀ j d, d ∈ D (n+4) n → Commute (inr d) (w j))

def right : Side n →* common n :=
  (StageTwist.change n w h).comp ((aux n).comp (join n).toMonoidHom)

theorem embeddings : Function.Injective (includeP n) ∧ Function.Injective (right n w h) :=
  ⟨(CommonStage.embeddings n).1,(StageTwist.equiv n w h).injective.comp
    ((show Function.Injective (aux n) from StagePushout.injective _ _ _ _ _ _).comp
      (join n).injective)⟩

theorem fixed (x : P n) : StageTwist.change n w h (includeP n x) = includeP n x := by
  have e : (includeNext n).comp (NextAmalgam.left n) = includeP n := by
    apply StageModel.unique
    · intro k
      rw [MonoidHom.comp_apply,NextAmalgam.left_base,FreshStage.next_base,
        includeP,StageUnion.left_base]
    · intro j
      rw [MonoidHom.comp_apply,NextAmalgam.left_letter,kept,includeNext,lift_letter,
        includeP,StageUnion.left_letter]; rfl
  rw [← e,MonoidHom.comp_apply,← MonoidHom.comp_apply _ (includeNext n),StageTwist.fixed]

theorem right_base (d : Flips n) (k : LocalWords.K) :
    right n w h (d,JointStage.incl (inr k)) = includeP n (inr (inc n (d,k))) := by
  change StageTwist.change n w h (aux n (join n _)) = _
  rw [join_base,aux,StagePushout.agrees]
  exact fixed n w h _

theorem right_new (j : Fin 3) : right n w h (1,JointStage.noise j) =
    includeOld n (old n j) * includeNext n (w j) := by
  change StageTwist.change n w h (aux n (StageProduct.join (Flips n) JointStage.family
    (1,JointStage.toStage (JointStage.noise j)))) = _
  rw [JointStage.on_new,StageProduct.generator,aux,StagePushout.includeRight,
    MonoidHom.comp_apply,StagePushout.generator,StageUnion.right_letter,← letters]
  exact StageTwist.moved n w h j

theorem right_old (j : Fin 3) : right n w h (1,JointStage.incl (letter LocalWords.family j)) =
    includeOld n (kept n j) := by
  change StageTwist.change n w h (aux n (StageProduct.join (Flips n) JointStage.family
    (1,JointStage.toStage (JointStage.incl (letter LocalWords.family j))))) = _
  rw [JointStage.on_old,StageProduct.generator,aux,StagePushout.includeRight,
    MonoidHom.comp_apply,StagePushout.generator,StageUnion.right_letter,kept,letters,
    StageTwist.change,lift_letter]
  exact mul_one _

theorem universal {L : Type*} [Group L] (p : P n →* L) (q : Side n →* L)
    (hc : ∀ d k, p (inr (inc n (d,k))) = q (d,JointStage.incl (inr k))) :
    ∃! a : common n →* L, a.comp (includeP n) = p ∧ a.comp (right n w h) = q := by
  let e := StageTwist.equiv n w h
  let b := q.comp (join n).symm.toMonoidHom
  have eq (x : Side n) : b (join n x) = q x := congrArg q ((join n).symm_apply_apply x)
  have hb : ∀ x : Base n, p (inr (inc n x)) = b (inr x) := by
    rintro ⟨d,k⟩
    rw [hc,← eq (d,JointStage.incl (inr k)),join_base]
  obtain ⟨a,⟨ha,hb'⟩,hu⟩ := StagePushout.universal (fresh n) (family n) (previous n)
    (inc n) (StageBase.injective n) (mapped n) p b hb
  have hp (x) : e (includeP n x) = includeP n x := fixed n w h x
  refine ⟨a.comp e.symm.toMonoidHom,⟨?_,?_⟩,?_⟩
  · apply MonoidHom.ext
    intro x
    change a (e.symm (includeP n x)) = _
    rw [← hp,e.symm_apply_apply]
    exact DFunLike.congr_fun ha x
  · apply MonoidHom.ext
    intro x
    change a (e.symm (e (aux n (join n x)))) = _
    rw [e.symm_apply_apply]
    exact (DFunLike.congr_fun hb' (join n x)).trans (eq x)
  · rintro u ⟨h1,h2⟩
    have he : u.comp e.toMonoidHom = a := by
      apply hu
      constructor
      · apply MonoidHom.ext
        intro x
        change u (e (includeP n x)) = _
        rw [hp]
        exact DFunLike.congr_fun h1 x
      · apply MonoidHom.ext
        intro y
        obtain ⟨x,rfl⟩ := (join n).surjective y
        exact (DFunLike.congr_fun h2 x).trans (eq x).symm
    apply MonoidHom.ext
    intro x
    change u x = a (e.symm x)
    rw [← he]
    exact congrArg u (e.apply_symm_apply x).symm

theorem substitution (r : G n →* G (n+1))
    (ha : ∀ k : A n, r (inr k) = inr (StageInclusion.iota n k)) :
    ∃ f : Side n →* common n, Function.Injective f ∧
      (∀ d k, f (d,JointStage.incl (inr k)) = includeP n (inr (inc n (d,k)))) ∧
      (∀ j, f (1,JointStage.incl (letter LocalWords.family j)) = includeOld n (kept n j)) ∧
      (∀ j, f (1,JointStage.noise j) = FreshStage.noise n r j) ∧
      ∀ {L : Type} [Group L] (p : P n →* L) (q : Side n →* L),
        (∀ d k, p (inr (inc n (d,k))) = q (d,JointStage.incl (inr k))) →
        ∃! a : common n →* L, a.comp (includeP n) = p ∧ a.comp f = q := by
  let v := fun j => (r (old n j))⁻¹
  have hv : ∀ j d, d ∈ D (n+4) n → Commute (inr d) (v j) := by
    intro j d hd
    rw [← StageInclusion.iota_D (by omega : n ≤ n+3)] at hd
    obtain ⟨k,hk,rfl⟩ := hd
    have c := (relation (subgroups n) (j,false) (g := k) hk).map r
    rw [ha] at c
    exact c.inv_right
  refine ⟨right n v hv,(embeddings n v hv).2,right_base n v hv,right_old n v hv,?_,?_⟩
  · intro j
    rw [right_new,FreshStage.noise]
    unfold v
    rw [map_inv]
  · intro L _ p q hc
    exact universal n v hv p q hc

end
end Microstates.CommonAmalgam
