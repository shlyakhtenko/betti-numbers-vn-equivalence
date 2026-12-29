import CStarAbsorption.PairedSplit
import Mathlib.Data.Tree.Basic

/-! # Trees encoding paired free identity words -/
namespace CStarAbsorption
variable {I : Type*}

def pairTreeWord : Tree (I × Bool) → List (I × Bool)
  | .nil => []
  | .node (i,s) u v => (i,s) :: (pairTreeWord u ++ (i,!s) :: pairTreeWord v)

def PairTreeDistinct : Tree (I × Bool) → Prop
  | .nil => True
  | .node (i,_) u v =>
    (∀ x ∈ pairTreeWord u ++ pairTreeWord v, x.1 ≠ i) ∧
    (∀ j ∈ (pairTreeWord u).map Prod.fst, j ∉ (pairTreeWord v).map Prod.fst) ∧
    PairTreeDistinct u ∧ PairTreeDistinct v

theorem pairTreeWord_length (t : Tree (I × Bool)) :
    (pairTreeWord t).length = 2 * t.numNodes := by
  induction t with
  | nil => rfl
  | node a u v hu hv =>
    rcases a with ⟨i,s⟩
    simp [pairTreeWord, hu, hv, Tree.numNodes]
    omega

theorem pairTreeWord_reduces (t : Tree (I × Bool)) :
    FreeGroup.Red (pairTreeWord t) [] := by
  induction t with
  | nil => exact FreeGroup.Red.refl
  | node a u v hu hv =>
    rcases a with ⟨i,s⟩
    apply FreeGroup.Red.cons_nil_iff_singleton.mpr
    simpa using hu.append_append (FreeGroup.Red.cons_cons (p := (i,!s)) hv)

theorem pairTreeWord_eq_one (t : Tree (I × Bool)) : FreeGroup.mk (pairTreeWord t) = 1 :=
  (freeWord_eq_one_iff_reduces _).mpr (pairTreeWord_reduces t)

theorem paired_identity_exists_tree [DecidableEq I] (l : List (I × Bool))
    (hid : FreeGroup.mk l = 1)
    (hp : ∀ j ∈ l.map Prod.fst, l.count (j,true) = 1 ∧ l.count (j,false) = 1) :
    ∃ t : Tree (I × Bool), PairTreeDistinct t ∧ pairTreeWord t = l := by
  cases l with
  | nil => exact ⟨.nil, trivial, rfl⟩
  | cons a l =>
    rcases a with ⟨i,s⟩
    obtain ⟨u,v,he,hu,hv,hfresh,hpu,hpv,hdis⟩ := paired_first_partner_split i s l hid hp
    have hlen := congrArg List.length he
    obtain ⟨tu, htu, etu⟩ := paired_identity_exists_tree u hu hpu
    obtain ⟨tv, htv, etv⟩ := paired_identity_exists_tree v hv hpv
    refine ⟨.node (i,s) tu tv, ?_, ?_⟩
    · exact ⟨by simpa [etu, etv] using hfresh, by simpa [etu, etv] using hdis, htu, htv⟩
    · simp [pairTreeWord, etu, etv, he]
termination_by l.length
decreasing_by all_goals simp_all only [List.length_append, List.length_cons]; omega

theorem pairTreeWord_injective_distinct (t t' : Tree (I × Bool))
    (ht : PairTreeDistinct t) (ht' : PairTreeDistinct t')
    (he : pairTreeWord t = pairTreeWord t') : t = t' := by
  induction t generalizing t' with
  | nil =>
    cases t' with
    | nil => rfl
    | node a u v => cases a; simp [pairTreeWord] at he
  | node a u v ihu ihv =>
    rcases a with ⟨i,s⟩
    cases t' with
    | nil => simp [pairTreeWord] at he
    | node a u' v' =>
      rcases a with ⟨j,r⟩
      simp only [pairTreeWord, List.cons.injEq, Prod.mk.injEq] at he
      obtain ⟨⟨rfl,rfl⟩, he⟩ := he
      obtain ⟨eu,ev⟩ := fresh_partner_split_unique _ _ _ _ i (!s) ht.1 he
      have htu := ihu u' ht.2.2.1 ht'.2.2.1 eu
      have htv := ihv v' ht.2.2.2 ht'.2.2.2 ev
      subst u'
      subst v'
      rfl

theorem pairTreeWord_signed_count [DecidableEq I] (t : Tree (I × Bool))
    (ht : PairTreeDistinct t) (j : I) (e : Bool) :
    (pairTreeWord t).count (j,e) = if j ∈ (pairTreeWord t).map Prod.fst then 1 else 0 := by
  induction t with
  | nil => simp [pairTreeWord]
  | node a u v ihu ihv =>
    rcases a with ⟨i,s⟩
    have hcu := ihu ht.2.2.1
    have hcv := ihv ht.2.2.2
    by_cases hji : j = i
    · subst j
      have hu : i ∉ (pairTreeWord u).map Prod.fst := by
        intro h
        obtain ⟨x,hx,hxi⟩ := List.mem_map.mp h
        exact ht.1 x (List.mem_append_left _ hx) hxi
      have hv : i ∉ (pairTreeWord v).map Prod.fst := by
        intro h
        obtain ⟨x,hx,hxi⟩ := List.mem_map.mp h
        exact ht.1 x (List.mem_append_right _ hx) hxi
      cases s <;> cases e <;> simp [pairTreeWord, List.count_append, hcu, hcv, hu, hv]
    · by_cases hju : j ∈ (pairTreeWord u).map Prod.fst
      · have hjv := ht.2.1 j hju
        simp [pairTreeWord, List.count_append, hji, Ne.symm hji,
          hcu, hcv, hju, hjv]
      · simp [pairTreeWord, List.count_append, hji, Ne.symm hji,
          hcu, hcv, hju]

theorem pairTreeWord_paired [DecidableEq I] (t : Tree (I × Bool))
    (ht : PairTreeDistinct t) (j : I) (hj : j ∈ (pairTreeWord t).map Prod.fst) :
    (pairTreeWord t).count (j,true) = 1 ∧ (pairTreeWord t).count (j,false) = 1 := by
  simp [pairTreeWord_signed_count t ht, hj]

noncomputable def pairedIdentityTreeEquiv [DecidableEq I] :
    {t : Tree (I × Bool) // PairTreeDistinct t} ≃
      {l : List (I × Bool) // FreeGroup.mk l = 1 ∧
        ∀ j ∈ l.map Prod.fst, l.count (j,true) = 1 ∧ l.count (j,false) = 1} :=
  Equiv.ofBijective (fun t => ⟨pairTreeWord t.val,
    pairTreeWord_eq_one t.val, pairTreeWord_paired t.val t.property⟩) (by
      constructor
      · intro t t' he
        apply Subtype.ext
        exact pairTreeWord_injective_distinct t.val t'.val t.property t'.property
          (congrArg Subtype.val he)
      · intro l
        obtain ⟨t, ht, he⟩ := paired_identity_exists_tree l.val l.property.1 l.property.2
        exact ⟨⟨t, ht⟩, Subtype.ext he⟩)

end CStarAbsorption
