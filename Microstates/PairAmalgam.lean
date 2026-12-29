import Microstates.AmalgamForm

namespace Microstates.PairAmalgam
open AmalgamColor AmalgamForm
variable {B G P Q : Type} [Group B] [Group G] [Group P] [Group Q]

def sides (P Q : Type) : Bool → Type
  | false => P
  | true => Q

instance groups : ∀ i, Group (sides P Q i)
  | false => ‹Group P›
  | true => ‹Group Q›

instance count [Countable P] [Countable Q] : ∀ i, Countable (sides P Q i)
  | false => ‹Countable P›
  | true => ‹Countable Q›

def base (a : B →* P) (b : B →* Q) : ∀ i, B →* sides P Q i
  | false => a
  | true => b

def maps (p : P →* G) (q : Q →* G) : ∀ i, sides P Q i →* G
  | false => p
  | true => q

structure Diagram (B P Q G : Type) [Group B] [Group P] [Group Q] [Group G] where
  a : B →* P
  b : B →* Q
  p : P →* G
  q : Q →* G
  agree : ∀ d, p (a d) = q (b d)
  glue : ∀ {L : Type} [Group L] (u : P →* L) (v : Q →* L),
    (∀ d, u (a d) = v (b d)) →
    ∃! r : G →* L, r.comp p = u ∧ r.comp q = v

variable (m : Diagram B P Q G)

theorem extend (L : Type) [Group L] : Extends (base m.a m.b) (maps m.p m.q) L := by
  intro u h
  obtain ⟨r,⟨hp,hq⟩,_⟩ := m.glue (u false) (u true) h
  exact ⟨r,fun | false => hp | true => hq⟩

theorem generate : Subgroup.closure (letters (maps m.p m.q)) = ⊤ := by
  let S := Subgroup.closure (letters (maps m.p m.q))
  let u := m.p.codRestrict S (fun x => Subgroup.subset_closure ⟨false,x,rfl⟩)
  let v := m.q.codRestrict S (fun x => Subgroup.subset_closure ⟨true,x,rfl⟩)
  obtain ⟨r,⟨hp,hq⟩,_⟩ := m.glue u v (fun d => Subtype.ext (m.agree d))
  have he : S.subtype.comp r = MonoidHom.id G :=
    (m.glue m.p m.q m.agree).unique
      ⟨by rw [MonoidHom.comp_assoc,hp]; rfl,by rw [MonoidHom.comp_assoc,hq]; rfl⟩ ⟨rfl,rfl⟩
  apply top_unique
  intro x _
  have hx : (r x).val = x := DFunLike.congr_fun he x
  exact hx ▸ (r x).property

end Microstates.PairAmalgam
