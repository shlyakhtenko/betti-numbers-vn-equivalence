import Microstates.DirectPrime
import Microstates.Treeability

namespace Microstates.TreeablePair
open Treeability

theorem conditional (Treeable : ∀ G : Type, [Group G] → Prop)
    (criterion : Criterion Treeable) : TheoremB Treeable :=
  upgrade Treeable criterion DirectPrime.pair

end Microstates.TreeablePair
