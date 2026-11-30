import MiniSl.Lang
import MiniSl.Logic
import MiniSl.Logic.Laws
import MiniSl.Safety.Laws


namespace MiniSl

open Prog 
open Logic

def middle34 : Prog Loc := do
  let buf ← alloc 5
  store (buf + 2) 34
  return buf

theorem middle34_spec : ⦃ emp ⦄ middle34 ⦃ fun l => contiguous l [0, 0, 34, 0, 0] ⦄ := by
  refine spec_comp _ (alloc_spec 5) fun l => ?_
  . refine spec_comp (fun () => contiguous l [0, 0, 34, 0, 0]) ?_ fun _ => ?_
    . let borrow := mut_borrowed l [0, 0, 0, 0, 0] 2 (by decide)
      refine Triple.mono_pre ?_ (contiguous.borrow_single 2 (by decide))
      refine Triple.mono_post (Q := fun () => (l + 2 ↦ 34) ∗ borrow) ?_ fun _ =>?_
      . rw [sep_comm _ (pointsTo _ _)]
        exact frame_rule borrow (store_spec (l + 2) 0 34)
      . refine entails_compose ?_ (wand_sep_entails (P := (l + 2 ↦ 34)))
        rw [sep_comm _ (pointsTo _ _)]
        exact entails_entails_sep sAll_entails_all
    . exact Triple.pure_of_entails (entails_refl _)

def inc (l : Loc) : Prog Unit := do
  let value ← load l
  store l (value + 1)

theorem inc_spec : ∀ l x, ⦃ l ↦ x ⦄ inc l ⦃ fun () => l ↦ (x + 1) ⦄ := by
  intro l x
  refine spec_comp _ (load_spec l x) ?_
  . intro x'
    rw [Triple.sep_sPure_is_pure_assume]
    intro hx
    rw [hx]
    exact store_spec l x' (x' + 1)

end MiniSl
