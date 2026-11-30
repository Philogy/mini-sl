import MiniSl.Lang
import MiniSl.Logic
import MiniSl.Logic.Laws
import MiniSl.Safety.Laws


namespace MiniSl

open Prog 
open Logic

def middle34 : Prog Loc := do
  let buf ← alloc 5  -- emp => contig
                     -- [hidden] contig => (buf + 2 ↦ 0) ∗ (buf + 2 ↦ 0 -∗ contig)
  store (buf + 2) 34 -- (buf + 2 ↦ 0) => (buf + 2 ↦ 34)
  return buf

-- set_option pp.notation false in
theorem middle34_spec : ⦃ emp ⦄ middle34 ⦃ fun l => contiguous l [0, 0, 34, 0, 0] ⦄ := by
  refine spec_comp (fun l => contiguous l [0, 0, 0, 0, 0]) ?_ ?_
  . exact alloc_spec 5
  . intro l
    refine spec_comp (fun () => contiguous l [0, 0, 34, 0, 0]) ?_ ?_
    . simp_all [contiguous]
      
    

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
