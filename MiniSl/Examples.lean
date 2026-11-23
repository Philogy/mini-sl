import MiniSl.Lang
import MiniSl.Logic
import MiniSl.Logic.Laws


namespace MiniSl

open Prog 

def middle34 : Prog Loc := do
  let buf ← alloc 5  -- emp => contig
                     -- [hidden] contig => (buf + 2 ↦ 0) ∗ (buf + 2 ↦ 0 -∗ contig)
  store (buf + 2) 34 -- (buf + 2 ↦ 0) => (buf + 2 ↦ 34)
  return buf

set_option pp.notation false in
theorem middle34_spec : ⦃ emp ⦄ middle34 ⦃ fun l => Contiguous l [0, 0, 34, 0, 0] ⦄ := by
  unfold middle34
  sorry


def inc (l : Loc) : Prog Unit := do
  let value ← load l -- points => 
  store l (value + 1)

set_option pp.notation false in
theorem inc_spec : ∀ l v, ⦃ l ↦ v ⦄ inc l ⦃ fun () => l ↦ (v + 1) ⦄ := by
  simp [inc]
  sorry




end MiniSl
