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
      rw [contiguous.borrow_single 2 (by decide)]
      refine Triple.mono_post (Q := fun () => (l + 2 ↦ 34) ∗ borrow) ?_ fun _ =>?_
      . rw [sep_comm _ (pointsTo _ _)]
        exact frame_rule borrow (store_spec (l + 2) 0 34)
      . refine entails_compose ?_ (wand_sep_entails (P := (l + 2 ↦ 34)))
        rw [sep_comm _ (pointsTo _ _)]
        exact entails_entails_sep sAll_entails_all
    . exact Triple.pure_of_entails entails_refl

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

structure Vec where
  ptr : Nat
  len : Nat
  cap : Nat

def Vec.Valid (vec : Vec) (xs : List Nat) : SPred :=
  ⌈xs.length = vec.len⌉
    ∗ contiguous vec.ptr xs
    ∗ contiguous (vec.ptr + vec.len) (List.replicate (vec.cap - vec.len) 0)

def Vec.with_capacity (cap : Nat) : Prog Vec := do
  let ptr ← alloc cap
  return ⟨ptr, 0, cap⟩

def copy_into (l l' : Nat) (n : Nat) : Prog Unit := do
  for i in [0:n] do
    store (l + i) (← load (l' + i))

-- set_option pp.notation false in
theorem copy_into.spec : ∀ l l' xs xs',
  ⦃ ⌈xs.length = xs'.length⌉ ∗ contiguous l' xs' ∗ contiguous l xs ⦄
  copy_into l l' xs.length
  ⦃ fun () => contiguous l' xs' ∗ contiguous l xs' ⦄ := by
  intro l l' xs xs'
  rw [sep_assoc, sep_comm, Triple.sep_sPure_is_pure_assume]
  intro hxs_len
  refine spec_comp (fun () => contiguous l' xs' ∗ contiguous l xs') ?_ ?_
  . unfold forIn instForInOfForIn'
    simp
    refine (List.range' 0 xs.length).loop_spec
      (fun i => contiguous l' xs' ∗ contiguous l (xs'.take i ++ xs.drop i)) ?_ ?_ ?_
    . srefl
    . intro n _ h
      simp
      simp [*] at *
      refine spec_comp (fun v => ⌈v = xs'[n]⌉ ∗ contiguous l' xs' ∗ contiguous l (xs'.take n ++ xs.drop n)) ?_ ?_
      . refine frame_rule _ ?_
        rw [contiguous.borrow_single (l := l') (xs := xs') n h]
        refine (frame_rule' _ (load_spec (l' + n) xs'[n])).mono_post fun v m hpost => ?_
        rw [← sep_assoc, sep_sPure_apply] at hpost
        rw [sep_comm, sep_sPure_apply]
        exact ⟨hpost.1, hpost.2.symm⟩
      . intro x
        rw [sep_assoc, sep_comm, Triple.sep_sPure_is_pure_assume]
        intro hx_eq
        rw [← LawfulMonad.bind_pure_comp]
        refine spec_comp (fun _ => (contiguous l' xs' ∗ contiguous l (List.take (n + 1) xs' ++ List.drop (n + 1) xs))) ?_ ?_
        . refine frame_rule' _ ?_
          have hn_lt_concat : n < (List.take n xs' ++ List.drop n xs).length := by simp; omega
          rw [contiguous.borrow_single (xs := List.take n xs' ++ List.drop n xs) n hn_lt_concat]
          have htake_n_add_one_eq_set :
            (List.take n xs' ++ List.drop n xs).set n x = List.take (n + 1) xs' ++ List.drop (n + 1) xs := by
            subst hx_eq
            apply List.ext_getElem (by simp; omega)
            intro j h₁ h₂
            simp [List.getElem_set, List.getElem_append, List.getElem_take, List.getElem_drop]
            grind
          rw [← htake_n_add_one_eq_set]
          refine Triple.mono_post (Q := fun _ => mut_borrowed l (List.take n xs' ++ List.drop n xs)
          n hn_lt_concat ∗ l + n ↦ x) ?_ ?_
          . refine frame_rule' _ ?_
            exact store_spec _ _ _
          . intro _
            exact mut_borrowed.unborrow
        . intro _
          refine Triple.pure_of_entails ?_
          srefl
    . intro _
      simp
      rw [hxs_len]
      srefl
  . intro _
    exact Triple.pure_of_entails entails_refl



theorem Vec.with_capacity.spec : ∀ cap, ⦃ emp ⦄ Vec.with_capacity cap ⦃ fun v => v.Valid [] ⦄ := by
  intro cap
  refine spec_comp _ (alloc_spec cap) ?_
  intro ptr
  refine Triple.pure_of_entails ?_
  unfold Valid
  srefl

end MiniSl
