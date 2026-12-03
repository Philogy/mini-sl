namespace MiniSl

abbrev Value := Nat
abbrev Loc := Nat
abbrev Size := Nat

structure Heap where
  entries : Loc → Option Value
  hfinite : ∃ ls : List Loc, ∀ l, (entries l).isSome → l ∈ ls

namespace Heap

def empty : Heap := ⟨fun _ => none, by simp⟩

instance : EmptyCollection Heap := ⟨empty⟩

def get? (l : Loc) : Heap → Option Value :=
  fun h => h.entries l

def set (h : Heap) (l : Loc) (x : Value) : Heap where
  entries l' := if l = l' then some x else h.get? l'
  hfinite := by
    have ⟨ls, he⟩  := h.hfinite
    refine ⟨l :: ls, ?_⟩
    grind [get?]

def delete (h : Heap) (l : Loc) : Heap where
  entries l' := if l = l' then none else h.get? l'
  hfinite := by
    have ⟨e, he⟩ := h.hfinite
    refine ⟨e, ?_⟩
    grind [get?]

def init (start : Loc) (size : Size) : Heap → Heap :=
  List.range size
    |>.map (· + start)
    |>.foldl (fun h l => h.set l 0)

def union (h₁ h₂ : Heap) : Heap where
  entries l := h₁.get? l <|> h₂.get? l
  hfinite := by
    have ⟨e₁, he₁⟩  := h₁.hfinite
    have ⟨e₂, he₂⟩  := h₂.hfinite
    refine ⟨e₁ ++ e₂, ?_⟩
    grind [get?]

instance : Union Heap where
  union := union

def Disjoint (h₁ h₂ : Heap) : Prop := ∀ l, (h₁.get? l = none) ∨ (h₂.get? l = none)

def Decomposes (h h₁ h₂ : Heap) : Prop := h₁.Disjoint h₂ ∧ h₁ ∪ h₂ = h

def ValidAlloc (h : Heap) (start : Loc) (size : Size) : Prop := ∀ i, start ≤ i → i < start + size → h.get? i = none

def Alloc (h : Heap) (size : Size) := { l // h.ValidAlloc l size }

@[ext] theorem ext {h₁ h₂ : Heap} (h : ∀ l, h₁.get? l = h₂.get? l) : h₁ = h₂ := by
  cases h₁; cases h₂; congr; funext l; exact h l

@[simp] theorem get?_empty : ∀ l, (∅ : Heap).get? l = none := fun _ => rfl

@[simp] theorem get?_set : ∀ (h : Heap) l l' x, (h.set l x).get? l' = if l = l' then some x else h.get? l' :=
  fun _ _ _ _ => rfl

@[simp] theorem get?_delete : ∀ (h : Heap) l l', (h.delete l).get? l' = if l = l' then none else h.get? l' :=
  fun _ _ _ => rfl

@[simp] theorem get?_union : ∀ (h₁ h₂ : Heap) l, (h₁ ∪ h₂).get? l = (h₁.get? l <|> h₂.get? l) :=
  fun _ _ _ => rfl

end Heap

structure Fault

universe u v

variable {α β : Type u}

inductive Prog.Res (α : Type u) where
  | fault
  | silent (value : α) (h' : Heap)
  | alloc (size : Size) (h' : Heap) (k : { l // h'.ValidAlloc l size } → Res α)

def Prog (α : Type u) :=  Heap → Prog.Res α

namespace Prog

def run : Prog α → Heap → Res α
  | e, h => e h

def Res.bind : Res α → (α → Prog β) → Res β
  | .fault, _ => .fault
  | .silent a h', e => (e a).run h'
  | .alloc s h' k, e => .alloc s h' fun r => (k r).bind e

def Prog.bind : Prog α → (α → Prog β) → Prog β
  | e₁, e₂ => fun h => (e₁ h).bind e₂

instance : Monad Prog where
  pure a := fun h => .silent a h
  bind := Prog.bind

instance : LawfulMonad Prog := LawfulMonad.mk'
  (id_map := by
    intro _ x
    funext m
    show (x m).bind (fun a h => .silent a h) = x m
    generalize x m = r
    induction r with
    | fault => rfl
    | silent a h => rfl
    | alloc s h k ih => exact congrArg (Res.alloc s h) (funext ih))
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := by
    intro _ _ _ x f g
    funext m
    show ((x m).bind f).bind g = (x m).bind fun a h => (f a h).bind g
    generalize x m = r
    induction r with
    | fault => rfl
    | silent a h => rfl
    | alloc s h k ih => exact congrArg (Res.alloc s h) (funext ih))

def alloc (size : Size) : Prog Loc :=
  fun h => .alloc size h (fun l => .silent l (h.init l size))

def load (l : Loc) : Prog Value := fun h =>
  match h.get? l with
  | some x => .silent x h
  | none => .fault

def store (l : Loc) (x : Value) : Prog Unit := fun h =>
  match h.get? l with
  | some _ => .silent () (h.set l x)
  | none => .fault

def free (l : Loc) : Prog Unit := fun h =>
  match h.get? l with
  | some _ => .silent () (h.delete l)
  | none => .fault

end Prog

end MiniSl
