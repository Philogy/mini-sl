import MiniSl.Lang
import MiniSl.Lang.Laws
import MiniSl.Safety

universe u v
variable {α : Type u} {β : Type v}

namespace MiniSl

/-- Separation Logic Heap Predicate -/
def SPred := Heap → Prop


/-- Separation Logic Triple -/
def Triple (P : SPred) (e : Prog α) (Q : α → SPred) : Prop :=
  ∀ h hf, P h → h.Disjoint hf →
    let run := e.run (h ∪ hf)
    run.NoFault ∧ ∀ {x hg'}, (x, hg') ∈ run → ∃ h', hg'.Decomposes h' hf ∧ Q x h'
notation:48 "⦃ " P " ⦄ " e " ⦃ " Q " ⦄" => Triple P e Q

def Entails (P₁ P₂ : SPred) : Prop := ∀ h, P₁ h → P₂ h
infixl:52 " ⊢ " => Entails

def sep (P₁ P₂ : SPred) : SPred := fun h => ∃ h₁ h₂, h.Decomposes h₁ h₂ ∧ P₁ h₁ ∧ P₂ h₂
infixl:54 " ∗ " => sep

def sAll (Φ : α → SPred) : SPred := fun h => ∀ x, Φ x h

def magicWand (P Q : SPred) : SPred := fun h' => ∀ h, P h → Q (h' ∪ h)
infixl:56 " -* " => magicWand

def emp : SPred := fun h => h = ∅

def sPure (p : Prop) : SPred := fun h => h = ∅ ∧ p
notation:max "⌈" p "⌉" => sPure p

def pointsTo (l : Loc) (x : Value) : SPred := fun h => h = (∅ : Heap).set l x
infix:56 " ↦ " => pointsTo

def contiguous (l : Loc) : List Value → SPred
  | [] => emp
  | x :: tail => l ↦ x ∗ contiguous (l + 1) tail

def mut_borrowed (l : Loc) (xs : List Value) (i : Nat) (_hi : i < xs.length) : SPred :=
  sAll (fun y => (l + i ↦ y) -* contiguous l (xs.set i y))

end MiniSl
