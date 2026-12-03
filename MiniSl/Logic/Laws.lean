import MiniSl.Logic.Proofs

universe u
variable {α β : Type u}

namespace MiniSl.Logic

open Prog

@[simp] theorem emp_emp : emp ∅ :=
  Proofs.emp_emp

theorem entails_refl {P} : P ⊢ P := Proofs.entails_refl

macro "srefl" : tactic => `(tactic| ((try simp) <;> exact entails_refl))

@[simp] theorem sPure_empty {p : Prop}: ⌈p⌉ ∅ = p := Proofs.sPure_empty

@[simp] theorem sep_sPure_apply {P p m} : (P ∗ ⌈p⌉) m = (P m ∧ p) := Proofs.sep_sPure_apply

theorem sep_sPure_entails {P p} : P ∗ ⌈p⌉ ⊢ P := by
  intro m h
  grind [sep_sPure_apply]

theorem entails_antisymm : ∀ {P₁ P₂}, P₁ ⊢ P₂ → P₂ ⊢ P₁ → P₁ = P₂ := Proofs.entails_antisymm

theorem _root_.MiniSl.Triple.mono_post {P} {Q Q' : α → SPred} {e : Prog α} : ⦃ P ⦄ e ⦃ Q ⦄ → (∀ x, Q x ⊢ Q' x) → ⦃ P ⦄ e ⦃ Q' ⦄ :=
  Proofs.Triple.mono_post

theorem _root_.MiniSl.Triple.mono_pre {P P'} {Q : α → SPred} {e : Prog α} : ⦃ P ⦄ e ⦃ Q ⦄ → (P' ⊢ P) → ⦃ P' ⦄ e ⦃ Q ⦄ :=
  Proofs.Triple.mono_pre

@[simp] theorem _root_.MiniSl.Triple.sep_sPure_is_pure_assume {P Q p} {e : Prog α} : (⦃ P ∗ ⌈p⌉ ⦄ e ⦃ Q ⦄) = (p → ⦃ P ⦄ e ⦃ Q ⦄) :=
  Proofs.Triple.sep_sPure_is_pure_assume

theorem frame_rule : ∀ {e : Prog α} {P Q} P', ⦃ P ⦄ e ⦃ Q ⦄ → ⦃ P ∗ P' ⦄ e ⦃ fun x => Q x ∗ P' ⦄ :=
  Proofs.frame_rule

@[simp] theorem sPure_is_emp : ⌈True⌉ = emp := by
  apply funext
  grind [sPure, emp]

theorem sep_comm : ∀ P₁ P₂, P₁ ∗ P₂ = P₂ ∗ P₁ :=
  Proofs.sep_comm

theorem frame_rule' : ∀ {e : Prog α} {P Q} P', ⦃ P ⦄ e ⦃ Q ⦄ → ⦃ P' ∗ P ⦄ e ⦃ fun x => P' ∗ Q x ⦄ :=
  Proofs.frame_rule'

theorem sep_assoc : ∀ P₁ P₂ P₃, (P₁ ∗ P₂) ∗ P₃ = P₁ ∗ (P₂ ∗ P₃) :=
  Proofs.sep_assoc

theorem sep_left_comm (P₁ P₂ P₃ : SPred) : P₁ ∗ (P₂ ∗ P₃) = P₂ ∗ (P₁ ∗ P₃) := by
  rw [← sep_assoc, sep_comm P₁, sep_assoc]

theorem entails_compose {P R Q} : (P ⊢ R) → (R ⊢ Q) → (P ⊢ Q) := Proofs.entails_compose

theorem entails_entails_sep {Q P P'} : P ⊢ P' → Q ∗ P ⊢ Q ∗ P' := Proofs.entails_entails_sep

theorem wand_sep_entails {P Q} : P -* Q ∗ P ⊢ Q := Proofs.wand_sep_entails

theorem _root_.MiniSl.contiguous.get?_eq {l xs m} (hm : contiguous l xs m) (i : Nat) (hi : i < xs.length) :
    m.get? (l + i) = some xs[i] :=
  Proofs.contiguous.get?_eq hm i hi

theorem _root_.MiniSl.contiguous.set {l xs m} (hm : contiguous l xs m) (i : Nat) (y : Value) (hi : i < xs.length) :
    contiguous l (xs.set i y) (m.set (l + i) y) :=
  Proofs.contiguous.set hm i y hi

theorem contiguous.borrow_single {l xs} (i : Nat) (hi : i < xs.length) :
  contiguous l xs = mut_borrowed l xs i hi ∗ (l + i ↦ xs[i]) :=
  Proofs.contiguous.borrow_single i hi

@[simp] theorem contiguous.nil {l} : contiguous l [] = emp := by
  apply funext
  simp [contiguous]

theorem Triple.pure_of_entails {P : SPred} {Q : α → SPred} {x : α} :
  (P ⊢ Q x) → ⦃ P ⦄ pure x ⦃ Q ⦄ := Proofs.Triple.pure_of_entails

theorem sAll_entails_all {Φ : α → SPred} {x : α} : sAll Φ ⊢ Φ x := Proofs.sAll_entails_all

@[simp] theorem sep_emp : ∀ P, P ∗ emp = P := Proofs.sep_emp

@[simp] theorem emp_sep : ∀ P, emp ∗ P = P := Proofs.emp_sep

theorem pure_spec : ∀ x : α, ⦃ emp ⦄ pure x ⦃ fun x' => ⌈x = x'⌉  ⦄ := Proofs.pure_spec

theorem pointsTo_is_set : ∀ {h l x}, (l ↦ x) h → h.get? l = some x :=
  Proofs.pointsTo_is_set

theorem load_spec : ∀ l x, ⦃ l ↦ x ⦄ load l ⦃ fun x' => l ↦ x ∗ ⌈x = x'⌉  ⦄ := Proofs.load_spec

theorem store_spec : ∀ l x x', ⦃ l ↦ x ⦄ store l x' ⦃ fun () => l ↦ x'⦄ := Proofs.store_spec

theorem alloc_spec : ∀ s, ⦃ emp ⦄ alloc s ⦃ fun l => contiguous l (List.replicate s 0) ⦄ :=
  Proofs.alloc_spec

theorem free_spec : ∀ l x, ⦃ l ↦ x ⦄ free l ⦃ fun _ => emp ⦄ := Proofs.free_spec

theorem spec_comp :
  ∀ {P : SPred} {Q : β → SPred} {e₁ : Prog α} {e₂ : α → Prog β} (R : α → SPred),
  ⦃ P ⦄ e₁ ⦃ R ⦄ → (∀ x, ⦃ R x ⦄ e₂ x ⦃ Q ⦄) → ⦃ P ⦄ e₁ >>= e₂ ⦃ Q ⦄ := Proofs.spec_comp

theorem _root_.List.loop_spec
  {xs : List α}
  {body : α → β → Prog (ForInStep β)}
  {P : SPred} {Q : β → SPred}
  {init : β}
  (loopInv : Nat → SPred)
  (hstart : P ⊢ loopInv 0)
  (hbody : ∀ n σ, (h : n < xs.length) → ⦃ loopInv n ⦄ body xs[n] σ ⦃ fun s => ⌈∃ σ, s = .yield σ⌉ ∗ loopInv (n + 1) ⦄)
  (hend : ∀ σ, loopInv xs.length ⊢ Q σ)
  : ⦃ P ⦄ forIn xs init body ⦃ Q ⦄ :=
  Proofs.List.loop_spec loopInv hstart hbody hend

theorem mut_borrowed.unborrow {l y xs i hi} : mut_borrowed l xs i hi ∗ l + i ↦ y ⊢ contiguous l (xs.set i y) :=
  Proofs.mut_borrowed.unborrow

end MiniSl.Logic
