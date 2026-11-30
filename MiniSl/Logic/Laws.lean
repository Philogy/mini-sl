import MiniSl.Logic.Proofs

universe u
variable {α β : Type u}

namespace MiniSl.Logic

open Prog

@[simp] theorem emp_emp : emp ∅ :=
  Proofs.emp_emp

theorem entails_refl : ∀ P : SPred, P ⊢ P := by grind [Entails]

@[simp] theorem sPure_empty {p : Prop}: ⌈p⌉ ∅ = p := Proofs.sPure_empty

@[simp] theorem sep_sPure_apply {P p m} : (P ∗ ⌈p⌉) m = (P m ∧ p) := Proofs.sep_sPure_apply

theorem sep_sPure_entails {P p} : P ∗ ⌈p⌉ ⊢ P := by
  intro m h
  grind [sep_sPure_apply]

theorem _root_.MiniSl.Triple.mono_post {P} {Q Q' : α → SPred} {e : Prog α} : ⦃ P ⦄ e ⦃ Q ⦄ → (∀ x, Q x ⊢ Q' x) → ⦃ P ⦄ e ⦃ Q' ⦄ :=
  Proofs.Triple.mono_post

theorem _root_.MiniSl.Triple.mono_pre {P P'} {Q : α → SPred} {e : Prog α} : ⦃ P ⦄ e ⦃ Q ⦄ → (P' ⊢ P) → ⦃ P' ⦄ e ⦃ Q ⦄ :=
  Proofs.Triple.mono_pre

@[simp] theorem _root_.MiniSl.Triple.sep_sPure_is_pure_assume {P Q p} {e : Prog α} : (⦃ P ∗ ⌈p⌉ ⦄ e ⦃ Q ⦄) = (p → ⦃ P ⦄ e ⦃ Q ⦄) :=
  Proofs.Triple.sep_sPure_is_pure_assume

theorem frame_rule : ∀ {e : Prog α} {P Q} P', ⦃ P ⦄ e ⦃ Q ⦄ → ⦃ P ∗ P' ⦄ e ⦃ fun x => Q x ∗ P' ⦄ :=
  Proofs.frame_rule

theorem sep_comm : ∀ P₁ P₂, P₁ ∗ P₂ = P₂ ∗ P₁ :=
  Proofs.sep_comm

theorem sep_assoc : ∀ P₁ P₂ P₃, (P₁ ∗ P₂) ∗ P₃ = P₁ ∗ (P₂ ∗ P₃) :=
  Proofs.sep_assoc

theorem entails_compose {P R Q} : (P ⊢ R) → (R ⊢ Q) → (P ⊢ Q) := by
  intro h₁ h₂ m hp
  exact h₂ m <| h₁ m hp

theorem entails_entails_sep {Q P P'} : (P ⊢ P') → Q ∗ P ⊢ Q ∗ P' := by
  intro hent m ⟨m₁, ⟨m₂, hsep⟩⟩ 
  refine ⟨m₁, ⟨m₂, ?_⟩⟩ 
  exact ⟨hsep.left, ⟨hsep.right.left, hent m₂ hsep.right.right⟩⟩ 

theorem wand_sep_entails {P Q} : P -* Q ∗ P ⊢ Q := by
  intro m ⟨m₁, ⟨m₂, ⟨hdecomp, ⟨hwand, hp⟩⟩⟩⟩
  exact hdecomp.right ▸ hwand m₂ hp

theorem _root_.MiniSl.contiguous.get?_eq {l xs m} (hm : contiguous l xs m) (i : Nat) (hi : i < xs.length) :
    m.get? (l + i) = some xs[i] := by
  induction xs generalizing l m i with
  | nil => simp at hi
  | cons x tail ih =>
    rcases hm with ⟨m₁, m₂, ⟨_, rfl⟩, rfl, hrest⟩
    cases i with
    | zero => simp
    | succ i =>
      have := ih hrest i (by simp at hi; omega)
      simp
      grind

theorem _root_.MiniSl.contiguous.set {l xs m} (hm : contiguous l xs m) (i : Nat) (y : Value) (hi : i < xs.length) :
    contiguous l (xs.set i y) (m.set (l + i) y) := by
  induction xs generalizing l m i with
  | nil => simp at hi
  | cons x tail ih =>
    rcases hm with ⟨m₁, m₂, ⟨hd, rfl⟩, rfl, hrest⟩
    cases i with
    | zero =>
      refine ⟨(∅ : Heap).set l y, m₂, ⟨fun j => ?_, Heap.ext fun j => ?_⟩, rfl, hrest⟩
      · have := hd j; simp_all
      · have := hd j; simp_all; grind
    | succ i =>
      have := ih hrest i (by simp at hi; omega)
      refine ⟨(∅ : Heap).set l x, m₂.set (l + 1 + i) y, ⟨fun j => ?_, Heap.ext fun j => ?_⟩, rfl, this⟩
      · have := hd j; simp_all; grind
      · have := hd j; simp_all; grind

theorem contiguous.borrow_single {l xs} (i : Nat) (hi : i < xs.length) :
  contiguous l xs ⊢ mut_borrowed l xs i hi ∗ (l + i ↦ xs[i]) := by
  intro m hcontig
  refine ⟨m.delete (l + i), ⟨(∅ : Heap).set (l + i) xs[i], ?_⟩⟩
  and_intros
  . exact Heap.delete_disjoint_set m (l + i) xs[i]
  . rw [Heap.delete_union_set]
    have hget := hcontig.get?_eq i hi
    ext1 l'
    by_cases hl : l + i = l' <;> simp_all
  . rintro x m' rfl
    rw [Heap.delete_union_set]
    exact hcontig.set i x hi
  . rfl

theorem Triple.pure_of_entails {P : SPred} {Q : α → SPred} {x : α} :
  (P ⊢ Q x) → ⦃ P ⦄ pure x ⦃ Q ⦄ := Proofs.Triple.pure_of_entails

theorem sAll_entails_all {Φ : α → SPred} {x : α} : sAll Φ ⊢ Φ x := fun _ h => h x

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

end MiniSl.Logic
