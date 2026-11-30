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

@[simp] theorem _root_.MiniSl.Triple.sep_sPure_is_pure_assume {P Q p} {e : Prog α} : (⦃ P ∗ ⌈p⌉ ⦄ e ⦃ Q ⦄) = (p → ⦃ P ⦄ e ⦃ Q ⦄) :=
  Proofs.Triple.sep_sPure_is_pure_assume

theorem frame_rule : ∀ {e : Prog α} {P Q} P', ⦃ P ⦄ e ⦃ Q ⦄ → ⦃ P ∗ P' ⦄ e ⦃ fun x => Q x ∗ P' ⦄ :=
  Proofs.frame_rule

theorem sep_comm : ∀ P₁ P₂, P₁ ∗ P₂ = P₂ ∗ P₁ :=
  Proofs.sep_comm

theorem sep_assoc : ∀ P₁ P₂ P₃, (P₁ ∗ P₂) ∗ P₃ = P₁ ∗ (P₂ ∗ P₃) :=
  Proofs.sep_assoc

@[simp] theorem sep_emp : ∀ P, P ∗ emp = P := Proofs.sep_emp

@[simp] theorem emp_sep : ∀ P, emp ∗ P = P := Proofs.emp_sep

theorem pure_spec : ∀ x : α, ⦃ emp ⦄ pure x ⦃ fun _ => emp ⦄ := Proofs.pure_spec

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
