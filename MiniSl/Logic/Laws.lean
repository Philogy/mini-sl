import MiniSl.Logic.Proofs

universe u v
variable {α : Type u} {β : Type v}

namespace MiniSl.Logic

open Prog

@[simp] theorem emp_emp : emp ∅ :=
  Proofs.emp_emp

theorem frame_rule : ∀ (p : Prog α) P P' Q, ⦃ P ⦄ p ⦃ Q ⦄ → ⦃ P ∗ P' ⦄ p ⦃ fun x => Q x ∗ P' ⦄ :=
  Proofs.frame_rule

theorem sep_comm : ∀ P₁ P₂, P₁ ∗ P₂ = P₂ ∗ P₁ :=
  Proofs.sep_comm

theorem sep_assoc : ∀ P₁ P₂ P₃, (P₁ ∗ P₂) ∗ P₃ = P₁ ∗ (P₂ ∗ P₃) :=
  Proofs.sep_assoc

@[simp] theorem sep_emp : ∀ P, P ∗ emp = P := Proofs.sep_emp

@[simp] theorem emp_sep : ∀ P, emp ∗ P = P := Proofs.emp_sep

theorem pure_spec : ∀ x : α, ⦃ emp ⦄ pure x ⦃ fun _ => emp ⦄ := Proofs.pure_spec

theorem points_to_is_set : ∀ {h l v}, (l ↦ v) h → h.get? l = some v :=
  Proofs.points_to_is_set

@[simp] theorem spure_elim : ∀ {h : Heap} {p : Prop}, ⌈p⌉ h = p := Proofs.spure_elim

theorem load_spec : ∀ l v, ⦃ l ↦ v ⦄ load l ⦃ fun v' => l ↦ v ∗ ⌈v = v'⌉  ⦄ := Proofs.load_spec

theorem store_spec : ∀ l v v', ⦃ l ↦ v ⦄ store l v' ⦃ fun () => l ↦ v'⦄ := Proofs.store_spec

theorem alloc_spec : ∀ s, ⦃ emp ⦄ alloc s ⦃ fun l => Contiguous l (List.replicate s 0) ⦄ :=
  Proofs.alloc_spec

end MiniSl.Logic
