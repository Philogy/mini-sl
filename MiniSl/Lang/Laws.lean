import MiniSl.Lang.Proofs

namespace MiniSl.Heap

theorem union_maintains_h₁ : ∀ (h₁ h₂ : Heap) l x, h₁.get? l = some x → (h₁ ∪ h₂).get? l = some x :=
  Proofs.union_maintains_h₁

theorem set_get_is_value : ∀ (h : Heap) l x, (h.set l x).get? l = some x :=
  Proofs.set_get_is_value

theorem set_preserves_unset : ∀ (h : Heap) l l' x, l ≠ l' → (h.set l x).get? l' = h.get? l' :=
  Proofs.set_preserves_unset

theorem union_assoc : ∀ h₁ h₂ h₃ : Heap, (h₁ ∪ h₂) ∪ h₃ = h₁ ∪ (h₂ ∪ h₃) :=
  Proofs.union_assoc

theorem disjoint_both_is_disjoint_union
  : ∀ {h₁ h₂ h' : Heap}, h'.Disjoint h₁ ∧ h'.Disjoint h₂ ↔ h'.Disjoint (h₁ ∪ h₂) :=
  Proofs.disjoint_both_is_disjoint_union

theorem always_exists_valid_alloc : ∀ h size, Nonempty (Alloc h size) :=
  Proofs.always_exists_valid_alloc

@[simp] theorem emp_disjoint : ∀ h, Disjoint h ∅ :=
  Proofs.emp_disjoint

@[simp] theorem disjoint_symm : ∀ {h₁ h₂}, Disjoint h₁ h₂ → Disjoint h₂ h₁ :=
  Proofs.disjoint_symm

@[simp] theorem disjoint_union_comm : ∀ {h₁ h₂ : Heap}, Disjoint h₁ h₂ →  h₁ ∪ h₂ = h₂ ∪ h₁ :=
  Proofs.disjoint_union_comm

@[simp] theorem emp_union : ∀ h : Heap, ∅ ∪ h = h :=
  Proofs.emp_union

@[simp] theorem union_emp : ∀ h : Heap, h ∪ ∅ = h :=
  Proofs.union_emp

@[simp] theorem get?_of_left_is_get?_of_union : ∀ {h₁ h₂ : Heap} {l x}, h₁.get? l = some x → (h₁ ∪ h₂).get? l = some x := by
  simp_all [Union.union, Heap.get?, union]

theorem set_set_disjoint_is_disjoint : ∀ {h₁ h₂ : Heap} {l x x'}, h₁.get? l = some x → h₁.Disjoint h₂ → (h₁.set l x').Disjoint h₂ := by
  intro m₁ m₂ l x x' hm₁_set hdisj
  unfold set Disjoint get?
  intro l'
  cases hdisj l' with
  | inl h_nin₁ =>
    refine .inl ?_
    simp
    split
    . rename_i hl'
      rw [← hl'] at h_nin₁
      rw [h_nin₁] at hm₁_set
      simp [*] at hm₁_set
    . exact h_nin₁
  | inr h_nin₂ => exact .inr h_nin₂

theorem delete_union_set : ∀ (h : Heap) l x, h.delete l ∪ (∅ : Heap).set l x = h.set l x :=
  Proofs.delete_union_set

theorem delete_disjoint_set : ∀ (h : Heap) l x, (h.delete l).Disjoint ((∅ : Heap).set l x) :=
  Proofs.delete_disjoint_set

@[simp] theorem emp_eq_empty : Heap.empty = ∅ := by rfl

end MiniSl.Heap
