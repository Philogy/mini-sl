import MiniSl.Lang

namespace MiniSl.Heap.Proofs

theorem union_maintains_h₁ : ∀ (h₁ h₂ : Heap) l x, h₁.get? l = some x → (h₁ ∪ h₂).get? l = some x := by
  simp_all

theorem set_get_is_value : ∀ (h : Heap) l x, (h.set l x).get? l = some x := by simp

theorem set_preserves_unset : ∀ (h : Heap) l l' x, l ≠ l' → (h.set l x).get? l' = h.get? l' := by
  simp_all

@[ext] theorem Heap.ext {h₁ h₂ : Heap} (h : ∀ l, h₁.get? l = h₂.get? l) : h₁ = h₂ := by
  cases h₁
  cases h₂
  congr; funext l; exact h l

theorem union_assoc : ∀ h₁ h₂ h₃ : Heap, (h₁ ∪ h₂) ∪ h₃ = h₁ ∪ (h₂ ∪ h₃) := by
  intro h₁ h₂ h₃
  ext1 l
  simp only [get?_union]
  cases h₁.get? l <;> rfl

theorem disjoint_both_is_disjoint_union
  : ∀ {h₁ h₂ h' : Heap}, h'.Disjoint h₁ ∧ h'.Disjoint h₂ ↔ h'.Disjoint (h₁ ∪ h₂) := by
  intro h₁ h₂ h'
  simp_all [Disjoint]
  constructor <;> grind

theorem always_exists_valid_alloc : ∀ h size, Nonempty (Alloc h size) := by
  intro m size
  have ⟨ls, hfin⟩ := m.hfinite
  constructor
  unfold Alloc ValidAlloc

  have h_above_max_nin : ∀ (xs : List Nat) (x : Nat), (h : xs ≠ []) → xs.max h < x → x ∉ xs := (by
    intro xs x h_nempty hmax_lt
    refine Classical.byContradiction ?_
    intro hx_in
    simp [*] at hx_in
    have h_max_le_xpred := Nat.le_pred_of_lt hmax_lt
    have h_x_le_xpred := List.max_le_iff h_nempty |>.mp h_max_le_xpred x hx_in
    simp [*] at h_x_le_xpred
    grind
  )

  cases hls : ls with
  | nil =>
    refine ⟨0, ?_⟩
    intro i _ hi
    simp [get?]
    refine Classical.byContradiction ?_
    intro hentry_i_eq
    grind [hfin i (Option.isSome_iff_ne_none.mpr hentry_i_eq)]
  | cons head tail => {
    let ls_max := ls.max (by grind)
    refine ⟨ls_max + 1, ?_⟩
    intro i hle_max _
    refine Classical.byContradiction ?_
    intro h_i_ne_none
    have h_i_isSome :  (m.entries i).isSome := (by
      simp [Heap.get?] at h_i_ne_none
      exact Option.isSome_iff_ne_none.mpr h_i_ne_none
    )
    refine h_above_max_nin ls i ?_ ?_ (hfin i h_i_isSome) <;> grind
  }

theorem emp_disjoint : ∀ h, Disjoint h ∅ :=
  fun _ l => .inr (get?_empty l)

theorem disjoint_symm : ∀ {h₁ h₂}, Disjoint h₁ h₂ → Disjoint h₂ h₁ := by grind [Disjoint]

theorem disjoint_union_comm : ∀ {h₁ h₂ : Heap}, Disjoint h₁ h₂ →  h₁ ∪ h₂ = h₂ ∪ h₁ := by
  intro h₁ h₂ hdisj
  ext1 l
  cases hdisj l <;> simp_all

theorem emp_union : ∀ h : Heap, ∅ ∪ h = h := by
  intro h
  ext1 l
  simp

theorem union_emp : ∀ h : Heap, h ∪ ∅ = h := by
  intro h
  rw [disjoint_union_comm (emp_disjoint h), emp_union]

theorem delete_union_set : ∀ (h : Heap) l x, h.delete l ∪ (∅ : Heap).set l x = h.set l x := by
  intro h l x
  ext1 l'
  by_cases hl : l = l' <;> simp [hl]

theorem delete_disjoint_set : ∀ (h : Heap) l x, (h.delete l).Disjoint ((∅ : Heap).set l x) := by
  intro h l x l'
  by_cases hl : l = l' <;> simp [hl]

end MiniSl.Heap.Proofs
