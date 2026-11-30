import MiniSl.Safety

universe u
variable {α β : Type u}

namespace MiniSl.Prog

@[simp] theorem outcome_of_silent : ∀ {x x' : α } {h h'}, ((x, h) ∈ Res.silent x' h') = (x = x' ∧ h =
  h') := by
  intro x x' m m'
  apply propext
  constructor <;> simp [Membership.mem, Res.HasOutcome]; grind; grind

theorem outcome_of_bind_res :
  ∀ (r : Res α) (e : α → Prog β) (x'' : β) (m'' : Heap),
    (x'', m'') ∈ r.bind e → ∃ x' m', (x', m') ∈ r ∧ (x'', m'') ∈ (e x').run m' := by
  intro r e x'' m'' h
  induction r with
  | fault => exact h.elim
  | silent a h' => exact ⟨a, h', ⟨rfl, rfl⟩, h⟩
  | alloc s h' k ih =>
    have ⟨l, hl⟩ := h
    have ⟨x', m', h₁, h₂⟩ := ih l hl
    exact ⟨x', m', ⟨l, h₁⟩, h₂⟩

theorem outcome_of_bind :
  ∀ {e₁ : Prog α} {e₂ : α → Prog β} {x' : β} {m₀ m' : Heap},
    (x', m') ∈ (e₁ >>= e₂).run m₀ → ∃ x m₁, (x, m₁) ∈ e₁.run m₀ ∧ (x', m') ∈ (e₂ x).run m₁ := by
  intro e₁ e₂ x' m₀ m' hfull
  exact outcome_of_bind_res (e₁.run m₀) e₂ x' m' hfull

theorem fault_of_bind : ∀ {e₁ : Prog α} {e₂ : α → Prog β} {m₀ : Heap},
  (e₁.run m₀).NoFault → (∀ x m₁, (x, m₁) ∈ e₁.run m₀ → ((e₂ x).run m₁).NoFault) → ((e₁ >>= e₂).run m₀).NoFault := by
  intro e₁ e₂ m₀ hnof₁ hrun₁
  change ((e₁.run m₀).bind e₂).NoFault
  generalize e₁.run m₀ = r at hnof₁ hrun₁ ⊢
  induction r with
  | fault => exact hnof₁.elim
  | silent x m₁ => simp_all [run, Res.bind]
  | alloc z m' k ih =>
    intro l
    refine ih l (hnof₁ l) ?_
    intro x m₁
    simp_all [Membership.mem, Res.HasOutcome]
    exact hrun₁ x m₁ l.val l.property

end MiniSl.Prog
