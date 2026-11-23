import MiniSl.Safety

universe u
variable {α β : Type u}

namespace MiniSl.Prog

theorem outcome_of_silent : ∀ {v v' : α } {h h'}, (v, h) ∈ Res.silent v' h' → v = v' ∧ h = h' := by
  simp [Membership.mem, Res.HasOutcome]

theorem outcome_of_bind_res :
  ∀ (s₁ : Res α) (s₂ : α → Prog β) (x' : α) (x'' : β) (m m' m'' : Heap),
    (x'', m'') ∈ (s₁ >>= s₂).run m → (x', m') ∈ s₁.run m → (x'', m'') ∈ (s₂ x').run m' := by
  intro s₁ s₂ x' x'' m m' m'' h_fullrun h_steprun

theorem outcome_of_bind :
  ∀ (s₁ : Prog α) (s₂ : α → Prog β) (x' : α) (x'' : β) (m m' m'' : Heap),
    (x'', m'') ∈ (s₁ >>= s₂).run m → (x', m') ∈ s₁.run m → (x'', m'') ∈ (s₂ x').run m' := by
  intro s₁ s₂ x' x'' m m' m'' h_fullrun h_steprun
  simp [Membership.mem, Prog.run] at h_steprun
  unfold Res.HasOutcome at h_steprun
  cases hs₁run : s₁ m <;> simp [hs₁run] at h_steprun
  . rename_i xa' ma'
    simp [Bind.bind, Prog.bind, Prog.run, hs₁run, Res.bind] at h_fullrun
    simp [Prog.run]
    simp [← h_steprun.left, ← h_steprun.right]
    trivial
  . rename_i sa ma' k
    simp [Bind.bind, Prog.bind, Prog.run, hs₁run, Res.bind, Membership.mem] at h_fullrun
    unfold Res.HasOutcome at h_fullrun
    have ⟨l, h_fullrun'⟩ := h_fullrun
    unfold Res.HasOutcome  at h_fullrun'
    simp [*] at h_fullrun'
    sorry



    

    



    

  -- | fault => simp [hs₁run] at h_steprun
  -- | silent xa' ma' => {
  --
  --
  -- }



    
    
  


end MiniSl.Prog
