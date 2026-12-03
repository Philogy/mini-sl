import MiniSl.Lang.Laws
import MiniSl.Safety.Laws
import MiniSl.Logic

universe u
variable {α β : Type u}

namespace MiniSl.Logic.Proofs

open Prog

theorem emp_emp : emp ∅ := rfl

theorem sPure_empty {p : Prop}: ⌈p⌉ ∅ = p := by grind [sPure]

theorem sep_sPure_apply {P p m} : (P ∗ ⌈p⌉) m = (P m ∧ p) := by
  apply propext
  constructor
  . unfold sPure
    intro ⟨m₁, ⟨m₂, ⟨⟨h₁, h5⟩, ⟨h₂, ⟨h₃, h₄⟩⟩⟩⟩⟩
    simp_all
  . intro ⟨hl, hr⟩
    refine ⟨m, ⟨∅, ?_⟩⟩ 
    and_intros <;> simp_all

theorem Triple.mono_post {P} {Q Q' : α → SPred} {e : Prog α} : ⦃ P ⦄ e ⦃ Q ⦄ → (∀ x, Q x ⊢ Q' x) → ⦃ P ⦄ e ⦃ Q' ⦄ := by
  intro hspec hent
  intro m mf hpre hdisj
  have ⟨hnof, hpost_of_run⟩ := hspec m mf hpre hdisj
  refine ⟨hnof, ?_⟩ 
  intro x mg' hrun
  have ⟨m', ⟨hdecomp, hpost⟩ ⟩ := hpost_of_run hrun
  exact ⟨m', ⟨hdecomp, hent x m' hpost⟩⟩

theorem Triple.mono_pre {P P'} {Q : α → SPred} {e : Prog α} : ⦃ P ⦄ e ⦃ Q ⦄ → (P' ⊢ P) → ⦃ P' ⦄ e ⦃ Q ⦄ := by
  intro hspec hent m mf hpre hdisj
  exact hspec m mf (hent m hpre) hdisj

theorem Triple.sep_sPure_is_pure_assume {P Q p} {e : Prog α} : (⦃ P ∗ ⌈p⌉ ⦄ e ⦃ Q ⦄) = (p → ⦃ P ⦄ e ⦃ Q ⦄) := by
  apply propext
  constructor
  . intro h hp m mf hpre hdisj
    exact (sep_sPure_apply ▸ h m mf) ⟨hpre, hp⟩ hdisj
  . intro h m mf hpre hdisj
    rw [sep_sPure_apply] at hpre
    exact h hpre.right m mf hpre.left hdisj

theorem frame_rule : ∀ {e : Prog α} {P Q} P', ⦃ P ⦄ e ⦃ Q ⦄ → ⦃ P ∗ P' ⦄ e ⦃ fun x => Q x ∗ P' ⦄ := by
  intro e P Q P' htrip h hf hpre hdisjoint
  simp
  have ⟨hi, ⟨hi', ⟨⟨hi_disj, hi_eq⟩, ⟨hhi, hhi'⟩⟩⟩⟩ := hpre
  rewrite [← hi_eq] at hdisjoint
  have ⟨hf_disj_hi, hf_disj_hi'⟩ := Heap.disjoint_both_is_disjoint_union.mpr (Heap.disjoint_symm hdisjoint)
  have ⟨hno_fault, hpost⟩ := htrip hi (hi' ∪ hf) hhi (by grind [Heap.disjoint_both_is_disjoint_union, Heap.disjoint_symm])
  constructor <;> rw [← hi_eq, Heap.union_assoc]
  . exact hno_fault
  . {
    intro x hg' hrun
    have ⟨h', ⟨⟨hpost_disj, hg'_eq⟩, hpost⟩⟩ := hpost hrun
    refine ⟨h' ∪ hi', ⟨⟨?_, ?_⟩, ?_⟩⟩
    . apply Heap.disjoint_symm
      apply Heap.disjoint_both_is_disjoint_union.mp
      constructor
      . apply Heap.disjoint_symm
        exact (Heap.disjoint_both_is_disjoint_union.mpr hpost_disj).right
      . exact (Heap.disjoint_both_is_disjoint_union.mpr <| Heap.disjoint_symm hdisjoint).right
    . rewrite [Heap.union_assoc _ _ _]
      exact hg'_eq
    . refine ⟨h', ⟨hi', ⟨⟨?_, rfl⟩, ⟨hpost, hhi'⟩⟩⟩⟩
      . exact (Heap.disjoint_both_is_disjoint_union.mpr hpost_disj).left
  }

theorem sep_comm : ∀ P₁ P₂, P₁ ∗ P₂ = P₂ ∗ P₁ := by
  have comm_imp : ∀ P₁ P₂ h, sep P₁ P₂ h → sep P₂ P₁ h :=
    fun _ _ _ ⟨h₁, h₂, ⟨hdisj, hunion⟩, hp₁, hp₂⟩ =>
      ⟨h₂, h₁, ⟨Heap.disjoint_symm hdisj, Heap.disjoint_union_comm hdisj ▸ hunion⟩, hp₂, hp₁⟩
  intro P₁ P₂
  funext h
  exact propext ⟨comm_imp P₁ P₂ h, comm_imp P₂ P₁ h⟩

theorem sep_assoc : ∀ P₁ P₂ P₃, (P₁ ∗ P₂) ∗ P₃ = P₁ ∗ (P₂ ∗ P₃) := by
  intro P₁ P₂ P₃
  funext h
  apply propext
  constructor
  · rintro ⟨_, h₃, ⟨hd₁₂₃, rfl⟩, ⟨h₁, h₂, ⟨hd₁₂, rfl⟩, hp₁, hp₂⟩, hp₃⟩
    have ⟨hd₃₁, hd₃₂⟩ := Heap.disjoint_both_is_disjoint_union.mpr (Heap.disjoint_symm hd₁₂₃)
    exact ⟨h₁, h₂ ∪ h₃, ⟨Heap.disjoint_both_is_disjoint_union.mp ⟨hd₁₂, Heap.disjoint_symm hd₃₁⟩,
      (Heap.union_assoc _ _ _).symm⟩, hp₁, h₂, h₃, ⟨Heap.disjoint_symm hd₃₂, rfl⟩, hp₂, hp₃⟩
  · rintro ⟨h₁, _, ⟨hd₁₂₃, rfl⟩, hp₁, ⟨h₂, h₃, ⟨hd₂₃, rfl⟩, hp₂, hp₃⟩⟩
    have ⟨hd₁₂, hd₁₃⟩ := Heap.disjoint_both_is_disjoint_union.mpr hd₁₂₃
    exact ⟨h₁ ∪ h₂, h₃, ⟨Heap.disjoint_symm (Heap.disjoint_both_is_disjoint_union.mp
      ⟨Heap.disjoint_symm hd₁₃, Heap.disjoint_symm hd₂₃⟩),
      Heap.union_assoc _ _ _⟩, ⟨h₁, h₂, ⟨hd₁₂, rfl⟩, hp₁, hp₂⟩, hp₃⟩

theorem sep_emp : ∀ P, P ∗ emp = P := by
  intro P
  apply funext
  intro m
  simp [sep, emp]
  constructor
  . intro ⟨m₁, ⟨⟨hdisj, hdecomp⟩, hp⟩⟩
    grind [Heap.union_emp _]
  . intro hp
    exact ⟨m, ⟨⟨Heap.emp_disjoint _, Heap.union_emp _⟩, hp⟩⟩

theorem emp_sep : ∀ P, emp ∗ P = P := by
  intro P
  rw [sep_comm _ _]
  exact sep_emp P

theorem pure_spec : ∀ x : α, ⦃ emp ⦄ pure x ⦃ fun x' => ⌈x = x'⌉  ⦄ := by
  intro x h hf hemp _
  simp_all
  constructor
  . simp_all [pure, Prog.run, Res.NoFault]
  . intro x' hg' hrun
    simp_all [pure, Prog.run, emp, Membership.mem, Res.HasOutcome, Heap.Decomposes]
    refine ⟨∅, ?_⟩
    simp [sPure_empty]

theorem pointsTo_is_set : ∀ {h l x}, (l ↦ x) h → h.get? l = some x := by
  intro m l x h
  grind [pointsTo, Heap.get?_set]

theorem load_spec : ∀ l x, ⦃ l ↦ x ⦄ load l ⦃ fun x' => l ↦ x ∗ ⌈x = x'⌉  ⦄ := by
  intro l x m mf hl_points h_m_mf_disj
  simp_all [load, Prog.run, Heap.get?_of_left_is_get?_of_union (pointsTo_is_set hl_points)]
  constructor
  . simp [Res.NoFault]
  . refine ⟨m, ?_⟩
    and_intros <;> simp_all [sep_sPure_apply]

theorem store_spec : ∀ l x x', ⦃ l ↦ x ⦄ store l x' ⦃ fun () => l ↦ x'⦄ := by
  intro l x x' m mf hl_points h_m_mf_disj
  simp_all [store, Prog.run, pointsTo]
  refine ⟨by simp [Res.NoFault], ?_⟩
  and_intros
  . unfold Heap.Disjoint
    intro l'
    cases h_m_mf_disj l' with
    | inl h => grind [Heap.get?_set]
    | inr h => exact .inr h
  . ext1 l'
    simp [Heap.get?_set]
    by_cases hl : l = l' <;> grind

theorem alloc_spec : ∀ s, ⦃ emp ⦄ alloc s ⦃ fun l => contiguous l (List.replicate s 0) ⦄ := by
  intro s h hf heq hdisj
  cases heq
  have set_get : ∀ (ls : List Loc) (h₀ : Heap) i,
      (ls.foldl (fun h l => h.set l 0) h₀).get? i = if i ∈ ls then some 0 else h₀.get? i := by
    intro ls; induction ls <;> simp_all <;> grind
  have contig : ∀ n (l : Loc) (H : Heap), (∀ j, H.get? j = if l ≤ j ∧ j < l + n then some 0 else none) →
      contiguous l (List.replicate n 0) H := by
    intro n
    induction n with
    | zero => intro l H hH; exact Heap.ext fun j => by rw [hH, if_neg (by simp)]; rfl
    | succ n ih =>
      intro l H hH
      refine ⟨(∅ : Heap).set l 0, H.delete l, ⟨fun j => ?_,
        Heap.ext fun j => ?_⟩, rfl, ih _ _ fun i => ?_⟩
      · simp; grind
      · have := hH j; simp; grind
      · have := hH i; simp; grind
  refine ⟨by simp [alloc, Prog.run, Res.NoFault], ?_⟩
  rintro x hg' ⟨⟨l, hl⟩, rfl, rfl⟩
  refine ⟨Heap.init l s ∅, ⟨fun i => ?_, Heap.ext fun i => ?_⟩, contig _ _ _ fun i => ?_⟩
  all_goals simp only [Heap.init, set_get, Heap.get?_union]
  · split
    · have := hl i
      simp_all
      grind
    · exact .inl rfl
  · split <;> rfl
  · simp only [Heap.get?_empty, List.mem_map, List.mem_range]
    congr 1
    exact propext ⟨fun ⟨a, ha, he⟩ => he ▸ ⟨Nat.le_add_left _ _, Nat.add_comm l s ▸ Nat.add_lt_add_right ha l⟩,
      fun ⟨h₁, h₂⟩ => ⟨i - l, Nat.sub_lt_left_of_lt_add h₁ h₂, Nat.sub_add_cancel h₁⟩⟩

theorem free_spec : ∀ l x, ⦃ l ↦ x ⦄ free l ⦃ fun _ => emp ⦄ := by
  intro l x m mf P hm_mf_disj
  simp [pointsTo] at P
  constructor
  . unfold free run
    simp [P, Res.NoFault]
  . intro _ mg' hrun
    refine ⟨m.delete l, ?_⟩
    simp [run, free, P, Membership.mem, Res.HasOutcome] at hrun
    have h_mdelete_emp : m.delete l = ∅ := (by
        rw [P]
        ext l' x'
        simp [Heap.get?_delete, Heap.get?_empty]
        grind
      )
    and_intros
    . simp [Heap.Disjoint]
      intro l'
      refine .inl ?_
      intro hl_ne
      rw [P, Heap.get?_set]
      simp [if_neg hl_ne]
    . rw [h_mdelete_emp]
      simp [Heap.union_emp]
      ext l' x'
      rw [← hrun, Heap.get?_delete]
      by_cases hl : l = l' <;> simp [hl]
      simp [Heap.Disjoint, P] at hm_mf_disj
      cases hm_mf_disj l' <;> grind
    . simp [emp, h_mdelete_emp]

theorem spec_comp :
  ∀ {P : SPred} {Q : β → SPred} {e₁ : Prog α} {e₂ : α → Prog β} (R : α → SPred),
  ⦃ P ⦄ e₁ ⦃ R ⦄ → (∀ x, ⦃ R x ⦄ e₂ x ⦃ Q ⦄) → ⦃ P ⦄ e₁ >>= e₂ ⦃ Q ⦄ := by
  intro P Q e₁ e₂ R hspec₁ hspec₂
  intro m₀ mf hpre hm₀_disj
  have ⟨hno_fault₁, hout₁⟩  := hspec₁ m₀ mf hpre hm₀_disj
  constructor
  . refine fault_of_bind hno_fault₁ ?_
    intro x mg₁ hrun₁
    have ⟨m₁, ⟨⟨hm₁_disj, hmidg_decomp⟩, hmid⟩⟩ := hout₁ hrun₁
    have ⟨hnof₂, _⟩ := hmidg_decomp ▸ hspec₂ x m₁ mf hmid hm₁_disj
    exact hnof₂
  . intro x' mg₂ hrun
    have ⟨x, ⟨mg₁, ⟨hrun₁, hrun₂⟩⟩⟩  := outcome_of_bind hrun
    have ⟨m₁, ⟨⟨hm₁_disj, hmidg_decomp⟩, hmid⟩⟩ := hout₁ hrun₁
    have ⟨_, hout₂⟩ := hmidg_decomp ▸ hspec₂ x m₁ mf hmid hm₁_disj
    exact hout₂ hrun₂

theorem Triple.pure_of_entails {P : SPred} {Q : α → SPred} {x : α} :
  (P ⊢ Q x) → ⦃ P ⦄ pure x ⦃ Q ⦄ := by
  intro hent h hf hp hdisj
  refine ⟨trivial, ?_⟩
  rintro x' hg' ⟨rfl, rfl⟩
  exact ⟨h, ⟨hdisj, rfl⟩, hent h hp⟩

theorem entails_refl {P} : P ⊢ P := by grind [Entails]

theorem entails_antisymm : ∀ {P₁ P₂}, P₁ ⊢ P₂ → P₂ ⊢ P₁ → P₁ = P₂ := by
  intro P1 P2 h1 h2
  apply funext
  intro m
  apply propext
  exact ⟨h1 m, h2 m⟩

theorem entails_compose {P R Q} : (P ⊢ R) → (R ⊢ Q) → (P ⊢ Q) := by
  intro h₁ h₂ m hp
  exact h₂ m <| h₁ m hp

theorem entails_entails_sep {Q P P'} : P ⊢ P' → Q ∗ P ⊢ Q ∗ P' := by
  intro hent m ⟨m₁, ⟨m₂, hsep⟩⟩
  refine ⟨m₁, ⟨m₂, ?_⟩⟩
  exact ⟨hsep.left, ⟨hsep.right.left, hent m₂ hsep.right.right⟩⟩

theorem wand_sep_entails {P Q} : P -* Q ∗ P ⊢ Q := by
  intro m ⟨m₁, ⟨m₂, ⟨hdecomp, ⟨hwand, hp⟩⟩⟩⟩
  exact hdecomp.right ▸ hwand m₂ hp

theorem sAll_entails_all {Φ : α → SPred} {x : α} : sAll Φ ⊢ Φ x := fun _ h => h x

theorem frame_rule' : ∀ {e : Prog α} {P Q} P', ⦃ P ⦄ e ⦃ Q ⦄ → ⦃ P' ∗ P ⦄ e ⦃ fun x => P' ∗ Q x ⦄ := by
  intro _ P Q P'
  simp [sep_comm P' _]
  exact frame_rule P'

theorem contiguous.get?_eq {l xs m} (hm : contiguous l xs m) (i : Nat) (hi : i < xs.length) :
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

theorem contiguous.set {l xs m} (hm : contiguous l xs m) (i : Nat) (y : Value) (hi : i < xs.length) :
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
  contiguous l xs = mut_borrowed l xs i hi ∗ (l + i ↦ xs[i]) := by
  apply funext
  intro m
  ext1
  constructor
  . intro h
    simp [sep]
    refine ⟨m.delete (l + i), ⟨(∅ : Heap).set (l + i) xs[i], ?_⟩⟩ 
    and_intros
    . exact Heap.delete_disjoint_set _ _ _
    . rw [Heap.delete_union_set]
      have hget := contiguous.get?_eq h i hi
      ext1 l'
      by_cases hl : l + i = l' <;> simp_all
    . simp [mut_borrowed, sAll, magicWand]
      rintro x m' rfl
      rw [Heap.delete_union_set]
      exact contiguous.set h i x hi
    . rfl
  . rintro ⟨m₁, m₂, ⟨_, rfl⟩, hborrow, hcell⟩
    have hrestored := hborrow xs[i] m₂ hcell
    rwa [List.set_getElem_self] at hrestored

theorem List.loop_spec
  {xs : List α}
  {body : α → β → Prog (ForInStep β)}
  {P : SPred} {Q : β → SPred}
  {init : β}
  (loopInv : Nat → SPred)
  (hstart : P ⊢ loopInv 0)
  (hbody : ∀ n σ, (h : n < xs.length) → ⦃ loopInv n ⦄ body xs[n] σ ⦃ fun s => ⌈∃ σ, s = .yield σ⌉ ∗ loopInv (n + 1) ⦄)
  (hend : ∀ σ, loopInv xs.length ⊢ Q σ)
  : ⦃ P ⦄ forIn xs init body ⦃ Q ⦄ := by
  have : ∀ n σ, (h : n ≤ xs.length) →
    ⦃ loopInv (xs.length - n) ⦄
    forIn (xs.drop (xs.length - n)) σ body
    ⦃ fun _ => loopInv xs.length ⦄ := by
    intro n σ h
    induction n generalizing σ with
    | zero =>
      simp
      exact Triple.pure_of_entails entails_refl
    | succ n' ih =>
      have hk : xs.length - (n' + 1) + 1 = xs.length - n' := by omega
      rw [List.drop_eq_getElem_cons (i := xs.length - (n' + 1)) (by omega), List.forIn_cons]
      refine spec_comp (fun s => ⌈∃ σ, s = .yield σ⌉ ∗ loopInv (xs.length - (n' + 1) + 1)) ?_ ?_
      . exact hbody (xs.length - (n' + 1)) σ (by omega)
      . intro s
        rw [sep_comm _ _, Triple.sep_sPure_is_pure_assume]
        intro ⟨σ, hs_eq⟩ 
        simp [hs_eq]
        rw [hk]
        exact ih σ (by omega)
  refine Triple.mono_pre ?_ hstart
  refine Triple.mono_post ?_ hend
  have hfull_loop := this (xs.length) init (by simp)
  simp [*] at hfull_loop
  exact hfull_loop

theorem mut_borrowed.unborrow {l y xs i hi} : mut_borrowed l xs i hi ∗ l + i ↦ y ⊢ contiguous l (xs.set i y) := by
  unfold mut_borrowed
  rw [sep_comm]
  refine entails_compose (entails_entails_sep <| sAll_entails_all (x := y)) ?_
  rw [sep_comm]
  exact entails_compose wand_sep_entails entails_refl

end MiniSl.Logic.Proofs
