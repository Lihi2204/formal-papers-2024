module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuki Nishimura, Tsubasa Takagi, "Complete
   and Terminating Tableau Calculus for Undirected Graph", arXiv:2405.09162 (v1),
   https://arxiv.org/abs/2405.09162v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09162.UrfathersModel

/-!
# Non-Terminating Tableau Example Without Restriction $(D)$

Concrete non-terminating tableau and explicit infinite branch for
$\mathbf{TAB} + [\square_{\mathit{sym}}]$ without restriction $(D)$, verified under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2405_09162.KBoxSymStep`, `Papers.arxiv_2405_09162.KBoxSymStep.children_spec`:
  step rules for $\mathbf{TAB}$ extended with $[\square_{\mathit{sym}}]$ without restriction $(D)$
  and monotonicity of child states.
- `Papers.arxiv_2405_09162.fig2RootFormula`,
  `Papers.arxiv_2405_09162.not_occursIn_zero_fig2RootFormula`: root formula
  $\diamondsuit \diamondsuit 1 \land @_1 \square \diamondsuit \diamondsuit 1$ and freshness of root
  nominal `0`.
- `Papers.arxiv_2405_09162.fig2CycleStep`, `Papers.arxiv_2405_09162.fig2State`,
  `Papers.arxiv_2405_09162.fig2Tableau`: cyclic transition, state sequence, and non-terminating
  tableau in $\mathbf{TAB} + [\square_{\mathit{sym}}]$.
- `Papers.arxiv_2405_09162.Θ_fig2`, `Papers.arxiv_2405_09162.Θ_fig2_genRel_root`,
  `Papers.arxiv_2405_09162.Θ_fig2_genRel_even`, `Papers.arxiv_2405_09162.Θ_fig2_genRel_odd`,
  `Papers.arxiv_2405_09162.Θ_fig2_isInfinite`,
  `Papers.arxiv_2405_09162.not_hasTermination_KBoxSymStep`: explicit infinite branch, its
  generation edges, proof of infiniteness, and failure of termination.

## Source correspondence

- `main.tex` (`\label{subsecconstruct}`, Example 1 and Figure 2
  `tabsym`, lines 336–366): `KBoxSymStep`, `KBoxSymStep.children_spec`, `fig2RootFormula`,
  `not_occursIn_zero_fig2RootFormula`, `fig2CycleStep`, `fig2State`, `fig2Tableau`, `Θ_fig2`,
  `Θ_fig2_genRel_root`, `Θ_fig2_genRel_even`, `Θ_fig2_genRel_odd`, `Θ_fig2_isInfinite`,
  `not_hasTermination_KBoxSymStep`.

## Formalization notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2405_09162

universe u v w

section Fig2NonTermination

/-- Step rules of $\mathbf{TAB}$ extended with $[\square_{\mathit{sym}}]$ (`boxSymPos` and
`boxSym`), without restriction $(D)$. -/
inductive KBoxSymStep {P : Type u} {N : Type v} (s : BranchState P N) :
    List (BranchState P N) → Prop
  | kstep {children : List (BranchState P N)} :
      KStep s children → KBoxSymStep s children
  | boxSymPos {i j : N} {φ : HybridFormula P N} {b₁ b₂ : Bool} :
      ⟨i, φ.box, b₁⟩ ∈ s.items →
      ⟨j, .dia (.nom i), b₂⟩ ∈ s.items →
      KBoxSymStep s [s.appendItems [⟨j, φ, false⟩]]
  | boxSym {i j : N} {ψ : HybridFormula P N} {b₁ b₂ : Bool} :
      ⟨i, ψ.dia.neg, b₁⟩ ∈ s.items →
      ⟨j, .dia (.nom i), b₂⟩ ∈ s.items →
      KBoxSymStep s [s.appendItems [⟨j, ψ.neg, false⟩]]

/-- Every `KBoxSymStep` produces a nonempty list of child states extending `s`. -/
theorem KBoxSymStep.children_spec {P : Type u} {N : Type v}
    {s : BranchState P N} {children : List (BranchState P N)} (h : KBoxSymStep s children) :
    children ≠ [] ∧ ∀ s' ∈ children,
      s'.rootNom = s.rootNom ∧ s'.rootFormula = s.rootFormula ∧
      s.items <+: s'.items ∧ s.introList <+: s'.introList := by
  cases h with
  | kstep hk => exact hk.children_spec
  | boxSymPos _ _ => simp
  | boxSym _ _ => simp

/-- `KBoxSymStep` satisfies `StepMonotone`. -/
instance {P : Type u} {N : Type v} : StepMonotone (KBoxSymStep (P := P) (N := N)) :=
  ⟨KBoxSymStep.children_spec⟩

/-- Root body formula $\diamondsuit \diamondsuit 1 \land @_1 \square \diamondsuit \diamondsuit 1$
used in the non-terminating $\mathbf{TAB} + [\square_{\mathit{sym}}]$ example. -/
def fig2RootFormula : HybridFormula ℕ ℕ :=
  ((HybridFormula.nom 1).dia.dia).and (.at 1 ((HybridFormula.nom 1).dia.dia.box))

/-- Freshness of root nominal `0` in `fig2RootFormula`. -/
theorem not_occursIn_zero_fig2RootFormula : ¬ HybridFormula.OccursIn 0 fig2RootFormula := by
  simp [fig2RootFormula, HybridFormula.box_def]

/-- Cyclic transition function producing steps 10–20 and all subsequent repetitions of the
non-terminating branch. -/
def fig2CycleStep (t : ℕ) (s : BranchState ℕ ℕ) : BranchState ℕ ℕ :=
  let n := t / 3
  let m := 2 * n + 2
  if t % 3 = 0 then
    s.appendItems
      [⟨m, (HybridFormula.nom (m + 2)).dia, true⟩,
        ⟨m + 2, (HybridFormula.nom 1).dia, false⟩] [m + 2]
  else if t % 3 = 1 then
    s.appendItems
      [⟨m + 2, (HybridFormula.nom (m + 3)).dia, true⟩,
        ⟨m + 3, HybridFormula.nom 1, false⟩] [m + 3]
  else
    s.appendItems [⟨m + 2, (HybridFormula.nom 1).dia.dia, false⟩]

/-- Sequence of branch states reproducing the infinite branch without restriction $(D)$, where
`fig2State 9` is the 15-item prefix before the blocking step. -/
def fig2State : ℕ → BranchState ℕ ℕ
  | 0 => BranchState.root 0 fig2RootFormula
  | 1 => (fig2State 0).appendItems
      [⟨0, (HybridFormula.nom 1).dia.dia, false⟩,
        ⟨0, .at 1 ((HybridFormula.nom 1).dia.dia.box), false⟩]
  | 2 => (fig2State 1).appendItems
      [⟨0, (HybridFormula.nom 2).dia, true⟩, ⟨2, (HybridFormula.nom 1).dia, false⟩] [2]
  | 3 => (fig2State 2).appendItems [⟨1, (HybridFormula.nom 1).dia.dia.box, false⟩]
  | 4 => (fig2State 3).appendItems
      [⟨2, (HybridFormula.nom 3).dia, true⟩, ⟨3, HybridFormula.nom 1, false⟩] [3]
  | 5 => (fig2State 4).appendItems [⟨2, (HybridFormula.nom 1).dia.dia, false⟩]
  | 6 => (fig2State 5).appendItems [⟨1, HybridFormula.nom 1, false⟩]
  | k + 7 => fig2CycleStep k (fig2State (k + 6))

private lemma fig2State_add_seven (t : ℕ) :
    fig2State (t + 7) = fig2CycleStep t (fig2State (t + 6)) := rfl

private def Fig2ItemShape (it : BranchItem ℕ ℕ) : Prop :=
  it.formula = fig2RootFormula ∨
  it.formula = (HybridFormula.nom 1).dia.dia ∨
  it.formula = .at 1 ((HybridFormula.nom 1).dia.dia.box) ∨
  (∃ j : ℕ, it.formula = (HybridFormula.nom j).dia) ∨
  it.formula = (HybridFormula.nom 1).dia.dia.box ∨
  it.formula = .nom 1

private theorem fig2State_items_shape (k : ℕ) :
    ∀ it ∈ (fig2State k).items, Fig2ItemShape it := by
  induction k with
  | zero =>
    intro it hit
    simp only [fig2State, BranchState.root_items, List.mem_singleton] at hit
    subst hit; exact Or.inl rfl
  | succ k ih =>
    rcases k with _ | _ | _ | _ | _ | _ | t
    · intro it hit
      change it ∈ ((fig2State 0).appendItems _).items at hit
      simp only [BranchState.appendItems_items, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hit
      rcases hit with hit | rfl | rfl
      · exact ih it hit
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    · intro it hit
      change it ∈ ((fig2State 1).appendItems _ [2]).items at hit
      simp only [BranchState.appendItems_items, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hit
      rcases hit with hit | rfl | rfl
      · exact ih it hit
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨2, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨1, rfl⟩)))
    · intro it hit
      change it ∈ ((fig2State 2).appendItems _).items at hit
      simp only [BranchState.appendItems_items, List.mem_append,
        List.mem_singleton] at hit
      rcases hit with hit | rfl
      · exact ih it hit
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · intro it hit
      change it ∈ ((fig2State 3).appendItems _ [3]).items at hit
      simp only [BranchState.appendItems_items, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hit
      rcases hit with hit | rfl | rfl
      · exact ih it hit
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨3, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    · intro it hit
      change it ∈ ((fig2State 4).appendItems _).items at hit
      simp only [BranchState.appendItems_items, List.mem_append,
        List.mem_singleton] at hit
      rcases hit with hit | rfl
      · exact ih it hit
      · exact Or.inr (Or.inl rfl)
    · intro it hit
      change it ∈ ((fig2State 5).appendItems _).items at hit
      simp only [BranchState.appendItems_items, List.mem_append,
        List.mem_singleton] at hit
      rcases hit with hit | rfl
      · exact ih it hit
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    · intro it hit
      change it ∈ (fig2State (t + 7)).items at hit
      rw [fig2State_add_seven t] at hit
      dsimp only [fig2CycleStep] at hit
      split_ifs at hit with h0 h1
      · simp only [BranchState.appendItems_items, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false] at hit
        rcases hit with hit | rfl | rfl
        · exact ih it hit
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨2 * (t / 3) + 4, rfl⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨1, rfl⟩)))
      · simp only [BranchState.appendItems_items, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false] at hit
        rcases hit with hit | rfl | rfl
        · exact ih it hit
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨2 * (t / 3) + 5, rfl⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      · simp only [BranchState.appendItems_items, List.mem_append, List.mem_singleton] at hit
        rcases hit with hit | rfl
        · exact ih it hit
        · exact Or.inr (Or.inl rfl)

private theorem fig2State_not_closed (k : ℕ) : ¬ IsClosedState (fig2State k) := by
  rw [isClosedState_iff, isClosedItems_def]
  rintro ⟨it₁, h₁, it₂, h₂, _, hneg⟩
  have hs₁ := fig2State_items_shape k it₁ h₁
  have hs₂ := fig2State_items_shape k it₂ h₂
  rcases hs₂ with h | h | h | ⟨j, h⟩ | h | h <;> rw [h] at hneg
  · cases hneg
  · cases hneg
  · cases hneg
  · cases hneg
  · rw [HybridFormula.box_def] at hneg
    have hinj : it₁.formula = (HybridFormula.nom 1).dia.dia.neg.dia :=
      HybridFormula.neg_inj.mp hneg.symm
    rcases hs₁ with h' | h' | h' | ⟨j', h'⟩ | h' | h' <;> rw [h'] at hinj
    · cases hinj
    · cases hinj
    · cases hinj
    · cases hinj
    · cases hinj
    · cases hinj
  · cases hneg

private theorem fig2Cycle_inv (t : ℕ) :
    (∀ x ∈ (fig2State (t + 6)).introList, x ≤ 2 * (t / 3) + 3 + t % 3) ∧
    (⟨1, (HybridFormula.nom 1).dia.dia.box, false⟩ ∈ (fig2State (t + 6)).items) ∧
    (∀ it ∈ (fig2State (t + 6)).items,
      it.formula = (HybridFormula.nom 1).dia → it.nom % 2 = 0) ∧
    (∀ a b : ℕ,
      ⟨2 * a + 2, (HybridFormula.nom b).dia, true⟩ ∈ (fig2State (t + 6)).items →
      b % 2 = 1 ∨ (b = 2 * a + 4 ∧ 3 * a < t)) ∧
    (∀ i b : ℕ, ⟨i, (HybridFormula.nom b).dia, true⟩ ∈ (fig2State (t + 6)).items →
      i ≤ 2 * (t / 3) + 2 + (if t % 3 = 2 then 2 else 0)) ∧
    (∀ i : ℕ, ⟨i, (HybridFormula.nom 1).dia.dia, false⟩ ∈ (fig2State (t + 6)).items →
      i ≤ 2 * (t / 3) + 2) ∧
    (t % 3 = 0 →
      ⟨2 * (t / 3) + 2, (HybridFormula.nom 1).dia.dia, false⟩ ∈ (fig2State (t + 6)).items) ∧
    (t % 3 = 1 →
      ⟨2 * (t / 3) + 4, (HybridFormula.nom 1).dia, false⟩ ∈ (fig2State (t + 6)).items) ∧
    (t % 3 = 2 →
      ⟨2 * (t / 3) + 4, (HybridFormula.nom 1).dia, false⟩ ∈ (fig2State (t + 6)).items) := by
  induction t with
  | zero =>
    refine ⟨by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro it hit hdia
      have h : ∀ item ∈ (fig2State 6).items,
          item.formula = (HybridFormula.nom 1).dia → item.nom % 2 = 0 := by decide
      exact h it hit hdia
    · intro a b hab
      have h : ∀ it ∈ (fig2State 6).items, it.isAcc = true →
          it.formula = (HybridFormula.nom 2).dia ∨
          it.formula = (HybridFormula.nom 3).dia := by decide
      rcases h _ hab rfl with heq | heq
      · injection heq with hnom; injection hnom with hb; subst hb
        have hnom2 : ∀ it ∈ (fig2State 6).items,
            it.formula = (HybridFormula.nom 2).dia → it.nom = 0 := by decide
        have := hnom2 _ hab rfl
        dsimp only at this
        omega
      · injection heq with hnom; injection hnom with hb; subst hb
        exact Or.inl (by decide)
    · intro i b hib
      have h : ∀ it ∈ (fig2State 6).items, it.isAcc = true → it.nom ≤ 2 := by decide
      exact h _ hib rfl
    · intro i hi
      have h : ∀ it ∈ (fig2State 6).items,
          it.formula = (HybridFormula.nom 1).dia.dia → it.nom ≤ 2 := by decide
      exact h _ hi rfl
    · intro _; decide
    · intro hm; cases hm
    · intro hm; cases hm
  | succ t ih =>
    obtain ⟨ih_in, ih_box, ih_even, ih_acc, ih_acc_le, ih_dd_le, ih_r0, ih_r1, ih_r2⟩ := ih
    have hle_step : 2 * (t / 3) + 3 + t % 3 ≤ 2 * ((t + 1) / 3) + 3 + (t + 1) % 3 := by omega
    have hstep : fig2State (t + 1 + 6) = fig2CycleStep t (fig2State (t + 6)) :=
      fig2State_add_seven t
    rw [hstep]
    dsimp only [fig2CycleStep]
    by_cases h0 : t % 3 = 0
    · rw [ite_eq_left_iff.mpr fun hm ↦ absurd h0 hm]
      have ht_ne2 : t % 3 ≠ 2 := by omega
      have ht1_ne2 : (t + 1) % 3 ≠ 2 := by omega
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        simp only [BranchState.appendItems_introList, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact (ih_in x hx).trans hle_step
        · omega
      · exact List.mem_append_left _ ih_box
      · intro it hit hdia
        simp only [BranchState.appendItems_items, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false] at hit
        rcases hit with hit | rfl | rfl
        · exact ih_even it hit hdia
        · cases hdia
        · simp only; omega
      · intro a b hab
        simp only [BranchState.appendItems_items, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false] at hab
        rcases hab with hab | h_eq | h_eq
        · rcases ih_acc a b hab with hb | ⟨rfl, hlt⟩
          · exact Or.inl hb
          · exact Or.inr ⟨rfl, Nat.lt_succ_of_lt hlt⟩
        · injection h_eq with hnom hform
          injection hform with hform
          injection hform with hb
          have ha : a = t / 3 := by omega
          subst ha; subst hb
          exact Or.inr ⟨rfl, by omega⟩
        · injection h_eq with _ _ hisAcc; cases hisAcc
      · intro i b hib
        simp only [BranchState.appendItems_items, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false] at hib
        rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm ht1_ne2]
        rcases hib with hib | h_eq | h_eq
        · have hle := ih_acc_le i b hib
          rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm ht_ne2] at hle
          omega
        · injection h_eq with hnom _
          omega
        · injection h_eq with _ _ hisAcc; cases hisAcc
      · intro i hi
        simp only [BranchState.appendItems_items, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false] at hi
        rcases hi with hi | h_eq | h_eq
        · have := ih_dd_le i hi
          omega
        · injection h_eq with _ _ hisAcc; cases hisAcc
        · injection h_eq with _ hform; cases hform
      · intro hm1; omega
      · intro _
        simp only [BranchState.appendItems_items, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false]
        right; right
        have hd : (t + 1) / 3 = t / 3 := by omega
        rw [hd]
      · intro hm1; omega
    · rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm h0]
      by_cases h1 : t % 3 = 1
      · rw [ite_eq_left_iff.mpr fun hm ↦ absurd h1 hm]
        have ht_ne2 : t % 3 ≠ 2 := by omega
        have ht1_eq2 : (t + 1) % 3 = 2 := by omega
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro x hx
          simp only [BranchState.appendItems_introList, List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact (ih_in x hx).trans hle_step
          · omega
        · exact List.mem_append_left _ ih_box
        · intro it hit hdia
          simp only [BranchState.appendItems_items, List.mem_append, List.mem_cons,
            List.not_mem_nil, or_false] at hit
          rcases hit with hit | rfl | rfl
          · exact ih_even it hit hdia
          · cases hdia
          · cases hdia
        · intro a b hab
          simp only [BranchState.appendItems_items, List.mem_append, List.mem_cons,
            List.not_mem_nil, or_false] at hab
          rcases hab with hab | h_eq | h_eq
          · rcases ih_acc a b hab with hb | ⟨rfl, hlt⟩
            · exact Or.inl hb
            · exact Or.inr ⟨rfl, Nat.lt_succ_of_lt hlt⟩
          · injection h_eq with _ hform
            injection hform with hform
            injection hform with hb
            subst hb
            exact Or.inl (by omega)
          · injection h_eq with _ _ hisAcc; cases hisAcc
        · intro i b hib
          simp only [BranchState.appendItems_items, List.mem_append, List.mem_cons,
            List.not_mem_nil, or_false] at hib
          rw [ite_eq_left_iff.mpr fun hm ↦ absurd ht1_eq2 hm]
          rcases hib with hib | h_eq | h_eq
          · have hle := ih_acc_le i b hib
            rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm ht_ne2] at hle
            omega
          · injection h_eq with hnom _
            omega
          · injection h_eq with _ _ hisAcc; cases hisAcc
        · intro i hi
          simp only [BranchState.appendItems_items, List.mem_append, List.mem_cons,
            List.not_mem_nil, or_false] at hi
          rcases hi with hi | h_eq | h_eq
          · have := ih_dd_le i hi
            omega
          · injection h_eq with _ _ hisAcc; cases hisAcc
          · injection h_eq with _ hform; cases hform
        · intro hm1; omega
        · intro hm1; omega
        · intro _
          have hd : (t + 1) / 3 = t / 3 := by omega
          rw [hd]
          exact List.mem_append_left _ (ih_r1 h1)
      · rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm h1]
        have h2 : t % 3 = 2 := by omega
        have ht1_ne2 : (t + 1) % 3 ≠ 2 := by omega
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro x hx
          simp only [BranchState.appendItems_introList, List.append_nil] at hx
          exact (ih_in x hx).trans hle_step
        · exact List.mem_append_left _ ih_box
        · intro it hit hdia
          simp only [BranchState.appendItems_items, List.mem_append] at hit
          rcases hit with hit | hit
          · exact ih_even it hit hdia
          · simp only [List.mem_singleton] at hit; subst hit; cases hdia
        · intro a b hab
          simp only [BranchState.appendItems_items, List.mem_append] at hab
          rcases hab with hab | h_eq
          · rcases ih_acc a b hab with hb | ⟨rfl, hlt⟩
            · exact Or.inl hb
            · exact Or.inr ⟨rfl, Nat.lt_succ_of_lt hlt⟩
          · simp only [List.mem_singleton] at h_eq
            injection h_eq with _ _ hisAcc; cases hisAcc
        · intro i b hib
          simp only [BranchState.appendItems_items, List.mem_append] at hib
          rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm ht1_ne2]
          rcases hib with hib | h_eq
          · have hle := ih_acc_le i b hib
            rw [ite_eq_left_iff.mpr fun hm ↦ absurd h2 hm] at hle
            omega
          · simp only [List.mem_singleton] at h_eq
            injection h_eq with _ _ hisAcc; cases hisAcc
        · intro i hi
          simp only [BranchState.appendItems_items, List.mem_append] at hi
          rcases hi with hi | h_eq
          · have := ih_dd_le i hi
            omega
          · simp only [List.mem_singleton] at h_eq
            injection h_eq with hnom _
            omega
        · intro _
          simp only [BranchState.appendItems_items, List.mem_append]
          right
          have hd : (t + 1) / 3 = t / 3 + 1 := by omega
          rw [hd]
          simp [show 2 * (t / 3) + 2 + 2 = 2 * (t / 3 + 1) + 2 by omega]
        · intro hm1; omega
        · intro hm1; omega

private theorem fig2State_nom_mem_introList (m : ℕ) :
    ∀ it ∈ (fig2State m).items, it.nom ∈ (fig2State m).introList := by
  induction m with
  | zero => decide
  | succ m ihm =>
    rcases m with _ | _ | _ | _ | _ | _ | u
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · intro item hmem
      change item ∈ (fig2State (u + 7)).items at hmem
      change item.nom ∈ (fig2State (u + 7)).introList
      rw [fig2State_add_seven u] at hmem ⊢
      dsimp only [fig2CycleStep] at hmem ⊢
      split_ifs at hmem ⊢ with hu0 hu1
      · simp only [BranchState.appendItems_items, BranchState.appendItems_introList,
          List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢
        rcases hmem with hmem | rfl | rfl
        · exact Or.inl (ihm item hmem)
        · have h := ihm _ ((fig2Cycle_inv u).2.2.2.2.2.2.1 hu0)
          exact Or.inl h
        · exact Or.inr rfl
      · simp only [BranchState.appendItems_items, BranchState.appendItems_introList,
          List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢
        rcases hmem with hmem | rfl | rfl
        · exact Or.inl (ihm item hmem)
        · have h := ihm _ ((fig2Cycle_inv u).2.2.2.2.2.2.2.1 hu1)
          exact Or.inl (by simpa [Nat.add_assoc] using h)
        · exact Or.inr rfl
      · simp only [BranchState.appendItems_items, BranchState.appendItems_introList,
          List.mem_append, List.mem_singleton, List.append_nil] at hmem ⊢
        rcases hmem with hmem | rfl
        · exact ihm item hmem
        · have hu2 : u % 3 = 2 := by omega
          have h := ihm _ ((fig2Cycle_inv u).2.2.2.2.2.2.2.2 hu2)
          simpa [Nat.add_assoc] using h

private theorem fig2State_step_all (k : ℕ) :
    ActiveStep KBoxSymStep (fig2State k) [fig2State (k + 1)] := by
  refine ⟨fig2State_not_closed k, ?_, ?_⟩
  · rcases k with _ | _ | _ | _ | _ | _ | t
    · exact KBoxSymStep.kstep (KStep.common (CommonRuleStep.andRule (b := false) (by decide)))
    · refine KBoxSymStep.kstep (KStep.dia (i := 0) (j := 2) (φ := (HybridFormula.nom 1).dia)
        (by decide) (by decide) ?_)
      rintro ⟨j', hj', _⟩
      have h : ∃ it ∈ (fig2State 1).items, it.isAcc = true := ⟨_, hj', rfl⟩
      revert h; decide
    · exact KBoxSymStep.kstep (KStep.common (CommonRuleStep.atRule (i := 0) (b := false)
        (by decide)))
    · refine KBoxSymStep.kstep (KStep.dia (i := 2) (j := 3) (φ := HybridFormula.nom 1)
        (by decide) (by decide) ?_)
      rintro ⟨j', hj', _⟩
      have h : ∃ it ∈ (fig2State 3).items, it.nom = 2 ∧ it.isAcc = true := ⟨_, hj', rfl, rfl⟩
      revert h; decide
    · exact KBoxSymStep.boxSymPos (i := 1) (j := 2) (b₁ := false) (b₂ := false)
        (by decide) (by decide)
    · exact KBoxSymStep.kstep (KStep.common (CommonRuleStep.idRule (i := 3) (j := 1) (b₂ := false)
        (by decide) (by decide)))
    · obtain ⟨h_in, h_box, h_even, h_acc, h_acc_le, _, h_r0, h_r1, h_r2⟩ := fig2Cycle_inv t
      change KBoxSymStep (fig2State (t + 6)) [fig2State (t + 7)]
      rw [fig2State_add_seven t]
      dsimp only [fig2CycleStep]
      split_ifs with h0 h1
      · refine KBoxSymStep.kstep (KStep.dia (h_r0 h0) ?_ ?_)
        · intro hmem
          have := h_in _ hmem
          omega
        · rintro ⟨j', hj'_acc, hj'_dia⟩
          rcases h_acc (t / 3) j' hj'_acc with hodd | ⟨_, hlt⟩
          · have hev := h_even _ hj'_dia rfl
            dsimp only at hev
            omega
          · omega
      · refine KBoxSymStep.kstep (KStep.dia (h_r1 h1) ?_ ?_)
        · intro hmem
          have := h_in _ hmem
          omega
        · rintro ⟨j', hj'_acc, _⟩
          have hle := h_acc_le _ _ hj'_acc
          have hne2 : t % 3 ≠ 2 := by omega
          rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm hne2] at hle
          omega
      · have h2 : t % 3 = 2 := by omega
        exact KBoxSymStep.boxSymPos h_box (h_r2 h2)
  · intro s' hs'
    rw [List.mem_singleton] at hs'
    subst hs'
    rcases k with _ | _ | _ | _ | _ | _ | t
    · exact ⟨⟨0, (HybridFormula.nom 1).dia.dia, false⟩, by decide, by decide⟩
    · exact ⟨⟨0, (HybridFormula.nom 2).dia, true⟩, by decide, by decide⟩
    · exact ⟨⟨1, (HybridFormula.nom 1).dia.dia.box, false⟩, by decide, by decide⟩
    · exact ⟨⟨2, (HybridFormula.nom 3).dia, true⟩, by decide, by decide⟩
    · exact ⟨⟨2, (HybridFormula.nom 1).dia.dia, false⟩, by decide, by decide⟩
    · exact ⟨⟨1, HybridFormula.nom 1, false⟩, by decide, by decide⟩
    · obtain ⟨h_in, _, _, _, _, h_dd_le, _, _, _⟩ := fig2Cycle_inv t
      have h_occ_le : ∀ it ∈ (fig2State (t + 6)).items,
          it.nom ≤ 2 * (t / 3) + 3 + t % 3 := fun it hit ↦
        h_in _ (fig2State_nom_mem_introList (t + 6) it hit)
      change ∃ item ∈ (fig2State (t + 7)).items, item ∉ (fig2State (t + 6)).items
      rw [fig2State_add_seven t]
      dsimp only [fig2CycleStep]
      split_ifs with h0 h1
      · refine ⟨⟨2 * (t / 3) + 4, (HybridFormula.nom 1).dia, false⟩, ?_, fun hmem ↦ ?_⟩
        · simp
        · have hle := h_occ_le _ hmem; dsimp only at hle; omega
      · refine ⟨⟨2 * (t / 3) + 5, HybridFormula.nom 1, false⟩, ?_, fun hmem ↦ ?_⟩
        · simp
        · have hle := h_occ_le _ hmem; dsimp only at hle; omega
      · refine ⟨⟨2 * (t / 3) + 4, (HybridFormula.nom 1).dia.dia, false⟩, ?_, fun hmem ↦ ?_⟩
        · simp
        · have hle := h_dd_le _ hmem
          omega

/-- Explicit non-terminating tableau in $\mathbf{TAB} + [\square_{\mathit{sym}}]$ without $(D)$
starting from $@_0 (\diamondsuit \diamondsuit 1 \land @_1 \square \diamondsuit \diamondsuit 1)$. -/
def fig2Tableau : Tableau ℕ ℕ KBoxSymStep where
  rootNom := 0
  rootFormula := fig2RootFormula
  rootNom_not_occursIn := not_occursIn_zero_fig2RootFormula
  nodeAt p := if p.all (· == 0) then some (fig2State p.length) else none
  nodeAt_nil := rfl
  nodeAt_none_append p c hp := by
    simp only [ite_eq_right_iff] at hp
    have hfalse : p.all (· == 0) = false := by
      cases h : p.all (· == 0)
      · rfl
      · exact absurd (hp h) (by simp)
    simp [List.all_append, hfalse]
  nodeAt_step p s hs := by
    split_ifs at hs with hall
    · injection hs with hs; subst hs
      right
      refine ⟨[fig2State (p.length + 1)], fig2State_step_all p.length, fun c ↦ ?_⟩
      cases c with
      | zero => simp [List.all_append, hall]
      | succ c => simp [List.all_append]

/-- The explicit infinite branch $\Theta$ in `fig2Tableau`. -/
def Θ_fig2 : TableauBranch fig2Tableau where
  addrs := {p : List ℕ | p.all (· == 0) = true}
  nil_mem := rfl
  mem_isSome p hp := by
    simp only [Set.mem_ofPred_eq] at hp
    simp only [fig2Tableau, hp, ↓reduceIte, Option.isSome_some]
  prefix_closed p₁ p₂ hpref hp₂ := by
    obtain ⟨q, rfl⟩ := hpref
    simp only [Set.mem_ofPred_eq, List.all_append, Bool.and_eq_true] at hp₂ ⊢
    exact hp₂.1
  chain p₁ p₂ hp₁ hp₂ := by
    simp only [Set.mem_ofPred_eq] at hp₁ hp₂
    have hrep : ∀ p : List ℕ, p.all (· == 0) = true → p = List.replicate p.length 0 := by
      intro p hp
      induction p with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hp
        rw [hp.1, List.length_cons, List.replicate_succ]
        exact congrArg (0 :: ·) (ih hp.2)
    rw [hrep p₁ hp₁, hrep p₂ hp₂]
    rcases le_total p₁.length p₂.length with h | h
    · exact Or.inl ⟨List.replicate (p₂.length - p₁.length) 0, by
        rw [← List.replicate_add]; congr 1; omega⟩
    · exact Or.inr ⟨List.replicate (p₁.length - p₂.length) 0, by
        rw [← List.replicate_add]; congr 1; omega⟩
  maximal p hp _ := by
    simp only [Set.mem_ofPred_eq] at hp ⊢
    exact ⟨0, by simp [List.all_append, hp]⟩

private theorem mem_fig2State_Θ_items (k : ℕ) {it : BranchItem ℕ ℕ}
    (hit : it ∈ (fig2State k).items) : it ∈ Θ_fig2.items := by
  refine (Θ_fig2.mem_items_iff).mpr ⟨List.replicate k 0, ?_, fig2State k, ?_, hit⟩
  · simp [Θ_fig2]
  · simp [fig2Tableau]

/-- Root generation step `0 ≺_Θ 2` on `Θ_fig2`. -/
theorem Θ_fig2_genRel_root : Θ_fig2.GenRel 0 2 :=
  (Θ_fig2.genRel_iff).mpr (mem_fig2State_Θ_items 2 (by decide))

/-- Even-step generation `(2 * n + 2) ≺_Θ (2 * n + 4)` on `Θ_fig2` for every `n : ℕ`. -/
theorem Θ_fig2_genRel_even (n : ℕ) : Θ_fig2.GenRel (2 * n + 2) (2 * n + 4) := by
  refine (Θ_fig2.genRel_iff).mpr (mem_fig2State_Θ_items (3 * n + 7) ?_)
  have hmod : (3 * n) % 3 = 0 := by omega
  have hdiv : (3 * n) / 3 = n := by omega
  rw [fig2State_add_seven (3 * n)]
  simp [fig2CycleStep, hmod, hdiv]

/-- Odd-step generation `(2 * n + 2) ≺_Θ (2 * n + 3)` on `Θ_fig2` for every `n : ℕ`. -/
theorem Θ_fig2_genRel_odd (n : ℕ) : Θ_fig2.GenRel (2 * n + 2) (2 * n + 3) := by
  cases n with
  | zero => exact (Θ_fig2.genRel_iff).mpr (mem_fig2State_Θ_items 4 (by decide))
  | succ n =>
    refine (Θ_fig2.genRel_iff).mpr (mem_fig2State_Θ_items (3 * n + 8) ?_)
    have hmod0 : (3 * n + 1) % 3 ≠ 0 := by omega
    have hmod1 : (3 * n + 1) % 3 = 1 := by omega
    have hdiv : (3 * n + 1) / 3 = n := by omega
    rw [fig2State_add_seven (3 * n + 1)]
    dsimp only [fig2CycleStep]
    rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm hmod0,
      ite_eq_left_iff.mpr fun hm ↦ absurd hmod1 hm]
    simp only [hdiv, BranchState.appendItems_items, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false]
    right; left
    congr 2

/-- `Θ_fig2` is an infinite branch in `fig2Tableau`. -/
theorem Θ_fig2_isInfinite : Θ_fig2.IsInfinite := by
  refine (Θ_fig2.isInfinite_iff_items_infinite).mpr ?_
  have hinj : Function.Injective
      (fun n : ℕ ↦ (⟨⟨2 * n + 2, (HybridFormula.nom (2 * n + 4)).dia, true⟩,
        (Θ_fig2.genRel_iff).mp (Θ_fig2_genRel_even n)⟩ : Θ_fig2.items)) := by
    intro a b h
    have heq := BranchItem.mk.inj (congrArg Subtype.val h)
    dsimp only at heq
    have hnom : 2 * a + 2 = 2 * b + 2 := heq.1
    omega
  exact Set.infinite_coe_iff.mp (Infinite.of_injective _ hinj)

/-- $\mathbf{TAB} + [\square_{\mathit{sym}}]$ without restriction $(D)$ lacks the termination
property (`¬ Tableau.HasTermination KBoxSymStep`). -/
theorem not_hasTermination_KBoxSymStep :
    ¬ Tableau.HasTermination (KBoxSymStep (P := ℕ) (N := ℕ)) :=
  fun hterm ↦ Θ_fig2_isInfinite (hterm fig2Tableau Θ_fig2)

end Fig2NonTermination

end Papers.arxiv_2405_09162
