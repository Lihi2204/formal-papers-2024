module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuki Nishimura, Tsubasa Takagi, "Complete
   and Terminating Tableau Calculus for Undirected Graph", arXiv:2405.09162 (v3),
   https://arxiv.org/abs/2405.09162v3. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09162.TableauSoundness

/-!
# Termination, Finite Model Property, and Completeness of `TAB` (`K(@)`)

Proofs of the termination property, finite model property, and Kripke completeness of the hybrid
logic tableau calculus $\mathbf{TAB}$ for $\mathbf{K(@)}$ over the class of all Kripke frames.

## Main declarations

- `Papers.arxiv_2405_09162.GenChain`: `d`-step nominal generation chains along `GenRel s`.
- `Papers.arxiv_2405_09162.KStateInv`, `Papers.arxiv_2405_09162.KStateInv.root`,
  `Papers.arxiv_2405_09162.KStateInv.of_kStep`, `Papers.arxiv_2405_09162.Tableau.kStateInv`:
  quasi-subformula and modal-depth invariant preserved across all $\mathbf{TAB}$ derivations.
- `Papers.arxiv_2405_09162.hasTermination_K`: termination property of $\mathbf{TAB}$
  (`Tableau.HasTermination KStep`).
- `Papers.arxiv_2405_09162.exists_finite_model_of_isSaturatedK`: finite Kripke model existence
  for open `IsSaturatedK` reachable branch states.
- `Papers.arxiv_2405_09162.exists_finite_countermodel_of_not_isProvableTAB`: finite countermodel
  existence for formulas unprovable in $\mathbf{TAB}$.
- `Papers.arxiv_2405_09162.completeness_K`,
  `Papers.arxiv_2405_09162.isValid_iff_isProvableTAB`: completeness and soundness-completeness
  equivalence of $\mathbf{TAB}$ over all Kripke frames.

## Source correspondence

- `main.tex` (`\label{secsyntaxK}`, Theorem `thmterm`):
  `KStateInv`, `hasTermination_K`.
- `main.tex` (`\label{secsyntaxK}`, Theorem `thmcomplete`):
  `exists_finite_model_of_isSaturatedK`, `exists_finite_countermodel_of_not_isProvableTAB`,
  `completeness_K`, `isValid_iff_isProvableTAB`.

## Formalization notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2405_09162

universe u v w

section TerminationK

variable {P : Type u} {N : Type v}

/-- `GenChain s d r j` holds when nominal `j` is reached from `r` in `d` steps of `GenRel s`. -/
def GenChain (s : BranchState P N) : ℕ → N → N → Prop
  | 0, r, j => r = j
  | d + 1, r, j => ∃ p : N, GenChain s d r p ∧ GenRel s p j

@[simp, grind =]
theorem genChain_zero {s : BranchState P N} {r j : N} :
    GenChain s 0 r j ↔ r = j := Iff.rfl

@[simp, grind =]
theorem genChain_succ {s : BranchState P N} {d : ℕ} {r j : N} :
    GenChain s (d + 1) r j ↔ ∃ p : N, GenChain s d r p ∧ GenRel s p j := Iff.rfl

/-- Structural invariant preserved by all `KStep` derivations from `BranchState.root`, bounding
non-accessibility formulas to quasi-subformulas of `rootFormula` and bounding `GenRel` chain depth
by `rootFormula.diaDepth`. -/
structure KStateInv (s : BranchState P N) : Prop extends ReachableInv s where
  /-- Every non-accessibility item on `s` has a quasi-subformula of `s.rootFormula` as its body. -/
  nonAcc_isQuasiSubformula : ∀ item ∈ s.items, item.isAcc = false →
    HybridFormula.IsQuasiSubformula item.formula s.rootFormula
  /-- Every nominal in `s.introList` either occurs in the root `@_{rootNom} rootFormula` or has a
  parent under `GenRel s`. -/
  introList_origin : ∀ k ∈ s.introList,
    k = s.rootNom ∨ HybridFormula.OccursIn k s.rootFormula ∨ ∃ i : N, GenRel s i k
  /-- Every generated nominal carries at least one non-accessibility item on `s`. -/
  gen_has_nonAcc : ∀ i j : N, GenRel s i j → ∃ φ : HybridFormula P N, ⟨j, φ, false⟩ ∈ s.items
  /-- Every `d`-step `GenRel` chain ending at `j` with `⟨j, ψ, false⟩ ∈ s.items` satisfies
  `d + ψ.diaDepth ≤ s.rootFormula.diaDepth`. -/
  chain_diaDepth_le : ∀ (d : ℕ) (r j : N) (ψ : HybridFormula P N),
    GenChain s d r j → ⟨j, ψ, false⟩ ∈ s.items →
    d + ψ.diaDepth ≤ s.rootFormula.diaDepth

/-- `BranchState.root i₀ φ₀` satisfies `KStateInv`. -/
theorem KStateInv.root (i₀ : N) (φ₀ : HybridFormula P N) :
    KStateInv (BranchState.root i₀ φ₀) where
  toReachableInv := ReachableInv.root i₀ φ₀
  nonAcc_isQuasiSubformula := by
    intro item hmem _
    simp only [BranchState.root_items, List.mem_singleton] at hmem
    subst hmem; exact (HybridFormula.isSubformula_self φ₀).isQuasiSubformula
  introList_origin := by
    intro k hk
    simp only [BranchState.root_introList, BranchState.root_rootNom, BranchState.root_rootFormula,
      List.mem_cons, mem_formulaNominalsList_iff] at hk ⊢
    exact hk.elim Or.inl (Or.inr ∘ Or.inl)
  gen_has_nonAcc := fun _ _ hgen ↦ by simp [genRel_iff] at hgen
  chain_diaDepth_le := by
    intro d _ _ ψ hchain hψ
    simp only [BranchState.root_items, List.mem_singleton, BranchItem.mk.injEq, and_true] at hψ
    rcases hψ with ⟨rfl, rfl⟩
    cases d with
    | zero => simp
    | succ d => obtain ⟨_, _, hgen⟩ := genChain_succ.mp hchain; simp [genRel_iff] at hgen

private theorem occursIn_of_isQuasiSubformula {k : N} {ψ φ : HybridFormula P N}
    (hq : HybridFormula.IsQuasiSubformula ψ φ) (hocc : HybridFormula.OccursIn k ψ) :
    HybridFormula.OccursIn k φ := by
  rw [HybridFormula.isQuasiSubformula_def] at hq
  rcases hq with hsub | ⟨χ, rfl, hsub⟩
  · exact HybridFormula.OccursIn.of_isSubformula hsub hocc
  · exact HybridFormula.OccursIn.of_isSubformula hsub (HybridFormula.occursIn_neg k χ |>.mp hocc)

private theorem nonAcc_eq_false_of_ne_dia {s : BranchState P N} (hinv : ReachableInv s)
    {i : N} {φ : HybridFormula P N} {b : Bool} (hmem : ⟨i, φ, b⟩ ∈ s.items)
    (hne : ∀ j : N, φ ≠ .dia (.nom j)) : b = false := by
  cases b with
  | false => rfl
  | true => obtain ⟨j, hf, _, _⟩ := hinv.acc_shape _ hmem rfl; exact absurd hf (hne j)

private theorem genChain_congr {s₁ s₂ : BranchState P N}
    (hgen : ∀ i j : N, GenRel s₁ i j ↔ GenRel s₂ i j) {d : ℕ} {r j : N} :
    GenChain s₁ d r j ↔ GenChain s₂ d r j := by
  induction d generalizing j with
  | zero => simp
  | succ d ih =>
    simp only [genChain_succ]
    exact exists_congr fun p ↦ and_congr (ih (j := p)) (hgen p j)

private theorem kStateInv_of_append_nonAcc {s : BranchState P N} (hinv : KStateInv s)
    {newItems : List (BranchItem P N)} (hreach' : ReachableInv (s.appendItems newItems []))
    (hnonAcc : ∀ item ∈ newItems, item.isAcc = false)
    (hquasi : ∀ item ∈ newItems, HybridFormula.IsQuasiSubformula item.formula s.rootFormula)
    (hdepth : ∀ (d : ℕ) (r p j : N) (ψ : HybridFormula P N),
      GenChain s d r p → GenRel s p j → ⟨j, ψ, false⟩ ∈ newItems →
      (d + 1) + ψ.diaDepth ≤ s.rootFormula.diaDepth) :
    KStateInv (s.appendItems newItems []) := by
  have hgen_iff : ∀ a b : N, GenRel (s.appendItems newItems []) a b ↔ GenRel s a b := by
    intro a b
    simp only [genRel_iff, BranchState.appendItems_items, List.mem_append]
    exact ⟨fun h ↦ h.elim id (fun h' ↦ by cases hnonAcc _ h'), Or.inl⟩
  refine ⟨hreach', ?_, ?_, ?_, ?_⟩
  · intro item hmem hacc
    rcases List.mem_append.mp hmem with hmem | hmem
    · exact hinv.nonAcc_isQuasiSubformula item hmem hacc
    · exact hquasi item hmem
  · intro k hk
    simp only [BranchState.appendItems_introList, List.append_nil] at hk
    rcases hinv.introList_origin k hk with h1 | h2 | ⟨i, h3⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr ⟨i, (hgen_iff i k).mpr h3⟩)
  · intro i j hgen
    obtain ⟨φ, hφ⟩ := hinv.gen_has_nonAcc i j ((hgen_iff i j).mp hgen)
    exact ⟨φ, List.mem_append_left _ hφ⟩
  · intro d r j ψ hchain hmem
    have hchain_s : GenChain s d r j := (genChain_congr hgen_iff).mp hchain
    rcases List.mem_append.mp hmem with hmem | hmem
    · exact hinv.chain_diaDepth_le d r j ψ hchain_s hmem
    · cases d with
      | zero => simpa using (hquasi _ hmem).diaDepth_le
      | succ k =>
        obtain ⟨p, hcp, hpj⟩ := genChain_succ.mp hchain_s
        exact hdepth k r p j ψ hcp hpj hmem

private theorem kStateInv_of_sameNom {s : BranchState P N} (hinv : KStateInv s)
    {i : N} {θ : HybridFormula P N} {b : Bool} {newItems : List (BranchItem P N)}
    (hreach' : ReachableInv (s.appendItems newItems []))
    (hmem : ⟨i, θ, b⟩ ∈ s.items) (hne : ∀ m : N, θ ≠ .dia (.nom m))
    (hspec : ∀ item ∈ newItems, item.nom = i ∧ item.isAcc = false ∧
      HybridFormula.IsQuasiSubformula item.formula s.rootFormula ∧
      item.formula.diaDepth ≤ θ.diaDepth) :
    KStateInv (s.appendItems newItems []) := by
  have hb := nonAcc_eq_false_of_ne_dia hinv.toReachableInv hmem hne
  subst hb
  refine kStateInv_of_append_nonAcc hinv hreach'
    (fun it hit ↦ (hspec it hit).2.1) (fun it hit ↦ (hspec it hit).2.2.1) ?_
  intro d r p j ψ hcp hpj hnew
  obtain ⟨hji, _, _, hle⟩ := hspec _ hnew
  dsimp only at hji hle; subst hji
  have hθ := hinv.chain_diaDepth_le (d + 1) r j θ (genChain_succ.mpr ⟨p, hcp, hpj⟩) hmem
  omega

private theorem kStateInv_of_jump {s : BranchState P N} (hinv : KStateInv s)
    {j₀ : N} {ψ θ : HybridFormula P N}
    (hreach' : ReachableInv (s.appendItems [⟨j₀, ψ, false⟩] []))
    (hq_ψ : HybridFormula.IsQuasiSubformula ψ s.rootFormula)
    (hq_θ : HybridFormula.IsQuasiSubformula θ s.rootFormula)
    (hocc : HybridFormula.OccursIn j₀ θ) :
    KStateInv (s.appendItems [⟨j₀, ψ, false⟩] []) := by
  refine kStateInv_of_append_nonAcc hinv hreach' (by simp) (by simpa using hq_ψ) ?_
  intro _ _ p j _ _ hpj hnew
  simp only [List.mem_singleton, BranchItem.mk.injEq, and_true] at hnew
  rcases hnew with ⟨rfl, _⟩
  exact absurd hpj (hinv.not_genRel_of_root (Or.inr (occursIn_of_isQuasiSubformula hq_θ hocc)))

/-- `KStateInv` is preserved across all child states of `KStep`. -/
theorem KStateInv.of_kStep {s s' : BranchState P N} {children : List (BranchState P N)}
    (hinv : KStateInv s) (hstep : KStep s children) (hs' : s' ∈ children) :
    KStateInv s' := by
  have hreach' : ReachableInv s' := hinv.toReachableInv.of_kStep hstep hs'
  cases hstep with
  | common hc =>
    cases hc with
    | @negNeg i φ b h =>
      rw [List.mem_singleton] at hs'; subst hs'
      have hb := nonAcc_eq_false_of_ne_dia hinv.toReachableInv h (by intro _; simp)
      have hq := (hinv.nonAcc_isQuasiSubformula _ (hb ▸ h) rfl).of_neg.of_neg
      exact kStateInv_of_sameNom hinv hreach' h (by intro _; simp) (by simpa using hq)
    | @andRule i φ₁ φ₂ b h =>
      rw [List.mem_singleton] at hs'; subst hs'
      have hb := nonAcc_eq_false_of_ne_dia hinv.toReachableInv h (by intro _; simp)
      have hq := hinv.nonAcc_isQuasiSubformula _ (hb ▸ h) rfl
      refine kStateInv_of_sameNom hinv hreach' h (by intro _; simp) ?_
      intro item hitem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hitem
      rcases hitem with rfl | rfl
      · exact ⟨rfl, rfl, hq.and_left, Nat.le_max_left _ _⟩
      · exact ⟨rfl, rfl, hq.and_right, Nat.le_max_right _ _⟩
    | @negAnd i φ₁ φ₂ b h =>
      have hb := nonAcc_eq_false_of_ne_dia hinv.toReachableInv h (by intro _; simp)
      have hq := hinv.nonAcc_isQuasiSubformula _ (hb ▸ h) rfl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
      rcases hs' with rfl | rfl
      · refine kStateInv_of_sameNom hinv hreach' h (by intro _; simp) ?_
        simp [hq.neg_and_left]
      · refine kStateInv_of_sameNom hinv hreach' h (by intro _; simp) ?_
        simp [hq.neg_and_right]
    | @negDia i j₀ φ b₁ b₂ h₁ h₂ =>
      rw [List.mem_singleton] at hs'; subst hs'
      have hb₁ := nonAcc_eq_false_of_ne_dia hinv.toReachableInv h₁ (by intro _; simp)
      subst hb₁
      have hq := (hinv.nonAcc_isQuasiSubformula _ h₁ rfl).of_neg_dia
      refine kStateInv_of_append_nonAcc hinv hreach' (by simp) (by simpa using hq) ?_
      intro d r p j ψ hcp hpj hnew
      simp only [List.mem_singleton, BranchItem.mk.injEq, and_true] at hnew
      rcases hnew with ⟨rfl, rfl⟩
      cases b₂ with
      | false =>
        have hq₂ := hinv.nonAcc_isQuasiSubformula _ h₂ rfl
        exact absurd hpj (hinv.not_genRel_of_root
          (Or.inr (occursIn_of_isQuasiSubformula hq₂ (by simp))))
      | true =>
        have hip : i = p := hinv.gen_unique_parent i p j h₂ hpj
        subst hip
        have := hinv.chain_diaDepth_le d r i φ.dia.neg hcp h₁
        simp only [HybridFormula.diaDepth_neg, HybridFormula.diaDepth_dia] at this ⊢
        omega
    | @atRule i j₀ φ b h =>
      rw [List.mem_singleton] at hs'; subst hs'
      have hb := nonAcc_eq_false_of_ne_dia hinv.toReachableInv h (by intro _; simp)
      have hq := hinv.nonAcc_isQuasiSubformula _ (hb ▸ h) rfl
      exact kStateInv_of_jump hinv hreach' hq.of_at hq (by simp)
    | @negAt i j₀ φ b h =>
      rw [List.mem_singleton] at hs'; subst hs'
      have hb := nonAcc_eq_false_of_ne_dia hinv.toReachableInv h (by intro _; simp)
      have hq := hinv.nonAcc_isQuasiSubformula _ (hb ▸ h) rfl
      exact kStateInv_of_jump hinv hreach' hq.of_neg_at hq (by simp)
    | @idRule i j₀ φ b₂ h₁ h₂ =>
      rw [List.mem_singleton] at hs'; subst hs'
      have hb₂ := nonAcc_eq_false_of_ne_dia hinv.toReachableInv h₂ (by intro _; simp)
      exact kStateInv_of_jump hinv hreach' (hinv.nonAcc_isQuasiSubformula _ h₁ rfl)
        (hinv.nonAcc_isQuasiSubformula _ (hb₂ ▸ h₂) rfl) (by simp)
  | @negNom i j₀ b h =>
    rw [List.mem_singleton] at hs'; subst hs'
    have hb := nonAcc_eq_false_of_ne_dia hinv.toReachableInv h (by intro _; simp)
    have hq := hinv.nonAcc_isQuasiSubformula _ (hb ▸ h) rfl
    exact kStateInv_of_jump hinv hreach' hq.of_neg hq (by simp)
  | @dia i j φ h hj _ =>
    rw [List.mem_singleton] at hs'; subst hs'
    have hq_dia := hinv.nonAcc_isQuasiSubformula _ h rfl
    have hi_mem : i ∈ s.introList := hinv.occurs_mem_introList _ h i (Or.inl rfl)
    let s' := s.appendItems [⟨i, .dia (.nom j), true⟩, ⟨j, φ, false⟩] [j]
    have hchain_old : ∀ (d : ℕ) (r m : N), m ≠ j → GenChain s' d r m → GenChain s d r m := by
      intro d r m hm_ne hch
      induction d generalizing m with
      | zero => simpa using hch
      | succ k ih =>
        obtain ⟨p, hcp, hpm⟩ := genChain_succ.mp hch
        simp only [s', genRel_iff, BranchState.appendItems_items, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false, BranchItem.mk.injEq, HybridFormula.dia_inj,
          HybridFormula.nom.injEq, and_true, reduceCtorEq, and_false] at hpm
        rcases hpm with hpm | ⟨_, rfl⟩
        · have hp_ne : p ≠ j := fun heq ↦
            hj (heq ▸ hinv.occurs_mem_introList _ hpm p (Or.inl rfl))
          exact genChain_succ.mpr ⟨p, ih p hp_ne hcp, hpm⟩
        · exact absurd rfl hm_ne
    refine ⟨hreach', ?_, ?_, ?_, ?_⟩
    · intro item hitem hacc
      simp only [BranchState.appendItems_items, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hitem
      rcases hitem with hitem | rfl | rfl
      · exact hinv.nonAcc_isQuasiSubformula item hitem hacc
      · cases hacc
      · exact hq_dia.of_dia
    · intro k hk
      rcases List.mem_append.mp hk with hk | hk
      · rcases hinv.introList_origin k hk with h1 | h2 | ⟨m, h3⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr ⟨m, List.mem_append_left _ h3⟩)
      · rw [List.mem_singleton.mp hk]
        exact Or.inr (Or.inr ⟨i, by simp [genRel_iff]⟩)
    · intro m₁ m₂ hm
      simp only [genRel_iff, BranchState.appendItems_items, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false, BranchItem.mk.injEq, HybridFormula.dia_inj,
        HybridFormula.nom.injEq, and_true, reduceCtorEq, and_false] at hm
      rcases hm with hm | ⟨rfl, rfl⟩
      · obtain ⟨ψ, hψ⟩ := hinv.gen_has_nonAcc m₁ m₂ hm
        exact ⟨ψ, List.mem_append_left _ hψ⟩
      · exact ⟨φ, by simp⟩
    · intro d r m ψ hch hψ
      simp only [BranchState.appendItems_items, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false, BranchItem.mk.injEq, reduceCtorEq, and_false,
        and_true, false_or] at hψ
      rcases hψ with hψ | ⟨hmj, hψφ⟩
      · have hm_ne : m ≠ j := fun heq ↦
          hj (heq ▸ hinv.occurs_mem_introList _ hψ m (Or.inl rfl))
        exact hinv.chain_diaDepth_le d r m ψ (hchain_old d r m hm_ne hch) hψ
      · subst m; subst ψ
        cases d with
        | zero => simpa using hq_dia.of_dia.diaDepth_le
        | succ k =>
          obtain ⟨p, hcp, hpj⟩ := genChain_succ.mp hch
          simp only [genRel_iff, BranchState.appendItems_items, List.mem_append, List.mem_cons,
            List.not_mem_nil, or_false, BranchItem.mk.injEq, and_true, reduceCtorEq,
            and_false] at hpj
          rcases hpj with hpj | hpi
          · exact absurd (hinv.occurs_mem_introList _ hpj j (Or.inr (by simp))) hj
          · subst p
            have hi_ne : i ≠ j := fun heq ↦ hj (heq ▸ hi_mem)
            have := hinv.chain_diaDepth_le k r i (.dia φ) (hchain_old k r i hi_ne hcp) h
            simp only [HybridFormula.diaDepth_dia] at this
            simp only [BranchState.appendItems_rootFormula]
            omega

/-- Every occupied node in a `KStep` tableau satisfies `KStateInv`. -/
theorem Tableau.kStateInv (T : Tableau P N KStep) {p : List ℕ} {s : BranchState P N}
    (hs : T.nodeAt p = some s) : KStateInv s := by
  induction p using List.reverseRecOn generalizing s with
  | nil =>
    rw [T.nodeAt_nil] at hs; injection hs with hs; subst hs
    exact KStateInv.root T.rootNom T.rootFormula
  | append_singleton p c ih =>
    obtain ⟨_, _, hp, hact, hget⟩ := T.edge_spec hs
    exact (ih hp).of_kStep hact.2.1 (List.mem_of_getElem? hget)

private def BranchGenChain {T : Tableau P N KStep} (Θ : TableauBranch T) : ℕ → N → N → Prop
  | 0, r, j => r = j
  | d + 1, r, j => ∃ p : N, BranchGenChain Θ d r p ∧ Θ.GenRel p j

private theorem branchGenChain_of_genChain {T : Tableau P N KStep} {Θ : TableauBranch T}
    {p : List ℕ} {s : BranchState P N} (hp : p ∈ Θ.addrs) (hs : T.nodeAt p = some s)
    {d : ℕ} {r j : N} (hch : GenChain s d r j) : BranchGenChain Θ d r j := by
  induction d generalizing j with
  | zero => exact genChain_zero.mp hch
  | succ d ih =>
    obtain ⟨m, hcm, hmj⟩ := genChain_succ.mp hch
    exact ⟨m, ih hcm, ⟨p, hp, s, hs, hmj⟩⟩

private theorem exists_root_genChain_of_mem_introList {s : BranchState P N}
    (hinv : KStateInv s) {k : N} (hk : k ∈ s.introList) :
    ∃ (d : ℕ) (r : N), d ≤ s.rootFormula.diaDepth ∧
      (r = s.rootNom ∨ HybridFormula.OccursIn r s.rootFormula) ∧ GenChain s d r k := by
  classical
  suffices haux : ∀ n : ℕ, ∀ x ∈ s.introList, s.introList.idxOf x = n →
      ∃ (d : ℕ) (r : N),
        (r = s.rootNom ∨ HybridFormula.OccursIn r s.rootFormula) ∧ GenChain s d r x by
    obtain ⟨d, r, hr, hch⟩ := haux _ k hk rfl
    refine ⟨d, r, ?_, hr, hch⟩
    cases d with
    | zero => exact Nat.zero_le _
    | succ d' =>
      obtain ⟨m, _, hmk⟩ := genChain_succ.mp hch
      obtain ⟨ψ, hψ⟩ := hinv.gen_has_nonAcc m k hmk
      have := hinv.chain_diaDepth_le (d' + 1) r k ψ hch hψ
      omega
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x hx hidx
    rcases hinv.introList_origin x hx with h1 | h2 | ⟨i, hix⟩
    · exact ⟨0, x, Or.inl h1, rfl⟩
    · exact ⟨0, x, Or.inr h2, rfl⟩
    · have hi_mem : i ∈ s.introList := hinv.occurs_mem_introList _ hix i (Or.inl rfl)
      obtain ⟨d, r, hr, hch⟩ := ih _ (hidx ▸ hinv.idxOf_lt_of_genRel hix) i hi_mem rfl
      exact ⟨d + 1, r, hr, ⟨i, hch, hix⟩⟩

private theorem exists_dia_edge_of_genRel (T : Tableau P N KStep) {p : List ℕ}
    {s : BranchState P N} (hs : T.nodeAt p = some s) {i j : N} (hgen : GenRel s i j) :
    ∃ (q : List ℕ) (c : ℕ) (sq sq' : BranchState P N) (φ : HybridFormula P N),
      q ++ [c] <+: p ∧ T.nodeAt q = some sq ∧ T.nodeAt (q ++ [c]) = some sq' ∧
      ⟨i, .dia φ, false⟩ ∈ sq.items ∧ j ∉ sq.introList ∧
      (¬ ∃ j' : N, ⟨i, .dia (.nom j'), true⟩ ∈ sq.items ∧ ⟨j', φ, false⟩ ∈ sq.items) ∧
      sq' = sq.appendItems [⟨i, .dia (.nom j), true⟩, ⟨j, φ, false⟩] [j] := by
  induction p using List.reverseRecOn generalizing s with
  | nil =>
    rw [T.nodeAt_nil] at hs; injection hs with hs; subst hs
    simp [genRel_iff] at hgen
  | append_singleton q c ih =>
    obtain ⟨sq, children, hq, hact, hget⟩ := T.edge_spec hs
    have hmem_ch : s ∈ children := List.mem_of_getElem? hget
    classical
    by_cases hold : GenRel sq i j
    · obtain ⟨q₀, c₀, sq₀, sq₀', φ, hpref, hq₀, hq₀', hdia, hj, hguard, heq⟩ := ih hq hold
      exact ⟨q₀, c₀, sq₀, sq₀', φ, hpref.trans (List.prefix_append q [c]),
        hq₀, hq₀', hdia, hj, hguard, heq⟩
    · cases hact.2.1 with
      | common hc =>
        cases hc <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem_ch <;>
          rcases hmem_ch with rfl | rfl <;>
          (simp only [genRel_iff, BranchState.appendItems_items, List.mem_append,
            List.mem_cons, List.not_mem_nil, or_false, BranchItem.mk.injEq,
            reduceCtorEq, and_false] at hgen
           exact absurd hgen hold)
      | negNom _ =>
        rw [List.mem_singleton] at hmem_ch; subst hmem_ch
        simp only [genRel_iff, BranchState.appendItems_items, List.mem_append,
          List.mem_singleton, BranchItem.mk.injEq, reduceCtorEq, and_false, or_false] at hgen
        exact absurd hgen hold
      | @dia i₁ j₁ φ hdia hj₁ hguard =>
        rw [List.mem_singleton] at hmem_ch; subst hmem_ch
        simp only [genRel_iff, BranchState.appendItems_items, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false, BranchItem.mk.injEq, HybridFormula.dia_inj,
          HybridFormula.nom.injEq, and_true, reduceCtorEq, and_false] at hgen
        rcases hgen with hgen | ⟨rfl, rfl⟩
        · exact absurd hgen hold
        · exact ⟨q, c, sq, _, φ, List.prefix_refl _, hq, hs, hdia, hj₁, hguard, rfl⟩

private theorem branch_genRel_children_finite {T : Tableau P N KStep} (Θ : TableauBranch T)
    (i : N) : {j : N | Θ.GenRel i j}.Finite := by
  classical
  have hex : ∀ x : {j : N // Θ.GenRel i j},
      ∃ (q : List ℕ) (c : ℕ) (sq sq' : BranchState P N)
        (φ : {ψ : HybridFormula P N // ψ ∈ T.rootFormula.quasiSubformulas}),
        q ∈ Θ.addrs ∧ q ++ [c] ∈ Θ.addrs ∧
        T.nodeAt q = some sq ∧ T.nodeAt (q ++ [c]) = some sq' ∧
        (¬ ∃ j' : N, ⟨i, .dia (.nom j'), true⟩ ∈ sq.items ∧ ⟨j', φ.1, false⟩ ∈ sq.items) ∧
        sq' = sq.appendItems [⟨i, .dia (.nom x.1), true⟩, ⟨x.1, φ.1, false⟩] [x.1] := by
    rintro ⟨j, p, hp, s, hs, hgen⟩
    obtain ⟨q, c, sq, sq', φ, hpref, hq, hq', hdia, _, hguard, heq⟩ :=
      exists_dia_edge_of_genRel T hs hgen
    have hqc_mem : q ++ [c] ∈ Θ.addrs := Θ.prefix_closed hpref hp
    have hq_mem : q ∈ Θ.addrs := Θ.prefix_closed (List.prefix_append q [c]) hqc_mem
    obtain ⟨_, _, _, _, _, hrf, _, _, _⟩ := T.prefix_spec List.nil_prefix hq
    have hq_φ : φ ∈ T.rootFormula.quasiSubformulas := by
      rw [HybridFormula.mem_quasiSubformulas_iff, ← hrf]
      exact ((T.kStateInv hq).nonAcc_isQuasiSubformula _ hdia rfl).of_dia
    exact ⟨q, c, sq, sq', ⟨φ, hq_φ⟩, hq_mem, hqc_mem, hq, hq', hguard, heq⟩
  choose qFn cFn sqFn sq'Fn φFn hq_mem hqc_mem hq_at hqc_at hguard hsq'_eq using hex
  have hinj : Function.Injective φFn := by
    intro x₁ x₂ hφ_eq
    have hφ_val : (φFn x₁).1 = (φFn x₂).1 := congrArg Subtype.val hφ_eq
    by_cases hq_eq : qFn x₁ = qFn x₂
    · have hqc_eq : qFn x₁ ++ [cFn x₁] = qFn x₂ ++ [cFn x₂] :=
        Θ.eq_of_length_eq (hqc_mem x₁) (hqc_mem x₂) (by simp [hq_eq])
      have hsq_eq : sqFn x₁ = sqFn x₂ := by
        have h1 := hq_at x₁; rw [hq_eq, hq_at x₂] at h1; exact Option.some.inj h1.symm
      have hsq'_eq12 : sq'Fn x₁ = sq'Fn x₂ := by
        have h1 := hqc_at x₁; rw [hqc_eq, hqc_at x₂] at h1; exact Option.some.inj h1.symm
      have hintro : (sq'Fn x₁).introList = (sq'Fn x₂).introList := by rw [hsq'_eq12]
      rw [hsq'_eq x₁, hsq'_eq x₂, BranchState.appendItems_introList,
        BranchState.appendItems_introList, hsq_eq] at hintro
      exact Subtype.ext (List.singleton_inj.mp (List.append_cancel_left hintro))
    · have hcontra : ∀ a b : {j : N // Θ.GenRel i j},
          (φFn a).1 = (φFn b).1 → qFn a <+: qFn b → qFn a ≠ qFn b → False := by
        intro a b hφab hpref hne
        have hlen_lt : (qFn a).length < (qFn b).length :=
          lt_of_le_of_ne hpref.length_le fun heq ↦ hne (hpref.eq_of_length heq)
        have hqc_pref : qFn a ++ [cFn a] <+: qFn b := by
          rcases Θ.chain (hqc_mem a) (hq_mem b) with h1 | h2
          · exact h1
          · have hle : (qFn b).length ≤ (qFn a).length + 1 := by simpa using h2.length_le
            have heq_len : (qFn b).length = (qFn a ++ [cFn a]).length := by simp; omega
            rw [h2.eq_of_length heq_len]
        obtain ⟨sqa', hsqa', _, _, _, _, hitems_pref, _, _⟩ := T.prefix_spec hqc_pref (hq_at b)
        rw [hqc_at a] at hsqa'; injection hsqa' with hsqa'; subst hsqa'
        exact hguard b ⟨a.1, hitems_pref.subset (by rw [hsq'_eq a]; simp),
          hitems_pref.subset (by rw [hsq'_eq a, ← hφab]; simp)⟩
      rcases Θ.chain (hq_mem x₁) (hq_mem x₂) with hpref | hpref
      · exact False.elim (hcontra x₁ x₂ hφ_val hpref hq_eq)
      · exact False.elim (hcontra x₂ x₁ hφ_val.symm hpref (Ne.symm hq_eq))
  have _ : Finite {j : N // Θ.GenRel i j} := Finite.of_injective φFn hinj
  exact Set.toFinite {j : N | Θ.GenRel i j}

private theorem branch_nominals_finite {T : Tableau P N KStep} (Θ : TableauBranch T) :
    Θ.nominals.Finite := by
  classical
  let Roots : Set N := insert T.rootNom {x : N | HybridFormula.OccursIn x T.rootFormula}
  have hroots_fin : Roots.Finite :=
    Set.Finite.insert T.rootNom (T.rootFormula.nominals.finite_toSet.subset fun _ hx ↦ by
      simpa using hx)
  let layer : ℕ → Set N := fun d ↦ {k : N | ∃ r ∈ Roots, BranchGenChain Θ d r k}
  have hlayer_fin : ∀ d : ℕ, (layer d).Finite := by
    intro d
    induction d with
    | zero =>
      refine hroots_fin.subset fun k ⟨r, hr, hch⟩ ↦ ?_
      change r = k at hch; rwa [← hch]
    | succ d ih =>
      refine (ih.biUnion fun p _ ↦ branch_genRel_children_finite Θ p).subset ?_
      rintro k ⟨r, hr, p, hcp, hpk⟩
      exact Set.mem_biUnion ⟨r, hr, hcp⟩ hpk
  refine ((Finset.finite_toSet (Finset.range (T.rootFormula.diaDepth + 1))).biUnion
    fun d _ ↦ hlayer_fin d).subset fun k hk ↦ ?_
  obtain ⟨item, ⟨p, hp, s, hs, hitem⟩, hocc⟩ := Θ.mem_nominals_iff.mp hk
  have hinv : KStateInv s := T.kStateInv hs
  obtain ⟨_, _, _, _, hrn, hrf, _, _, _⟩ := T.prefix_spec List.nil_prefix hs
  obtain ⟨d, r, hd_le, hr_orig, hch⟩ :=
    exists_root_genChain_of_mem_introList hinv (hinv.occurs_mem_introList item hitem k hocc)
  rw [hrn, hrf] at hr_orig; rw [hrf] at hd_le
  have hr_mem : r ∈ Roots := hr_orig.elim (fun h ↦ h ▸ Set.mem_insert _ _)
    (fun h ↦ Set.mem_insert_of_mem T.rootNom h)
  exact Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le hd_le))
    ⟨r, hr_mem, branchGenChain_of_genChain hp hs hch⟩

/-- **Termination of $\mathbf{TAB}$ ($\mathbf{K(@)}$)**: every branch in every $\mathbf{TAB}$
tableau is finite. -/
theorem hasTermination_K : Tableau.HasTermination (KStep (P := P) (N := N)) := by
  rw [Tableau.hasTermination_def]
  intro T Θ
  classical
  have hnom_fin : Θ.nominals.Finite := branch_nominals_finite Θ
  let F : Set (HybridFormula P N) :=
    (T.rootFormula.quasiSubformulas : Set (HybridFormula P N)) ∪
      ((fun j : N ↦ .dia (.nom j)) '' Θ.nominals)
  have hF_fin : F.Finite :=
    T.rootFormula.quasiSubformulas.finite_toSet.union (hnom_fin.image _)
  let tupleOf : BranchItem P N → N × HybridFormula P N × Bool :=
    fun it ↦ (it.nom, it.formula, it.isAcc)
  have hinj : Function.Injective tupleOf := fun ⟨_, _, _⟩ ⟨_, _, _⟩ h ↦ by
    simp only [tupleOf, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl
  have himg_sub : tupleOf '' Θ.items ⊆ Θ.nominals ×ˢ (F ×ˢ Set.univ) := by
    rintro _ ⟨item, hmem, rfl⟩
    obtain ⟨p, hp, s, hs, hitem⟩ := Θ.mem_items_iff.mp hmem
    have hinv : KStateInv s := T.kStateInv hs
    obtain ⟨_, _, _, _, _, hrf, _, _, _⟩ := T.prefix_spec List.nil_prefix hs
    refine ⟨⟨item, hmem, Or.inl rfl⟩, ?_, trivial⟩
    cases hacc : item.isAcc with
    | false =>
      exact Or.inl (HybridFormula.mem_quasiSubformulas_iff.mpr
        (hrf ▸ hinv.nonAcc_isQuasiSubformula item hitem hacc))
    | true =>
      obtain ⟨j, hform, _, _⟩ := hinv.acc_shape item hitem hacc
      exact Or.inr ⟨j, ⟨item, hmem, Or.inr (by rw [hform]; simp)⟩, hform.symm⟩
  have hitems_fin : Θ.items.Finite :=
    ((hnom_fin.prod (hF_fin.prod Set.finite_univ)).subset himg_sub).of_finite_image hinj.injOn
  by_contra hinf
  exact (Θ.isInfinite_iff_items_infinite.mp hinf) hitems_fin

end TerminationK

section CompletenessK

variable {P : Type u} {N : Type v}

private abbrev NomCarrier (s : BranchState P N) : Type v := {i : N // i ∈ s.introList}

private def stepNom (s : BranchState P N) (x y : NomCarrier s) : Prop :=
  ⟨x.1, .nom y.1, false⟩ ∈ s.items

private theorem stepNom_diamond {s : BranchState P N} (hsat : IsSaturatedK s)
    {a b c : NomCarrier s} (hab : stepNom s a b) (hac : stepNom s a c) :
    stepNom s b c ∧ stepNom s c b := by
  rw [isSaturatedK_def] at hsat
  have hid := hsat.1; rw [isSaturatedCommon_def] at hid
  exact ⟨hid.2.2.2.2.2.2 a.1 b.1 (.nom c.1) false hac hab,
    hid.2.2.2.2.2.2 a.1 c.1 (.nom b.1) false hab hac⟩

private theorem stepNom_strip_one {s : BranchState P N} (hsat : IsSaturatedK s)
    {a b c : NomCarrier s} (hab : stepNom s a b)
    (hac : Relation.ReflTransGen (stepNom s) a c) :
    ∃ d : NomCarrier s,
      Relation.ReflTransGen (stepNom s) b d ∧ Relation.ReflTransGen (stepNom s) c d := by
  induction hac using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨b, .refl, Relation.ReflTransGen.single hab⟩
  | @head _ a₁ ha₁ h₁c _ =>
    exact ⟨c, Relation.ReflTransGen.head (stepNom_diamond hsat hab ha₁).1 h₁c, .refl⟩

private theorem stepNom_confluent {s : BranchState P N} (hsat : IsSaturatedK s)
    {a b c : NomCarrier s} (hab : Relation.ReflTransGen (stepNom s) a b)
    (hac : Relation.ReflTransGen (stepNom s) a c) :
    ∃ d : NomCarrier s,
      Relation.ReflTransGen (stepNom s) b d ∧ Relation.ReflTransGen (stepNom s) c d := by
  induction hab using Relation.ReflTransGen.head_induction_on generalizing c with
  | refl => exact ⟨c, hac, .refl⟩
  | @head _ a₁ ha₁ _ ih =>
    obtain ⟨d₁, ha₁d₁, hcd₁⟩ := stepNom_strip_one hsat ha₁ hac
    obtain ⟨d, hbd, hd₁d⟩ := ih ha₁d₁
    exact ⟨d, hbd, hcd₁.trans hd₁d⟩

private def nomSetoid {s : BranchState P N} (hsat : IsSaturatedK s) : Setoid (NomCarrier s) where
  r x y := ∃ d : NomCarrier s,
    Relation.ReflTransGen (stepNom s) x d ∧ Relation.ReflTransGen (stepNom s) y d
  iseqv :=
    { refl := fun x ↦ ⟨x, .refl, .refl⟩
      symm := fun ⟨d, h₁, h₂⟩ ↦ ⟨d, h₂, h₁⟩
      trans := fun ⟨d₁, hxd₁, hyd₁⟩ ⟨d₂, hyd₂, hzd₂⟩ ↦ by
        obtain ⟨d, hd₁d, hd₂d⟩ := stepNom_confluent hsat hyd₁ hyd₂
        exact ⟨d, hxd₁.trans hd₁d, hzd₂.trans hd₂d⟩ }

private theorem mem_items_of_reflTransGen_stepNom {s : BranchState P N} (hsat : IsSaturatedK s)
    {x y : NomCarrier s} (hxy : Relation.ReflTransGen (stepNom s) x y)
    {φ : HybridFormula P N} (hφ : ⟨x.1, φ, false⟩ ∈ s.items) :
    ⟨y.1, φ, false⟩ ∈ s.items := by
  rw [isSaturatedK_def] at hsat
  have hid := hsat.1; rw [isSaturatedCommon_def] at hid
  induction hxy using Relation.ReflTransGen.head_induction_on with
  | refl => exact hφ
  | @head a b hab _ ih => exact ih (hid.2.2.2.2.2.2 a.1 b.1 φ false hφ hab)

private theorem exists_class_sink {s : BranchState P N} (hsat : IsSaturatedK s)
    (E : Quotient (nomSetoid hsat)) :
    ∃ z : NomCarrier s, @Quotient.mk _ (nomSetoid hsat) z = E ∧
      ∀ x : NomCarrier s, @Quotient.mk _ (nomSetoid hsat) x = E →
        Relation.ReflTransGen (stepNom s) x z := by
  classical
  have _ : Finite (NomCarrier s) := (List.finite_toSet s.introList).to_subtype
  let _ : Fintype (NomCarrier s) := Fintype.ofFinite (NomCarrier s)
  let mkQ : NomCarrier s → Quotient (nomSetoid hsat) := @Quotient.mk _ (nomSetoid hsat)
  let C : Finset (NomCarrier s) := Finset.univ.filter (fun x ↦ mkQ x = E)
  obtain ⟨e₀, rfl⟩ := Quotient.exists_rep E
  have hne : C.Nonempty := ⟨e₀, Finset.mem_filter.mpr ⟨Finset.mem_univ e₀, rfl⟩⟩
  have hfin_sink : ∀ (S : Finset (NomCarrier s)), S.Nonempty → (∀ x ∈ S, mkQ x = mkQ e₀) →
      ∃ z : NomCarrier s, mkQ z = mkQ e₀ ∧ ∀ x ∈ S, Relation.ReflTransGen (stepNom s) x z := by
    intro S
    induction S using Finset.induction_on with
    | empty => rintro ⟨_, hx⟩ _; simp at hx
    | @insert a S _ ih =>
      intro _ hS
      by_cases hSne : S.Nonempty
      · obtain ⟨z₀, hz₀_eq, hz₀_all⟩ := ih hSne (fun x hx ↦ hS x (Finset.mem_insert_of_mem hx))
        obtain ⟨d, had, hz₀d⟩ :=
          Quotient.exact ((hS a (Finset.mem_insert_self a S)).trans hz₀_eq.symm)
        have hd_eq : mkQ d = mkQ e₀ :=
          (Quotient.sound (s := nomSetoid hsat) ⟨d, hz₀d, .refl⟩).symm.trans hz₀_eq
        refine ⟨d, hd_eq, fun x hx ↦ ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxS
        · exact had
        · exact (hz₀_all x hxS).trans hz₀d
      · rw [Finset.not_nonempty_iff_eq_empty.mp hSne] at hS ⊢
        exact ⟨a, hS a (Finset.mem_singleton_self a), fun x hx ↦ by
          rw [Finset.mem_singleton.mp hx]⟩
  obtain ⟨z, hz_eq, hz_all⟩ := hfin_sink C hne (fun x hx ↦ (Finset.mem_filter.mp hx).2)
  exact ⟨z, hz_eq, fun x hx ↦ hz_all x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)⟩

/-- Model existence lemma for open `IsSaturatedK` reachable states: there exists a finite Kripke
model in `Type v` satisfying `@_i φ` for every non-accessibility item `⟨i, φ, false⟩ ∈ s.items`. -/
theorem exists_finite_model_of_isSaturatedK {s : BranchState P N}
    (hinv : ReachableInv s) (hopen : IsOpenState s) (hsat : IsSaturatedK s) :
    ∃ (W : Type v) (_ : Nonempty W) (_ : Finite W) (M : HybridModel P N W),
      ∀ (i : N) (φ : HybridFormula P N),
        ⟨i, φ, false⟩ ∈ s.items → M.Satisfies (M.nom i) φ := by
  classical
  let W := Quotient (nomSetoid hsat)
  let mkQ : NomCarrier s → W := @Quotient.mk _ (nomSetoid hsat)
  have _ : Finite (NomCarrier s) := (List.finite_toSet s.introList).to_subtype
  have hfin_W : Finite W := Finite.of_surjective mkQ Quotient.exists_rep
  let r₀ : NomCarrier s := ⟨s.rootNom, hinv.rootNom_mem_introList⟩
  have hne_W : Nonempty W := ⟨mkQ r₀⟩
  choose sink hsink_eq hto_sink using exists_class_sink hsat
  let M : HybridModel P N W :=
    { R := {p | ∃ (y : NomCarrier s) (b : Bool),
        ⟨(sink p.1).1, .dia (.nom y.1), b⟩ ∈ s.items ∧ mkQ y = p.2}
      val := fun p ↦ {E | ⟨(sink E).1, .var p, false⟩ ∈ s.items}
      nom := fun j ↦ if hj : j ∈ s.introList then mkQ ⟨j, hj⟩ else mkQ r₀ }
  have hnom_of_mem : ∀ {j : N} (hj : j ∈ s.introList), M.nom j = mkQ ⟨j, hj⟩ := by
    intro j hj; dsimp only [M]; split_ifs; rfl
  have hto_nom_sink : ∀ {j : N} (hj : j ∈ s.introList) {χ : HybridFormula P N},
      ⟨j, χ, false⟩ ∈ s.items → ⟨(sink (M.nom j)).1, χ, false⟩ ∈ s.items := by
    intro j hj χ hχ
    exact mem_items_of_reflTransGen_stepNom hsat
      (hto_sink (M.nom j) ⟨j, hj⟩ (hnom_of_mem hj).symm) hχ
  have hsat_unpack := hsat; rw [isSaturatedK_def] at hsat_unpack
  obtain ⟨hcom, hnegNom, hdia⟩ := hsat_unpack
  rw [isSaturatedCommon_def] at hcom
  obtain ⟨hnn, hand, hnand, hndia, hat, hnat, _⟩ := hcom
  have htruth : ∀ (n : ℕ) (φ : HybridFormula P N), φ.size = n →
      ∀ E : W, ⟨(sink E).1, φ, false⟩ ∈ s.items → M.Satisfies E φ := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro φ hsz E hmem; subst hsz
      cases φ with
      | var p => exact hmem
      | nom j =>
        have hj : j ∈ s.introList := hinv.occurs_mem_introList _ hmem j (Or.inr (by simp))
        rw [HybridModel.satisfies_nom, hnom_of_mem hj, ← hsink_eq E]
        exact Quotient.sound ⟨⟨j, hj⟩, Relation.ReflTransGen.single hmem, .refl⟩
      | and ψ₁ ψ₂ =>
        obtain ⟨h₁, h₂⟩ := hand _ ψ₁ ψ₂ false hmem
        exact ⟨ih ψ₁.size (by simp) ψ₁ rfl E h₁, ih ψ₂.size (by simp) ψ₂ rfl E h₂⟩
      | dia ψ =>
        obtain ⟨j', hacc, hj'_ψ⟩ := hdia _ ψ hmem
        have hj' : j' ∈ s.introList := hinv.occurs_mem_introList _ hj'_ψ j' (Or.inl rfl)
        let y : NomCarrier s := ⟨j', hj'⟩
        exact ⟨mkQ y, ⟨y, true, hacc, rfl⟩, ih ψ.size (by simp) ψ rfl (mkQ y)
          (mem_items_of_reflTransGen_stepNom hsat (hto_sink (mkQ y) y rfl) hj'_ψ)⟩
      | «at» j ψ =>
        have hj : j ∈ s.introList :=
          hinv.occurs_mem_introList _ hmem j (Or.inr (Or.inl rfl))
        exact ih ψ.size (by simp) ψ rfl (M.nom j) (hto_nom_sink hj (hat _ j ψ false hmem))
      | neg ψ =>
        cases ψ with
        | var p => exact fun hp ↦ hopen (isClosedState_of_mem hp hmem)
        | nom j =>
          have hj : j ∈ s.introList := hinv.occurs_mem_introList _ hmem j (Or.inr (by simp))
          rw [HybridModel.satisfies_neg, HybridModel.satisfies_nom, hnom_of_mem hj]
          intro hE
          have hsink_j : ⟨(sink E).1, .nom j, false⟩ ∈ s.items :=
            mem_items_of_reflTransGen_stepNom hsat
              (hto_sink E ⟨j, hj⟩ hE.symm) (hnegNom _ j false hmem)
          exact hopen (isClosedState_of_mem hsink_j hmem)
        | neg χ =>
          simpa using ih χ.size (by simp) χ rfl E (hnn _ χ false hmem)
        | and χ₁ χ₂ =>
          rw [HybridModel.satisfies_neg, HybridModel.satisfies_and]
          rcases hnand _ χ₁ χ₂ false hmem with h₁ | h₂
          · exact fun hb ↦ ih χ₁.neg.size (by simp) χ₁.neg rfl E h₁ hb.1
          · exact fun hb ↦ ih χ₂.neg.size (by simp) χ₂.neg rfl E h₂ hb.2
        | dia χ =>
          rw [HybridModel.satisfies_neg, HybridModel.satisfies_dia]
          rintro ⟨E₂, ⟨y, b, hrel, rfl⟩, hsat₂⟩
          exact ih χ.neg.size (by simp) χ.neg rfl (mkQ y)
            (mem_items_of_reflTransGen_stepNom hsat (hto_sink (mkQ y) y rfl)
              (hndia _ y.1 χ false b hmem hrel)) hsat₂
        | «at» j χ =>
          have hj : j ∈ s.introList := hinv.occurs_mem_introList _ hmem j (Or.inr (by simp))
          exact ih χ.neg.size (by simp) χ.neg rfl (M.nom j)
            (hto_nom_sink hj (hnat _ j χ false hmem))
  refine ⟨W, hne_W, hfin_W, M, fun i φ hmem ↦ ?_⟩
  have hi : i ∈ s.introList := hinv.occurs_mem_introList _ hmem i (Or.inl rfl)
  exact htruth φ.size φ rfl (M.nom i) (hto_nom_sink hi hmem)

/-- **Finite Model Property for $\mathbf{TAB}$ ($\mathbf{K(@)}$)**: every formula `φ` not provable
in $\mathbf{TAB}$ is falsified at some world of a finite Kripke model in any universe `Type w`. -/
theorem exists_finite_countermodel_of_not_isProvableTAB [Infinite N] {φ : HybridFormula P N}
    (hnot : ¬ IsProvableTAB φ) :
    ∃ (W : Type w) (_ : Nonempty W) (_ : Finite W) (M : HybridModel P N W) (w : W),
      ¬ M.Satisfies w φ := by
  obtain ⟨i₀, hnotocc⟩ := HybridFormula.exists_fresh_nominal_formula φ.neg
  let T : Tableau P N KStep := greedyTableau KStep i₀ φ.neg hnotocc
  have hnot_closed : ¬ T.IsClosed := fun hcl ↦
    hnot (by rw [isProvableTAB_def]; exact ⟨i₀, T, rfl, rfl, hcl⟩)
  rw [Tableau.isClosed_def] at hnot_closed
  push Not at hnot_closed
  obtain ⟨Θ, hopen_Θ⟩ := hnot_closed
  obtain ⟨_, s, _, hs, _, _, _, _, _, hclosed_iff, hhalt⟩ :=
    Θ.exists_terminal_of_finite (hasTermination_K T Θ)
  have hnot_cl_s : ¬ IsClosedState s := fun hcl ↦ hopen_Θ (hclosed_iff.mpr hcl)
  have hsat : IsSaturatedK s :=
    (isSaturatedK_iff_no_step s).mpr (hhalt.resolve_left hnot_cl_s)
  have hinv : ReachableInv s := T.reachableInv_k hs
  obtain ⟨_, _, _, _, _, hrf, _, _, _⟩ := T.prefix_spec List.nil_prefix hs
  obtain ⟨W', hne', hfin', M', hM'⟩ :=
    exists_finite_model_of_isSaturatedK hinv (isOpenState_iff.mpr hnot_cl_s) hsat
  have hroot_mem : ⟨s.rootNom, φ.neg, false⟩ ∈ s.items := by
    have := hinv.root_mem_items; rwa [hrf] at this
  have hfalse' : ¬ M'.Satisfies (M'.nom s.rootNom) φ :=
    HybridModel.satisfies_neg M' _ φ |>.mp (hM' s.rootNom φ.neg hroot_mem)
  have _ : Fintype W' := Fintype.ofFinite W'
  let W := ULift.{w} (Fin (Fintype.card W'))
  let e : W' ≃ W := (Fintype.equivFin W').trans Equiv.ulift.symm
  exact ⟨W, Nonempty.map e hne', inferInstance, M'.reindex e, e (M'.nom s.rootNom),
    fun h ↦ hfalse' ((M'.satisfies_reindex_iff e (M'.nom s.rootNom) φ).mp h)⟩

/-- **Completeness of $\mathbf{TAB}$ ($\mathbf{K(@)}$)**: every hybrid formula valid across all
Kripke models in `Type w` is provable in $\mathbf{TAB}$. -/
theorem completeness_K [Infinite N] {φ : HybridFormula P N}
    (hval : IsValid.{u, v, w} φ) : IsProvableTAB φ := by
  by_contra hnot
  obtain ⟨W, hne, _, M, w, hfalse⟩ :=
    exists_finite_countermodel_of_not_isProvableTAB.{u, v, w} hnot
  rw [isValid_def] at hval
  exact hfalse (@hval W hne M w)

/-- **Soundness and Completeness of $\mathbf{TAB}$ ($\mathbf{K(@)}$)**: a hybrid formula is valid
across all Kripke models in `Type w` iff it is provable in $\mathbf{TAB}$. -/
theorem isValid_iff_isProvableTAB [Infinite N] {φ : HybridFormula P N} :
    IsValid.{u, v, w} φ ↔ IsProvableTAB φ :=
  ⟨completeness_K, soundness_K⟩

end CompletenessK

end Papers.arxiv_2405_09162
