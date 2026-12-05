module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Quentin Blomet and Paul Égré, "ST and TS as Product and Sum", arXiv:2401.03436 (2024-01-07),
https://arxiv.org/abs/2401.03436. Original paper copyright (c) 2024 Quentin Blomet and Paul
Égré, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2401_03436.Defs

/-!
# Inclusion Relations, Counterexamples, and Product-Sum Duality

This module formalizes the foundational comparison results between the Strong Kleene consequence
relations $\mathsf{K}_3$, $\mathsf{LP}$, $\mathsf{ST}$, and $\mathsf{TS}$, the failure of
intersection, union, and unrestricted relational composition to characterize $\mathbb{ST}^+$ and
$\mathbb{TS}^+$, and the De Morgan duality between relative product and relative sum.

## Main declarations

- **Inclusions and strict separations**: `Papers.arxiv_2401_03436.k3Valid_of_tsValid`,
  `Papers.arxiv_2401_03436.lpValid_of_tsValid`, `Papers.arxiv_2401_03436.stValid_of_k3Valid`,
  `Papers.arxiv_2401_03436.stValid_of_lpValid`,
  `Papers.arxiv_2401_03436.tsValidSet_subset_k3ValidSet`,
  `Papers.arxiv_2401_03436.tsValidSet_subset_lpValidSet`,
  `Papers.arxiv_2401_03436.k3ValidSet_subset_stValidSet`,
  `Papers.arxiv_2401_03436.lpValidSet_subset_stValidSet`,
  `Papers.arxiv_2401_03436.tsValidSet_ssubset_k3ValidSet`,
  `Papers.arxiv_2401_03436.tsValidSet_ssubset_lpValidSet`,
  `Papers.arxiv_2401_03436.k3ValidSet_ssubset_stValidSet`,
  `Papers.arxiv_2401_03436.lpValidSet_ssubset_stValidSet`,
  `Papers.arxiv_2401_03436.k3ValidSet_not_subset_lpValidSet`,
  `Papers.arxiv_2401_03436.lpValidSet_not_subset_k3ValidSet`.
- **Paracompleteness, paraconsistency, and structural failures**:
  `Papers.arxiv_2401_03436.k3Valid_self_of_nonempty`,
  `Papers.arxiv_2401_03436.lpValid_self_of_nonempty`, `Papers.arxiv_2401_03436.k3_paracomplete`,
  `Papers.arxiv_2401_03436.lp_paraconsistent`, `Papers.arxiv_2401_03436.stValid_excluded_middle`,
  `Papers.arxiv_2401_03436.stValid_explosion`, `Papers.arxiv_2401_03436.stValid_top_lambda`,
  `Papers.arxiv_2401_03436.stValid_lambda_bot`, `Papers.arxiv_2401_03436.not_stValid_top_bot`,
  `Papers.arxiv_2401_03436.st_not_transitive`, `Papers.arxiv_2401_03436.ts_not_reflexive`.
- **Intersection, union, composition, and duality**:
  `Papers.arxiv_2401_03436.tsValidSet_ne_inter`, `Papers.arxiv_2401_03436.tsValidSet_ne_union`,
  `Papers.arxiv_2401_03436.stValidSet_ne_inter`, `Papers.arxiv_2401_03436.stValidSet_ne_union`,
  `Papers.arxiv_2401_03436.stValidSet_empty_eq_union`,
  `Papers.arxiv_2401_03436.ripley_counterexample`, `Papers.arxiv_2401_03436.k3_lp_subset_relComp`,
  `Papers.arxiv_2401_03436.k3_lp_ssubset_relComp`,
  `Papers.arxiv_2401_03436.cobreros_counterexample`,
  `Papers.arxiv_2401_03436.stValidSet_ne_relComp`,
  `Papers.arxiv_2401_03436.relProd_eq_compl_relSum_compl`,
  `Papers.arxiv_2401_03436.relSum_eq_compl_relProd_compl`.

## Source correspondence

All anchors refer to `STTS.tex`:

- Section 2 (`\label{sec:definitions}`), l. 156 and l. 168: `k3_paracomplete`,
  `lp_paraconsistent`, `stValid_top_lambda`, `stValid_lambda_bot`, `not_stValid_top_bot`,
  `st_not_transitive`, `ts_not_reflexive`.
- Section 2, Figure `\ref{fig:incl}` (p. 199): `tsValidSet_subset_k3ValidSet`,
  `tsValidSet_subset_lpValidSet`, `k3ValidSet_subset_stValidSet`, `lpValidSet_subset_stValidSet`,
  `tsValidSet_ssubset_k3ValidSet`, `tsValidSet_ssubset_lpValidSet`,
  `k3ValidSet_ssubset_stValidSet`, `lpValidSet_ssubset_stValidSet`,
  `k3ValidSet_not_subset_lpValidSet`, `lpValidSet_not_subset_k3ValidSet`.
- Section 3 (`\label{sec:relations}`), ll. 205–248: `tsValidSet_ne_inter`, `tsValidSet_ne_union`,
  `stValidSet_ne_inter`, `stValidSet_ne_union`, `ripley_counterexample`, `k3_lp_subset_relComp`,
  `k3_lp_ssubset_relComp`, `cobreros_counterexample`, `stValidSet_ne_relComp`.
- Section 3, Fact (`\label{duality}`, ll. 270–303):
  `relProd_eq_compl_relSum_compl`, `relSum_eq_compl_relProd_compl`.
-/

@[expose] public section

namespace Papers.arxiv_2401_03436

section InclusionsAndBasicProperties

variable {α : Type*}

private lemma valid_mono {F Val β : Type*} {eval : (β → Val) → F → Val}
    {D₁ D₁' D₂ D₂' : Set Val} (h₁ : D₁' ⊆ D₁) (h₂ : D₂ ⊆ D₂')
    {Γ Δ : Finset F} (h : valid eval D₁ D₂ Γ Δ) : valid eval D₁' D₂' Γ Δ := by
  rw [valid_iff] at h ⊢; intro v; rw [satisfies_iff]; intro hΓ
  obtain ⟨δ, hδ, hδD⟩ := (satisfies_iff eval D₁ D₂ v Γ Δ).mp (h v) fun γ hγ ↦ h₁ (hΓ γ hγ)
  exact ⟨δ, hδ, h₂ hδD⟩

/-- Every $\mathsf{TS}$-valid inference is $\mathsf{K}_3$-valid. -/
theorem k3Valid_of_tsValid {Γ Δ : Finset (SKFormula α)} (h : tsValid Γ Δ) : k3Valid Γ Δ :=
  (k3Valid_def Γ Δ).mpr <|
    valid_mono strictSet_subset_tolerantSet Set.Subset.rfl ((tsValid_def Γ Δ).mp h)

/-- Every $\mathsf{TS}$-valid inference is $\mathsf{LP}$-valid. -/
theorem lpValid_of_tsValid {Γ Δ : Finset (SKFormula α)} (h : tsValid Γ Δ) : lpValid Γ Δ :=
  (lpValid_def Γ Δ).mpr <|
    valid_mono Set.Subset.rfl strictSet_subset_tolerantSet ((tsValid_def Γ Δ).mp h)

/-- Every $\mathsf{K}_3$-valid inference is $\mathsf{ST}$-valid. -/
theorem stValid_of_k3Valid {Γ Δ : Finset (SKFormula α)} (h : k3Valid Γ Δ) : stValid Γ Δ :=
  (stValid_def Γ Δ).mpr <|
    valid_mono Set.Subset.rfl strictSet_subset_tolerantSet ((k3Valid_def Γ Δ).mp h)

/-- Every $\mathsf{LP}$-valid inference is $\mathsf{ST}$-valid. -/
theorem stValid_of_lpValid {Γ Δ : Finset (SKFormula α)} (h : lpValid Γ Δ) : stValid Γ Δ :=
  (stValid_def Γ Δ).mpr <|
    valid_mono strictSet_subset_tolerantSet Set.Subset.rfl ((lpValid_def Γ Δ).mp h)

/-- Inclusion $\mathbb{TS}^+ \subseteq \mathbb{K}_3^+$ of valid inference sets. -/
theorem tsValidSet_subset_k3ValidSet : tsValidSet α ⊆ k3ValidSet α := fun ⟨_, _⟩ h ↦
  (mem_k3ValidSet_iff _ _).mpr (k3Valid_of_tsValid ((mem_tsValidSet_iff _ _).mp h))

/-- Inclusion $\mathbb{TS}^+ \subseteq \mathbb{LP}^+$ of valid inference sets. -/
theorem tsValidSet_subset_lpValidSet : tsValidSet α ⊆ lpValidSet α := fun ⟨_, _⟩ h ↦
  (mem_lpValidSet_iff _ _).mpr (lpValid_of_tsValid ((mem_tsValidSet_iff _ _).mp h))

/-- Inclusion $\mathbb{K}_3^+ \subseteq \mathbb{ST}^+$ of valid inference sets. -/
theorem k3ValidSet_subset_stValidSet : k3ValidSet α ⊆ stValidSet α := fun ⟨_, _⟩ h ↦
  (mem_stValidSet_iff _ _).mpr (stValid_of_k3Valid ((mem_k3ValidSet_iff _ _).mp h))

/-- Inclusion $\mathbb{LP}^+ \subseteq \mathbb{ST}^+$ of valid inference sets. -/
theorem lpValidSet_subset_stValidSet : lpValidSet α ⊆ stValidSet α := fun ⟨_, _⟩ h ↦
  (mem_stValidSet_iff _ _).mpr (stValid_of_lpValid ((mem_lpValidSet_iff _ _).mp h))

/-- Reflexivity of $\mathsf{K}_3$ on nonempty finite sets of formulas. -/
theorem k3Valid_self_of_nonempty {Γ : Finset (SKFormula α)} (hΓ : Γ.Nonempty) : k3Valid Γ Γ := by
  rw [k3Valid_iff]; intro v; rw [k3Satisfies_iff]; intro htop
  obtain ⟨γ, hγ⟩ := hΓ; exact ⟨γ, hγ, htop γ hγ⟩

/-- Reflexivity of $\mathsf{LP}$ on nonempty finite sets of formulas. -/
theorem lpValid_self_of_nonempty {Γ : Finset (SKFormula α)} (hΓ : Γ.Nonempty) : lpValid Γ Γ := by
  rw [lpValid_iff]; intro v; rw [lpSatisfies_iff]; intro hnbot
  obtain ⟨γ, hγ⟩ := hΓ; exact ⟨γ, hγ, hnbot γ hγ⟩

private lemma not_k3Valid_singleton {φ ψ : SKFormula α} (v : α → KleeneThreeChain)
    (hφ : φ.eval v = .top) (hψ : ψ.eval v ≠ .top) : ¬ k3Valid {φ} {ψ} := fun h ↦ by
  simp only [k3Valid_iff, k3Satisfies_iff, Finset.mem_singleton, forall_eq, exists_eq_left] at h
  exact hψ (h v hφ)

private lemma not_lpValid_singleton {φ ψ : SKFormula α} (v : α → KleeneThreeChain)
    (hφ : φ.eval v ≠ .bot) (hψ : ψ.eval v = .bot) : ¬ lpValid {φ} {ψ} := fun h ↦ by
  simp only [lpValid_iff, lpSatisfies_iff, Finset.mem_singleton, forall_eq, exists_eq_left] at h
  exact h v hφ hψ

private lemma not_stValid_singleton {φ ψ : SKFormula α} (v : α → KleeneThreeChain)
    (hφ : φ.eval v = .top) (hψ : ψ.eval v = .bot) : ¬ stValid {φ} {ψ} := fun h ↦ by
  simp only [stValid_iff, stSatisfies_iff, Finset.mem_singleton, forall_eq, exists_eq_left] at h
  exact h v hφ hψ

private lemma not_tsValid_singleton {φ ψ : SKFormula α} (v : α → KleeneThreeChain)
    (hφ : φ.eval v ≠ .bot) (hψ : ψ.eval v ≠ .top) : ¬ tsValid {φ} {ψ} := fun h ↦ by
  simp only [tsValid_iff, tsSatisfies_iff, Finset.mem_singleton, forall_eq, exists_eq_left] at h
  exact hψ (h v hφ)

private lemma not_k3Valid_empty_singleton {ψ : SKFormula α} (v : α → KleeneThreeChain)
    (hψ : ψ.eval v ≠ .top) : ¬ k3Valid ∅ {ψ} := fun h ↦ by
  simp only [k3Valid_iff, k3Satisfies_iff, Finset.notMem_empty, false_implies, implies_true,
    Finset.mem_singleton, exists_eq_left, forall_const] at h
  exact hψ (h v)

private lemma not_lpValid_singleton_empty {φ : SKFormula α} (v : α → KleeneThreeChain)
    (hφ : φ.eval v ≠ .bot) : ¬ lpValid {φ} ∅ := fun h ↦ by
  simp only [lpValid_iff, lpSatisfies_iff, Finset.mem_singleton, forall_eq,
    Finset.notMem_empty, false_and, exists_false] at h
  exact h v hφ

/-- Paracompleteness of $\mathsf{K}_3$: the excluded middle inference `∅ ⇒ p ∨ ¬p` is invalid in
$\mathsf{K}_3$. -/
theorem k3_paracomplete (p : α) : ¬ k3Valid ∅ {.or (.var p) (.neg (.var p))} :=
  not_k3Valid_empty_singleton (fun _ ↦ .mid) (by simp)

/-- Paraconsistency of $\mathsf{LP}$: the explosion inference `p ∧ ¬p ⇒ ∅` is invalid in
$\mathsf{LP}$. -/
theorem lp_paraconsistent (p : α) : ¬ lpValid {.and (.var p) (.neg (.var p))} ∅ :=
  not_lpValid_singleton_empty (fun _ ↦ .mid) (by simp)

/-- The excluded middle inference `∅ ⇒ p ∨ ¬p` is $\mathsf{ST}$-valid. -/
theorem stValid_excluded_middle (p : α) : stValid ∅ {.or (.var p) (.neg (.var p))} := by
  simp only [stValid_iff, stSatisfies_iff, Finset.notMem_empty, false_implies, implies_true,
    Finset.mem_singleton, exists_eq_left, forall_const, SKFormula.eval_or, SKFormula.eval_var,
    SKFormula.eval_neg]
  intro v; cases v p <;> decide

/-- The explosion inference `p ∧ ¬p ⇒ ∅` is $\mathsf{ST}$-valid. -/
theorem stValid_explosion (p : α) : stValid {.and (.var p) (.neg (.var p))} ∅ := by
  simp only [stValid_iff, stSatisfies_iff, Finset.mem_singleton, forall_eq,
    Finset.notMem_empty, false_and, exists_false, SKFormula.eval_and, SKFormula.eval_var,
    SKFormula.eval_neg, kleeneThreeChain_inf_eq_top_iff, kleeneThreeChain_inv_eq_top_iff]
  intro v ⟨h1, h2⟩; cases h1.symm.trans h2

/-- The inference `⊤ ⇒ λ` is $\mathsf{ST}$-valid. -/
theorem stValid_top_lambda : stValid ({.top} : Finset (SKFormula α)) {.lambda} := by
  simp only [stValid_iff, stSatisfies_iff, Finset.mem_singleton, forall_eq, exists_eq_left,
    SKFormula.eval_top, SKFormula.eval_lambda]
  intro _ _; decide

/-- The inference `λ ⇒ ⊥` is $\mathsf{ST}$-valid. -/
theorem stValid_lambda_bot : stValid ({.lambda} : Finset (SKFormula α)) {.bot} := by
  simp only [stValid_iff, stSatisfies_iff, Finset.mem_singleton, forall_eq, exists_eq_left,
    SKFormula.eval_lambda, SKFormula.eval_bot]
  intro _ h; exact absurd h (by decide)

/-- The inference `⊤ ⇒ ⊥` is not $\mathsf{ST}$-valid. -/
theorem not_stValid_top_bot : ¬ stValid ({.top} : Finset (SKFormula α)) {.bot} :=
  not_stValid_singleton (fun _ ↦ .bot) (by simp) (by simp)

/-- Failure of structural transitivity in $\mathsf{ST}$: `⊤ ⇒ λ` and `λ ⇒ ⊥` are $\mathsf{ST}$-valid
while `⊤ ⇒ ⊥` is not. -/
theorem st_not_transitive :
    stValid ({.top} : Finset (SKFormula α)) {.lambda} ∧
      stValid ({.lambda} : Finset (SKFormula α)) {.bot} ∧
      ¬ stValid ({.top} : Finset (SKFormula α)) {.bot} :=
  ⟨stValid_top_lambda, stValid_lambda_bot, not_stValid_top_bot⟩

/-- Failure of structural reflexivity in $\mathsf{TS}$: `p ⇒ p` is not $\mathsf{TS}$-valid. -/
theorem ts_not_reflexive (p : α) : ¬ tsValid {.var p} {.var p} :=
  not_tsValid_singleton (fun _ ↦ .mid) (by simp) (by simp)

private lemma not_tsValid_lambda_self :
    ¬ tsValid ({.lambda} : Finset (SKFormula α)) {.lambda} :=
  not_tsValid_singleton (fun _ ↦ .bot) (by simp) (by simp)

private lemma k3Valid_lambda_empty : k3Valid ({.lambda} : Finset (SKFormula α)) ∅ := by
  simp only [k3Valid_iff, k3Satisfies_iff, Finset.mem_singleton, forall_eq,
    Finset.notMem_empty, false_and, exists_false, SKFormula.eval_lambda]
  intro _ h; exact absurd h (by decide)

private lemma not_lpValid_lambda_empty : ¬ lpValid ({.lambda} : Finset (SKFormula α)) ∅ :=
  not_lpValid_singleton_empty (fun _ ↦ .bot) (by simp)

private lemma k3Valid_lambda_self : k3Valid ({.lambda} : Finset (SKFormula α)) {.lambda} :=
  k3Valid_self_of_nonempty ⟨.lambda, Finset.mem_singleton_self _⟩

private lemma lpValid_lambda_self : lpValid ({.lambda} : Finset (SKFormula α)) {.lambda} :=
  lpValid_self_of_nonempty ⟨.lambda, Finset.mem_singleton_self _⟩

private lemma lpValid_empty_lambda : lpValid ∅ ({.lambda} : Finset (SKFormula α)) := by
  simp only [lpValid_iff, lpSatisfies_iff, Finset.notMem_empty, false_implies, implies_true,
    Finset.mem_singleton, exists_eq_left, SKFormula.eval_lambda]
  intro _ _; decide

private lemma not_k3Valid_empty_lambda : ¬ k3Valid ∅ ({.lambda} : Finset (SKFormula α)) :=
  not_k3Valid_empty_singleton (fun _ ↦ .bot) (by simp)

/-- Proper inclusion $\mathbb{TS}^+ \subsetneq \mathbb{K}_3^+$. -/
theorem tsValidSet_ssubset_k3ValidSet : tsValidSet α ⊂ k3ValidSet α :=
  (ssubset_iff_subset_ne).mpr ⟨tsValidSet_subset_k3ValidSet, fun heq ↦
    not_tsValid_lambda_self
      ((mem_tsValidSet_iff _ _).mp (heq ▸ (mem_k3ValidSet_iff _ _).mpr k3Valid_lambda_self))⟩

/-- Proper inclusion $\mathbb{TS}^+ \subsetneq \mathbb{LP}^+$. -/
theorem tsValidSet_ssubset_lpValidSet : tsValidSet α ⊂ lpValidSet α :=
  (ssubset_iff_subset_ne).mpr ⟨tsValidSet_subset_lpValidSet, fun heq ↦
    not_tsValid_lambda_self
      ((mem_tsValidSet_iff _ _).mp (heq ▸ (mem_lpValidSet_iff _ _).mpr lpValid_lambda_self))⟩

/-- Proper inclusion $\mathbb{K}_3^+ \subsetneq \mathbb{ST}^+$. -/
theorem k3ValidSet_ssubset_stValidSet : k3ValidSet α ⊂ stValidSet α :=
  (ssubset_iff_subset_ne).mpr ⟨k3ValidSet_subset_stValidSet, fun heq ↦
    not_k3Valid_empty_lambda ((mem_k3ValidSet_iff _ _).mp
      (heq ▸ (mem_stValidSet_iff _ _).mpr (stValid_of_lpValid lpValid_empty_lambda)))⟩

/-- Proper inclusion $\mathbb{LP}^+ \subsetneq \mathbb{ST}^+$. -/
theorem lpValidSet_ssubset_stValidSet : lpValidSet α ⊂ stValidSet α :=
  (ssubset_iff_subset_ne).mpr ⟨lpValidSet_subset_stValidSet, fun heq ↦
    not_lpValid_lambda_empty ((mem_lpValidSet_iff _ _).mp
      (heq ▸ (mem_stValidSet_iff _ _).mpr (stValid_of_k3Valid k3Valid_lambda_empty)))⟩

/-- Incomparability of $\mathbb{K}_3^+$ and $\mathbb{LP}^+$: $\mathbb{K}_3^+ \not\subseteq
\mathbb{LP}^+$. -/
theorem k3ValidSet_not_subset_lpValidSet : ¬ k3ValidSet α ⊆ lpValidSet α := fun hsub ↦
  not_lpValid_lambda_empty ((mem_lpValidSet_iff _ _).mp
    (hsub ((mem_k3ValidSet_iff _ _).mpr k3Valid_lambda_empty)))

/-- Incomparability of $\mathbb{LP}^+$ and $\mathbb{K}_3^+$: $\mathbb{LP}^+ \not\subseteq
\mathbb{K}_3^+$. -/
theorem lpValidSet_not_subset_k3ValidSet : ¬ lpValidSet α ⊆ k3ValidSet α := fun hsub ↦
  not_k3Valid_empty_lambda ((mem_k3ValidSet_iff _ _).mp
    (hsub ((mem_lpValidSet_iff _ _).mpr lpValid_empty_lambda)))

end InclusionsAndBasicProperties

section IntersectionUnionAndComposition

variable {α : Type*}

/-- $\mathbb{TS}^+$ is not the intersection $\mathbb{K}_3^+ \cap \mathbb{LP}^+$. -/
theorem tsValidSet_ne_inter : tsValidSet α ≠ k3ValidSet α ∩ lpValidSet α := by
  intro heq
  have hmem : ({.lambda}, ({.lambda} : Finset (SKFormula α))) ∈ k3ValidSet α ∩ lpValidSet α :=
    ⟨(mem_k3ValidSet_iff _ _).mpr k3Valid_lambda_self,
     (mem_lpValidSet_iff _ _).mpr lpValid_lambda_self⟩
  exact not_tsValid_lambda_self ((mem_tsValidSet_iff _ _).mp (heq ▸ hmem))

/-- $\mathbb{TS}^+$ is not the union $\mathbb{K}_3^+ \cup \mathbb{LP}^+$. -/
theorem tsValidSet_ne_union : tsValidSet α ≠ k3ValidSet α ∪ lpValidSet α := by
  intro heq
  have hmem : ({.lambda}, ({.lambda} : Finset (SKFormula α))) ∈ k3ValidSet α ∪ lpValidSet α :=
    Or.inl ((mem_k3ValidSet_iff _ _).mpr k3Valid_lambda_self)
  exact not_tsValid_lambda_self ((mem_tsValidSet_iff _ _).mp (heq ▸ hmem))

/-- $\mathbb{ST}^+$ is not the intersection $\mathbb{K}_3^+ \cap \mathbb{LP}^+$. -/
theorem stValidSet_ne_inter : stValidSet α ≠ k3ValidSet α ∩ lpValidSet α := by
  intro heq
  have hmem : (∅, ({.lambda} : Finset (SKFormula α))) ∈ stValidSet α :=
    (mem_stValidSet_iff _ _).mpr (stValid_of_lpValid lpValid_empty_lambda)
  rw [heq, Set.mem_inter_iff, mem_k3ValidSet_iff] at hmem
  exact not_k3Valid_empty_lambda hmem.1

/-- Ripley's inference $p \lor (q \land \neg q) \Rightarrow p \land (q \lor \neg q)$ for distinct
variables $p \neq q$ is $\mathsf{ST}$-valid, invalid in both $\mathsf{K}_3$ and $\mathsf{LP}$, and
factors through $p$ via $\mathsf{K}_3$ and $\mathsf{LP}$. -/
theorem ripley_counterexample (p q : α) (hpq : p ≠ q) :
    stValid {.or (.var p) (.and (.var q) (.neg (.var q)))}
        {.and (.var p) (.or (.var q) (.neg (.var q)))} ∧
      ¬ k3Valid {.or (.var p) (.and (.var q) (.neg (.var q)))}
        {.and (.var p) (.or (.var q) (.neg (.var q)))} ∧
      ¬ lpValid {.or (.var p) (.and (.var q) (.neg (.var q)))}
        {.and (.var p) (.or (.var q) (.neg (.var q)))} ∧
      k3Valid {.or (.var p) (.and (.var q) (.neg (.var q)))} {.var p} ∧
      lpValid {.var p} {.and (.var p) (.or (.var q) (.neg (.var q)))} := by
  classical
  have hk3_var : k3Valid {.or (.var p) (.and (.var q) (.neg (.var q)))} {.var p} := by
    simp only [k3Valid_iff, k3Satisfies_iff, Finset.mem_singleton, forall_eq, exists_eq_left,
      SKFormula.eval_or, SKFormula.eval_and, SKFormula.eval_var, SKFormula.eval_neg,
      kleeneThreeChain_sup_eq_top_iff, kleeneThreeChain_inf_eq_top_iff,
      kleeneThreeChain_inv_eq_top_iff]
    rintro v (hp | ⟨hq1, hq2⟩)
    · exact hp
    · exact absurd (hq1.symm.trans hq2) (by decide)
  have hlp_var : lpValid {.var p} {.and (.var p) (.or (.var q) (.neg (.var q)))} := by
    simp only [lpValid_iff, lpSatisfies_iff, Finset.mem_singleton, forall_eq, exists_eq_left,
      SKFormula.eval_and, SKFormula.eval_or, SKFormula.eval_var, SKFormula.eval_neg,
      kleeneThreeChain_inf_ne_bot_iff, kleeneThreeChain_sup_ne_bot_iff, ne_eq,
      kleeneThreeChain_inv_eq_bot_iff]
    intro v hp; refine ⟨hp, ?_⟩; cases v q <;> decide
  have hst : stValid {.or (.var p) (.and (.var q) (.neg (.var q)))}
      {.and (.var p) (.or (.var q) (.neg (.var q)))} := by
    simp only [stValid_iff, stSatisfies_iff, Finset.mem_singleton, forall_eq, exists_eq_left]
    intro v htop
    have hvp : v p = .top := by
      have hk3s := (k3Satisfies_iff _ _ _).mp ((k3Valid_iff _ _).mp hk3_var v)
      simpa using hk3s (by simp [htop])
    have hlps := (lpSatisfies_iff _ _ _).mp ((lpValid_iff _ _).mp hlp_var v)
    simpa using hlps (by simp [hvp])
  let val : KleeneThreeChain → α → KleeneThreeChain := fun a r ↦ if r = p then a else .mid
  have hvp : ∀ a, val a p = a := fun a ↦ by simp only [val, ↓reduceIte]
  have hvq : ∀ a, val a q = .mid := fun a ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hpq
  have hnk3 : ¬ k3Valid {.or (.var p) (.and (.var q) (.neg (.var q)))}
      {.and (.var p) (.or (.var q) (.neg (.var q)))} :=
    not_k3Valid_singleton (val .top)
      (by simp only [SKFormula.eval_or, SKFormula.eval_and, SKFormula.eval_var, SKFormula.eval_neg,
        hvp, hvq, KleeneThreeChain.inv_mid]; decide)
      (by simp only [SKFormula.eval_and, SKFormula.eval_or, SKFormula.eval_var, SKFormula.eval_neg,
        hvp, hvq, KleeneThreeChain.inv_mid]; decide)
  have hnlp : ¬ lpValid {.or (.var p) (.and (.var q) (.neg (.var q)))}
      {.and (.var p) (.or (.var q) (.neg (.var q)))} :=
    not_lpValid_singleton (val .bot)
      (by simp only [SKFormula.eval_or, SKFormula.eval_and, SKFormula.eval_var, SKFormula.eval_neg,
        hvp, hvq, KleeneThreeChain.inv_mid]; decide)
      (by simp only [SKFormula.eval_and, SKFormula.eval_or, SKFormula.eval_var, SKFormula.eval_neg,
        hvp, hvq, KleeneThreeChain.inv_mid]; decide)
  exact ⟨hst, hnk3, hnlp, hk3_var, hlp_var⟩

/-- For any nonempty variable type `α`, $\mathbb{ST}^+$ is not the union
$\mathbb{K}_3^+ \cup \mathbb{LP}^+$. -/
theorem stValidSet_ne_union [Nonempty α] : stValidSet α ≠ k3ValidSet α ∪ lpValidSet α := by
  intro heq; obtain ⟨p⟩ := ‹Nonempty α›
  let φ : SKFormula α := .or (.var p) .lambda
  let ψ : SKFormula α := .and (.var p) .lambda
  have hst : (({φ} : Finset (SKFormula α)), {ψ}) ∈ stValidSet α := by
    simp only [mem_stValidSet_iff, stValid_iff, stSatisfies_iff, Finset.mem_singleton,
      forall_eq, exists_eq_left, φ, ψ, SKFormula.eval_or, SKFormula.eval_and, SKFormula.eval_var,
      SKFormula.eval_lambda, kleeneThreeChain_sup_eq_top_iff]
    rintro v (hp | hmid)
    · simp only [hp]; decide
    · exact absurd hmid (by decide)
  rw [heq] at hst
  rcases hst with hk3 | hlp
  · exact not_k3Valid_singleton (fun _ ↦ .top)
      (by simp only [φ, SKFormula.eval_or, SKFormula.eval_var, SKFormula.eval_lambda]; decide)
      (by simp only [ψ, SKFormula.eval_and, SKFormula.eval_var, SKFormula.eval_lambda]; decide)
      ((mem_k3ValidSet_iff _ _).mp hk3)
  · exact not_lpValid_singleton (fun _ ↦ .bot)
      (by simp only [φ, SKFormula.eval_or, SKFormula.eval_var, SKFormula.eval_lambda]; decide)
      (by simp only [ψ, SKFormula.eval_and, SKFormula.eval_var, SKFormula.eval_lambda]; decide)
      ((mem_lpValidSet_iff _ _).mp hlp)

/-- On an empty variable type, every $\mathsf{ST}$-valid inference lies in
$\mathbb{K}_3^+ \cup \mathbb{LP}^+$: `stValidSet Empty = k3ValidSet Empty ∪ lpValidSet Empty`. -/
theorem stValidSet_empty_eq_union :
    stValidSet Empty = k3ValidSet Empty ∪ lpValidSet Empty := by
  apply Set.Subset.antisymm
  · rintro ⟨Γ, Δ⟩ hst; rw [mem_stValidSet_iff, stValid_iff] at hst
    by_cases htop : ∀ γ ∈ Γ, γ.eval Empty.elim = .top
    · right; rw [mem_lpValidSet_iff, lpValid_iff]; intro v; rw [lpSatisfies_iff]; intro _
      have hv : v = Empty.elim := funext fun x ↦ Empty.elim x
      subst hv; exact (stSatisfies_iff Empty.elim Γ Δ).mp (hst Empty.elim) htop
    · left; rw [mem_k3ValidSet_iff, k3Valid_iff]; intro v; rw [k3Satisfies_iff]; intro hvt
      have hv : v = Empty.elim := funext fun x ↦ Empty.elim x
      subst hv; exact absurd hvt htop
  · exact Set.union_subset k3ValidSet_subset_stValidSet lpValidSet_subset_stValidSet

/-- The union $\mathbb{K}_3^+ \cup \mathbb{LP}^+$ is contained in the relational composition
$\mathbb{K}_3^+ \circ \mathbb{LP}^+$. -/
theorem k3_lp_subset_relComp :
    k3ValidSet α ∪ lpValidSet α ⊆ relComp (k3ValidSet α) (lpValidSet α) := by
  rintro ⟨Γ, Δ⟩ (hk3 | hlp)
  · rw [mem_k3ValidSet_iff] at hk3; rw [mem_relComp_iff]
    rcases Δ.eq_empty_or_nonempty with rfl | hΔ
    · refine ⟨{.bot}, ?_, ?_⟩
      · simp only [mem_k3ValidSet_iff, k3Valid_iff, k3Satisfies_iff]; intro v htop
        obtain ⟨δ, hδ, _⟩ := (k3Satisfies_iff _ _ _).mp ((k3Valid_iff _ _).mp hk3 v) htop
        simp at hδ
      · simp only [mem_lpValidSet_iff, lpValid_iff, lpSatisfies_iff, Finset.mem_singleton,
          forall_eq, SKFormula.eval_bot, ne_eq, not_true_eq_false, false_implies, implies_true]
    · exact ⟨Δ, (mem_k3ValidSet_iff _ _).mpr hk3,
        (mem_lpValidSet_iff _ _).mpr (lpValid_self_of_nonempty hΔ)⟩
  · rw [mem_lpValidSet_iff] at hlp; rw [mem_relComp_iff]
    rcases Γ.eq_empty_or_nonempty with rfl | hΓ
    · refine ⟨{.top}, ?_, ?_⟩
      · simp only [mem_k3ValidSet_iff, k3Valid_iff, k3Satisfies_iff, Finset.mem_singleton,
          exists_eq_left, SKFormula.eval_top, implies_true]
      · simp only [mem_lpValidSet_iff, lpValid_iff, lpSatisfies_iff]; intro v _
        exact (lpSatisfies_iff _ _ _).mp ((lpValid_iff _ _).mp hlp v) fun γ hγ ↦ by simp at hγ
    · exact ⟨Γ, (mem_k3ValidSet_iff _ _).mpr (k3Valid_self_of_nonempty hΓ),
        (mem_lpValidSet_iff _ _).mpr hlp⟩

private lemma top_bot_mem_relComp_k3_lp :
    (({.top} : Finset (SKFormula α)), ({.bot} : Finset (SKFormula α))) ∈
      relComp (k3ValidSet α) (lpValidSet α) := by
  classical
  rw [mem_relComp_iff]; refine ⟨{.top, .bot}, ?_, ?_⟩
  · simp only [mem_k3ValidSet_iff, k3Valid_iff, k3Satisfies_iff]
    exact fun _ _ ↦ ⟨.top, by simp⟩
  · simp only [mem_lpValidSet_iff, lpValid_iff, lpSatisfies_iff]
    intro v hnbot; have hbot := hnbot .bot (by simp); simp at hbot

/-- Strict inclusion $\mathbb{K}_3^+ \cup \mathbb{LP}^+ \subsetneq \mathbb{K}_3^+ \circ
\mathbb{LP}^+$. -/
theorem k3_lp_ssubset_relComp :
    k3ValidSet α ∪ lpValidSet α ⊂ relComp (k3ValidSet α) (lpValidSet α) := by
  refine (ssubset_iff_subset_ne).mpr ⟨k3_lp_subset_relComp, fun heq ↦ ?_⟩
  have hmem : (({.top} : Finset (SKFormula α)), ({.bot} : Finset (SKFormula α))) ∈
      k3ValidSet α ∪ lpValidSet α := heq ▸ top_bot_mem_relComp_k3_lp
  rcases hmem with hk3 | hlp
  · exact not_stValid_top_bot (stValid_of_k3Valid ((mem_k3ValidSet_iff _ _).mp hk3))
  · exact not_stValid_top_bot (stValid_of_lpValid ((mem_lpValidSet_iff _ _).mp hlp))

/-- Cobreros's counterexample: for any variable $p$, the inference
$p \lor \neg p \Rightarrow p \land \neg p$ belongs to $\mathbb{K}_3^+ \circ \mathbb{LP}^+$
(via $\{p, \neg p\}$) yet is not $\mathsf{ST}$-valid. -/
theorem cobreros_counterexample (p : α) :
    ({.or (.var p) (.neg (.var p))}, {.and (.var p) (.neg (.var p))}) ∈
        relComp (k3ValidSet α) (lpValidSet α) ∧
      ¬ stValid {.or (.var p) (.neg (.var p))} {.and (.var p) (.neg (.var p))} := by
  classical
  constructor
  · rw [mem_relComp_iff]; refine ⟨{.var p, .neg (.var p)}, ?_, ?_⟩
    · simp only [mem_k3ValidSet_iff, k3Valid_iff, k3Satisfies_iff, Finset.mem_singleton,
        forall_eq, SKFormula.eval_or, SKFormula.eval_var, SKFormula.eval_neg,
        kleeneThreeChain_sup_eq_top_iff, kleeneThreeChain_inv_eq_top_iff]
      rintro v (hp | hp)
      · exact ⟨.var p, by simp, by simp [hp]⟩
      · exact ⟨.neg (.var p), by simp, by simp [hp]⟩
    · simp only [mem_lpValidSet_iff, lpValid_iff, lpSatisfies_iff]
      intro v hnbot
      have hp1 := hnbot (.var p) (by simp); have hp2 := hnbot (.neg (.var p)) (by simp)
      simp only [SKFormula.eval_var, SKFormula.eval_neg, ne_eq,
        kleeneThreeChain_inv_eq_bot_iff] at hp1 hp2
      refine ⟨.and (.var p) (.neg (.var p)), Finset.mem_singleton_self _, ?_⟩
      simp only [SKFormula.eval_and, SKFormula.eval_var, SKFormula.eval_neg]
      cases hpv : v p <;> first | exact absurd hpv hp1 | decide | exact absurd hpv hp2
  · exact not_stValid_singleton (fun _ ↦ .top)
      (by simp only [SKFormula.eval_or, SKFormula.eval_var, SKFormula.eval_neg,
        KleeneThreeChain.inv_top]; decide)
      (by simp only [SKFormula.eval_and, SKFormula.eval_var, SKFormula.eval_neg,
        KleeneThreeChain.inv_top]; decide)

/-- $\mathbb{ST}^+$ differs from the unrestricted relational composition
$\mathbb{K}_3^+ \circ \mathbb{LP}^+$. -/
theorem stValidSet_ne_relComp : stValidSet α ≠ relComp (k3ValidSet α) (lpValidSet α) := by
  intro heq
  have hmem : (({.top} : Finset (SKFormula α)), ({.bot} : Finset (SKFormula α))) ∈
      stValidSet α := heq ▸ top_bot_mem_relComp_k3_lp
  exact not_stValid_top_bot ((mem_stValidSet_iff _ _).mp hmem)

end IntersectionUnionAndComposition

section ProductSumDuality

/-- De Morgan duality for relative product: $R \mid_V S = \overline{\overline{R} \dag_V
\overline{S}}$. -/
theorem relProd_eq_compl_relSum_compl {U : Type*} (V : Set U) (R S : Set (U × U)) :
    relProd V R S = (relSum V Rᶜ Sᶜ)ᶜ := by ext ⟨x, z⟩; simp [not_or]

/-- De Morgan duality for relative sum: $R \dag_V S = \overline{\overline{R} \mid_V
\overline{S}}$. -/
theorem relSum_eq_compl_relProd_compl {U : Type*} (V : Set U) (R S : Set (U × U)) :
    relSum V R S = (relProd V Rᶜ Sᶜ)ᶜ := by ext ⟨x, z⟩; simp [or_iff_not_imp_left]

end ProductSumDuality

end Papers.arxiv_2401_03436
