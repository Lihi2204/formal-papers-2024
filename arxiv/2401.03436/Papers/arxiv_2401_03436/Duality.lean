module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Quentin Blomet and Paul Égré, "ST and TS as Product and Sum", arXiv:2401.03436 (2024-01-07),
https://arxiv.org/abs/2401.03436. Original paper copyright (c) 2024 Quentin Blomet and Paul
Égré, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2401_03436.Defs
import Papers.arxiv_2401_03436.STProduct
import Papers.arxiv_2401_03436.TSSum

/-!
# Operational, Negation, and Structural Duality for Strong Kleene Logics

This module formalizes negation duality, revised operational duality, structural duality via
antivalidity, inverse laws for relative product and relative sum, and the comparison between
operational duality and negation duality in arbitrary bounded involution lattices.

## Main declarations

- **Negation duality**: `Papers.arxiv_2401_03436.IsNegationDual`,
  `Papers.arxiv_2401_03436.isNegationDual_k3_lp`, `Papers.arxiv_2401_03436.isNegationDual_lp_k3`,
  `Papers.arxiv_2401_03436.isNegationDual_st_st`, `Papers.arxiv_2401_03436.isNegationDual_ts_ts`,
  `Papers.arxiv_2401_03436.k3ValidSet_ne_negInferenceSet_lpValidSet`.
- **Operational duality and dual valuations**:
  `Papers.arxiv_2401_03436.relInv_dualInferenceSet`,
  `Papers.arxiv_2401_03436.eval_dualValuation_dual`,
  `Papers.arxiv_2401_03436.eval_eq_bot_iff_eval_dualValuation_dual_eq_top`,
  `Papers.arxiv_2401_03436.eval_eq_top_iff_eval_dualValuation_dual_eq_bot`,
  `Papers.arxiv_2401_03436.k3Valid_iff_lpValid_dual`,
  `Papers.arxiv_2401_03436.lpValid_iff_k3Valid_dual`,
  `Papers.arxiv_2401_03436.stValid_iff_stValid_dual`,
  `Papers.arxiv_2401_03436.tsValid_iff_tsValid_dual`,
  `Papers.arxiv_2401_03436.IsOperationallyDual`,
  `Papers.arxiv_2401_03436.isOperationallyDual_iff_eq_dualInferenceSet_relInv`,
  `Papers.arxiv_2401_03436.isOperationallyDual_valid_iff_validSet_eq`,
  `Papers.arxiv_2401_03436.k3ValidSet_eq_dual_relInv_lpValidSet`,
  `Papers.arxiv_2401_03436.lpValidSet_eq_dual_relInv_k3ValidSet`,
  `Papers.arxiv_2401_03436.stValidSet_eq_dual_relInv_stValidSet`,
  `Papers.arxiv_2401_03436.tsValidSet_eq_dual_relInv_tsValidSet`.
- **Structural duality and antivalidities**: `Papers.arxiv_2401_03436.lpAntivalid_var_and`,
  `Papers.arxiv_2401_03436.not_stAntivalid_var_and`, `Papers.arxiv_2401_03436.IsStructurallyDual`,
  `Papers.arxiv_2401_03436.valid_iff_antivalid_swap`,
  `Papers.arxiv_2401_03436.lpValid_iff_lpAntivalid_swap`,
  `Papers.arxiv_2401_03436.k3Valid_iff_k3Antivalid_swap`,
  `Papers.arxiv_2401_03436.stValid_iff_tsAntivalid_swap`,
  `Papers.arxiv_2401_03436.tsValid_iff_stAntivalid_swap`,
  `Papers.arxiv_2401_03436.antivalidSet_eq_relInv_validSet`,
  `Papers.arxiv_2401_03436.lpAntivalidSet_eq_relInv_lpValidSet`,
  `Papers.arxiv_2401_03436.k3AntivalidSet_eq_relInv_k3ValidSet`,
  `Papers.arxiv_2401_03436.tsAntivalidSet_eq_relInv_stValidSet`,
  `Papers.arxiv_2401_03436.stAntivalidSet_eq_relInv_tsValidSet`,
  `Papers.arxiv_2401_03436.k3ValidSet_eq_dual_lpAntivalidSet`,
  `Papers.arxiv_2401_03436.lpValidSet_eq_dual_k3AntivalidSet`,
  `Papers.arxiv_2401_03436.stValidSet_eq_dual_tsAntivalidSet`,
  `Papers.arxiv_2401_03436.tsValidSet_eq_dual_stAntivalidSet`,
  `Papers.arxiv_2401_03436.k3AntivalidSet_eq_dual_lpValidSet`,
  `Papers.arxiv_2401_03436.lpAntivalidSet_eq_dual_k3ValidSet`,
  `Papers.arxiv_2401_03436.stAntivalidSet_eq_dual_tsValidSet`,
  `Papers.arxiv_2401_03436.tsAntivalidSet_eq_dual_stValidSet`.
- **Inverse laws and product/sum characterizations of antivalidities and dual interdefinability**:
  `Papers.arxiv_2401_03436.relInv_relProd`, `Papers.arxiv_2401_03436.relInv_relSum`,
  `Papers.arxiv_2401_03436.stAntivalidSet_subset_relSum`,
  `Papers.arxiv_2401_03436.stAntivalidSet_eq_relSum`,
  `Papers.arxiv_2401_03436.stAntivalidSet_eq_relSum_iff_infinite`,
  `Papers.arxiv_2401_03436.tsAntivalidSet_eq_relProd`,
  `Papers.arxiv_2401_03436.stValidSet_eq_relProd_k3_dual_k3Antivalid`,
  `Papers.arxiv_2401_03436.stValidSet_eq_relProd_dual_lpAntivalid_lp`,
  `Papers.arxiv_2401_03436.tsValidSet_eq_relSum_dual_k3Antivalid_k3`,
  `Papers.arxiv_2401_03436.tsValidSet_eq_relSum_lp_dual_lpAntivalid`,
  `Papers.arxiv_2401_03436.stAntivalidSet_eq_relSum_k3Antivalid_dual_k3`,
  `Papers.arxiv_2401_03436.stAntivalidSet_eq_relSum_dual_lp_lpAntivalid`,
  `Papers.arxiv_2401_03436.tsAntivalidSet_eq_relProd_dual_k3_k3Antivalid`,
  `Papers.arxiv_2401_03436.tsAntivalidSet_eq_relProd_lpAntivalid_dual_lp`.
- **Algebraic comparison of operational and negation duality**:
  `Papers.arxiv_2401_03436.evalAlg_bind_neg_dual`,
  `Papers.arxiv_2401_03436.evalAlg_bind_neg_neg`,
  `Papers.arxiv_2401_03436.valid_dualFinset_iff_valid_negFinset`,
  `Papers.arxiv_2401_03436.valid_dualFinset_iff_valid_negFinset_of_isLambdaFree`,
  `Papers.arxiv_2401_03436.valid_eval_dualFinset_iff_valid_eval_negFinset`,
  `Papers.arxiv_2401_03436.isOperationallyDual_iff_isNegationDual_of_evalAlg`,
  `Papers.arxiv_2401_03436.exists_valid_dualFinset_not_valid_negFinset_of_inv_ne`,
  `Papers.arxiv_2401_03436.exists_bool_valid_dualFinset_not_valid_negFinset`.

## Source correspondence

All anchors refer to `STTS.tex` (arXiv:2401.03436):

- Section 7.1, Definition 7.1 and negation non-extensionality (ll. 781–793):
  `IsNegationDual`, `isNegationDual_k3_lp`, `isNegationDual_lp_k3`, `isNegationDual_st_st`,
  `isNegationDual_ts_ts`, `k3ValidSet_ne_negInferenceSet_lpValidSet`.
- Section 7.1, Lemma 7.1: `Papers.arxiv_2401_03436.SKFormula.dual_dual` in `Defs.lean`.
- Section 7.1, Lemma 7.2: `relInv_dualInferenceSet`.
- Section 7.1, Lemma 7.3 (ll. 865–867): `eval_dualValuation_dual`,
  `eval_eq_bot_iff_eval_dualValuation_dual_eq_top`,
  `eval_eq_top_iff_eval_dualValuation_dual_eq_bot`.
- Section 7.1, Propositions 7.4 and 7.5:
  `k3Valid_iff_lpValid_dual`, `lpValid_iff_k3Valid_dual`, `stValid_iff_stValid_dual`,
  `tsValid_iff_tsValid_dual`.
- Section 7.1, Definition 7.4 (l. 912), Lemma 7.6, and Theorem 7.7: `IsOperationallyDual`,
  `isOperationallyDual_iff_eq_dualInferenceSet_relInv`,
  `isOperationallyDual_valid_iff_validSet_eq`, `k3ValidSet_eq_dual_relInv_lpValidSet`,
  `lpValidSet_eq_dual_relInv_k3ValidSet`, `stValidSet_eq_dual_relInv_stValidSet`,
  `tsValidSet_eq_dual_relInv_tsValidSet`.
- Section 7.2, antivalidity example (l. 967) and structural duality (l. 973):
  `lpAntivalid_var_and`, `not_stAntivalid_var_and`, `IsStructurallyDual`, `eq_relInv_iff`,
  `isStructurallyDual_iff_eq_relInv`.
- Section 7.2, Proposition 7.8, Corollary 7.1, and Theorems 7.9–7.10: `valid_iff_antivalid_swap`,
  `lpValid_iff_lpAntivalid_swap`, `k3Valid_iff_k3Antivalid_swap`,
  `stValid_iff_tsAntivalid_swap`, `tsValid_iff_stAntivalid_swap`, `antivalidSet_eq_relInv_validSet`,
  `lpAntivalidSet_eq_relInv_lpValidSet`, `k3AntivalidSet_eq_relInv_k3ValidSet`,
  `tsAntivalidSet_eq_relInv_stValidSet`, `stAntivalidSet_eq_relInv_tsValidSet`,
  `k3ValidSet_eq_dual_lpAntivalidSet`, `lpValidSet_eq_dual_k3AntivalidSet`,
  `stValidSet_eq_dual_tsAntivalidSet`, `tsValidSet_eq_dual_stAntivalidSet`,
  `k3AntivalidSet_eq_dual_lpValidSet`, `lpAntivalidSet_eq_dual_k3ValidSet`,
  `stAntivalidSet_eq_dual_tsValidSet`, `tsAntivalidSet_eq_dual_stValidSet`.
- Section 7.3, Fact 7.1: `relInv_relProd`, `relInv_relSum`.
- Section 7.3, Theorems 7.11–7.13:
  `stAntivalidSet_subset_relSum`, `stAntivalidSet_eq_relSum`,
  `stAntivalidSet_eq_relSum_iff_infinite`, `tsAntivalidSet_eq_relProd`,
  `stValidSet_eq_relProd_k3_dual_k3Antivalid`, `stValidSet_eq_relProd_dual_lpAntivalid_lp`,
  `tsValidSet_eq_relSum_dual_k3Antivalid_k3`, `tsValidSet_eq_relSum_lp_dual_lpAntivalid`,
  `stAntivalidSet_eq_relSum_k3Antivalid_dual_k3`,
  `stAntivalidSet_eq_relSum_dual_lp_lpAntivalid`,
  `tsAntivalidSet_eq_relProd_dual_k3_k3Antivalid`,
  `tsAntivalidSet_eq_relProd_lpAntivalid_dual_lp`.
- Section 8.2, Fact 8.1 (ll. 1145–1157): `evalAlg_bind_neg_dual`, `evalAlg_bind_neg_neg`,
  `valid_dualFinset_iff_valid_negFinset`, `valid_dualFinset_iff_valid_negFinset_of_isLambdaFree`,
  `valid_eval_dualFinset_iff_valid_eval_negFinset`,
  `isOperationallyDual_iff_isNegationDual_of_evalAlg`.
-/

public section

namespace Papers.arxiv_2401_03436

section NegationDuality

variable {α : Type*} [DecidableEq α]

/-- A logic `valid₁` is negation dual to `valid₂` when `valid₁ Γ Δ` holds if and only if
`valid₂ (negFinset Δ) (negFinset Γ)` holds for all finite sets `Γ` and `Δ`. -/
def IsNegationDual (valid₁ valid₂ : Finset (SKFormula α) → Finset (SKFormula α) → Prop) : Prop :=
  ∀ Γ Δ, valid₁ Γ Δ ↔ valid₂ (negFinset Δ) (negFinset Γ)

lemma isNegationDual_def (valid₁ valid₂ : Finset (SKFormula α) → Finset (SKFormula α) → Prop) :
    IsNegationDual valid₁ valid₂ =
      (∀ Γ Δ, valid₁ Γ Δ ↔ valid₂ (negFinset Δ) (negFinset Γ)) := by rfl

@[simp, grind =]
lemma isNegationDual_iff (valid₁ valid₂ : Finset (SKFormula α) → Finset (SKFormula α) → Prop) :
    IsNegationDual valid₁ valid₂ ↔
      (∀ Γ Δ, valid₁ Γ Δ ↔ valid₂ (negFinset Δ) (negFinset Γ)) := Iff.rfl

private lemma valid_iff_valid_negFinset {D₁ D₂ E₁ E₂ : Set KleeneThreeChain}
    (h₁ : ∀ x : KleeneThreeChain, x ∉ D₂ ↔ KleeneThreeChain.inv x ∈ E₁)
    (h₂ : ∀ x : KleeneThreeChain, x ∉ D₁ ↔ KleeneThreeChain.inv x ∈ E₂)
    (Γ Δ : Finset (SKFormula α)) :
    valid SKFormula.eval D₁ D₂ Γ Δ ↔
      valid SKFormula.eval E₁ E₂ (negFinset Δ) (negFinset Γ) := by
  simp only [valid_iff, satisfies_iff]
  refine forall_congr' fun v ↦ ?_
  rw [← not_imp_not]
  push Not
  constructor
  · intro h hΔ
    have hΔ' : ∀ δ ∈ Δ, δ.eval v ∉ D₂ := fun δ hδ ↦
      (h₁ (δ.eval v)).mpr (by simpa [SKFormula.eval_neg] using hΔ (.neg δ) (by simp [hδ]))
    obtain ⟨γ, hγ, hγD₁⟩ := h hΔ'
    exact ⟨.neg γ, by simp [hγ], by simpa [SKFormula.eval_neg] using (h₂ (γ.eval v)).mp hγD₁⟩
  · intro h hΔ
    have hΔ' : ∀ δ' ∈ negFinset Δ, δ'.eval v ∈ E₁ := by
      intro δ' hδ'
      obtain ⟨δ, hδ, rfl⟩ := (mem_negFinset_iff).mp hδ'
      simpa [SKFormula.eval_neg] using (h₁ (δ.eval v)).mp (hΔ δ hδ)
    obtain ⟨γ', hγ', hγ'E₂⟩ := h hΔ'
    obtain ⟨γ, hγ, rfl⟩ := (mem_negFinset_iff).mp hγ'
    exact ⟨γ, hγ, (h₂ (γ.eval v)).mpr (by simpa [SKFormula.eval_neg] using hγ'E₂)⟩

/-- $\mathsf{K}_3$-validity of `Γ ⇒ Δ` is equivalent to $\mathsf{LP}$-validity of
`negFinset Δ ⇒ negFinset Γ`. -/
theorem k3Valid_iff_lpValid_neg (Γ Δ : Finset (SKFormula α)) :
    k3Valid Γ Δ ↔ lpValid (negFinset Δ) (negFinset Γ) := by
  rw [k3Valid_def, lpValid_def]
  exact valid_iff_valid_negFinset
    (fun x ↦ by simp [ne_eq]) (fun x ↦ by simp [ne_eq]) Γ Δ

/-- $\mathsf{LP}$-validity of `Γ ⇒ Δ` is equivalent to $\mathsf{K}_3$-validity of
`negFinset Δ ⇒ negFinset Γ`. -/
theorem lpValid_iff_k3Valid_neg (Γ Δ : Finset (SKFormula α)) :
    lpValid Γ Δ ↔ k3Valid (negFinset Δ) (negFinset Γ) := by
  rw [lpValid_def, k3Valid_def]
  exact valid_iff_valid_negFinset
    (fun x ↦ by simp) (fun x ↦ by simp) Γ Δ

/-- $\mathsf{ST}$-validity of `Γ ⇒ Δ` is equivalent to $\mathsf{ST}$-validity of
`negFinset Δ ⇒ negFinset Γ`. -/
theorem stValid_iff_stValid_neg (Γ Δ : Finset (SKFormula α)) :
    stValid Γ Δ ↔ stValid (negFinset Δ) (negFinset Γ) := by
  simp only [stValid_def]
  exact valid_iff_valid_negFinset
    (fun x ↦ by simp) (fun x ↦ by simp [ne_eq]) Γ Δ

/-- $\mathsf{TS}$-validity of `Γ ⇒ Δ` is equivalent to $\mathsf{TS}$-validity of
`negFinset Δ ⇒ negFinset Γ`. -/
theorem tsValid_iff_tsValid_neg (Γ Δ : Finset (SKFormula α)) :
    tsValid Γ Δ ↔ tsValid (negFinset Δ) (negFinset Γ) := by
  simp only [tsValid_def]
  exact valid_iff_valid_negFinset
    (fun x ↦ by simp [ne_eq]) (fun x ↦ by simp) Γ Δ

/-- $\mathsf{K}_3$ is negation dual to $\mathsf{LP}$. -/
theorem isNegationDual_k3_lp : IsNegationDual (@k3Valid α) (@lpValid α) :=
  k3Valid_iff_lpValid_neg

/-- $\mathsf{LP}$ is negation dual to $\mathsf{K}_3$. -/
theorem isNegationDual_lp_k3 : IsNegationDual (@lpValid α) (@k3Valid α) :=
  lpValid_iff_k3Valid_neg

/-- $\mathsf{ST}$ is negation self-dual. -/
theorem isNegationDual_st_st : IsNegationDual (@stValid α) (@stValid α) :=
  stValid_iff_stValid_neg

/-- $\mathsf{TS}$ is negation self-dual. -/
theorem isNegationDual_ts_ts : IsNegationDual (@tsValid α) (@tsValid α) :=
  tsValid_iff_tsValid_neg

private lemma notMem_negInferenceSet_of_not_neg {X : Set (Inference (SKFormula α))}
    {Γ Δ : Finset (SKFormula α)} {φ : SKFormula α} (hφ : φ ∈ Δ)
    (hnot : ∀ γ : SKFormula α, SKFormula.neg γ ≠ φ) :
    (Γ, Δ) ∉ negInferenceSet X := by
  intro hmem
  rw [mem_negInferenceSet_iff] at hmem
  obtain ⟨Γ', _, _, _, rfl⟩ := hmem
  obtain ⟨γ, _, hneg⟩ := (mem_negFinset_iff).mp hφ
  exact hnot γ hneg

/-- Negation duality does not yield extensional equality between $\mathbb{K}_3^+$ and
$n(\mathbb{LP}^+)$, since `(∅, {.top}) ∈ k3ValidSet α` does not have negated premises and
conclusions. -/
theorem k3ValidSet_ne_negInferenceSet_lpValidSet :
    k3ValidSet α ≠ negInferenceSet (lpValidSet α) := by
  intro heq
  have hk3 : (∅, ({.top} : Finset (SKFormula α))) ∈ k3ValidSet α := by
    simp only [mem_k3ValidSet_iff, k3Valid_iff, k3Satisfies_iff, Finset.notMem_empty,
      false_implies, implies_true, Finset.mem_singleton, exists_eq_left, SKFormula.eval_top]
  have hnot : (∅, ({.top} : Finset (SKFormula α))) ∉ negInferenceSet (lpValidSet α) :=
    notMem_negInferenceSet_of_not_neg (Finset.mem_singleton_self (.top : SKFormula α))
      (fun _ h ↦ by cases h)
  exact hnot (heq ▸ hk3)

end NegationDuality

section OperationalDuality

section DualValuations

variable {α : Type*}

/-- Relational inversion commutes with operational dualization on sets of inferences:
`relInv (dualInferenceSet X) = dualInferenceSet (relInv X)`. -/
@[simp, grind =]
theorem relInv_dualInferenceSet [DecidableEq α] (X : Set (Inference (SKFormula α))) :
    relInv (dualInferenceSet X) = dualInferenceSet (relInv X) := by
  ext ⟨Γ, Δ⟩
  simp only [mem_relInv_iff, mem_dualInferenceSet_iff]

/-- Exact dual-valuation identity: evaluating the operational dual `φ.dual` under `dualValuation v`
returns the Kleene involution of evaluating `φ` under `v`. -/
@[simp, grind =]
theorem eval_dualValuation_dual (v : α → KleeneThreeChain) (φ : SKFormula α) :
    φ.dual.eval (dualValuation v) = KleeneThreeChain.inv (φ.eval v) := by
  induction φ with
  | var _ | top | bot | lambda => simp
  | neg _ ih => simp [ih]
  | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- A formula `φ` evaluates to `.bot` under `v` if and only if `φ.dual` evaluates to `.top` under
`dualValuation v`. -/
theorem eval_eq_bot_iff_eval_dualValuation_dual_eq_top (v : α → KleeneThreeChain)
    (φ : SKFormula α) :
    φ.eval v = .bot ↔ φ.dual.eval (dualValuation v) = .top := by
  rw [eval_dualValuation_dual, kleeneThreeChain_inv_eq_top_iff]

/-- A formula `φ` evaluates to `.top` under `v` if and only if `φ.dual` evaluates to `.bot` under
`dualValuation v`. -/
theorem eval_eq_top_iff_eval_dualValuation_dual_eq_bot (v : α → KleeneThreeChain)
    (φ : SKFormula α) :
    φ.eval v = .top ↔ φ.dual.eval (dualValuation v) = .bot := by
  rw [eval_dualValuation_dual, kleeneThreeChain_inv_eq_bot_iff]

/-- A formula `φ` does not evaluate to `.top` under `v` if and only if `φ.dual` does not evaluate
to `.bot` under `dualValuation v`. -/
theorem eval_ne_top_iff_eval_dualValuation_dual_ne_bot (v : α → KleeneThreeChain)
    (φ : SKFormula α) :
    φ.eval v ≠ .top ↔ φ.dual.eval (dualValuation v) ≠ .bot :=
  not_congr (eval_eq_top_iff_eval_dualValuation_dual_eq_bot v φ)

/-- A formula `φ` does not evaluate to `.bot` under `v` if and only if `φ.dual` does not evaluate
to `.top` under `dualValuation v`. -/
theorem eval_ne_bot_iff_eval_dualValuation_dual_ne_top (v : α → KleeneThreeChain)
    (φ : SKFormula α) :
    φ.eval v ≠ .bot ↔ φ.dual.eval (dualValuation v) ≠ .top :=
  not_congr (eval_eq_bot_iff_eval_dualValuation_dual_eq_top v φ)

end DualValuations

variable {α : Type*} [DecidableEq α]

private lemma valid_iff_valid_dualFinset {D₁ D₂ E₁ E₂ : Set KleeneThreeChain}
    (h₁ : ∀ x : KleeneThreeChain, x ∉ D₂ ↔ KleeneThreeChain.inv x ∈ E₁)
    (h₂ : ∀ x : KleeneThreeChain, x ∉ D₁ ↔ KleeneThreeChain.inv x ∈ E₂)
    (Γ Δ : Finset (SKFormula α)) :
    valid SKFormula.eval D₁ D₂ Γ Δ ↔
      valid SKFormula.eval E₁ E₂ (dualFinset Δ) (dualFinset Γ) := by
  simp only [valid_iff, satisfies_iff]
  constructor
  · intro h v' hΔ
    let v : α → KleeneThreeChain := dualValuation v'
    have hv' : dualValuation v = v' := dualValuation_dualValuation v'
    have hΔ' : ∀ δ ∈ Δ, δ.eval v ∉ D₂ := by
      intro δ hδ
      refine (h₁ (δ.eval v)).mpr ?_
      rw [← eval_dualValuation_dual, hv']
      exact hΔ δ.dual (by simp [hδ])
    have hcont : ¬ (∀ γ ∈ Γ, γ.eval v ∈ D₁) := by
      intro hΓ
      obtain ⟨δ, hδ, hδD₂⟩ := h v hΓ
      exact hΔ' δ hδ hδD₂
    push Not at hcont
    obtain ⟨γ, hγ, hγD₁⟩ := hcont
    refine ⟨γ.dual, by simp [hγ], ?_⟩
    rw [← hv', eval_dualValuation_dual]
    exact (h₂ (γ.eval v)).mp hγD₁
  · intro h v hΓ
    by_contra hΔ
    push Not at hΔ
    have hΔ' : ∀ δ' ∈ dualFinset Δ, δ'.eval (dualValuation v) ∈ E₁ := by
      intro δ' hδ'
      rw [mem_dualFinset_iff] at hδ'
      have hev : δ'.eval (dualValuation v) = KleeneThreeChain.inv (δ'.dual.eval v) := by
        simpa using eval_dualValuation_dual v δ'.dual
      rw [hev]
      exact (h₁ (δ'.dual.eval v)).mp (hΔ δ'.dual hδ')
    obtain ⟨γ', hγ', hγ'E₂⟩ := h (dualValuation v) hΔ'
    rw [mem_dualFinset_iff] at hγ'
    have hev : γ'.eval (dualValuation v) = KleeneThreeChain.inv (γ'.dual.eval v) := by
      simpa using eval_dualValuation_dual v γ'.dual
    rw [hev] at hγ'E₂
    exact (h₂ (γ'.dual.eval v)).mpr hγ'E₂ (hΓ γ'.dual hγ')

/-- $\mathsf{K}_3$-validity of `Γ ⇒ Δ` is equivalent to $\mathsf{LP}$-validity of
`dualFinset Δ ⇒ dualFinset Γ`. -/
theorem k3Valid_iff_lpValid_dual (Γ Δ : Finset (SKFormula α)) :
    k3Valid Γ Δ ↔ lpValid (dualFinset Δ) (dualFinset Γ) := by
  rw [k3Valid_def, lpValid_def]
  exact valid_iff_valid_dualFinset
    (fun x ↦ by simp [ne_eq]) (fun x ↦ by simp [ne_eq]) Γ Δ

/-- $\mathsf{LP}$-validity of `Γ ⇒ Δ` is equivalent to $\mathsf{K}_3$-validity of
`dualFinset Δ ⇒ dualFinset Γ`. -/
theorem lpValid_iff_k3Valid_dual (Γ Δ : Finset (SKFormula α)) :
    lpValid Γ Δ ↔ k3Valid (dualFinset Δ) (dualFinset Γ) := by
  rw [lpValid_def, k3Valid_def]
  exact valid_iff_valid_dualFinset
    (fun x ↦ by simp) (fun x ↦ by simp) Γ Δ

/-- $\mathsf{ST}$-validity of `Γ ⇒ Δ` is equivalent to $\mathsf{ST}$-validity of
`dualFinset Δ ⇒ dualFinset Γ`. -/
theorem stValid_iff_stValid_dual (Γ Δ : Finset (SKFormula α)) :
    stValid Γ Δ ↔ stValid (dualFinset Δ) (dualFinset Γ) := by
  simp only [stValid_def]
  exact valid_iff_valid_dualFinset
    (fun x ↦ by simp) (fun x ↦ by simp [ne_eq]) Γ Δ

/-- $\mathsf{TS}$-validity of `Γ ⇒ Δ` is equivalent to $\mathsf{TS}$-validity of
`dualFinset Δ ⇒ dualFinset Γ`. -/
theorem tsValid_iff_tsValid_dual (Γ Δ : Finset (SKFormula α)) :
    tsValid Γ Δ ↔ tsValid (dualFinset Δ) (dualFinset Γ) := by
  simp only [tsValid_def]
  exact valid_iff_valid_dualFinset
    (fun x ↦ by simp [ne_eq]) (fun x ↦ by simp) Γ Δ

/-- A logic `valid₁` is operationally dual to `valid₂` when `valid₁ Γ Δ` holds if and only if
`valid₂ (dualFinset Δ) (dualFinset Γ)` holds for all finite sets `Γ` and `Δ`. -/
def IsOperationallyDual
    (valid₁ valid₂ : Finset (SKFormula α) → Finset (SKFormula α) → Prop) : Prop :=
  ∀ Γ Δ, valid₁ Γ Δ ↔ valid₂ (dualFinset Δ) (dualFinset Γ)

lemma isOperationallyDual_def
    (valid₁ valid₂ : Finset (SKFormula α) → Finset (SKFormula α) → Prop) :
    IsOperationallyDual valid₁ valid₂ =
      (∀ Γ Δ, valid₁ Γ Δ ↔ valid₂ (dualFinset Δ) (dualFinset Γ)) := by rfl

@[simp, grind =]
lemma isOperationallyDual_iff
    (valid₁ valid₂ : Finset (SKFormula α) → Finset (SKFormula α) → Prop) :
    IsOperationallyDual valid₁ valid₂ ↔
      (∀ Γ Δ, valid₁ Γ Δ ↔ valid₂ (dualFinset Δ) (dualFinset Γ)) := Iff.rfl

/-- $\mathsf{K}_3$ is operationally dual to $\mathsf{LP}$. -/
theorem isOperationallyDual_k3_lp : IsOperationallyDual (@k3Valid α) (@lpValid α) :=
  k3Valid_iff_lpValid_dual

/-- $\mathsf{LP}$ is operationally dual to $\mathsf{K}_3$. -/
theorem isOperationallyDual_lp_k3 : IsOperationallyDual (@lpValid α) (@k3Valid α) :=
  lpValid_iff_k3Valid_dual

/-- $\mathsf{ST}$ is operationally self-dual. -/
theorem isOperationallyDual_st_st : IsOperationallyDual (@stValid α) (@stValid α) :=
  stValid_iff_stValid_dual

/-- $\mathsf{TS}$ is operationally self-dual. -/
theorem isOperationallyDual_ts_ts : IsOperationallyDual (@tsValid α) (@tsValid α) :=
  tsValid_iff_tsValid_dual

/-- Set-level operational duality characterization: `X₁ = dualInferenceSet (relInv X₂)` if and
only if `(Γ, Δ) ∈ X₁ ↔ (dualFinset Δ, dualFinset Γ) ∈ X₂` for all `Γ` and `Δ`. -/
theorem eq_dualInferenceSet_relInv_iff (X₁ X₂ : Set (Inference (SKFormula α))) :
    X₁ = dualInferenceSet (relInv X₂) ↔
      ∀ Γ Δ, (Γ, Δ) ∈ X₁ ↔ (dualFinset Δ, dualFinset Γ) ∈ X₂ := by
  rw [Set.ext_iff]
  simp only [Prod.forall, mem_dualInferenceSet_iff, mem_relInv_iff]

/-- A logic `valid₁` is operationally dual to `valid₂` if and only if the inference set of
`valid₁` equals `dualInferenceSet (relInv ...)` applied to the inference set of `valid₂`. -/
theorem isOperationallyDual_iff_eq_dualInferenceSet_relInv
    (valid₁ valid₂ : Finset (SKFormula α) → Finset (SKFormula α) → Prop) :
    IsOperationallyDual valid₁ valid₂ ↔
      {p : Inference (SKFormula α) | valid₁ p.1 p.2} =
        dualInferenceSet (relInv {p : Inference (SKFormula α) | valid₂ p.1 p.2}) := by
  rw [isOperationallyDual_iff, eq_dualInferenceSet_relInv_iff]
  simp

/-- For consequence relations defined by `(eval₁, D₁, D₂)` and `(eval₂, E₁, E₂)`, operational
duality is equivalent to `validSet eval₁ D₁ D₂ = dualInferenceSet (relInv (validSet eval₂ E₁
E₂))`. -/
theorem isOperationallyDual_valid_iff_validSet_eq {Val₁ Val₂ β₁ β₂ : Type*}
    {eval₁ : (β₁ → Val₁) → SKFormula α → Val₁} {D₁ D₂ : Set Val₁}
    {eval₂ : (β₂ → Val₂) → SKFormula α → Val₂} {E₁ E₂ : Set Val₂} :
    IsOperationallyDual (valid eval₁ D₁ D₂) (valid eval₂ E₁ E₂) ↔
      validSet eval₁ D₁ D₂ = dualInferenceSet (relInv (validSet eval₂ E₁ E₂)) := by
  rw [isOperationallyDual_iff, eq_dualInferenceSet_relInv_iff]
  simp

/-- Extensional operational-duality identity $\mathbb{K}_3^+ = \sim(\mathbb{LP}^+)^{-1}$. -/
theorem k3ValidSet_eq_dual_relInv_lpValidSet :
    k3ValidSet α = dualInferenceSet (relInv (lpValidSet α)) := by
  rw [k3ValidSet_def, lpValidSet_def, ← isOperationallyDual_valid_iff_validSet_eq]
  simpa only [isOperationallyDual_iff, ← k3Valid_def, ← lpValid_def] using
    (isOperationallyDual_k3_lp (α := α))

/-- Extensional operational-duality identity $\mathbb{LP}^+ = \sim(\mathbb{K}_3^+)^{-1}$. -/
theorem lpValidSet_eq_dual_relInv_k3ValidSet :
    lpValidSet α = dualInferenceSet (relInv (k3ValidSet α)) := by
  rw [lpValidSet_def, k3ValidSet_def, ← isOperationallyDual_valid_iff_validSet_eq]
  simpa only [isOperationallyDual_iff, ← lpValid_def, ← k3Valid_def] using
    (isOperationallyDual_lp_k3 (α := α))

/-- Extensional operational-duality identity $\mathbb{ST}^+ = \sim(\mathbb{ST}^+)^{-1}$. -/
theorem stValidSet_eq_dual_relInv_stValidSet :
    stValidSet α = dualInferenceSet (relInv (stValidSet α)) := by
  rw [stValidSet_def, ← isOperationallyDual_valid_iff_validSet_eq]
  simpa only [isOperationallyDual_iff, ← stValid_def] using
    (isOperationallyDual_st_st (α := α))

/-- Extensional operational-duality identity $\mathbb{TS}^+ = \sim(\mathbb{TS}^+)^{-1}$. -/
theorem tsValidSet_eq_dual_relInv_tsValidSet :
    tsValidSet α = dualInferenceSet (relInv (tsValidSet α)) := by
  rw [tsValidSet_def, ← isOperationallyDual_valid_iff_validSet_eq]
  simpa only [isOperationallyDual_iff, ← tsValid_def] using
    (isOperationallyDual_ts_ts (α := α))

end OperationalDuality

section StructuralDuality

section GeneralStructuralDuality

variable {F : Type*}

/-- The inference `p ⇒ p ∧ q` is $\mathsf{LP}$-antivalid. -/
theorem lpAntivalid_var_and {α : Type*} (p q : α) :
    lpAntivalid {.var p} {.and (.var p) (.var q)} := by
  simp only [lpAntivalid_iff, lpAntisatisfies_iff, Finset.mem_singleton, forall_eq,
    exists_eq_left, SKFormula.eval_var, SKFormula.eval_and, kleeneThreeChain_inf_eq_bot_iff]
  intro v hp
  exact Or.inl hp

/-- The inference `p ⇒ p ∧ q` is not $\mathsf{ST}$-antivalid. -/
theorem not_stAntivalid_var_and {α : Type*} (p q : α) :
    ¬ stAntivalid {.var p} {.and (.var p) (.var q)} := by
  simp only [stAntivalid_iff, stAntisatisfies_iff, Finset.mem_singleton, forall_eq,
    exists_eq_left, SKFormula.eval_var, SKFormula.eval_and, kleeneThreeChain_inf_eq_bot_iff]
  intro h
  have hmid := h (fun _ ↦ .mid) (by decide)
  revert hmid
  decide

/-- A logic with validity `valid₁` is structurally dual to a logic with antivalidity `antivalid₂`
when `valid₁ Γ Δ ↔ antivalid₂ Δ Γ` for all finite sets `Γ` and `Δ`. -/
def IsStructurallyDual (valid₁ antivalid₂ : Finset F → Finset F → Prop) : Prop :=
  ∀ Γ Δ, valid₁ Γ Δ ↔ antivalid₂ Δ Γ

lemma isStructurallyDual_def (valid₁ antivalid₂ : Finset F → Finset F → Prop) :
    IsStructurallyDual valid₁ antivalid₂ = (∀ Γ Δ, valid₁ Γ Δ ↔ antivalid₂ Δ Γ) := by rfl

@[simp, grind =]
lemma isStructurallyDual_iff (valid₁ antivalid₂ : Finset F → Finset F → Prop) :
    IsStructurallyDual valid₁ antivalid₂ ↔ ∀ Γ Δ, valid₁ Γ Δ ↔ antivalid₂ Δ Γ := Iff.rfl

/-- General metalinguistic contraposition: for any evaluation map `eval` and designated sets
`D₁ D₂`, `valid eval D₁ D₂ Γ Δ ↔ antivalid eval D₂ D₁ Δ Γ`. -/
theorem valid_iff_antivalid_swap {Val β : Type*} (eval : (β → Val) → F → Val)
    (D₁ D₂ : Set Val) (Γ Δ : Finset F) :
    valid eval D₁ D₂ Γ Δ ↔ antivalid eval D₂ D₁ Δ Γ := by
  simp only [valid_iff, antivalid_iff, satisfies_iff, antisatisfies_iff]
  refine forall_congr' fun v ↦ ?_
  rw [← not_imp_not]
  push Not
  rfl

/-- Any mixed consequence logic `(eval, D₁, D₂)` is structurally dual to `(eval, D₂, D₁)`. -/
theorem isStructurallyDual_valid_antivalid {Val β : Type*} (eval : (β → Val) → F → Val)
    (D₁ D₂ : Set Val) :
    IsStructurallyDual (valid eval D₁ D₂) (antivalid eval D₂ D₁) :=
  valid_iff_antivalid_swap eval D₁ D₂

/-- For any consequence relation `(eval, D₁, D₂)`, the antivalidity set of `(D₂, D₁)` equals the
relational inverse of the validity set of `(D₁, D₂)`. -/
theorem antivalidSet_eq_relInv_validSet {Val β : Type*} (eval : (β → Val) → F → Val)
    (D₁ D₂ : Set Val) :
    antivalidSet eval D₂ D₁ = relInv (validSet eval D₁ D₂) := by
  ext ⟨Γ, Δ⟩
  simp only [mem_antivalidSet_iff, mem_relInv_iff, mem_validSet_iff]
  exact (valid_iff_antivalid_swap eval D₁ D₂ Δ Γ).symm

/-- Set-level structural duality characterization: `X₁ = relInv X₂` if and only if
`(Γ, Δ) ∈ X₁ ↔ (Δ, Γ) ∈ X₂` for all `Γ` and `Δ`. -/
theorem eq_relInv_iff (X₁ X₂ : Set (Inference F)) :
    X₁ = relInv X₂ ↔ ∀ Γ Δ, (Γ, Δ) ∈ X₁ ↔ (Δ, Γ) ∈ X₂ := by
  rw [Set.ext_iff]
  simp only [Prod.forall, mem_relInv_iff]

/-- A logic with validity `valid₁` is structurally dual to a logic with antivalidity `antivalid₂`
if and only if the inference set of `valid₁` equals `relInv` of the inference set of
`antivalid₂`. -/
theorem isStructurallyDual_iff_eq_relInv
    (valid₁ antivalid₂ : Finset F → Finset F → Prop) :
    IsStructurallyDual valid₁ antivalid₂ ↔
      {p : Inference F | valid₁ p.1 p.2} = relInv {p : Inference F | antivalid₂ p.1 p.2} := by
  rw [isStructurallyDual_iff, eq_relInv_iff]
  simp

end GeneralStructuralDuality

variable {α : Type*}

/-- $\mathsf{LP}$-validity of `Γ ⇒ Δ` is equivalent to $\mathsf{LP}$-antivalidity of `Δ ⇒ Γ`. -/
theorem lpValid_iff_lpAntivalid_swap (Γ Δ : Finset (SKFormula α)) :
    lpValid Γ Δ ↔ lpAntivalid Δ Γ := by
  rw [lpValid_def, lpAntivalid_def]
  exact valid_iff_antivalid_swap SKFormula.eval tolerantSet tolerantSet Γ Δ

/-- $\mathsf{K}_3$-validity of `Γ ⇒ Δ` is equivalent to $\mathsf{K}_3$-antivalidity of `Δ ⇒ Γ`. -/
theorem k3Valid_iff_k3Antivalid_swap (Γ Δ : Finset (SKFormula α)) :
    k3Valid Γ Δ ↔ k3Antivalid Δ Γ := by
  rw [k3Valid_def, k3Antivalid_def]
  exact valid_iff_antivalid_swap SKFormula.eval strictSet strictSet Γ Δ

/-- $\mathsf{ST}$-validity of `Γ ⇒ Δ` is equivalent to $\mathsf{TS}$-antivalidity of `Δ ⇒ Γ`. -/
theorem stValid_iff_tsAntivalid_swap (Γ Δ : Finset (SKFormula α)) :
    stValid Γ Δ ↔ tsAntivalid Δ Γ := by
  rw [stValid_def, tsAntivalid_def]
  exact valid_iff_antivalid_swap SKFormula.eval strictSet tolerantSet Γ Δ

/-- $\mathsf{TS}$-validity of `Γ ⇒ Δ` is equivalent to $\mathsf{ST}$-antivalidity of `Δ ⇒ Γ`. -/
theorem tsValid_iff_stAntivalid_swap (Γ Δ : Finset (SKFormula α)) :
    tsValid Γ Δ ↔ stAntivalid Δ Γ := by
  rw [tsValid_def, stAntivalid_def]
  exact valid_iff_antivalid_swap SKFormula.eval tolerantSet strictSet Γ Δ

/-- $\mathsf{LP}$ is structurally self-dual. -/
theorem isStructurallyDual_lp_lp : IsStructurallyDual (@lpValid α) (@lpAntivalid α) :=
  lpValid_iff_lpAntivalid_swap

/-- $\mathsf{K}_3$ is structurally self-dual. -/
theorem isStructurallyDual_k3_k3 : IsStructurallyDual (@k3Valid α) (@k3Antivalid α) :=
  k3Valid_iff_k3Antivalid_swap

/-- $\mathsf{ST}$ is structurally dual to $\mathsf{TS}$. -/
theorem isStructurallyDual_st_ts : IsStructurallyDual (@stValid α) (@tsAntivalid α) :=
  stValid_iff_tsAntivalid_swap

/-- $\mathsf{TS}$ is structurally dual to $\mathsf{ST}$. -/
theorem isStructurallyDual_ts_st : IsStructurallyDual (@tsValid α) (@stAntivalid α) :=
  tsValid_iff_stAntivalid_swap

/-- Structural-duality inverse identity $\mathbb{LP}^- = (\mathbb{LP}^+)^{-1}$. -/
theorem lpAntivalidSet_eq_relInv_lpValidSet :
    lpAntivalidSet α = relInv (lpValidSet α) := by
  rw [lpAntivalidSet_def, lpValidSet_def]
  exact antivalidSet_eq_relInv_validSet SKFormula.eval tolerantSet tolerantSet

/-- Structural-duality inverse identity $\mathbb{K}_3^- = (\mathbb{K}_3^+)^{-1}$. -/
theorem k3AntivalidSet_eq_relInv_k3ValidSet :
    k3AntivalidSet α = relInv (k3ValidSet α) := by
  rw [k3AntivalidSet_def, k3ValidSet_def]
  exact antivalidSet_eq_relInv_validSet SKFormula.eval strictSet strictSet

/-- Structural-duality inverse identity $\mathbb{TS}^- = (\mathbb{ST}^+)^{-1}$. -/
theorem tsAntivalidSet_eq_relInv_stValidSet :
    tsAntivalidSet α = relInv (stValidSet α) := by
  rw [tsAntivalidSet_def, stValidSet_def]
  exact antivalidSet_eq_relInv_validSet SKFormula.eval strictSet tolerantSet

/-- Structural-duality inverse identity $\mathbb{ST}^- = (\mathbb{TS}^+)^{-1}$. -/
theorem stAntivalidSet_eq_relInv_tsValidSet :
    stAntivalidSet α = relInv (tsValidSet α) := by
  rw [stAntivalidSet_def, tsValidSet_def]
  exact antivalidSet_eq_relInv_validSet SKFormula.eval tolerantSet strictSet

section CombinedExtensional

variable [DecidableEq α]

/-- Combined duality identity $\mathbb{K}_3^+ = \sim \mathbb{LP}^-$. -/
theorem k3ValidSet_eq_dual_lpAntivalidSet :
    k3ValidSet α = dualInferenceSet (lpAntivalidSet α) := by
  rw [k3ValidSet_eq_dual_relInv_lpValidSet, lpAntivalidSet_eq_relInv_lpValidSet]

/-- Combined duality identity $\mathbb{LP}^+ = \sim \mathbb{K}_3^-$. -/
theorem lpValidSet_eq_dual_k3AntivalidSet :
    lpValidSet α = dualInferenceSet (k3AntivalidSet α) := by
  rw [lpValidSet_eq_dual_relInv_k3ValidSet, k3AntivalidSet_eq_relInv_k3ValidSet]

/-- Combined duality identity $\mathbb{ST}^+ = \sim \mathbb{TS}^-$. -/
theorem stValidSet_eq_dual_tsAntivalidSet :
    stValidSet α = dualInferenceSet (tsAntivalidSet α) := by
  rw [stValidSet_eq_dual_relInv_stValidSet, tsAntivalidSet_eq_relInv_stValidSet]

/-- Combined duality identity $\mathbb{TS}^+ = \sim \mathbb{ST}^-$. -/
theorem tsValidSet_eq_dual_stAntivalidSet :
    tsValidSet α = dualInferenceSet (stAntivalidSet α) := by
  rw [tsValidSet_eq_dual_relInv_tsValidSet, stAntivalidSet_eq_relInv_tsValidSet]

/-- Dual combined identity $\mathbb{K}_3^- = \sim \mathbb{LP}^+$. -/
theorem k3AntivalidSet_eq_dual_lpValidSet :
    k3AntivalidSet α = dualInferenceSet (lpValidSet α) := by
  rw [k3AntivalidSet_eq_relInv_k3ValidSet, k3ValidSet_eq_dual_lpAntivalidSet,
    lpAntivalidSet_eq_relInv_lpValidSet, relInv_dualInferenceSet, relInv_relInv]

/-- Dual combined identity $\mathbb{LP}^- = \sim \mathbb{K}_3^+$. -/
theorem lpAntivalidSet_eq_dual_k3ValidSet :
    lpAntivalidSet α = dualInferenceSet (k3ValidSet α) := by
  rw [lpAntivalidSet_eq_relInv_lpValidSet, lpValidSet_eq_dual_k3AntivalidSet,
    k3AntivalidSet_eq_relInv_k3ValidSet, relInv_dualInferenceSet, relInv_relInv]

/-- Dual combined identity $\mathbb{ST}^- = \sim \mathbb{TS}^+$. -/
theorem stAntivalidSet_eq_dual_tsValidSet :
    stAntivalidSet α = dualInferenceSet (tsValidSet α) := by
  calc
    stAntivalidSet α = relInv (tsValidSet α) := stAntivalidSet_eq_relInv_tsValidSet
    _ = relInv (dualInferenceSet (stAntivalidSet α)) := by rw [tsValidSet_eq_dual_stAntivalidSet]
    _ = relInv (dualInferenceSet (relInv (tsValidSet α))) := by
      rw [stAntivalidSet_eq_relInv_tsValidSet]
    _ = dualInferenceSet (tsValidSet α) := by rw [relInv_dualInferenceSet, relInv_relInv]

/-- Dual combined identity $\mathbb{TS}^- = \sim \mathbb{ST}^+$. -/
theorem tsAntivalidSet_eq_dual_stValidSet :
    tsAntivalidSet α = dualInferenceSet (stValidSet α) := by
  calc
    tsAntivalidSet α = relInv (stValidSet α) := tsAntivalidSet_eq_relInv_stValidSet
    _ = relInv (dualInferenceSet (tsAntivalidSet α)) := by rw [stValidSet_eq_dual_tsAntivalidSet]
    _ = relInv (dualInferenceSet (relInv (stValidSet α))) := by
      rw [tsAntivalidSet_eq_relInv_stValidSet]
    _ = dualInferenceSet (stValidSet α) := by rw [relInv_dualInferenceSet, relInv_relInv]

end CombinedExtensional

end StructuralDuality

section InverseProductAndSum

/-- Relational inversion reverses the order of operands in a relative product:
`(R |_V S)⁻¹ = S⁻¹ |_V R⁻¹`. -/
@[simp, grind =]
theorem relInv_relProd {U : Type*} (V : Set U) (R S : Set (U × U)) :
    relInv (relProd V R S) = relProd V (relInv S) (relInv R) := by
  ext ⟨x, z⟩
  simp [and_comm]

/-- Relational inversion reverses the order of operands in a relative sum:
`(R †_V S)⁻¹ = S⁻¹ †_V R⁻¹`. -/
@[simp, grind =]
theorem relInv_relSum {U : Type*} (V : Set U) (R S : Set (U × U)) :
    relInv (relSum V R S) = relSum V (relInv S) (relInv R) := by
  ext ⟨x, z⟩
  simp [or_comm]

end InverseProductAndSum

section AntivalidityProductAndSum

variable {α : Type*}

/-- For every variable type `α`, every $\mathsf{ST}$-antivalid inference belongs to the relative
sum $\mathbb{K}_3^- \dag_V \mathbb{LP}^-$ over singleton formula sets. -/
theorem stAntivalidSet_subset_relSum :
    stAntivalidSet α ⊆
      relSum (singletonInferences (SKFormula α)) (k3AntivalidSet α) (lpAntivalidSet α) := by
  intro ⟨Γ, Δ⟩ hmem
  rw [stAntivalidSet_eq_relInv_tsValidSet, mem_relInv_iff] at hmem
  have hrel := tsValidSet_subset_relSum hmem
  have hinv : (Γ, Δ) ∈ relInv
      (relSum (singletonInferences (SKFormula α)) (lpValidSet α) (k3ValidSet α)) := by
    rwa [mem_relInv_iff]
  rwa [relInv_relSum, ← k3AntivalidSet_eq_relInv_k3ValidSet,
    ← lpAntivalidSet_eq_relInv_lpValidSet] at hinv

/-- Over an infinite supply of propositional variables, $\mathbb{ST}^-$ equals the relative sum
$\mathbb{K}_3^- \dag_V \mathbb{LP}^-$ over singleton formula sets. -/
theorem stAntivalidSet_eq_relSum [Infinite α] :
    stAntivalidSet α =
      relSum (singletonInferences (SKFormula α)) (k3AntivalidSet α) (lpAntivalidSet α) := by
  calc
    stAntivalidSet α = relInv (tsValidSet α) := stAntivalidSet_eq_relInv_tsValidSet
    _ = relInv (relSum (singletonInferences (SKFormula α)) (lpValidSet α) (k3ValidSet α)) := by
      rw [tsValidSet_eq_relSum]
    _ = relSum (singletonInferences (SKFormula α)) (k3AntivalidSet α) (lpAntivalidSet α) := by
      rw [relInv_relSum, k3AntivalidSet_eq_relInv_k3ValidSet, lpAntivalidSet_eq_relInv_lpValidSet]

/-- The antivalidity identity $\mathbb{ST}^- = \mathbb{K}_3^- \dag_V \mathbb{LP}^-$ holds if
and only if `α` is infinite. -/
theorem stAntivalidSet_eq_relSum_iff_infinite (α : Type*) :
    stAntivalidSet α =
        relSum (singletonInferences (SKFormula α)) (k3AntivalidSet α) (lpAntivalidSet α) ↔
      Infinite α := by
  rw [← tsValidSet_eq_relSum_iff_infinite α]
  have hrel :
      relSum (singletonInferences (SKFormula α)) (k3AntivalidSet α) (lpAntivalidSet α) =
        relInv (relSum (singletonInferences (SKFormula α)) (lpValidSet α) (k3ValidSet α)) := by
    rw [relInv_relSum, k3AntivalidSet_eq_relInv_k3ValidSet, lpAntivalidSet_eq_relInv_lpValidSet]
  rw [stAntivalidSet_eq_relInv_tsValidSet, hrel]
  constructor
  · intro heq
    have hinv := congrArg relInv heq
    simpa [relInv_relInv] using hinv
  · intro heq
    rw [heq]

/-- For every variable type `α`, $\mathbb{TS}^-$ equals the relative product
$\mathbb{LP}^- \mid_V \mathbb{K}_3^-$ over singleton formula sets. -/
theorem tsAntivalidSet_eq_relProd :
    tsAntivalidSet α =
      relProd (singletonInferences (SKFormula α)) (lpAntivalidSet α) (k3AntivalidSet α) := by
  calc
    tsAntivalidSet α = relInv (stValidSet α) := tsAntivalidSet_eq_relInv_stValidSet
    _ = relInv (relProd (singletonInferences (SKFormula α)) (k3ValidSet α) (lpValidSet α)) := by
      rw [stValidSet_eq_relProd]
    _ = relProd (singletonInferences (SKFormula α)) (lpAntivalidSet α) (k3AntivalidSet α) := by
      rw [relInv_relProd, lpAntivalidSet_eq_relInv_lpValidSet, k3AntivalidSet_eq_relInv_k3ValidSet]

section Interdefinability

variable [DecidableEq α]

/-- Extensional characterization of $\mathbb{ST}^+$ solely from $\mathbb{K}_3$:
$\mathbb{ST}^+ = \mathbb{K}_3^+ \mid_V \sim \mathbb{K}_3^-$. -/
theorem stValidSet_eq_relProd_k3_dual_k3Antivalid :
    stValidSet α =
      relProd (singletonInferences (SKFormula α))
        (k3ValidSet α) (dualInferenceSet (k3AntivalidSet α)) := by
  rw [stValidSet_eq_relProd, lpValidSet_eq_dual_k3AntivalidSet]

/-- Extensional characterization of $\mathbb{ST}^+$ solely from $\mathbb{LP}$:
$\mathbb{ST}^+ = \sim \mathbb{LP}^- \mid_V \mathbb{LP}^+$. -/
theorem stValidSet_eq_relProd_dual_lpAntivalid_lp :
    stValidSet α =
      relProd (singletonInferences (SKFormula α))
        (dualInferenceSet (lpAntivalidSet α)) (lpValidSet α) := by
  rw [stValidSet_eq_relProd, k3ValidSet_eq_dual_lpAntivalidSet]

/-- Over an infinite supply of propositional variables, extensional characterization of
$\mathbb{TS}^+$ solely from $\mathbb{K}_3$:
$\mathbb{TS}^+ = \sim \mathbb{K}_3^- \dag_V \mathbb{K}_3^+$. -/
theorem tsValidSet_eq_relSum_dual_k3Antivalid_k3 [Infinite α] :
    tsValidSet α =
      relSum (singletonInferences (SKFormula α))
        (dualInferenceSet (k3AntivalidSet α)) (k3ValidSet α) := by
  rw [tsValidSet_eq_relSum, lpValidSet_eq_dual_k3AntivalidSet]

/-- Over an infinite supply of propositional variables, extensional characterization of
$\mathbb{TS}^+$ solely from $\mathbb{LP}$:
$\mathbb{TS}^+ = \mathbb{LP}^+ \dag_V \sim \mathbb{LP}^-$. -/
theorem tsValidSet_eq_relSum_lp_dual_lpAntivalid [Infinite α] :
    tsValidSet α =
      relSum (singletonInferences (SKFormula α))
        (lpValidSet α) (dualInferenceSet (lpAntivalidSet α)) := by
  rw [tsValidSet_eq_relSum, k3ValidSet_eq_dual_lpAntivalidSet]

/-- Over an infinite supply of propositional variables, extensional characterization of
$\mathbb{ST}^-$ solely from $\mathbb{K}_3$:
$\mathbb{ST}^- = \mathbb{K}_3^- \dag_V \sim \mathbb{K}_3^+$. -/
theorem stAntivalidSet_eq_relSum_k3Antivalid_dual_k3 [Infinite α] :
    stAntivalidSet α =
      relSum (singletonInferences (SKFormula α))
        (k3AntivalidSet α) (dualInferenceSet (k3ValidSet α)) := by
  rw [stAntivalidSet_eq_relSum, lpAntivalidSet_eq_dual_k3ValidSet]

/-- Over an infinite supply of propositional variables, extensional characterization of
$\mathbb{ST}^-$ solely from $\mathbb{LP}$:
$\mathbb{ST}^- = \sim \mathbb{LP}^+ \dag_V \mathbb{LP}^-$. -/
theorem stAntivalidSet_eq_relSum_dual_lp_lpAntivalid [Infinite α] :
    stAntivalidSet α =
      relSum (singletonInferences (SKFormula α))
        (dualInferenceSet (lpValidSet α)) (lpAntivalidSet α) := by
  rw [stAntivalidSet_eq_relSum, k3AntivalidSet_eq_dual_lpValidSet]

/-- Extensional characterization of $\mathbb{TS}^-$ solely from $\mathbb{K}_3$:
$\mathbb{TS}^- = \sim \mathbb{K}_3^+ \mid_V \mathbb{K}_3^-$. -/
theorem tsAntivalidSet_eq_relProd_dual_k3_k3Antivalid :
    tsAntivalidSet α =
      relProd (singletonInferences (SKFormula α))
        (dualInferenceSet (k3ValidSet α)) (k3AntivalidSet α) := by
  rw [tsAntivalidSet_eq_relProd, lpAntivalidSet_eq_dual_k3ValidSet]

/-- Extensional characterization of $\mathbb{TS}^-$ solely from $\mathbb{LP}$:
$\mathbb{TS}^- = \mathbb{LP}^- \mid_V \sim \mathbb{LP}^+$. -/
theorem tsAntivalidSet_eq_relProd_lpAntivalid_dual_lp :
    tsAntivalidSet α =
      relProd (singletonInferences (SKFormula α))
        (lpAntivalidSet α) (dualInferenceSet (lpValidSet α)) := by
  rw [tsAntivalidSet_eq_relProd, k3AntivalidSet_eq_dual_lpValidSet]

end Interdefinability

end AntivalidityProductAndSum

section OperationalAndNegationComparison

section Substitutions

variable {L α : Type*} [BoundedInvolutionLattice L]

/-- In any `BoundedInvolutionLattice`, substituting every propositional variable by its negation
in `φ.dual` yields the same algebraic truth value as `SKFormula.neg φ`, provided `φ` is
$\lambda$-free. -/
theorem evalAlg_bind_neg_dual_of_isLambdaFree (lamVal : L) (v : α → L) {φ : SKFormula α}
    (hφ : φ.IsLambdaFree) :
    (φ.dual.bind (fun p ↦ .neg (.var p))).evalAlg lamVal v =
      (SKFormula.neg φ).evalAlg lamVal v := by
  induction φ with
  | var _ => simp
  | top => simp
  | bot => simp
  | lambda => simp at hφ
  | neg _ ih =>
    simp only [SKFormula.isLambdaFree_neg] at hφ
    simp [ih hφ]
  | or _ _ ih₁ ih₂ =>
    simp only [SKFormula.isLambdaFree_or] at hφ
    simp [ih₁ hφ.1, ih₂ hφ.2]
  | and _ _ ih₁ ih₂ =>
    simp only [SKFormula.isLambdaFree_and] at hφ
    simp [ih₁ hφ.1, ih₂ hφ.2]

/-- In any `BoundedInvolutionLattice`, substituting every propositional variable by its negation
in `SKFormula.neg φ` yields the same algebraic truth value as `φ.dual`, provided `φ` is
$\lambda$-free. -/
theorem evalAlg_bind_neg_neg_of_isLambdaFree (lamVal : L) (v : α → L) {φ : SKFormula α}
    (hφ : φ.IsLambdaFree) :
    ((SKFormula.neg φ).bind (fun p ↦ .neg (.var p))).evalAlg lamVal v =
      φ.dual.evalAlg lamVal v := by
  induction φ with
  | var _ => simp
  | top => simp
  | bot => simp
  | lambda => simp at hφ
  | neg _ ih =>
    simp only [SKFormula.isLambdaFree_neg] at hφ
    simpa using congrArg InvolutionLattice.inv (ih hφ)
  | or _ _ ih₁ ih₂ =>
    simp only [SKFormula.isLambdaFree_or] at hφ
    simpa [SKFormula.evalAlg_bind] using congrArg₂ (· ⊓ ·) (ih₁ hφ.1) (ih₂ hφ.2)
  | and _ _ ih₁ ih₂ =>
    simp only [SKFormula.isLambdaFree_and] at hφ
    simpa [SKFormula.evalAlg_bind] using congrArg₂ (· ⊔ ·) (ih₁ hφ.1) (ih₂ hφ.2)

/-- In any `BoundedInvolutionLattice` where the truth value `lamVal` of $\lambda$ is fixed by
the involution (`InvolutionLattice.inv lamVal = lamVal`), substituting every variable by its
negation in `φ.dual` evaluates identically to `SKFormula.neg φ`. -/
theorem evalAlg_bind_neg_dual (lamVal : L) (hlam : InvolutionLattice.inv lamVal = lamVal)
    (v : α → L) (φ : SKFormula α) :
    (φ.dual.bind (fun p ↦ .neg (.var p))).evalAlg lamVal v =
      (SKFormula.neg φ).evalAlg lamVal v := by
  induction φ with
  | var _ | top | bot => simp
  | lambda => simp [hlam]
  | neg _ ih => simp [ih]
  | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- In any `BoundedInvolutionLattice` where the truth value `lamVal` of $\lambda$ is fixed by
the involution (`InvolutionLattice.inv lamVal = lamVal`), substituting every variable by its
negation in `SKFormula.neg φ` evaluates identically to `φ.dual`. -/
theorem evalAlg_bind_neg_neg (lamVal : L) (hlam : InvolutionLattice.inv lamVal = lamVal)
    (v : α → L) (φ : SKFormula α) :
    ((SKFormula.neg φ).bind (fun p ↦ .neg (.var p))).evalAlg lamVal v =
      φ.dual.evalAlg lamVal v := by
  induction φ with
  | var _ | top | bot => simp
  | lambda => simp [hlam]
  | neg _ ih => simpa using congrArg InvolutionLattice.inv ih
  | or _ _ ih₁ ih₂ => simpa [SKFormula.evalAlg_bind] using congrArg₂ (· ⊓ ·) ih₁ ih₂
  | and _ _ ih₁ ih₂ => simpa [SKFormula.evalAlg_bind] using congrArg₂ (· ⊔ ·) ih₁ ih₂

end Substitutions

section ValidityEquivalence

variable {L α : Type*} [BoundedInvolutionLattice L] [DecidableEq α]

private lemma valid_dualFinset_iff_valid_negFinset_aux (lamVal : L) (D₁ D₂ : Set L)
    (Γ Δ : Finset (SKFormula α))
    (hΓ : ∀ γ ∈ Γ, ∀ v : α → L,
      (γ.dual.bind (fun p ↦ .neg (.var p))).evalAlg lamVal v =
        (SKFormula.neg γ).evalAlg lamVal v ∧
      ((SKFormula.neg γ).bind (fun p ↦ .neg (.var p))).evalAlg lamVal v =
        γ.dual.evalAlg lamVal v)
    (hΔ : ∀ δ ∈ Δ, ∀ v : α → L,
      (δ.dual.bind (fun p ↦ .neg (.var p))).evalAlg lamVal v =
        (SKFormula.neg δ).evalAlg lamVal v ∧
      ((SKFormula.neg δ).bind (fun p ↦ .neg (.var p))).evalAlg lamVal v =
        δ.dual.evalAlg lamVal v) :
    valid (SKFormula.evalAlg lamVal) D₁ D₂ (dualFinset Γ) (dualFinset Δ) ↔
      valid (SKFormula.evalAlg lamVal) D₁ D₂ (negFinset Γ) (negFinset Δ) := by
  simp only [valid_iff, satisfies_iff]
  constructor
  · intro h v hneg
    let v' : α → L := fun p ↦ InvolutionLattice.inv (v p)
    have hdual : ∀ γ' ∈ dualFinset Γ, γ'.evalAlg lamVal v' ∈ D₁ := by
      intro γ' hγ'
      rw [mem_dualFinset_iff] at hγ'
      have hnegm : (SKFormula.neg γ'.dual).evalAlg lamVal v ∈ D₁ :=
        hneg (SKFormula.neg γ'.dual) (by simp [hγ'])
      rw [SKFormula.evalAlg_neg] at hnegm
      have hsub := (hΓ γ'.dual hγ' v).1
      simp only [SKFormula.dual_dual, SKFormula.evalAlg_bind, SKFormula.evalAlg_neg,
        SKFormula.evalAlg_var] at hsub
      simpa only [← hsub] using hnegm
    obtain ⟨δ', hδ', hδ'D₂⟩ := h v' hdual
    rw [mem_dualFinset_iff] at hδ'
    refine ⟨SKFormula.neg δ'.dual, by simp [hδ'], ?_⟩
    rw [SKFormula.evalAlg_neg]
    have hsub := (hΔ δ'.dual hδ' v).1
    simp only [SKFormula.dual_dual, SKFormula.evalAlg_bind, SKFormula.evalAlg_neg,
      SKFormula.evalAlg_var] at hsub
    simpa only [← hsub] using hδ'D₂
  · intro h v hdual
    let v' : α → L := fun p ↦ InvolutionLattice.inv (v p)
    have hneg : ∀ γ' ∈ negFinset Γ, γ'.evalAlg lamVal v' ∈ D₁ := by
      intro γ' hγ'
      obtain ⟨γ, hγ, rfl⟩ := (mem_negFinset_iff).mp hγ'
      have hsub := (hΓ γ hγ v).2
      simp only [SKFormula.evalAlg_bind, SKFormula.evalAlg_neg, SKFormula.evalAlg_var] at hsub
      rw [show (SKFormula.neg γ).evalAlg lamVal v' = γ.dual.evalAlg lamVal v by
        simpa [v'] using hsub]
      exact hdual γ.dual (by simp [hγ])
    obtain ⟨δ', hδ', hδ'D₂⟩ := h v' hneg
    obtain ⟨δ, hδ, rfl⟩ := (mem_negFinset_iff).mp hδ'
    refine ⟨δ.dual, by simp [hδ], ?_⟩
    have hsub := (hΔ δ hδ v).2
    simp only [SKFormula.evalAlg_bind, SKFormula.evalAlg_neg, SKFormula.evalAlg_var] at hsub
    simpa [v', ← hsub] using hδ'D₂

/-- For any `BoundedInvolutionLattice L` whose value `lamVal` for $\lambda$ satisfies
`InvolutionLattice.inv lamVal = lamVal`, an inference `dualFinset Γ ⇒ dualFinset Δ` is valid
with respect to `(evalAlg lamVal, D₁, D₂)` if and only if `negFinset Γ ⇒ negFinset Δ` is valid. -/
theorem valid_dualFinset_iff_valid_negFinset (lamVal : L)
    (hlam : InvolutionLattice.inv lamVal = lamVal) (D₁ D₂ : Set L)
    (Γ Δ : Finset (SKFormula α)) :
    valid (SKFormula.evalAlg lamVal) D₁ D₂ (dualFinset Γ) (dualFinset Δ) ↔
      valid (SKFormula.evalAlg lamVal) D₁ D₂ (negFinset Γ) (negFinset Δ) :=
  valid_dualFinset_iff_valid_negFinset_aux lamVal D₁ D₂ Γ Δ
    (fun γ _ v ↦ ⟨evalAlg_bind_neg_dual lamVal hlam v γ, evalAlg_bind_neg_neg lamVal hlam v γ⟩)
    (fun δ _ v ↦ ⟨evalAlg_bind_neg_dual lamVal hlam v δ, evalAlg_bind_neg_neg lamVal hlam v δ⟩)

/-- For any `BoundedInvolutionLattice L` and any `lamVal : L`, when all formulas in `Γ` and `Δ`
are $\lambda$-free, `dualFinset Γ ⇒ dualFinset Δ` is valid with respect to
`(evalAlg lamVal, D₁, D₂)` if and only if `negFinset Γ ⇒ negFinset Δ` is valid. -/
theorem valid_dualFinset_iff_valid_negFinset_of_isLambdaFree (lamVal : L) (D₁ D₂ : Set L)
    {Γ Δ : Finset (SKFormula α)}
    (hΓ : ∀ γ ∈ Γ, γ.IsLambdaFree) (hΔ : ∀ δ ∈ Δ, δ.IsLambdaFree) :
    valid (SKFormula.evalAlg lamVal) D₁ D₂ (dualFinset Γ) (dualFinset Δ) ↔
      valid (SKFormula.evalAlg lamVal) D₁ D₂ (negFinset Γ) (negFinset Δ) :=
  valid_dualFinset_iff_valid_negFinset_aux lamVal D₁ D₂ Γ Δ
    (fun γ hγ v ↦ ⟨evalAlg_bind_neg_dual_of_isLambdaFree lamVal v (hΓ γ hγ),
      evalAlg_bind_neg_neg_of_isLambdaFree lamVal v (hΓ γ hγ)⟩)
    (fun δ hδ v ↦ ⟨evalAlg_bind_neg_dual_of_isLambdaFree lamVal v (hΔ δ hδ),
      evalAlg_bind_neg_neg_of_isLambdaFree lamVal v (hΔ δ hδ)⟩)

/-- For any truth-functional consequence relation `(SKFormula.eval, D₁, D₂)` over
`KleeneThreeChain`, `dualFinset Γ ⇒ dualFinset Δ` is valid if and only if
`negFinset Γ ⇒ negFinset Δ` is valid. -/
theorem valid_eval_dualFinset_iff_valid_eval_negFinset (D₁ D₂ : Set KleeneThreeChain)
    (Γ Δ : Finset (SKFormula α)) :
    valid SKFormula.eval D₁ D₂ (dualFinset Γ) (dualFinset Δ) ↔
      valid SKFormula.eval D₁ D₂ (negFinset Γ) (negFinset Δ) := by
  have hmid : InvolutionLattice.inv (KleeneThreeChain.mid) = KleeneThreeChain.mid := rfl
  have heq : @SKFormula.eval α = SKFormula.evalAlg (L := KleeneThreeChain) .mid := by
    funext v φ
    exact (SKFormula.evalAlg_kleeneThreeChain v φ).symm
  rw [heq]
  exact valid_dualFinset_iff_valid_negFinset .mid hmid D₁ D₂ Γ Δ

/-- Equivalence of operational duality and negation duality when the second logic is
truth-functional over a `BoundedInvolutionLattice` with `InvolutionLattice.inv lamVal = lamVal`. -/
theorem isOperationallyDual_iff_isNegationDual_of_evalAlg
    (valid₁ : Finset (SKFormula α) → Finset (SKFormula α) → Prop) (lamVal : L)
    (hlam : InvolutionLattice.inv lamVal = lamVal) (E₁ E₂ : Set L) :
    IsOperationallyDual valid₁ (valid (SKFormula.evalAlg lamVal) E₁ E₂) ↔
      IsNegationDual valid₁ (valid (SKFormula.evalAlg lamVal) E₁ E₂) := by
  simp only [isOperationallyDual_iff, isNegationDual_iff]
  exact forall₂_congr fun Γ Δ ↦ iff_congr Iff.rfl
    (valid_dualFinset_iff_valid_negFinset lamVal hlam E₁ E₂ Δ Γ)

/-- Equivalence of operational duality and negation duality when the second logic is
truth-functional over `KleeneThreeChain`. -/
theorem isOperationallyDual_iff_isNegationDual_of_eval
    (valid₁ : Finset (SKFormula α) → Finset (SKFormula α) → Prop) (E₁ E₂ : Set KleeneThreeChain) :
    IsOperationallyDual valid₁ (valid SKFormula.eval E₁ E₂) ↔
      IsNegationDual valid₁ (valid SKFormula.eval E₁ E₂) := by
  simp only [isOperationallyDual_iff, isNegationDual_iff]
  exact forall₂_congr fun Γ Δ ↦ iff_congr Iff.rfl
    (valid_eval_dualFinset_iff_valid_eval_negFinset E₁ E₂ Δ Γ)

/-- Necessity of `InvolutionLattice.inv lamVal = lamVal`: whenever
`InvolutionLattice.inv lamVal ≠ lamVal` in a `BoundedInvolutionLattice L`, there exist `D₁, D₂`
and `Γ, Δ` such that `dualFinset Γ ⇒ dualFinset Δ` is valid while `negFinset Γ ⇒ negFinset Δ` is
invalid. -/
theorem exists_valid_dualFinset_not_valid_negFinset_of_inv_ne (lamVal : L)
    (hlam : InvolutionLattice.inv lamVal ≠ lamVal) :
    ∃ (D₁ D₂ : Set L) (Γ Δ : Finset (SKFormula α)),
      valid (SKFormula.evalAlg lamVal) D₁ D₂ (dualFinset Γ) (dualFinset Δ) ∧
      ¬ valid (SKFormula.evalAlg lamVal) D₁ D₂ (negFinset Γ) (negFinset Δ) := by
  refine ⟨{lamVal}, {lamVal}, ∅, {.lambda}, ?_, ?_⟩
  · simp only [valid_iff, satisfies_iff, dualFinset_empty, Finset.notMem_empty, false_implies,
      implies_true, dualFinset_singleton, SKFormula.dual_lambda, Finset.mem_singleton,
      exists_eq_left, SKFormula.evalAlg_lambda, Set.mem_singleton_iff]
  · intro h
    have hsat := (valid_iff _ _ _ _ _).mp h (fun _ ↦ lamVal)
    simp only [satisfies_iff, negFinset_empty, Finset.notMem_empty, false_implies, implies_true,
      negFinset_singleton, Finset.mem_singleton, exists_eq_left, SKFormula.evalAlg_neg,
      SKFormula.evalAlg_lambda, Set.mem_singleton_iff, forall_const] at hsat
    exact hlam hsat

/-- Concrete Boolean counterexample showing the necessity of `InvolutionLattice.inv lamVal =
lamVal` on the full language $\mathcal{L}$: on `Bool` with `lamVal = true`, `∅ ⇒ ~λ` is valid
with respect to `({true}, {true})` while `∅ ⇒ ¬λ` is not. -/
theorem exists_bool_valid_dualFinset_not_valid_negFinset :
    ∃ (D₁ D₂ : Set Bool) (Γ Δ : Finset (SKFormula α)),
      valid (SKFormula.evalAlg true) D₁ D₂ (dualFinset Γ) (dualFinset Δ) ∧
      ¬ valid (SKFormula.evalAlg true) D₁ D₂ (negFinset Γ) (negFinset Δ) :=
  exists_valid_dualFinset_not_valid_negFinset_of_inv_ne (L := Bool) true (by decide)

end ValidityEquivalence

end OperationalAndNegationComparison

end Papers.arxiv_2401_03436
