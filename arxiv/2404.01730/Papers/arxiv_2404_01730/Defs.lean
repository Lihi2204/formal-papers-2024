module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joy Qiping Yang, Salman Salamatian, Ziteng
   Sun, Ananda Theertha Suresh, Ahmad Beirami, "Asymptotics of Language Model Alignment",
   arXiv:2404.01730 (v1), https://arxiv.org/abs/2404.01730. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_01730.KLAlignment

/-!
# Shared Domain Definitions for `arXiv:2404.01730v1`

Shared carrier structure `InSimplexInterior` formalizing Assumption 1 (`\label{assump:memoryless}`,
`main.tex:467-472`) of Yang, Salamatian, Sun, Suresh, and Beirami (arXiv:2404.01730v1).

## Main declarations

- `Papers.arxiv_2404_01730.InSimplexInterior`
- `Papers.arxiv_2404_01730.inSimplexInterior_iff`
-/

public section

namespace Papers.arxiv_2404_01730

/-- Assumption 1 (`assump:memoryless`, `main.tex:467-472`): a categorical distribution $p$ on
$\mathrm{Fin}\,K$ lies in $\mathcal{S}^K_\zeta$ ($\zeta > 0$) if $p_k > \zeta$ for all $k$ and
all coordinates $p_k$ are pairwise distinct. -/
structure InSimplexInterior {K : ℕ} (ζ : ℝ) (p : PMF (Fin K)) : Prop where
  /-- Margin parameter $\zeta > 0$. -/
  zeta_pos : 0 < ζ
  /-- Every symbol has probability strictly exceeding $\zeta$. -/
  prob_gt : ∀ k : Fin K, ζ < (p k).toReal
  /-- Distinct symbols carry distinct probabilities. -/
  pairwise_ne : ∀ k₁ k₂ : Fin K, k₁ ≠ k₂ → p k₁ ≠ p k₂

/-- Unfolding characterization of `InSimplexInterior`. -/
lemma inSimplexInterior_iff {K : ℕ} (ζ : ℝ) (p : PMF (Fin K)) :
    InSimplexInterior ζ p ↔
      0 < ζ ∧ (∀ k : Fin K, ζ < (p k).toReal) ∧ (∀ k₁ k₂ : Fin K, k₁ ≠ k₂ → p k₁ ≠ p k₂) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

end Papers.arxiv_2404_01730
