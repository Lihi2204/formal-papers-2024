module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Crowley, Inaki Esnaola,
   "Submodularity of Mutual Information for Multivariate Gaussian Sources with Additive Noise",
   arXiv:2409.03541 (v1), https://arxiv.org/abs/2409.03541. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.Submodular
public import Mathlib.Data.Real.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Submodular and Non-Decreasing Set Functions

Formalization of Section 2 ("Submodularity") of George Crowley and Iñaki Esnaola,
*Submodularity of Mutual Information for Multivariate Gaussian Sources with Additive Noise*
(`arXiv:2409.03541v1`), following G. L. Nemhauser, L. A. Wolsey, and M. L. Fisher (1978):

1. **Submodularity and incremental value (Definition 2)**:
   lattice submodularity `TauCeti.IsSubmodular` on finite subsets `Finset Ω → ℝ` and the
   incremental value $\rho_j(\mathcal{S}) = z(\mathcal{S} \cup \{j\}) - z(\mathcal{S})$
   (`incrementalValue`).
2. **Diminishing-returns characterization of submodularity (Proposition 0.1)**:
   equivalence between $z(\mathcal{A}) + z(\mathcal{B}) \ge z(\mathcal{A} \cup \mathcal{B}) +
   z(\mathcal{A} \cap \mathcal{B})$ and diminishing incremental values
   $\rho_j(\mathcal{S}) \ge \rho_j(\mathcal{T})$ for all $\mathcal{S} \subseteq \mathcal{T}$ and
   $j \notin \mathcal{T}$ (`isSubmodular_iff_incrementalValue_antitone`,
   `isSubmodular_iff_insert_sub_ge`).
3. **Characterization of non-decreasing submodular set functions (Proposition 0.2)**:
   equivalence between being both submodular and monotone non-decreasing (condition `(i')`) and
   having non-negative antitone incremental values $\rho_j(\mathcal{S}) \ge \rho_j(\mathcal{T})
   \ge 0$ for all $\mathcal{S} \subseteq \mathcal{T}$ and $j \notin \mathcal{T}$ (condition `(ii')`
   of Nemhauser–Wolsey–Fisher Proposition 2.2), together with `Fin 2` counterexamples showing that
   the two clauses of condition `(i')` (submodularity and monotonicity) are independent if read as
   separate statements (`exists_isSubmodular_not_monotone_fin_two`,
   `exists_monotone_not_isSubmodular_fin_two`).

## Main declarations

* `Papers.arxiv_2409_03541.incrementalValue`: the incremental value
  $\rho_j(\mathcal{S}) = z(\mathcal{S} \cup \{j\}) - z(\mathcal{S})$.
* `Papers.arxiv_2409_03541.isSubmodular_setFn_iff`: set-union/intersection unfolding of
  `TauCeti.IsSubmodular` on `Finset Ω → ℝ`.
* `Papers.arxiv_2409_03541.isSubmodular_iff_incrementalValue_antitone`,
  `Papers.arxiv_2409_03541.isSubmodular_iff_insert_sub_ge`: Proposition 0.1
  and Equation (7).
* `Papers.arxiv_2409_03541.isSubmodular_and_monotone_iff_incrementalValue_antitone_nonneg`,
  `Papers.arxiv_2409_03541.isSubmodular_and_monotone_iff_insert_sub_ge_nonneg`: Proposition 0.2
  (Nemhauser–Wolsey–Fisher Proposition 2.2).
* `Papers.arxiv_2409_03541.exists_isSubmodular_not_monotone_fin_two`,
  `Papers.arxiv_2409_03541.exists_monotone_not_isSubmodular_fin_two`: independence witnesses on
  `Fin 2` for the two bullet lines of Proposition 0.2 in `arXiv:2409.03541v1`.

## Source correspondence

* Section 2, Definition 2 (`main.tex:98-105`): `isSubmodular_setFn_iff`, `incrementalValue`,
  `incrementalValue_def`, `incrementalValue_eq_marginalReturn`.
* Section 2, Proposition 0.1 (`main.tex:107-119`):
  `isSubmodular_iff_incrementalValue_antitone`, `isSubmodular_iff_insert_sub_ge`.
* Section 2, Proposition 0.2 (`main.tex:121-127`):
  `isSubmodular_and_monotone_iff_incrementalValue_antitone_nonneg`,
  `isSubmodular_and_monotone_iff_insert_sub_ge_nonneg`,
  `exists_isSubmodular_not_monotone_fin_two`, `exists_monotone_not_isSubmodular_fin_two`.

## Formalization notes

* In `arXiv:2409.03541v1`, Proposition 0.2 (`main.tex:121-127`) states "Each of the following
  statements is equivalent and defines a non-decreasing submodular set function" and then lists
  only condition `(i')` (whose two lines are `Submodularity` and `Non-decreasing`), omitting
  condition `(ii')` of Nemhauser, Wolsey, and Fisher (1978, Proposition 2.2), namely
  $\rho_j(\mathcal{S}) \ge \rho_j(\mathcal{T}) \ge 0$ for all
  $\mathcal{S} \subseteq \mathcal{T} \subseteq \Omega$ and $j \in \Omega \setminus \mathcal{T}$.
  If the two bullet lines in `main.tex:124-125` are instead read literally as two separate
  statements claimed to be equivalent (`TauCeti.IsSubmodular z` and `Monotone z`), neither implies
  the other (`exists_isSubmodular_not_monotone_fin_two` and
  `exists_monotone_not_isSubmodular_fin_two`). See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2409_03541

section SubmodularSetFunctions

variable {Ω : Type*} [DecidableEq Ω]

/-- Set-theoretic submodularity on finite subsets `Finset Ω`:
$z(\mathcal{A} \cup \mathcal{B}) + z(\mathcal{A} \cap \mathcal{B}) \le
z(\mathcal{A}) + z(\mathcal{B})$ for all $\mathcal{A}, \mathcal{B} \subseteq \Omega$. -/
theorem isSubmodular_setFn_iff (z : Finset Ω → ℝ) :
    TauCeti.IsSubmodular z ↔ ∀ A B : Finset Ω, z (A ∪ B) + z (A ∩ B) ≤ z A + z B :=
  TauCeti.isSubmodular_def z

/-- The incremental value $\rho_j(\mathcal{S}) = z(\mathcal{S} \cup \{j\}) - z(\mathcal{S})$ of
adding element $j$ to a finite subset $\mathcal{S} \subseteq \Omega$. -/
def incrementalValue (z : Finset Ω → ℝ) (j : Ω) (S : Finset Ω) : ℝ :=
  z (insert j S) - z S

/-- Definitional formula for `incrementalValue`. -/
theorem incrementalValue_def (z : Finset Ω → ℝ) (j : Ω) (S : Finset Ω) :
    incrementalValue z j S = z (insert j S) - z S := rfl

/-- `incrementalValue` coincides with `marginalReturn` from combinatorial optimization. -/
theorem incrementalValue_eq_marginalReturn (z : Finset Ω → ℝ) (j : Ω) (S : Finset Ω) :
    incrementalValue z j S = marginalReturn z j S := rfl

/-- When $j \in \mathcal{S}$, the incremental value $\rho_j(\mathcal{S})$ vanishes. -/
@[simp, grind =]
theorem incrementalValue_of_mem (z : Finset Ω → ℝ) {j : Ω} {S : Finset Ω} (hj : j ∈ S) :
    incrementalValue z j S = 0 := by
  rw [incrementalValue_eq_marginalReturn, marginalReturn_of_mem z hj]

/-- Adding $\rho_j(\mathcal{S})$ to $z(\mathcal{S})$ recovers $z(\mathcal{S} \cup \{j\})$. -/
@[simp]
theorem add_incrementalValue (z : Finset Ω → ℝ) (j : Ω) (S : Finset Ω) :
    z S + incrementalValue z j S = z (insert j S) :=
  add_sub_cancel _ _

/-- **Diminishing marginal returns characterization of submodularity** (`\label{prop:2.1}`):
a set function $z : \mathrm{Finset}\,\Omega \to \mathbb{R}$ satisfies
$z(\mathcal{A}) + z(\mathcal{B}) \ge z(\mathcal{A} \cup \mathcal{B}) +
z(\mathcal{A} \cap \mathcal{B})$ for all $\mathcal{A}, \mathcal{B} \subseteq \Omega$ if and only if
$\rho_j(\mathcal{S}) \ge \rho_j(\mathcal{T})$ for all $\mathcal{S} \subseteq \mathcal{T}$ and
$j \notin \mathcal{T}$. -/
theorem isSubmodular_iff_incrementalValue_antitone {z : Finset Ω → ℝ} :
    TauCeti.IsSubmodular z ↔
      ∀ ⦃S T : Finset Ω⦄, S ⊆ T → ∀ ⦃j : Ω⦄, j ∉ T →
        incrementalValue z j T ≤ incrementalValue z j S :=
  isSubmodular_iff_marginalReturn_antitone

/-- Expanded difference form of the diminishing returns characterization (`\label{submodularity}`):
$z$ is submodular if and only if
$z(\mathcal{S} \cup \{j\}) - z(\mathcal{S}) \ge z(\mathcal{T} \cup \{j\}) - z(\mathcal{T})$ for all
$\mathcal{S} \subseteq \mathcal{T}$ and $j \notin \mathcal{T}$. -/
theorem isSubmodular_iff_insert_sub_ge {z : Finset Ω → ℝ} :
    TauCeti.IsSubmodular z ↔
      ∀ ⦃S T : Finset Ω⦄, S ⊆ T → ∀ ⦃j : Ω⦄, j ∉ T →
        z (insert j T) - z T ≤ z (insert j S) - z S :=
  isSubmodular_iff_marginalReturn_antitone

/-- **Characterization of non-decreasing submodular set functions** (Nemhauser, Wolsey, and Fisher
1978, Proposition 2.2): a set function $z : \mathrm{Finset}\,\Omega \to \mathbb{R}$ is both
submodular and non-decreasing if and only if
$\rho_j(\mathcal{S}) \ge \rho_j(\mathcal{T}) \ge 0$ for all $\mathcal{S} \subseteq \mathcal{T}$
and $j \notin \mathcal{T}$. -/
theorem isSubmodular_and_monotone_iff_incrementalValue_antitone_nonneg {z : Finset Ω → ℝ} :
    (TauCeti.IsSubmodular z ∧ Monotone z) ↔
      ∀ ⦃S T : Finset Ω⦄, S ⊆ T → ∀ ⦃j : Ω⦄, j ∉ T →
        0 ≤ incrementalValue z j T ∧ incrementalValue z j T ≤ incrementalValue z j S := by
  rw [isSubmodular_iff_incrementalValue_antitone, monotone_iff_marginalReturn_nonneg]
  constructor
  · rintro ⟨hsub, hmono⟩ S T hST j hjT
    exact ⟨hmono T j hjT, hsub hST hjT⟩
  · intro h
    refine ⟨fun S T hST j hjT ↦ (h hST hjT).2, fun S j hjS ↦ (h (Finset.Subset.refl S) hjS).1⟩

/-- Expanded difference form of the non-decreasing submodular set function characterization:
$z$ is submodular and non-decreasing if and only if
$0 \le z(\mathcal{T} \cup \{j\}) - z(\mathcal{T}) \le z(\mathcal{S} \cup \{j\}) - z(\mathcal{S})$
for all $\mathcal{S} \subseteq \mathcal{T}$ and $j \notin \mathcal{T}$. -/
theorem isSubmodular_and_monotone_iff_insert_sub_ge_nonneg {z : Finset Ω → ℝ} :
    (TauCeti.IsSubmodular z ∧ Monotone z) ↔
      ∀ ⦃S T : Finset Ω⦄, S ⊆ T → ∀ ⦃j : Ω⦄, j ∉ T →
        0 ≤ z (insert j T) - z T ∧ z (insert j T) - z T ≤ z (insert j S) - z S :=
  isSubmodular_and_monotone_iff_incrementalValue_antitone_nonneg

end SubmodularSetFunctions

section PropositionTwoDiscrepancy

/-- Counterexample showing that submodularity alone does not imply the non-decreasing property on
`Fin 2`: the negative cardinality function $z(\mathcal{S}) = -|\mathcal{S}|$ is submodular (in fact
modular) but strictly decreasing (`z ∅ = 0 > -1 = z {0}`). -/
theorem exists_isSubmodular_not_monotone_fin_two :
    ∃ z : Finset (Fin 2) → ℝ, TauCeti.IsSubmodular z ∧ ¬ Monotone z := by
  refine ⟨fun S ↦ -(S.card : ℝ), ?_, ?_⟩
  · rw [TauCeti.isSubmodular_def]
    intro A B
    have hcard : ((A ∪ B).card : ℝ) + ((A ∩ B).card : ℝ) = (A.card : ℝ) + (B.card : ℝ) := by
      exact_mod_cast Finset.card_union_add_card_inter A B
    linarith
  · intro hmono
    have hle := hmono (Finset.empty_subset ({0} : Finset (Fin 2)))
    norm_num at hle

/-- Counterexample showing that the non-decreasing property alone does not imply submodularity on
`Fin 2`: the quadratic cardinality function $z(\mathcal{S}) = |\mathcal{S}|^2$ is monotone
non-decreasing on `Fin 2` but fails submodularity at $\mathcal{A} = \{0\}$ and
$\mathcal{B} = \{1\}$. -/
theorem exists_monotone_not_isSubmodular_fin_two :
    ∃ z : Finset (Fin 2) → ℝ, Monotone z ∧ ¬ TauCeti.IsSubmodular z := by
  refine ⟨fun S ↦ (S.card : ℝ) ^ 2, ?_, ?_⟩
  · intro A B hAB
    have hcard : (A.card : ℝ) ≤ (B.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hAB)
    nlinarith [Nat.cast_nonneg (α := ℝ) A.card]
  · intro hsub
    have hle := hsub.apply ({0} : Finset (Fin 2)) ({1} : Finset (Fin 2))
    have hu : (({0} : Finset (Fin 2)) ∪ {1}).card = 2 := by decide
    have hi : (({0} : Finset (Fin 2)) ∩ {1}).card = 0 := by decide
    have h0 : ({0} : Finset (Fin 2)).card = 1 := by decide
    have h1 : ({1} : Finset (Fin 2)).card = 1 := by decide
    rw [hu, hi, h0, h1] at hle
    norm_num at hle

end PropositionTwoDiscrepancy

end Papers.arxiv_2409_03541
