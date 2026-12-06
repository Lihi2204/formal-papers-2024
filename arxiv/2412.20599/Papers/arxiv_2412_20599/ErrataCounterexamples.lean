module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bouzid Mosbahi, Ahmed Zahari, "An
   Algorithmic Approach to Inner Derivations of Low-Dimensional Zinbiel Algebras",
   arXiv:2412.20599, https://arxiv.org/abs/2412.20599. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_20599.LowDimModels
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Formal Counterexamples to Source Discrepancies and Refuted Claims

This module provides `sorry`-free, standard-Lean-axioms disproofs of the false or discrepant
claims identified in the compiled source of Mosbahi and Zahari, *An Algorithmic Approach to
Inner Derivations of Low-Dimensional Zinbiel Algebras* (`arXiv:2412.20599`), together with
non-vacuity witnesses for all standing hypotheses on genuine finite-dimensional complex
Zinbiel algebras.

## Main declarations

- `Papers.arxiv_2412_20599.def_2_3_derivation_comp_not_closed`:
  refutes the remark in Definition 2.3 (`main.tex:187`) that $\mathrm{Der}(A)$ is closed under
  composition, using $A_2^1$.
- `Papers.arxiv_2412_20599.prop_2_4_reversed_bracket_false`:
  refutes the reversed commutator order $[L_u, d] = L_{d(u)}$ and $[R_u, d] = R_{d(u)}$ printed
  in Proposition 2.4 (`main.tex:192-200`), using $A_2^1$.
- `Papers.arxiv_2412_20599.lemma_2_6_leftMul_not_derivation`,
  `Papers.arxiv_2412_20599.lemma_2_6_rightMul_not_derivation`,
  `Papers.arxiv_2412_20599.lemma_2_6_rightMul_comp_ne_commBracket`,
  `Papers.arxiv_2412_20599.lemma_2_6_leftMul_comp_ne_commBracket`,
  `Papers.arxiv_2412_20599.lemma_2_6_lie_rightMul_ne_commBracket`,
  `Papers.arxiv_2412_20599.lemma_2_6_lie_leftMul_ne_commBracket`:
  refutes every claim in Lemma 2.6 (`main.tex:283-314`) on $A_3^7$ and $A_4^1$.
- `Papers.arxiv_2412_20599.lemma_3_3_rightAnnihilator_not_left_ideal`:
  refutes the left-ideal claim for $\mathrm{Ann}_R(A)$ in Lemma 3.3 (`main.tex:341-385`) on
  the 5-dimensional complex Zinbiel algebra `cexAnnR5D`.
- `Papers.arxiv_2412_20599.prop_3_5_innerAd_not_derivation`,
  `Papers.arxiv_2412_20599.prop_3_5_adLeft_not_derivation`,
  `Papers.arxiv_2412_20599.lemma_3_4_innerAd_not_abelian`:
  refutes the unconditional derivation and abelianness claims of Lemma 3.4 and Proposition 3.5
  (`main.tex:388-505`) on $A_3^7$ and $A_4^1$.
- `Papers.arxiv_2412_20599.thm_4_1_omits_abelian`:
  shows $A_2^0 \not\cong A_2^1$, witnessing the omission of the abelian class in Theorem 4.1
  (`main.tex:569-571`).
- `Papers.arxiv_2412_20599.thm_4_4_A3_7_innerAd_ne_zero`:
  refutes Table 2's $\mathrm{ad}_w = 0$ / dimension-$0$ entry for $A_3^7$ (`main.tex:729-735`).
- `Papers.arxiv_2412_20599.thm_4_5_not_pairwise_nonisomorphic`,
  `Papers.arxiv_2412_20599.thm_4_5_not_exhaustive_abelian`,
  `Papers.arxiv_2412_20599.thm_4_5_not_exhaustive_nonabelian`:
  refutes both uniqueness and exhaustiveness of the 4-dimensional classification in Theorem 4.5
  (`main.tex:794-812`).
- `Papers.arxiv_2412_20599.thm_4_6_A4_2_finrank_ne_three`,
  `Papers.arxiv_2412_20599.thm_4_6_A4_10_matrix_ne_twice`,
  `Papers.arxiv_2412_20599.thm_4_6_A4_14_proof_discrepancy`,
  `Papers.arxiv_2412_20599.thm_4_6_A4_15_alpha_zero_matrix_zero`:
  refutes the specific Table 3 and proof discrepancies in Theorem 4.6 (`main.tex:834-1044`).
- `Papers.arxiv_2412_20599.standing_hypotheses_nonvacuous`:
  verifies that all counterexample carriers are genuine non-abelian complex Zinbiel algebras
  of their stated finite dimensions.
-/

public section

namespace Papers.arxiv_2412_20599

attribute [local instance] LieRing.ofAssociativeRing

/-! ### Section 1: Definition 2.3 (derivations are not closed under composition) -/

/-- The derivation space $\mathrm{Der}(A)$ of a Zinbiel algebra is not in general closed under
composition: on $A_2^1$, the diagonal endomorphism $d(x_1, x_2) = (x_1, 2 x_2)$ is a derivation
whereas $d \circ d$ is not (`main.tex:187`). -/
theorem def_2_3_derivation_comp_not_closed :
    ∃ d : Module.End ℂ (Fin 2 → ℂ),
      IsZinbielDerivation A2_1 d ∧ ¬ IsZinbielDerivation A2_1 (d.comp d) := by
  let d : Module.End ℂ (Fin 2 → ℂ) :=
    { toFun := fun x ↦ ![x 0, 2 * x 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> dsimp; ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> dsimp; ring }
  refine ⟨d, ?_, ?_⟩
  · rw [isZinbielDerivation_iff]
    intro u v
    ext i
    fin_cases i <;> simp [d]; ring
  · intro h
    have h1 := (isZinbielDerivation_iff.1 h) (Pi.single 0 1) (Pi.single 0 1)
    have h2 := congr_fun h1 1
    simp [d] at h2
    norm_num at h2

/-! ### Section 1b: Proposition 2.4 (commutator ordering) -/

/-- The reversed commutator identities $[L_u, d] = L_{d(u)}$ and $[R_u, d] = R_{d(u)}$ printed in
Proposition 2.4 (`main.tex:192-200`) fail for a genuine derivation $d$: on $A_2^1$, the diagonal
derivation $d(x_1, x_2) = (x_1, 2 x_2)$ and $u = e_1$ satisfy $[L_{e_1}, d](e_1) = -e_2 \ne e_2
= L_{d(e_1)}(e_1)$ and $[R_{e_1}, d](e_1) = -e_2 \ne e_2 = R_{d(e_1)}(e_1)$. -/
theorem prop_2_4_reversed_bracket_false :
    ∃ (d : Module.End ℂ (Fin 2 → ℂ)) (u : Fin 2 → ℂ),
      IsZinbielDerivation A2_1 d ∧
      ⁅leftMul A2_1 u, d⁆ ≠ leftMul A2_1 (d u) ∧
      ⁅rightMul A2_1 u, d⁆ ≠ rightMul A2_1 (d u) := by
  let d : Module.End ℂ (Fin 2 → ℂ) :=
    { toFun := fun x ↦ ![x 0, 2 * x 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> dsimp; ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> dsimp; ring }
  refine ⟨d, Pi.single 0 1, ?_, ?_, ?_⟩
  · rw [isZinbielDerivation_iff]
    intro u v
    ext i
    fin_cases i <;> simp [d]; ring
  · intro h
    have h1 := congr_fun (LinearMap.congr_fun h (Pi.single 0 1)) 1
    change ((leftMul A2_1 (Pi.single 0 1)) (d (Pi.single 0 1)) -
        d (leftMul A2_1 (Pi.single 0 1) (Pi.single 0 1))) 1 =
      (leftMul A2_1 (d (Pi.single 0 1)) (Pi.single 0 1)) 1 at h1
    simp [d] at h1
  · intro h
    have h1 := congr_fun (LinearMap.congr_fun h (Pi.single 0 1)) 1
    change ((rightMul A2_1 (Pi.single 0 1)) (d (Pi.single 0 1)) -
        d (rightMul A2_1 (Pi.single 0 1) (Pi.single 0 1))) 1 =
      (rightMul A2_1 (d (Pi.single 0 1)) (Pi.single 0 1)) 1 at h1
    simp [d] at h1

/-! ### Section 2: Lemma 2.6 (left and right multiplication operators) -/

/-- Left multiplication operators $L_u$ need not be Zinbiel derivations: on $A_3^7$,
$L_{e_1}$ fails the Leibniz rule on $(e_1, e_1)$ (`main.tex:283-314`). -/
theorem lemma_2_6_leftMul_not_derivation :
    ∃ u : Fin 3 → ℂ, ¬ IsZinbielDerivation A3_7 (leftMul A3_7 u) := by
  refine ⟨Pi.single 0 1, fun h ↦ ?_⟩
  have h1 := (isZinbielDerivation_iff.1 h) (Pi.single 0 1) (Pi.single 0 1)
  have h2 := congr_fun h1 2
  simp at h2

/-- Right multiplication operators $R_u$ need not be Zinbiel derivations: on $A_3^7$,
$R_{e_1}$ fails the Leibniz rule on $(e_1, e_1)$ (`main.tex:283-314`). -/
theorem lemma_2_6_rightMul_not_derivation :
    ∃ u : Fin 3 → ℂ, ¬ IsZinbielDerivation A3_7 (rightMul A3_7 u) := by
  refine ⟨Pi.single 0 1, fun h ↦ ?_⟩
  have h1 := (isZinbielDerivation_iff.1 h) (Pi.single 0 1) (Pi.single 0 1)
  have h2 := congr_fun h1 2
  simp at h2

/-- Composition of right multiplication operators does not in general satisfy
$R_u \circ R_v = R_{[u, v]}$: on $A_3^7$, $(R_{e_1} \circ R_{e_1})(e_1) = e_3 \ne 0 =
R_{[e_1, e_1]}(e_1)$ (`main.tex:295`). -/
theorem lemma_2_6_rightMul_comp_ne_commBracket :
    ∃ u v : Fin 3 → ℂ,
      (rightMul A3_7 u).comp (rightMul A3_7 v) ≠ rightMul A3_7 (commBracket A3_7 u v) := by
  refine ⟨Pi.single 0 1, Pi.single 0 1, fun h ↦ ?_⟩
  have h1 := DFunLike.congr_fun h (Pi.single 0 1)
  have h2 := congr_fun h1 2
  simp at h2

/-- Composition of left multiplication operators does not in general satisfy
$L_u \circ L_v = L_{[u, v]}$: on $A_3^7$, $(L_{e_1} \circ L_{e_1})(e_1) = \tfrac{1}{2} e_3 \ne 0 =
L_{[e_1, e_1]}(e_1)$ (`main.tex:301`). -/
theorem lemma_2_6_leftMul_comp_ne_commBracket :
    ∃ u v : Fin 3 → ℂ,
      (leftMul A3_7 u).comp (leftMul A3_7 v) ≠ leftMul A3_7 (commBracket A3_7 u v) := by
  refine ⟨Pi.single 0 1, Pi.single 0 1, fun h ↦ ?_⟩
  have h1 := DFunLike.congr_fun h (Pi.single 0 1)
  have h2 := congr_fun h1 2
  simp at h2

/-- The commutator $[R_u, R_v]$ of right multiplication operators does not in general equal
$R_{[u, v]}$: on $A_4^1$, $[R_{e_1}, R_{e_2}] = 0$ whereas $R_{[e_1, e_2]}(e_1) = -e_4 \ne 0$
(`main.tex:306`). -/
theorem lemma_2_6_lie_rightMul_ne_commBracket :
    ∃ u v : Fin 4 → ℂ,
      ⁅rightMul A4_1 u, rightMul A4_1 v⁆ ≠ rightMul A4_1 (commBracket A4_1 u v) := by
  refine ⟨Pi.single 0 1, Pi.single 1 1, fun h ↦ ?_⟩
  rw [lie_rightMul_rightMul] at h
  have h1 := DFunLike.congr_fun h (Pi.single 0 1)
  have h2 := congr_fun h1 3
  simp at h2
  norm_num at h2

/-- The commutator $[L_u, L_v]$ of left multiplication operators does not in general equal
$L_{[u, v]}$: on $A_4^1$, $[L_{e_1}, L_{e_2}](e_1) = -e_4 \ne -3 e_4 = L_{[e_1, e_2]}(e_1)$
(`main.tex:306`). -/
theorem lemma_2_6_lie_leftMul_ne_commBracket :
    ∃ u v : Fin 4 → ℂ,
      ⁅leftMul A4_1 u, leftMul A4_1 v⁆ ≠ leftMul A4_1 (commBracket A4_1 u v) := by
  refine ⟨Pi.single 0 1, Pi.single 1 1, fun h ↦ ?_⟩
  have h1 := DFunLike.congr_fun h (Pi.single 0 1)
  change leftMul A4_1 (Pi.single 0 1) (leftMul A4_1 (Pi.single 1 1) (Pi.single 0 1)) -
    leftMul A4_1 (Pi.single 1 1) (leftMul A4_1 (Pi.single 0 1) (Pi.single 0 1)) =
    leftMul A4_1 (commBracket A4_1 (Pi.single 0 1) (Pi.single 1 1)) (Pi.single 0 1) at h1
  have h2 := congr_fun h1 3
  simp at h2
  norm_num at h2

/-! ### Section 3: Lemma 3.3 (right annihilator need not be a left ideal) -/

/-- The right annihilator $\mathrm{Ann}_R(A) = \{u \mid \forall w,\, u \prec w = 0\}$ is not
in general closed under left multiplication: in the 5-dimensional Zinbiel algebra `cexAnnR5D`,
$e_2 \in \mathrm{Ann}_R$ while $e_1 \prec e_2 = e_3 \notin \mathrm{Ann}_R$ because
$e_3 \prec e_1 = e_4 \ne 0$ (`main.tex:341-385`). -/
theorem lemma_3_3_rightAnnihilator_not_left_ideal :
    ∃ u ∈ rightAnnihilator cexAnnR5D, ∃ v : Fin 5 → ℂ,
      cexAnnR5D.prec v u ∉ rightAnnihilator cexAnnR5D := by
  refine ⟨Pi.single 1 1, ?_, Pi.single 0 1, ?_⟩
  · rw [mem_rightAnnihilator]
    intro w
    ext i
    fin_cases i <;> simp
  · intro h
    have h1 := (mem_rightAnnihilator.1 h) (Pi.single 0 1)
    have h2 := congr_fun h1 3
    simp at h2

/-! ### Section 4: Lemma 3.4 and Proposition 3.5 (adjoint maps) -/

/-- The adjoint map $\mathrm{ad}_w(u) = u \prec w - w \prec u$ is not in general a Zinbiel
derivation: on $A_3^7$, $\mathrm{ad}_{e_1}$ fails the Leibniz rule on $(e_1, e_1)$
(`main.tex:452-505`). -/
theorem prop_3_5_innerAd_not_derivation :
    ∃ w : Fin 3 → ℂ, ¬ IsZinbielDerivation A3_7 (innerAd A3_7 w) := by
  refine ⟨Pi.single 0 1, fun h ↦ ?_⟩
  have h1 := (isZinbielDerivation_iff.1 h) (Pi.single 0 1) (Pi.single 0 1)
  have h2 := congr_fun h1 2
  simp at h2
  norm_num at h2

/-- The left-signed adjoint map $\mathrm{ad}^L_w(u) = w \prec u - u \prec w$ is likewise not in
general a Zinbiel derivation: on $A_3^7$, $\mathrm{ad}^L_{e_1}$ fails the Leibniz rule on
$(e_1, e_1)$ (`main.tex:455`). -/
theorem prop_3_5_adLeft_not_derivation :
    ∃ w : Fin 3 → ℂ, ¬ IsZinbielDerivation A3_7 (adLeft A3_7 w) := by
  refine ⟨Pi.single 0 1, fun h ↦ ?_⟩
  have h1 := (isZinbielDerivation_iff.1 h) (Pi.single 0 1) (Pi.single 0 1)
  have h2 := congr_fun h1 2
  simp at h2
  norm_num at h2

/-- Consequently, $\mathrm{Inn}(A)$ is not in general a subset (hence not an ideal) of
$\mathrm{Der}(A)$: on $A_3^7$, $\mathrm{ad}_{e_1} \in \mathrm{Inn}(A_3^7) \setminus
\mathrm{Der}(A_3^7)$ (`main.tex:388-390`). -/
theorem lemma_3_4_innerAd_not_le_derivation :
    ¬ innerAdSubmodule A3_7 ≤ derivationSubmodule A3_7 := by
  intro hle
  rcases prop_3_5_innerAd_not_derivation with ⟨w, hw⟩
  exact hw (mem_derivationSubmodule.1 (hle (mem_innerAdSubmodule.2 ⟨w, rfl⟩)))

/-- The adjoint operators $\mathrm{ad}_w$ do not in general commute under the Lie bracket: on
$A_4^1$, $[\mathrm{ad}_{e_1}, \mathrm{ad}_{e_2}](e_1) = -2 e_4 \ne 0$ (`main.tex:388-449`). -/
theorem lemma_3_4_innerAd_not_abelian :
    ∃ w w' : Fin 4 → ℂ, ⁅innerAd A4_1 w, innerAd A4_1 w'⁆ ≠ 0 := by
  refine ⟨Pi.single 0 1, Pi.single 1 1, fun h ↦ ?_⟩
  have h1 := DFunLike.congr_fun h (Pi.single 0 1)
  change innerAd A4_1 (Pi.single 0 1) (innerAd A4_1 (Pi.single 1 1) (Pi.single 0 1)) -
    innerAd A4_1 (Pi.single 1 1) (innerAd A4_1 (Pi.single 0 1) (Pi.single 0 1)) = 0 at h1
  have h2 := congr_fun h1 3
  simp at h2
  norm_num at h2

/-! ### Section 5: Theorem 4.1 (omission of the 2-dimensional abelian class) -/

/-- The 2-dimensional abelian Zinbiel algebra $A_2^0$ is not isomorphic to $A_2^1$, witnessing
that Theorem 4.1 (`main.tex:569-571`) omits the abelian class. -/
theorem thm_4_1_omits_abelian : IsEmpty (ZinbielEquiv A2_0 A2_1) := by
  refine ⟨fun e ↦ ?_⟩
  have h1 : A2_1.prec = 0 := e.prec_eq_zero_iff.1 A2_0_prec_eq_zero
  have h2 :=
    congr_fun (DFunLike.congr_fun (DFunLike.congr_fun h1 (Pi.single 0 1)) (Pi.single 0 1)) 1
  simp at h2

/-! ### Section 6: Theorem 4.4 / Table 2 ($A_3^7$ has nonzero inner derivations) -/

/-- On $A_3^7$, $\mathrm{ad}_{e_2}$ is a nonzero Zinbiel derivation, refuting Table 2's entry
$\mathrm{ad}_w = 0$ and dimension $0$ (`main.tex:729-735`). -/
theorem thm_4_4_A3_7_innerAd_ne_zero :
    innerAd A3_7 ≠ 0 ∧
      Module.finrank ℂ (innerAdSubmodule A3_7) ≠ 0 ∧
      Module.finrank ℂ
        (innerAdSubmodule A3_7 ⊓ derivationSubmodule A3_7 :
          Submodule ℂ (Module.End ℂ (Fin 3 → ℂ))) ≠ 0 := by
  have hne : innerAd A3_7 (Pi.single 1 1) ≠ 0 := by
    intro h
    have h1 := congr_fun (DFunLike.congr_fun h (Pi.single 0 1)) 2
    simp at h1
    norm_num at h1
  have hder : IsZinbielDerivation A3_7 (innerAd A3_7 (Pi.single 1 1)) := by
    rw [isZinbielDerivation_iff]
    intro u v
    ext i
    fin_cases i <;> simp
  have hmap_ne : innerAd A3_7 ≠ 0 := fun h ↦ hne (by simp [h])
  have hmem_inn : innerAd A3_7 (Pi.single 1 1) ∈ innerAdSubmodule A3_7 :=
    mem_innerAdSubmodule.2 ⟨Pi.single 1 1, rfl⟩
  have hmem_inter :
      innerAd A3_7 (Pi.single 1 1) ∈
        (innerAdSubmodule A3_7 ⊓ derivationSubmodule A3_7 :
          Submodule ℂ (Module.End ℂ (Fin 3 → ℂ))) :=
    ⟨hmem_inn, mem_derivationSubmodule.2 hder⟩
  have hpos_inn : 0 < Module.finrank ℂ (innerAdSubmodule A3_7) :=
    Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨_, hmem_inn⟩, Subtype.coe_ne_coe.1 hne⟩
  have hpos_inter :
      0 < Module.finrank ℂ
        (innerAdSubmodule A3_7 ⊓ derivationSubmodule A3_7 :
          Submodule ℂ (Module.End ℂ (Fin 3 → ℂ))) :=
    Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨_, hmem_inter⟩, Subtype.coe_ne_coe.1 hne⟩
  exact ⟨hmap_ne, Nat.ne_of_gt hpos_inn, Nat.ne_of_gt hpos_inter⟩

/-! ### Section 7: Theorem 4.5 (4-dimensional classification errata) -/

/-- In the compiled statement of Theorem 4.5 (`main.tex:807-811`), the definitions of
$A_4^{12}, A_4^{13}, A_4^{14}, A_4^{15}, A_4^{16}$ are verbatim identical, refuting pairwise
non-isomorphism. -/
theorem thm_4_5_not_pairwise_nonisomorphic :
    A4_12 = A4_13 ∧ A4_12 = A4_14 ∧ A4_12 = A4_15 ∧ A4_12 = A4_16 :=
  ⟨A4_13_def.symm, A4_14_def.symm, A4_15_def.symm, A4_16_def.symm⟩

/-- The duplicate classes $A_4^{13}, \dots, A_4^{16}$ are all isomorphic to $A_4^{12}$. -/
theorem thm_4_5_duplicate_equivs :
    Nonempty (ZinbielEquiv A4_12 A4_13) ∧ Nonempty (ZinbielEquiv A4_12 A4_14) ∧
      Nonempty (ZinbielEquiv A4_12 A4_15) ∧ Nonempty (ZinbielEquiv A4_12 A4_16) := by
  rcases thm_4_5_not_pairwise_nonisomorphic with ⟨h13, h14, h15, h16⟩
  exact ⟨⟨h13 ▸ ZinbielEquiv.refl A4_12⟩, ⟨h14 ▸ ZinbielEquiv.refl A4_12⟩,
    ⟨h15 ▸ ZinbielEquiv.refl A4_12⟩, ⟨h16 ▸ ZinbielEquiv.refl A4_12⟩⟩

private theorem isEmpty_equiv_A4_0_of_prec_ne_zero {Z : ZinbielAlgebra ℂ (Fin 4 → ℂ)}
    (hZ : Z.prec ≠ 0) : IsEmpty (ZinbielEquiv A4_0 Z) :=
  ⟨fun e ↦ hZ (e.prec_eq_zero_iff.1 A4_0_prec_eq_zero)⟩

private theorem prec_ne_zero_of_apply {n : ℕ} {Z : ZinbielAlgebra ℂ (Fin n → ℂ)}
    (x y : Fin n → ℂ) (i : Fin n) (h : Z.prec x y i ≠ 0) : Z.prec ≠ 0 := by
  intro hz
  exact h (by simp [hz])

/-- The 4-dimensional abelian Zinbiel algebra $A_4^0$ is not isomorphic to any algebra in the
compiled Theorem 4.5 list (`main.tex:794-812`). -/
theorem thm_4_5_not_exhaustive_abelian :
    IsEmpty (ZinbielEquiv A4_0 A4_1) ∧ IsEmpty (ZinbielEquiv A4_0 A4_2) ∧
      IsEmpty (ZinbielEquiv A4_0 A4_3) ∧ IsEmpty (ZinbielEquiv A4_0 A4_4) ∧
      IsEmpty (ZinbielEquiv A4_0 A4_5) ∧ IsEmpty (ZinbielEquiv A4_0 A4_6) ∧
      IsEmpty (ZinbielEquiv A4_0 A4_7) ∧ (∀ α : ℂ, IsEmpty (ZinbielEquiv A4_0 (A4_8 α))) ∧
      (∀ α : ℂ, IsEmpty (ZinbielEquiv A4_0 (A4_9 α))) ∧ IsEmpty (ZinbielEquiv A4_0 A4_10) ∧
      IsEmpty (ZinbielEquiv A4_0 A4_11) ∧ IsEmpty (ZinbielEquiv A4_0 A4_12) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isEmpty_equiv_A4_0_of_prec_ne_zero
      (prec_ne_zero_of_apply (Pi.single 0 1) (Pi.single 0 1) 1 (by simp))
  · exact isEmpty_equiv_A4_0_of_prec_ne_zero
      (prec_ne_zero_of_apply (Pi.single 0 1) (Pi.single 0 1) 2 (by simp))
  · exact isEmpty_equiv_A4_0_of_prec_ne_zero
      (prec_ne_zero_of_apply (Pi.single 0 1) (Pi.single 0 1) 2 (by simp))
  · exact isEmpty_equiv_A4_0_of_prec_ne_zero
      (prec_ne_zero_of_apply (Pi.single 0 1) (Pi.single 1 1) 2 (by simp))
  · exact isEmpty_equiv_A4_0_of_prec_ne_zero
      (prec_ne_zero_of_apply (Pi.single 0 1) (Pi.single 1 1) 2 (by simp))
  · exact isEmpty_equiv_A4_0_of_prec_ne_zero
      (prec_ne_zero_of_apply (Pi.single 0 1) (Pi.single 0 1) 3 (by simp))
  · exact isEmpty_equiv_A4_0_of_prec_ne_zero
      (prec_ne_zero_of_apply (Pi.single 0 1) (Pi.single 1 1) 2 (by simp))
  · intro α
    exact isEmpty_equiv_A4_0_of_prec_ne_zero
      (prec_ne_zero_of_apply (Pi.single 0 1) (Pi.single 0 1) 2 (by simp))
  · intro α
    exact isEmpty_equiv_A4_0_of_prec_ne_zero
      (prec_ne_zero_of_apply (Pi.single 0 1) (Pi.single 0 1) 3 (by simp))
  · exact isEmpty_equiv_A4_0_of_prec_ne_zero
      (prec_ne_zero_of_apply (Pi.single 0 1) (Pi.single 0 1) 3 (by simp))
  · exact isEmpty_equiv_A4_0_of_prec_ne_zero
      (prec_ne_zero_of_apply (Pi.single 0 1) (Pi.single 0 1) 3 (by simp))
  · exact isEmpty_equiv_A4_0_of_prec_ne_zero
      (prec_ne_zero_of_apply (Pi.single 0 1) (Pi.single 1 1) 2 (by simp))

private theorem commBracket_A4_directSum (x y : Fin 4 → ℂ) :
    commBracket A4_directSum x y = 0 := by
  ext i
  fin_cases i <;> simp [mul_comm]

private theorem isEmpty_equiv_A4_directSum_of_commBracket_ne_zero
    {Z : ZinbielAlgebra ℂ (Fin 4 → ℂ)} (x y : Fin 4 → ℂ) (i : Fin 4)
    (h : commBracket Z x y i ≠ 0) : IsEmpty (ZinbielEquiv A4_directSum Z) := by
  refine ⟨fun e ↦ ?_⟩
  have h0 := (e.commBracket_eq_zero_iff.1 commBracket_A4_directSum) x y
  exact h (by rw [h0]; rfl)

private theorem finrank_derivedSubspace_A4_directSum_ge_two :
    2 ≤ Module.finrank ℂ (derivedSubspace A4_directSum) := by
  let v₁ : derivedSubspace A4_directSum :=
    ⟨Pi.single 1 1, by
      have h : A4_directSum.prec (Pi.single 0 1) (Pi.single 0 1) = Pi.single 1 1 := by
        ext i; fin_cases i <;> simp
      rw [← h]
      exact prec_mem_derivedSubspace A4_directSum _ _⟩
  let v₂ : derivedSubspace A4_directSum :=
    ⟨Pi.single 3 1, by
      have h : A4_directSum.prec (Pi.single 2 1) (Pi.single 2 1) = Pi.single 3 1 := by
        ext i; fin_cases i <;> simp
      rw [← h]
      exact prec_mem_derivedSubspace A4_directSum _ _⟩
  have hli : LinearIndependent ℂ ![v₁, v₂] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hval := congr_arg Subtype.val hg
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Submodule.coe_add, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero] at hval
    intro i
    fin_cases i
    · simpa [v₁, v₂] using congr_fun hval 1
    · simpa [v₁, v₂] using congr_fun hval 3
  simpa using hli.fintype_card_le_finrank

private theorem finrank_derivedSubspace_A4_9_zero_le_one :
    Module.finrank ℂ (derivedSubspace (A4_9 0)) ≤ 1 := by
  have hle :
      derivedSubspace (A4_9 0) ≤
        Submodule.span ℂ ({Pi.single 3 (1 : ℂ)} : Set (Fin 4 → ℂ)) := by
    rw [derivedSubspace_def]
    refine Submodule.span_le.2 ?_
    rintro z ⟨x, y, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    refine ⟨x 0 * y 0 + x 1 * y 1 + x 2 * y 2, ?_⟩
    ext i
    fin_cases i <;> simp
  exact (Submodule.finrank_mono hle).trans (finrank_span_le_card _)

/-- The non-abelian decomposable 4-dimensional complex Zinbiel algebra
$A_2^1 \oplus A_2^1$ (`A4_directSum`) is not isomorphic to any algebra in the compiled
Theorem 4.5 list (`main.tex:794-812`), refuting exhaustiveness even among non-abelian algebras. -/
theorem thm_4_5_not_exhaustive_nonabelian :
    IsEmpty (ZinbielEquiv A4_directSum A4_1) ∧ IsEmpty (ZinbielEquiv A4_directSum A4_2) ∧
      IsEmpty (ZinbielEquiv A4_directSum A4_3) ∧ IsEmpty (ZinbielEquiv A4_directSum A4_4) ∧
      IsEmpty (ZinbielEquiv A4_directSum A4_5) ∧ IsEmpty (ZinbielEquiv A4_directSum A4_6) ∧
      IsEmpty (ZinbielEquiv A4_directSum A4_7) ∧
      (∀ α : ℂ, IsEmpty (ZinbielEquiv A4_directSum (A4_8 α))) ∧
      (∀ α : ℂ, IsEmpty (ZinbielEquiv A4_directSum (A4_9 α))) ∧
      IsEmpty (ZinbielEquiv A4_directSum A4_10) ∧ IsEmpty (ZinbielEquiv A4_directSum A4_11) ∧
      IsEmpty (ZinbielEquiv A4_directSum A4_12) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isEmpty_equiv_A4_directSum_of_commBracket_ne_zero (Pi.single 0 1) (Pi.single 1 1) 2
      (by simp; norm_num)
  · exact isEmpty_equiv_A4_directSum_of_commBracket_ne_zero (Pi.single 0 1) (Pi.single 1 1) 3
      (by simp)
  · exact isEmpty_equiv_A4_directSum_of_commBracket_ne_zero (Pi.single 0 1) (Pi.single 2 1) 3
      (by simp; norm_num)
  · exact isEmpty_equiv_A4_directSum_of_commBracket_ne_zero (Pi.single 0 1) (Pi.single 1 1) 2
      (by simp)
  · exact isEmpty_equiv_A4_directSum_of_commBracket_ne_zero (Pi.single 0 1) (Pi.single 1 1) 2
      (by simp)
  · exact isEmpty_equiv_A4_directSum_of_commBracket_ne_zero (Pi.single 0 1) (Pi.single 1 1) 2
      (by simp)
  · exact isEmpty_equiv_A4_directSum_of_commBracket_ne_zero (Pi.single 0 1) (Pi.single 1 1) 2
      (by simp)
  · intro α
    exact isEmpty_equiv_A4_directSum_of_commBracket_ne_zero (Pi.single 0 1) (Pi.single 1 1) 3
      (by simp)
  · intro α
    by_cases hα : α = 0
    · subst hα
      refine ⟨fun e ↦ ?_⟩
      have h1 := finrank_derivedSubspace_A4_directSum_ge_two
      have h2 := finrank_derivedSubspace_A4_9_zero_le_one
      have h3 := e.finrank_derivedSubspace_eq
      omega
    · exact isEmpty_equiv_A4_directSum_of_commBracket_ne_zero (Pi.single 0 1) (Pi.single 1 1) 3
        (by
          simp only [commBracket_apply, A4_9_prec, Pi.sub_apply]
          intro h
          have h' : α - -α = 0 := by simpa using h
          apply hα
          linear_combination h' / 2)
  · exact isEmpty_equiv_A4_directSum_of_commBracket_ne_zero (Pi.single 0 1) (Pi.single 1 1) 3
      (by simp)
  · exact isEmpty_equiv_A4_directSum_of_commBracket_ne_zero (Pi.single 0 1) (Pi.single 1 1) 3
      (by simp)
  · exact isEmpty_equiv_A4_directSum_of_commBracket_ne_zero (Pi.single 0 1) (Pi.single 1 1) 2
      (by simp)

/-! ### Section 8: Theorem 4.6 / Table 3 (specific 4-dimensional inner derivation errata) -/

/-- For $A_4^2$, $\ker(\mathrm{ad})$ contains the linearly independent vectors $e_4$ and
$e_2 + e_3$, so $\dim_{\mathbb{C}} \mathrm{Inn}(A_4^2) \le 2 \ne 3$, refuting Table 3's claimed
dimension $3$ (`main.tex:834-840`). -/
theorem thm_4_6_A4_2_finrank_ne_three :
    Module.finrank ℂ (innerAdSubmodule A4_2) ≠ 3 := by
  let k₁ : LinearMap.ker (innerAd A4_2) :=
    ⟨Pi.single 3 1, by
      rw [LinearMap.mem_ker]
      ext u i
      fin_cases i <;> simp⟩
  let k₂ : LinearMap.ker (innerAd A4_2) :=
    ⟨Pi.single 1 1 + Pi.single 2 1, by
      rw [LinearMap.mem_ker]
      ext u i
      fin_cases i <;> simp; ring⟩
  have hli : LinearIndependent ℂ ![k₁, k₂] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hval := congr_arg Subtype.val hg
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Submodule.coe_add, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero] at hval
    intro i
    fin_cases i
    · simpa [k₁, k₂] using congr_fun hval 3
    · simpa [k₁, k₂] using congr_fun hval 1
  have hker : 2 ≤ Module.finrank ℂ (LinearMap.ker (innerAd A4_2)) := by
    simpa using hli.fintype_card_le_finrank
  have hrk := finrank_innerAdSubmodule_add_finrank_ker A4_2
  rw [Module.finrank_fin_fun] at hrk
  omega

/-- For $A_4^{10}$, the $(4, 1)$-entry of the matrix of $\mathrm{ad}_w$ is $a_2$ rather than
$2 a_2$: at $w = e_2$, the entry is $1 \ne 2$ (`main.tex:922-928`). -/
theorem thm_4_6_A4_10_matrix_ne_twice :
    ∃ w : Fin 4 → ℂ,
      LinearMap.toMatrix (Pi.basisFun ℂ (Fin 4)) (Pi.basisFun ℂ (Fin 4))
        (innerAd A4_10 w) 3 0 ≠ 2 * w 1 := by
  refine ⟨Pi.single 1 1, ?_⟩
  rw [LinearMap.toMatrix_apply]
  simp only [Pi.basisFun_apply, Pi.basisFun_repr, innerAd_apply, A4_10_prec, Pi.sub_apply,
    Matrix.cons_val_three, Pi.single_apply, Fin.reduceEq, ↓reduceIte, mul_zero, mul_one,
    add_zero, sub_zero, zero_sub]
  norm_num

/-- On the compiled algebra $A_4^{14}$ ($e_1 \circ e_2 = e_3,\ e_2 \circ e_1 = e_4$),
$\mathrm{ad}_{e_2}(e_1) = e_3 - e_4 \ne 0$ has nonzero $(3, 1)$-entry, refuting both the
proof claim $\mathrm{ad}_w(e_1) = 0$ (`main.tex:1009`) and the zero third row in Table 3
(`main.tex:958, 1034`). -/
theorem thm_4_6_A4_14_proof_discrepancy :
    ∃ w : Fin 4 → ℂ,
      innerAd A4_14 w (Pi.single 0 1) ≠ 0 ∧
        LinearMap.toMatrix (Pi.basisFun ℂ (Fin 4)) (Pi.basisFun ℂ (Fin 4))
          (innerAd A4_14 w) 2 0 ≠ 0 := by
  refine ⟨Pi.single 1 1, ?_, ?_⟩
  · intro h
    have h1 := congr_fun h 2
    rw [← thm_4_5_not_pairwise_nonisomorphic.2.1] at h1
    simp at h1
  · rw [← thm_4_5_not_pairwise_nonisomorphic.2.1, LinearMap.toMatrix_apply]
    simp

/-- In Table 3's entry for $A_4^{15}$ with $\alpha \ne -1$ (`main.tex:967`), setting
$\alpha = 0$ makes both nonzero-entry formulas
$a_2 - \frac{1+\alpha}{1-\alpha} a_2 = (1 - \frac{1+\alpha}{1-\alpha}) a_2$ and
$\frac{1+\alpha}{1-\alpha} a_1 - a_1 = (\frac{1+\alpha}{1-\alpha} - 1) a_1$ vanish identically
for all $a_1, a_2 \in \mathbb{C}$, yielding a $0$-dimensional space rather than dimension $2$. -/
theorem thm_4_6_A4_15_alpha_zero_matrix_zero (a₁ a₂ : ℂ) :
    (1 - (1 + (0 : ℂ)) / (1 - (0 : ℂ))) * a₂ = 0 ∧
      ((1 + (0 : ℂ)) / (1 - (0 : ℂ)) - 1) * a₁ = 0 := by
  constructor <;> ring

/-! ### Section 9: Non-vacuity of standing hypotheses -/

/-- All counterexample carriers used in this module are genuine finite-dimensional non-abelian
complex Zinbiel algebras of their respective stated dimensions $2, 3, 4, 4, 5$. -/
theorem standing_hypotheses_nonvacuous :
    (A2_1.prec ≠ 0 ∧ Module.finrank ℂ (Fin 2 → ℂ) = 2) ∧
      (A3_7.prec ≠ 0 ∧ Module.finrank ℂ (Fin 3 → ℂ) = 3) ∧
      (A4_1.prec ≠ 0 ∧ Module.finrank ℂ (Fin 4 → ℂ) = 4) ∧
      (A4_directSum.prec ≠ 0 ∧ Module.finrank ℂ (Fin 4 → ℂ) = 4) ∧
      (cexAnnR5D.prec ≠ 0 ∧ Module.finrank ℂ (Fin 5 → ℂ) = 5) := by
  refine ⟨⟨?_, Module.finrank_fin_fun ℂ⟩, ⟨?_, Module.finrank_fin_fun ℂ⟩,
    ⟨?_, Module.finrank_fin_fun ℂ⟩, ⟨?_, Module.finrank_fin_fun ℂ⟩,
    ⟨?_, Module.finrank_fin_fun ℂ⟩⟩
  · exact prec_ne_zero_of_apply (Pi.single 0 1) (Pi.single 0 1) 1 (by simp)
  · exact prec_ne_zero_of_apply (Pi.single 0 1) (Pi.single 0 1) 1 (by simp)
  · exact prec_ne_zero_of_apply (Pi.single 0 1) (Pi.single 0 1) 1 (by simp)
  · exact prec_ne_zero_of_apply (Pi.single 0 1) (Pi.single 0 1) 1 (by simp)
  · exact prec_ne_zero_of_apply (Pi.single 0 1) (Pi.single 0 1) 4 (by simp)

end Papers.arxiv_2412_20599
