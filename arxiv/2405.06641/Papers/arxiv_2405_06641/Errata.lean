module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Srivathsa Acharya, P. Vijay Kumar, and
Viveck R. Cadambe, "On Existence of Latency Optimal Uncoded Storage Schemes in Geo-Distributed
Data Storage Systems", arXiv:2405.06641 (v1), https://arxiv.org/abs/2405.06641v1. Original paper
copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2405_06641.AWSExample
public import Papers.arxiv_2405_06641.Examples
public import Papers.arxiv_2405_06641.OptimalStorage
public import Papers.arxiv_2405_06641.Recovery

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# Compiled-TeX Source Discrepancy Witnesses

Machine-checked witnesses (under standard Lean axioms on the canonical carriers of this
formalization) for the four repairable typographical and algebraic discrepancies present in
the compiled LaTeX source `LatencyOptimalUncodedStorageArXiv.tex`
(`arXiv:2405.06641v1`). Each discrepancy is documented in `Papers/arxiv_2405_06641/README.md`
(`## Formalization Notes`) and repaired in the corresponding main modules.

## Main declarations

- `Papers.arxiv_2405_06641.erratum_one_based_averageLatency_lowerBound_false`: witnesses that the
  literal 1-based sum $\frac{1}{kn} \sum_{i} \sum_{j=1}^{k} \lambda_j^{(i)}$ printed in
  Proposition 1 (`eq_avg_bound`, L286/L772) and Proposition 3 (`eq_opt_uncoded`, L401/L802) fails on
  `eg2Network` and `eg2UncodedScheme`, whereas the 0-based sum $\sum_{j=0}^{k-1} \lambda_j^{(i)}$
  proved in Appendices A–B holds.
- `Papers.arxiv_2405_06641.awsRawTableRTT`,
  `Papers.arxiv_2405_06641.erratum_aws_fig5_table_asymmetric`: witnesses that the raw RTT table
  printed in Section V Figure 5 (`fig:awsdc`, L601–614) violates the standing symmetry assumption
  $\tau(i, j) = \tau(j, i)$ (L228) at the `(Mumbai, California)` and `(Ireland, California)` entries
  and conflicts with Figure 6(a) (`aws_k4_bng.png`) unless California's row is symmetrized to match
  the upper triangle (`awsRTT`).
- `Papers.arxiv_2405_06641.erratum_appendix_e_duplicate_missingFile`: witnesses on the paper's own
  Section V AWS Table II code that two distinct receive nodes (`California = 4` and `Oregon = 5`) of
  coded node `Seoul = 0` share the same missing file `W_1` (`0`), so node `California` cannot
  collect `{W_{\mu(j)} : j ∈ {t} ∪ R(t), j ≠ r}` uncoded as written in Appendix E (L842–845); the
  repaired formula over `S \ {μ(r)}` is proved in `binaryStorageCode_decode_missingFile`.
- `Papers.arxiv_2405_06641.erratum_appendix_f_parityCheck_product_ne_one`,
  `Papers.arxiv_2405_06641.erratum_appendix_f_witness_two_one`: witnesses that for any generator
  matrix `G` and parity-check matrix `H` (`TauCeti.LinearCode.IsParityCheckMatrix`),
  $G H^T = 0 \ne I$ (contrary to the misprint $G H^T = I_{k \times (n-k)}$ in Appendix F L859),
  together with a concrete non-vacuous $(n = 2, k = 1)$ witness over $\mathbb{F}_2$.

## Source correspondence

- **Proposition 1 (`eq_avg_bound`, L286, L772) & Proposition 3 (`eq_opt_uncoded`, L401, L802)**:
  `erratum_one_based_averageLatency_lowerBound_false`.
- **Section V Figure 5 (`fig:awsdc`, L601–614)**: `awsRawTableRTT`,
  `erratum_aws_fig5_table_asymmetric`.
- **Appendix E (`app:binary code`, L842–845)**: `erratum_appendix_e_duplicate_missingFile`.
- **Appendix F (`recovery`, L859)**: `erratum_appendix_f_parityCheck_product_ne_one`,
  `erratum_appendix_f_witness_two_one`.
-/

public section

namespace Papers.arxiv_2405_06641

/-! ### Erratum 1: 1-Based Index Misprint in Propositions 1 and 3 -/

private lemma eg2Network_sortedRTT_eq (i : Fin 4) (m : Fin 4) :
    eg2Network.sortedRTT i m =
      (![![0, 2, 2, 6],
         ![0, 2, 3, 5],
         ![0, 5, 5, 6],
         ![0, 2, 3, 5]] : Fin 4 → Fin 4 → ℝ) i m := by
  have hle : ∀ L : ℝ, eg2Network.sortedRTT i m ≤ L ↔
      m.val < (Finset.univ.filter fun u : Fin 4 ↦ eg2Network.rtt u i ≤ L).card :=
    fun L ↦ (eg2Network.lt_card_rtt_le_iff_sortedRTT_le i m L).symm
  have hval :
      ∀ (v : ℝ),
        m.val < (Finset.univ.filter fun u : Fin 4 ↦ eg2Network.rtt u i ≤ v).card →
        ¬ (m.val < (Finset.univ.filter fun u : Fin 4 ↦ eg2Network.rtt u i ≤ v - 1).card) →
        (∀ u : Fin 4, eg2Network.rtt u i < v → eg2Network.rtt u i ≤ v - 1) →
        eg2Network.sortedRTT i m = v := by
    intro v hv1 hv2 hgap
    refine le_antisymm ((hle v).mpr hv1) ?_
    by_contra! hlt
    have hmem : ∃ u : Fin 4, eg2Network.rtt u i = eg2Network.sortedRTT i m := by
      rw [eg2Network.sortedRTT_def]
      exact ⟨Tuple.sort (fun t ↦ eg2Network.rtt t i) m, rfl⟩
    rcases hmem with ⟨u, hu⟩
    exact hv2 ((hle (v - 1)).mp (hu ▸ hgap u (hu.symm ▸ hlt)))
  have hcard :
      ∀ (P : Fin 4 → Prop) [DecidablePred P],
        (Finset.univ.filter P).card =
          (if P 0 then 1 else 0) + (if P 1 then 1 else 0) +
          (if P 2 then 1 else 0) + (if P 3 then 1 else 0) := by
    intro P _
    rw [Finset.card_filter, Fin.sum_univ_four]
  fin_cases i <;> fin_cases m <;>
    (apply hval
     · simp only [eg2Network_rtt_def]; rw [hcard]; simp only [eg2RTT_def]; norm_num
     · simp only [eg2Network_rtt_def]; rw [hcard]; simp only [eg2RTT_def]; norm_num
     · intro u; fin_cases u <;> norm_num [eg2RTT_def])

/-- Counterexample to the literal 1-based sum $\frac{1}{kn} \sum_i \sum_{j=1}^{k} \lambda_j^{(i)}$
printed in Proposition 1 (`eq_avg_bound`, L286/L772) and Proposition 3 (`eq_opt_uncoded`,
L401/L802): on Example 2 (`eg2Network`, $n = 4, k = 3$), the admissible uncoded scheme
`eg2UncodedScheme` achieves average latency `2`, strictly below the 1-based sum `23 / 6`. The
repaired 0-based lower bound $\frac{1}{kn} \sum_i \sum_{j=0}^{k-1} \lambda_j^{(i)}$ (matching
Appendices A–B) is proved in `StorageNetwork.averageLatencyLowerBound_le_averageLatency` and
`IsAdmissibleUncoded.averageLatency_eq_lowerBound`. -/
theorem erratum_one_based_averageLatency_lowerBound_false :
    let C := eg2UncodedScheme.toLinearStorageCode (ZMod 2) eg2UncodedScheme_surjective
    eg2Network.averageLatency C = 2 ∧
      ((3 : ℝ) * 4)⁻¹ *
        ∑ i : Fin 4, ∑ j : Fin 3, eg2Network.sortedRTT i ⟨j.val + 1, by omega⟩ = 23 / 6 ∧
      eg2Network.averageLatency C <
        ((3 : ℝ) * 4)⁻¹ *
          ∑ i : Fin 4, ∑ j : Fin 3, eg2Network.sortedRTT i ⟨j.val + 1, by omega⟩ := by
  dsimp only
  have havg :
      eg2Network.averageLatency
          (eg2UncodedScheme.toLinearStorageCode (ZMod 2) eg2UncodedScheme_surjective) = 2 := by
    rw [eg2UncodedScheme_averageLatency_eq_lowerBound (ZMod 2),
      eg2Network.averageLatencyLowerBound_def, Fin.sum_univ_four]
    simp only [Fin.sum_univ_three]
    simp only [eg2Network_sortedRTT_eq]
    norm_num
  have h1based :
      ((3 : ℝ) * 4)⁻¹ *
        ∑ i : Fin 4, ∑ j : Fin 3, eg2Network.sortedRTT i ⟨j.val + 1, by omega⟩ = 23 / 6 := by
    rw [Fin.sum_univ_four]
    simp only [Fin.sum_univ_three]
    simp only [eg2Network_sortedRTT_eq]
    norm_num
  refine ⟨havg, h1based, ?_⟩
  rw [havg, h1based]
  norm_num

/-! ### Erratum 2: Asymmetric AWS RTT Table in Section V Figure 5 -/

/-- Literal transcription of the 6-node AWS RTT table printed in Section V Figure 5 (`fig:awsdc`,
L601–614), retaining the asymmetric California row `[138, 138, 230, 146, 0, 22]`. -/
def awsRawTableRTT : Fin 6 → Fin 6 → ℝ :=
  ![![0, 120, 230, 240, 138, 126],
    ![120, 0, 121, 113, 228, 220],
    ![230, 121, 0, 13, 138, 126],
    ![240, 113, 13, 0, 146, 137],
    ![138, 138, 230, 146, 0, 22],
    ![126, 220, 126, 137, 22, 0]]

/-- Definitional expansion of `awsRawTableRTT`. -/
theorem awsRawTableRTT_def :
    awsRawTableRTT =
      ![![0, 120, 230, 240, 138, 126],
        ![120, 0, 121, 113, 228, 220],
        ![230, 121, 0, 13, 138, 126],
        ![240, 113, 13, 0, 146, 137],
        ![138, 138, 230, 146, 0, 22],
        ![126, 220, 126, 137, 22, 0]] := by
  rfl

/-- Witness that the literal Figure 5 AWS RTT table (`fig:awsdc`, L601–614) violates the standing
symmetry assumption $\tau(i, j) = \tau(j, i)$ (L228) at `(Mumbai, California)` (`228 ≠ 138`) and
`(Ireland, California)` (`138 ≠ 230`), and that reading the California row literally would place
Mumbai (`138`) strictly closer to California than Ireland (`230`), contradicting Figure 6(a)
(`awsNearestNeighbor`, where Ireland is in `inNeighbors awsNearestNeighbor 4` and Mumbai is not).
The upper-triangle symmetrization `awsRTT` uniquely restores symmetry and matches Figure 6 and
Table II. -/
theorem erratum_aws_fig5_table_asymmetric :
    awsRawTableRTT 1 4 ≠ awsRawTableRTT 4 1 ∧
      awsRawTableRTT 2 4 ≠ awsRawTableRTT 4 2 ∧
      awsRawTableRTT 4 1 < awsRawTableRTT 4 2 ∧
      (2 : Fin 6) ∈ inNeighbors awsNearestNeighbor 4 ∧
      (1 : Fin 6) ∉ inNeighbors awsNearestNeighbor 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [awsRawTableRTT]
  · norm_num [awsRawTableRTT]
  · norm_num [awsRawTableRTT]
  · rw [awsNearestNeighbor_inNeighbors]
    decide
  · rw [awsNearestNeighbor_inNeighbors]
    decide

/-! ### Erratum 3: Duplicate Missing Files in Appendix E Decoding Formula -/

/-- Witness on the paper's own Section V AWS Table II code (`awsNearestNeighbor`, `awsColoring`)
that the literal Appendix E decoding instruction (L842–845) — asking receive node `r` to collect
`{W_{μ(j)} : j ∈ {t} ∪ R(t), j ≠ r}` from its uncoded neighbors and compute
`W_{μ(t)} = X_t - ∑_{f ∈ S, f ≠ r} W_f` — fails whenever two distinct receive nodes share the same
missing file: California (`4`) and Oregon (`5`) are distinct receive nodes of coded node Seoul (`0`)
with the same missing file `W_1` (`0`), and no node in `closedInNeighborhood awsNearestNeighbor 4`
stores `W_1` uncoded. The repaired decoding identity subtracting over `S \ {μ(r)}` is proved in
`binaryStorageCode_decode_missingFile`. -/
theorem erratum_appendix_e_duplicate_missingFile :
    (4 : Fin 6) ∈ receiveNodes awsNearestNeighbor 0 ∧
      (5 : Fin 6) ∈ receiveNodes awsNearestNeighbor 0 ∧
      (4 : Fin 6) ≠ 5 ∧
      missingFile awsNearestNeighbor awsColoring 0 4 =
        missingFile awsNearestNeighbor awsColoring 0 5 ∧
      ∀ u ∈ closedInNeighborhood awsNearestNeighbor 4,
        awsColoring u ≠ some (missingFile awsNearestNeighbor awsColoring 0 5) := by
  refine ⟨?_, ?_, by decide, ?_, ?_⟩
  · rw [aws_receiveNodes_zero]
    decide
  · rw [aws_receiveNodes_zero]
    decide
  · rw [aws_missingFile_zero_four, aws_missingFile_zero_five]
  · intro u hu
    rw [aws_missingFile_zero_five]
    rw [closedInNeighborhood_def, awsNearestNeighbor_inNeighbors] at hu
    fin_cases u <;> simp_all [awsColoring_apply]

/-! ### Erratum 4: Misprint $G H^T = I_{k \times (n-k)}$ in Appendix F -/

/-- Disproof of the literal equation $G H^T = I$ printed in Appendix F (`recovery`, L859): for any
field `F`, any `k ≥ 1`, any generator matrix `G : Matrix (Fin k) (Fin n) F`, and any parity-check
matrix `H : Matrix (Fin k) (Fin n) F` of `G.generatedBy`, the product `G * H.transpose` equals `0`
and is strictly unequal to the identity matrix `1`. -/
theorem erratum_appendix_f_parityCheck_product_ne_one {n k : ℕ} [NeZero k] {F : Type*} [Field F]
    (G : Matrix (Fin k) (Fin n) F) (H : Matrix (Fin k) (Fin n) F)
    (hH : G.generatedBy.IsParityCheckMatrix H) :
    G * H.transpose = 0 ∧ G * H.transpose ≠ 1 := by
  have hzero : G * H.transpose = 0 := mul_transpose_eq_zero_of_isParityCheckMatrix hH
  refine ⟨hzero, ?_⟩
  rw [hzero]
  intro hEq
  have h00 := congr_fun (congr_fun hEq 0) 0
  simp at h00

/-- Concrete non-vacuous $(n = 2, k = 1)$ witness over $\mathbb{F}_2$ (`ZMod 2`) for
`erratum_appendix_f_parityCheck_product_ne_one`: $G = H = [1\ 1]$ satisfies `Function.Injective
G.vecMul`, `G.generatedBy.IsParityCheckMatrix H`, $G H^T = 0$, and $G H^T \ne I_1$. -/
theorem erratum_appendix_f_witness_two_one :
    let G : Matrix (Fin 1) (Fin 2) (ZMod 2) := ![![1, 1]]
    let H : Matrix (Fin 1) (Fin 2) (ZMod 2) := ![![1, 1]]
    Function.Injective G.vecMul ∧
      G.generatedBy.IsParityCheckMatrix H ∧
      G * H.transpose = 0 ∧
      G * H.transpose ≠ 1 := by
  let G : Matrix (Fin 1) (Fin 2) (ZMod 2) := ![![1, 1]]
  have hGinj : Function.Injective G.vecMul := by
    intro a b hab
    have h0 := congr_fun hab 0
    ext i
    fin_cases i
    simpa [G, Matrix.vecMul, dotProduct] using h0
  have hH : G.generatedBy.IsParityCheckMatrix G := by
    rw [TauCeti.LinearCode.isParityCheckMatrix_iff_isGeneratorMatrix_euclideanDual,
      TauCeti.LinearCode.isGeneratorMatrix_def]
    ext v
    rw [Matrix.mem_generatedBy_iff, Submodule.mem_euclideanDual]
    constructor
    · rintro ⟨a, rfl⟩ x hx
      rcases Matrix.mem_generatedBy_iff.mp hx with ⟨b, rfl⟩
      have hdot : G.vecMul b ⬝ᵥ G.vecMul a = b 0 * a 0 * (1 + 1 : ZMod 2) := by
        simp [G, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
        ring
      rw [hdot]
      have h2 : (1 + 1 : ZMod 2) = 0 := by decide
      rw [h2, mul_zero]
    · intro hv
      have hrow := hv (G.row 0) (Matrix.row_mem_generatedBy G 0)
      have hsum : v 0 + v 1 = 0 := by
        simpa [G, Matrix.row, dotProduct, Fin.sum_univ_two] using hrow
      refine ⟨fun _ ↦ v 0, ?_⟩
      ext j
      fin_cases j
      · simp [G, Matrix.vecMul, dotProduct]
      · simp only [G, Matrix.vecMul, dotProduct, Fin.sum_univ_one, Matrix.cons_val_fin_one]
        change v 0 * (1 : ZMod 2) = v 1
        rw [mul_one]
        have hchar : v 1 = -v 0 := eq_neg_of_add_eq_zero_right hsum
        rw [hchar]
        exact (CharTwo.neg_eq (v 0)).symm
  obtain ⟨hzero, hne⟩ := erratum_appendix_f_parityCheck_product_ne_one G G hH
  exact ⟨hGinj, hH, hzero, hne⟩

end Papers.arxiv_2405_06641
