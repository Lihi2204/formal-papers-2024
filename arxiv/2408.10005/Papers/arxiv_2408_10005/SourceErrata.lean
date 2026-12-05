module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Pan, Hao Chen, Hongwei Liu, Shengwei
   Liu, "Optimal Few-GHW Linear Codes and Their Subcode Support Weight Distributions",
   arXiv:2408.10005 (v1), https://arxiv.org/abs/2408.10005. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_10005/README.md.
-/

public import Papers.arxiv_2408_10005.ModifiedSimplexRGriesmerSSWD
public import Papers.arxiv_2408_10005.ModifiedSolomonStifflerSSWD
public import Papers.arxiv_2408_10005.SimplexComplementGRSSSWD

/-!
# Formalization Notes Counterexamples on Genuine Paper Codes (`arXiv:2408.10005v1`)

This module provides self-contained, machine-checked witnesses on the paper's actual linear code
carriers (satisfying all standing and local parameter hypotheses of `arXiv:2408.10005v1`) for each
source discrepancy documented in `README.md#formalization-notes`:

1. **`erratum_remark38_card_Z`** (`main.tex` line 825, Remark 3.8): claims
   $|\mathbf{Z}(q, m_{r,j})| < 2$ when $1 \le s \le q - 1$, whereas on `example310C1`
   ($q = 3, s = 2, t = 1, k = 4, r = 2, j = 33$, $u = \mathrm{example310U1}$),
   `modifiedSimplex2Z 3 2 1 4 2 33 example310U1 = {![0, 0], ![1, 1]}` has cardinality $2$.
2. **`erratum_thm42c_proof_witness_subspace`** (`main.tex` lines 1177–1181, proof of
   Theorem 4.2(c)): for $q = 2, u_2 = 3, u_3 = 4, k = 6, r = 1$ ($1 = u_1 \le r < u_2 < u_3 < k$
   and $u_2 + u_3 \le k + 1$), the proof's coordinate subspace
   $V_r^\perp = \mathrm{span}\{\mathbf{e}_0, \mathbf{e}_2, \mathbf{e}_3, \mathbf{e}_4,
   \mathbf{e}_5\}$ contains $U_3 = \mathrm{span}\{\mathbf{e}_0, \mathbf{e}_3, \mathbf{e}_4,
   \mathbf{e}_5\}$, so $\dim(U_3 \sqcap V_r^\perp) = 4 \neq 3 = u_3 - r$ and
   $n - m_G(V_r^\perp) = 28 \neq 20 = d_1(C)$.
3. **`erratum_thm42ab_caseIV_table`** (`main.tex` line 1160, proof table of Theorem 4.2(a)–(b)):
   for $q = 2, u_2 = 2, u_3 = 3, k = 5$ (`modifiedSolomonStifflerCode (ZMod 2) 2 3 5` and
   `example45C1`), the weight-$12$ ($d + q^{u_2 - 1}$) multiplicity is
   $2^{5 - 2} - 2^{5 - 2 - 3 + 1} = 6$, whereas the Case IV proof table prints
   $q^{k - u_2} - q^{k - u_2 - u_3 + 1} - 1 = 5$.
4. **`erratum_remark43_card_Z`** (`main.tex` line 1266, Remark 4.3): claims
   $|\mathbf{Z}(q, m_{r,j})| < 2$ when $q \ge 4$, whereas for $q = 5, u_2 = 2, u_3 = 3, k = 5,
   r = 2, j = 715$ (`modifiedSolomonStifflerCode (ZMod 5) 2 3 5`),
   `modifiedSolomonStifflerZ 5 2 3 5 2 715 = {(0, 0, 1), (1, 1, 1)}` has cardinality $2$.
5. **`erratum_example45_table3_C2`** (`main.tex` line 1348, Example 4.5 / Table 3): on the
   $[14, 5, 6]_2$ code `example45C2`, $A_6^1(C_2) = 7 \neq 6$.
6. **`erratum_thm51b_exponent_and_cutoff`** (`main.tex` lines 1383–1385 and 1424–1426,
   Theorem 5.1(b)): on `example53C1` ($q = 3, k = 3, m = 3$, $[10, 3, 6]_3$), the printed shift
   $(q^k - q^r)/(q - 1) - m$ equals $9$ at $r = 1$, predicting $A_6^1(C_1) = 0$ whereas
   $A_6^1(C_1) = 4$; and at $r = 2, j = 9$, the printed third-branch cutoff
   $(q^k - q^r)/(q - 1) - m + k - 1 = 8 < 9 \le 13$ predicts $A_9^2(C_1) = 0$ whereas
   $A_9^2(C_1) = 10$.
7. **`erratum_thm51d_zero_weight`** (`main.tex` lines 1389–1391, Theorem 5.1(d)): on `example53C1`,
   $j = 0$ lies outside $[3^{3 - 1} - 3, 3^{3 - 1} + 3 - 3 - 1] = [6, 8]$, where the `"otherwise
   A_j(C) = 0"` clause predicts $0$, whereas $A_0(C_1) = 1$.
8. **`erratum_cor52a_overlap` and `erratum_cor52b_shift`** (`main.tex` lines 1482–1496 and
   1514–1521, Corollary 5.2(a)–(b)): on `example53C1` ($n = 10$), $j = n - 1 = 9$ satisfies
   $1 \le j \le n - 1$ yet $A_9^2(C_1) = 10 \neq 0$; on `example53C2` ($q = 5, k = 4, m = 5$),
   the proof shift $q^{k - 2}(q - 1) - m = 95$ gives $A_{95}^2(C_2) = 0 \neq 661 = A_{145}^2(C_2)$;
   and on `simplexComplementGRSCode (ZMod 5) 5 example53Gamma2` ($q = 5, k = 5, m = 5$), the
   statement shift $q^{k - 2}(q + 1) - m = 745$ gives $A_{745}^3(C) = 0$ whereas $A_{770}^3(C) > 0$.

## Main declarations

* `Papers.arxiv_2408_10005.erratum_remark38_card_Z`
* `Papers.arxiv_2408_10005.erratum_thm42c_proof_witness_subspace`
* `Papers.arxiv_2408_10005.erratum_thm42ab_caseIV_table`
* `Papers.arxiv_2408_10005.erratum_remark43_card_Z`
* `Papers.arxiv_2408_10005.erratum_example45_table3_C2`
* `Papers.arxiv_2408_10005.erratum_thm51b_exponent_and_cutoff`
* `Papers.arxiv_2408_10005.erratum_thm51d_zero_weight`
* `Papers.arxiv_2408_10005.erratum_cor52a_overlap`
* `Papers.arxiv_2408_10005.erratum_cor52b_shift`

## Source correspondence

* `main.tex` (`arXiv:2408.10005v1`), Sections 3.2, 4, and 5.
* `README.md#formalization-notes`, Errata 1–8.
-/

@[expose] public section

open Finset Function Matrix InformationTheory TauCeti

namespace Papers.arxiv_2408_10005

section ErrataWitnesses

local instance instFactPrimeFiveErrata : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Counterexample for `modifiedSimplex2Z` at `q = Fintype.card (ZMod 3) = 3`, `s = 2`, `t = 1`,
`k = 4`, `r = 2`, `j = 33`, and `u = example310U1`: `1 ≤ s ≤ q - 1` holds, yet `![0, 0]` and
`![1, 1]` are distinct elements of `modifiedSimplex2Z 3 2 1 4 2 33 example310U1`, giving
cardinality `2` (so `< 2` fails) while `subcodeSupportWeightDist example310C1 2 33 = 93`. -/
theorem erratum_remark38_card_Z :
    let Z := modifiedSimplex2Z (Fintype.card (ZMod 3)) 2 1 4 2 33 example310U1
    (1 ≤ 2 ∧ 2 ≤ Fintype.card (ZMod 3) - 1) ∧
      (![0, 0] : Fin 2 → ℕ) ∈ Z ∧ (![1, 1] : Fin 2 → ℕ) ∈ Z ∧
      (![0, 0] : Fin 2 → ℕ) ≠ ![1, 1] ∧
      Z.card = 2 ∧ ¬ Z.card < 2 ∧ subcodeSupportWeightDist example310C1 2 33 = 93 := by
  intro Z
  have h1 : (![0, 0] : Fin 2 → ℕ) ∈ Z := by
    dsimp only [Z]; rw [ZMod.card]; decide
  have h2 : (![1, 1] : Fin 2 → ℕ) ∈ Z := by
    dsimp only [Z]; rw [ZMod.card]; decide
  have hcard : Z.card = 2 := by
    dsimp only [Z]; rw [ZMod.card]; decide
  exact ⟨by rw [ZMod.card]; decide, h1, h2, by decide, hcard, by omega,
    example310_table2_C1.2.1.1 (33, 93) (by decide)⟩

/-- Counterexample for the coordinate witness subspace on
`modifiedSolomonStifflerCode (ZMod 2) 3 4 6` at `r = 1`:
`V_⊥ = coordSubspace (ZMod 2) 6 {i | i = 0 ∨ 2 ≤ i}` has `finrank = 5 = 6 - 1`, yet
`mssSubspace3 (ZMod 2) 4 6 ⊓ V_⊥` has `finrank = 4 ≠ 4 - 1`, and
`n - colMemSubspaceCount G V_⊥ = 28 ≠ 20 = generalizedHammingWeight C 1`. -/
theorem erratum_thm42c_proof_witness_subspace :
    let S_perp : Finset (Fin 6) := Finset.univ.filter fun i : Fin 6 ↦ i.1 = 0 ∨ 2 ≤ i.1
    let V_perp : Submodule (ZMod 2) (Fin 6 → ZMod 2) := coordSubspace (ZMod 2) 6 S_perp
    let G := modifiedSolomonStifflerGen (ZMod 2) 3 4 6
    let C := modifiedSolomonStifflerCode (ZMod 2) 3 4 6
    Module.finrank (ZMod 2) V_perp = 6 - 1 ∧
      Module.finrank (ZMod 2) ↥(mssSubspace3 (ZMod 2) 4 6 ⊓ V_perp) = 4 ∧
      Module.finrank (ZMod 2) ↥(mssSubspace3 (ZMod 2) 4 6 ⊓ V_perp) ≠ 4 - 1 ∧
      Fintype.card (ModifiedSolomonStifflerIdx (ZMod 2) 3 4 6) -
        colMemSubspaceCount G V_perp = 28 ∧
      generalizedHammingWeight C 1 = 20 ∧
      Fintype.card (ModifiedSolomonStifflerIdx (ZMod 2) 3 4 6) -
        colMemSubspaceCount G V_perp ≠ generalizedHammingWeight C 1 := by
  intro S_perp V_perp G C
  have hdimV : Module.finrank (ZMod 2) V_perp = 5 := by
    rw [finrank_coordSubspace]; decide
  have hdim1 : Module.finrank (ZMod 2) ↥(mssSubspace1 (ZMod 2) 6 ⊓ V_perp) = 1 := by
    rw [mssSubspace1_def, coordSubspace_inf, finrank_coordSubspace]; decide
  have hdim2 : Module.finrank (ZMod 2) ↥(mssSubspace2 (ZMod 2) 3 6 ⊓ V_perp) = 2 := by
    rw [mssSubspace2_def, coordSubspace_inf, finrank_coordSubspace]; decide
  have hdim3 : Module.finrank (ZMod 2) ↥(mssSubspace3 (ZMod 2) 4 6 ⊓ V_perp) = 4 := by
    rw [mssSubspace3_def, coordSubspace_inf, finrank_coordSubspace]; decide
  have hcard : Fintype.card (ModifiedSolomonStifflerIdx (ZMod 2) 3 4 6) = 42 := by
    rw [card_modifiedSolomonStifflerIdx (ZMod 2) (by decide) (by decide) (by decide)
      (by decide) (by decide), ZMod.card]; decide
  have hcol : colMemSubspaceCount G V_perp = 14 := by
    rw [colMemSubspaceCount_modifiedSolomonStifflerGen (by decide) (by decide) (by decide) V_perp,
      hdimV, hdim1, hdim2, hdim3, ZMod.card]; decide
  have hghw : generalizedHammingWeight C 1 = 20 := by
    rw [generalizedHammingWeight_modifiedSolomonStifflerCode (ZMod 2) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), ZMod.card]; decide
  exact ⟨hdimV, hdim3, by omega, by omega, hghw, by omega⟩

/-- Counterexample for the Case IV multiplicity formula on
`modifiedSolomonStifflerCode (ZMod 2) 2 3 5` and `example45C1`: at weight `12 = d + 2 ^ (u₂ - 1)`,
the true multiplicity is `6`, not `2 ^ (5 - 2) - 2 ^ (5 - 2 - 3 + 1) - 1 = 5`. -/
theorem erratum_thm42ab_caseIV_table :
    let C := modifiedSolomonStifflerCode (ZMod 2) 2 3 5
    (C : Set (ModifiedSolomonStifflerIdx (ZMod 2) 2 3 5 → ZMod 2)).weightDistribution 12 = 6 ∧
      (example45C1 : Set (Fin 22 → ZMod 2)).weightDistribution 12 = 6 ∧
      (C : Set (ModifiedSolomonStifflerIdx (ZMod 2) 2 3 5 → ZMod 2)).weightDistribution 12 ≠
        2 ^ (5 - 2) - 2 ^ (5 - 2 - 3 + 1) - 1 := by
  intro C
  have hC : (C : Set (ModifiedSolomonStifflerIdx (ZMod 2) 2 3 5 → ZMod 2)).weightDistribution 12 =
      6 := by
    have h := weightDistribution_modifiedSolomonStifflerCode_lt (ZMod 2) (u₂ := 2) (u₃ := 3)
      (k := 5) (w := 12) (by decide) (by decide) (by decide) (by decide)
    dsimp only at h; rw [ZMod.card] at h; exact h
  have hC1 : (example45C1 : Set (Fin 22 → ZMod 2)).weightDistribution 12 = 6 := by
    rw [InformationTheory.weightDistribution_eq_sub_one_mul_subcodeSupportWeightDist_one
      example45C1 (by decide : 1 ≤ 12), ZMod.card,
      example45_C1_parameters_and_table3.2.2.2.2.2.1 12]
    decide
  exact ⟨hC, hC1, by rw [hC]; decide⟩

/-- Counterexample for `modifiedSolomonStifflerZ` at `q = Fintype.card (ZMod 5) = 5`, `u₂ = 2`,
`u₃ = 3`, `k = 5`, `r = 2`, and `j = 715`: `4 ≤ q` holds, yet `(0, 0, 1)` and `(1, 1, 1)` are
distinct elements of `modifiedSolomonStifflerZ 5 2 3 5 2 715`, giving cardinality `2` (so `< 2`
fails) with positive `2`-SSWD on `modifiedSolomonStifflerCode (ZMod 5) 2 3 5`. -/
theorem erratum_remark43_card_Z :
    let Z := modifiedSolomonStifflerZ (Fintype.card (ZMod 5)) 2 3 5 2 715
    4 ≤ Fintype.card (ZMod 5) ∧
      (0, 0, 1) ∈ Z ∧ (1, 1, 1) ∈ Z ∧ (0, 0, 1) ≠ (1, 1, 1) ∧
      Z.card = 2 ∧ ¬ Z.card < 2 ∧
      0 < subcodeSupportWeightDist (modifiedSolomonStifflerCode (ZMod 5) 2 3 5) 2 715 := by
  intro Z
  have h001 : (0, 0, 1) ∈ Z := by dsimp only [Z]; rw [ZMod.card]; decide
  have h111 : (1, 1, 1) ∈ Z := by dsimp only [Z]; rw [ZMod.card]; decide
  have hcard : Z.card = 2 := by dsimp only [Z]; rw [ZMod.card]; decide
  have hsswd :
      0 < subcodeSupportWeightDist (modifiedSolomonStifflerCode (ZMod 5) 2 3 5) 2 715 := by
    rw [subcodeSupportWeightDist_modifiedSolomonStifflerCode (ZMod 5) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), ZMod.card]
    decide
  exact ⟨by rw [ZMod.card]; decide, h001, h111, by decide, hcard, by omega, hsswd⟩

/-- Witness on the `[14, 5, 6]_2` code `example45C2`: `subcodeSupportWeightDist example45C2 1 6 = 7`
(and `weightDistribution 6 = 7`), rather than `6`. -/
theorem erratum_example45_table3_C2 :
    subcodeSupportWeightDist example45C2 1 6 = 7 ∧
      subcodeSupportWeightDist example45C2 1 6 ≠ 6 ∧
      (example45C2 : Set (Fin 14 → ZMod 2)).weightDistribution 6 = 7 := by
  obtain ⟨h7, hne⟩ := example45_C2_sswd_one_six_erratum
  refine ⟨h7, hne, ?_⟩
  rw [InformationTheory.weightDistribution_eq_sub_one_mul_subcodeSupportWeightDist_one
    example45C2 (by decide : 1 ≤ 6), ZMod.card, h7]

/-- Counterexample on the `[10, 3, 6]_3` code `example53C1` (`q = 3, k = 3, m = 3`): the shifted
cutoff formula with `(q ^ k - q ^ r) / (q - 1) - m` gives `6 < 9` at `r = 1` while
`A_6^1(C₁) = 4 ≠ 0`, and at `r = 2, j = 9` gives `(3 ^ 3 - 3 ^ 2) / 2 - 3 + 3 - 1 = 8 < 9 ≤ 13`
while `A_9^2(C₁) = 10 ≠ 0`. -/
theorem erratum_thm51b_exponent_and_cutoff :
    (6 < (3 ^ 3 - 3 ^ 1) / (3 - 1) - 3 ∧
      subcodeSupportWeightDist example53C1 1 6 = 4 ∧
      subcodeSupportWeightDist example53C1 1 6 ≠ 0) ∧
    ((3 ^ 3 - 3 ^ 2) / (3 - 1) - 3 + 3 - 1 < 9 ∧ 9 ≤ (3 ^ 3 - 1) / (3 - 1) ∧
      subcodeSupportWeightDist example53C1 2 9 = 10 ∧
      subcodeSupportWeightDist example53C1 2 9 ≠ 0) := by
  have h1 : subcodeSupportWeightDist example53C1 1 6 = 4 := example53_C1_table4.2.2.2.2.2.2.1.1
  have h2 : subcodeSupportWeightDist example53C1 2 9 = 10 := example53_C1_table4.2.2.2.2.2.2.2.1.1
  exact ⟨⟨by decide, h1, by omega⟩, ⟨by decide, by decide, h2, by omega⟩⟩

/-- Witness on `example53C1` (`q = 3, k = 3, m = 3`): weight `j = 0` satisfies
`0 < 3 ^ (3 - 1) - 3 = 6`, while `weightDistribution` at `0` equals `1 ≠ 0`. -/
theorem erratum_thm51d_zero_weight :
    0 < 3 ^ (3 - 1) - 3 ∧
      Set.weightDistribution
        (example53C1 : Set (SimplexComplementGRSIdx (ZMod 3) 3 example53Gamma1 → ZMod 3)) 0 = 1 ∧
      Set.weightDistribution
        (example53C1 : Set (SimplexComplementGRSIdx (ZMod 3) 3 example53Gamma1 → ZMod 3)) 0 ≠ 0 :=
  have h0 : Set.weightDistribution
      (example53C1 : Set (SimplexComplementGRSIdx (ZMod 3) 3 example53Gamma1 → ZMod 3)) 0 = 1 :=
    Set.weightDistribution_zero example53C1.zero_mem
  ⟨by decide, h0, by rw [h0]; exact one_ne_zero⟩

/-- Boundary overlap witness on `example53C1` (`q = 3, k = 3, m = 3, n = 10`): weight `j = n - 1
= 9` satisfies `1 ≤ n - 1 ≤ n - 1` yet `A_9^2(C₁) = 10 ≠ 0`. -/
theorem erratum_cor52a_overlap :
    let n := Fintype.card (SimplexComplementGRSIdx (ZMod 3) 3 example53Gamma1)
    n = 10 ∧ 1 ≤ n - 1 ∧ n - 1 ≤ n - 1 ∧
      subcodeSupportWeightDist example53C1 (3 - 1) (n - 1) = 10 ∧
      subcodeSupportWeightDist example53C1 (3 - 1) (n - 1) ≠ 0 := by
  intro n
  have hn : n = 10 := example53_C1_table4.1
  have h9 : subcodeSupportWeightDist example53C1 2 9 = 10 := example53_C1_table4.2.2.2.2.2.2.2.1.1
  dsimp only [n] at hn ⊢
  rw [hn]
  exact ⟨rfl, by decide, le_rfl, h9, by rw [h9]; decide⟩

/-- Weight-shift counterexamples for `r = k - 2` on `example53C2` (`q = 5, k = 4, m = 5`) and
`simplexComplementGRSCode (ZMod 5) 5 example53Gamma2` (`q = 5, k = 5, m = 5`): the shifts
`q ^ (k - 2) * (q - 1) - m = 95` and `q ^ (k - 2) * (q + 1) - m = 745` have vanishing SSWD
counts, whereas the true base weights are `145` (`661`) and `770` (`19536`). -/
theorem erratum_cor52b_shift :
    let C5 := simplexComplementGRSCode (ZMod 5) 5 example53Gamma2
    (5 ^ (4 - 2) * (5 - 1) - 5 = 95 ∧
      subcodeSupportWeightDist example53C2 (4 - 2) 95 = 0 ∧
      subcodeSupportWeightDist example53C2 (4 - 2) 145 = 661) ∧
    (5 ^ (5 - 2) * (5 + 1) - 5 = 745 ∧
      (5 ^ 5 - 5 ^ 2) / (5 - 1) - 5 = 770 ∧
      subcodeSupportWeightDist C5 (5 - 2) 745 = 0 ∧
      subcodeSupportWeightDist C5 (5 - 2) 770 = 19536) := by
  intro C5
  have h95 : subcodeSupportWeightDist example53C2 2 95 = 0 :=
    example53_C2_table4.2.2.2.2.2.2.2.1.2.2.2 95 (by decide)
  have h145 : subcodeSupportWeightDist example53C2 2 145 = 661 :=
    example53_C2_table4.2.2.2.2.2.2.2.1.1
  have hC5 : ∀ j, subcodeSupportWeightDist C5 3 j =
      if j = 770 then 19536 else if j = 771 then 760 else if j = 772 then 10 else 0 := fun j ↦ by
    have h := subcodeSupportWeightDist_simplexComplementGRSCode_finrank_sub_two (F := ZMod 5)
      (k := 5) (m := 5) (by decide) le_rfl (by decide) example53Gamma2_injective j
    rw [ZMod.card] at h
    change subcodeSupportWeightDist C5 3 j =
      if j = (5 ^ 5 - 5 ^ 2) / (5 - 1) - 5 then
        qBinom 5 5 2 + Nat.choose 5 2 - 5 * qBinom 5 (5 - 1) 1
      else if j = (5 ^ 5 - 5 ^ 2) / (5 - 1) - 5 + 1 then
        5 * (qBinom 5 (5 - 1) 1 + 1 - 5)
      else if j = (5 ^ 5 - 5 ^ 2) / (5 - 1) - 5 + 2 then Nat.choose 5 2 else 0 at h
    have hb : (5 ^ 5 - 5 ^ 2) / (5 - 1) - 5 = 770 := by decide
    have hc1 : qBinom 5 5 2 + Nat.choose 5 2 - 5 * qBinom 5 (5 - 1) 1 = 19536 := by decide
    have hc2 : 5 * (qBinom 5 (5 - 1) 1 + 1 - 5) = 760 := by decide
    have hc3 : Nat.choose 5 2 = 10 := by decide
    rw [hb, hc1, hc2, hc3] at h; exact h
  exact ⟨⟨by decide, h95, h145⟩, ⟨by decide, by decide, by simp [hC5], by simp [hC5]⟩⟩

end ErrataWitnesses

end Papers.arxiv_2408_10005
