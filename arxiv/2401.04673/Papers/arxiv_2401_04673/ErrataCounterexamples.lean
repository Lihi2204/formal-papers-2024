module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Blaszak, Krzysztof Marciniak,
   "Algebraic curves as a source of separable multi-Hamiltonian systems", arXiv:2401.04673 (v2),
   https://arxiv.org/abs/2401.04673, DOI: https://doi.org/10.46298/ocnmp.12861. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_04673.ExampleFour
public import Papers.arxiv_2401_04673.IntegrableCurves
public import Papers.arxiv_2401_04673.MiuraMaps

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Block-Curve Identifications and Formalized Errata Counterexamples

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module connects the
concrete curves of Section 6 (Examples 14 and 15) directly to `blockSeparationCurve`
and `shiftedBlockSeparationCurve` from `MiuraMaps.lean`, and proves compiling counterexamples
for every typographical discrepancy identified in `main.tex`
(`arXiv:2401.04673v2`) directly on the paper's canonical definitions.

## Main declarations

- **Block-curve identifications (Examples 14–15)**:
  `ex3Curve0_iff_blockSeparationCurve`, `ex3Curve1_iff_shiftedBlockSeparationCurve`,
  `ex3Curve2_iff_shiftedBlockSeparationCurve`, `ex4Curve0_iff_blockSeparationCurve`,
  `ex4Curve1_iff_shiftedBlockSeparationCurve`.
- **Inverse parameter index discrepancy (eq. (81))**:
  `erratum_mapinv_always_out_of_bounds`, `erratum_mapinv_index_counterexample`.
- **Benenti potential sign discrepancy (eqs. (32), (33), (34))**:
  `erratum_elementary_potential_sign_counterexample`, `erratum_benenti_S3_plus_sign_counterexample`.
- **Explicit example typos (eq. (91), Examples 14–15)**:
  `erratum_example3_jola2_rhs_counterexample`, `erratum_example3_X2_coeff_counterexample`,
  `erratum_example4_X1_c2_counterexample`, `erratum_example4_X2_denom_counterexample`.
-/

public section

namespace Papers.arxiv_2401_04673

open Dynamics

/-! ### 1. Block-curve identifications for the Section 6 examples -/

section BlockCurveLinks

/-- The $s = 0$ one-block curve in eq. (89) (Example 14) agrees with `blockSeparationCurve` for
$m = 1$, $n_1 = 2$, $\alpha = 2$, $\varphi_0(\lambda, \mu) = -\frac{1}{2}\lambda\mu^2 - \lambda^4$,
and $\varphi_1 = 1$. -/
theorem ex3Curve0_iff_blockSeparationCurve (h₁ h₂ c₁ c₂ lam mu : ℝ) :
    ex3Curve0 h₁ h₂ c₁ c₂ lam mu ↔
      blockSeparationCurve (m := 1) (α := 2) (fun _ ↦ 2)
        (fun l m ↦ -(1 / 2 : ℝ) * l * m ^ 2 - l ^ 4) (fun _ _ _ ↦ 1)
        lam mu (fun _ ↦ ![h₁, h₂]) (fun _ ↦ ![c₁, c₂]) = 0 := by
  rw [ex3Curve0_iff, blockSeparationCurve_apply]
  simp only [Fin.sum_univ_one, one_mul, blockPoly_apply, Fin.sum_univ_two, Fin.val_zero,
    Fin.val_one, Nat.add_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.reduceAdd,
    Nat.sub_zero]
  constructor <;> intro h <;> linarith

/-- The $s = 1$ shifted one-block curve in eq. (90) (Example 14) agrees with
`shiftedBlockSeparationCurve` for $\lambda \neq 0$. -/
theorem ex3Curve1_iff_shiftedBlockSeparationCurve {lam : ℝ} (hlam : lam ≠ 0)
    (h₁ h₂ c₁ c₂ mu : ℝ) :
    ex3Curve1 h₁ h₂ c₁ c₂ lam mu ↔
      shiftedBlockSeparationCurve (m := 1) (α := 2) (fun _ ↦ 2) 1
        (fun l m ↦ -(1 / 2 : ℝ) * l * m ^ 2 - l ^ 4) (fun _ _ _ ↦ 1)
        lam mu (fun _ ↦ ![h₁, h₂]) (fun _ ↦ ![c₁, c₂]) = 0 := by
  rw [ex3Curve1_iff, shiftedBlockSeparationCurve_apply]
  simp only [Fin.sum_univ_one, one_mul, shiftedBlockPoly_apply, Fin.sum_univ_two, Fin.val_zero,
    Fin.val_one, pow_one, Nat.not_le_of_lt Nat.zero_lt_one, ↓reduceIte, le_refl, Nat.sub_zero,
    Nat.reduceAdd, Nat.reduceSub, Matrix.cons_val_zero, Matrix.cons_val_one, pow_zero, mul_one]
  have h0 : (-(1 / 2 : ℝ) * lam * (lam * mu) ^ 2 - lam ^ 4) * lam⁻¹ =
      -(1 / 2 : ℝ) * lam ^ 2 * mu ^ 2 - lam ^ 3 := by
    have hinv : lam * lam⁻¹ = 1 := mul_inv_cancel₀ hlam
    calc (-(1 / 2 : ℝ) * lam * (lam * mu) ^ 2 - lam ^ 4) * lam⁻¹
        = -(1 / 2 : ℝ) * (lam * lam⁻¹) * lam ^ 2 * mu ^ 2 - lam ^ 3 * (lam * lam⁻¹) := by ring
      _ = -(1 / 2 : ℝ) * lam ^ 2 * mu ^ 2 - lam ^ 3 := by rw [hinv]; ring
  rw [h0]
  constructor <;> intro h <;> linarith

/-- The $s = 2$ shifted one-block curve in eq. (91) (Example 14) agrees with
`shiftedBlockSeparationCurve` for $\lambda \neq 0$. -/
theorem ex3Curve2_iff_shiftedBlockSeparationCurve {lam : ℝ} (hlam : lam ≠ 0)
    (h₁ h₂ c₁ c₂ mu : ℝ) :
    ex3Curve2 h₁ h₂ c₁ c₂ lam mu ↔
      shiftedBlockSeparationCurve (m := 1) (α := 2) (fun _ ↦ 2) 2
        (fun l m ↦ -(1 / 2 : ℝ) * l * m ^ 2 - l ^ 4) (fun _ _ _ ↦ 1)
        lam mu (fun _ ↦ ![h₁, h₂]) (fun _ ↦ ![c₁, c₂]) = 0 := by
  rw [ex3Curve2_iff, shiftedBlockSeparationCurve_apply]
  simp only [Fin.sum_univ_one, one_mul, shiftedBlockPoly_apply, Fin.sum_univ_two, Fin.val_zero,
    Fin.val_one, show ¬ (2 ≤ (0 : ℕ)) by omega, show ¬ (2 ≤ (1 : ℕ)) by omega, ↓reduceIte,
    Nat.sub_zero, Nat.reduceSub, pow_one, Matrix.cons_val_zero, Matrix.cons_val_one, pow_zero,
    mul_one]
  have h0 : (-(1 / 2 : ℝ) * lam * (lam ^ 2 * mu) ^ 2 - lam ^ 4) * (lam ^ 2)⁻¹ =
      -(1 / 2 : ℝ) * lam ^ 3 * mu ^ 2 - lam ^ 2 := by
    have hinv : lam ^ 2 * (lam ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hlam)
    calc (-(1 / 2 : ℝ) * lam * (lam ^ 2 * mu) ^ 2 - lam ^ 4) * (lam ^ 2)⁻¹
        = -(1 / 2 : ℝ) * lam ^ 3 * (lam ^ 2 * (lam ^ 2)⁻¹) * mu ^ 2 -
            lam ^ 2 * (lam ^ 2 * (lam ^ 2)⁻¹) := by ring
      _ = -(1 / 2 : ℝ) * lam ^ 3 * mu ^ 2 - lam ^ 2 := by rw [hinv]; ring
  rw [h0]
  constructor <;> intro h <;> linarith

/-- The $s = 0$ two-block curve of Example 15 agrees with `blockSeparationCurve` for $m = 2$,
$n_1 = n_2 = 1$, $\alpha = 1$, $\varphi_0(\lambda, \mu) = -\frac{1}{2}\lambda\mu^2 - \lambda^4$,
$\varphi_1 = 1$, $\varphi_2(\lambda, \mu) = \lambda^2$, and swapped block indexing
$(h_1, h_2) = (h_1^{(2)}, h_1^{(1)})$, $(c_1, c_2) = (c_1^{(2)}, c_1^{(1)})$. -/
theorem ex4Curve0_iff_blockSeparationCurve (h₁ h₂ c₁ c₂ lam mu : ℝ) :
    ex4Curve0 h₁ h₂ c₁ c₂ lam mu ↔
      blockSeparationCurve (m := 2) (α := 1) (fun _ ↦ 1)
        (fun l m ↦ -(1 / 2 : ℝ) * l * m ^ 2 - l ^ 4)
        (fun k l _ ↦ if k = 0 then 1 else l ^ 2)
        lam mu (fun k _ ↦ if k = 0 then h₂ else h₁)
        (fun k _ ↦ if k = 0 then c₂ else c₁) = 0 := by
  have h01 : ((1 : Fin 2) = 0) ↔ False := by decide
  rw [ex4Curve0_iff, blockSeparationCurve_apply]
  simp only [Fin.sum_univ_two, Fin.sum_univ_one, Fin.val_zero, Nat.add_zero, pow_one,
    ↓reduceIte, h01, blockPoly_apply, one_mul, Nat.sub_self, pow_zero, mul_one]
  constructor <;> intro h <;> linarith

/-- The $s = 1$ shifted two-block curve of Example 15 agrees with `shiftedBlockSeparationCurve`
for $\lambda \neq 0$. -/
theorem ex4Curve1_iff_shiftedBlockSeparationCurve {lam : ℝ} (hlam : lam ≠ 0)
    (h₁ h₂ c₁ c₂ mu : ℝ) :
    ex4Curve1 h₁ h₂ c₁ c₂ lam mu ↔
      shiftedBlockSeparationCurve (m := 2) (α := 1) (fun _ ↦ 1) 1
        (fun l m ↦ -(1 / 2 : ℝ) * l * m ^ 2 - l ^ 4)
        (fun k l _ ↦ if k = 0 then 1 else l ^ 2)
        lam mu (fun k _ ↦ if k = 0 then h₂ else h₁)
        (fun k _ ↦ if k = 0 then c₂ else c₁) = 0 := by
  have h01 : ((1 : Fin 2) = 0) ↔ False := by decide
  rw [ex4Curve1_iff, shiftedBlockSeparationCurve_apply]
  simp only [Fin.sum_univ_two, Fin.sum_univ_one, Fin.val_zero,
    Nat.not_le_of_lt Nat.zero_lt_one, ↓reduceIte, h01, Nat.sub_zero, Nat.sub_self, pow_one,
    pow_zero, mul_one, shiftedBlockPoly_apply, one_mul]
  have h0 : (-(1 / 2 : ℝ) * lam * (lam * mu) ^ 2 - lam ^ 4) * lam⁻¹ =
      -(1 / 2 : ℝ) * lam ^ 2 * mu ^ 2 - lam ^ 3 := by
    have hinv : lam * lam⁻¹ = 1 := mul_inv_cancel₀ hlam
    calc (-(1 / 2 : ℝ) * lam * (lam * mu) ^ 2 - lam ^ 4) * lam⁻¹
        = -(1 / 2 : ℝ) * (lam * lam⁻¹) * lam ^ 2 * mu ^ 2 - lam ^ 3 * (lam * lam⁻¹) := by ring
      _ = -(1 / 2 : ℝ) * lam ^ 2 * mu ^ 2 - lam ^ 3 := by rw [hinv]; ring
  rw [h0]
  constructor <;> intro h <;> linarith

end BlockCurveLinks

/-! ### 2. Formalized errata counterexamples -/

section ErrataCounterexamples

/-- Universal obstruction showing that under the standing multi-block assumptions
$m \ge 2$, $1 \le \alpha \le \min_l n_l$, and $n = \sum_{l=1}^m n_l$, the printed index
$n - i + 1$ in eq. (81) strictly exceeds $\alpha$ for every block $k$ and every
$i \le n_k$, whereas $n_k - i + 1$ satisfies $1 \le n_k - i + 1 \le \alpha$ for
$i \in \{n_k - s + 1, \dots, n_k\}$ and $s \le \alpha$. -/
theorem erratum_mapinv_always_out_of_bounds {m α s : ℕ} (hm : 2 ≤ m) (hαpos : 1 ≤ α)
    (hs : s ≤ α) (blockLen : Fin m → ℕ) (hα : ∀ l, α ≤ blockLen l)
    (k : Fin m) {i : ℕ} (his : blockLen k - s + 1 ≤ i) (hik : i ≤ blockLen k) :
    let n := ∑ l : Fin m, blockLen l
    α < n - i + 1 ∧ 1 ≤ blockLen k - i + 1 ∧ blockLen k - i + 1 ≤ α := by
  have hk_lt : k.val < m := k.isLt
  let k' : Fin m := if k.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hk_ne : k' ≠ k := by
    intro h
    have hv := congrArg Fin.val h
    by_cases hk0 : k.val = 0
    · simp only [k', hk0, ↓reduceIte] at hv; omega
    · simp only [k', hk0, ↓reduceIte] at hv; exact hk0 hv.symm
  have hsum_ge : blockLen k + blockLen k' ≤ ∑ l : Fin m, blockLen l := by
    have hsub : ({k, k'} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset (f := blockLen) hsub
    simpa [Finset.sum_pair hk_ne.symm] using hle
  have hk'α := hα k'
  omega

/-- Concrete counterexample on `miuraParamForward`, `miuraParamInverse`, and
`blockSeparationCurve` showing that for $m = 2$, $n_1 = n_2 = 1$, $n = n_1 + n_2 = 2$,
$\alpha = 1$, $s = 1$, and $i = 1 \in \{n_1 - s + 1, \ldots, n_1\}$, the printed index
$n - i + 1 = 2$ exceeds $\alpha = 1$, whereas `miuraParamInverse` uses $n_1 - i + 1 = 1 \le \alpha$
and recovers $a_0^{(0)} = 3$ from `miuraParamForward`. -/
theorem erratum_mapinv_index_counterexample :
    let m := 2
    let n₁ := 1
    let n₂ := 1
    let n := n₁ + n₂
    let α := 1
    let s := 1
    let i := 1
    let fwd := miuraParamForward 1 1 1 le_rfl le_rfl ![3] ![7]
    let inv := miuraParamInverse 1 1 1 le_rfl le_rfl fwd.1 fwd.2
    m = 2 ∧ n₁ - s + 1 ≤ i ∧ i ≤ n₁ ∧ ¬(n - i + 1 ≤ α) ∧
      1 ≤ n₁ - i + 1 ∧ n₁ - i + 1 ≤ α ∧ n - i + 1 ≠ n₁ - i + 1 ∧
      inv.1 0 = 3 := by
  refine ⟨rfl, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
  simp [miuraParamInverse_miuraParamForward]

/-- Counterexample on `benentiPotentialSigned` and `benentiElementaryPotential` showing that for
$n = 2$, $(\lambda_1, \lambda_2) = (1, 2)$, and $\sigma(\lambda) = 1$,
$V_k = (-1)^{k+1} \sum_{i=1}^2 (\partial s_k / \partial \lambda_i) (\sigma(\lambda_i)/\Delta_i)$
gives $V_1 = 0$ and $V_2 = +1 \neq -1$, refuting $\mathcal{V}^{(0)} = (0, \ldots, 0, -1)^T$. -/
theorem erratum_elementary_potential_sign_counterexample :
    let lam : Fin 2 → ℝ := ![1, 2]
    let σ : ℝ → ℝ := fun _ ↦ 1
    benentiPotentialSigned σ lam 0 = 0 ∧
      benentiPotentialSigned σ lam 1 = 1 ∧
      benentiPotentialSigned σ lam 1 ≠ -1 ∧
      benentiElementaryPotential lam 0 0 = 0 ∧
      benentiElementaryPotential lam 0 1 = 1 ∧
      benentiElementaryPotential lam 0 1 ≠ -1 := by
  have hinj : Function.Injective (![1, 2] : Fin 2 → ℝ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have he0_set : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have he1_set : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  have hpot0 : benentiPotentialSigned (fun _ ↦ 1) ![1, 2] 0 = 0 := by
    simp only [benentiPotentialSigned_apply, Fin.val_zero, Fin.sum_univ_two,
      vandermondeProd_apply, he0_set, he1_set, Finset.prod_singleton]
    norm_num
  have hps0 : (({0} : Finset (Fin 2)).powersetCard 1) = {{0}} := by decide
  have hps1 : (({1} : Finset (Fin 2)).powersetCard 1) = {{1}} := by decide
  have hpot1 : benentiPotentialSigned (fun _ ↦ 1) ![1, 2] 1 = 1 := by
    simp only [benentiPotentialSigned_apply, Fin.val_one, Nat.reduceAdd, Nat.reduceSub,
      Fin.sum_univ_two, partialElemSymm_apply, vandermondeProd_apply, he0_set, he1_set,
      hps0, hps1, Finset.sum_singleton, Finset.prod_singleton]
    norm_num
  have hzero0 : benentiElementaryPotential ![1, 2] 0 0 = 0 := by
    simpa [Fin.val_zero] using benentiElementaryPotential_zero hinj 0
  have hzero1 : benentiElementaryPotential ![1, 2] 0 1 = 1 := by
    simpa [Fin.val_one] using benentiElementaryPotential_zero hinj 1
  refine ⟨hpot0, hpot1, ?_, hzero0, hzero1, ?_⟩ <;> linarith

/-- Counterexample showing that pairing the eq. (33) potential sign `benentiPotentialSigned` with
$+ V_k$ instead of $- V_k$ violates the separation curve equation at
$(\lambda_1, \lambda_2, \mu_1, \mu_2) = (1, 2, 0, 0)$ ($f \equiv 1$, $\sigma \equiv 1$), whereas
`benentiHamiltonian` (with $- V_k$) solves the curve identically. -/
theorem erratum_benenti_S3_plus_sign_counterexample :
    let x : Fin (2 + 2) → ℝ := pairCoord ![1, 2] ![0, 0]
    let f : ℝ → ℝ := fun _ ↦ 1
    let σ : ℝ → ℝ := fun _ ↦ 1
    let hPlus : Fin 2 → ℝ := fun k ↦
      (1 / 2) * dotProduct (fun i ↦ muCoord i x)
        ((benentiKillingTensor (fun i ↦ lamCoord i x) k *
          benentiMetric f (fun i ↦ lamCoord i x)).mulVec (fun i ↦ muCoord i x)) +
        benentiPotentialSigned σ (fun i ↦ lamCoord i x) k
    (σ (lamCoord 0 x) +
      ∑ k : Fin 2, benentiHamiltonian f σ k x * lamCoord 0 x ^ (1 - k.1) -
      (1 / 2) * f (lamCoord 0 x) * muCoord 0 x ^ 2 = 0) ∧
    (σ (lamCoord 0 x) +
      ∑ k : Fin 2, hPlus k * lamCoord 0 x ^ (1 - k.1) -
      (1 / 2) * f (lamCoord 0 x) * muCoord 0 x ^ 2 = 2) ∧
    (σ (lamCoord 0 x) +
      ∑ k : Fin 2, hPlus k * lamCoord 0 x ^ (1 - k.1) -
      (1 / 2) * f (lamCoord 0 x) * muCoord 0 x ^ 2 ≠ 0) := by
  have hinj : Function.Injective (fun i : Fin 2 ↦ lamCoord i (pairCoord ![1, 2] ![0, 0])) := by
    intro i j hij
    simp only [lamCoord_pairCoord] at hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have htrue := benentiHamiltonian_solves_curve (n := 2) (fun _ ↦ 1) (fun _ ↦ 1) hinj 0
  simp only [Nat.reduceSub] at htrue
  have he0_set : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have he1_set : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  have hpot0 : benentiPotentialSigned (fun _ ↦ 1) ![1, 2] 0 = 0 := by
    simp only [benentiPotentialSigned_apply, Fin.val_zero, Fin.sum_univ_two,
      vandermondeProd_apply, he0_set, he1_set, Finset.prod_singleton]
    norm_num
  have hps0 : (({0} : Finset (Fin 2)).powersetCard 1) = {{0}} := by decide
  have hps1 : (({1} : Finset (Fin 2)).powersetCard 1) = {{1}} := by decide
  have hpot1 : benentiPotentialSigned (fun _ ↦ 1) ![1, 2] 1 = 1 := by
    simp only [benentiPotentialSigned_apply, Fin.val_one, Nat.reduceAdd, Nat.reduceSub,
      Fin.sum_univ_two, partialElemSymm_apply, vandermondeProd_apply, he0_set, he1_set,
      hps0, hps1, Finset.sum_singleton, Finset.prod_singleton]
    norm_num
  have hbad :
      (1 : ℝ) +
        ∑ k : Fin 2,
          ((1 / 2 : ℝ) * dotProduct (fun i ↦ muCoord i (pairCoord ![1, 2] ![0, 0]))
            ((benentiKillingTensor (fun i ↦ lamCoord i (pairCoord ![1, 2] ![0, 0])) k *
              benentiMetric (fun _ ↦ 1) (fun i ↦ lamCoord i (pairCoord ![1, 2] ![0, 0]))).mulVec
                (fun i ↦ muCoord i (pairCoord ![1, 2] ![0, 0]))) +
            benentiPotentialSigned (fun _ ↦ 1)
              (fun i ↦ lamCoord i (pairCoord ![1, 2] ![0, 0])) k) *
            lamCoord 0 (pairCoord ![1, 2] ![0, 0]) ^ (1 - k.1) -
        (1 / 2 : ℝ) * 1 * muCoord 0 (pairCoord ![1, 2] ![0, 0]) ^ 2 = 2 := by
    simp only [lamCoord_pairCoord, muCoord_pairCoord, Matrix.cons_val_zero, zero_pow two_ne_zero,
      mul_zero, sub_zero, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.sub_zero, Nat.sub_self,
      pow_one, pow_zero, mul_one, dotProduct, zero_mul]
    rw [hpot0, hpot1]; norm_num
  exact ⟨htrue, hbad, by rw [hbad]; norm_num⟩

/-- Counterexample showing that for the $s = 2$ Miura-transformed one-block curve in eq. (91)
(Example 14) at $(h_1, h_2, c_1, c_2, \lambda, \mu) = (0, 4, 0, 2, 2, 2)$, the true transformed
equation `ex3Curve2 2 0 4 0 2 (1 / 2)` holds with $+\widetilde{\lambda}^2$, whereas replacing
$+\widetilde{\lambda}^2$ by the printed $+\widetilde{\lambda}$ gives $5 \neq 3$. -/
theorem erratum_example3_jola2_rhs_counterexample :
    let ltilde : ℝ := 2
    let mtilde : ℝ := (ltilde ^ 2)⁻¹ * 2
    let lhs := (2 : ℝ) * ltilde + 0 + 0 * ltilde⁻¹ + 4 * (ltilde ^ 2)⁻¹
    let printedRhs := 1 / 2 * ltilde ^ 3 * mtilde ^ 2 + ltilde
    ex3Curve0 0 4 0 2 2 2 ∧
      ex3Curve2 2 0 4 0 ltilde mtilde ∧
      lhs = 5 ∧ printedRhs = 3 ∧ lhs ≠ printedRhs := by
  have hc0 : ex3Curve0 0 4 0 2 2 2 := by rw [ex3Curve0_iff]; norm_num
  have hc2 : ex3Curve2 2 0 4 0 2 ((2 ^ 2)⁻¹ * 2) :=
    (ex3_miura2_curve (by norm_num : (2 : ℝ) ≠ 0) 0 4 0 2 2).mp hc0
  refine ⟨hc0, hc2, by norm_num, by norm_num, by norm_num⟩

/-- Counterexample at $(x_1, x_2, y_1, y_2, c_1, c_2) = (0, 2, 0, 0, 0, 0)$ showing that the fourth
component of $X_2 = \pi_0 d h_2 = \pi_1 d h_1$ in Example 14 equals $-2$, whereas
the expression printed with $-\frac{1}{8} x_2^3$ evaluates to $-1 \neq -2$. -/
theorem erratum_example3_X2_coeff_counterexample :
    let ξ : Fin 6 → ℝ := ![0, 2, 0, 0, 0, 0]
    let printedComp4 : ℝ :=
      -1 / 2 * ξ 2 * ξ 3 - 1 / 2 * (ξ 0) ^ 2 * ξ 1 - 1 / 8 * (ξ 1) ^ 3 +
        1 / 2 * ξ 5 * ξ 0 * ξ 1 + 1 / 2 * ξ 4 * ξ 1
    noncanonicalHamiltonianVec ex3Pi0 ex3Ham2 ξ 3 = -2 ∧
      noncanonicalHamiltonianVec ex3Pi1 ex3Ham1 ξ 3 = -2 ∧
      printedComp4 = -1 ∧
      noncanonicalHamiltonianVec ex3Pi0 ex3Ham2 ξ 3 ≠ printedComp4 := by
  have h0 : noncanonicalHamiltonianVec ex3Pi0 ex3Ham2 ![0, 2, 0, 0, 0, 0] 3 = -2 := by
    rw [noncanonicalHamiltonianVec_ex3Pi0_ex3Ham2, ex3Vec2_apply]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]
  have h1 : noncanonicalHamiltonianVec ex3Pi1 ex3Ham1 ![0, 2, 0, 0, 0, 0] 3 = -2 := by
    have hc := ex3_bihamiltonian_chain_01.2.2.2.2.1
    have hc2 := ex3_bihamiltonian_chain_01.2.2.2.1
    have hpi : noncanonicalHamiltonianVec ex3Pi1 ex3Ham1 =
        noncanonicalHamiltonianVec ex3Pi0 ex3Ham2 := hc.trans hc2.symm
    rw [hpi]; exact h0
  refine ⟨h0, h1, ?_, ?_⟩
  · norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]
  · rw [h0]; norm_num

/-- Counterexample at $(x_1, x_2, y_1, y_2, c_1, c_2) = (1, 0, 1, 0, 0, 1)$ showing that the third
component of $X_1 = \pi_0 d h_1$ in Example 15 equals $-5/2$, whereas omitting
$-c_2/x_1^2$ yields $-3/2 \neq -5/2$ and breaks $\pi_1 d h_1 = 0$ ($-1 \neq 0$). -/
theorem erratum_example4_X1_c2_counterexample :
    let ξ : Fin 6 → ℝ := ![1, 0, 1, 0, 0, 1]
    let ex4Vec1Printed : (Fin 6 → ℝ) → Fin 6 → ℝ := fun z ↦
      ![z 2 / z 0, z 3 / z 0,
        1 / (2 * (z 0) ^ 2) * (z 2) ^ 2 + 1 / (2 * (z 0) ^ 2) * (z 3) ^ 2 - 2 * z 0 +
          z 4 * (1 - (z 1) ^ 2 / (4 * (z 0) ^ 2)),
        -z 1 + 1 / 2 * z 4 * (z 1 / z 0), 0, 0]
    let ex4Pi1Printed : (Fin 6 → ℝ) → Matrix (Fin 6) (Fin 6) ℝ := fun z ↦
      Matrix.of fun i j ↦
        if j = 4 then ex4Vec1Printed z i
        else if i = 4 then -ex4Vec1Printed z j
        else ex4Pi1 z i j
    ξ 0 ≠ 0 ∧
      noncanonicalHamiltonianVec ex4Pi0 ex4Ham1 ξ 2 = -5 / 2 ∧
      ex4Vec1Printed ξ 2 = -3 / 2 ∧
      noncanonicalHamiltonianVec ex4Pi0 ex4Ham1 ξ 2 ≠ ex4Vec1Printed ξ 2 ∧
      noncanonicalHamiltonianVec ex4Pi1 ex4Ham1 ξ 4 = 0 ∧
      noncanonicalHamiltonianVec ex4Pi1Printed ex4Ham1 ξ 4 = -1 ∧
      noncanonicalHamiltonianVec ex4Pi1Printed ex4Ham1 ξ 4 ≠ 0 := by
  let ξ : Fin 6 → ℝ := ![1, 0, 1, 0, 0, 1]
  have hx₀ : ξ 0 ≠ 0 := by norm_num [ξ]
  have htrue : noncanonicalHamiltonianVec ex4Pi0 ex4Ham1 ξ 2 = -5 / 2 := by
    rw [noncanonicalHamiltonianVec_ex4Pi0_ex4Ham1 hx₀, ex4Vec1_apply]
    norm_num [ξ]
  have hpi1_true : noncanonicalHamiltonianVec ex4Pi1 ex4Ham1 ξ 4 = 0 := by
    rw [(ex4_bihamiltonian_chain_1 hx₀).2.2.2, Pi.zero_apply]
  have hgrad0 : grad ex4Ham1 ξ 0 = 5 / 2 := by
    have hv := congrFun (noncanonicalHamiltonianVec_ex4Pi0_ex4Ham1 hx₀) 2
    rw [noncanonicalHamiltonianVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_six] at hv
    simp only [grad_apply, partialDeriv_apply] at hv ⊢
    simp [ex4Pi0_apply, ex3Pi0_apply, ex4Vec1_apply, ξ] at hv
    linarith
  have hgrad2 : grad ex4Ham1 ξ 2 = 1 := by
    have hv := congrFun (noncanonicalHamiltonianVec_ex4Pi0_ex4Ham1 hx₀) 0
    rw [noncanonicalHamiltonianVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_six] at hv
    simp only [grad_apply, partialDeriv_apply] at hv ⊢
    simp [ex4Pi0_apply, ex3Pi0_apply, ex4Vec1_apply, ξ] at hv
    linarith
  have hgrad1 : grad ex4Ham1 ξ 1 = 0 := by
    have hv := congrFun (noncanonicalHamiltonianVec_ex4Pi0_ex4Ham1 hx₀) 3
    rw [noncanonicalHamiltonianVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_six] at hv
    simp only [grad_apply, partialDeriv_apply] at hv ⊢
    simp [ex4Pi0_apply, ex3Pi0_apply, ex4Vec1_apply, ξ] at hv
    linarith
  have hgrad3 : grad ex4Ham1 ξ 3 = 0 := by
    have hv := congrFun (noncanonicalHamiltonianVec_ex4Pi0_ex4Ham1 hx₀) 1
    rw [noncanonicalHamiltonianVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_six] at hv
    simp only [grad_apply, partialDeriv_apply] at hv ⊢
    simp [ex4Pi0_apply, ex3Pi0_apply, ex4Vec1_apply, ξ] at hv
    linarith
  have hne04 : ((0 : Fin 6) = 4) ↔ False := by decide
  have hne14 : ((1 : Fin 6) = 4) ↔ False := by decide
  have hne24 : ((2 : Fin 6) = 4) ↔ False := by decide
  have hne34 : ((3 : Fin 6) = 4) ↔ False := by decide
  have hne54 : ((5 : Fin 6) = 4) ↔ False := by decide
  have hpi1_printed :
      noncanonicalHamiltonianVec
        (fun z ↦ Matrix.of fun i j ↦
          if j = 4 then
            (![z 2 / z 0, z 3 / z 0,
              1 / (2 * (z 0) ^ 2) * (z 2) ^ 2 + 1 / (2 * (z 0) ^ 2) * (z 3) ^ 2 - 2 * z 0 +
                z 4 * (1 - (z 1) ^ 2 / (4 * (z 0) ^ 2)),
              -z 1 + 1 / 2 * z 4 * (z 1 / z 0), 0, 0] : Fin 6 → ℝ) i
          else if i = 4 then
            -(![z 2 / z 0, z 3 / z 0,
              1 / (2 * (z 0) ^ 2) * (z 2) ^ 2 + 1 / (2 * (z 0) ^ 2) * (z 3) ^ 2 - 2 * z 0 +
                z 4 * (1 - (z 1) ^ 2 / (4 * (z 0) ^ 2)),
              -z 1 + 1 / 2 * z 4 * (z 1 / z 0), 0, 0] : Fin 6 → ℝ) j
          else ex4Pi1 z i j) ex4Ham1 ξ 4 = -1 := by
    rw [noncanonicalHamiltonianVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
    simp only [Matrix.of_apply, ↓reduceIte, hne04, hne14, hne24, hne34, hne54, hgrad0, hgrad1,
      hgrad2, hgrad3, ξ]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]
  refine ⟨hx₀, htrue, ?_, ?_, hpi1_true, hpi1_printed, ?_⟩
  · norm_num [ξ]
  · rw [htrue]; norm_num [ξ]
  · rw [hpi1_printed]; norm_num

/-- Counterexample at $(x_1, x_2, y_1, y_2, c_1, c_2) = (2, 2, 0, 1, 0, 0)$ showing that the
second component $(\pi_0 d h_2)_1 = \partial h_2 / \partial y_2$ in Example 15
equals $-5/2$, whereas the expression printed with $x_1^2$ in the denominator evaluates to
$-9/4 \neq -5/2$ and breaks $\pi_1 d h_2 = 0$ ($9/16 \neq 0$). -/
theorem erratum_example4_X2_denom_counterexample :
    let ξ : Fin 6 → ℝ := ![2, 2, 0, 1, 0, 0]
    let ex4Vec2Printed : (Fin 6 → ℝ) → Fin 6 → ℝ := fun z ↦
      ![-1 / 4 * ((z 1) ^ 2 / z 0) * z 2 + 1 / 2 * z 1 * z 3,
        -(z 0 + 1 / 4 * ((z 1) ^ 2 / (z 0) ^ 2)) * z 3 + 1 / 2 * z 1 * z 2,
        -1 / 8 * ((z 1) ^ 2 / (z 0) ^ 2) * (z 2) ^ 2 -
          (-1 / 2 + 1 / 8 * ((z 1) ^ 2 / (z 0) ^ 2)) * (z 3) ^ 2 +
          1 / 16 * z 4 * ((z 1) ^ 4 / (z 0) ^ 2) + 1 / 4 * z 5 * ((z 1) ^ 2 / (z 0) ^ 2),
        1 / 4 * (z 1 / z 0) * ((z 2) ^ 2 + (z 3) ^ 2) - 1 / 2 * z 2 * z 3 + 1 / 4 * (z 1) ^ 3 -
          1 / 4 * z 4 * ((z 1) ^ 3 / z 0) - 1 / 2 * z 5 * (z 1 / z 0), 0, 0]
    let ex4Pi1Printed : (Fin 6 → ℝ) → Matrix (Fin 6) (Fin 6) ℝ := fun z ↦
      Matrix.of fun i j ↦
        if j = 5 then ex4Vec2Printed z i
        else if i = 5 then -ex4Vec2Printed z j
        else ex4Pi1 z i j
    ξ 0 ≠ 0 ∧
      noncanonicalHamiltonianVec ex4Pi0 ex4Ham2 ξ 1 = -5 / 2 ∧
      ex4Vec2Printed ξ 1 = -9 / 4 ∧
      noncanonicalHamiltonianVec ex4Pi0 ex4Ham2 ξ 1 ≠ ex4Vec2Printed ξ 1 ∧
      noncanonicalHamiltonianVec ex4Pi1 ex4Ham2 ξ 5 = 0 ∧
      noncanonicalHamiltonianVec ex4Pi1Printed ex4Ham2 ξ 5 = 9 / 16 ∧
      noncanonicalHamiltonianVec ex4Pi1Printed ex4Ham2 ξ 5 ≠ 0 := by
  let ξ : Fin 6 → ℝ := ![2, 2, 0, 1, 0, 0]
  have hx₀ : ξ 0 ≠ 0 := by norm_num [ξ]
  have htrue : noncanonicalHamiltonianVec ex4Pi0 ex4Ham2 ξ 1 = -5 / 2 := by
    rw [noncanonicalHamiltonianVec_ex4Pi0_ex4Ham2 hx₀, ex4Vec2_apply]
    norm_num [ξ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]
  have hpi1_true : noncanonicalHamiltonianVec ex4Pi1 ex4Ham2 ξ 5 = 0 := by
    rw [(ex4_bihamiltonian_chain_2 hx₀).2.2.2, Pi.zero_apply]
  have hgrad0 : grad ex4Ham2 ξ 0 = -3 / 8 := by
    have hv := congrFun (noncanonicalHamiltonianVec_ex4Pi0_ex4Ham2 hx₀) 2
    rw [noncanonicalHamiltonianVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_six] at hv
    simp only [grad_apply, partialDeriv_apply] at hv ⊢
    simp [ex4Pi0_apply, ex3Pi0_apply, ex4Vec2_apply, ξ] at hv
    linarith
  have hgrad1 : grad ex4Ham2 ξ 1 = -9 / 4 := by
    have hv := congrFun (noncanonicalHamiltonianVec_ex4Pi0_ex4Ham2 hx₀) 3
    rw [noncanonicalHamiltonianVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_six] at hv
    simp only [grad_apply, partialDeriv_apply] at hv ⊢
    simp [ex4Pi0_apply, ex3Pi0_apply, ex4Vec2_apply, ξ] at hv
    linarith
  have hgrad2 : grad ex4Ham2 ξ 2 = 1 := by
    have hv := congrFun (noncanonicalHamiltonianVec_ex4Pi0_ex4Ham2 hx₀) 0
    rw [noncanonicalHamiltonianVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_six] at hv
    simp only [grad_apply, partialDeriv_apply] at hv ⊢
    simp [ex4Pi0_apply, ex3Pi0_apply, ex4Vec2_apply, ξ] at hv
    linarith
  have hgrad3 : grad ex4Ham2 ξ 3 = -5 / 2 := by
    have hv := congrFun (noncanonicalHamiltonianVec_ex4Pi0_ex4Ham2 hx₀) 1
    rw [noncanonicalHamiltonianVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_six] at hv
    simp only [grad_apply, partialDeriv_apply] at hv ⊢
    simp [ex4Pi0_apply, ex3Pi0_apply, ex4Vec2_apply, ξ] at hv
    linarith
  have hne05 : ((0 : Fin 6) = 5) ↔ False := by decide
  have hne15 : ((1 : Fin 6) = 5) ↔ False := by decide
  have hne25 : ((2 : Fin 6) = 5) ↔ False := by decide
  have hne35 : ((3 : Fin 6) = 5) ↔ False := by decide
  have hne45 : ((4 : Fin 6) = 5) ↔ False := by decide
  have hpi1_printed :
      noncanonicalHamiltonianVec
        (fun z ↦ Matrix.of fun i j ↦
          if j = 5 then
            (![-1 / 4 * ((z 1) ^ 2 / z 0) * z 2 + 1 / 2 * z 1 * z 3,
              -(z 0 + 1 / 4 * ((z 1) ^ 2 / (z 0) ^ 2)) * z 3 + 1 / 2 * z 1 * z 2,
              -1 / 8 * ((z 1) ^ 2 / (z 0) ^ 2) * (z 2) ^ 2 -
                (-1 / 2 + 1 / 8 * ((z 1) ^ 2 / (z 0) ^ 2)) * (z 3) ^ 2 +
                1 / 16 * z 4 * ((z 1) ^ 4 / (z 0) ^ 2) +
                1 / 4 * z 5 * ((z 1) ^ 2 / (z 0) ^ 2),
              1 / 4 * (z 1 / z 0) * ((z 2) ^ 2 + (z 3) ^ 2) - 1 / 2 * z 2 * z 3 +
                1 / 4 * (z 1) ^ 3 - 1 / 4 * z 4 * ((z 1) ^ 3 / z 0) -
                1 / 2 * z 5 * (z 1 / z 0), 0, 0] : Fin 6 → ℝ) i
          else if i = 5 then
            -(![-1 / 4 * ((z 1) ^ 2 / z 0) * z 2 + 1 / 2 * z 1 * z 3,
              -(z 0 + 1 / 4 * ((z 1) ^ 2 / (z 0) ^ 2)) * z 3 + 1 / 2 * z 1 * z 2,
              -1 / 8 * ((z 1) ^ 2 / (z 0) ^ 2) * (z 2) ^ 2 -
                (-1 / 2 + 1 / 8 * ((z 1) ^ 2 / (z 0) ^ 2)) * (z 3) ^ 2 +
                1 / 16 * z 4 * ((z 1) ^ 4 / (z 0) ^ 2) +
                1 / 4 * z 5 * ((z 1) ^ 2 / (z 0) ^ 2),
              1 / 4 * (z 1 / z 0) * ((z 2) ^ 2 + (z 3) ^ 2) - 1 / 2 * z 2 * z 3 +
                1 / 4 * (z 1) ^ 3 - 1 / 4 * z 4 * ((z 1) ^ 3 / z 0) -
                1 / 2 * z 5 * (z 1 / z 0), 0, 0] : Fin 6 → ℝ) j
          else ex4Pi1 z i j) ex4Ham2 ξ 5 = 9 / 16 := by
    rw [noncanonicalHamiltonianVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
    simp only [Matrix.of_apply, ↓reduceIte, hne05, hne15, hne25, hne35, hne45, hgrad0, hgrad1,
      hgrad2, hgrad3, ξ]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]
  refine ⟨hx₀, htrue, ?_, ?_, hpi1_true, hpi1_printed, ?_⟩
  · norm_num [ξ]
  · rw [htrue]; norm_num [ξ]
  · rw [hpi1_printed]; norm_num

end ErrataCounterexamples

end Papers.arxiv_2401_04673
