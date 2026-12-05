module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asier Estevan, Juan-José Minãna, Oscar
   Valero, "On fixed point theory in partially ordered sets and an application to asymptotic
   complexity of algorithms", arXiv:2401.13400 (v1), https://arxiv.org/abs/2401.13400, DOI:
   https://doi.org/10.1007/s13398-019-00691-8. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_13400.DivideAndConquer
public import Mathlib.Data.PNat.Interval

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General $k$-Step Linear Recurrences and Divide-and-Conquer Reduction (Section 3)

Formalization of the $k$-step linear recurrence, its unification under `compTech2`
(`schT2_from_compTech`), the divide-and-conquer
reduction (`\label{reclinearDC}`, line 815) together with its source-discrepancy counterexamples and
conditional retrieval of `SchT` from `SchT2`, and a concrete $k = 2$ non-vacuity benchmark from
Section 3 of Estevan, Miñana, and Valero, *"On fixed point theory in partially ordered sets and an
application to asymptotic complexity of algorithms"*, `arXiv:2401.13400v1`, under standard Lean
axioms.

## Main declarations

- **General linear recurrence of order $k$**:
  `Papers.arxiv_2401_13400.linearRecBase`,
  `Papers.arxiv_2401_13400.linearRecTop`,
  `Papers.arxiv_2401_13400.linearRecOp`,
  `Papers.arxiv_2401_13400.mem_fixedPoints_linearRecOp_iff`,
  `Papers.arxiv_2401_13400.schT2_leftSmythComplete`,
  `Papers.arxiv_2401_13400.linearRecContractionConst`,
  `Papers.arxiv_2401_13400.linearRecOp_isQuasiContractionWith`,
  `Papers.arxiv_2401_13400.schT2_existsUnique_fixedPoint`,
  `Papers.arxiv_2401_13400.schT2_isBigOmega`,
  `Papers.arxiv_2401_13400.schT2_isBigO`,
  `Papers.arxiv_2401_13400.schT2`,
  `Papers.arxiv_2401_13400.schT2_from_compTech`.
- **Divide-and-conquer reduction discrepancies and repaired conditional retrieval
  (`\label{reclinearDC}`, line 815)**:
  `Papers.arxiv_2401_13400.erratum_dcToLinear_sampled_not_in_complexitySpace`,
  `Papers.arxiv_2401_13400.erratum_dcSubspace_sampled_not_in_complexitySpace`,
  `Papers.arxiv_2401_13400.erratum_dcToLinear_contractionConst_mismatch`,
  `Papers.arxiv_2401_13400.dcRecurrence_sampled_mem_linearRecSubspace`,
  `Papers.arxiv_2401_13400.dcRecurrence_as_linearRecurrence`,
  `Papers.arxiv_2401_13400.dcRecurrence_bounds_from_schT2`,
  `Papers.arxiv_2401_13400.linearRec_benchmark`.

## Source correspondence

- `main.tex` (Section 3, lines 765–817 & 924–927):
  - `\label{genreclinear}` (lines 767–777), `\label{genreclinear2}` (lines 799–806),
    `\label{SchT2}` (lines 808–813): `linearRecBase`, `linearRecTop`, `linearRecOp`,
    `mem_fixedPoints_linearRecOp_iff`, `schT2_leftSmythComplete`, `linearRecContractionConst`,
    `linearRecOp_isQuasiContractionWith`, `schT2_existsUnique_fixedPoint`, `schT2_isBigOmega`,
    `schT2_isBigO`, `schT2`, `schT2_from_compTech`.
  - `\label{reclinearDC}` (lines 783–793) and line 815:
    `erratum_dcToLinear_sampled_not_in_complexitySpace`,
    `erratum_dcSubspace_sampled_not_in_complexitySpace`,
    `erratum_dcToLinear_contractionConst_mismatch`, `dcRecurrence_sampled_mem_linearRecSubspace`,
    `dcRecurrence_as_linearRecurrence`, `dcRecurrence_bounds_from_schT2`.

## Formalization Notes

- **Divide-and-conquer reduction `\label{reclinearDC}` (`arXiv:2401.13400v1`, lines 781–793 &
  815)**:
  Lines 781–793 state that any divide-and-conquer recurrence with
  $h \in \mathcal{C}$ transforms into an order-$1$ linear recurrence with
  $r(m) = h(b^{m-1})$, and line 815 states that Theorem `SchT` can thereby be retrieved from
  Theorem `SchT2`. However:
  1. The condition $h \in \mathcal{C}$ with $\forall n,\, h(n) < \infty$ does not imply
     $r \in \mathcal{C}$: for $b = 2$ and $h(n) = 1 / n \in \mathcal{C}$, one has
     $\sum_{m=1}^\infty 2^{-m} r(m)^{-1} = \sum_{m=1}^\infty \frac{1}{2} = \infty$
     (`erratum_dcToLinear_sampled_not_in_complexitySpace`). Likewise, an arbitrary comparison
     function $g \in \mathcal{C}_{b, c}$ need not sample to an element of $\mathcal{C}$
     (`erratum_dcSubspace_sampled_not_in_complexitySpace`).
  2. Applying `SchT2` with $k = 1$ and $a_1 = a > 1$ gives contraction factor
     $\frac{1}{2a} < \frac{1}{2}$ (for example $1/4 \ne 1/2$ when $a = 2$;
     `erratum_dcToLinear_contractionConst_mismatch`) with respect to coordinate weights $2^{-m}$
     rather than $2^{-b^{m-1}}$.
  3. **Repair**: While the sampled solution $S(m) = f_T(b^{m-1})$ always lies in
     $\mathcal{C}_c$ unconditionally (`dcRecurrence_sampled_mem_linearRecSubspace`), retrieving
     `SchT`'s fixed point and $\Omega(g)/\mathcal{O}(g)$ bounds directly from `SchT2` holds once
     $r \in \mathcal{C}$ (and $m \mapsto g(b^{m-1}) \in \mathcal{C}$ for comparison functions) is
     assumed (`dcRecurrence_as_linearRecurrence`, `dcRecurrence_bounds_from_schT2`).
-/

@[expose] public section

open Filter Function Set PaperLib
open scoped ENNReal Topology

namespace Papers.arxiv_2401_13400

/-! ### General Linear Recurrences of Order $k$ and Theorem `SchT2` -/

section LinearRecurrence

private lemma linearRecTop_summable (k : ℕ+) (c : ℕ+ → ℝ) (hc : ∀ i : ℕ+, i ≤ k → 0 < c i) :
    (∑' n : ℕ+, (2 : ℝ≥0∞)⁻¹ ^ (n : ℕ) *
      (if n ≤ k then ENNReal.ofReal (c n) else ⊤)⁻¹) ≠ ⊤ := by
  let s : Finset ℕ+ := (Finset.range (k : ℕ)).map ⟨Nat.succPNat, Nat.succPNat_injective⟩
  have hsupp : ∀ n : ℕ+, n ∉ s →
      (2 : ℝ≥0∞)⁻¹ ^ (n : ℕ) * (if n ≤ k then ENNReal.ofReal (c n) else ⊤)⁻¹ = 0 := by
    intro n hn
    have hnot : ¬ (n ≤ k) := by
      intro hnk
      apply hn
      rw [Finset.mem_map]
      refine ⟨(n : ℕ) - 1, Finset.mem_range.mpr ?_, ?_⟩
      · have hnk' : (n : ℕ) ≤ (k : ℕ) := hnk
        have hnpos : 0 < (n : ℕ) := n.pos
        omega
      · apply PNat.eq; simp [Nat.sub_add_cancel n.pos]
    simp [hnot]
  rw [tsum_eq_sum hsupp]
  refine ENNReal.sum_ne_top.mpr fun n _ ↦ ?_
  refine ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr two_ne_zero)) ?_
  split_ifs with hnk
  · exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (hc n hnk)).ne'
  · simp

/-- Top element of `Metric.ComplexitySpace.linearRecSubspace k c`, equal to $c(n)$ for $n \le k$
and $\infty$ for $n > k$. -/
def linearRecTop (k : ℕ+) (c : ℕ+ → ℝ) (hc : ∀ i : ℕ+, i ≤ k → 0 < c i) :
    Metric.ComplexitySpace.linearRecSubspace k c :=
  ⟨{ toFun := fun n ↦ if n ≤ k then ENNReal.ofReal (c n) else ⊤
     pos' := fun n ↦ by
       split_ifs with hnk
       · exact ENNReal.ofReal_pos.mpr (hc n hnk)
       · exact ENNReal.zero_lt_top
     summable' := by exact linearRecTop_summable k c hc },
   fun i hik ↦ by simp [hik]⟩

@[simp]
theorem linearRecTop_apply_le (k : ℕ+) (c : ℕ+ → ℝ) (hc : ∀ i : ℕ+, i ≤ k → 0 < c i)
    {n : ℕ+} (hn : n ≤ k) :
    (linearRecTop k c hc : Metric.ComplexitySpace) n = ENNReal.ofReal (c n) := by
  simp [linearRecTop, hn]

@[simp]
theorem linearRecTop_apply_gt (k : ℕ+) (c : ℕ+ → ℝ) (hc : ∀ i : ℕ+, i ≤ k → 0 < c i)
    {n : ℕ+} (hn : k < n) :
    (linearRecTop k c hc : Metric.ComplexitySpace) n = ⊤ := by
  simp [linearRecTop, not_le.mpr hn]

/-- Canonical base element $g_h \in \mathcal{C}_{c_1, \dots, c_k}$ equal to $c(n)$ for
$n \le k$ and $h(n)$ for $n > k$. -/
def linearRecBase (k : ℕ+) (c : ℕ+ → ℝ) (hc : ∀ i : ℕ+, i ≤ k → 0 < c i)
    (h : Metric.ComplexitySpace) : Metric.ComplexitySpace.linearRecSubspace k c :=
  ⟨{ toFun := fun n ↦ if n ≤ k then ENNReal.ofReal (c n) else h n
     pos' := fun n ↦ by
       split_ifs with hnk
       · exact ENNReal.ofReal_pos.mpr (hc n hnk)
       · exact h.pos n
     summable' := by
       exact tsum_inv_ne_top_of_inv_le_add _
         (linearRecTop k c hc : Metric.ComplexitySpace) h fun n ↦ by
           split_ifs with hnk
           · simp [hnk]
           · exact le_add_of_nonneg_left (by positivity) },
   fun i hik ↦ by simp [hik]⟩

@[simp]
theorem linearRecBase_apply_le (k : ℕ+) (c : ℕ+ → ℝ) (hc : ∀ i : ℕ+, i ≤ k → 0 < c i)
    (h : Metric.ComplexitySpace) {n : ℕ+} (hn : n ≤ k) :
    (linearRecBase k c hc h : Metric.ComplexitySpace) n = ENNReal.ofReal (c n) := by
  simp [linearRecBase, hn]

@[simp]
theorem linearRecBase_apply_gt (k : ℕ+) (c : ℕ+ → ℝ) (hc : ∀ i : ℕ+, i ≤ k → 0 < c i)
    (h : Metric.ComplexitySpace) {n : ℕ+} (hn : k < n) :
    (linearRecBase k c hc h : Metric.ComplexitySpace) n = h n := by
  simp [linearRecBase, not_le.mpr hn]

/-- General $k$-step linear recurrence operator
$\Phi_T : \mathcal{C}_{c_1, \dots, c_k} \to \mathcal{C}_{c_1, \dots, c_k}$
given by $\Phi_T(f)(n) = c_n$ for $1 \le n \le k$ and
$\Phi_T(f)(n) = \sum_{i=1}^k a_i f(n - i) + h(n)$ for $n > k$. -/
noncomputable def linearRecOp (k : ℕ+) (c : ℕ+ → ℝ) (hc : ∀ i : ℕ+, i ≤ k → 0 < c i)
    (a : ℕ+ → ℝ) (h : Metric.ComplexitySpace)
    (f : Metric.ComplexitySpace.linearRecSubspace k c) :
    Metric.ComplexitySpace.linearRecSubspace k c :=
  ⟨{ toFun := fun n ↦
       if hnk : n ≤ k then ENNReal.ofReal (c n)
       else
         (∑ i ∈ (Finset.Icc (1 : ℕ+) k).attach,
           ENNReal.ofReal (a i.1) *
             (f : Metric.ComplexitySpace) ⟨(n : ℕ) - (i.1 : ℕ), by
               exact Nat.sub_pos_of_lt (lt_of_le_of_lt
                 (Finset.mem_Icc.mp i.2).2 (not_le.mp hnk))⟩) + h n
     pos' := fun n ↦ by
       split_ifs with hnk
       · exact ENNReal.ofReal_pos.mpr (hc n hnk)
       · exact lt_of_lt_of_le (h.pos n) le_add_self
     summable' := by
       exact tsum_inv_ne_top_of_inv_le_add _
         (linearRecTop k c hc : Metric.ComplexitySpace) h fun n ↦ by
           split_ifs with hnk
           · simp [hnk]
           · exact (ENNReal.inv_le_inv' le_add_self).trans
               (le_add_of_nonneg_left (by positivity)) },
   fun i hik ↦ by simp [hik]⟩

@[simp]
theorem linearRecOp_apply_le (k : ℕ+) (c : ℕ+ → ℝ) (hc : ∀ i : ℕ+, i ≤ k → 0 < c i)
    (a : ℕ+ → ℝ) (h : Metric.ComplexitySpace)
    (f : Metric.ComplexitySpace.linearRecSubspace k c) {n : ℕ+} (hn : n ≤ k) :
    (linearRecOp k c hc a h f : Metric.ComplexitySpace) n = ENNReal.ofReal (c n) := by
  simp [linearRecOp, hn]

theorem linearRecOp_apply_gt (k : ℕ+) (c : ℕ+ → ℝ) (hc : ∀ i : ℕ+, i ≤ k → 0 < c i)
    (a : ℕ+ → ℝ) (h : Metric.ComplexitySpace)
    (f : Metric.ComplexitySpace.linearRecSubspace k c) {n : ℕ+} (hn : k < n) :
    (linearRecOp k c hc a h f : Metric.ComplexitySpace) n =
      (∑ i ∈ (Finset.Icc (1 : ℕ+) k).attach,
        ENNReal.ofReal (a i.1) *
          (f : Metric.ComplexitySpace) ⟨(n : ℕ) - (i.1 : ℕ),
            Nat.sub_pos_of_lt (lt_of_le_of_lt (Finset.mem_Icc.mp i.2).2 hn)⟩) + h n := by
  dsimp only [linearRecOp, Metric.ComplexitySpace.coe_mk]
  rw [dite_eq_right (not_le.mpr hn)]

/-- Fixed-point characterization for `linearRecOp`: $f \in \mathcal{C}_{c_1, \dots, c_k}$ is a
fixed point of `linearRecOp` if and only if $f$ satisfies the $k$-step linear recurrence
`\label{genreclinear}` for all $n > k$ (alongside $f(i) = c_i$ for $i \le k$). -/
theorem mem_fixedPoints_linearRecOp_iff (k : ℕ+) (c : ℕ+ → ℝ) (hc : ∀ i : ℕ+, i ≤ k → 0 < c i)
    (a : ℕ+ → ℝ) (h : Metric.ComplexitySpace)
    (f : Metric.ComplexitySpace.linearRecSubspace k c) :
    f ∈ Function.fixedPoints (linearRecOp k c hc a h) ↔
      ∀ n : ℕ+, (hn : k < n) →
        (f : Metric.ComplexitySpace) n =
          (∑ i ∈ (Finset.Icc (1 : ℕ+) k).attach,
            ENNReal.ofReal (a i.1) *
              (f : Metric.ComplexitySpace) ⟨(n : ℕ) - (i.1 : ℕ),
                Nat.sub_pos_of_lt (lt_of_le_of_lt (Finset.mem_Icc.mp i.2).2 hn)⟩) + h n := by
  rw [Function.mem_fixedPoints_iff, Subtype.ext_iff, DFunLike.ext_iff]
  constructor
  · intro hfix n hn
    simpa only [linearRecOp_apply_gt k c hc a h f hn] using (hfix n).symm
  · intro hrec n
    rcases le_or_gt n k with hnk | hkn
    · rw [linearRecOp_apply_le k c hc a h f hnk, f.2 n hnk]
    · rw [linearRecOp_apply_gt k c hc a h f hkn, hrec n hkn]

private lemma linearRecBase_le_linearRecOp (k : ℕ+) (c : ℕ+ → ℝ)
    (hc : ∀ i : ℕ+, i ≤ k → 0 < c i) (a : ℕ+ → ℝ) (h : Metric.ComplexitySpace)
    (f : Metric.ComplexitySpace.linearRecSubspace k c) :
    linearRecBase k c hc h ≤ linearRecOp k c hc a h f := by
  intro n
  rcases le_or_gt n k with hnk | hkn
  · simp [hnk]
  · rw [linearRecBase_apply_gt k c hc h hkn, linearRecOp_apply_gt k c hc a h f hkn]
    exact le_add_self

/-- Part 1 of Theorem `SchT2`: $(\mathcal{C}_{c_1, \dots, c_k}, d_{\mathcal{C}})$ is left Smyth
complete. -/
theorem schT2_leftSmythComplete (k : ℕ+) (c : ℕ+ → ℝ) :
    Metric.IsLeftSmythComplete
      (Metric.restrictQuasiMetric Metric.ComplexitySpace.dist
        (Metric.ComplexitySpace.linearRecSubspace k c)) :=
  Metric.ComplexitySpace.isLeftSmythComplete_restrict_of_isClosed
    (Metric.ComplexitySpace.isClosed_linearRecSubspace k c)

/-- Contraction constant
$\left(\max_{1 \le i \le k} \frac{1}{a_i}\right) \left(\frac{2^k - 1}{2^k}\right)$ for
Theorem `SchT2`. -/
noncomputable def linearRecContractionConst (k : ℕ+) (a : ℕ+ → ℝ) : ℝ :=
  ((Finset.Icc (1 : ℕ+) k).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, one_le⟩⟩ fun i ↦ (a i)⁻¹) *
    (((2 : ℝ) ^ (k : ℕ) - 1) / (2 : ℝ) ^ (k : ℕ))

/-- Nonnegativity of `linearRecContractionConst k a` when $a_i > 0$ for all $1 \le i \le k$. -/
theorem linearRecContractionConst_nonneg (k : ℕ+) (a : ℕ+ → ℝ)
    (ha : ∀ i : ℕ+, i ≤ k → 0 < a i) :
    0 ≤ linearRecContractionConst k a := by
  have h1 : 0 ≤ (Finset.Icc (1 : ℕ+) k).sup'
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, one_le⟩⟩ (fun i ↦ (a i)⁻¹) :=
    le_trans (inv_pos.mpr (ha 1 one_le)).le
      (Finset.le_sup' (fun i ↦ (a i)⁻¹) (Finset.mem_Icc.mpr ⟨le_rfl, one_le⟩))
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (k : ℕ) := by
    have h : 1 ≤ 2 ^ (k : ℕ) := Nat.one_le_two_pow
    exact_mod_cast h
  have h2 : 0 ≤ ((2 : ℝ) ^ (k : ℕ) - 1) / (2 : ℝ) ^ (k : ℕ) :=
    div_nonneg (sub_nonneg.mpr hpow) (by positivity)
  exact mul_nonneg h1 h2

/-- Strict contraction bound `linearRecContractionConst k a < 1` when $a_i \ge 1$ for all
$1 \le i \le k$. -/
theorem linearRecContractionConst_lt_one (k : ℕ+) (a : ℕ+ → ℝ)
    (ha : ∀ i : ℕ+, i ≤ k → 1 ≤ a i) :
    linearRecContractionConst k a < 1 := by
  have hsup : (Finset.Icc (1 : ℕ+) k).sup'
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, one_le⟩⟩ (fun i ↦ (a i)⁻¹) ≤ 1 := by
    refine Finset.sup'_le _ _ fun i hi ↦ ?_
    exact inv_le_one_of_one_le₀ (ha i (Finset.mem_Icc.mp hi).2)
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (k : ℕ) := by positivity
  have hfrac_nonneg : 0 ≤ ((2 : ℝ) ^ (k : ℕ) - 1) / (2 : ℝ) ^ (k : ℕ) := by
    have h : (1 : ℝ) ≤ (2 : ℝ) ^ (k : ℕ) := by
      have h1 : 1 ≤ 2 ^ (k : ℕ) := Nat.one_le_two_pow
      exact_mod_cast h1
    exact div_nonneg (sub_nonneg.mpr h) h2pos.le
  have hfrac_lt : ((2 : ℝ) ^ (k : ℕ) - 1) / (2 : ℝ) ^ (k : ℕ) < 1 := by
    rw [div_lt_one h2pos]
    linarith
  calc linearRecContractionConst k a
      ≤ 1 * (((2 : ℝ) ^ (k : ℕ) - 1) / (2 : ℝ) ^ (k : ℕ)) :=
        mul_le_mul_of_nonneg_right hsup hfrac_nonneg
    _ = ((2 : ℝ) ^ (k : ℕ) - 1) / (2 : ℝ) ^ (k : ℕ) := one_mul _
    _ < 1 := hfrac_lt

private lemma sum_Icc_two_inv_pow (k : ℕ) :
    (∑ i ∈ Finset.Icc 1 k, (2 : ℝ≥0∞)⁻¹ ^ i) =
      ENNReal.ofReal (((2 : ℝ) ^ k - 1) / (2 : ℝ) ^ k) := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hmem : m + 1 ∉ Finset.Icc 1 m := by simp
    have hinsert : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hinsert, Finset.sum_insert hmem, ih]
    have hpow_eq : (2 : ℝ≥0∞)⁻¹ ^ (m + 1) = ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (m + 1)) := by
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two,
        ENNReal.ofReal_ofNat]
    have hm1 : (0 : ℝ) ≤ ((2 : ℝ) ^ m - 1) / (2 : ℝ) ^ m := by
      have h : (1 : ℝ) ≤ (2 : ℝ) ^ m := by
        have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        exact_mod_cast h1
      exact div_nonneg (sub_nonneg.mpr h) (by positivity)
    rw [hpow_eq, ← ENNReal.ofReal_add (by positivity) hm1]
    congr 1
    have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
    rw [inv_pow]
    field_simp
    ring

/-- Part 2 of Theorem `SchT2`: `linearRecOp` is a quasi-contraction with constant
`linearRecContractionConst k a`. -/
theorem linearRecOp_isQuasiContractionWith (k : ℕ+) (c : ℕ+ → ℝ)
    (hc : ∀ i : ℕ+, i ≤ k → 0 < c i) (a : ℕ+ → ℝ) (ha : ∀ i : ℕ+, i ≤ k → 1 ≤ a i)
    (h : Metric.ComplexitySpace) :
    Metric.IsQuasiContractionWith
      (Metric.restrictQuasiMetric Metric.ComplexitySpace.dist
        (Metric.ComplexitySpace.linearRecSubspace k c))
      (linearRecContractionConst k a) (linearRecOp k c hc a h) := by
  have ha_pos : ∀ i : ℕ+, i ≤ k → 0 < a i := fun i hik ↦ lt_of_lt_of_le zero_lt_one (ha i hik)
  refine isQuasiContraction_restrict_of_tsum_le
    (linearRecContractionConst_nonneg k a ha_pos) fun f g ↦ ?_
  set M_real : ℝ := (Finset.Icc (1 : ℕ+) k).sup'
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, one_le⟩⟩ (fun i ↦ (a i)⁻¹)
  have hM_nonneg : 0 ≤ M_real :=
    le_trans (inv_pos.mpr (ha_pos 1 one_le)).le
      (Finset.le_sup' (fun i ↦ (a i)⁻¹) (Finset.mem_Icc.mpr ⟨le_rfl, one_le⟩))
  let s : Finset { x : ℕ+ // x ∈ Finset.Icc (1 : ℕ+) k } := (Finset.Icc (1 : ℕ+) k).attach
  have hterm_gt : ∀ m : ℕ+,
      (2 : ℝ≥0∞)⁻¹ ^ ((m + k : ℕ+) : ℕ) *
          (((linearRecOp k c hc a h g : Metric.ComplexitySpace) (m + k))⁻¹ -
            ((linearRecOp k c hc a h f : Metric.ComplexitySpace) (m + k))⁻¹) ≤
        ENNReal.ofReal M_real *
          ∑ i ∈ s, (2 : ℝ≥0∞)⁻¹ ^ (i.1 : ℕ) *
            ((2 : ℝ≥0∞)⁻¹ ^ ((m : ℕ) + ((k : ℕ) - (i.1 : ℕ))) *
              (((g : Metric.ComplexitySpace) ⟨(m : ℕ) + ((k : ℕ) - (i.1 : ℕ)),
                  Nat.add_pos_left m.pos _⟩)⁻¹ -
                ((f : Metric.ComplexitySpace) ⟨(m : ℕ) + ((k : ℕ) - (i.1 : ℕ)),
                  Nat.add_pos_left m.pos _⟩)⁻¹)) := fun m ↦ by
    have hmk : k < m + k := by
      rw [← PNat.coe_lt_coe, PNat.add_coe]
      exact lt_add_of_pos_left _ m.pos
    rw [linearRecOp_apply_gt k c hc a h g hmk, linearRecOp_apply_gt k c hc a h f hmk]
    let idx : { x : ℕ+ // x ∈ Finset.Icc (1 : ℕ+) k } → ℕ+ := fun i ↦
      ⟨((m + k : ℕ+) : ℕ) - (i.1 : ℕ),
        Nat.sub_pos_of_lt (lt_of_le_of_lt (Finset.mem_Icc.mp i.2).2 hmk)⟩
    let y : { x : ℕ+ // x ∈ Finset.Icc (1 : ℕ+) k } → ℝ≥0∞ :=
      fun i ↦ (g : Metric.ComplexitySpace) (idx i)
    let x : { x : ℕ+ // x ∈ Finset.Icc (1 : ℕ+) k } → ℝ≥0∞ :=
      fun i ↦ (f : Metric.ComplexitySpace) (idx i)
    let aa : { x : ℕ+ // x ∈ Finset.Icc (1 : ℕ+) k } → ℝ≥0∞ :=
      fun i ↦ ENNReal.ofReal (a i.1)
    have hcombined :
        (∑ i ∈ s, aa i * y i + h (m + k))⁻¹ - (∑ i ∈ s, aa i * x i + h (m + k))⁻¹ ≤
          ENNReal.ofReal M_real * ∑ i ∈ s, ((y i)⁻¹ - (x i)⁻¹) :=
      inv_sum_add_sub_inv_sum_add_le' s aa x y (h (m + k)) (ENNReal.ofReal M_real)
        (fun i _ ↦ (ENNReal.ofReal_pos.mpr (ha_pos i.1 (Finset.mem_Icc.mp i.2).2)).ne')
        (fun _ _ ↦ ENNReal.ofReal_ne_top)
        (fun i _ ↦ (g : Metric.ComplexitySpace).ne_zero (idx i))
        (fun i _ ↦ by
          rw [← ENNReal.ofReal_inv_of_pos (ha_pos i.1 (Finset.mem_Icc.mp i.2).2)]
          exact ENNReal.ofReal_le_ofReal (Finset.le_sup' (fun j ↦ (a j)⁻¹) i.2))
    calc (2 : ℝ≥0∞)⁻¹ ^ ((m + k : ℕ+) : ℕ) *
            ((∑ i ∈ s, aa i * y i + h (m + k))⁻¹ -
              (∑ i ∈ s, aa i * x i + h (m + k))⁻¹)
        ≤ (2 : ℝ≥0∞)⁻¹ ^ ((m + k : ℕ+) : ℕ) *
            (ENNReal.ofReal M_real * ∑ i ∈ s, ((y i)⁻¹ - (x i)⁻¹)) :=
          mul_le_mul_of_nonneg_left hcombined (by positivity)
      _ = ENNReal.ofReal M_real *
            ∑ i ∈ s, (2 : ℝ≥0∞)⁻¹ ^ (i.1 : ℕ) *
              ((2 : ℝ≥0∞)⁻¹ ^ ((m : ℕ) + ((k : ℕ) - (i.1 : ℕ))) *
                (((g : Metric.ComplexitySpace) ⟨(m : ℕ) + ((k : ℕ) - (i.1 : ℕ)),
                    Nat.add_pos_left m.pos _⟩)⁻¹ -
                  ((f : Metric.ComplexitySpace) ⟨(m : ℕ) + ((k : ℕ) - (i.1 : ℕ)),
                    Nat.add_pos_left m.pos _⟩)⁻¹)) := by
          rw [mul_left_comm, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hik : (i.1 : ℕ) ≤ (k : ℕ) := (Finset.mem_Icc.mp i.2).2
          have hpow_split : (2 : ℝ≥0∞)⁻¹ ^ ((m + k : ℕ+) : ℕ) =
              (2 : ℝ≥0∞)⁻¹ ^ (i.1 : ℕ) *
                (2 : ℝ≥0∞)⁻¹ ^ ((m : ℕ) + ((k : ℕ) - (i.1 : ℕ))) := by
            rw [← pow_add]
            congr 1
            simp only [PNat.add_coe]
            omega
          have hidx_eq : idx i = ⟨(m : ℕ) + ((k : ℕ) - (i.1 : ℕ)), Nat.add_pos_left m.pos _⟩ := by
            apply PNat.eq
            change ((m + k : ℕ+) : ℕ) - (i.1 : ℕ) = (m : ℕ) + ((k : ℕ) - (i.1 : ℕ))
            rw [PNat.add_coe]
            omega
          dsimp only [x, y]
          rw [hpow_split, hidx_eq]
          ring
  let shift : ℕ+ → ℕ+ := fun m ↦ m + k
  have hshift_inj : Function.Injective shift := fun m₁ m₂ hm ↦
    PNat.eq (by have := congrArg PNat.val hm; simp only [shift, PNat.add_coe] at this; omega)
  have hsupp : ∀ n : ℕ+, n ∉ Set.range shift →
      (2 : ℝ≥0∞)⁻¹ ^ (n : ℕ) *
        (((linearRecOp k c hc a h g : Metric.ComplexitySpace) n)⁻¹ -
          ((linearRecOp k c hc a h f : Metric.ComplexitySpace) n)⁻¹) = 0 := by
    intro n hn
    have hnk : n ≤ k := by
      by_contra! hkn
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt hkn
      let m1 : ℕ+ := ⟨m + 1, Nat.succ_pos m⟩
      refine hn ⟨m1, PNat.eq ?_⟩
      change (m1 : ℕ) + (k : ℕ) = (n : ℕ)
      have hm1 : (m1 : ℕ) = m + 1 := rfl
      have hn_eq : (n : ℕ) = (k : ℕ) + m + 1 := hm
      rw [hm1, hn_eq]
      ring
    simp [linearRecOp_apply_le k c hc a h g hnk, linearRecOp_apply_le k c hc a h f hnk]
  set S_fg := ∑' n : ℕ+, (2 : ℝ≥0∞)⁻¹ ^ (n : ℕ) *
    (((g : Metric.ComplexitySpace) n)⁻¹ - ((f : Metric.ComplexitySpace) n)⁻¹)
  have hsum_i : ∀ i ∈ s,
      (∑' m : ℕ+, (2 : ℝ≥0∞)⁻¹ ^ (i.1 : ℕ) *
        ((2 : ℝ≥0∞)⁻¹ ^ ((m : ℕ) + ((k : ℕ) - (i.1 : ℕ))) *
          (((g : Metric.ComplexitySpace) ⟨(m : ℕ) + ((k : ℕ) - (i.1 : ℕ)),
              Nat.add_pos_left m.pos _⟩)⁻¹ -
            ((f : Metric.ComplexitySpace) ⟨(m : ℕ) + ((k : ℕ) - (i.1 : ℕ)),
              Nat.add_pos_left m.pos _⟩)⁻¹))) ≤
        (2 : ℝ≥0∞)⁻¹ ^ (i.1 : ℕ) * S_fg := fun i _ ↦ by
    rw [ENNReal.tsum_mul_left]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    let φᵢ : ℕ+ → ℕ+ := fun m ↦ ⟨(m : ℕ) + ((k : ℕ) - (i.1 : ℕ)), Nat.add_pos_left m.pos _⟩
    have hφᵢ_inj : Function.Injective φᵢ := fun m₁ m₂ hm ↦
      PNat.eq (by have := congrArg PNat.val hm; simp only [φᵢ, PNat.mk_coe] at this; omega)
    exact tsum_comp_le_tsum_of_injective hφᵢ_inj fun n ↦
      (2 : ℝ≥0∞)⁻¹ ^ (n : ℕ) *
        (((g : Metric.ComplexitySpace) n)⁻¹ - ((f : Metric.ComplexitySpace) n)⁻¹)
  have hsum_s :
      (∑ i ∈ s, (2 : ℝ≥0∞)⁻¹ ^ (i.1 : ℕ) * S_fg) =
        ENNReal.ofReal (((2 : ℝ) ^ (k : ℕ) - 1) / (2 : ℝ) ^ (k : ℕ)) * S_fg := by
    rw [← Finset.sum_mul]
    congr 1
    have hattach : (∑ i ∈ s, (2 : ℝ≥0∞)⁻¹ ^ (i.1 : ℕ)) =
        ∑ i ∈ Finset.Icc (1 : ℕ+) k, (2 : ℝ≥0∞)⁻¹ ^ (i : ℕ) :=
      Finset.sum_attach (Finset.Icc (1 : ℕ+) k)
        (fun i ↦ (2 : ℝ≥0∞)⁻¹ ^ (i : ℕ))
    rw [hattach]
    have himg : (∑ i ∈ Finset.Icc (1 : ℕ+) k, (2 : ℝ≥0∞)⁻¹ ^ (i : ℕ)) =
        ∑ i ∈ Finset.Icc 1 (k : ℕ), (2 : ℝ≥0∞)⁻¹ ^ i := by
      refine Finset.sum_bij (fun i _ ↦ (i : ℕ))
        (fun i hi ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2⟩)
        (fun i₁ i₂ _ _ h ↦ PNat.eq h)
        (fun i hi ↦ ⟨⟨i, (Finset.mem_Icc.mp hi).1⟩,
          Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [himg, sum_Icc_two_inv_pow]
  calc (∑' n : ℕ+, (2 : ℝ≥0∞)⁻¹ ^ (n : ℕ) *
          (((linearRecOp k c hc a h g : Metric.ComplexitySpace) n)⁻¹ -
            ((linearRecOp k c hc a h f : Metric.ComplexitySpace) n)⁻¹))
      = ∑' m : ℕ+, (2 : ℝ≥0∞)⁻¹ ^ (shift m : ℕ) *
          (((linearRecOp k c hc a h g : Metric.ComplexitySpace) (shift m))⁻¹ -
            ((linearRecOp k c hc a h f : Metric.ComplexitySpace) (shift m))⁻¹) := by
        symm
        refine (tsum_range (fun n : ℕ+ ↦ (2 : ℝ≥0∞)⁻¹ ^ (n : ℕ) *
            (((linearRecOp k c hc a h g : Metric.ComplexitySpace) n)⁻¹ -
              ((linearRecOp k c hc a h f : Metric.ComplexitySpace) n)⁻¹)) hshift_inj).symm.trans ?_
        exact tsum_subtype_eq_of_support_subset (s := Set.range shift)
          fun n hn ↦ by by_contra hnot; exact hn (hsupp n hnot)
    _ ≤ ∑' m : ℕ+, ENNReal.ofReal M_real *
          ∑ i ∈ s, (2 : ℝ≥0∞)⁻¹ ^ (i.1 : ℕ) *
            ((2 : ℝ≥0∞)⁻¹ ^ ((m : ℕ) + ((k : ℕ) - (i.1 : ℕ))) *
              (((g : Metric.ComplexitySpace) ⟨(m : ℕ) + ((k : ℕ) - (i.1 : ℕ)),
                  Nat.add_pos_left m.pos _⟩)⁻¹ -
                ((f : Metric.ComplexitySpace) ⟨(m : ℕ) + ((k : ℕ) - (i.1 : ℕ)),
                  Nat.add_pos_left m.pos _⟩)⁻¹)) :=
        tsum_le_tsum hterm_gt
    _ = ENNReal.ofReal M_real *
          ∑' m : ℕ+, ∑ i ∈ s, (2 : ℝ≥0∞)⁻¹ ^ (i.1 : ℕ) *
            ((2 : ℝ≥0∞)⁻¹ ^ ((m : ℕ) + ((k : ℕ) - (i.1 : ℕ))) *
              (((g : Metric.ComplexitySpace) ⟨(m : ℕ) + ((k : ℕ) - (i.1 : ℕ)),
                  Nat.add_pos_left m.pos _⟩)⁻¹ -
                ((f : Metric.ComplexitySpace) ⟨(m : ℕ) + ((k : ℕ) - (i.1 : ℕ)),
                  Nat.add_pos_left m.pos _⟩)⁻¹)) :=
        ENNReal.tsum_mul_left
    _ = ENNReal.ofReal M_real *
          ∑ i ∈ s, ∑' m : ℕ+, (2 : ℝ≥0∞)⁻¹ ^ (i.1 : ℕ) *
            ((2 : ℝ≥0∞)⁻¹ ^ ((m : ℕ) + ((k : ℕ) - (i.1 : ℕ))) *
              (((g : Metric.ComplexitySpace) ⟨(m : ℕ) + ((k : ℕ) - (i.1 : ℕ)),
                  Nat.add_pos_left m.pos _⟩)⁻¹ -
                ((f : Metric.ComplexitySpace) ⟨(m : ℕ) + ((k : ℕ) - (i.1 : ℕ)),
                  Nat.add_pos_left m.pos _⟩)⁻¹)) := by
        rw [tsum_sum_ennreal]
    _ ≤ ENNReal.ofReal M_real * ∑ i ∈ s, (2 : ℝ≥0∞)⁻¹ ^ (i.1 : ℕ) * S_fg :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ hsum_i i hi) (by positivity)
    _ = ENNReal.ofReal (linearRecContractionConst k a) * S_fg := by
        rw [hsum_s, ← mul_assoc, linearRecContractionConst, ENNReal.ofReal_mul hM_nonneg]

private lemma linearRecOp_fixedPoint_ne_top (k : ℕ+) (c : ℕ+ → ℝ)
    (hc : ∀ i : ℕ+, i ≤ k → 0 < c i) (a : ℕ+ → ℝ) (h : Metric.ComplexitySpace)
    (hh : ∀ n : ℕ+, h n ≠ ⊤)
    {fStar : Metric.ComplexitySpace.linearRecSubspace k c}
    (hfStar : fStar ∈ Function.fixedPoints (linearRecOp k c hc a h)) :
    ∀ n : ℕ+, (fStar : Metric.ComplexitySpace) n ≠ ⊤ := by
  have hrec := (mem_fixedPoints_linearRecOp_iff k c hc a h fStar).mp hfStar
  suffices hnat : ∀ m : ℕ, (hm : 0 < m) → (fStar : Metric.ComplexitySpace) ⟨m, hm⟩ ≠ ⊤ from
    fun n ↦ hnat n.1 n.2
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    let n : ℕ+ := ⟨m, hm⟩
    rcases le_or_gt n k with hnk | hkn
    · rw [fStar.2 n hnk]
      exact ENNReal.ofReal_ne_top
    · change (fStar : Metric.ComplexitySpace) n ≠ ⊤
      rw [hrec n hkn]
      refine ENNReal.add_ne_top.mpr ⟨ENNReal.sum_ne_top.mpr fun i _ ↦ ?_, hh n⟩
      refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
      have hlt : m - (i.1 : ℕ) < m := Nat.sub_lt hm i.1.pos
      exact ih (m - (i.1 : ℕ)) hlt _

/-- Part 3 of Theorem `SchT2`: `linearRecOp` admits a unique fixed point
$f_T \in \mathcal{C}_{c_1, \dots, c_k}$, which solves `\label{genreclinear}` and takes finite
values everywhere. -/
theorem schT2_existsUnique_fixedPoint (k : ℕ+) (c : ℕ+ → ℝ) (hc : ∀ i : ℕ+, i ≤ k → 0 < c i)
    (a : ℕ+ → ℝ) (ha : ∀ i : ℕ+, i ≤ k → 1 ≤ a i)
    (h : Metric.ComplexitySpace) (hh : ∀ n : ℕ+, h n ≠ ⊤) :
    ∃! fT : Metric.ComplexitySpace.linearRecSubspace k c,
      fT ∈ Function.fixedPoints (linearRecOp k c hc a h) ∧
        ∀ n : ℕ+, (fT : Metric.ComplexitySpace) n ≠ ⊤ := by
  have ha_pos : ∀ i : ℕ+, i ≤ k → 0 < a i := fun i hik ↦ lt_of_lt_of_le zero_lt_one (ha i hik)
  obtain ⟨fT, hfT, huniq⟩ := existsUnique_fixedPoint_of_contraction_subspace
    (Metric.ComplexitySpace.isClosed_linearRecSubspace k c)
    (linearRecContractionConst_nonneg k a ha_pos)
    (linearRecContractionConst_lt_one k a ha)
    (linearRecOp_isQuasiContractionWith k c hc a ha h)
    (linearRecBase_le_linearRecOp k c hc a h _)
  exact ⟨fT, ⟨hfT, linearRecOp_fixedPoint_ne_top k c hc a h hh hfT⟩, fun y hy ↦ huniq y hy.1⟩

/-- Part 4 of Theorem `SchT2`: if $g \in \mathcal{C}_{c_1, \dots, c_k}$ satisfies
$g \preceq_{d_{\mathcal{C}}} \Phi_T(g)$, then $f_T \in \Omega(g)$. -/
theorem schT2_isBigOmega (k : ℕ+) (c : ℕ+ → ℝ) (hc : ∀ i : ℕ+, i ≤ k → 0 < c i)
    (a : ℕ+ → ℝ) (ha : ∀ i : ℕ+, i ≤ k → 1 ≤ a i) (h : Metric.ComplexitySpace)
    {fT g : Metric.ComplexitySpace.linearRecSubspace k c}
    (hfT : fT ∈ Function.fixedPoints (linearRecOp k c hc a h))
    (hg : g ≤ linearRecOp k c hc a h g) :
    Metric.ComplexitySpace.IsBigOmega (fT : Metric.ComplexitySpace) (g : Metric.ComplexitySpace) :=
  isBigOmega_of_contraction_le_apply (linearRecContractionConst_lt_one k a ha)
    (linearRecOp_isQuasiContractionWith k c hc a ha h) hfT hg

/-- Part 5 of Theorem `SchT2`: if $g \in \mathcal{C}_{c_1, \dots, c_k}$ satisfies
$\Phi_T(g) \preceq_{d_{\mathcal{C}}} g$, then $f_T \in \mathcal{O}(g)$. -/
theorem schT2_isBigO (k : ℕ+) (c : ℕ+ → ℝ) (hc : ∀ i : ℕ+, i ≤ k → 0 < c i)
    (a : ℕ+ → ℝ) (ha : ∀ i : ℕ+, i ≤ k → 1 ≤ a i) (h : Metric.ComplexitySpace)
    {fT g : Metric.ComplexitySpace.linearRecSubspace k c}
    (hfT : fT ∈ Function.fixedPoints (linearRecOp k c hc a h))
    (hg : linearRecOp k c hc a h g ≤ g) :
    Metric.ComplexitySpace.IsBigO (fT : Metric.ComplexitySpace) (g : Metric.ComplexitySpace) :=
  isBigO_of_contraction_apply_le (linearRecContractionConst_lt_one k a ha)
    (linearRecOp_isQuasiContractionWith k c hc a ha h) hfT hg

/-- Combined statement of Theorem `SchT2`: left Smyth completeness of
$\mathcal{C}_{c_1, \dots, c_k}$, quasi-contractivity of $\Phi_T$ with constant
`linearRecContractionConst k a`, unique solution $f_T$, and $\Omega(g)$ / $\mathcal{O}(g)$
bounds. -/
theorem schT2 (k : ℕ+) (c : ℕ+ → ℝ) (hc : ∀ i : ℕ+, i ≤ k → 0 < c i)
    (a : ℕ+ → ℝ) (ha : ∀ i : ℕ+, i ≤ k → 1 ≤ a i)
    (h : Metric.ComplexitySpace) (hh : ∀ n : ℕ+, h n ≠ ⊤) :
    Metric.IsLeftSmythComplete
        (Metric.restrictQuasiMetric Metric.ComplexitySpace.dist
          (Metric.ComplexitySpace.linearRecSubspace k c)) ∧
      Metric.IsQuasiContractionWith
        (Metric.restrictQuasiMetric Metric.ComplexitySpace.dist
          (Metric.ComplexitySpace.linearRecSubspace k c))
        (linearRecContractionConst k a) (linearRecOp k c hc a h) ∧
      ∃! fT : Metric.ComplexitySpace.linearRecSubspace k c,
        fT ∈ Function.fixedPoints (linearRecOp k c hc a h) ∧
          (∀ n : ℕ+, (fT : Metric.ComplexitySpace) n ≠ ⊤) ∧
          (∀ g : Metric.ComplexitySpace.linearRecSubspace k c,
            g ≤ linearRecOp k c hc a h g →
            Metric.ComplexitySpace.IsBigOmega
              (fT : Metric.ComplexitySpace) (g : Metric.ComplexitySpace)) ∧
          (∀ g : Metric.ComplexitySpace.linearRecSubspace k c,
            linearRecOp k c hc a h g ≤ g →
            Metric.ComplexitySpace.IsBigO
              (fT : Metric.ComplexitySpace) (g : Metric.ComplexitySpace)) := by
  refine ⟨schT2_leftSmythComplete k c, linearRecOp_isQuasiContractionWith k c hc a ha h, ?_⟩
  obtain ⟨fT, ⟨hfT, hfin⟩, huniq⟩ := schT2_existsUnique_fixedPoint k c hc a ha h hh
  refine ⟨fT, ⟨hfT, hfin, fun g hg ↦ schT2_isBigOmega k c hc a ha h hfT hg,
    fun g hg ↦ schT2_isBigO k c hc a ha h hfT hg⟩, fun y hy ↦ huniq y ⟨hy.1, hy.2.1⟩⟩

/-- Unification of Theorem `SchT2` under `compTech` and `compTech2` (lines 924–927): given
$g, f \in \mathcal{C}_{c_1, \dots, c_k}$ with $g \preceq_{d_{\mathcal{C}}} \Phi_T(g)$ and
$\Phi_T(f) \preceq_{d_{\mathcal{C}}} f$, `compTech2` produces a fixed point
$f^\star \in \mathcal{C}_{c_1, \dots, c_k}$ with $f^\star \in \Omega(g) \cap \mathcal{O}(f)$. -/
theorem schT2_from_compTech (k : ℕ+) (c : ℕ+ → ℝ) (hc : ∀ i : ℕ+, i ≤ k → 0 < c i)
    (a : ℕ+ → ℝ) (ha : ∀ i : ℕ+, i ≤ k → 1 ≤ a i) (h : Metric.ComplexitySpace)
    {f g : Metric.ComplexitySpace.linearRecSubspace k c}
    (hg : g ≤ linearRecOp k c hc a h g) (hf : linearRecOp k c hc a h f ≤ f) :
    ∃ fStar ∈ Function.fixedPoints (linearRecOp k c hc a h),
      Metric.ComplexitySpace.IsBigOmega
          (fStar : Metric.ComplexitySpace) (g : Metric.ComplexitySpace) ∧
        Metric.ComplexitySpace.IsBigO
          (fStar : Metric.ComplexitySpace) (f : Metric.ComplexitySpace) :=
  from_compTech_of_contraction (Metric.ComplexitySpace.isClosed_linearRecSubspace k c)
    (linearRecContractionConst_nonneg k a fun i hik ↦ lt_of_lt_of_le zero_lt_one (ha i hik))
    (linearRecContractionConst_lt_one k a ha)
    (linearRecOp_isQuasiContractionWith k c hc a ha h) hg hf

private lemma nat_le_three_halves_pow (n : ℕ) : (n : ℝ) ≤ (3 / 2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rcases k with _ | _ | k'
    · norm_num
    · norm_num
    · have hk_real : (2 : ℝ) ≤ ((k' + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k' + 2)
      rw [Nat.cast_succ, pow_succ']
      nlinarith

private lemma tsum_pnat_two_inv_eq_top :
    (∑' _ : ℕ+, (2 : ℝ≥0∞)⁻¹) = ⊤ := by
  by_contra hne
  let S : ℝ := (∑' _ : ℕ+, (2 : ℝ≥0∞)⁻¹).toReal
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * S)
  let s : Finset ℕ+ := (Finset.range N).map ⟨Nat.succPNat, Nat.succPNat_injective⟩
  have hcard : s.card = N := by simp [s]
  have hsum_le : (∑ _ ∈ s, (2 : ℝ≥0∞)⁻¹) ≤ ∑' _ : ℕ+, (2 : ℝ≥0∞)⁻¹ := sum_le_tsum s
  have hsum_eq : (∑ _ ∈ s, (2 : ℝ≥0∞)⁻¹) = (N : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ := by
    rw [Finset.sum_const, hcard, nsmul_eq_mul]
  rw [hsum_eq] at hsum_le
  have hreal := ENNReal.toReal_mono hne hsum_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    at hreal
  linarith

private lemma two_mul_le_two_pow {k : ℕ} (hk : 1 ≤ k) : 2 * k ≤ 2 ^ k := by
  induction k with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm
    · norm_num
    · have hih := ih hm
      have h2m : 2 ≤ 2 ^ m := by
        have h1 : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right zero_lt_two hm
        simpa using h1
      calc 2 * (m + 1) = 2 * m + 2 := by ring
        _ ≤ 2 ^ m + 2 ^ m := add_le_add hih h2m
        _ = 2 ^ (m + 1) := by rw [pow_succ']; ring

private lemma nat_succ_le_pow_of_one_lt {b : ℕ+} (hb : 1 < b) (k : ℕ+) :
    (k : ℕ) + 1 ≤ (b : ℕ) ^ (k : ℕ) := by
  have hnat : ∀ m : ℕ, 1 ≤ m → m + 1 ≤ (b : ℕ) ^ m := by
    intro m hm
    induction m with
    | zero => omega
    | succ j ih =>
      rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj
      · have hb2 : 2 ≤ (b : ℕ) := hb
        simpa using hb2
      · have hih := ih hj
        have hb2 : 2 ≤ (b : ℕ) := hb
        calc (j + 1) + 1 ≤ 2 * (j + 1) := by omega
          _ ≤ (b : ℕ) * (b : ℕ) ^ j := Nat.mul_le_mul hb2 hih
          _ = (b : ℕ) ^ (j + 1) := by rw [pow_succ']
  exact hnat k.1 k.2

private def powPred (b m : ℕ+) : ℕ+ :=
  ⟨(b : ℕ) ^ ((m : ℕ) - 1), pow_pos b.pos _⟩

private lemma powPred_one (b : ℕ+) : powPred b 1 = 1 :=
  PNat.eq (by simp [powPred])

private lemma powPred_succ (b k : ℕ+) :
    powPred b ⟨(k : ℕ) + 1, Nat.succ_pos _⟩ = b ^ (k : ℕ) :=
  PNat.eq (by simp [powPred, PNat.pow_coe])

private lemma powPred_add_one (b k : ℕ+) :
    powPred b (k + 1) = b ^ (k : ℕ) :=
  PNat.eq (by simp [powPred, PNat.add_coe, PNat.pow_coe])

private lemma powPred_sub_one (b m : ℕ+) (hm : 1 < m) :
    powPred b m = b ^ ((⟨(m : ℕ) - 1, Nat.sub_pos_of_lt hm⟩ : ℕ+) : ℕ) :=
  PNat.eq (by simp [powPred, PNat.pow_coe])

/-- Erratum counterexample (`\label{reclinearDC}`, lines 781–793): for $b = 2$ and the
everywhere-finite complexity function $h(n) = 1 / n \in \mathcal{C}$, the sampled sequence
$r(m) = h(2^{m-1}) = 2^{-(m-1)}$ fails the complexity-space summability condition
$\sum_{m=1}^\infty 2^{-m} r(m)^{-1} < \infty$. -/
theorem erratum_dcToLinear_sampled_not_in_complexitySpace :
    ∃ h : Metric.ComplexitySpace, (∀ n : ℕ+, h n ≠ ⊤) ∧
      (∑' m : ℕ+, (2 : ℝ≥0∞)⁻¹ ^ (m : ℕ) *
        (h ⟨2 ^ ((m : ℕ) - 1), pow_pos zero_lt_two _⟩)⁻¹) = ⊤ ∧
      ¬ ∃ r : Metric.ComplexitySpace,
        ∀ m : ℕ+, r m = h ⟨2 ^ ((m : ℕ) - 1), pow_pos zero_lt_two _⟩ := by
  have hsum_geom : Summable (fun n : ℕ ↦ (3 / 4 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have htsum_ne : (∑' n : ℕ+, (2 : ℝ≥0∞)⁻¹ ^ (n : ℕ) * (ENNReal.ofReal (n : ℝ)⁻¹)⁻¹) ≠ ⊤ := by
    refine ne_top_of_le_ne_top
      (@ENNReal.ofReal_ne_top (∑' n : ℕ, (3 / 4 : ℝ) ^ n)) ?_
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    have hterm : ∀ n : ℕ+,
        (2 : ℝ≥0∞)⁻¹ ^ (n : ℕ) * (ENNReal.ofReal (n : ℝ)⁻¹)⁻¹ =
          ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (n : ℕ) * (n : ℝ)) := fun n ↦ by
      have hn : (0 : ℝ) < (n : ℝ) := by positivity
      have hpow_n : (2 : ℝ≥0∞)⁻¹ ^ (n : ℕ) = ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (n : ℕ)) := by
        rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two,
          ENNReal.ofReal_ofNat]
      rw [← ENNReal.ofReal_inv_of_pos (inv_pos.mpr hn), inv_inv, hpow_n,
        ← ENNReal.ofReal_mul (by positivity)]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
    refine ENNReal.ofReal_le_ofReal ?_
    have hle_sum : ∑ n ∈ s, (2 : ℝ)⁻¹ ^ (n : ℕ) * (n : ℝ) ≤
        ∑ n ∈ s.image PNat.val, (3 / 4 : ℝ) ^ n := by
      rw [Finset.sum_image (fun x _ y _ hxy ↦ PNat.eq hxy)]
      refine Finset.sum_le_sum fun n _ ↦ ?_
      have hn := nat_le_three_halves_pow (n : ℕ)
      calc (2 : ℝ)⁻¹ ^ (n : ℕ) * (n : ℝ)
          ≤ (2 : ℝ)⁻¹ ^ (n : ℕ) * (3 / 2 : ℝ) ^ (n : ℕ) :=
            mul_le_mul_of_nonneg_left hn (by positivity)
        _ = (3 / 4 : ℝ) ^ (n : ℕ) := by rw [← mul_pow]; norm_num
    exact hle_sum.trans (hsum_geom.sum_le_tsum _ fun _ _ ↦ by positivity)
  let h : Metric.ComplexitySpace :=
    { toFun := fun n ↦ ENNReal.ofReal (n : ℝ)⁻¹
      pos' := fun n ↦ ENNReal.ofReal_pos.mpr (inv_pos.mpr (by positivity))
      summable' := htsum_ne }
  have hfin : ∀ n : ℕ+, h n ≠ ⊤ := fun _ ↦ ENNReal.ofReal_ne_top
  have hdiv : (∑' m : ℕ+, (2 : ℝ≥0∞)⁻¹ ^ (m : ℕ) *
      (h ⟨2 ^ ((m : ℕ) - 1), pow_pos zero_lt_two _⟩)⁻¹) = ⊤ := by
    have hconst : (fun m : ℕ+ ↦ (2 : ℝ≥0∞)⁻¹ ^ (m : ℕ) *
        (h ⟨2 ^ ((m : ℕ) - 1), pow_pos zero_lt_two _⟩)⁻¹) = fun _ ↦ (2 : ℝ≥0∞)⁻¹ := by
      ext m
      have hpos : (0 : ℝ) < (2 : ℝ) ^ ((m : ℕ) - 1) := by positivity
      change (2 : ℝ≥0∞)⁻¹ ^ (m : ℕ) * (ENNReal.ofReal ((2 ^ ((m : ℕ) - 1) : ℕ) : ℝ)⁻¹)⁻¹ =
        (2 : ℝ≥0∞)⁻¹
      rw [Nat.cast_pow, Nat.cast_ofNat, ← ENNReal.ofReal_inv_of_pos (inv_pos.mpr hpos), inv_inv]
      have hpow_m : (2 : ℝ≥0∞)⁻¹ ^ (m : ℕ) = ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (m : ℕ)) := by
        rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two,
          ENNReal.ofReal_ofNat]
      rw [hpow_m, ← ENNReal.ofReal_mul (by positivity)]
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero m.ne_zero
      rw [hj, Nat.succ_sub_one]
      have hreal : (2 : ℝ)⁻¹ ^ (j + 1) * (2 : ℝ) ^ j = (2 : ℝ)⁻¹ := by
        rw [pow_succ', mul_assoc, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow, mul_one]
      rw [hreal, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
    rw [hconst, tsum_pnat_two_inv_eq_top]
  refine ⟨h, hfin, hdiv, ?_⟩
  rintro ⟨r, hr⟩
  have hsum_r := r.tsum_inv_ne_top
  simp_rw [hr] at hsum_r
  exact hsum_r hdiv

/-- Erratum counterexample (`\label{reclinearDC}`, line 815): an arbitrary comparison function
$g \in \mathcal{C}_{2, 1}$ need not sample to an element of $\mathcal{C}$ along $m \mapsto 2^{m-1}$.
-/
theorem erratum_dcSubspace_sampled_not_in_complexitySpace :
    ∃ g : Metric.ComplexitySpace.dcSubspace 2 1,
      ¬ ∃ g_sub : Metric.ComplexitySpace,
        ∀ m : ℕ+, g_sub m = (g : Metric.ComplexitySpace)
          ⟨2 ^ ((m : ℕ) - 1), pow_pos zero_lt_two _⟩ := by
  classical
  let toFun : ℕ+ → ℝ≥0∞ := fun n ↦
    if n = 1 then 1
    else if ∃ k : ℕ+, n = (2 : ℕ+) ^ (k : ℕ) then ENNReal.ofReal ((n : ℝ)⁻¹) else ⊤
  have hpos : ∀ n : ℕ+, 0 < toFun n := fun n ↦ by
    dsimp only [toFun]
    split_ifs
    · exact zero_lt_one
    · exact ENNReal.ofReal_pos.mpr (inv_pos.mpr (by positivity))
    · exact ENNReal.zero_lt_top
  have htsum : (∑' n : ℕ+, (2 : ℝ≥0∞)⁻¹ ^ (n : ℕ) * (toFun n)⁻¹) ≠ ⊤ := by
    have hgeom : (∑' k : ℕ+, (2 : ℝ≥0∞)⁻¹ ^ (k : ℕ)) ≤ 1 := by
      have hconv : (∑' k : ℕ+, (2 : ℝ≥0∞)⁻¹ ^ (k : ℕ)) =
          ∑' j : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (j + 1) :=
        (Equiv.tsum_eq Equiv.pnatEquivNat.symm fun k : ℕ+ ↦ (2 : ℝ≥0∞)⁻¹ ^ (k : ℕ)).symm
      rw [hconv, ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv,
        ENNReal.inv_mul_cancel (by simp) (by simp)]
    have hbound_ne : (2 : ℝ≥0∞)⁻¹ + 1 ≠ ⊤ := by simp
    refine ne_top_of_le_ne_top hbound_ne ?_
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    let s₁ : Finset ℕ+ := s.filter fun n ↦ n = 1
    let s₂ : Finset ℕ+ := s.filter fun n ↦ n ≠ 1 ∧ ∃ k : ℕ+, n = (2 : ℕ+) ^ (k : ℕ)
    let f_term : ℕ+ → ℝ≥0∞ := fun n ↦ (2 : ℝ≥0∞)⁻¹ ^ (n : ℕ) * (toFun n)⁻¹
    have hsub_le : ∑ n ∈ s, f_term n ≤ ∑ n ∈ s₁, f_term n + ∑ n ∈ s₂, f_term n := by
      rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun n _ h1 h2 ↦ h2.1 h1)]
      refine Finset.sum_le_sum_of_ne_zero fun n hn hnz ↦ ?_
      have hn_s : n ∈ s := Finset.mem_of_subset (fun x hx ↦ hx) hn
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases h1 : n = 1
      · exact Or.inl ⟨hn_s, h1⟩
      · right
        refine ⟨hn_s, h1, ?_⟩
        by_contra hnot
        apply hnz
        dsimp only [f_term, toFun]
        rw [ite_eq_right h1, ite_eq_right hnot, ENNReal.inv_top, mul_zero]
    have hs₁_le : ∑ n ∈ s₁, f_term n ≤ (2 : ℝ≥0∞)⁻¹ := by
      have hs₁_sub : s₁ ⊆ {1} := fun n hn ↦
        Finset.mem_singleton.mpr (Finset.mem_filter.mp hn).2
      refine (Finset.sum_le_sum_of_subset hs₁_sub).trans ?_
      simp [f_term, toFun]
    have hs₂_le : ∑ n ∈ s₂, f_term n ≤ ∑' k : ℕ+, (2 : ℝ≥0∞)⁻¹ ^ (k : ℕ) := by
      have hterm_pow : ∀ k : ℕ+, f_term ((2 : ℕ+) ^ (k : ℕ)) ≤ (2 : ℝ≥0∞)⁻¹ ^ (k : ℕ) := by
        intro k
        have hgt : (1 : ℕ+) < (2 : ℕ+) ^ (k : ℕ) := by
          rw [← PNat.coe_lt_coe, PNat.pow_coe, PNat.val_ofNat]
          exact one_lt_pow₀ one_lt_two_pnat k.ne_zero
        dsimp only [f_term, toFun]
        rw [ite_eq_right hgt.ne', ite_eq_left ⟨k, rfl⟩]
        have h2k_pos : (0 : ℝ) < (((2 : ℕ+) ^ (k : ℕ) : ℕ+) : ℕ) := by positivity
        rw [← ENNReal.ofReal_inv_of_pos (inv_pos.mpr h2k_pos), inv_inv]
        have hcoe : ((((2 : ℕ+) ^ (k : ℕ) : ℕ+) : ℕ) : ℝ≥0∞) = (2 : ℝ≥0∞) ^ (k : ℕ) := by
          rw [PNat.pow_coe, PNat.val_ofNat, Nat.cast_pow, Nat.cast_ofNat]
        rw [ENNReal.ofReal_natCast, hcoe]
        have h2pow_le : (k : ℕ) + (k : ℕ) ≤ 2 ^ (k : ℕ) := by
          simpa [two_mul] using two_mul_le_two_pow k.pos
        have hsplit : (2 : ℝ≥0∞)⁻¹ ^ (((2 : ℕ+) ^ (k : ℕ) : ℕ+) : ℕ) =
            (2 : ℝ≥0∞)⁻¹ ^ ((((2 : ℕ+) ^ (k : ℕ) : ℕ+) : ℕ) - (k : ℕ)) *
              (2 : ℝ≥0∞)⁻¹ ^ (k : ℕ) := by
          rw [← pow_add, PNat.pow_coe, PNat.val_ofNat]
          congr 1
          omega
        rw [hsplit, mul_assoc, ← mul_pow, ENNReal.inv_mul_cancel two_ne_zero (by simp),
          one_pow, mul_one, PNat.pow_coe, PNat.val_ofNat]
        exact pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
      let kMap₀ : ℕ+ → ℕ+ :=
        fun n ↦ ⟨max (Nat.log 2 (n : ℕ)) 1, lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)⟩
      have hterm_n : ∀ n ∈ s₂, f_term n ≤ (2 : ℝ≥0∞)⁻¹ ^ (kMap₀ n : ℕ) := by
        intro n hn
        obtain ⟨_, k, rfl⟩ := (Finset.mem_filter.mp hn).2
        have hlog : Nat.log 2 (((2 : ℕ+) ^ (k : ℕ) : ℕ+) : ℕ) = (k : ℕ) := by
          rw [PNat.pow_coe, PNat.val_ofNat]; exact Nat.log_pow one_lt_two (k : ℕ)
        have hkeq : kMap₀ ((2 : ℕ+) ^ (k : ℕ)) = k := PNat.eq (by
          change max (Nat.log 2 (((2 : ℕ+) ^ (k : ℕ) : ℕ+) : ℕ)) 1 = (k : ℕ)
          rw [hlog]
          exact max_eq_left k.pos)
        rw [hkeq]
        exact hterm_pow k
      have hinj : Set.InjOn kMap₀ (s₂ : Set ℕ+) := by
        intro n₁ hn₁ n₂ hn₂ heq
        obtain ⟨_, k₁, rfl⟩ := (Finset.mem_filter.mp hn₁).2
        obtain ⟨_, k₂, rfl⟩ := (Finset.mem_filter.mp hn₂).2
        have hlog1 : Nat.log 2 (((2 : ℕ+) ^ (k₁ : ℕ) : ℕ+) : ℕ) = (k₁ : ℕ) := by
          rw [PNat.pow_coe, PNat.val_ofNat]; exact Nat.log_pow one_lt_two (k₁ : ℕ)
        have hlog2 : Nat.log 2 (((2 : ℕ+) ^ (k₂ : ℕ) : ℕ+) : ℕ) = (k₂ : ℕ) := by
          rw [PNat.pow_coe, PNat.val_ofNat]; exact Nat.log_pow one_lt_two (k₂ : ℕ)
        have hval := congrArg PNat.val heq
        change max (Nat.log 2 (((2 : ℕ+) ^ (k₁ : ℕ) : ℕ+) : ℕ)) 1 =
          max (Nat.log 2 (((2 : ℕ+) ^ (k₂ : ℕ) : ℕ+) : ℕ)) 1 at hval
        rw [hlog1, hlog2, max_eq_left k₁.pos, max_eq_left k₂.pos] at hval
        have hk : k₁ = k₂ := PNat.eq hval
        rw [hk]
      let kSet : Finset ℕ+ := s₂.image kMap₀
      have hsum_map : ∑ n ∈ s₂, f_term n ≤ ∑ k ∈ kSet, (2 : ℝ≥0∞)⁻¹ ^ (k : ℕ) := by
        calc ∑ n ∈ s₂, f_term n
            ≤ ∑ n ∈ s₂, (2 : ℝ≥0∞)⁻¹ ^ (kMap₀ n : ℕ) := Finset.sum_le_sum hterm_n
          _ = ∑ k ∈ kSet, (2 : ℝ≥0∞)⁻¹ ^ (k : ℕ) :=
              (Finset.sum_image (f := fun k : ℕ+ ↦ (2 : ℝ≥0∞)⁻¹ ^ (k : ℕ)) hinj).symm
      exact hsum_map.trans (sum_le_tsum kSet)
    exact hsub_le.trans (add_le_add hs₁_le (hs₂_le.trans hgeom))
  let gFun : Metric.ComplexitySpace :=
    { toFun := toFun, pos' := hpos, summable' := htsum }
  let g : Metric.ComplexitySpace.dcSubspace 2 1 :=
    ⟨gFun, ⟨by simp [gFun, toFun], fun n hn hnot ↦ by simp [gFun, toFun, hn.ne', hnot]⟩⟩
  refine ⟨g, ?_⟩
  rintro ⟨g_sub, hg_sub⟩
  have hsum_g : (∑' m : ℕ+, (2 : ℝ≥0∞)⁻¹ ^ (m : ℕ) * (g_sub m)⁻¹) = ⊤ := by
    have hconst : (fun m : ℕ+ ↦ (2 : ℝ≥0∞)⁻¹ ^ (m : ℕ) * (g_sub m)⁻¹) =
        fun _ ↦ (2 : ℝ≥0∞)⁻¹ := by
      ext m
      rw [hg_sub m]
      have hgm : (g : Metric.ComplexitySpace) (powPred 2 m) =
          ENNReal.ofReal ((2 : ℝ) ^ ((m : ℕ) - 1))⁻¹ := by
        rcases eq_or_lt_of_le (one_le : 1 ≤ m) with rfl | hm1
        · rw [powPred_one]
          simp only [g, gFun, Metric.ComplexitySpace.coe_mk, toFun, ↓reduceIte,
            PNat.val_ofNat, Nat.sub_self, pow_zero, inv_one, ENNReal.ofReal_one]
        · let km : ℕ+ := ⟨(m : ℕ) - 1, Nat.sub_pos_of_lt hm1⟩
          have heq_pow : powPred 2 m = (2 : ℕ+) ^ (km : ℕ) := powPred_sub_one 2 m hm1
          have hgt1 : (2 : ℕ+) ^ (km : ℕ) ≠ 1 := by
            have hpow_gt : (1 : ℕ+) < (2 : ℕ+) ^ (km : ℕ) := by
              rw [← PNat.coe_lt_coe, PNat.pow_coe, PNat.val_ofNat]
              exact one_lt_pow₀ one_lt_two_pnat km.ne_zero
            exact hpow_gt.ne'
          rw [heq_pow]
          change toFun ((2 : ℕ+) ^ (km : ℕ)) = _
          dsimp only [toFun]
          rw [ite_eq_right hgt1, ite_eq_left ⟨km, rfl⟩, PNat.pow_coe, PNat.val_ofNat,
            Nat.cast_pow, Nat.cast_ofNat]
          dsimp only [km]
          rfl
      change (2 : ℝ≥0∞)⁻¹ ^ (m : ℕ) * ((g : Metric.ComplexitySpace) (powPred 2 m))⁻¹ =
        (2 : ℝ≥0∞)⁻¹
      rw [hgm]
      have hpos_m : (0 : ℝ) < (2 : ℝ) ^ ((m : ℕ) - 1) := by positivity
      rw [← ENNReal.ofReal_inv_of_pos (inv_pos.mpr hpos_m), inv_inv]
      have hpow_m : (2 : ℝ≥0∞)⁻¹ ^ (m : ℕ) = ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (m : ℕ)) := by
        rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two,
          ENNReal.ofReal_ofNat]
      rw [hpow_m, ← ENNReal.ofReal_mul (by positivity)]
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero m.ne_zero
      rw [hj, Nat.succ_sub_one]
      have hreal : (2 : ℝ)⁻¹ ^ (j + 1) * (2 : ℝ) ^ j = (2 : ℝ)⁻¹ := by
        rw [pow_succ', mul_assoc, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow, mul_one]
      rw [hreal, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
    rw [hconst, tsum_pnat_two_inv_eq_top]
  exact g_sub.tsum_inv_ne_top hsum_g

/-- Erratum counterexample (`\label{reclinearDC}`, line 815): applying Theorem `SchT2` with
$k = 1$ and $a_1 = a > 1$ produces contraction constant `1 / (2 * a) < 1 / 2` (for instance
`1 / 4 ≠ 1 / 2` when $a = 2$) with respect to coordinate weights $2^{-m}$ rather than
$2^{-b^{m-1}}$. -/
theorem erratum_dcToLinear_contractionConst_mismatch (a : ℕ+) (ha : 1 < a) :
    linearRecContractionConst 1 (fun _ ↦ (a : ℝ)) = 1 / (2 * (a : ℝ)) ∧
      linearRecContractionConst 1 (fun _ ↦ (a : ℝ)) < 1 / 2 ∧
      linearRecContractionConst 1 (fun _ ↦ (2 : ℝ)) = 1 / 4 ∧
      linearRecContractionConst 1 (fun _ ↦ (2 : ℝ)) ≠ 1 / 2 := by
  have hformula : ∀ x : ℝ, linearRecContractionConst 1 (fun _ ↦ x) = 1 / (2 * x) := fun x ↦ by
    have hsing : Finset.Icc (1 : ℕ+) 1 = {1} := by
      ext i
      rw [Finset.mem_Icc, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ h ▸ ⟨le_rfl, le_rfl⟩⟩
    dsimp only [linearRecContractionConst]
    simp_rw [hsing, Finset.sup'_singleton]
    norm_num
  have ha_real : (1 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have h1 := hformula (a : ℝ)
  have h2 : linearRecContractionConst 1 (fun _ ↦ (a : ℝ)) < 1 / 2 := by
    rw [h1, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h3 : linearRecContractionConst 1 (fun _ ↦ (2 : ℝ)) = 1 / 4 := by
    rw [hformula 2]
    norm_num
  have h4 : linearRecContractionConst 1 (fun _ ↦ (2 : ℝ)) ≠ 1 / 2 := by
    rw [h3]
    norm_num
  exact ⟨h1, h2, h3, h4⟩

private lemma mem_fixedPoints_dcOp_powPred {a b : ℕ+} (hb : 1 < b) {c : ℝ} (hc : 0 < c)
    (h : Metric.ComplexitySpace) {fT : Metric.ComplexitySpace.dcSubspace b c}
    (hfT : fT ∈ Function.fixedPoints (dcOp a b c hc h)) (k : ℕ+) :
    (fT : Metric.ComplexitySpace) (b ^ (k : ℕ)) =
      (a : ℝ≥0∞) * (fT : Metric.ComplexitySpace) (powPred b k) + h (b ^ (k : ℕ)) :=
  (mem_fixedPoints_dcOp_iff a b hb c hc h fT).mp hfT k

private lemma dcFixedPoint_powPred_ge (a b : ℕ+) (hb : 1 < b) (c : ℝ) (hc : 0 < c)
    (h : Metric.ComplexitySpace) {fT : Metric.ComplexitySpace.dcSubspace b c}
    (hfT : fT ∈ Function.fixedPoints (dcOp a b c hc h)) :
    ∀ m : ℕ+, ENNReal.ofReal c ≤ (fT : Metric.ComplexitySpace) (powPred b m) := by
  suffices hnat : ∀ (N : ℕ) (m : ℕ+), (m : ℕ) = N →
      ENNReal.ofReal c ≤ (fT : Metric.ComplexitySpace) (powPred b m) from
    fun m ↦ hnat (m : ℕ) m rfl
  intro N
  induction N with
  | zero => intro m hm; exact False.elim (Nat.ne_of_gt m.pos hm)
  | succ j ih =>
    intro m hm
    rcases eq_or_lt_of_le (one_le : 1 ≤ m) with rfl | hm1
    · rw [powPred_one b, fT.2.1]
    · let m_prev : ℕ+ := ⟨(m : ℕ) - 1, Nat.sub_pos_of_lt (show (1 : ℕ) < (m : ℕ) from hm1)⟩
      have hm_nat : 1 < (m : ℕ) := hm1
      have hm_prev_val : (m_prev : ℕ) = (m : ℕ) - 1 := rfl
      have hm_eq : m = m_prev + 1 := PNat.eq (by
        change (m : ℕ) = (m_prev : ℕ) + 1
        rw [hm_prev_val]
        omega)
      have hm_prev_eq : (m_prev : ℕ) = j := by
        rw [hm_prev_val]
        omega
      rw [hm_eq, powPred_add_one b m_prev, mem_fixedPoints_dcOp_powPred hb hc h hfT m_prev]
      have ha1 : (1 : ℝ≥0∞) ≤ (a : ℝ≥0∞) := by exact_mod_cast (one_le : 1 ≤ a)
      calc ENNReal.ofReal c = (1 : ℝ≥0∞) * ENNReal.ofReal c := (one_mul _).symm
        _ ≤ (a : ℝ≥0∞) * (fT : Metric.ComplexitySpace) (powPred b m_prev) :=
          mul_le_mul' ha1 (ih m_prev hm_prev_eq)
        _ ≤ (a : ℝ≥0∞) * (fT : Metric.ComplexitySpace) (powPred b m_prev) +
            h (b ^ (m_prev : ℕ)) := le_self_add

/-- Unconditional sampled recurrence: without assuming `r ∈ C`, any fixed
point $f_T \in \mathcal{C}_{b, c}$ of `dcOp a b c hc h` induces a sampled complexity function
$S(m) = f_T(b^{m-1})$ in `Metric.ComplexitySpace.linearRecSubspace 1 (fun _ ↦ c)` solving
$S(1) = c$ and $S(m + 1) = a S(m) + h(b^m)$ for all $m \in \mathbb{N}^+$. -/
theorem dcRecurrence_sampled_mem_linearRecSubspace (a b : ℕ+) (hb : 1 < b)
    (c : ℝ) (hc : 0 < c) (h : Metric.ComplexitySpace)
    {fT : Metric.ComplexitySpace.dcSubspace b c}
    (hfT : fT ∈ Function.fixedPoints (dcOp a b c hc h)) :
    ∃ S : Metric.ComplexitySpace.linearRecSubspace 1 (fun _ ↦ c),
      (∀ m : ℕ+,
        (S : Metric.ComplexitySpace) m =
          (fT : Metric.ComplexitySpace) ⟨(b : ℕ) ^ ((m : ℕ) - 1), pow_pos b.pos _⟩) ∧
      (S : Metric.ComplexitySpace) 1 = ENNReal.ofReal c ∧
      ∀ m : ℕ+, (S : Metric.ComplexitySpace) (m + 1) =
        (a : ℝ≥0∞) * (S : Metric.ComplexitySpace) m + h (b ^ (m : ℕ)) := by
  have hge := dcFixedPoint_powPred_ge a b hb c hc h hfT
  let S_fun : Metric.ComplexitySpace :=
    Metric.ComplexitySpace.ofLowerBound
      (fun m : ℕ+ ↦ (fT : Metric.ComplexitySpace) (powPred b m)) c hc hge
  let S : Metric.ComplexitySpace.linearRecSubspace 1 (fun _ ↦ c) :=
    ⟨S_fun, fun i hi ↦ by
      have hi1 : i = 1 := le_antisymm hi one_le
      subst hi1
      change (fT : Metric.ComplexitySpace) (powPred b 1) = ENNReal.ofReal c
      rw [powPred_one b, fT.2.1]⟩
  refine ⟨S, fun _ ↦ rfl, S.2 1 le_rfl, fun m ↦ ?_⟩
  change (fT : Metric.ComplexitySpace) (powPred b (m + 1)) =
    (a : ℝ≥0∞) * (fT : Metric.ComplexitySpace) (powPred b m) + h (b ^ (m : ℕ))
  rw [powPred_add_one b m, mem_fixedPoints_dcOp_powPred hb hc h hfT m]

private def logSucc (b n : ℕ+) : ℕ+ :=
  ⟨Nat.log (b : ℕ) (n : ℕ) + 1, Nat.succ_pos _⟩

private lemma logSucc_pow (b : ℕ+) (hb : 1 < b) (k : ℕ+) :
    logSucc b (b ^ (k : ℕ)) = k + 1 := by
  apply PNat.eq
  simp only [logSucc, PNat.mk_coe, PNat.pow_coe, PNat.add_coe, PNat.val_ofNat]
  rw [Nat.log_pow (show 1 < (b : ℕ) from hb) (k : ℕ)]

private noncomputable def liftToDCSubspaceFun (b : ℕ+) (c : ℝ)
    (s : Metric.ComplexitySpace.linearRecSubspace 1 (fun _ ↦ c)) (n : ℕ+) : ℝ≥0∞ := by
  classical
  exact if n = 1 then ENNReal.ofReal c
    else if ∃ k : ℕ+, n = b ^ (k : ℕ) then (s : Metric.ComplexitySpace) (logSucc b n)
    else ⊤

private noncomputable def liftToDCSubspace (b : ℕ+) (hb : 1 < b) (c : ℝ) (hc : 0 < c)
    (s : Metric.ComplexitySpace.linearRecSubspace 1 (fun _ ↦ c)) :
    Metric.ComplexitySpace.dcSubspace b c := by
  classical
  have hpos : ∀ n : ℕ+, 0 < liftToDCSubspaceFun b c s n := fun n ↦ by
    dsimp only [liftToDCSubspaceFun]
    split_ifs
    · exact ENNReal.ofReal_pos.mpr hc
    · exact (s : Metric.ComplexitySpace).pos _
    · exact ENNReal.zero_lt_top
  have htsum :
      (∑' n : ℕ+, (2 : ℝ≥0∞)⁻¹ ^ (n : ℕ) * (liftToDCSubspaceFun b c s n)⁻¹) ≠ ⊤ := by
    have hbound_ne :
        (2 : ℝ≥0∞)⁻¹ * (ENNReal.ofReal c)⁻¹ +
          ∑' m : ℕ+, (2 : ℝ≥0∞)⁻¹ ^ (m : ℕ) * ((s : Metric.ComplexitySpace) m)⁻¹ ≠ ⊤ :=
      ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr two_ne_zero)
          (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hc).ne'),
          (s : Metric.ComplexitySpace).tsum_inv_ne_top⟩
    refine ne_top_of_le_ne_top hbound_ne ?_
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun fin ↦ ?_
    let fin₁ : Finset ℕ+ := fin.filter fun n ↦ n = 1
    let fin₂ : Finset ℕ+ := fin.filter fun n ↦ n ≠ 1 ∧ ∃ k : ℕ+, n = b ^ (k : ℕ)
    let term : ℕ+ → ℝ≥0∞ := fun n ↦ (2 : ℝ≥0∞)⁻¹ ^ (n : ℕ) * (liftToDCSubspaceFun b c s n)⁻¹
    have hsub_le : ∑ n ∈ fin, term n ≤ ∑ n ∈ fin₁, term n + ∑ n ∈ fin₂, term n := by
      rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun n _ h1 h2 ↦ h2.1 h1)]
      refine Finset.sum_le_sum_of_ne_zero fun n hn hnz ↦ ?_
      have hn_fin : n ∈ fin := Finset.mem_of_subset (fun x hx ↦ hx) hn
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases h1 : n = 1
      · exact Or.inl ⟨hn_fin, h1⟩
      · right
        refine ⟨hn_fin, h1, ?_⟩
        by_contra hnot
        apply hnz
        dsimp only [term, liftToDCSubspaceFun]
        rw [ite_eq_right h1, ite_eq_right hnot, ENNReal.inv_top, mul_zero]
    have h1_le : ∑ n ∈ fin₁, term n ≤ (2 : ℝ≥0∞)⁻¹ * (ENNReal.ofReal c)⁻¹ := by
      refine (Finset.sum_le_sum_of_subset
        (fun n hn ↦ Finset.mem_singleton.mpr (Finset.mem_filter.mp hn).2)).trans ?_
      simp [term, liftToDCSubspaceFun]
    have h2_le : ∑ n ∈ fin₂, term n ≤
        ∑' m : ℕ+, (2 : ℝ≥0∞)⁻¹ ^ (m : ℕ) * ((s : Metric.ComplexitySpace) m)⁻¹ := by
      have hterm_le : ∀ n ∈ fin₂,
          term n ≤ (2 : ℝ≥0∞)⁻¹ ^ (logSucc b n : ℕ) *
            ((s : Metric.ComplexitySpace) (logSucc b n))⁻¹ := by
        intro n hn
        obtain ⟨h1, k, rfl⟩ := (Finset.mem_filter.mp hn).2
        dsimp only [term, liftToDCSubspaceFun]
        rw [ite_eq_right h1, ite_eq_left ⟨k, rfl⟩]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hpow_le : (logSucc b (b ^ (k : ℕ)) : ℕ) ≤ ((b ^ (k : ℕ) : ℕ+) : ℕ) := by
          rw [logSucc_pow b hb k, PNat.add_coe, PNat.val_ofNat, PNat.pow_coe]
          exact nat_succ_le_pow_of_one_lt hb k
        exact pow_le_pow_of_le_one (by positivity) (by norm_num) hpow_le
      have hinj : Set.InjOn (logSucc b) (fin₂ : Set ℕ+) := by
        intro n₁ hn₁ n₂ hn₂ heq
        obtain ⟨_, k₁, rfl⟩ := (Finset.mem_filter.mp hn₁).2
        obtain ⟨_, k₂, rfl⟩ := (Finset.mem_filter.mp hn₂).2
        rw [logSucc_pow b hb k₁, logSucc_pow b hb k₂] at heq
        have hval := congrArg PNat.val heq
        simp only [PNat.add_coe, PNat.val_ofNat] at hval
        have hk : k₁ = k₂ := PNat.eq (by omega)
        rw [hk]
      calc ∑ n ∈ fin₂, term n
          ≤ ∑ n ∈ fin₂, (2 : ℝ≥0∞)⁻¹ ^ (logSucc b n : ℕ) *
              ((s : Metric.ComplexitySpace) (logSucc b n))⁻¹ := Finset.sum_le_sum hterm_le
        _ = ∑ m ∈ fin₂.image (logSucc b), (2 : ℝ≥0∞)⁻¹ ^ (m : ℕ) *
              ((s : Metric.ComplexitySpace) m)⁻¹ :=
            (Finset.sum_image (f := fun m : ℕ+ ↦
              (2 : ℝ≥0∞)⁻¹ ^ (m : ℕ) * ((s : Metric.ComplexitySpace) m)⁻¹) hinj).symm
        _ ≤ ∑' m : ℕ+, (2 : ℝ≥0∞)⁻¹ ^ (m : ℕ) * ((s : Metric.ComplexitySpace) m)⁻¹ :=
            sum_le_tsum (fin₂.image (logSucc b))
    exact hsub_le.trans (add_le_add h1_le h2_le)
  exact ⟨{ toFun := liftToDCSubspaceFun b c s, pos' := hpos, summable' := htsum },
    ⟨by simp [liftToDCSubspaceFun],
      fun n hn hnot ↦ by simp [liftToDCSubspaceFun, hn.ne', hnot]⟩⟩

private lemma liftToDCSubspace_apply_gt (b : ℕ+) (hb : 1 < b) (c : ℝ) (hc : 0 < c)
    (s : Metric.ComplexitySpace.linearRecSubspace 1 (fun _ ↦ c)) (k : ℕ+) :
    (liftToDCSubspace b hb c hc s : Metric.ComplexitySpace) (b ^ (k : ℕ)) =
      (s : Metric.ComplexitySpace) (k + 1) := by
  classical
  have hgt : (1 : ℕ+) < b ^ (k : ℕ) := by
    rw [← PNat.coe_lt_coe, PNat.pow_coe, PNat.val_ofNat]
    exact one_lt_pow₀ hb k.ne_zero
  change liftToDCSubspaceFun b c s (b ^ (k : ℕ)) = _
  unfold liftToDCSubspaceFun
  rw [ite_eq_right hgt.ne', ite_eq_left ⟨k, rfl⟩, logSucc_pow b hb k]

private lemma liftToDCSubspace_apply_pow (b : ℕ+) (hb : 1 < b) (c : ℝ) (hc : 0 < c)
    (s : Metric.ComplexitySpace.linearRecSubspace 1 (fun _ ↦ c)) (m : ℕ+) :
    (liftToDCSubspace b hb c hc s : Metric.ComplexitySpace) (powPred b m) =
      (s : Metric.ComplexitySpace) m := by
  rcases eq_or_lt_of_le (one_le : 1 ≤ m) with rfl | hm1
  · rw [powPred_one b, (liftToDCSubspace b hb c hc s).2.1, s.2 1 le_rfl]
  · let k : ℕ+ := ⟨(m : ℕ) - 1, Nat.sub_pos_of_lt (show (1 : ℕ) < (m : ℕ) from hm1)⟩
    have hm_nat : 1 < (m : ℕ) := hm1
    have hk_val : (k : ℕ) = (m : ℕ) - 1 := rfl
    have hkm : k + 1 = m := PNat.eq (by
      change (k : ℕ) + 1 = (m : ℕ)
      rw [hk_val]
      omega)
    rw [← hkm, powPred_add_one b k, liftToDCSubspace_apply_gt b hb c hc s k, hkm]

private noncomputable def sampleLinearRec (b : ℕ+) (c : ℝ)
    (g : Metric.ComplexitySpace.dcSubspace b c) (g_sub : Metric.ComplexitySpace)
    (hg : ∀ m : ℕ+, g_sub m = (g : Metric.ComplexitySpace) (powPred b m)) :
    Metric.ComplexitySpace.linearRecSubspace 1 (fun _ ↦ c) :=
  ⟨g_sub, fun i hi ↦ by
    have hi1 : i = 1 := le_antisymm hi one_le
    subst hi1
    rw [hg 1, powPred_one b, g.2.1]⟩

private lemma linearRec_sum_singleton (a : ℕ+) (v : Metric.ComplexitySpace)
    (m : ℕ+) (hm : (1 : ℕ+) < m) :
    (∑ i ∈ (Finset.Icc (1 : ℕ+) 1).attach,
      ENNReal.ofReal (a : ℝ) *
        v ⟨(m : ℕ) - (i.1 : ℕ),
          Nat.sub_pos_of_lt (lt_of_le_of_lt (Finset.mem_Icc.mp i.2).2 hm)⟩) =
      (a : ℝ≥0∞) * v ⟨(m : ℕ) - 1, Nat.sub_pos_of_lt hm⟩ := by
  have hsing : (Finset.Icc (1 : ℕ+) 1).attach =
      {⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩} := by
    ext ⟨i, hi⟩
    have hi1 : i = 1 := le_antisymm (Finset.mem_Icc.mp hi).2 (Finset.mem_Icc.mp hi).1
    subst hi1
    simp
  rw [hsing, Finset.sum_singleton, ENNReal.ofReal_natCast]
  rfl

/-- Repaired conditional retrieval of Theorem `SchT` from Theorem `SchT2` (`\label{reclinearDC}`,
line 815): whenever $r(m) = h(b^{m-1})$ belongs to `Metric.ComplexitySpace`,
`schT2_existsUnique_fixedPoint` directly induces the unique divide-and-conquer fixed point
$f_T \in \mathcal{C}_{b, c}$ solving `\label{DCR}` with finite values on
$\{b^k \mid k \in \mathbb{N}^+\}$ and matching $s_T(m) = f_T(b^{m-1})$. -/
theorem dcRecurrence_as_linearRecurrence (a b : ℕ+) (ha : 1 < a) (hb : 1 < b)
    (c : ℝ) (hc : 0 < c) (h : Metric.ComplexitySpace) (hh : ∀ n : ℕ+, h n ≠ ⊤)
    (r : Metric.ComplexitySpace)
    (hr : ∀ m : ℕ+, r m = h ⟨(b : ℕ) ^ ((m : ℕ) - 1), pow_pos b.pos _⟩) :
    ∃ (fT : Metric.ComplexitySpace.dcSubspace b c)
      (sT : Metric.ComplexitySpace.linearRecSubspace 1 (fun _ ↦ c)),
      sT ∈ Function.fixedPoints
          (linearRecOp 1 (fun _ ↦ c) (fun _ _ ↦ hc) (fun _ ↦ (a : ℝ)) r) ∧
        fT ∈ Function.fixedPoints (dcOp a b c hc h) ∧
        (∀ k : ℕ+, (fT : Metric.ComplexitySpace) (b ^ (k : ℕ)) ≠ ⊤) ∧
        (∀ y : Metric.ComplexitySpace.dcSubspace b c,
          y ∈ Function.fixedPoints (dcOp a b c hc h) → y = fT) ∧
        ∀ m : ℕ+,
          (sT : Metric.ComplexitySpace) m =
            (fT : Metric.ComplexitySpace) ⟨(b : ℕ) ^ ((m : ℕ) - 1), pow_pos b.pos _⟩ := by
  have ha1 : ∀ i : ℕ+, i ≤ 1 → 1 ≤ (a : ℝ) := fun _ _ ↦ by exact_mod_cast ha.le
  have hr_fin : ∀ m : ℕ+, r m ≠ ⊤ := fun m ↦ hr m ▸ hh _
  obtain ⟨sT, ⟨hsT, hsT_fin⟩, hsT_uniq⟩ := schT2_existsUnique_fixedPoint
    1 (fun _ ↦ c) (fun _ _ ↦ hc) (fun _ ↦ (a : ℝ)) ha1 r hr_fin
  let fT := liftToDCSubspace b hb c hc sT
  have hs_rec := (mem_fixedPoints_linearRecOp_iff
    1 (fun _ ↦ c) (fun _ _ ↦ hc) (fun _ ↦ (a : ℝ)) r sT).mp hsT
  have hfT_fix : fT ∈ Function.fixedPoints (dcOp a b c hc h) := by
    rw [mem_fixedPoints_dcOp_iff a b hb c hc h]
    intro k
    have hk_gt : (1 : ℕ+) < k + 1 := by
      rw [← PNat.coe_lt_coe, PNat.add_coe, PNat.val_ofNat]
      exact Nat.succ_lt_succ k.pos
    have hk_pred : (⟨((k + 1 : ℕ+) : ℕ) - 1, Nat.sub_pos_of_lt hk_gt⟩ : ℕ+) = k := by
      apply PNat.eq
      simp [PNat.add_coe]
    rw [liftToDCSubspace_apply_gt b hb c hc sT k, hs_rec (k + 1) hk_gt,
      linearRec_sum_singleton a (sT : Metric.ComplexitySpace) (k + 1) hk_gt, hk_pred]
    change (a : ℝ≥0∞) * (sT : Metric.ComplexitySpace) k + r (k + 1) = _
    rw [← liftToDCSubspace_apply_pow b hb c hc sT k, hr (k + 1)]
    change _ =
      (a : ℝ≥0∞) * (fT : Metric.ComplexitySpace) (powPred b k) + h (b ^ (k : ℕ))
    rw [show (⟨(b : ℕ) ^ (((k + 1 : ℕ+) : ℕ) - 1), pow_pos b.pos _⟩ : ℕ+) = b ^ (k : ℕ) from by
      apply PNat.eq; simp [PNat.add_coe, PNat.pow_coe]]
  have hfT_fin : ∀ k : ℕ+, (fT : Metric.ComplexitySpace) (b ^ (k : ℕ)) ≠ ⊤ := fun k ↦ by
    rw [liftToDCSubspace_apply_gt b hb c hc sT k]
    exact hsT_fin (k + 1)
  have hfT_uniq : ∀ y : Metric.ComplexitySpace.dcSubspace b c,
      y ∈ Function.fixedPoints (dcOp a b c hc h) → y = fT := by
    intro y hy
    have hy_rec := (mem_fixedPoints_dcOp_iff a b hb c hc h y).mp hy
    have hy_ge := dcFixedPoint_powPred_ge a b hb c hc h hy
    let y_fun : Metric.ComplexitySpace :=
      Metric.ComplexitySpace.ofLowerBound
        (fun m : ℕ+ ↦ (y : Metric.ComplexitySpace) (powPred b m)) c hc hy_ge
    let y_sub : Metric.ComplexitySpace.linearRecSubspace 1 (fun _ ↦ c) :=
      ⟨y_fun, fun i hi ↦ by
        have hi1 : i = 1 := le_antisymm hi one_le
        subst hi1
        change (y : Metric.ComplexitySpace) (powPred b 1) = ENNReal.ofReal c
        rw [powPred_one b, y.2.1]⟩
    have hy_sub_fix : y_sub ∈ Function.fixedPoints
        (linearRecOp 1 (fun _ ↦ c) (fun _ _ ↦ hc) (fun _ ↦ (a : ℝ)) r) := by
      rw [mem_fixedPoints_linearRecOp_iff]
      intro m hm
      rw [linearRec_sum_singleton a (y_sub : Metric.ComplexitySpace) m hm]
      let km : ℕ+ := ⟨(m : ℕ) - 1, Nat.sub_pos_of_lt hm⟩
      change (y : Metric.ComplexitySpace) (powPred b m) =
        (a : ℝ≥0∞) * (y : Metric.ComplexitySpace) (powPred b km) + r m
      rw [powPred_sub_one b m hm]
      change (y : Metric.ComplexitySpace) (b ^ (km : ℕ)) = _
      rw [hy_rec km, hr m]
      rfl
    have hy_eq_sT : y_sub = sT := by
      apply hsT_uniq y_sub ⟨hy_sub_fix, ?_⟩
      intro m
      change (y : Metric.ComplexitySpace) (powPred b m) ≠ ⊤
      suffices hnat : ∀ (N : ℕ) (x : ℕ+), (x : ℕ) = N →
          (y : Metric.ComplexitySpace) (powPred b x) ≠ ⊤ from hnat (m : ℕ) m rfl
      intro N
      induction N with
      | zero => intro x hx; exact False.elim (Nat.ne_of_gt x.pos hx)
      | succ p ih =>
        intro x hx
        rcases eq_or_lt_of_le (one_le : 1 ≤ x) with rfl | hx1
        · rw [powPred_one b, y.2.1]
          exact ENNReal.ofReal_ne_top
        · let km : ℕ+ := ⟨(x : ℕ) - 1, Nat.sub_pos_of_lt (show (1 : ℕ) < (x : ℕ) from hx1)⟩
          have hx_nat : 1 < (x : ℕ) := hx1
          have hkm_val : (km : ℕ) = (x : ℕ) - 1 := rfl
          have hx_eq : x = km + 1 := PNat.eq (by
            change (x : ℕ) = (km : ℕ) + 1
            rw [hkm_val]
            omega)
          have hkm_eq : (km : ℕ) = p := by
            rw [hkm_val]
            omega
          rw [hx_eq, powPred_add_one b km, mem_fixedPoints_dcOp_powPred hb hc h hy km]
          exact ENNReal.add_ne_top.mpr
            ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top a) (ih km hkm_eq), hh _⟩
    apply Subtype.ext
    apply DFunLike.ext
    intro n
    rcases eq_or_lt_of_le (one_le : 1 ≤ n) with rfl | hn
    · rw [y.2.1, fT.2.1]
    · by_cases hpow : ∃ k : ℕ+, n = b ^ (k : ℕ)
      · obtain ⟨k, rfl⟩ := hpow
        have hy_kp1 : (y_sub : Metric.ComplexitySpace) (k + 1) =
            (y : Metric.ComplexitySpace) (b ^ (k : ℕ)) := by
          change (y : Metric.ComplexitySpace) (powPred b (k + 1)) = _
          rw [powPred_add_one b k]
        rw [← hy_kp1, hy_eq_sT, ← liftToDCSubspace_apply_gt b hb c hc sT k]
      · rw [y.2.2 n hn hpow, fT.2.2 n hn hpow]
  exact ⟨fT, sT, hsT, hfT_fix, hfT_fin, hfT_uniq,
    fun m ↦ (liftToDCSubspace_apply_pow b hb c hc sT m).symm⟩

private lemma dcSubspace_isBigO_of_sampled {b : ℕ+} (hb : 1 < b) {c : ℝ}
    {u v : Metric.ComplexitySpace.dcSubspace b c} {u_sub v_sub : Metric.ComplexitySpace}
    (hu : ∀ m : ℕ+, u_sub m = (u : Metric.ComplexitySpace) (powPred b m))
    (hv : ∀ m : ℕ+, v_sub m = (v : Metric.ComplexitySpace) (powPred b m))
    (hO : Metric.ComplexitySpace.IsBigO u_sub v_sub) :
    Metric.ComplexitySpace.IsBigO (u : Metric.ComplexitySpace) (v : Metric.ComplexitySpace) := by
  obtain ⟨C, hC, m₀, hm₀⟩ := hO
  refine ⟨C, hC, b ^ (m₀ : ℕ), fun n hn ↦ ?_⟩
  have hn_gt : 1 < n := by
    have h1 : (1 : ℕ+) < b ^ (m₀ : ℕ) := by
      rw [← PNat.coe_lt_coe, PNat.pow_coe, PNat.val_ofNat]
      exact one_lt_pow₀ hb m₀.ne_zero
    exact lt_of_lt_of_le h1 hn
  by_cases hpow : ∃ k : ℕ+, n = b ^ (k : ℕ)
  · obtain ⟨k, rfl⟩ := hpow
    have hmk : m₀ ≤ k := by
      rw [← PNat.coe_le_coe, PNat.pow_coe, PNat.pow_coe] at hn
      exact (Nat.pow_le_pow_iff_right hb).mp hn
    have hmk1 : m₀ ≤ k + 1 :=
      le_trans hmk (by change (k : ℕ) ≤ (k + 1 : ℕ+); simp [PNat.add_coe])
    have hbound := hm₀ (k + 1) hmk1
    rw [hu (k + 1), hv (k + 1), powPred_add_one b k] at hbound
    exact hbound
  · rw [u.2.2 n hn_gt hpow, v.2.2 n hn_gt hpow,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC).ne']

/-- Conditional retrieval of `SchT` asymptotic bounds (`\label{SchT}` parts 1 and 2) from
Theorem `SchT2` (line 815): given `r(m) = h(b^{m-1})` in `Metric.ComplexitySpace` and a
comparison function `g ∈ dcSubspace b c` whose sampled sequence `g_sub(m) = g(b^{m-1})` also
lies in `Metric.ComplexitySpace`, `schT2_isBigOmega` and `schT2_isBigO` yield `f_T ∈ Ω(g)` and
`f_T ∈ O(g)` respectively. -/
theorem dcRecurrence_bounds_from_schT2 (a b : ℕ+) (ha : 1 < a) (hb : 1 < b)
    (c : ℝ) (hc : 0 < c) (h : Metric.ComplexitySpace) (hh : ∀ n : ℕ+, h n ≠ ⊤)
    (r : Metric.ComplexitySpace)
    (hr : ∀ m : ℕ+, r m = h ⟨(b : ℕ) ^ ((m : ℕ) - 1), pow_pos b.pos _⟩)
    {fT : Metric.ComplexitySpace.dcSubspace b c}
    (hfT : fT ∈ Function.fixedPoints (dcOp a b c hc h))
    (g : Metric.ComplexitySpace.dcSubspace b c)
    (g_sub : Metric.ComplexitySpace)
    (hg_sub : ∀ m : ℕ+, g_sub m = (g : Metric.ComplexitySpace)
      ⟨(b : ℕ) ^ ((m : ℕ) - 1), pow_pos b.pos _⟩) :
    ((g ≤ dcOp a b c hc h g) →
      Metric.ComplexitySpace.IsBigOmega
        (fT : Metric.ComplexitySpace) (g : Metric.ComplexitySpace)) ∧
    ((dcOp a b c hc h g ≤ g) →
      Metric.ComplexitySpace.IsBigO
        (fT : Metric.ComplexitySpace) (g : Metric.ComplexitySpace)) := by
  obtain ⟨fT₀, sT, hsT, _, _, hfT_uniq, hsT_eq⟩ :=
    dcRecurrence_as_linearRecurrence a b ha hb c hc h hh r hr
  have hfT_eq : fT = fT₀ := hfT_uniq fT hfT
  subst hfT_eq
  have ha1 : ∀ i : ℕ+, i ≤ 1 → 1 ≤ (a : ℝ) := fun _ _ ↦ by exact_mod_cast ha.le
  let g_lin := sampleLinearRec b c g g_sub hg_sub
  have hlin_apply : ∀ (m km : ℕ+), km + 1 = m →
      (linearRecOp 1 (fun _ ↦ c) (fun _ _ ↦ hc) (fun _ ↦ (a : ℝ)) r g_lin :
          Metric.ComplexitySpace) m =
        (dcOp a b c hc h g : Metric.ComplexitySpace) (b ^ (km : ℕ)) := by
    intro m km hkm
    have hm : (1 : ℕ+) < m := by
      rw [← hkm, ← PNat.coe_lt_coe, PNat.add_coe, PNat.val_ofNat]
      exact Nat.succ_lt_succ km.pos
    have hm_pred : (⟨(m : ℕ) - 1, Nat.sub_pos_of_lt hm⟩ : ℕ+) = km := by
      apply PNat.eq
      simp [← hkm, PNat.add_coe]
    rw [linearRecOp_apply_gt _ _ _ _ _ _ hm,
      linearRec_sum_singleton a (g_lin : Metric.ComplexitySpace) m hm, hm_pred]
    change (a : ℝ≥0∞) * g_sub km + r m = _
    rw [hg_sub km, hr m, dcOp_apply_pow a b hb c hc h g km]
    change (a : ℝ≥0∞) * (g : Metric.ComplexitySpace) (powPred b km) + h (powPred b m) =
      (a : ℝ≥0∞) * (g : Metric.ComplexitySpace) (powPred b km) + h (b ^ (km : ℕ))
    rw [← hkm, powPred_add_one b km]
  constructor
  · intro hg
    have hg_lin :
        g_lin ≤ linearRecOp 1 (fun _ ↦ c) (fun _ _ ↦ hc) (fun _ ↦ (a : ℝ)) r g_lin := by
      intro m
      rcases le_or_gt m 1 with hm1 | hm1
      · have hm_eq : m = 1 := le_antisymm hm1 one_le
        subst hm_eq
        rw [g_lin.2 1 le_rfl, linearRecOp_apply_le _ _ _ _ _ _ le_rfl]
      · let km : ℕ+ := ⟨(m : ℕ) - 1, Nat.sub_pos_of_lt (show (1 : ℕ) < (m : ℕ) from hm1)⟩
        have hm_nat : 1 < (m : ℕ) := hm1
        have hkm_val : (km : ℕ) = (m : ℕ) - 1 := rfl
        have hkm : km + 1 = m := PNat.eq (by change (km : ℕ) + 1 = (m : ℕ); rw [hkm_val]; omega)
        rw [hlin_apply m km hkm]
        change g_sub m ≤ _
        rw [hg_sub m]
        change (g : Metric.ComplexitySpace) (powPred b m) ≤ _
        rw [← hkm, powPred_add_one b km]
        exact hg (b ^ (km : ℕ))
    exact Metric.ComplexitySpace.isBigOmega_iff_isBigO.mpr
      (dcSubspace_isBigO_of_sampled hb hg_sub hsT_eq
        (Metric.ComplexitySpace.isBigOmega_iff_isBigO.mp
          (schT2_isBigOmega 1 (fun _ ↦ c) (fun _ _ ↦ hc) (fun _ ↦ (a : ℝ)) ha1 r hsT hg_lin)))
  · intro hg
    have hg_lin :
        linearRecOp 1 (fun _ ↦ c) (fun _ _ ↦ hc) (fun _ ↦ (a : ℝ)) r g_lin ≤ g_lin := by
      intro m
      rcases le_or_gt m 1 with hm1 | hm1
      · have hm_eq : m = 1 := le_antisymm hm1 one_le
        subst hm_eq
        rw [linearRecOp_apply_le _ _ _ _ _ _ le_rfl, g_lin.2 1 le_rfl]
      · let km : ℕ+ := ⟨(m : ℕ) - 1, Nat.sub_pos_of_lt (show (1 : ℕ) < (m : ℕ) from hm1)⟩
        have hm_nat : 1 < (m : ℕ) := hm1
        have hkm_val : (km : ℕ) = (m : ℕ) - 1 := rfl
        have hkm : km + 1 = m := PNat.eq (by change (km : ℕ) + 1 = (m : ℕ); rw [hkm_val]; omega)
        rw [hlin_apply m km hkm]
        change _ ≤ g_sub m
        rw [hg_sub m]
        change _ ≤ (g : Metric.ComplexitySpace) (powPred b m)
        rw [← hkm, powPred_add_one b km]
        exact hg (b ^ (km : ℕ))
    exact dcSubspace_isBigO_of_sampled hb hsT_eq hg_sub
      (schT2_isBigO 1 (fun _ ↦ c) (fun _ _ ↦ hc) (fun _ ↦ (a : ℝ)) ha1 r hsT hg_lin)

/-- Non-vacuity benchmark for Theorem `SchT2`: the order-$2$ linear recurrence
$T(1) = 2$, $T(2) = 4$, $T(n) = T(n - 1) + T(n - 2) + 1$ ($n > 2$) admits a unique solution
$f_T \in \mathcal{C}_{2, 4}$ satisfying $f_T \in \mathcal{O}(2^n)$. -/
theorem linearRec_benchmark :
    ∃ fT : Metric.ComplexitySpace.linearRecSubspace 2 (fun i : ℕ+ ↦ (2 : ℝ) ^ (i : ℕ)),
      fT ∈ Function.fixedPoints
        (linearRecOp 2 (fun i : ℕ+ ↦ (2 : ℝ) ^ (i : ℕ)) (fun i _ ↦ by positivity)
          (fun _ ↦ 1) (Metric.ComplexitySpace.const 1 zero_lt_one)) ∧
      Metric.ComplexitySpace.IsBigO (fT : Metric.ComplexitySpace)
        (Metric.ComplexitySpace.ofLowerBound
          (fun n : ℕ+ ↦ ENNReal.ofReal ((2 : ℝ) ^ (n : ℕ)))
          2 zero_lt_two fun n ↦ ENNReal.ofReal_le_ofReal (by
            have h : 2 ^ 1 ≤ 2 ^ (n : ℕ) := Nat.pow_le_pow_right (by norm_num) n.pos
            exact_mod_cast h)) := by
  let c : ℕ+ → ℝ := fun i ↦ (2 : ℝ) ^ (i : ℕ)
  have hc : ∀ i : ℕ+, i ≤ 2 → 0 < c i := fun i _ ↦ by positivity
  let upperFun : Metric.ComplexitySpace :=
    Metric.ComplexitySpace.ofLowerBound (fun n : ℕ+ ↦ ENNReal.ofReal ((2 : ℝ) ^ (n : ℕ)))
      2 zero_lt_two fun n ↦ ENNReal.ofReal_le_ofReal (by
        have h : 2 ^ 1 ≤ 2 ^ (n : ℕ) := Nat.pow_le_pow_right (by norm_num) n.pos
        exact_mod_cast h)
  let upper : Metric.ComplexitySpace.linearRecSubspace 2 c :=
    ⟨upperFun, fun i _ ↦ rfl⟩
  obtain ⟨fT, ⟨hfT, _⟩, _⟩ := schT2_existsUnique_fixedPoint
    2 c hc (fun _ ↦ 1) (fun _ _ ↦ le_rfl)
    (Metric.ComplexitySpace.const 1 zero_lt_one) (fun _ ↦ ENNReal.ofReal_ne_top)
  refine ⟨fT, hfT, schT2_isBigO 2 c hc (fun _ ↦ 1) (fun _ _ ↦ le_rfl)
    (Metric.ComplexitySpace.const 1 zero_lt_one) (g := upper) hfT fun n ↦ ?_⟩
  rcases le_or_gt n 2 with hn2 | h2n
  · rw [linearRecOp_apply_le 2 c hc (fun _ ↦ 1)
      (Metric.ComplexitySpace.const 1 zero_lt_one) upper hn2, upper.2 n hn2]
  · rw [linearRecOp_apply_gt 2 c hc (fun _ ↦ 1)
      (Metric.ComplexitySpace.const 1 zero_lt_one) upper h2n]
    have h12 : (1 : ℕ+) ≤ 2 := by decide
    have h22 : (2 : ℕ+) ≤ 2 := le_rfl
    let e1 : {x : ℕ+ // x ∈ Finset.Icc (1 : ℕ+) 2} := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, h12⟩⟩
    let e2 : {x : ℕ+ // x ∈ Finset.Icc (1 : ℕ+) 2} := ⟨2, Finset.mem_Icc.mpr ⟨h12, h22⟩⟩
    have hne : e1 ≠ e2 := by
      intro h
      have hval : (1 : ℕ+) = 2 := congrArg Subtype.val h
      exact absurd hval (by decide)
    have hattach : (Finset.Icc (1 : ℕ+) 2).attach = {e1, e2} := by
      ext ⟨i, hi⟩
      rcases eq_or_lt_of_le (one_le : 1 ≤ i) with rfl | hi1
      · simp [e1]
      · have hi2 : i = 2 := le_antisymm (Finset.mem_Icc.mp hi).2 hi1
        subst hi2
        simp [e2]
    rw [hattach, Finset.sum_pair hne]
    have hupper_apply : ∀ (m : ℕ) (hm : 0 < m),
        (upper : Metric.ComplexitySpace) ⟨m, hm⟩ = ENNReal.ofReal ((2 : ℝ) ^ m) := fun _ _ ↦ rfl
    have hupper_n : (upper : Metric.ComplexitySpace) n = ENNReal.ofReal ((2 : ℝ) ^ (n : ℕ)) := rfl
    have hconst_apply : (Metric.ComplexitySpace.const 1 zero_lt_one) n = ENNReal.ofReal 1 := rfl
    have h1_coe : (e1.1 : ℕ) = 1 := rfl
    have h2_coe : (e2.1 : ℕ) = 2 := rfl
    rw [hupper_apply, hupper_apply, hupper_n, hconst_apply, h1_coe, h2_coe,
      ENNReal.ofReal_one, one_mul, one_mul,
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ (n : ℕ) from h2n)
    have hn_eq : (n : ℕ) = m + 3 := hm
    rw [hn_eq]
    simp only [show m + 3 - 1 = m + 2 from rfl, show m + 3 - 2 = m + 1 from rfl, pow_succ]
    have hm1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := by
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      exact_mod_cast h1
    linarith

end LinearRecurrence

end Papers.arxiv_2401_13400
