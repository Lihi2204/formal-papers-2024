module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Moltafet, Hamid R. Sadjadpour,
   Zouheir Rezki, "On the Semantic Security in the General Bounded Storage Model: A New Proof",
   arXiv:2403.18935, https://arxiv.org/abs/2403.18935. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18935.Protocol
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Discrepancy, Chernoff Counting Bounds, and Gram Matrix Correlation

Formalization of Section III Definitions 1–3 and repaired Lemmas 1–3 of Mohammad Moltafet,
Hamid R. Sadjadpour, and Zouheir Rezki, *"On the Semantic Security in the General Bounded
Storage Model: A New Proof"* (`arXiv:2403.18935v1`, `Main.tex`).

## Main declarations

- **Enumerations and sign encodings** (`Definitions 1–3`, lines 266–284):
  - `Papers.«arxiv-2403.18935».numKeys`, `Papers.«arxiv-2403.18935».numStrings`,
    `Papers.«arxiv-2403.18935».keyEnum`, `Papers.«arxiv-2403.18935».alphaEnum`:
    cardinalities $K = n^k$, $N = 2^{kn}$, and explicit enumerations of $\mathbb{Z}_n^k$ and
    $\{0,1\}^{kn}$.
  - `Papers.«arxiv-2403.18935».bitSign`, `Papers.«arxiv-2403.18935».vecSign`:
    sign encoding $\bar{w} = (-1)^w \in \{1, -1\} \subset \mathbb{R}$.
  - `Papers.«arxiv-2403.18935».nuVec`, `Papers.«arxiv-2403.18935».discrepancy`,
    `Papers.«arxiv-2403.18935».badDiscrepancySet`: discrepancy vector
    $\underline{\nu}(i, \underline{\alpha})$,
    discrepancy $d(\underline{\nu}(i, \underline{\alpha}))$,
    and the high-discrepancy set $\mathcal{D}$.
- **Discrepancy factorization and counting bounds** (`Repaired Lemmas 1–3`, lines 286–318):
  - `Papers.«arxiv-2403.18935».discrepancy_eq_prod`: factorization
    $d(\underline{\nu}(i, \underline{\alpha})) = \prod_{j=1}^k |\sum_{t=0}^{n-1}
    \overline{\alpha^{(j)}[t]}|$.
  - `Papers.«arxiv-2403.18935».discrepancy_le_of_block_balanced` (`Repaired Lemma 1`):
    block-balanced strings satisfy $d(\underline{\nu}(i, \underline{\alpha})) \le K \cdot 2^{-k/3}$.
  - `Papers.«arxiv-2403.18935».card_badDiscrepancySet_le_cosh` and
    `Papers.«arxiv-2403.18935».card_badDiscrepancySet_lt` (`Repaired Lemma 2`):
    exponential Chernoff bound and $|\mathcal{D}| < 2^{0.544 kn}$ for all $n \ge 16$.
  - `Papers.«arxiv-2403.18935».card_gramMatrix_row_gt_le` (`Repaired Lemma 3`):
    every row of $\Delta = \mathbf{V}^T \mathbf{V}$ has at most $|\mathcal{D}| < 2^{0.544 kn}$
    entries exceeding $K \cdot 2^{-k/3}$ in magnitude when $n \ge 16$.

## Source correspondence

- Definition 1 (lines 266–269): `numKeys`, `numStrings`, `keyEnum`, `alphaEnum`.
- Definition 2 (lines 271–273): `bitSign`, `vecSign`.
- Definition 3 (lines 277–284): `nuVec`, `discrepancy`.
- Lemma `\label{lemma-bou-dv}` (lines 286–295; proof lines 473–495):
  repaired as `discrepancy_le_of_block_balanced` (requiring block-wise $1/8$-balance rather than
  global $1/8$-balance).
- Lemma `\label{boundongoodalpha}` (lines 301–306; proof lines 497–520):
  repaired as `card_badDiscrepancySet_lt` (requiring $n \ge 16$ and proved directly by a
  block-product Chernoff bound).
- Lemma `\label{alphagooddelta}` (lines 311–318; proof lines 521–539):
  repaired as `card_gramMatrix_row_gt_le` (requiring $n \ge 16$).

## Formalization notes

See `README.md#formalization-notes` for global-balance and small-$n$ discrepancies in
`\label{lemma-bou-dv}` and `\label{boundongoodalpha}`.
-/

@[expose] public section

namespace Papers.arxiv_2403_18935

/-- Number of secret keys $K = n^k$. -/
def numKeys (k n : ℕ) : ℕ := n ^ k

@[simp]
theorem numKeys_def (k n : ℕ) : numKeys k n = n ^ k := rfl

/-- Number of public random strings $N = 2^{kn}$. -/
def numStrings (k n : ℕ) : ℕ := 2 ^ (k * n)

@[simp]
theorem numStrings_def (k n : ℕ) : numStrings k n = 2 ^ (k * n) := rfl

/-- Enumeration $(\underline{Z}_1, \dots, \underline{Z}_K)$ of $\mathbb{Z}_n^k$. -/
noncomputable def keyEnum (k n : ℕ) [NeZero n] : Fin (numKeys k n) ≃ KeySpace k n :=
  (Fintype.equivFinOfCardEq (by simp [Fintype.card_fin, ZMod.card])).symm

/-- Enumeration $(\underline{\alpha}_1, \dots, \underline{\alpha}_N)$ of $\{0,1\}^{kn}$. -/
noncomputable def alphaEnum (k n : ℕ) : Fin (numStrings k n) ≃ AlphaSpace k n :=
  (Fintype.equivFinOfCardEq (by
    simp [Fintype.card_fin, Fintype.card_bool, ← pow_mul, mul_comm])).symm

/-- Sign encoding $\bar{w} = (-1)^w \in \mathbb{R}$ for $w \in \{0,1\}$. -/
def bitSign (w : Bool) : ℝ := if w then -1 else 1

@[simp]
theorem bitSign_false : bitSign false = 1 := rfl

@[simp]
theorem bitSign_true : bitSign true = -1 := rfl

@[simp]
theorem bitSign_mul_bitSign (a b : Bool) : bitSign a * bitSign b = bitSign (xor a b) := by
  cases a <;> cases b <;> simp

@[simp]
theorem bitSign_sq (a : Bool) : bitSign a ^ 2 = 1 := by
  cases a <;> simp

theorem bitSign_mul_self (a : Bool) : bitSign a * bitSign a = 1 := by
  cases a <;> simp

@[simp]
theorem abs_bitSign (a : Bool) : |bitSign a| = 1 := by
  cases a <;> simp

/-- Componentwise sign encoding $\overline{\underline{W}} = (\bar{w}_1, \dots, \bar{w}_t)$. -/
def vecSign {ι : Type*} (W : ι → Bool) : ι → ℝ := fun idx ↦ bitSign (W idx)

@[simp]
theorem vecSign_apply {ι : Type*} (W : ι → Bool) (idx : ι) :
    vecSign W idx = bitSign (W idx) := rfl

/-- Discrepancy vector $\underline{\nu}(i, \underline{\alpha}) =
(\overline{\underline{Z}_1(i, \underline{\alpha})}, \dots,
\overline{\underline{Z}_K(i, \underline{\alpha})})$. -/
def nuVec {k n m : ℕ} [NeZero n] (i : Fin m) (α : AlphaSpace k n) : KeySpace k n → ℝ :=
  fun Z ↦ bitSign (finalKeyBit α Z i)

@[simp]
theorem nuVec_apply {k n m : ℕ} [NeZero n]
    (i : Fin m) (α : AlphaSpace k n) (Z : KeySpace k n) :
    nuVec i α Z = bitSign (finalKeyBit α Z i) := rfl

theorem nuVec_mul_nuVec {k n m : ℕ} [NeZero n]
    (i : Fin m) (α α' : AlphaSpace k n) (Z : KeySpace k n) :
    nuVec i α Z * nuVec i α' Z = nuVec i (alphaXor α α') Z := by
  simp

/-- Discrepancy $d(\underline{\nu}(i, \underline{\alpha})) =
|\sum_{\underline{Z} \in \mathbb{Z}_n^k} \overline{\underline{Z}(i, \underline{\alpha})}|$. -/
def discrepancy {k n m : ℕ} [NeZero n] (i : Fin m) (α : AlphaSpace k n) : ℝ :=
  |∑ Z : KeySpace k n, nuVec i α Z|

theorem discrepancy_def {k n m : ℕ} [NeZero n] (i : Fin m) (α : AlphaSpace k n) :
    discrepancy i α = |∑ Z : KeySpace k n, nuVec i α Z| := rfl

theorem discrepancy_eq_enum_sum {k n m : ℕ} [NeZero n] (i : Fin m) (α : AlphaSpace k n) :
    discrepancy i α = |∑ r : Fin (numKeys k n), nuVec i α (keyEnum k n r)| := by
  rw [discrepancy]
  congr 1
  exact Fintype.sum_equiv (keyEnum k n).symm _ (fun r ↦ nuVec i α (keyEnum k n r))
    (fun Z ↦ by rw [Equiv.apply_symm_apply])

/-- Set $\mathcal{D} = \{\underline{\alpha} \in \{0,1\}^{kn} :
d(\underline{\nu}(i, \underline{\alpha})) > K \cdot 2^{-k/3}\}$ of high-discrepancy strings. -/
noncomputable def badDiscrepancySet (k n : ℕ) {m : ℕ} [NeZero n] (i : Fin m) :
    Finset (AlphaSpace k n) :=
  Finset.univ.filter (fun α ↦ (numKeys k n : ℝ) * (2 : ℝ) ^ (-(k : ℝ) / 3) < discrepancy i α)

@[simp]
theorem mem_badDiscrepancySet {k n m : ℕ} [NeZero n] (i : Fin m) (α : AlphaSpace k n) :
    α ∈ badDiscrepancySet k n i ↔
      (numKeys k n : ℝ) * (2 : ℝ) ^ (-(k : ℝ) / 3) < discrepancy i α := by
  simp [badDiscrepancySet]

/-- The $K \times N$ column-sign matrix $\mathbf{V}$ whose column at $\underline{\alpha}$ is
$\underline{\nu}(i, \underline{\alpha})^T$. -/
def discrepancyMatrix {k n m : ℕ} [NeZero n]
    (i : Fin m) (Z : KeySpace k n) (α : AlphaSpace k n) : ℝ :=
  nuVec i α Z

@[simp]
theorem discrepancyMatrix_apply {k n m : ℕ} [NeZero n]
    (i : Fin m) (Z : KeySpace k n) (α : AlphaSpace k n) :
    discrepancyMatrix i Z α = nuVec i α Z := rfl

/-- Gram matrix $\Delta = \mathbf{V}^T \mathbf{V}$ with entries
$\delta_{\underline{\alpha}, \underline{\alpha}'} =
\underline{\nu}(i, \underline{\alpha}) \cdot \underline{\nu}(i, \underline{\alpha}')$. -/
def gramMatrix {k n m : ℕ} [NeZero n]
    (i : Fin m) (α α' : AlphaSpace k n) : ℝ :=
  ∑ Z : KeySpace k n, discrepancyMatrix i Z α * discrepancyMatrix i Z α'

theorem gramMatrix_def {k n m : ℕ} [NeZero n]
    (i : Fin m) (α α' : AlphaSpace k n) :
    gramMatrix i α α' = ∑ Z : KeySpace k n, nuVec i α Z * nuVec i α' Z := rfl

/-- Enumerated Gram matrix entry $\delta_{j,j'} = (\mathbf{V}^T \mathbf{V})_{j,j'}$ indexed by
`Fin (numStrings k n)`. -/
noncomputable def gramMatrixEnum {k n m : ℕ} [NeZero n]
    (i : Fin m) (j j' : Fin (numStrings k n)) : ℝ :=
  gramMatrix i (alphaEnum k n j) (alphaEnum k n j')

/-- Factorization of a sum over dependent tuples of products into a product of sums. -/
theorem sum_pi_prod {k : ℕ} {β : Type*} [Fintype β] (f : Fin k → β → ℝ) :
    (∑ x : Fin k → β, ∏ j : Fin k, f j (x j)) = ∏ j : Fin k, ∑ b : β, f j b := by
  induction k with
  | zero => simp
  | succ k ih =>
    let e : (β × (Fin k → β)) ≃ (Fin (k + 1) → β) := Fin.consEquiv (fun _ ↦ β)
    rw [← Fintype.sum_equiv e
      (fun p : β × (Fin k → β) ↦ ∏ j : Fin (k + 1), f j (e p j))
      (fun x : Fin (k + 1) → β ↦ ∏ j : Fin (k + 1), f j (x j))
      (fun _ ↦ rfl)]
    rw [Fintype.sum_prod_type, Fin.prod_univ_succ]
    have hstep : ∀ (x : β) (y : Fin k → β),
        (∏ j : Fin (k + 1), f j (e (x, y) j)) = f 0 x * ∏ j : Fin k, f j.succ (y j) := by
      intro x y
      rw [Fin.prod_univ_succ]
      rfl
    simp_rw [hstep, ← Finset.mul_sum, ih, ← Finset.sum_mul]

private theorem prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hag : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsg : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hag hsg hs0 (le_trans ha0 hag)

private theorem nuVec_eq_prod {k n m : ℕ} [NeZero n]
    (i : Fin m) (α : AlphaSpace k n) (Z : KeySpace k n) :
    nuVec i α Z = ∏ j : Fin k, bitSign (α j ⟨(subKey Z i j).val, ZMod.val_lt _⟩) := by
  induction k with
  | zero => simp [nuVec, finalKeyBit_zero]
  | succ k' ih =>
    rw [nuVec, finalKeyBit_succ, ← bitSign_mul_bitSign, Fin.prod_univ_succ]
    congr 1
    exact ih (fun j ↦ α j.succ) (fun j ↦ Z j.succ)

private theorem sum_nuVec_eq_prod {k n m : ℕ} [NeZero n]
    (i : Fin m) (α : AlphaSpace k n) :
    ∑ Z : KeySpace k n, nuVec i α Z = ∏ j : Fin k, ∑ t : Fin n, bitSign (α j t) := by
  simp_rw [nuVec_eq_prod, subKey_apply]
  rw [sum_pi_prod (fun j (z : ZMod n) ↦
    bitSign (α j ⟨(z + (i : ZMod n)).val, ZMod.val_lt _⟩))]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  let e : Fin n ≃ ZMod n :=
    { toFun := fun t ↦ (t : ZMod n) - (i : ZMod n)
      invFun := fun z ↦ ⟨(z + (i : ZMod n)).val, ZMod.val_lt _⟩
      left_inv := fun t ↦ by
        ext
        simp [Nat.mod_eq_of_lt t.isLt]
      right_inv := fun z ↦ by simp }
  refine (Fintype.sum_equiv e (fun t ↦ bitSign (α j t))
    (fun z ↦ bitSign (α j ⟨(z + (i : ZMod n)).val, ZMod.val_lt _⟩)) fun t ↦ ?_).symm
  congr 2
  exact (e.symm_apply_apply t).symm

/-- Exact factorization of the discrepancy $d(\underline{\nu}(i, \underline{\alpha}))$ into the
product of single-block bias magnitudes $\prod_{j=1}^k |\sum_{t=0}^{n-1}
\overline{\alpha^{(j)}[t]}|$. -/
theorem discrepancy_eq_prod {k n m : ℕ} [NeZero n]
    (i : Fin m) (α : AlphaSpace k n) :
    discrepancy i α = ∏ j : Fin k, |∑ t : Fin n, bitSign (α j t)| := by
  rw [discrepancy, sum_nuVec_eq_prod, Finset.abs_prod]

private theorem three_quarters_pow_le {k : ℕ} :
    (3 / 4 : ℝ) ^ k ≤ (2 : ℝ) ^ (-(k : ℝ) / 3) := by
  have hbase : (3 / 4 : ℝ) ≤ (2 : ℝ) ^ (-(1 : ℝ) / 3) := by
    rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (show 3 ≠ 0 by omega)]
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(1 : ℝ) / 3)) 3, ← Real.rpow_mul (by positivity)]
    norm_num
  have hpow := pow_le_pow_left₀ (by positivity) hbase k
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(1 : ℝ) / 3)) k, ← Real.rpow_mul (by positivity),
    show (-(1 : ℝ) / 3) * (k : ℝ) = -(k : ℝ) / 3 by ring] at hpow
  exact hpow

/-- If every block $\underline{\alpha}^{(j)}$ ($1 \le j \le k$) has at least $n/8$ ones and
at least $n/8$ zeros, then $d(\underline{\nu}(i, \underline{\alpha})) \le K \cdot 2^{-k/3}$. -/
theorem discrepancy_le_of_block_balanced {k n m : ℕ} [NeZero n]
    (i : Fin m) (α : AlphaSpace k n)
    (hones : ∀ j : Fin k, n ≤ 8 * (Finset.univ.filter (fun t : Fin n ↦ α j t = true)).card)
    (hzeros : ∀ j : Fin k, n ≤ 8 * (Finset.univ.filter (fun t : Fin n ↦ α j t = false)).card) :
    discrepancy i α ≤ (numKeys k n : ℝ) * (2 : ℝ) ^ (-(k : ℝ) / 3) := by
  rw [discrepancy_eq_prod]
  have hblock : ∀ j : Fin k, |∑ t : Fin n, bitSign (α j t)| ≤ (3 / 4 : ℝ) * (n : ℝ) := by
    intro j
    let c1 := (Finset.univ.filter (fun t : Fin n ↦ α j t = true)).card
    let c0 := (Finset.univ.filter (fun t : Fin n ↦ α j t = false)).card
    have hsplit := Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset (Fin n)) (fun t ↦ α j t = true) (fun t ↦ bitSign (α j t))
    have hsum1 : ∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ α j t = true), bitSign (α j t) =
        -(c1 : ℝ) := by
      have hcon : ∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ α j t = true), bitSign (α j t) =
          ∑ _t ∈ Finset.univ.filter (fun t : Fin n ↦ α j t = true), (-1 : ℝ) :=
        Finset.sum_congr rfl fun t ht ↦ by simp [(Finset.mem_filter.mp ht).2]
      rw [hcon, Finset.sum_const, nsmul_eq_mul]
      ring
    have hsum0 : ∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ ¬α j t = true), bitSign (α j t) =
        (c0 : ℝ) := by
      have hf : Finset.univ.filter (fun t : Fin n ↦ ¬α j t = true) =
          Finset.univ.filter (fun t : Fin n ↦ α j t = false) := by
        ext t
        simp
      rw [hf]
      have hcon : ∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ α j t = false), bitSign (α j t) =
          ∑ _t ∈ Finset.univ.filter (fun t : Fin n ↦ α j t = false), (1 : ℝ) :=
        Finset.sum_congr rfl fun t ht ↦ by simp [(Finset.mem_filter.mp ht).2]
      rw [hcon, Finset.sum_const, nsmul_eq_mul]
      ring
    have hsum : ∑ t : Fin n, bitSign (α j t) = (c0 : ℝ) - (c1 : ℝ) := by
      rw [← hsplit, hsum1, hsum0]
      ring
    have hcard_split := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (fun t : Fin n ↦ α j t = true)
    have hcard0 : (Finset.univ.filter (fun t : Fin n ↦ ¬α j t = true)).card = c0 := by
      congr 1
    rw [hcard0, Finset.card_univ, Fintype.card_fin] at hcard_split
    have hc1 : (n : ℝ) ≤ 8 * (c1 : ℝ) := by exact_mod_cast hones j
    have hc0 : (n : ℝ) ≤ 8 * (c0 : ℝ) := by exact_mod_cast hzeros j
    have htot : (c1 : ℝ) + (c0 : ℝ) = (n : ℝ) := by exact_mod_cast hcard_split
    rw [hsum, abs_le]
    constructor <;> linarith
  calc ∏ j : Fin k, |∑ t : Fin n, bitSign (α j t)|
      ≤ ∏ _j : Fin k, ((3 / 4 : ℝ) * (n : ℝ)) :=
        prod_le_prod_nonneg Finset.univ _ _ (fun j _ ↦ abs_nonneg _) (fun j _ ↦ hblock j)
    _ = (n : ℝ) ^ k * (3 / 4 : ℝ) ^ k := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, mul_comm]
    _ ≤ (numKeys k n : ℝ) * (2 : ℝ) ^ (-(k : ℝ) / 3) := by
        rw [numKeys_def]
        push_cast
        exact mul_le_mul_of_nonneg_left three_quarters_pow_le (by positivity)

/-- Single-block Chernoff base $\frac{e + e^{-1}}{\exp(2^{-1/3})}$ appearing in the
discrepancy tail bound. -/
noncomputable def coshRatio : ℝ :=
  (Real.exp 1 + Real.exp (-1)) / Real.exp ((2 : ℝ) ^ (-(1 : ℝ) / 3))

theorem coshRatio_def :
    coshRatio = (Real.exp 1 + Real.exp (-1)) / Real.exp ((2 : ℝ) ^ (-(1 : ℝ) / 3)) := rfl

private theorem sum_exp_sign_eq (n : ℕ) (s : ℝ) :
    ∑ β : Fin n → Bool, Real.exp (s * ∑ t : Fin n, bitSign (β t)) =
      (Real.exp s + Real.exp (-s)) ^ n := by
  have hterm : ∀ β : Fin n → Bool,
      Real.exp (s * ∑ t : Fin n, bitSign (β t)) = ∏ t : Fin n, Real.exp (s * bitSign (β t)) := by
    intro β
    rw [Finset.mul_sum, Real.exp_sum]
  simp_rw [hterm]
  rw [sum_pi_prod (fun _ : Fin n ↦ fun b : Bool ↦ Real.exp (s * bitSign b))]
  simp [add_comm]

private theorem exp_abs_le_add (x : ℝ) : Real.exp |x| ≤ Real.exp x + Real.exp (-x) := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    linarith [Real.exp_pos (-x)]
  · rw [abs_of_nonpos hx]
    linarith [Real.exp_pos x]

/-- Exact block-product Chernoff bound on $|\mathcal{D}|$:
for every $k \ge 0$ and $n \ge 1$, $|\mathcal{D}| \le \left(2 \cdot \left(\frac{e + e^{-1}}
{\exp(2^{-1/3})}\right)^n\right)^k$. -/
theorem card_badDiscrepancySet_le_cosh {k n m : ℕ} [NeZero n] (i : Fin m) :
    ((badDiscrepancySet k n i).card : ℝ) ≤ ((2 : ℝ) * coshRatio ^ n) ^ k := by
  by_cases hk : k = 0
  · subst hk
    have hempty : badDiscrepancySet 0 n i = ∅ := by
      ext α
      simp [badDiscrepancySet, discrepancy_eq_prod]
    simp [hempty]
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hkpos
    let thresh : ℝ := (n : ℝ) * (2 : ℝ) ^ (-(1 : ℝ) / 3)
    have hmem : ∀ α ∈ badDiscrepancySet k n i,
        (1 : ℝ) ≤ ∏ j : Fin k,
          ((Real.exp (∑ t : Fin n, bitSign (α j t)) +
            Real.exp (-∑ t : Fin n, bitSign (α j t))) / Real.exp thresh) := by
      intro α hα
      rw [mem_badDiscrepancySet, discrepancy_eq_prod, numKeys_def] at hα
      push_cast at hα
      have hpow_eq : (n : ℝ) ^ k * (2 : ℝ) ^ (-(k : ℝ) / 3) = thresh ^ k := by
        dsimp only [thresh]
        rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 : ℝ) / 3)) k,
          ← Real.rpow_mul (by positivity)]
        ring_nf
      rw [hpow_eq] at hα
      let z : Fin k → ℝ := fun j ↦ |∑ t : Fin n, bitSign (α j t)|
      have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
        (fun _ : Fin k ↦ (1 : ℝ) / k) z
        (fun _ _ ↦ by positivity)
        (by simp [Finset.sum_const, nsmul_eq_mul, hkR.ne'])
        (fun j _ ↦ abs_nonneg _)
      have hprod_rpow : (∏ j : Fin k, z j) ^ ((1 : ℝ) / k) =
          ∏ j : Fin k, z j ^ ((1 : ℝ) / k) := by
        induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
        | empty => simp
        | @insert a s ha ihs =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha,
            Real.mul_rpow (abs_nonneg _) (Finset.prod_nonneg fun j _ ↦ abs_nonneg _), ihs]
      rw [← hprod_rpow] at hamgm
      have hmean_nonneg : 0 ≤ ∑ j : Fin k, ((1 : ℝ) / k) * z j :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (by positivity) (abs_nonneg _)
      have hpow_amgm := Real.rpow_le_rpow
        (Real.rpow_nonneg (Finset.prod_nonneg fun j _ ↦ abs_nonneg _) _) hamgm hkR.le
      rw [← Real.rpow_mul (Finset.prod_nonneg fun j _ ↦ abs_nonneg _),
        one_div_mul_cancel hkR.ne', Real.rpow_one, Real.rpow_natCast] at hpow_amgm
      have hlt_pow : thresh ^ k < (∑ j : Fin k, ((1 : ℝ) / k) * z j) ^ k :=
        lt_of_lt_of_le hα hpow_amgm
      have hthresh_lt : thresh < ∑ j : Fin k, ((1 : ℝ) / k) * z j := by
        by_contra hle
        push Not at hle
        exact absurd (pow_le_pow_left₀ hmean_nonneg hle k) (not_le_of_gt hlt_pow)
      rw [← Finset.mul_sum, one_div, lt_inv_mul_iff₀ hkR] at hthresh_lt
      have hexp_gt : 1 < Real.exp ((∑ j : Fin k, z j) - (k : ℝ) * thresh) := by
        rw [← Real.exp_zero]
        exact Real.exp_strictMono (sub_pos.mpr hthresh_lt)
      have hexp_prod : Real.exp ((∑ j : Fin k, z j) - (k : ℝ) * thresh) =
          ∏ j : Fin k, (Real.exp (z j) / Real.exp thresh) := by
        rw [Real.exp_sub, Real.exp_sum, Finset.prod_div_distrib, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
      rw [hexp_prod] at hexp_gt
      refine le_trans hexp_gt.le (prod_le_prod_nonneg Finset.univ _ _
        (fun j _ ↦ by positivity) fun j _ ↦ ?_)
      exact div_le_div_of_nonneg_right (exp_abs_le_add _) (Real.exp_pos _).le
    have hsum_le : ((badDiscrepancySet k n i).card : ℝ) ≤
        ∑ α : AlphaSpace k n, ∏ j : Fin k,
          ((Real.exp (∑ t : Fin n, bitSign (α j t)) +
            Real.exp (-∑ t : Fin n, bitSign (α j t))) / Real.exp thresh) := by
      calc ((badDiscrepancySet k n i).card : ℝ)
          = ∑ _α ∈ badDiscrepancySet k n i, (1 : ℝ) := by simp
        _ ≤ ∑ α ∈ badDiscrepancySet k n i, ∏ j : Fin k,
              ((Real.exp (∑ t : Fin n, bitSign (α j t)) +
                Real.exp (-∑ t : Fin n, bitSign (α j t))) / Real.exp thresh) :=
            Finset.sum_le_sum hmem
        _ ≤ ∑ α : AlphaSpace k n, ∏ j : Fin k,
              ((Real.exp (∑ t : Fin n, bitSign (α j t)) +
                Real.exp (-∑ t : Fin n, bitSign (α j t))) / Real.exp thresh) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity
    rw [sum_pi_prod (fun _ : Fin k ↦ fun β : Fin n → Bool ↦
      (Real.exp (∑ t : Fin n, bitSign (β t)) +
        Real.exp (-∑ t : Fin n, bitSign (β t))) / Real.exp thresh)] at hsum_le
    have hinner : ∑ β : Fin n → Bool,
        (Real.exp (∑ t : Fin n, bitSign (β t)) +
          Real.exp (-∑ t : Fin n, bitSign (β t))) / Real.exp thresh =
        (2 : ℝ) * coshRatio ^ n := by
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv]
      rw [Finset.sum_add_distrib]
      have h1 := sum_exp_sign_eq n 1
      have h2 := sum_exp_sign_eq n (-1)
      simp only [one_mul, neg_one_mul, neg_neg] at h1 h2
      have hexp_n : Real.exp thresh = Real.exp ((2 : ℝ) ^ (-(1 : ℝ) / 3)) ^ n := by
        dsimp only [thresh]
        rw [← Real.exp_nat_mul]
      rw [h1, h2, hexp_n, coshRatio, div_pow]
      ring
    simpa [hinner] using hsum_le

theorem coshRatio_gt_one : 1 < coshRatio := by
  have hlt : (2 : ℝ) ^ (-(1 : ℝ) / 3) < 1 := by
    rw [← Real.rpow_zero (2 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  have hexp : Real.exp ((2 : ℝ) ^ (-(1 : ℝ) / 3)) < Real.exp 1 + Real.exp (-1) := by
    linarith [Real.exp_strictMono hlt, Real.exp_pos (-1)]
  rw [coshRatio, one_lt_div (Real.exp_pos _)]
  exact hexp

/-- Numerical upper bound $\frac{e + e^{-1}}{\exp(2^{-1/3})} < 2^{0.4815}$ on the single-block
Chernoff base. -/
theorem coshRatio_lt_two_pow : coshRatio < (2 : ℝ) ^ ((4815 : ℝ) / 10000) := by
  have hexp_num : Real.exp 1 + Real.exp (-1) < (30861613 / 10000000 : ℝ) := by
    have h1 := Real.exp_one_lt_d9
    have h2 : (27182818283 / 10000000000 : ℝ) < Real.exp 1 := by
      linarith [Real.exp_one_gt_d9]
    rw [Real.exp_neg]
    have hinv : (Real.exp 1)⁻¹ < (27182818283 / 10000000000 : ℝ)⁻¹ :=
      inv_strictAnti₀ (by positivity) h2
    linarith
  have hx_le : (7937 / 10000 : ℝ) ≤ (2 : ℝ) ^ (-(1 : ℝ) / 3) := by
    rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (show 3 ≠ 0 by omega)]
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(1 : ℝ) / 3)) 3, ← Real.rpow_mul (by positivity)]
    norm_num
  have hexp_den : (221152 / 100000 : ℝ) < Real.exp ((2 : ℝ) ^ (-(1 : ℝ) / 3)) := by
    have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 7937 / 10000 by norm_num) 7
    have hpoly : (221152 / 100000 : ℝ) <
        ∑ i ∈ Finset.range 7, (7937 / 10000 : ℝ) ^ i / (Nat.factorial i : ℝ) := by
      norm_num [Finset.sum_range_succ]
    exact lt_of_lt_of_le (lt_of_lt_of_le hpoly hsum) (Real.exp_le_exp.mpr hx_le)
  have hcosh_lt : coshRatio < (13955 / 10000 : ℝ) := by
    rw [coshRatio, div_lt_iff₀ (by positivity)]
    nlinarith
  have hy_lt : (33375 / 100000 : ℝ) < ((4815 : ℝ) / 10000) * Real.log 2 := by
    have hlog := Real.log_two_gt_d9
    nlinarith
  have hrpow_gt : (1396 / 1000 : ℝ) < (2 : ℝ) ^ ((4815 : ℝ) / 10000) := by
    have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 33375 / 100000 by norm_num) 5
    have hpoly : (1396 / 1000 : ℝ) <
        ∑ i ∈ Finset.range 5, (33375 / 100000 : ℝ) ^ i / (Nat.factorial i : ℝ) := by
      norm_num [Finset.sum_range_succ]
    rw [Real.rpow_def_of_pos (by positivity), mul_comm (Real.log 2)]
    exact lt_of_lt_of_le (lt_of_lt_of_le hpoly hsum) (Real.exp_le_exp.mpr hy_lt.le)
  linarith

private theorem coshRatio_lt_rpow :
    (2 : ℝ) ^ ((1 : ℝ) / 16) * coshRatio < (2 : ℝ) ^ ((544 : ℝ) / 1000) := by
  have hmul := mul_lt_mul_of_pos_left coshRatio_lt_two_pow
    (by positivity : (0 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 16))
  rw [← Real.rpow_add (by positivity)] at hmul
  norm_num at hmul ⊢
  exact hmul

/-- For all $k \ge 0$ and all $n \ge 16$, the cardinality of
$\mathcal{D} = \{\underline{\alpha} \in \{0,1\}^{kn} :
d(\underline{\nu}(i, \underline{\alpha})) > K \cdot 2^{-k/3}\}$
satisfies $|\mathcal{D}| < 2^{0.544 kn}$. -/
theorem card_badDiscrepancySet_lt {k n m : ℕ} [NeZero n] (hn : 16 ≤ n) (i : Fin m) :
    ((badDiscrepancySet k n i).card : ℝ) < (2 : ℝ) ^ ((544 : ℝ) / 1000 * k * n) := by
  by_cases hk : k = 0
  · subst hk
    have hempty : badDiscrepancySet 0 n i = ∅ := by
      ext α
      simp [badDiscrepancySet, discrepancy_eq_prod]
    simp [hempty]
  · have hcosh := card_badDiscrepancySet_le_cosh (k := k) (n := n) i
    have hcosh_nn : 0 ≤ coshRatio := by linarith [coshRatio_gt_one]
    have h2_le : (2 : ℝ) ≤ ((2 : ℝ) ^ ((1 : ℝ) / 16)) ^ n := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 16)) n, ← Real.rpow_mul (by positivity)]
      have hexp : (1 : ℝ) ≤ (1 : ℝ) / 16 * (n : ℝ) := by
        have hnR : (16 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    have hbase_lt : (2 : ℝ) * coshRatio ^ n < ((2 : ℝ) ^ ((544 : ℝ) / 1000)) ^ n := by
      have h1 : (2 : ℝ) * coshRatio ^ n ≤ ((2 : ℝ) ^ ((1 : ℝ) / 16) * coshRatio) ^ n := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right h2_le (pow_nonneg hcosh_nn n)
      have h2 : ((2 : ℝ) ^ ((1 : ℝ) / 16) * coshRatio) ^ n <
          ((2 : ℝ) ^ ((544 : ℝ) / 1000)) ^ n :=
        pow_lt_pow_left₀ coshRatio_lt_rpow (mul_nonneg (by positivity) hcosh_nn) (by omega)
      exact lt_of_le_of_lt h1 h2
    have hpow_lt := pow_lt_pow_left₀ hbase_lt
      (mul_nonneg (by positivity) (pow_nonneg hcosh_nn n)) hk
    have hrhs : (((2 : ℝ) ^ ((544 : ℝ) / 1000)) ^ n) ^ k =
        (2 : ℝ) ^ ((544 : ℝ) / 1000 * k * n) := by
      rw [← Real.rpow_natCast _ n, ← Real.rpow_natCast _ k, ← Real.rpow_mul (by positivity),
        ← Real.rpow_mul (by positivity)]
      ring_nf
    exact lt_of_le_of_lt hcosh (hrhs ▸ hpow_lt)

/-- Exact identity $|\delta_{\underline{\alpha}, \underline{\alpha}'}| =
d(\underline{\nu}(i, \underline{\alpha} \oplus \underline{\alpha}'))$. -/
theorem abs_gramMatrix_eq_discrepancy {k n m : ℕ} [NeZero n]
    (i : Fin m) (α α' : AlphaSpace k n) :
    |gramMatrix i α α'| = discrepancy i (alphaXor α α') := by
  rw [gramMatrix_def, discrepancy_def]
  simp_rw [nuVec_mul_nuVec]

/-- Exact row-count equality for $\Delta = \mathbf{V}^T \mathbf{V}$: for each fixed
$\underline{\alpha} \in \{0,1\}^{kn}$, the number of $\underline{\alpha}'$ with
$|\delta_{\underline{\alpha}, \underline{\alpha}'}| > K \cdot 2^{-k/3}$ equals
$|\mathcal{D}|$. -/
theorem card_gramMatrix_alpha_row_gt_eq {k n m : ℕ} [NeZero n]
    (i : Fin m) (α : AlphaSpace k n) :
    (Finset.univ.filter (fun α' : AlphaSpace k n ↦
        (numKeys k n : ℝ) * (2 : ℝ) ^ (-(k : ℝ) / 3) < |gramMatrix i α α'|)).card =
      (badDiscrepancySet k n i).card := by
  refine Finset.card_bij (fun α' _ ↦ alphaXor α α') ?_ ?_ ?_
  · intro α' hα'
    rw [Finset.mem_filter] at hα'
    rw [mem_badDiscrepancySet, ← abs_gramMatrix_eq_discrepancy]
    exact hα'.2
  · intro α₁ _ α₂ _ heq
    ext b t
    have hbt := congrFun (congrFun heq b) t
    simp only [alphaXor_apply] at hbt
    cases h0 : α b t <;> cases h1 : α₁ b t <;> cases h2 : α₂ b t <;> simp_all
  · intro θ hθ
    refine ⟨alphaXor α θ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [abs_gramMatrix_eq_discrepancy, ← alphaXor_assoc, alphaXor_self]
      have hzero : alphaXor (fun _ _ ↦ false) θ = θ := by
        ext b t
        simp
      rw [hzero]
      exact (mem_badDiscrepancySet i θ).mp hθ
    · rw [← alphaXor_assoc, alphaXor_self]
      ext b t
      simp

/-- Exact enumerated row-count equality for $\Delta = \mathbf{V}^T \mathbf{V}$. -/
theorem card_gramMatrix_row_gt_eq {k n m : ℕ} [NeZero n]
    (i : Fin m) (j : Fin (numStrings k n)) :
    (Finset.univ.filter (fun j' : Fin (numStrings k n) ↦
        (numKeys k n : ℝ) * (2 : ℝ) ^ (-(k : ℝ) / 3) < |gramMatrixEnum i j j'|)).card =
      (badDiscrepancySet k n i).card := by
  rw [← card_gramMatrix_alpha_row_gt_eq i (alphaEnum k n j)]
  refine Finset.card_bij (fun j' _ ↦ alphaEnum k n j') ?_ ?_ ?_
  · intro j' hj'
    rw [Finset.mem_filter] at hj' ⊢
    exact ⟨Finset.mem_univ _, hj'.2⟩
  · intro j₁ _ j₂ _ heq
    exact (alphaEnum k n).injective heq
  · intro α' hα'
    rw [Finset.mem_filter] at hα'
    refine ⟨(alphaEnum k n).symm α', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      (alphaEnum k n).apply_symm_apply α'⟩
    rw [gramMatrixEnum, (alphaEnum k n).apply_symm_apply]
    exact hα'.2

/-- For all $k \ge 0$ and all $n \ge 16$, in each fixed row $j$ of
$\Delta = \mathbf{V}^T \mathbf{V}$, the number of entries $\delta_{j, j'}$ with
$|\delta_{j, j'}| > K \cdot 2^{-k/3}$ is strictly less than $2^{0.544 kn}$. -/
theorem card_gramMatrix_row_gt_le {k n m : ℕ} [NeZero n]
    (hn : 16 ≤ n) (i : Fin m) (j : Fin (numStrings k n)) :
    ((Finset.univ.filter (fun j' : Fin (numStrings k n) ↦
        (numKeys k n : ℝ) * (2 : ℝ) ^ (-(k : ℝ) / 3) < |gramMatrixEnum i j j'|)).card : ℝ) <
      (2 : ℝ) ^ ((544 : ℝ) / 1000 * k * n) := by
  rw [card_gramMatrix_row_gt_eq]
  exact card_badDiscrepancySet_lt hn i

end Papers.arxiv_2403_18935
