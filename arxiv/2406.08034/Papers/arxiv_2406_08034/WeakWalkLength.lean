module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shazia'Ayn Babul, Yu Tian, Renaud
   Lambiotte, "Strong and Weak Random Walks on Signed Networks", arXiv:2406.08034 (v1),
   https://arxiv.org/abs/2406.08034. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_08034.Basic
public import Papers.arxiv_2406_08034.StrongWalk
public import Papers.arxiv_2406_08034.WeakWalk

/-!
# Weak-Walk Expected Length, Weak-Balance Sign Consistency, and Structural Witnesses

Weak-walk expected length (Sec. V.B), weak-balance two-negative-edge exclusion and sign
consistency (Sec. V.A), asymmetric 3-community separation (Sec. VII.D), and the 9-node Figure 1
witness (`signed.pdf`) of Babul, Tian, and Lambiotte (`arXiv:2406.08034v1`) under standard Lean
axioms.

## Main declarations

* `weakFundMat`, `weakFundMat_eq_neumann`, `weakFundMat_eq_fromBlocks`,
  `weakFundMatOne_eq_fromBlocks`, `weakExpectedWalkLengthFrom`, `weakExpectedWalkLength`,
  `one_le_weakExpectedWalkLengthFrom`, `weakExpectedWalkLengthFrom_le_strong`,
  `weakExpectedWalkLength_le_strong`, `weakExpectedWalkLengthFrom_eq_strong_of_neg_zero`,
  `weakExpectedWalkLengthFrom_lt_strong_of_pow_rowSum_lt_one`,
  `weakExpectedWalkLengthFrom_lt_strong_of_two_neg`, `weakExpectedWalkLengthFrom_one`,
  `one_le_weakExpectedWalkLengthFrom_one` (Sec. V.B).
* `posTrans_pow_eq_zero_of_ne`, `weakUpperBlock_eq_zero_of_eq`,
  `weakFundMat_inl_inl_eq_zero_of_ne`, `weakFundMat_inl_inr_eq_zero_of_eq`,
  `weakFundMatOne_inl_inl_eq_zero_of_ne`, `weakFundMatOne_inl_inr_eq_zero_of_eq`,
  `weakRestartTrans_pow_inl_inl_eq_zero_of_ne`, `weakRestartTrans_pow_inl_inr_eq_zero_of_eq`,
  `weakBalanced_weakPosSimilarity_eq_zero_of_ne`, `weakBalanced_weakNegSimilarity_eq_zero_of_eq`,
  `weakBalanced_weakSignedSimilarity_sign`, `weakBalanced_weakSignedSimilarity_sign_of_simpleGraph`,
  `weakBalanced_weakStationaryOne_sign` (Sec. V.A).
* `weakRestartTrans_pow_eq_zero_of_no_direct_neg`, `weakSignedSimilarity_eq_zero_of_no_direct_neg`,
  `weakStationaryOne_eq_zero_of_no_direct_neg`, `strongPosSimilarity_pos_of_two_neg_path`,
  `asym3PosAdj`, `asym3NegAdj`, `asym3_separation` (Sec. VII.D).
* `fig1Graph`, `fig1IsPos`, `fig1PosAdj`, `fig1NegAdj`, `fig1_isWeaklyBalanced`,
  `fig1_not_isStronglyBalanced`, `fig1_nodeDeg_pos`, `fig1_perronRoot_lt_one`,
  `fig1_strong_conflicting_walks`, `fig1_weak_disambiguates` (Sec. V.A, Figure 1).
-/

public section

open Filter Matrix ProbabilityTheory Topology
open scoped BigOperators

namespace Papers.arxiv_2406_08034

section WeakWalkLength

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Weak-walk fundamental matrix $Q = (I - p_w T_w)^{-1}$. -/
noncomputable def weakFundMat (Apos Aneg : Matrix V V ℝ) (pw : ℝ) : Matrix (V ⊕ V) (V ⊕ V) ℝ :=
  (1 - pw • weakLeakyTrans Apos Aneg)⁻¹
/-- Definitional formula for `weakFundMat`. -/
lemma weakFundMat_def (Apos Aneg : Matrix V V ℝ) (pw : ℝ) :
    weakFundMat Apos Aneg pw = (1 - pw • weakLeakyTrans Apos Aneg)⁻¹ := by rfl
/-- Entrywise evaluation of `weakFundMat`. -/
@[simp, grind =] lemma weakFundMat_apply (Apos Aneg : Matrix V V ℝ) (pw : ℝ) (a b : V ⊕ V) :
    weakFundMat Apos Aneg pw a b = (1 - pw • weakLeakyTrans Apos Aneg)⁻¹ a b := by rfl

/-- At $p_w = 1$, `weakFundMat` equals `weakFundMatOne`. -/
theorem weakFundMat_one_eq_weakFundMatOne (Apos Aneg : Matrix V V ℝ) :
    weakFundMat Apos Aneg 1 = weakFundMatOne Apos Aneg := by
  simp [weakFundMat_def, weakFundMatOne_def]

/-- Neumann-series expansion $Q = \sum_{k=0}^\infty p_w^k T_w^k$ for $0 \le p_w < 1$. -/
theorem weakFundMat_eq_neumann {Apos Aneg : Matrix V V ℝ}
    (hpos : ∀ i j, 0 ≤ Apos i j) (hneg : ∀ i j, 0 ≤ Aneg i j) (hk : ∀ i, 0 < nodeDeg Apos Aneg i)
    {pw : ℝ} (hpw₀ : 0 ≤ pw) (hpw₁ : pw < 1) :
    weakFundMat Apos Aneg pw = neumannSeries (weakLeakyTrans Apos Aneg) pw := by
  rw [weakFundMat_def,
    inv_one_sub_smul_eq_neumannSeries (isRowSubstochastic_weakLeakyTrans hpos hneg hk) hpw₀ hpw₁]

/-- Entrywise nonnegativity of `weakFundMat` for $0 \le p_w < 1$. -/
theorem weakFundMat_nonneg {Apos Aneg : Matrix V V ℝ}
    (hpos : ∀ i j, 0 ≤ Apos i j) (hneg : ∀ i j, 0 ≤ Aneg i j) (hk : ∀ i, 0 < nodeDeg Apos Aneg i)
    {pw : ℝ} (hpw₀ : 0 ≤ pw) (hpw₁ : pw < 1) (a b : V ⊕ V) :
    0 ≤ weakFundMat Apos Aneg pw a b := by
  rw [weakFundMat_def]
  exact inv_one_sub_smul_nonneg_of_substochastic
    (isRowSubstochastic_weakLeakyTrans hpos hneg hk) hpw₀ hpw₁ a b

private lemma weakFundMat_eq_fromBlocks_of_right_inv {Apos Aneg : Matrix V V ℝ} {pw : ℝ}
    {R : Matrix V V ℝ} (hR : (1 - pw • posTrans Apos Aneg) * R = 1) :
    weakFundMat Apos Aneg pw =
      Matrix.fromBlocks R (pw • (R * negTrans Apos Aneg * R)) 0 R := by
  rw [weakFundMat_def]
  refine Matrix.inv_eq_right_inv ?_
  have hL : (1 : Matrix (V ⊕ V) (V ⊕ V) ℝ) - pw • weakLeakyTrans Apos Aneg =
      Matrix.fromBlocks (1 - pw • posTrans Apos Aneg) (-(pw • negTrans Apos Aneg)) 0
        (1 - pw • posTrans Apos Aneg) := by
    ext (i | i) (j | j) <;> simp [weakLeakyTrans_def, Matrix.one_apply]
  rw [hL, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.zero_mul, hR]
  have h12 : (1 - pw • posTrans Apos Aneg) * (pw • (R * negTrans Apos Aneg * R)) +
      -(pw • negTrans Apos Aneg) * R = 0 := by
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hR, Matrix.one_mul,
      Matrix.neg_mul, Matrix.smul_mul, add_neg_cancel]
  rw [h12, Matrix.fromBlocks_one]

/-- Block formula $Q = \begin{pmatrix} R & p_w R T_- R \\ 0 & R \end{pmatrix}$ with
$R = (I - p_w T_+)^{-1}$ for $0 \le p_w < 1$. -/
theorem weakFundMat_eq_fromBlocks {Apos Aneg : Matrix V V ℝ}
    (hpos : ∀ i j, 0 ≤ Apos i j) (hneg : ∀ i j, 0 ≤ Aneg i j) (hk : ∀ i, 0 < nodeDeg Apos Aneg i)
    {pw : ℝ} (hpw₀ : 0 ≤ pw) (hpw₁ : pw < 1) :
    let R := (1 - pw • posTrans Apos Aneg)⁻¹
    weakFundMat Apos Aneg pw =
      Matrix.fromBlocks R (pw • (R * negTrans Apos Aneg * R)) 0 R := by
  intro R
  have hTp := isRowSubstochastic_posTrans hpos hneg hk
  have hR : (1 - pw • posTrans Apos Aneg) * R = 1 := by
    change (1 - pw • posTrans Apos Aneg) * (1 - pw • posTrans Apos Aneg)⁻¹ = 1
    rw [inv_one_sub_smul_eq_neumannSeries hTp hpw₀ hpw₁]
    exact one_sub_smul_mul_neumannSeries hTp hpw₀ hpw₁
  exact weakFundMat_eq_fromBlocks_of_right_inv hR

/-- Block formula $Q_1 = \begin{pmatrix} R_1 & R_1 T_- R_1 \\ 0 & R_1 \end{pmatrix}$ with
$R_1 = (I - T_+)^{-1}$ at $p_w = 1$ when $\rho(T_+) < 1$. -/
theorem weakFundMatOne_eq_fromBlocks {Apos Aneg : Matrix V V ℝ}
    (hρpos : Matrix.perronRoot (posTrans Apos Aneg) < 1) :
    let R := (1 - posTrans Apos Aneg)⁻¹
    weakFundMatOne Apos Aneg = Matrix.fromBlocks R (R * negTrans Apos Aneg * R) 0 R := by
  intro R
  have hR : (1 - (1 : ℝ) • posTrans Apos Aneg) * R = 1 := by
    rw [one_smul]
    exact Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_one_sub_of_perronRoot_lt_one hρpos))
  simpa only [weakFundMat_one_eq_weakFundMatOne, one_smul] using
    weakFundMat_eq_fromBlocks_of_right_inv hR

/-- Conditional expected weak-walk length $\mathbb{E}[l \mid X_0 = i] =
\sum_b Q_{\mathrm{inl}\,i,b}$ starting as a positive walker at `i`. -/
noncomputable def weakExpectedWalkLengthFrom (Apos Aneg : Matrix V V ℝ) (pw : ℝ) (i : V) : ℝ :=
  ∑ b : V ⊕ V, weakFundMat Apos Aneg pw (Sum.inl i) b
/-- Definitional formula for `weakExpectedWalkLengthFrom`. -/
lemma weakExpectedWalkLengthFrom_def (Apos Aneg : Matrix V V ℝ) (pw : ℝ) :
    weakExpectedWalkLengthFrom Apos Aneg pw =
      fun i ↦ ∑ b : V ⊕ V, weakFundMat Apos Aneg pw (Sum.inl i) b := by rfl
/-- Evaluation of `weakExpectedWalkLengthFrom` at node `i`. -/
@[simp, grind =] lemma weakExpectedWalkLengthFrom_apply (Apos Aneg : Matrix V V ℝ) (pw : ℝ)
    (i : V) : weakExpectedWalkLengthFrom Apos Aneg pw i =
      ∑ b : V ⊕ V, weakFundMat Apos Aneg pw (Sum.inl i) b := by rfl

/-- Expected weak-walk length $\mathbb{E}[l] = \sum_i \mathbb{E}[l \mid X_0 = i] P(X_0 = i)$. -/
noncomputable def weakExpectedWalkLength (Apos Aneg : Matrix V V ℝ) (pw : ℝ) (P : V → ℝ) : ℝ :=
  ∑ i : V, weakExpectedWalkLengthFrom Apos Aneg pw i * P i
/-- Definitional formula for `weakExpectedWalkLength`. -/
lemma weakExpectedWalkLength_def (Apos Aneg : Matrix V V ℝ) (pw : ℝ) :
    weakExpectedWalkLength Apos Aneg pw =
      fun P ↦ ∑ i : V, weakExpectedWalkLengthFrom Apos Aneg pw i * P i := by rfl
/-- Evaluation of `weakExpectedWalkLength` on initial distribution `P`. -/
@[simp, grind =] lemma weakExpectedWalkLength_apply (Apos Aneg : Matrix V V ℝ) (pw : ℝ)
    (P : V → ℝ) : weakExpectedWalkLength Apos Aneg pw P =
      ∑ i : V, weakExpectedWalkLengthFrom Apos Aneg pw i * P i := by rfl

private lemma summable_weakExpectedWalkLengthFrom_terms {Apos Aneg : Matrix V V ℝ}
    (hpos : ∀ i j, 0 ≤ Apos i j) (hneg : ∀ i j, 0 ≤ Aneg i j) (hk : ∀ i, 0 < nodeDeg Apos Aneg i)
    {pw : ℝ} (hpw₀ : 0 ≤ pw) (hpw₁ : pw < 1) (i : V) :
    Summable fun t : ℕ ↦ pw ^ t * ∑ b : V ⊕ V, (weakLeakyTrans Apos Aneg ^ t) (Sum.inl i) b := by
  have hTw := isRowSubstochastic_weakLeakyTrans hpos hneg hk
  exact Summable.of_nonneg_of_le
    (fun t ↦ mul_nonneg (pow_nonneg hpw₀ t)
      (Finset.sum_nonneg fun b _ ↦ ((hTw.pow t).nonneg (Sum.inl i) b)))
    (fun t ↦ mul_le_of_le_one_right (pow_nonneg hpw₀ t) ((hTw.pow t).rowSum_le_one (Sum.inl i)))
    (summable_geometric_of_lt_one hpw₀ hpw₁)

/-- Series representation $\mathbb{E}[l \mid X_0 = i] =
\sum_{t=0}^\infty p_w^t \sum_b (T_w^t)_{\mathrm{inl}\,i,b}$ for $0 \le p_w < 1$. -/
theorem weakExpectedWalkLengthFrom_eq_tsum {Apos Aneg : Matrix V V ℝ}
    (hpos : ∀ i j, 0 ≤ Apos i j) (hneg : ∀ i j, 0 ≤ Aneg i j) (hk : ∀ i, 0 < nodeDeg Apos Aneg i)
    {pw : ℝ} (hpw₀ : 0 ≤ pw) (hpw₁ : pw < 1) (i : V) :
    weakExpectedWalkLengthFrom Apos Aneg pw i =
      ∑' t : ℕ, pw ^ t * ∑ b : V ⊕ V, (weakLeakyTrans Apos Aneg ^ t) (Sum.inl i) b := by
  have hTw := isRowSubstochastic_weakLeakyTrans hpos hneg hk
  rw [weakExpectedWalkLengthFrom_apply, weakFundMat_eq_neumann hpos hneg hk hpw₀ hpw₁]
  simp_rw [neumannSeries_apply]
  rw [← Summable.tsum_finsetSum
    (fun b _ ↦ summable_neumannSeries_entry hTw hpw₀ hpw₁ (Sum.inl i) b)]
  exact tsum_congr fun t ↦ (Finset.mul_sum _ _ _).symm

/-- Lower bound $1 \le \mathbb{E}[l \mid X_0 = i]$ for $0 \le p_w < 1$. -/
theorem one_le_weakExpectedWalkLengthFrom {Apos Aneg : Matrix V V ℝ}
    (hpos : ∀ i j, 0 ≤ Apos i j) (hneg : ∀ i j, 0 ≤ Aneg i j) (hk : ∀ i, 0 < nodeDeg Apos Aneg i)
    {pw : ℝ} (hpw₀ : 0 ≤ pw) (hpw₁ : pw < 1) (i : V) :
    1 ≤ weakExpectedWalkLengthFrom Apos Aneg pw i := by
  have hTw := isRowSubstochastic_weakLeakyTrans hpos hneg hk
  rw [weakExpectedWalkLengthFrom_eq_tsum hpos hneg hk hpw₀ hpw₁ i]
  have h0 : (pw ^ 0 * ∑ b : V ⊕ V, (weakLeakyTrans Apos Aneg ^ 0) (Sum.inl i) b) = 1 := by
    simp [Matrix.one_apply]
  exact h0 ▸ (summable_weakExpectedWalkLengthFrom_terms hpos hneg hk hpw₀ hpw₁ i).le_tsum 0
    fun t _ ↦ mul_nonneg (pow_nonneg hpw₀ t)
      (Finset.sum_nonneg fun b _ ↦ ((hTw.pow t).nonneg (Sum.inl i) b))

/-- Upper bound $\mathbb{E}[l \mid X_0 = i] \le 1 / (1 - p_w)$ against strong-walk length. -/
theorem weakExpectedWalkLengthFrom_le_strong {Apos Aneg : Matrix V V ℝ}
    (hpos : ∀ i j, 0 ≤ Apos i j) (hneg : ∀ i j, 0 ≤ Aneg i j) (hk : ∀ i, 0 < nodeDeg Apos Aneg i)
    {pw : ℝ} (hpw₀ : 0 ≤ pw) (hpw₁ : pw < 1) (i : V) :
    weakExpectedWalkLengthFrom Apos Aneg pw i ≤ 1 / (1 - pw) := by
  have hTw := isRowSubstochastic_weakLeakyTrans hpos hneg hk
  rw [weakExpectedWalkLengthFrom_eq_tsum hpos hneg hk hpw₀ hpw₁ i, one_div,
    ← tsum_geometric_of_lt_one hpw₀ hpw₁]
  exact (summable_weakExpectedWalkLengthFrom_terms hpos hneg hk hpw₀ hpw₁ i).tsum_le_tsum
    (fun t ↦ mul_le_of_le_one_right (pow_nonneg hpw₀ t) ((hTw.pow t).rowSum_le_one (Sum.inl i)))
    (summable_geometric_of_lt_one hpw₀ hpw₁)

/-- Upper bound $\mathbb{E}[l] \le 1 / (1 - p_w)$ for any initial distribution `P`. -/
theorem weakExpectedWalkLength_le_strong {Apos Aneg : Matrix V V ℝ}
    (hpos : ∀ i j, 0 ≤ Apos i j) (hneg : ∀ i j, 0 ≤ Aneg i j) (hk : ∀ i, 0 < nodeDeg Apos Aneg i)
    {pw : ℝ} (hpw₀ : 0 ≤ pw) (hpw₁ : pw < 1) {P : V → ℝ}
    (hP₀ : ∀ i, 0 ≤ P i) (hP₁ : ∑ i : V, P i = 1) :
    weakExpectedWalkLength Apos Aneg pw P ≤ 1 / (1 - pw) := by
  rw [weakExpectedWalkLength_apply]
  calc ∑ i : V, weakExpectedWalkLengthFrom Apos Aneg pw i * P i
      ≤ ∑ i : V, (1 / (1 - pw)) * P i := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right
          (weakExpectedWalkLengthFrom_le_strong hpos hneg hk hpw₀ hpw₁ i) (hP₀ i)
    _ = (1 / (1 - pw)) * ∑ i : V, P i := (Finset.mul_sum _ _ _).symm
    _ = 1 / (1 - pw) := by rw [hP₁, mul_one]

/-- When $A_- = 0$, the weak walk never leaks probability and $\mathbb{E}[l \mid X_0 = i] =
1 / (1 - p_w)$. -/
theorem weakExpectedWalkLengthFrom_eq_strong_of_neg_zero {Apos : Matrix V V ℝ}
    (hpos : ∀ i j, 0 ≤ Apos i j) (hk : ∀ i, 0 < nodeDeg Apos 0 i)
    {pw : ℝ} (hpw₀ : 0 ≤ pw) (hpw₁ : pw < 1) (i : V) :
    weakExpectedWalkLengthFrom Apos 0 pw i = 1 / (1 - pw) := by
  have hneg : ∀ u v : V, 0 ≤ (0 : Matrix V V ℝ) u v := fun _ _ ↦ le_rfl
  have hstoch : IsStochasticMatrix (weakLeakyTrans Apos 0) := by
    refine ⟨(isRowSubstochastic_weakLeakyTrans hpos hneg hk).nonneg, fun a ↦ ?_⟩
    rcases a with u | u
    · exact weakLeakyTrans_row_sum_inl (fun v ↦ (hk v).ne') u
    · rw [weakLeakyTrans_row_sum_inr_eq_one_sub (fun v ↦ (hk v).ne') u]; simp [negTrans_apply]
  rw [weakExpectedWalkLengthFrom_eq_tsum hpos hneg hk hpw₀ hpw₁ i, one_div,
    ← tsum_geometric_of_lt_one hpw₀ hpw₁]
  exact tsum_congr fun t ↦ by rw [(isStochasticMatrix_pow hstoch t).row_sum (Sum.inl i), mul_one]

/-- Strict reduction $\mathbb{E}[l \mid X_0 = i] < 1 / (1 - p_w)$ when $0 < p_w < 1$ and some
$m$-step survival mass from `Sum.inl i` is strictly below `1`. -/
theorem weakExpectedWalkLengthFrom_lt_strong_of_pow_rowSum_lt_one {Apos Aneg : Matrix V V ℝ}
    (hpos : ∀ i j, 0 ≤ Apos i j) (hneg : ∀ i j, 0 ≤ Aneg i j) (hk : ∀ i, 0 < nodeDeg Apos Aneg i)
    {pw : ℝ} (hpw₀ : 0 < pw) (hpw₁ : pw < 1) {i : V}
    (hle : ∃ m : ℕ, ∑ b : V ⊕ V, (weakLeakyTrans Apos Aneg ^ m) (Sum.inl i) b < 1) :
    weakExpectedWalkLengthFrom Apos Aneg pw i < 1 / (1 - pw) := by
  obtain ⟨m, hm⟩ := hle
  have hTw := isRowSubstochastic_weakLeakyTrans hpos hneg hk
  rw [weakExpectedWalkLengthFrom_eq_tsum hpos hneg hk hpw₀.le hpw₁ i, one_div,
    ← tsum_geometric_of_lt_one hpw₀.le hpw₁]
  refine (summable_weakExpectedWalkLengthFrom_terms hpos hneg hk hpw₀.le hpw₁ i).tsum_lt_tsum
    (i := m)
    (fun t ↦ mul_le_of_le_one_right (pow_nonneg hpw₀.le t) ((hTw.pow t).rowSum_le_one (Sum.inl i)))
    ?_ (summable_geometric_of_lt_one hpw₀.le hpw₁)
  simpa only [mul_one] using mul_lt_mul_of_pos_left hm (pow_pos hpw₀ m)

/-- Strict reduction $\mathbb{E}[l \mid X_0 = i] < 1 / (1 - p_w)$ when node `i` has a two-step
negative-edge path `i -(−)→ j -(−)→ k`. -/
theorem weakExpectedWalkLengthFrom_lt_strong_of_two_neg {Apos Aneg : Matrix V V ℝ}
    (hpos : ∀ i j, 0 ≤ Apos i j) (hneg : ∀ i j, 0 ≤ Aneg i j) (hk : ∀ i, 0 < nodeDeg Apos Aneg i)
    {pw : ℝ} (hpw₀ : 0 < pw) (hpw₁ : pw < 1) {i : V}
    (hpath : ∃ j k : V, 0 < Aneg i j ∧ 0 < Aneg j k) :
    weakExpectedWalkLengthFrom Apos Aneg pw i < 1 / (1 - pw) := by
  obtain ⟨j, k, hij, hjk⟩ := hpath
  have hTw := isRowSubstochastic_weakLeakyTrans hpos hneg hk
  refine weakExpectedWalkLengthFrom_lt_strong_of_pow_rowSum_lt_one hpos hneg hk hpw₀ hpw₁ ⟨2, ?_⟩
  have hsplit : ∑ b : V ⊕ V, (weakLeakyTrans Apos Aneg ^ 2) (Sum.inl i) b =
      ∑ c : V ⊕ V, weakLeakyTrans Apos Aneg (Sum.inl i) c *
        ∑ b : V ⊕ V, weakLeakyTrans Apos Aneg c b := by
    simp_rw [pow_two, Matrix.mul_apply]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hsplit]
  have hpos_ij : 0 < weakLeakyTrans Apos Aneg (Sum.inl i) (Sum.inr j) := by
    rw [weakLeakyTrans_apply_inl_inr, negTrans_apply]; exact div_pos hij (hk i)
  have hrow_j : ∑ b : V ⊕ V, weakLeakyTrans Apos Aneg (Sum.inr j) b < 1 := by
    rw [weakLeakyTrans_row_sum_inr_eq_one_sub (fun v ↦ (hk v).ne') j]
    have hsum_pos : 0 < ∑ r : V, negTrans Apos Aneg j r :=
      Finset.sum_pos' (fun r _ ↦ by rw [negTrans_apply]; exact div_nonneg (hneg j r) (hk j).le)
        ⟨k, Finset.mem_univ k, by rw [negTrans_apply]; exact div_pos hjk (hk j)⟩
    linarith
  have hlt := Finset.sum_lt_sum
    (fun c _ ↦ mul_le_of_le_one_right (hTw.nonneg (Sum.inl i) c) (hTw.rowSum_le_one c))
    ⟨Sum.inr j, Finset.mem_univ _, by
      simpa only [mul_one] using mul_lt_mul_of_pos_left hrow_j hpos_ij⟩
  simpa only [mul_one] using hlt.trans_le (hTw.rowSum_le_one (Sum.inl i))

/-- Parameter-free ($p_w = 1$) expected walk length expressed via `weakFundMatOne`. -/
theorem weakExpectedWalkLengthFrom_one (Apos Aneg : Matrix V V ℝ) (i : V) :
    weakExpectedWalkLengthFrom Apos Aneg 1 i =
      ∑ b : V ⊕ V, weakFundMatOne Apos Aneg (Sum.inl i) b := by
  rw [weakExpectedWalkLengthFrom_apply, weakFundMat_one_eq_weakFundMatOne]

/-- At $p_w = 1$, $\mathbb{E}[l \mid X_0 = i] \ge 1$ whenever $\rho(T_w) < 1$. -/
theorem one_le_weakExpectedWalkLengthFrom_one {Apos Aneg : Matrix V V ℝ}
    (hpos : ∀ i j, 0 ≤ Apos i j) (hneg : ∀ i j, 0 ≤ Aneg i j) (hk : ∀ i, 0 < nodeDeg Apos Aneg i)
    (hρ : Matrix.perronRoot (weakLeakyTrans Apos Aneg) < 1) (i : V) :
    1 ≤ weakExpectedWalkLengthFrom Apos Aneg 1 i := by
  rw [weakExpectedWalkLengthFrom_one]
  exact one_le_sum_weakFundMatOne_row hpos hneg hk hρ (Sum.inl i)

end WeakWalkLength

section WeakBalance

variable {V : Type*} [Fintype V]

private lemma posTrans_eq_zero_of_ne {Apos Aneg : Matrix V V ℝ} {c : V → ℕ}
    (hbalPos : ∀ i j, Apos i j ≠ 0 → c i = c j) {i j : V} (hne : c i ≠ c j) :
    posTrans Apos Aneg i j = 0 := by
  have h0 : Apos i j = 0 := by_contra fun h ↦ hne (hbalPos i j h)
  simp [posTrans_apply, h0]

private lemma negTrans_eq_zero_of_eq {Apos Aneg : Matrix V V ℝ} {c : V → ℕ}
    (hbalNeg : ∀ i j, Aneg i j ≠ 0 → c i ≠ c j) {i j : V} (heq : c i = c j) :
    negTrans Apos Aneg i j = 0 := by
  have h0 : Aneg i j = 0 := by_contra fun h ↦ hbalNeg i j h heq
  simp [negTrans_apply, h0]

variable [DecidableEq V]

/-- Under weak balance `c`, positive-edge walks remain inside their starting cluster. -/
theorem posTrans_pow_eq_zero_of_ne {Apos Aneg : Matrix V V ℝ} {c : V → ℕ}
    (hbalPos : ∀ i j, Apos i j ≠ 0 → c i = c j) :
    ∀ n : ℕ, ∀ {i j : V}, c i ≠ c j → (posTrans Apos Aneg ^ n) i j = 0
  | 0, i, j, hne => by
    have hij : i ≠ j := fun h ↦ hne (congrArg c h); simp [hij]
  | n + 1, i, j, hne => by
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hir : c i = c r
    · rw [posTrans_eq_zero_of_ne hbalPos (hir ▸ hne), mul_zero]
    · rw [posTrans_pow_eq_zero_of_ne hbalPos n hir, zero_mul]

/-- Under weak balance `c`, single-negative-edge walks never end in their starting cluster. -/
theorem weakUpperBlock_eq_zero_of_eq {Apos Aneg : Matrix V V ℝ} {c : V → ℕ}
    (hbalPos : ∀ i j, Apos i j ≠ 0 → c i = c j)
    (hbalNeg : ∀ i j, Aneg i j ≠ 0 → c i ≠ c j)
    (n : ℕ) {i j : V} (heq : c i = c j) :
    weakUpperBlock (posTrans Apos Aneg) (negTrans Apos Aneg) n i j = 0 := by
  rw [weakUpperBlock_def, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  simp only [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  by_cases hvj : c v = c j
  · have hleft : ∑ u : V, (posTrans Apos Aneg ^ k) i u * negTrans Apos Aneg u v = 0 := by
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      by_cases hiu : c i = c u
      · rw [negTrans_eq_zero_of_eq hbalNeg (hiu.symm.trans (heq.trans hvj.symm)), mul_zero]
      · rw [posTrans_pow_eq_zero_of_ne hbalPos k hiu, zero_mul]
    rw [hleft, zero_mul]
  · rw [posTrans_pow_eq_zero_of_ne hbalPos (n - 1 - k) hvj, mul_zero]

/-- Under weak balance, `weakFundMat` vanishes on `(Sum.inl i, Sum.inl j)` when `c i ≠ c j`. -/
theorem weakFundMat_inl_inl_eq_zero_of_ne {Apos Aneg : Matrix V V ℝ}
    (hpos : ∀ i j, 0 ≤ Apos i j) (hneg : ∀ i j, 0 ≤ Aneg i j) (hk : ∀ i, 0 < nodeDeg Apos Aneg i)
    {pw : ℝ} (hpw₀ : 0 ≤ pw) (hpw₁ : pw < 1) {c : V → ℕ}
    (hbalPos : ∀ i j, Apos i j ≠ 0 → c i = c j) {i j : V} (hne : c i ≠ c j) :
    weakFundMat Apos Aneg pw (Sum.inl i) (Sum.inl j) = 0 := by
  rw [weakFundMat_eq_neumann hpos hneg hk hpw₀ hpw₁, neumannSeries_apply]
  simp [posTrans_pow_eq_zero_of_ne hbalPos _ hne]

/-- Under weak balance, `weakFundMat` vanishes on `(Sum.inl i, Sum.inr j)` when `c i = c j`. -/
theorem weakFundMat_inl_inr_eq_zero_of_eq {Apos Aneg : Matrix V V ℝ}
    (hpos : ∀ i j, 0 ≤ Apos i j) (hneg : ∀ i j, 0 ≤ Aneg i j) (hk : ∀ i, 0 < nodeDeg Apos Aneg i)
    {pw : ℝ} (hpw₀ : 0 ≤ pw) (hpw₁ : pw < 1) {c : V → ℕ}
    (hbalPos : ∀ i j, Apos i j ≠ 0 → c i = c j)
    (hbalNeg : ∀ i j, Aneg i j ≠ 0 → c i ≠ c j) {i j : V} (heq : c i = c j) :
    weakFundMat Apos Aneg pw (Sum.inl i) (Sum.inr j) = 0 := by
  rw [weakFundMat_eq_neumann hpos hneg hk hpw₀ hpw₁, neumannSeries_apply]
  simp [weakUpperBlock_eq_zero_of_eq hbalPos hbalNeg _ heq]

/-- Under weak balance, `weakFundMatOne` vanishes on `(Sum.inl i, Sum.inl j)` when `c i ≠ c j`. -/
theorem weakFundMatOne_inl_inl_eq_zero_of_ne {Apos Aneg : Matrix V V ℝ}
    (hρ : Matrix.perronRoot (weakLeakyTrans Apos Aneg) < 1) {c : V → ℕ}
    (hbalPos : ∀ i j, Apos i j ≠ 0 → c i = c j) {i j : V} (hne : c i ≠ c j) :
    weakFundMatOne Apos Aneg (Sum.inl i) (Sum.inl j) = 0 := by
  have hhas := Pi.hasSum.mp
    (Pi.hasSum.mp (hasSum_weakLeakyTrans_pow_weakFundMatOne hρ) (Sum.inl i)) (Sum.inl j)
  rw [← hhas.tsum_eq]; simp [posTrans_pow_eq_zero_of_ne hbalPos _ hne]

/-- Under weak balance, `weakFundMatOne` vanishes on `(Sum.inl i, Sum.inr j)` when `c i = c j`. -/
theorem weakFundMatOne_inl_inr_eq_zero_of_eq {Apos Aneg : Matrix V V ℝ}
    (hρ : Matrix.perronRoot (weakLeakyTrans Apos Aneg) < 1) {c : V → ℕ}
    (hbalPos : ∀ i j, Apos i j ≠ 0 → c i = c j)
    (hbalNeg : ∀ i j, Aneg i j ≠ 0 → c i ≠ c j) {i j : V} (heq : c i = c j) :
    weakFundMatOne Apos Aneg (Sum.inl i) (Sum.inr j) = 0 := by
  have hhas := Pi.hasSum.mp
    (Pi.hasSum.mp (hasSum_weakLeakyTrans_pow_weakFundMatOne hρ) (Sum.inl i)) (Sum.inr j)
  rw [← hhas.tsum_eq]; simp [weakUpperBlock_eq_zero_of_eq hbalPos hbalNeg _ heq]

private lemma weakRestartTrans_pow_cluster_invariant {Apos Aneg : Matrix V V ℝ} {c : V → ℕ}
    (hbalPos : ∀ i j, Apos i j ≠ 0 → c i = c j)
    (hbalNeg : ∀ i j, Aneg i j ≠ 0 → c i ≠ c j) (x : V) :
    ∀ n : ℕ,
      (∀ j : V, c x ≠ c j → (weakRestartTrans Apos Aneg x ^ n) (Sum.inl x) (Sum.inl j) = 0) ∧
      (∀ j : V, c x = c j → (weakRestartTrans Apos Aneg x ^ n) (Sum.inl x) (Sum.inr j) = 0)
  | 0 => ⟨fun j hne ↦ by have hxj : x ≠ j := fun h ↦ hne (congrArg c h); simp [hxj],
      fun _ _ ↦ by simp⟩
  | n + 1 => by
    obtain ⟨ih1, ih2⟩ := weakRestartTrans_pow_cluster_invariant hbalPos hbalNeg x n
    refine ⟨fun j hne ↦ ?_, fun j heq ↦ ?_⟩
    · rw [pow_succ, Matrix.mul_apply, Fintype.sum_sum_type]
      have hjx : j ≠ x := fun h ↦ hne (congrArg c h.symm)
      have hs1 : ∑ r : V, (weakRestartTrans Apos Aneg x ^ n) (Sum.inl x) (Sum.inl r) *
          weakRestartTrans Apos Aneg x (Sum.inl r) (Sum.inl j) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by
          by_cases hxr : c x = c r
          · rw [weakRestartTrans_apply_inl_inl, posTrans_eq_zero_of_ne hbalPos (hxr ▸ hne),
              mul_zero]
          · rw [ih1 r hxr, zero_mul]
      have hs2 : ∑ r : V, (weakRestartTrans Apos Aneg x ^ n) (Sum.inl x) (Sum.inr r) *
          weakRestartTrans Apos Aneg x (Sum.inr r) (Sum.inl j) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by simp [weakRestartTrans_apply_inr_inl, hjx]
      rw [hs1, hs2, add_zero]
    · rw [pow_succ, Matrix.mul_apply, Fintype.sum_sum_type]
      have hs1 : ∑ r : V, (weakRestartTrans Apos Aneg x ^ n) (Sum.inl x) (Sum.inl r) *
          weakRestartTrans Apos Aneg x (Sum.inl r) (Sum.inr j) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by
          by_cases hxr : c x = c r
          · rw [weakRestartTrans_apply_inl_inr,
              negTrans_eq_zero_of_eq hbalNeg (hxr.symm.trans heq), mul_zero]
          · rw [ih1 r hxr, zero_mul]
      have hs2 : ∑ r : V, (weakRestartTrans Apos Aneg x ^ n) (Sum.inl x) (Sum.inr r) *
          weakRestartTrans Apos Aneg x (Sum.inr r) (Sum.inr j) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by
          by_cases hxr : c x = c r
          · rw [ih2 r hxr, zero_mul]
          · rw [weakRestartTrans_apply_inr_inr,
              posTrans_eq_zero_of_ne hbalPos (fun h ↦ hxr (heq.trans h.symm)), mul_zero]
      rw [hs1, hs2, add_zero]

/-- Under weak balance, `weakRestartTrans Apos Aneg x ^ n` vanishes on `(Sum.inl x, Sum.inl j)`
when `c x ≠ c j`. -/
theorem weakRestartTrans_pow_inl_inl_eq_zero_of_ne {Apos Aneg : Matrix V V ℝ} {c : V → ℕ}
    (hbalPos : ∀ i j, Apos i j ≠ 0 → c i = c j)
    (hbalNeg : ∀ i j, Aneg i j ≠ 0 → c i ≠ c j) (x : V) (n : ℕ) {j : V} (hne : c x ≠ c j) :
    (weakRestartTrans Apos Aneg x ^ n) (Sum.inl x) (Sum.inl j) = 0 :=
  (weakRestartTrans_pow_cluster_invariant hbalPos hbalNeg x n).1 j hne

/-- Under weak balance, `weakRestartTrans Apos Aneg x ^ n` vanishes on `(Sum.inl x, Sum.inr j)`
when `c x = c j`. -/
theorem weakRestartTrans_pow_inl_inr_eq_zero_of_eq {Apos Aneg : Matrix V V ℝ} {c : V → ℕ}
    (hbalPos : ∀ i j, Apos i j ≠ 0 → c i = c j)
    (hbalNeg : ∀ i j, Aneg i j ≠ 0 → c i ≠ c j) (x : V) (n : ℕ) {j : V} (heq : c x = c j) :
    (weakRestartTrans Apos Aneg x ^ n) (Sum.inl x) (Sum.inr j) = 0 :=
  (weakRestartTrans_pow_cluster_invariant hbalPos hbalNeg x n).2 j heq

/-- Under weak balance, `weakPosSimilarity` vanishes across clusters for $0 \le p_w < 1$. -/
theorem weakBalanced_weakPosSimilarity_eq_zero_of_ne {Apos Aneg : Matrix V V ℝ}
    (hpos : ∀ i j, 0 ≤ Apos i j) (hneg : ∀ i j, 0 ≤ Aneg i j) (hk : ∀ i, 0 < nodeDeg Apos Aneg i)
    {pw : ℝ} (hpw₀ : 0 ≤ pw) (hpw₁ : pw < 1) {c : V → ℕ}
    (hbalPos : ∀ i j, Apos i j ≠ 0 → c i = c j)
    (hbalNeg : ∀ i j, Aneg i j ≠ 0 → c i ≠ c j) {x j : V} (hne : c x ≠ c j) :
    weakPosSimilarity Apos Aneg pw x j = 0 := by
  have hsub := isRowSubstochastic_of_isStochasticMatrix
    (isStochasticMatrix_weakRestartTrans hpos hneg hk x)
  rw [weakPosSimilarity_apply, weakRwrStationary_apply,
    inv_one_sub_smul_eq_neumannSeries hsub hpw₀ hpw₁, neumannSeries_apply]
  simp [weakRestartTrans_pow_inl_inl_eq_zero_of_ne hbalPos hbalNeg x _ hne]

/-- Under weak balance, `weakNegSimilarity` vanishes within clusters for $0 \le p_w < 1$. -/
theorem weakBalanced_weakNegSimilarity_eq_zero_of_eq {Apos Aneg : Matrix V V ℝ}
    (hpos : ∀ i j, 0 ≤ Apos i j) (hneg : ∀ i j, 0 ≤ Aneg i j) (hk : ∀ i, 0 < nodeDeg Apos Aneg i)
    {pw : ℝ} (hpw₀ : 0 ≤ pw) (hpw₁ : pw < 1) {c : V → ℕ}
    (hbalPos : ∀ i j, Apos i j ≠ 0 → c i = c j)
    (hbalNeg : ∀ i j, Aneg i j ≠ 0 → c i ≠ c j) {x j : V} (heq : c x = c j) :
    weakNegSimilarity Apos Aneg pw x j = 0 := by
  have hsub := isRowSubstochastic_of_isStochasticMatrix
    (isStochasticMatrix_weakRestartTrans hpos hneg hk x)
  rw [weakNegSimilarity_apply, weakRwrStationary_apply,
    inv_one_sub_smul_eq_neumannSeries hsub hpw₀ hpw₁, neumannSeries_apply]
  simp [weakRestartTrans_pow_inl_inr_eq_zero_of_eq hbalPos hbalNeg x _ heq]

/-- Sign consistency of weak signed similarity under weak structural balance ($0 \le p_w < 1$). -/
theorem weakBalanced_weakSignedSimilarity_sign {Apos Aneg : Matrix V V ℝ}
    (hpos : ∀ i j, 0 ≤ Apos i j) (hneg : ∀ i j, 0 ≤ Aneg i j) (hk : ∀ i, 0 < nodeDeg Apos Aneg i)
    {pw : ℝ} (hpw₀ : 0 ≤ pw) (hpw₁ : pw < 1) {c : V → ℕ}
    (hbalPos : ∀ i j, Apos i j ≠ 0 → c i = c j)
    (hbalNeg : ∀ i j, Aneg i j ≠ 0 → c i ≠ c j) (x j : V) :
    (c x = c j → 0 ≤ weakSignedSimilarity Apos Aneg pw x j) ∧
      (c x ≠ c j → weakSignedSimilarity Apos Aneg pw x j ≤ 0) := by
  refine ⟨fun heq ↦ ?_, fun hne ↦ ?_⟩
  · rw [weakSignedSimilarity_apply,
      weakBalanced_weakNegSimilarity_eq_zero_of_eq hpos hneg hk hpw₀ hpw₁ hbalPos hbalNeg heq,
      sub_zero, weakPosSimilarity_apply]
    exact weakRwrStationary_nonneg hpos hneg hk hpw₀ hpw₁ x (Sum.inl j)
  · rw [weakSignedSimilarity_apply,
      weakBalanced_weakPosSimilarity_eq_zero_of_ne hpos hneg hk hpw₀ hpw₁ hbalPos hbalNeg hne,
      zero_sub, weakNegSimilarity_apply]
    exact neg_nonpos.mpr (weakRwrStationary_nonneg hpos hneg hk hpw₀ hpw₁ x (Sum.inr j))

/-- Sign consistency of weak RWR signed similarity directly from `IsWeaklyBalanced G isPos`. -/
theorem weakBalanced_weakSignedSimilarity_sign_of_simpleGraph (G : SimpleGraph V)
    (isPos : V → V → Prop) (hbal : IsWeaklyBalanced G isPos)
    (hk : ∀ i, 0 < nodeDeg (simpleSignedPosAdj G isPos) (simpleSignedNegAdj G isPos) i)
    {pw : ℝ} (hpw₀ : 0 ≤ pw) (hpw₁ : pw < 1) :
    ∃ c : V → ℕ, (∀ ⦃i j : V⦄, G.Adj i j → (isPos i j ↔ c i = c j)) ∧
      ∀ x j : V,
        (c x = c j → 0 ≤ weakSignedSimilarity (simpleSignedPosAdj G isPos)
          (simpleSignedNegAdj G isPos) pw x j) ∧
        (c x ≠ c j → weakSignedSimilarity (simpleSignedPosAdj G isPos)
          (simpleSignedNegAdj G isPos) pw x j ≤ 0) := by
  classical
  rw [isWeaklyBalanced_iff] at hbal
  obtain ⟨c, hc⟩ := hbal
  refine ⟨c, hc, weakBalanced_weakSignedSimilarity_sign (simpleSignedPosAdj_nonneg G isPos)
    (simpleSignedNegAdj_nonneg G isPos) hk hpw₀ hpw₁ (fun i j hij ↦ ?_) (fun i j hij ↦ ?_)⟩
  · rw [simpleSignedPosAdj_apply] at hij
    split_ifs at hij with h <;> [exact (hc h.1).mp h.2; exact absurd rfl hij]
  · rw [simpleSignedNegAdj_apply] at hij
    split_ifs at hij with h <;> [exact (hc h.1).not.mp h.2; exact absurd rfl hij]

/-- Sign consistency of the parameter-free ($p_w = 1$) stationary state `weakStationaryOne`
under weak structural balance when $\rho(T_w) < 1$. -/
theorem weakBalanced_weakStationaryOne_sign {Apos Aneg : Matrix V V ℝ}
    (hρ : Matrix.perronRoot (weakLeakyTrans Apos Aneg) < 1) {c : V → ℕ}
    (hbalPos : ∀ i j, Apos i j ≠ 0 → c i = c j)
    (hbalNeg : ∀ i j, Aneg i j ≠ 0 → c i ≠ c j) (x j : V) :
    (c x ≠ c j → weakStationaryOne Apos Aneg x (Sum.inl j) = 0) ∧
      (c x = c j → weakStationaryOne Apos Aneg x (Sum.inr j) = 0) :=
  ⟨fun hne ↦ by
      rw [weakStationaryOne_apply, weakFundMatOne_inl_inl_eq_zero_of_ne hρ hbalPos hne, mul_zero],
    fun heq ↦ by
      rw [weakStationaryOne_apply, weakFundMatOne_inl_inr_eq_zero_of_eq hρ hbalPos hbalNeg heq,
        mul_zero]⟩

end WeakBalance

section AsymmetricSeparation

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma weakRestartTrans_pow_inr_eq_zero_of_no_direct_neg {Apos Aneg : Matrix V V ℝ}
    {c : V → ℕ} (hbalPos : ∀ i j, Apos i j ≠ 0 → c i = c j)
    (hbalNeg : ∀ i j, Aneg i j ≠ 0 → c i ≠ c j) {x y : V}
    (hno : ∀ u v : V, c u = c x → c v = c y → Aneg u v = 0) :
    ∀ n : ℕ, ∀ v : V, c v = c y →
      (weakRestartTrans Apos Aneg x ^ n) (Sum.inl x) (Sum.inr v) = 0
  | 0, _, _ => by simp
  | n + 1, v, hvy => by
    rw [pow_succ, Matrix.mul_apply, Fintype.sum_sum_type]
    have hs1 : ∑ r : V, (weakRestartTrans Apos Aneg x ^ n) (Sum.inl x) (Sum.inl r) *
        weakRestartTrans Apos Aneg x (Sum.inl r) (Sum.inr v) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by
        by_cases hxr : c x = c r
        · rw [weakRestartTrans_apply_inl_inr, negTrans_apply, hno r v hxr.symm hvy, zero_div,
            mul_zero]
        · rw [weakRestartTrans_pow_inl_inl_eq_zero_of_ne hbalPos hbalNeg x n hxr, zero_mul]
    have hs2 : ∑ r : V, (weakRestartTrans Apos Aneg x ^ n) (Sum.inl x) (Sum.inr r) *
        weakRestartTrans Apos Aneg x (Sum.inr r) (Sum.inr v) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by
        by_cases hry : c r = c y
        · rw [weakRestartTrans_pow_inr_eq_zero_of_no_direct_neg hbalPos hbalNeg hno n r hry,
            zero_mul]
        · rw [weakRestartTrans_apply_inr_inr,
            posTrans_eq_zero_of_ne hbalPos (fun h ↦ hry (h.trans hvy)), mul_zero]
    rw [hs1, hs2, add_zero]

/-- Under weak balance with no direct negative edges between distinct clusters `c x` and `c y`,
every power of `weakRestartTrans Apos Aneg x` vanishes at `Sum.inl y` and `Sum.inr y`. -/
theorem weakRestartTrans_pow_eq_zero_of_no_direct_neg {Apos Aneg : Matrix V V ℝ} {c : V → ℕ}
    (hbalPos : ∀ i j, Apos i j ≠ 0 → c i = c j)
    (hbalNeg : ∀ i j, Aneg i j ≠ 0 → c i ≠ c j) {x y : V} (hcxy : c x ≠ c y)
    (hno : ∀ u v : V, c u = c x → c v = c y → Aneg u v = 0) (n : ℕ) :
    (weakRestartTrans Apos Aneg x ^ n) (Sum.inl x) (Sum.inl y) = 0 ∧
      (weakRestartTrans Apos Aneg x ^ n) (Sum.inl x) (Sum.inr y) = 0 :=
  ⟨weakRestartTrans_pow_inl_inl_eq_zero_of_ne hbalPos hbalNeg x n hcxy,
    weakRestartTrans_pow_inr_eq_zero_of_no_direct_neg hbalPos hbalNeg hno n y rfl⟩

/-- Under weak balance with no direct negative edges between distinct clusters `c x` and `c y`,
all weak RWR similarities between `x` and `y` vanish for $0 \le p_w < 1$. -/
theorem weakSignedSimilarity_eq_zero_of_no_direct_neg {Apos Aneg : Matrix V V ℝ}
    (hpos : ∀ i j, 0 ≤ Apos i j) (hneg : ∀ i j, 0 ≤ Aneg i j) (hk : ∀ i, 0 < nodeDeg Apos Aneg i)
    {pw : ℝ} (hpw₀ : 0 ≤ pw) (hpw₁ : pw < 1) {c : V → ℕ}
    (hbalPos : ∀ i j, Apos i j ≠ 0 → c i = c j)
    (hbalNeg : ∀ i j, Aneg i j ≠ 0 → c i ≠ c j) {x y : V} (hcxy : c x ≠ c y)
    (hno : ∀ u v : V, c u = c x → c v = c y → Aneg u v = 0) :
    weakPosSimilarity Apos Aneg pw x y = 0 ∧
      weakNegSimilarity Apos Aneg pw x y = 0 ∧
      weakSignedSimilarity Apos Aneg pw x y = 0 := by
  have hsub := isRowSubstochastic_of_isStochasticMatrix
    (isStochasticMatrix_weakRestartTrans hpos hneg hk x)
  have hpos0 : weakPosSimilarity Apos Aneg pw x y = 0 :=
    weakBalanced_weakPosSimilarity_eq_zero_of_ne hpos hneg hk hpw₀ hpw₁ hbalPos hbalNeg hcxy
  have hneg0 : weakNegSimilarity Apos Aneg pw x y = 0 := by
    rw [weakNegSimilarity_apply, weakRwrStationary_apply,
      inv_one_sub_smul_eq_neumannSeries hsub hpw₀ hpw₁, neumannSeries_apply]
    simp [(weakRestartTrans_pow_eq_zero_of_no_direct_neg hbalPos hbalNeg hcxy hno _).2]
  exact ⟨hpos0, hneg0, by rw [weakSignedSimilarity_apply, hpos0, hneg0, sub_self]⟩

/-- Under weak balance with no direct negative edges between distinct clusters `c x` and `c y`,
the parameter-free ($p_w = 1$) stationary state vanishes at `Sum.inl y` and `Sum.inr y`. -/
theorem weakStationaryOne_eq_zero_of_no_direct_neg {Apos Aneg : Matrix V V ℝ}
    (hρ : Matrix.perronRoot (weakLeakyTrans Apos Aneg) < 1) {c : V → ℕ}
    (hbalPos : ∀ i j, Apos i j ≠ 0 → c i = c j) {x y : V} (hcxy : c x ≠ c y)
    (hno : ∀ u v : V, c u = c x → c v = c y → Aneg u v = 0) :
    weakStationaryOne Apos Aneg x (Sum.inl y) = 0 ∧
      weakStationaryOne Apos Aneg x (Sum.inr y) = 0 := by
  refine ⟨by rw [weakStationaryOne_apply, weakFundMatOne_inl_inl_eq_zero_of_ne hρ hbalPos hcxy,
      mul_zero], ?_⟩
  rw [weakStationaryOne_apply]
  have hhas := Pi.hasSum.mp
    (Pi.hasSum.mp (hasSum_weakLeakyTrans_pow_weakFundMatOne hρ) (Sum.inl x)) (Sum.inr y)
  have hU0 : ∀ n : ℕ, weakUpperBlock (posTrans Apos Aneg) (negTrans Apos Aneg) n x y = 0 := by
    intro n
    rw [weakUpperBlock_def, Matrix.sum_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp only [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    by_cases hwy : c w = c y
    · have hleft : ∑ u : V, (posTrans Apos Aneg ^ k) x u * negTrans Apos Aneg u w = 0 :=
        Finset.sum_eq_zero fun u _ ↦ by
          by_cases hxu : c x = c u
          · rw [negTrans_apply, hno u w hxu.symm hwy, zero_div, mul_zero]
          · rw [posTrans_pow_eq_zero_of_ne hbalPos k hxu, zero_mul]
      rw [hleft, zero_mul]
    · rw [posTrans_pow_eq_zero_of_ne hbalPos (n - 1 - k) hwy, mul_zero]
  have hQ0 : weakFundMatOne Apos Aneg (Sum.inl x) (Sum.inr y) = 0 := by
    rw [← hhas.tsum_eq]; simp [hU0]
  rw [hQ0, mul_zero]

/-- A two-negative-edge path `x -(−)→ z -(−)→ y` creates strictly positive 2-step strong-walk
mass and strictly positive strong similarity for $0 < p_s < 1$. -/
theorem strongPosSimilarity_pos_of_two_neg_path {Apos Aneg : Matrix V V ℝ}
    (hpos : ∀ i j, 0 ≤ Apos i j) (hneg : ∀ i j, 0 ≤ Aneg i j) (hk : ∀ i, 0 < nodeDeg Apos Aneg i)
    {ps : ℝ} (hps₀ : 0 < ps) (hps₁ : ps < 1) {x y : V}
    (hpath : ∃ z : V, 0 < Aneg x z ∧ 0 < Aneg z y) :
    0 < (strongTrans Apos Aneg ^ 2) (Sum.inl x) (Sum.inl y) ∧
      0 < strongPosSimilarity Apos Aneg ps x y := by
  obtain ⟨z, hxz, hzy⟩ := hpath
  have hT := isStochasticMatrix_strongTrans hpos hneg hk
  have hsub := isRowSubstochastic_of_isStochasticMatrix hT
  have h2 : 0 < (strongTrans Apos Aneg ^ 2) (Sum.inl x) (Sum.inl y) := by
    rw [pow_two, Matrix.mul_apply]
    refine Finset.sum_pos' (fun c _ ↦ mul_nonneg (hT.1 (Sum.inl x) c) (hT.1 c (Sum.inl y)))
      ⟨Sum.inr z, Finset.mem_univ _, ?_⟩
    rw [strongTrans_apply_inl_inr, strongTrans_apply_inr_inl, negTrans_apply, negTrans_apply]
    exact mul_pos (div_pos hxz (hk x)) (div_pos hzy (hk z))
  refine ⟨h2, ?_⟩
  rw [strongPosSimilarity_apply, strongRwrStationary_apply,
    inv_one_sub_smul_eq_neumannSeries hsub hps₀.le hps₁, neumannSeries_apply]
  have hterm : 0 < ps ^ 2 * (strongTrans Apos Aneg ^ 2) (Sum.inl x) (Sum.inl y) :=
    mul_pos (pow_pos hps₀ 2) h2
  exact mul_pos (sub_pos.mpr hps₁) (lt_of_lt_of_le hterm
    ((summable_neumannSeries_entry hsub hps₀.le hps₁ (Sum.inl x) (Sum.inl y)).le_tsum 2
      fun n _ ↦ mul_nonneg (pow_nonneg hps₀.le n) ((hsub.pow n).nonneg _ _)))

/-- Zero positive adjacency matrix for the 3-node asymmetric ($a = 0$) witness. -/
def asym3PosAdj : Matrix (Fin 3) (Fin 3) ℝ := 0
/-- Definitional formula for `asym3PosAdj`. -/
lemma asym3PosAdj_def : asym3PosAdj = (0 : Matrix (Fin 3) (Fin 3) ℝ) := by rfl
/-- Entrywise evaluation of `asym3PosAdj`. -/
@[simp, grind =] lemma asym3PosAdj_apply (i j : Fin 3) : asym3PosAdj i j = 0 := by rfl

/-- Negative adjacency matrix for the 3-node asymmetric ($a = 0$) witness (`0-2` and `1-2`). -/
def asym3NegAdj : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else 0
/-- Definitional formula for `asym3NegAdj`. -/
lemma asym3NegAdj_def : asym3NegAdj = Matrix.of fun i j : Fin 3 ↦
    if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else 0 :=
  by rfl
/-- Entrywise evaluation of `asym3NegAdj`. -/
@[simp, grind =] lemma asym3NegAdj_apply (i j : Fin 3) :
    asym3NegAdj i j =
      if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else 0 :=
  by rfl

private lemma asym3_strongTrans_pow_zero : ∀ n : ℕ,
    (strongTrans asym3PosAdj asym3NegAdj ^ n) (Sum.inl 0) (Sum.inr 0) = 0 ∧
    (strongTrans asym3PosAdj asym3NegAdj ^ n) (Sum.inl 0) (Sum.inr 1) = 0 ∧
    (strongTrans asym3PosAdj asym3NegAdj ^ n) (Sum.inl 0) (Sum.inl 2) = 0
  | 0 => by simp
  | n + 1 => by
    obtain ⟨h0, h1, h2⟩ := asym3_strongTrans_pow_zero n
    have hstep (a : Fin 3 ⊕ Fin 3) :
        (strongTrans asym3PosAdj asym3NegAdj ^ (n + 1)) (Sum.inl 0) a =
          ∑ c : Fin 3 ⊕ Fin 3, (strongTrans asym3PosAdj asym3NegAdj ^ n) (Sum.inl 0) c *
            strongTrans asym3PosAdj asym3NegAdj c a := by rw [pow_succ, Matrix.mul_apply]
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [hstep, Fintype.sum_sum_type, Fin.sum_univ_three, h0, h1, h2, posTrans_apply,
        negTrans_apply]

/-- Concrete 3-node asymmetric ($a = 0$) separation: weak signed similarity between `0` and `1`
is `0` (for $0 \le p_w < 1$ and $p_w = 1$), whereas strong signed similarity is strictly positive
for every $0 < p_s < 1$. -/
theorem asym3_separation :
    (∀ i, 0 < nodeDeg asym3PosAdj asym3NegAdj i) ∧
    Matrix.perronRoot (weakLeakyTrans asym3PosAdj asym3NegAdj) < 1 ∧
    (∀ pw : ℝ, 0 ≤ pw → pw < 1 → weakSignedSimilarity asym3PosAdj asym3NegAdj pw 0 1 = 0) ∧
    (weakStationaryOne asym3PosAdj asym3NegAdj 0 (Sum.inl 1) = 0 ∧
      weakStationaryOne asym3PosAdj asym3NegAdj 0 (Sum.inr 1) = 0) ∧
    (∀ ps : ℝ, 0 < ps → ps < 1 → 0 < strongSignedSimilarity asym3PosAdj asym3NegAdj ps 0 1) := by
  have hpos : ∀ i j : Fin 3, 0 ≤ asym3PosAdj i j := fun _ _ ↦ le_rfl
  have hneg : ∀ i j : Fin 3, 0 ≤ asym3NegAdj i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp
  have hk : ∀ i : Fin 3, 0 < nodeDeg asym3PosAdj asym3NegAdj i := fun i ↦ by
    fin_cases i <;>
      simp only [nodeDeg_def, Fin.sum_univ_three, asym3PosAdj_apply, asym3NegAdj_apply] <;>
      norm_num
  have hρ : Matrix.perronRoot (weakLeakyTrans asym3PosAdj asym3NegAdj) < 1 := by
    refine perronRoot_weakLeakyTrans_lt_one_of_reaches_neg hpos hneg hk fun i ↦
      ⟨i, ?_, Relation.ReflTransGen.refl⟩
    fin_cases i <;>
      simp only [Fin.sum_univ_three, negTrans_apply, nodeDeg_def, asym3PosAdj_apply,
        asym3NegAdj_apply] <;> norm_num
  have hbalPos : ∀ i j : Fin 3, asym3PosAdj i j ≠ 0 → i.val = j.val := fun _ _ h ↦ absurd rfl h
  have hbalNeg : ∀ i j : Fin 3, asym3NegAdj i j ≠ 0 → i.val ≠ j.val := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp at h ⊢
  have hno : ∀ u v : Fin 3, u.val = (0 : Fin 3).val → v.val = (1 : Fin 3).val →
      asym3NegAdj u v = 0 := fun u v hu hv ↦ by
    fin_cases u <;> fin_cases v <;> simp at hu hv ⊢
  refine ⟨hk, hρ, fun pw hpw₀ hpw₁ ↦
      (weakSignedSimilarity_eq_zero_of_no_direct_neg hpos hneg hk hpw₀ hpw₁ hbalPos hbalNeg
        (by decide) hno).2.2,
    weakStationaryOne_eq_zero_of_no_direct_neg hρ hbalPos (by decide) hno, fun ps hps₀ hps₁ ↦ ?_⟩
  have hpos_sim : 0 < strongPosSimilarity asym3PosAdj asym3NegAdj ps 0 1 :=
    (strongPosSimilarity_pos_of_two_neg_path hpos hneg hk hps₀ hps₁ ⟨2, by simp, by simp⟩).2
  have hsub := isRowSubstochastic_of_isStochasticMatrix
    (isStochasticMatrix_strongTrans hpos hneg hk)
  have hneg_sim : strongNegSimilarity asym3PosAdj asym3NegAdj ps 0 1 = 0 := by
    rw [strongNegSimilarity_apply, strongRwrStationary_apply,
      inv_one_sub_smul_eq_neumannSeries hsub hps₀.le hps₁, neumannSeries_apply]
    simp [(asym3_strongTrans_pow_zero _).2.1]
  rw [strongSignedSimilarity_apply, hneg_sim, sub_zero]
  exact hpos_sim

end AsymmetricSeparation

section FigureOneWitness

private lemma pow_three_ge_path {S : Type*} [Fintype S] [DecidableEq S] {M : Matrix S S ℝ}
    (hM : ∀ u v, 0 ≤ M u v) (a b c d : S) :
    M a b * M b c * M c d ≤ (M ^ 3) a d := by
  have h2 : M a b * M b c ≤ (M ^ 2) a c := by
    rw [pow_two, Matrix.mul_apply]
    exact Finset.single_le_sum (f := fun x ↦ M a x * M x c)
      (fun x _ ↦ mul_nonneg (hM a x) (hM x c)) (Finset.mem_univ b)
  have h2nn : ∀ y : S, 0 ≤ (M ^ 2) a y := fun y ↦ by
    rw [pow_two, Matrix.mul_apply]
    exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (hM a x) (hM x y)
  have h3 : (M ^ 2) a c * M c d ≤ (M ^ 3) a d := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, Matrix.mul_apply]
    exact Finset.single_le_sum (f := fun y ↦ (M ^ 2) a y * M y d)
      (fun y _ ↦ mul_nonneg (h2nn y) (hM y d)) (Finset.mem_univ c)
  exact (mul_le_mul_of_nonneg_right h2 (hM c d)).trans h3

/-- Underlying 9-node undirected graph of Figure 1 (`signed.pdf`). -/
def fig1Graph : SimpleGraph (Fin 9) where
  Adj i j :=
    let a := min i.val j.val
    let b := max i.val j.val
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 5) ∨
      (a = 3 ∧ b = 5) ∨ (a = 6 ∧ b = 8) ∨ (a = 7 ∧ b = 8) ∨
      (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 6) ∨ (a = 3 ∧ b = 7) ∨ (a = 5 ∧ b = 8)
  symm := ⟨fun _ _ h ↦ by simpa only [min_comm, max_comm] using h⟩
  loopless := ⟨fun i h ↦ by fin_cases i <;> simp at h⟩

/-- Adjacency characterization of `fig1Graph`. -/
@[simp, grind =] lemma fig1Graph_adj (i j : Fin 9) :
    fig1Graph.Adj i j ↔
      let a := min i.val j.val
      let b := max i.val j.val
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 5) ∨
        (a = 3 ∧ b = 5) ∨ (a = 6 ∧ b = 8) ∨ (a = 7 ∧ b = 8) ∨
        (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 6) ∨ (a = 3 ∧ b = 7) ∨ (a = 5 ∧ b = 8) := Iff.rfl

/-- Edge-sign predicate for Figure 1: positive inside clusters `{0,1,2}`, `{3,4,5}`, `{6,7,8}`. -/
def fig1IsPos (i j : Fin 9) : Prop := i.val / 3 = j.val / 3
/-- Definitional formula for `fig1IsPos`. -/
lemma fig1IsPos_def : fig1IsPos = fun i j : Fin 9 ↦ i.val / 3 = j.val / 3 := by rfl
/-- Evaluation of `fig1IsPos`. -/
@[simp, grind =] lemma fig1IsPos_iff (i j : Fin 9) : fig1IsPos i j ↔ i.val / 3 = j.val / 3 :=
  Iff.rfl

/-- Positive adjacency matrix of Figure 1. -/
noncomputable def fig1PosAdj : Matrix (Fin 9) (Fin 9) ℝ := simpleSignedPosAdj fig1Graph fig1IsPos
/-- Definitional formula for `fig1PosAdj`. -/
lemma fig1PosAdj_def : fig1PosAdj = simpleSignedPosAdj fig1Graph fig1IsPos := by rfl
/-- Entrywise evaluation of `fig1PosAdj`. -/
@[simp, grind =] lemma fig1PosAdj_apply (i j : Fin 9) :
    fig1PosAdj i j = simpleSignedPosAdj fig1Graph fig1IsPos i j := by rfl

/-- Negative adjacency matrix of Figure 1. -/
noncomputable def fig1NegAdj : Matrix (Fin 9) (Fin 9) ℝ := simpleSignedNegAdj fig1Graph fig1IsPos
/-- Definitional formula for `fig1NegAdj`. -/
lemma fig1NegAdj_def : fig1NegAdj = simpleSignedNegAdj fig1Graph fig1IsPos := by rfl
/-- Entrywise evaluation of `fig1NegAdj`. -/
@[simp, grind =] lemma fig1NegAdj_apply (i j : Fin 9) :
    fig1NegAdj i j = simpleSignedNegAdj fig1Graph fig1IsPos i j := by rfl

private lemma fig1PosAdj_nonneg (i j : Fin 9) : 0 ≤ fig1PosAdj i j := by
  rw [fig1PosAdj_apply]; exact simpleSignedPosAdj_nonneg _ _ i j

private lemma fig1NegAdj_nonneg (i j : Fin 9) : 0 ≤ fig1NegAdj i j := by
  rw [fig1NegAdj_apply]; exact simpleSignedNegAdj_nonneg _ _ i j

private lemma fig1PosAdj_eq_one {i j : Fin 9} (hadj : fig1Graph.Adj i j)
    (hpos : fig1IsPos i j) : fig1PosAdj i j = 1 := by
  classical
  rw [fig1PosAdj_apply, simpleSignedPosAdj_apply]
  exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hadj, hpos⟩ h

private lemma fig1NegAdj_eq_one {i j : Fin 9} (hadj : fig1Graph.Adj i j)
    (hneg : ¬fig1IsPos i j) : fig1NegAdj i j = 1 := by
  classical
  rw [fig1NegAdj_apply, simpleSignedNegAdj_apply]
  exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hadj, hneg⟩ h

private lemma fig1_nodeDeg_pos_of_adj {i j : Fin 9} (hadj : fig1Graph.Adj i j) :
    0 < nodeDeg fig1PosAdj fig1NegAdj i := by
  rw [nodeDeg_def]
  refine Finset.sum_pos' (s := Finset.univ)
    (fun r _ ↦ add_nonneg (fig1PosAdj_nonneg i r) (fig1NegAdj_nonneg i r))
    ⟨j, Finset.mem_univ j, ?_⟩
  by_cases hp : fig1IsPos i j
  · rw [fig1PosAdj_eq_one hadj hp]; linarith [fig1NegAdj_nonneg i j]
  · rw [fig1NegAdj_eq_one hadj hp]; linarith [fig1PosAdj_nonneg i j]

/-- Figure 1 is weakly balanced with 3 clusters `{0,1,2}`, `{3,4,5}`, `{6,7,8}`. -/
theorem fig1_isWeaklyBalanced : IsWeaklyBalanced fig1Graph fig1IsPos := by
  rw [isWeaklyBalanced_iff]; exact ⟨fun i ↦ i.val / 3, fun _ _ _ ↦ Iff.rfl⟩

/-- Figure 1 is not strongly balanced (6-cycle `1 - 2 - 6 - 8 - 5 - 3 - 1` has 3 negative edges). -/
theorem fig1_not_isStronglyBalanced : ¬IsStronglyBalanced fig1Graph fig1IsPos := by
  rw [isStronglyBalanced_iff]
  rintro ⟨σ, hσ⟩
  have h12 : σ 1 = σ 2 := (hσ (by simp)).mp (by simp)
  have h26 : σ 2 ≠ σ 6 := (hσ (by simp)).not.mp (by simp)
  have h68 : σ 6 = σ 8 := (hσ (by simp)).mp (by simp)
  have h85 : σ 8 ≠ σ 5 := (hσ (by simp)).not.mp (by simp)
  have h53 : σ 5 = σ 3 := (hσ (by simp)).mp (by simp)
  have h31 : σ 3 ≠ σ 1 := (hσ (by simp)).not.mp (by simp)
  cases h1 : σ 1 <;> cases h6 : σ 6 <;> cases h5 : σ 5 <;> simp_all

/-- Every vertex in Figure 1 has strictly positive degree. -/
theorem fig1_nodeDeg_pos (i : Fin 9) : 0 < nodeDeg fig1PosAdj fig1NegAdj i := by
  fin_cases i
  · exact fig1_nodeDeg_pos_of_adj (j := 1) (by simp)
  · exact fig1_nodeDeg_pos_of_adj (j := 0) (by simp)
  · exact fig1_nodeDeg_pos_of_adj (j := 1) (by simp)
  · exact fig1_nodeDeg_pos_of_adj (j := 4) (by simp)
  · exact fig1_nodeDeg_pos_of_adj (j := 3) (by simp)
  · exact fig1_nodeDeg_pos_of_adj (j := 4) (by simp)
  · exact fig1_nodeDeg_pos_of_adj (j := 8) (by simp)
  · exact fig1_nodeDeg_pos_of_adj (j := 8) (by simp)
  · exact fig1_nodeDeg_pos_of_adj (j := 6) (by simp)

private lemma fig1_negTrans_sum_pos {u v : Fin 9} (hadj : fig1Graph.Adj u v)
    (hneg : ¬fig1IsPos u v) : 0 < ∑ r : Fin 9, negTrans fig1PosAdj fig1NegAdj u r := by
  refine Finset.sum_pos' (f := fun r ↦ negTrans fig1PosAdj fig1NegAdj u r)
    (fun r _ ↦ ?_)
    ⟨v, Finset.mem_univ v, ?_⟩
  · rw [negTrans_apply]; exact div_nonneg (fig1NegAdj_nonneg u r) (fig1_nodeDeg_pos u).le
  · rw [negTrans_apply, fig1NegAdj_eq_one hadj hneg]; exact div_pos zero_lt_one (fig1_nodeDeg_pos u)

private lemma fig1_support_adj {u v : Fin 9} (hadj : fig1Graph.Adj u v) :
    (unsignedAdj fig1PosAdj fig1NegAdj).supportDigraph.Adj u v := by
  rw [Matrix.supportDigraph_adj, unsignedAdj_apply]
  by_cases hp : fig1IsPos u v
  · rw [fig1PosAdj_eq_one hadj hp]; linarith [fig1NegAdj_nonneg u v]
  · rw [fig1NegAdj_eq_one hadj hp]; linarith [fig1PosAdj_nonneg u v]

/-- In Figure 1, every vertex reaches a negative edge, so $\rho(T_w) < 1$. -/
theorem fig1_perronRoot_lt_one : Matrix.perronRoot (weakLeakyTrans fig1PosAdj fig1NegAdj) < 1 := by
  refine perronRoot_weakLeakyTrans_lt_one_of_reaches_neg fig1PosAdj_nonneg fig1NegAdj_nonneg
    fig1_nodeDeg_pos fun i ↦ ?_
  fin_cases i
  · exact ⟨1, fig1_negTrans_sum_pos (v := 3) (by simp) (by simp),
      Relation.ReflTransGen.single (fig1_support_adj (by simp))⟩
  · exact ⟨1, fig1_negTrans_sum_pos (v := 3) (by simp) (by simp), Relation.ReflTransGen.refl⟩
  · exact ⟨2, fig1_negTrans_sum_pos (v := 6) (by simp) (by simp), Relation.ReflTransGen.refl⟩
  · exact ⟨3, fig1_negTrans_sum_pos (v := 1) (by simp) (by simp), Relation.ReflTransGen.refl⟩
  · exact ⟨3, fig1_negTrans_sum_pos (v := 1) (by simp) (by simp),
      Relation.ReflTransGen.single (fig1_support_adj (by simp))⟩
  · exact ⟨5, fig1_negTrans_sum_pos (v := 8) (by simp) (by simp), Relation.ReflTransGen.refl⟩
  · exact ⟨6, fig1_negTrans_sum_pos (v := 2) (by simp) (by simp), Relation.ReflTransGen.refl⟩
  · exact ⟨7, fig1_negTrans_sum_pos (v := 3) (by simp) (by simp), Relation.ReflTransGen.refl⟩
  · exact ⟨8, fig1_negTrans_sum_pos (v := 5) (by simp) (by simp), Relation.ReflTransGen.refl⟩

/-- Conflicting length-3 strong walks between black nodes `1` (C0) and `8` (C2) in Figure 1:
blue 2-negative path `1-(−)→3-(+)→5-(−)→8` (`inl 8`) and red 1-negative path
`1-(+)→2-(−)→6-(+)→8` (`inr 8`). -/
theorem fig1_strong_conflicting_walks :
    0 < (strongTrans fig1PosAdj fig1NegAdj ^ 3) (Sum.inl 1) (Sum.inl 8) ∧
      0 < (strongTrans fig1PosAdj fig1NegAdj ^ 3) (Sum.inl 1) (Sum.inr 8) := by
  have hT := isStochasticMatrix_strongTrans fig1PosAdj_nonneg fig1NegAdj_nonneg fig1_nodeDeg_pos
  have h13 : 0 < negTrans fig1PosAdj fig1NegAdj 1 3 := by
    rw [negTrans_apply, fig1NegAdj_eq_one (by simp) (by simp)]
    exact div_pos zero_lt_one (fig1_nodeDeg_pos 1)
  have h35 : 0 < posTrans fig1PosAdj fig1NegAdj 3 5 := by
    rw [posTrans_apply, fig1PosAdj_eq_one (by simp) (by simp)]
    exact div_pos zero_lt_one (fig1_nodeDeg_pos 3)
  have h58 : 0 < negTrans fig1PosAdj fig1NegAdj 5 8 := by
    rw [negTrans_apply, fig1NegAdj_eq_one (by simp) (by simp)]
    exact div_pos zero_lt_one (fig1_nodeDeg_pos 5)
  have h12 : 0 < posTrans fig1PosAdj fig1NegAdj 1 2 := by
    rw [posTrans_apply, fig1PosAdj_eq_one (by simp) (by simp)]
    exact div_pos zero_lt_one (fig1_nodeDeg_pos 1)
  have h26 : 0 < negTrans fig1PosAdj fig1NegAdj 2 6 := by
    rw [negTrans_apply, fig1NegAdj_eq_one (by simp) (by simp)]
    exact div_pos zero_lt_one (fig1_nodeDeg_pos 2)
  have h68 : 0 < posTrans fig1PosAdj fig1NegAdj 6 8 := by
    rw [posTrans_apply, fig1PosAdj_eq_one (by simp) (by simp)]
    exact div_pos zero_lt_one (fig1_nodeDeg_pos 6)
  refine ⟨lt_of_lt_of_le (mul_pos (mul_pos h13 h35) h58)
      (by simpa only [strongTrans_apply_inl_inr, strongTrans_apply_inr_inr,
        strongTrans_apply_inr_inl] using
        pow_three_ge_path hT.1 (Sum.inl 1) (Sum.inr 3) (Sum.inr 5) (Sum.inl 8)),
    lt_of_lt_of_le (mul_pos (mul_pos h12 h26) h68)
      (by simpa only [strongTrans_apply_inl_inl, strongTrans_apply_inl_inr,
        strongTrans_apply_inr_inr] using
        pow_three_ge_path hT.1 (Sum.inl 1) (Sum.inl 2) (Sum.inr 6) (Sum.inr 8))⟩

/-- Weak-walk disambiguation between black nodes `1` (C0) and `8` (C2) in Figure 1 for both
$0 < p_w < 1$ and $p_w = 1$. -/
theorem fig1_weak_disambiguates :
    (∀ pw : ℝ, 0 < pw → pw < 1 →
      weakPosSimilarity fig1PosAdj fig1NegAdj pw 1 8 = 0 ∧
      0 < weakNegSimilarity fig1PosAdj fig1NegAdj pw 1 8 ∧
      weakSignedSimilarity fig1PosAdj fig1NegAdj pw 1 8 < 0) ∧
    (weakStationaryOne fig1PosAdj fig1NegAdj 1 (Sum.inl 8) = 0 ∧
      0 < weakStationaryOne fig1PosAdj fig1NegAdj 1 (Sum.inr 8)) := by
  classical
  have hbalPos : ∀ i j : Fin 9, fig1PosAdj i j ≠ 0 → i.val / 3 = j.val / 3 := fun i j h ↦ by
    rw [fig1PosAdj_apply, simpleSignedPosAdj_apply] at h
    split_ifs at h with hp <;> [exact hp.2; exact absurd rfl h]
  have hbalNeg : ∀ i j : Fin 9, fig1NegAdj i j ≠ 0 → i.val / 3 ≠ j.val / 3 := fun i j h ↦ by
    rw [fig1NegAdj_apply, simpleSignedNegAdj_apply] at h
    split_ifs at h with hn <;> [exact hn.2; exact absurd rfl h]
  have h12 : 0 < posTrans fig1PosAdj fig1NegAdj 1 2 := by
    rw [posTrans_apply, fig1PosAdj_eq_one (by simp) (by simp)]
    exact div_pos zero_lt_one (fig1_nodeDeg_pos 1)
  have h26 : 0 < negTrans fig1PosAdj fig1NegAdj 2 6 := by
    rw [negTrans_apply, fig1NegAdj_eq_one (by simp) (by simp)]
    exact div_pos zero_lt_one (fig1_nodeDeg_pos 2)
  have h68 : 0 < posTrans fig1PosAdj fig1NegAdj 6 8 := by
    rw [posTrans_apply, fig1PosAdj_eq_one (by simp) (by simp)]
    exact div_pos zero_lt_one (fig1_nodeDeg_pos 6)
  have hred_pos : 0 < posTrans fig1PosAdj fig1NegAdj 1 2 * negTrans fig1PosAdj fig1NegAdj 2 6 *
      posTrans fig1PosAdj fig1NegAdj 6 8 := mul_pos (mul_pos h12 h26) h68
  have hT1 := isStochasticMatrix_weakRestartTrans fig1PosAdj_nonneg fig1NegAdj_nonneg
    fig1_nodeDeg_pos 1
  have hsub1 := isRowSubstochastic_of_isStochasticMatrix hT1
  have hTx3 : 0 < (weakRestartTrans fig1PosAdj fig1NegAdj 1 ^ 3) (Sum.inl 1) (Sum.inr 8) :=
    lt_of_lt_of_le hred_pos (by
      simpa only [weakRestartTrans_apply_inl_inl, weakRestartTrans_apply_inl_inr,
        weakRestartTrans_apply_inr_inr] using
        pow_three_ge_path hT1.1 (Sum.inl 1) (Sum.inl 2) (Sum.inr 6) (Sum.inr 8))
  have hTw := isRowSubstochastic_weakLeakyTrans fig1PosAdj_nonneg fig1NegAdj_nonneg
    fig1_nodeDeg_pos
  have hTw3 : 0 < (weakLeakyTrans fig1PosAdj fig1NegAdj ^ 3) (Sum.inl 1) (Sum.inr 8) :=
    lt_of_lt_of_le hred_pos (by
      simpa only [weakLeakyTrans_apply_inl_inl, weakLeakyTrans_apply_inl_inr,
        weakLeakyTrans_apply_inr_inr] using
        pow_three_ge_path hTw.nonneg (Sum.inl 1) (Sum.inl 2) (Sum.inr 6) (Sum.inr 8))
  refine ⟨fun pw hpw₀ hpw₁ ↦ ?_, ?_, ?_⟩
  · have hpos0 : weakPosSimilarity fig1PosAdj fig1NegAdj pw 1 8 = 0 :=
      weakBalanced_weakPosSimilarity_eq_zero_of_ne fig1PosAdj_nonneg fig1NegAdj_nonneg
        fig1_nodeDeg_pos hpw₀.le hpw₁ hbalPos hbalNeg (by decide)
    have hneg_pos : 0 < weakNegSimilarity fig1PosAdj fig1NegAdj pw 1 8 := by
      rw [weakNegSimilarity_apply, weakRwrStationary_apply,
        inv_one_sub_smul_eq_neumannSeries hsub1 hpw₀.le hpw₁, neumannSeries_apply]
      have hterm : 0 < pw ^ 3 *
          (weakRestartTrans fig1PosAdj fig1NegAdj 1 ^ 3) (Sum.inl 1) (Sum.inr 8) :=
        mul_pos (pow_pos hpw₀ 3) hTx3
      exact mul_pos (sub_pos.mpr hpw₁) (lt_of_lt_of_le hterm
        ((summable_neumannSeries_entry hsub1 hpw₀.le hpw₁ (Sum.inl 1) (Sum.inr 8)).le_tsum 3
          fun n _ ↦ mul_nonneg (pow_nonneg hpw₀.le n) ((hsub1.pow n).nonneg _ _)))
    exact ⟨hpos0, hneg_pos, by rw [weakSignedSimilarity_apply, hpos0, zero_sub]; linarith⟩
  · exact (weakBalanced_weakStationaryOne_sign fig1_perronRoot_lt_one hbalPos hbalNeg 1 8).1
      (by decide)
  · rw [weakStationaryOne_apply]
    have hdenom : 0 < (∑ b : Fin 9 ⊕ Fin 9,
        weakFundMatOne fig1PosAdj fig1NegAdj (Sum.inl 1) b)⁻¹ :=
      inv_pos.mpr (lt_of_lt_of_le zero_lt_one (one_le_sum_weakFundMatOne_row fig1PosAdj_nonneg
        fig1NegAdj_nonneg fig1_nodeDeg_pos fig1_perronRoot_lt_one _))
    have hhas := Pi.hasSum.mp (Pi.hasSum.mp
      (hasSum_weakLeakyTrans_pow_weakFundMatOne fig1_perronRoot_lt_one) (Sum.inl 1)) (Sum.inr 8)
    have hQpos : 0 < weakFundMatOne fig1PosAdj fig1NegAdj (Sum.inl 1) (Sum.inr 8) := by
      rw [← hhas.tsum_eq]
      exact lt_of_lt_of_le hTw3 (hhas.summable.le_tsum 3 fun n _ ↦ ((hTw.pow n).nonneg _ _))
    exact mul_pos hdenom hQpos

end FigureOneWitness

end Papers.arxiv_2406_08034
