module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Riccardo Grazzi, Massimiliano Pontil, and Saverio Salzo, "Nonsmooth Implicit Differentiation:
Deterministic and Stochastic Convergence Rates", arXiv:2403.11687 (v1),
https://arxiv.org/abs/2403.11687v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Papers.arxiv_2403_11687.DeterministicRates

/-!
# Deterministic Nonsmooth Bilevel Optimization Rates

Formalizes the deterministic upper-level objective $E(w, \lambda)$ and its conservative derivative
assumptions (`ass:elipgradsel`), the piecewise Lipschitz excess bound for $\D{E}$ (`lm:lipE`), the
bilevel conservative derivatives $\D{f}^{\fix}(\lambda)$ and $\D{f}^{\imp}(\lambda)$, the BITD and
BAID-FP conservative derivative approximations \eqref{eq:aiditdhg}, and their linear convergence
rates (`th:aiditdhgrates`, including the repaired $O(\kappa t e^{-t/\kappa})$ rate for BITD) for
`arXiv:2403.11687v1` (Section 6.1 and Appendix E.1).

## Main declarations

- `Papers.arxiv_2403_11687.AssElipGradsel`: piecewise $L_E$-Lipschitz smooth definable upper-level
  objective assumptions (Assumption `ass:elipgradsel`).
- `Papers.arxiv_2403_11687.AssElipGradsel.lipE_bound_at`,
  `Papers.arxiv_2403_11687.lipE_bound`: global piecewise Lipschitz excess bound for $\D{E}$
  (Lemma `lm:lipE`).
- `Papers.arxiv_2403_11687.bilevelObj`, `Papers.arxiv_2403_11687.bilevelFixDeriv`,
  `Papers.arxiv_2403_11687.bilevelImpDeriv`, `Papers.arxiv_2403_11687.bitdDeriv`,
  `Papers.arxiv_2403_11687.baidfpDeriv`: bilevel objective, exact conservative derivatives, and
  BITD / BAID-FP approximations \eqref{eq:aiditdhg}.
- `Papers.arxiv_2403_11687.baidfp_exact_rate`, `Papers.arxiv_2403_11687.bitd_exact_rate`,
  `Papers.arxiv_2403_11687.baidfp_and_bitd_rates`, `Papers.arxiv_2403_11687.bitd_literal_rate`:
  Theorem `th:aiditdhgrates` (proving both the sharp convergent $O(\kappa t e^{-t/\kappa})$ rate
  from the proof on line 1532 and the literal $O(\kappa t e^{-\kappa/t})$ bound on line 1515).

## Source correspondence

- `main.tex` (`arXiv:2403.11687v1`):
  - Assumption `ass:elipgradsel` (lines 1491–1493, cf. line 660):
    `Papers.arxiv_2403_11687.AssElipGradsel`.
  - Bilevel conservative derivatives and BITD / BAID-FP \eqref{eq:aiditdhg} (lines 660–676):
    `Papers.arxiv_2403_11687.bilevelFixDeriv`, `Papers.arxiv_2403_11687.bilevelImpDeriv`,
    `Papers.arxiv_2403_11687.bitdDeriv`, and `Papers.arxiv_2403_11687.baidfpDeriv`.
  - Lemma `lm:lipE` (lines 1496–1503): `Papers.arxiv_2403_11687.lipE_bound`.
  - Theorem `th:aiditdhgrates` (lines 1507–1537):
    `Papers.arxiv_2403_11687.baidfp_and_bitd_rates` and
    `Papers.arxiv_2403_11687.bitd_literal_rate`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_11687

open Set Filter Metric TopologicalSpace Topology

/-! ### Upper-Level Objective Assumptions (`ass:elipgradsel`) and `lm:lipE` -/

/-- Piecewise $L_E$-Lipschitz smooth definable upper-level objective
$E \colon \mathbb{R}^d \times O_\Lambda \to \mathbb{R}$ (represented in codimension `1`,
Assumption `ass:elipgradsel`). -/
@[ext]
structure AssElipGradsel (D : Real.OMinimalStructure) (d m rE : ℕ)
    (openLambda : Set (Euc m)) where
  /-- Finite family of smooth selection pieces $E_1, \dots, E_{r_E}$. -/
  eSeq : Fin rE → EucSum d m → Euc 1
  /-- Classical Fréchet derivatives $E'_1, \dots, E'_{r_E}$ of the selection pieces. -/
  eDerivSeq : Fin rE → EucSum d m → (EucSum d m →L[ℝ] Euc 1)
  /-- Continuous upper-level objective $E(w, \lambda)$. -/
  eMap : EucSum d m → Euc 1
  /-- Common Lipschitz constant $L_E \ge 0$ of the piece derivatives $E'_i$. -/
  lipE : ℝ
  lipE_nonneg : 0 ≤ lipE
  definable_E : IsDefinableEucSumMap D (snd2 d m ⁻¹' openLambda) eMap
  definable_E_seq : ∀ i : Fin rE, IsDefinableEucSumMap D (snd2 d m ⁻¹' openLambda) (eSeq i)
  isSelection : IsContinuousSelection (snd2 d m ⁻¹' openLambda) eSeq eMap
  hasFDerivAt : ∀ i : Fin rE, ∀ z ∈ snd2 d m ⁻¹' openLambda,
    HasFDerivAt (eSeq i) (eDerivSeq i z) z
  lip_deriv : ∀ i : Fin rE, ∀ z₁ ∈ snd2 d m ⁻¹' openLambda, ∀ z₂ ∈ snd2 d m ⁻¹' openLambda,
    ‖eDerivSeq i z₁ - eDerivSeq i z₂‖ ≤ lipE * ‖z₁ - z₂‖

namespace AssElipGradsel

variable {D : Real.OMinimalStructure} {d m rE : ℕ} {openLambda : Set (Euc m)}
  (E : AssElipGradsel D d m rE openLambda)

/-- Selection conservative derivative $\D{E}(u, \lambda)$. -/
noncomputable def DE (u : Euc d) (l : Euc m) : Set (EucSum d m →L[ℝ] Euc 1) :=
  selectionDeriv E.eSeq E.eDerivSeq E.eMap (pair2 u l)

lemma DE_def (u : Euc d) (l : Euc m) :
    E.DE u l = selectionDeriv E.eSeq E.eDerivSeq E.eMap (pair2 u l) := rfl

/-- First partial conservative derivative $\D{E,1}(u, \lambda)$. -/
noncomputable def DE₁ (u : Euc d) (l : Euc m) : Set (Euc d →L[ℝ] Euc 1) :=
  block₁ '' E.DE u l

/-- Second partial conservative derivative $\D{E,2}(u, \lambda)$. -/
noncomputable def DE₂ (u : Euc d) (l : Euc m) : Set (Euc m →L[ℝ] Euc 1) :=
  block₂ '' E.DE u l

lemma nonempty_DE (u : Euc d) {l : Euc m} (hl : l ∈ openLambda) : (E.DE u l).Nonempty := by
  have hz : pair2 u l ∈ snd2 d m ⁻¹' openLambda := by simpa using hl
  exact nonempty_selectionDeriv E.eDerivSeq E.isSelection hz

lemma isCompact_DE (u : Euc d) (l : Euc m) : IsCompact (E.DE u l) :=
  isCompact_selectionDeriv E.eSeq E.eDerivSeq E.eMap (pair2 u l)

lemma isBounded_DE (u : Euc d) (l : Euc m) : Bornology.IsBounded (E.DE u l) :=
  (E.isCompact_DE u l).isBounded

lemma nonempty_DE₁ (u : Euc d) {l : Euc m} (hl : l ∈ openLambda) : (E.DE₁ u l).Nonempty :=
  (E.nonempty_DE u hl).image block₁

lemma isCompact_DE₁ (u : Euc d) (l : Euc m) : IsCompact (E.DE₁ u l) :=
  (E.isCompact_DE u l).image continuous_block₁

lemma isBounded_DE₁ (u : Euc d) (l : Euc m) : Bornology.IsBounded (E.DE₁ u l) :=
  (E.isCompact_DE₁ u l).isBounded

lemma nonempty_DE₂ (u : Euc d) {l : Euc m} (hl : l ∈ openLambda) : (E.DE₂ u l).Nonempty :=
  (E.nonempty_DE u hl).image block₂

lemma isCompact_DE₂ (u : Euc d) (l : Euc m) : IsCompact (E.DE₂ u l) :=
  (E.isCompact_DE u l).image continuous_block₂

lemma isBounded_DE₂ (u : Euc d) (l : Euc m) : Bornology.IsBounded (E.DE₂ u l) :=
  (E.isCompact_DE₂ u l).isBounded

private lemma continuousOn_eDerivSeq (_hO : IsOpen openLambda) (i : Fin rE) :
    ContinuousOn (E.eDerivSeq i) (snd2 d m ⁻¹' openLambda) :=
  (LipschitzOnWith.of_dist_le_mul (K := ⟨E.lipE, E.lipE_nonneg⟩) fun z₁ hz₁ z₂ hz₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    exact E.lip_deriv i z₁ hz₁ z₂ hz₂).continuousOn

/-- Conservative derivative property for `E` on `snd2 d m ⁻¹' openLambda`. -/
theorem isConservativeDeriv_E (hO : IsOpen openLambda) :
    IsConservativeDeriv (snd2 d m ⁻¹' openLambda) E.eMap
      (selectionDeriv E.eSeq E.eDerivSeq E.eMap) :=
  isConservativeDeriv_selectionDeriv (isOpen_snd2_preimage hO) E.isSelection
    E.hasFDerivAt (E.continuousOn_eDerivSeq hO)

/-- **Lemma `lm:lipE` (at an arbitrary reference point $w^*$)**: For any $w^* \in \mathbb{R}^d$
and $\lambda \in O_\Lambda$, there exists $R_{E,\lambda} > 0$ such that for every
$u \in \mathbb{R}^d$,
$$\gap(\D{E}(u, \lambda), \D{E}(w^*, \lambda)) \le
  \Big(L_E + \frac{M_{E,\lambda}}{R_{E,\lambda}}\Big) \lVert u - w^* \rVert.$$ -/
theorem lipE_bound_at (wStar : Euc d) {l : Euc m} (hl : l ∈ openLambda) :
    let M_El := localJumpConstant E.eSeq E.eDerivSeq E.eMap (pair2 wStar l)
    ∃ R_El > 0, ∀ u : Euc d,
      excess (E.DE u l) (E.DE wStar l) ≤ (E.lipE + M_El / R_El) * ‖u - wStar‖ := by
  dsimp only
  set M_El : ℝ := localJumpConstant E.eSeq E.eDerivSeq E.eMap (pair2 wStar l)
  have hzStar : pair2 wStar l ∈ snd2 d m ⁻¹' openLambda := by simpa using hl
  obtain ⟨R_El, hR_pos, hglolip⟩ := glolip_selectionDeriv E.lipE_nonneg E.isSelection
    E.hasFDerivAt E.lip_deriv hzStar
  refine ⟨R_El, hR_pos, fun u ↦ ?_⟩
  have hzu : pair2 u l ∈ snd2 d m ⁻¹' openLambda := by simpa using hl
  have h1 := hglolip (pair2 u l) hzu
  have hnorm : ‖pair2 wStar l - pair2 u l‖ = ‖u - wStar‖ := by
    rw [pair2_sub, sub_self, norm_pair2_left_zero, norm_sub_rev]
  rw [hnorm] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  split_ifs
  · exact le_add_of_nonneg_right (div_nonneg (localJumpConstant_nonneg _ _ _ _) hR_pos.le)
  · exact le_rfl

/-- Piecewise Lipschitz growth of $\lVert \D{E,1}(u, \lambda) \rVert_{\sup}$ around $w^*$:
if $\gap(\D{E}(u, \lambda), \D{E}(w^*, \lambda)) \le C_{E,\lambda} \lVert u - w^* \rVert$, then
$\lVert \D{E,1}(u, \lambda) \rVert_{\sup} \le
\lVert \D{E,1}(w^*, \lambda) \rVert_{\sup} + C_{E,\lambda} \lVert u - w^* \rVert$. -/
lemma setSupNorm_DE₁_le (wStar : Euc d) {l : Euc m} (hl : l ∈ openLambda) {C_El : ℝ}
    (hC : ∀ u : Euc d, excess (E.DE u l) (E.DE wStar l) ≤ C_El * ‖u - wStar‖)
    (u : Euc d) :
    setSupNorm (E.DE₁ u l) ≤ setSupNorm (E.DE₁ wStar l) + C_El * ‖u - wStar‖ := by
  refine setSupNorm_le (add_nonneg (setSupNorm_nonneg _)
    (by
      rcases eq_or_ne u wStar with rfl | huw
      · simp
      · have hpos : 0 < ‖u - wStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr huw)
        exact le_trans (excess_nonneg _ _) (hC u))) ?_
  rintro _ ⟨A, hA, rfl⟩
  obtain ⟨B, hB, hdist⟩ := exists_dist_eq_infDist_of_isCompact
    (E.nonempty_DE wStar hl) (E.isCompact_DE wStar l) A
  have hB1 : ‖block₁ B‖ ≤ setSupNorm (E.DE₁ wStar l) :=
    norm_le_setSupNorm (E.isBounded_DE₁ wStar l) (mem_image_of_mem block₁ hB)
  have hsub_eq : block₁ A - block₁ B = block₁ (A - B) := by ext x; simp
  have hAB : ‖block₁ A - block₁ B‖ ≤ C_El * ‖u - wStar‖ :=
    calc ‖block₁ A - block₁ B‖
        = ‖block₁ (A - B)‖ := by rw [hsub_eq]
      _ ≤ ‖A - B‖ := norm_block₁_le (A - B)
      _ = dist A B := (dist_eq_norm A B).symm
      _ = Metric.infDist A (E.DE wStar l) := hdist
      _ ≤ excess (E.DE u l) (E.DE wStar l) := infDist_le_excess (E.isBounded_DE u l) hA
      _ ≤ C_El * ‖u - wStar‖ := hC u
  calc ‖block₁ A‖
      = ‖block₁ B + (block₁ A - block₁ B)‖ := by congr 1; abel
    _ ≤ ‖block₁ B‖ + ‖block₁ A - block₁ B‖ := norm_add_le _ _
    _ ≤ setSupNorm (E.DE₁ wStar l) + C_El * ‖u - wStar‖ := add_le_add hB1 hAB

end AssElipGradsel

/-! ### Bilevel Objective, Conservative Derivatives, and Deterministic Rates (`th:aiditdhgrates`) -/

/-- Upper-level bilevel objective $f(\lambda) = E(w(\lambda), \lambda)$ of \eqref{eq:bilevel}. -/
noncomputable def bilevelObj {D : Real.OMinimalStructure} {d m r rE : ℕ}
    (P : AssLipsel D d m r) (E : AssElipGradsel D d m rE P.openLambda) (l : Euc m) : Euc 1 :=
  E.eMap (pair2 (P.fixedPointSol l) l)

/-- Bilevel fixed-point conservative derivative
$\D{f}^{\fix}(\lambda) = \D{E}(w(\lambda), \lambda)
\begin{bmatrix} \D{w}^{\fix}(\lambda) \\ I_m \end{bmatrix}$ of Section 6.1. -/
noncomputable def bilevelFixDeriv {D : Real.OMinimalStructure} {d m r rE : ℕ}
    (P : AssLipsel D d m r) (E : AssElipGradsel D d m rE P.openLambda) (l : Euc m) :
    Set (Euc m →L[ℝ] Euc 1) :=
  affineSetMap (E.DE (P.fixedPointSol l) l) (P.fixConservativeDeriv l)

/-- Bilevel implicit conservative derivative
$\D{f}^{\imp}(\lambda) = \D{E}(w(\lambda), \lambda)
\begin{bmatrix} \D{w}^{\imp}(\lambda) \\ I_m \end{bmatrix}$ of Section 6.1. -/
noncomputable def bilevelImpDeriv {D : Real.OMinimalStructure} {d m r rE : ℕ}
    (P : AssLipsel D d m r) (E : AssElipGradsel D d m rE P.openLambda) (l : Euc m) :
    Set (Euc m →L[ℝ] Euc 1) :=
  affineSetMap (E.DE (P.fixedPointSol l) l) (P.impConservativeDeriv l)

theorem bilevelImpDeriv_subset_fix {D : Real.OMinimalStructure} {d m r rE : ℕ}
    (P : AssLipsel D d m r) (E : AssElipGradsel D d m rE P.openLambda)
    {l : Euc m} (hl : l ∈ P.openLambda) :
    bilevelImpDeriv P E l ⊆ bilevelFixDeriv P E l := by
  rintro Y ⟨M, hM, X, hX, rfl⟩
  exact ⟨M, hM, X, P.impConservativeDeriv_subset_fixConservativeDeriv hl hX, rfl⟩

/-- **Lemma `lm:lipE`**: For every $\lambda \in O_\Lambda$ (in particular $\lambda \in \Lambda$),
there exists $R_{E,\lambda} > 0$ such that for all $u \in \mathbb{R}^d$,
$$\gap(\D{E}(u, \lambda), \D{E}(w(\lambda), \lambda)) \le
  \Big(L_E + \frac{M_{E,\lambda}}{R_{E,\lambda}}\Big) \lVert u - w(\lambda) \rVert.$$ -/
theorem lipE_bound {D : Real.OMinimalStructure} {d m r rE : ℕ}
    (P : AssLipsel D d m r) (E : AssElipGradsel D d m rE P.openLambda)
    {l : Euc m} (hl : l ∈ P.openLambda) :
    let wStar := P.fixedPointSol l
    let M_El := localJumpConstant E.eSeq E.eDerivSeq E.eMap (pair2 wStar l)
    ∃ R_El > 0, ∀ u : Euc d,
      excess (E.DE u l) (E.DE wStar l) ≤ (E.lipE + M_El / R_El) * ‖u - wStar‖ :=
  E.lipE_bound_at (P.fixedPointSol l) hl

/-- Bilevel ITD conservative derivative approximation
$\D{f_t}(\lambda) = \D{E}(w_t(\lambda), \lambda)
\begin{bmatrix} \D{w_t}(\lambda) \\ I_m \end{bmatrix}$ of \eqref{eq:aiditdhg}. -/
noncomputable def bitdDeriv {D : Real.OMinimalStructure} {d m r rE : ℕ}
    (P : AssLipsel D d m r) (E : AssElipGradsel D d m rE P.openLambda)
    (w₀ : Euc d) (l : Euc m) (t : ℕ) : Set (Euc m →L[ℝ] Euc 1) :=
  affineSetMap (E.DE (P.itdIterate w₀ l t) l) (P.itdDeriv w₀ l t)

/-- Bilevel AID-FP conservative derivative approximation
$\D{f_t}^k(\lambda) = \D{E}(w_t(\lambda), \lambda)
\begin{bmatrix} \D{w_t}^k(\lambda) \\ I_m \end{bmatrix}$ of \eqref{eq:aiditdhg}. -/
noncomputable def baidfpDeriv {D : Real.OMinimalStructure} {d m r rE : ℕ}
    (P : AssLipsel D d m r) (E : AssElipGradsel D d m rE P.openLambda)
    (w_t : Euc d) (l : Euc m) (k : ℕ) : Set (Euc m →L[ℝ] Euc 1) :=
  affineSetMap (E.DE w_t l) (P.aidfpDeriv w_t l k)

/-- Exponential contraction bound $q^n \le \exp(-n / \kappa)$ for $q \in [0, 1)$ and
$\kappa = (1 - q)^{-1}$ (Appendix C, line 1101). -/
lemma pow_le_exp_neg_div {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    q ^ n ≤ Real.exp (-(n : ℝ) / (1 - q)⁻¹) := by
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq1
  rw [div_inv_eq_mul]
  rcases eq_or_lt_of_le hq0 with rfl | hq_pos
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [zero_pow hn.ne']
      exact (Real.exp_pos _).le
  · have hlog : Real.log q ≤ q - 1 := Real.log_le_sub_one_of_pos hq_pos
    have hmul : (n : ℝ) * Real.log q ≤ -(n : ℝ) * (1 - q) := by
      calc (n : ℝ) * Real.log q
          ≤ (n : ℝ) * (q - 1) := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg n)
        _ = -(n : ℝ) * (1 - q) := by ring
    calc q ^ n
        = Real.exp (Real.log q) ^ n := by rw [Real.exp_log hq_pos]
      _ = Real.exp ((n : ℝ) * Real.log q) := (Real.exp_nat_mul (Real.log q) n).symm
      _ ≤ Real.exp (-(n : ℝ) * (1 - q)) := Real.exp_le_exp.mpr hmul

/-- Linear-exponential bound $t \, q^{t-1} \le e \, t \, \exp(-t / \kappa)$ for $q \in [0, 1)$,
$\kappa = (1 - q)^{-1}$, and $t \ge 1$. -/
lemma nat_mul_pow_pred_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {t : ℕ} (ht : 1 ≤ t) :
    (t : ℝ) * q ^ (t - 1) ≤ Real.exp 1 * (t : ℝ) * Real.exp (-(t : ℝ) / (1 - q)⁻¹) := by
  have h1 := pow_le_exp_neg_div hq0 hq1 (t - 1)
  have hcast : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := Nat.cast_pred ht
  have hexp_le : -((t - 1 : ℕ) : ℝ) / (1 - q)⁻¹ ≤ -(t : ℝ) / (1 - q)⁻¹ + 1 := by
    rw [hcast, div_inv_eq_mul, div_inv_eq_mul]
    nlinarith
  have h2 : q ^ (t - 1) ≤ Real.exp 1 * Real.exp (-(t : ℝ) / (1 - q)⁻¹) := by
    calc q ^ (t - 1)
        ≤ Real.exp (-((t - 1 : ℕ) : ℝ) / (1 - q)⁻¹) := h1
      _ ≤ Real.exp (-(t : ℝ) / (1 - q)⁻¹ + 1) := Real.exp_le_exp.mpr hexp_le
      _ = Real.exp 1 * Real.exp (-(t : ℝ) / (1 - q)⁻¹) := by
          rw [Real.exp_add, mul_comm]
  calc (t : ℝ) * q ^ (t - 1)
      ≤ (t : ℝ) * (Real.exp 1 * Real.exp (-(t : ℝ) / (1 - q)⁻¹)) :=
          mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg t)
    _ = Real.exp 1 * (t : ℝ) * Real.exp (-(t : ℝ) / (1 - q)⁻¹) := by ring

private lemma bilevel_excess_step {D : Real.OMinimalStructure} {d m r rE : ℕ}
    (P : AssLipsel D d m r) (E : AssElipGradsel D d m rE P.openLambda)
    {l : Euc m} (hl : l ∈ P.openLambda) {C_El : ℝ}
    (hC_El : ∀ u : Euc d,
      excess (E.DE u l) (E.DE (P.fixedPointSol l) l) ≤ C_El * ‖u - P.fixedPointSol l‖)
    {u : Euc d} {X_approx : Set (Euc m →L[ℝ] Euc d)}
    (hX_bd : Bornology.IsBounded X_approx) :
    let wStar := P.fixedPointSol l
    let B_El := setSupNorm (E.DE₁ wStar l)
    let B_l := setSupNorm (P.DPhi₂ wStar l)
    let Δ := ‖u - wStar‖
    excess (affineSetMap (E.DE u l) X_approx) (bilevelFixDeriv P E l) ≤
      (B_El + C_El * Δ) * excess X_approx (P.fixConservativeDeriv l) +
        (B_l / (1 - P.q) + 1) * (C_El * Δ) := by
  dsimp only
  set wStar : Euc d := P.fixedPointSol l
  set B_El : ℝ := setSupNorm (E.DE₁ wStar l)
  set B_l : ℝ := setSupNorm (P.DPhi₂ wStar l)
  set Δ : ℝ := ‖u - wStar‖
  have hDEu_ne : (E.DE u l).Nonempty := E.nonempty_DE u hl
  have hDEu_bd : Bornology.IsBounded (E.DE u l) := E.isBounded_DE u l
  have hDEw_ne : (E.DE wStar l).Nonempty := E.nonempty_DE wStar hl
  have hDEw_bd : Bornology.IsBounded (E.DE wStar l) := E.isBounded_DE wStar l
  have hXfix_ne : (P.fixConservativeDeriv l).Nonempty := P.nonempty_fixConservativeDeriv l
  have hXfix_bd : Bornology.IsBounded (P.fixConservativeDeriv l) :=
    P.isBounded_fixConservativeDeriv l
  have htri : excess (affineSetMap (E.DE u l) X_approx) (bilevelFixDeriv P E l) ≤
      excess (affineSetMap (E.DE u l) X_approx)
        (affineSetMap (E.DE u l) (P.fixConservativeDeriv l)) +
      excess (affineSetMap (E.DE u l) (P.fixConservativeDeriv l))
        (bilevelFixDeriv P E l) :=
    excess_triangle (isBounded_affineSetMap hDEu_bd hX_bd)
      (nonempty_affineSetMap hDEu_ne hXfix_ne) (isBounded_affineSetMap hDEu_bd hXfix_bd)
  have h1 : excess (affineSetMap (E.DE u l) X_approx)
      (affineSetMap (E.DE u l) (P.fixConservativeDeriv l)) ≤
      (B_El + C_El * Δ) * excess X_approx (P.fixConservativeDeriv l) := by
    have hleft := excess_affineSetMap_left_le hDEu_bd hX_bd hXfix_ne
    have hsup : setSupNorm (block₁ '' E.DE u l) ≤ B_El + C_El * Δ :=
      E.setSupNorm_DE₁_le wStar hl hC_El u
    exact hleft.trans (mul_le_mul_of_nonneg_right hsup (excess_nonneg _ _))
  have h2 : excess (affineSetMap (E.DE u l) (P.fixConservativeDeriv l))
      (bilevelFixDeriv P E l) ≤ (B_l / (1 - P.q) + 1) * (C_El * Δ) := by
    have hright := excess_affineSetMap_right_le hDEu_bd hDEw_ne hXfix_bd
    have hK : 1 + setSupNorm (P.fixConservativeDeriv l) ≤ B_l / (1 - P.q) + 1 := by
      linarith [P.setSupNorm_fixConservativeDeriv_le hl]
    calc excess (affineSetMap (E.DE u l) (P.fixConservativeDeriv l))
          (bilevelFixDeriv P E l)
        ≤ (1 + setSupNorm (P.fixConservativeDeriv l)) * excess (E.DE u l) (E.DE wStar l) :=
            hright
      _ ≤ (B_l / (1 - P.q) + 1) * (C_El * Δ) :=
            mul_le_mul hK (hC_El u) (excess_nonneg _ _) (by
              have h1q : 0 < 1 - P.q := sub_pos.mpr P.q_lt_one
              positivity [setSupNorm_nonneg (P.DPhi₂ wStar l)])
  exact htri.trans (add_le_add h1 h2)

private lemma bilevel_const_nonneg {D : Real.OMinimalStructure} {d m r rE : ℕ}
    (P : AssLipsel D d m r) (E : AssElipGradsel D d m rE P.openLambda)
    {l : Euc m} {R_l R_El : ℝ} (hR_pos : 0 < R_l) (hRE_pos : 0 < R_El) :
    0 ≤ setSupNorm (P.DPhi₂ (P.fixedPointSol l) l) ∧
      0 ≤ setSupNorm (E.DE₁ (P.fixedPointSol l) l) ∧
      0 ≤ P.L + localJumpConstant P.phiSeq P.phiDerivSeq P.phi
        (pair2 (P.fixedPointSol l) l) / R_l ∧
      0 ≤ E.lipE + localJumpConstant E.eSeq E.eDerivSeq E.eMap
        (pair2 (P.fixedPointSol l) l) / R_El :=
  ⟨setSupNorm_nonneg _, setSupNorm_nonneg _,
    add_nonneg P.L_nonneg (div_nonneg (localJumpConstant_nonneg _ _ _ _) hR_pos.le),
    add_nonneg E.lipE_nonneg (div_nonneg (localJumpConstant_nonneg _ _ _ _) hRE_pos.le)⟩

/-- Exact deterministic BAID-FP convergence bound (lines 1525–1536) for any sequence
$(w_t)_{t \in \mathbb{N}}$ and all $t, k \in \mathbb{N}$. -/
theorem baidfp_exact_rate {D : Real.OMinimalStructure} {d m r rE : ℕ}
    (P : AssLipsel D d m r) (E : AssElipGradsel D d m rE P.openLambda)
    {l : Euc m} (hl : l ∈ P.openLambda)
    {R_l : ℝ} (hR_pos : 0 < R_l)
    (hglolip : ∀ u : Euc d,
      excess (P.DPhi u l) (P.DPhi (P.fixedPointSol l) l) ≤
        (if ‖u - P.fixedPointSol l‖ ≤ R_l then P.L
          else P.L + localJumpConstant P.phiSeq P.phiDerivSeq P.phi
            (pair2 (P.fixedPointSol l) l) / R_l) *
          ‖u - P.fixedPointSol l‖)
    {R_El : ℝ} (hRE_pos : 0 < R_El)
    (hglolipE : ∀ u : Euc d,
      excess (E.DE u l) (E.DE (P.fixedPointSol l) l) ≤
        (E.lipE + localJumpConstant E.eSeq E.eDerivSeq E.eMap
          (pair2 (P.fixedPointSol l) l) / R_El) *
          ‖u - P.fixedPointSol l‖)
    (wSeq : ℕ → Euc d) (t k : ℕ) :
    let wStar := P.fixedPointSol l
    let B_l := setSupNorm (P.DPhi₂ wStar l)
    let B_El := setSupNorm (E.DE₁ wStar l)
    let M_l := localJumpConstant P.phiSeq P.phiDerivSeq P.phi (pair2 wStar l)
    let M_El := localJumpConstant E.eSeq E.eDerivSeq E.eMap (pair2 wStar l)
    let C_l := P.L + M_l / R_l
    let C_El := E.lipE + M_El / R_El
    let κ := (1 - P.q)⁻¹
    let Δ_t := ‖wSeq t - wStar‖
    excess (baidfpDeriv P E (wSeq t) l k) (bilevelFixDeriv P E l) ≤
      (B_El + C_El * Δ_t) *
        (B_l * κ * Real.exp (-(k : ℝ) / κ) + (B_l + 1) * C_l * κ ^ 2 * Δ_t) +
        (B_l * κ + 1) * C_El * Δ_t := by
  dsimp only
  set wStar : Euc d := P.fixedPointSol l
  set B_l : ℝ := setSupNorm (P.DPhi₂ wStar l)
  set B_El : ℝ := setSupNorm (E.DE₁ wStar l)
  set M_l : ℝ := localJumpConstant P.phiSeq P.phiDerivSeq P.phi (pair2 wStar l)
  set M_El : ℝ := localJumpConstant E.eSeq E.eDerivSeq E.eMap (pair2 wStar l)
  set C_l : ℝ := P.L + M_l / R_l
  set C_El : ℝ := E.lipE + M_El / R_El
  set κ : ℝ := (1 - P.q)⁻¹
  set Δ_t : ℝ := ‖wSeq t - wStar‖
  have h1q_pos : 0 < 1 - P.q := sub_pos.mpr P.q_lt_one
  have hκ_pos : 0 < κ := inv_pos.mpr h1q_pos
  have hstep := bilevel_excess_step P E hl hglolipE
    (u := wSeq t) (P.isBounded_aidfpDeriv (wSeq t) l k)
  have haid := P.aidfp_rate_of_glolip hl hR_pos hglolip wSeq t k
  have hexp : P.q ^ k ≤ Real.exp (-(k : ℝ) / κ) := pow_le_exp_neg_div P.q_nonneg P.q_lt_one k
  have h1qk : (1 - P.q ^ k) / (1 - P.q) ≤ κ := by
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left hκ_pos.le (sub_le_self 1 (pow_nonneg P.q_nonneg k))
  have hCδ : P.L + (M_l / R_l) * (if R_l < Δ_t then 1 else 0) ≤ C_l := by
    dsimp only [C_l]
    have hM0 : 0 ≤ M_l := localJumpConstant_nonneg _ _ _ _
    have hite : (if R_l < Δ_t then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
    nlinarith [div_nonneg hM0 hR_pos.le]
  obtain ⟨hBl0, hBEl0, hC0, hCE0⟩ := bilevel_const_nonneg P E hR_pos hRE_pos
  have haid' : excess (P.aidfpDeriv (wSeq t) l k) (P.fixConservativeDeriv l) ≤
      B_l * κ * Real.exp (-(k : ℝ) / κ) + (B_l + 1) * C_l * κ ^ 2 * Δ_t := by
    have ht1 : (B_l / (1 - P.q)) * P.q ^ k ≤ B_l * κ * Real.exp (-(k : ℝ) / κ) := by
      rw [← div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hexp (div_nonneg hBl0 h1q_pos.le)
    have ht2 : ((B_l + 1) / (1 - P.q)) *
        (P.L + (M_l / R_l) * (if R_l < Δ_t then 1 else 0)) *
        ((1 - P.q ^ k) / (1 - P.q)) * Δ_t ≤ (B_l + 1) * C_l * κ ^ 2 * Δ_t := by
      have h01 : 0 ≤ (1 - P.q ^ k) / (1 - P.q) :=
        div_nonneg (sub_nonneg.mpr (pow_le_one₀ P.q_nonneg P.q_lt_one.le)) h1q_pos.le
      have hite0 : (0 : ℝ) ≤ if R_l < Δ_t then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      have hCδ0 : 0 ≤ P.L + (M_l / R_l) * (if R_l < Δ_t then (1 : ℝ) else 0) :=
        add_nonneg P.L_nonneg
          (mul_nonneg (div_nonneg (localJumpConstant_nonneg _ _ _ _) hR_pos.le) hite0)
      calc ((B_l + 1) / (1 - P.q)) *
              (P.L + (M_l / R_l) * (if R_l < Δ_t then 1 else 0)) *
              ((1 - P.q ^ k) / (1 - P.q)) * Δ_t
          ≤ ((B_l + 1) * κ) * C_l * κ * Δ_t := by
              rw [← div_eq_mul_inv]
              have hleft_le : (B_l + 1) / (1 - P.q) *
                  (P.L + M_l / R_l * (if R_l < Δ_t then (1 : ℝ) else 0)) ≤
                  (B_l + 1) / (1 - P.q) * C_l :=
                mul_le_mul_of_nonneg_left hCδ (div_nonneg (by linarith) h1q_pos.le)
              have hleft_nonneg : 0 ≤ (B_l + 1) / (1 - P.q) * C_l :=
                mul_nonneg (div_nonneg (by linarith) h1q_pos.le) hC0
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul hleft_le h1qk h01 hleft_nonneg) (norm_nonneg _)
        _ = (B_l + 1) * C_l * κ ^ 2 * Δ_t := by ring
    exact haid.trans (add_le_add ht1 ht2)
  have hBE0 : 0 ≤ B_El + C_El * Δ_t :=
    add_nonneg hBEl0 (mul_nonneg hCE0 (norm_nonneg _))
  refine hstep.trans ?_
  calc (B_El + C_El * Δ_t) * excess (P.aidfpDeriv (wSeq t) l k) (P.fixConservativeDeriv l) +
          (B_l / (1 - P.q) + 1) * (C_El * Δ_t)
      ≤ (B_El + C_El * Δ_t) *
          (B_l * κ * Real.exp (-(k : ℝ) / κ) + (B_l + 1) * C_l * κ ^ 2 * Δ_t) +
          (B_l * κ + 1) * C_El * Δ_t := by
          refine add_le_add (mul_le_mul_of_nonneg_left haid' hBE0) ?_
          rw [div_eq_mul_inv, mul_assoc]
    _ = (B_El + C_El * Δ_t) *
          (B_l * κ * Real.exp (-(k : ℝ) / κ) + (B_l + 1) * C_l * κ ^ 2 * Δ_t) +
          (B_l * κ + 1) * C_El * Δ_t := rfl

/-- Exact deterministic BITD convergence bound (lines 1525–1535) for $w_t(\lambda) =
\Phi(w_{t-1}(\lambda), \lambda)$ and all $t \ge 1$. -/
theorem bitd_exact_rate {D : Real.OMinimalStructure} {d m r rE : ℕ}
    (P : AssLipsel D d m r) (E : AssElipGradsel D d m rE P.openLambda)
    {l : Euc m} (hl : l ∈ P.openLambda)
    {R_l : ℝ} (hR_pos : 0 < R_l)
    (hglolip : ∀ u : Euc d,
      excess (P.DPhi u l) (P.DPhi (P.fixedPointSol l) l) ≤
        (if ‖u - P.fixedPointSol l‖ ≤ R_l then P.L
          else P.L + localJumpConstant P.phiSeq P.phiDerivSeq P.phi
            (pair2 (P.fixedPointSol l) l) / R_l) *
          ‖u - P.fixedPointSol l‖)
    {R_El : ℝ} (hRE_pos : 0 < R_El)
    (hglolipE : ∀ u : Euc d,
      excess (E.DE u l) (E.DE (P.fixedPointSol l) l) ≤
        (E.lipE + localJumpConstant E.eSeq E.eDerivSeq E.eMap
          (pair2 (P.fixedPointSol l) l) / R_El) *
          ‖u - P.fixedPointSol l‖)
    (w₀ : Euc d) {t : ℕ} (ht : 1 ≤ t) :
    let wStar := P.fixedPointSol l
    let B_l := setSupNorm (P.DPhi₂ wStar l)
    let B_El := setSupNorm (E.DE₁ wStar l)
    let M_l := localJumpConstant P.phiSeq P.phiDerivSeq P.phi (pair2 wStar l)
    let M_El := localJumpConstant E.eSeq E.eDerivSeq E.eMap (pair2 wStar l)
    let C_l := P.L + M_l / R_l
    let C_El := E.lipE + M_El / R_El
    let κ := (1 - P.q)⁻¹
    let Δ₀ := ‖w₀ - wStar‖
    excess (bitdDeriv P E w₀ l t) (bilevelFixDeriv P E l) ≤
      ((B_El + C_El * Δ₀) * (B_l + (B_l + 1) * C_l * Δ₀ * Real.exp 1) +
        (B_l + 1) * C_El * Δ₀) * (κ * (t : ℝ) * Real.exp (-(t : ℝ) / κ)) := by
  dsimp only
  set wStar : Euc d := P.fixedPointSol l
  set κ : ℝ := (1 - P.q)⁻¹
  set Δ₀ : ℝ := ‖w₀ - wStar‖
  set B_l : ℝ := setSupNorm (P.DPhi₂ wStar l)
  set B_El : ℝ := setSupNorm (E.DE₁ wStar l)
  set M_l : ℝ := localJumpConstant P.phiSeq P.phiDerivSeq P.phi (pair2 wStar l)
  set C_l : ℝ := P.L + M_l / R_l
  set C_El : ℝ := E.lipE + localJumpConstant E.eSeq E.eDerivSeq E.eMap (pair2 wStar l) / R_El
  set Δ_t : ℝ := ‖P.itdIterate w₀ l t - wStar‖
  have h1q_pos : 0 < 1 - P.q := sub_pos.mpr P.q_lt_one
  have hκ_pos : 0 < κ := inv_pos.mpr h1q_pos
  have hκ_ge_one : 1 ≤ κ := one_le_inv₀ h1q_pos |>.mpr (sub_le_self 1 P.q_nonneg)
  have ht_pos : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
  obtain ⟨hBl0, hBEl0, hC0, hCE0⟩ := bilevel_const_nonneg P E hR_pos hRE_pos
  have hΔ_pow_all : ∀ s : ℕ, ‖P.itdIterate w₀ l s - wStar‖ ≤ P.q ^ s * Δ₀ := by
    intro s
    induction s with
    | zero => simp [Δ₀]
    | succ i ih =>
      have hc := (P.contractingWith_slice hl).2.dist_le_mul (P.itdIterate w₀ l i) wStar
      rw [dist_eq_norm, dist_eq_norm, P.fixedPointSol_eq hl] at hc
      calc ‖P.itdIterate w₀ l (i + 1) - wStar‖
          ≤ P.q * ‖P.itdIterate w₀ l i - wStar‖ := hc
        _ ≤ P.q * (P.q ^ i * Δ₀) := mul_le_mul_of_nonneg_left ih P.q_nonneg
        _ = P.q ^ (i + 1) * Δ₀ := by rw [pow_succ']; ring
  have hΔ_pow : Δ_t ≤ P.q ^ t * Δ₀ := hΔ_pow_all t
  have hexp_t : P.q ^ t ≤ Real.exp (-(t : ℝ) / κ) := pow_le_exp_neg_div P.q_nonneg P.q_lt_one t
  have hΔ_exp : Δ_t ≤ Δ₀ * Real.exp (-(t : ℝ) / κ) :=
    hΔ_pow.trans ((mul_le_mul_of_nonneg_right hexp_t (norm_nonneg _)).trans_eq (mul_comm _ _))
  have hΔ_le_Δ₀ : Δ_t ≤ Δ₀ :=
    hΔ_pow.trans (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ P.q_nonneg P.q_lt_one.le))
  have hstep := bilevel_excess_step P E hl hglolipE
    (u := P.itdIterate w₀ l t) (P.isBounded_itdDeriv w₀ l t)
  have hitd := P.itd_rate_of_glolip hl hR_pos hglolip w₀ t
  set δBar : ℝ := (t : ℝ)⁻¹ * ∑ i ∈ Finset.range t,
    if R_l < ‖P.itdIterate w₀ l i - wStar‖ then (1 : ℝ) else 0
  have hδBar_le : δBar ≤ 1 := by
    have hsum : ∑ i ∈ Finset.range t,
        (if R_l < ‖P.itdIterate w₀ l i - wStar‖ then (1 : ℝ) else 0) ≤ (t : ℝ) := by
      calc ∑ i ∈ Finset.range t,
              (if R_l < ‖P.itdIterate w₀ l i - wStar‖ then (1 : ℝ) else 0)
          ≤ ∑ _i ∈ Finset.range t, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
              split_ifs <;> norm_num
        _ = (t : ℝ) := by simp
    dsimp only [δBar]
    rw [inv_mul_eq_div]
    exact (div_le_one (by linarith)).mpr hsum
  have hitd' : excess (P.itdDeriv w₀ l t) (P.fixConservativeDeriv l) ≤
      (B_l + (B_l + 1) * C_l * Δ₀ * Real.exp 1) *
        (κ * (t : ℝ) * Real.exp (-(t : ℝ) / κ)) := by
    have h1 : (B_l / (1 - P.q)) * P.q ^ t ≤
        B_l * (κ * (t : ℝ) * Real.exp (-(t : ℝ) / κ)) := by
      calc (B_l / (1 - P.q)) * P.q ^ t
          = B_l * (κ * 1 * P.q ^ t) := by rw [div_eq_mul_inv]; ring
        _ ≤ B_l * (κ * (t : ℝ) * Real.exp (-(t : ℝ) / κ)) := by
            refine mul_le_mul_of_nonneg_left ?_ hBl0
            rw [mul_assoc, mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul ht_pos hexp_t (pow_nonneg P.q_nonneg _) (by positivity))
              hκ_pos.le
    have h2 : ((B_l + 1) / (1 - P.q)) * (P.L + (M_l / R_l) * δBar) * Δ₀ * (t : ℝ) *
        P.q ^ (t - 1) ≤
        ((B_l + 1) * C_l * Δ₀ * Real.exp 1) *
          (κ * (t : ℝ) * Real.exp (-(t : ℝ) / κ)) := by
      have hδBar0 : 0 ≤ δBar := by
        dsimp only [δBar]
        refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg t))
          (Finset.sum_nonneg
            (f := fun i ↦ if R_l < ‖P.itdIterate w₀ l i - wStar‖ then (1 : ℝ) else 0)
            fun i _ ↦ by split_ifs <;> norm_num)
      have hCδ : P.L + (M_l / R_l) * δBar ≤ C_l := by
        dsimp only [C_l]
        have hMR0 : 0 ≤ M_l / R_l := div_nonneg (localJumpConstant_nonneg _ _ _ _) hR_pos.le
        exact add_le_add le_rfl (mul_le_of_le_one_right hMR0 hδBar_le)
      have hCδ0 : 0 ≤ P.L + (M_l / R_l) * δBar :=
        add_nonneg P.L_nonneg
          (mul_nonneg (div_nonneg (localJumpConstant_nonneg _ _ _ _) hR_pos.le) hδBar0)
      have htq := nat_mul_pow_pred_le P.q_nonneg P.q_lt_one ht
      calc ((B_l + 1) / (1 - P.q)) * (P.L + (M_l / R_l) * δBar) * Δ₀ * (t : ℝ) *
              P.q ^ (t - 1)
          = ((B_l + 1) * κ * (P.L + (M_l / R_l) * δBar) * Δ₀) *
              ((t : ℝ) * P.q ^ (t - 1)) := by
              rw [div_eq_mul_inv]; ring
        _ ≤ ((B_l + 1) * κ * C_l * Δ₀) *
              (Real.exp 1 * (t : ℝ) * Real.exp (-(t : ℝ) / κ)) := by
              refine mul_le_mul ?_ htq (mul_nonneg (Nat.cast_nonneg t) (pow_nonneg P.q_nonneg _))
                (by positivity)
              have hpre : 0 ≤ (B_l + 1) * κ := by positivity
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hCδ hpre) (norm_nonneg _)
        _ = ((B_l + 1) * C_l * Δ₀ * Real.exp 1) *
              (κ * (t : ℝ) * Real.exp (-(t : ℝ) / κ)) := by ring
    calc excess (P.itdDeriv w₀ l t) (P.fixConservativeDeriv l)
        ≤ (B_l / (1 - P.q)) * P.q ^ t +
            ((B_l + 1) / (1 - P.q)) * (P.L + (M_l / R_l) * δBar) * Δ₀ * (t : ℝ) *
              P.q ^ (t - 1) := hitd
      _ ≤ B_l * (κ * (t : ℝ) * Real.exp (-(t : ℝ) / κ)) +
            ((B_l + 1) * C_l * Δ₀ * Real.exp 1) *
              (κ * (t : ℝ) * Real.exp (-(t : ℝ) / κ)) := add_le_add h1 h2
      _ = (B_l + (B_l + 1) * C_l * Δ₀ * Real.exp 1) *
            (κ * (t : ℝ) * Real.exp (-(t : ℝ) / κ)) := by ring
  have hsecond : (B_l / (1 - P.q) + 1) * (C_El * Δ_t) ≤
      (B_l + 1) * C_El * Δ₀ * (κ * (t : ℝ) * Real.exp (-(t : ℝ) / κ)) := by
    calc (B_l / (1 - P.q) + 1) * (C_El * Δ_t)
        = (B_l * κ + 1 * 1) * (C_El * Δ_t) := by rw [div_eq_mul_inv]; ring
      _ ≤ (B_l * κ + 1 * κ) * (C_El * (Δ₀ * Real.exp (-(t : ℝ) / κ))) := by
          gcongr
      _ = (B_l + 1) * C_El * Δ₀ * (κ * 1 * Real.exp (-(t : ℝ) / κ)) := by ring
      _ ≤ (B_l + 1) * C_El * Δ₀ * (κ * (t : ℝ) * Real.exp (-(t : ℝ) / κ)) := by
          gcongr
  refine hstep.trans ?_
  calc (B_El + C_El * Δ_t) * excess (P.itdDeriv w₀ l t) (P.fixConservativeDeriv l) +
          (B_l / (1 - P.q) + 1) * (C_El * Δ_t)
      ≤ (B_El + C_El * Δ₀) *
          ((B_l + (B_l + 1) * C_l * Δ₀ * Real.exp 1) *
            (κ * (t : ℝ) * Real.exp (-(t : ℝ) / κ))) +
          (B_l + 1) * C_El * Δ₀ * (κ * (t : ℝ) * Real.exp (-(t : ℝ) / κ)) := by
          refine add_le_add ?_ hsecond
          exact mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_left hΔ_le_Δ₀ hCE0))
            hitd' (excess_nonneg _ _) (by positivity)
    _ = ((B_El + C_El * Δ₀) * (B_l + (B_l + 1) * C_l * Δ₀ * Real.exp 1) +
          (B_l + 1) * C_El * Δ₀) * (κ * (t : ℝ) * Real.exp (-(t : ℝ) / κ)) := by ring

/-- **Theorem `th:aiditdhgrates` (Nonsmooth BAID-FP and BITD Rates)**: Under Assumptions
`ass:lipsel` and `ass:elipgradsel`, for every $\lambda \in \Lambda$ (and in fact
$\lambda \in O_\Lambda$) and initial point $w_0 \in \mathbb{R}^d$, letting
$\kappa = (1 - q)^{-1}$ and $w_t(\lambda) = \Phi(w_{t-1}(\lambda), \lambda)$ with
$\Delta_t = \lVert w_t(\lambda) - w(\lambda) \rVert$:
1. (**BAID-FP**) There exists $M_{\mathrm{BAID}} \ge 0$ (independent of $t, k \in \mathbb{N}$)
   such that for all $t, k \in \mathbb{N}$,
   $$\gap(\D{f_t}^k(\lambda), \D{f}^{\fix}(\lambda)) \le
     M_{\mathrm{BAID}} \big(\kappa e^{-k/\kappa} + \kappa^2 \Delta_t\big).$$
   More generally, for any sequence $(w_t)_{t \in \mathbb{N}}$ with
   $\lVert w_t - w(\lambda) \rVert \le D_0$, the same bound holds for all $t, k \in \mathbb{N}$
   (with $M_{\mathrm{BAID}}$ depending on $D_0$).
2. (**BITD**) There exists $M_{\mathrm{BITD}} \ge 0$ (independent of $t$) such that
   for all $t \ge 1$,
   $$\gap(\D{f_t}(\lambda), \D{f}^{\fix}(\lambda)) \le
     M_{\mathrm{BITD}} \big(\kappa t e^{-t/\kappa}\big)$$
   (the sharp convergent bound proved at `main.tex:1532`; see `bitd_literal_rate` for the
   weaker literal display $O(\kappa t e^{-\kappa/t})$ written at `main.tex:1515`). -/
theorem baidfp_and_bitd_rates {D : Real.OMinimalStructure} {d m r rE : ℕ}
    (P : AssLipsel D d m r) (E : AssElipGradsel D d m rE P.openLambda)
    {l : Euc m} (hl : l ∈ P.openLambda) (w₀ : Euc d) :
    let wStar := P.fixedPointSol l
    let κ := (1 - P.q)⁻¹
    (∃ M₁ ≥ 0, ∀ t k : ℕ,
      let Δ_t := ‖P.itdIterate w₀ l t - wStar‖
      excess (baidfpDeriv P E (P.itdIterate w₀ l t) l k) (bilevelFixDeriv P E l) ≤
        M₁ * (κ * Real.exp (-(k : ℝ) / κ) + κ ^ 2 * Δ_t)) ∧
    (∀ (wSeq : ℕ → Euc d) (D₀ : ℝ), (∀ t : ℕ, ‖wSeq t - wStar‖ ≤ D₀) →
      ∃ M₁ ≥ 0, ∀ t k : ℕ,
        let Δ_t := ‖wSeq t - wStar‖
        excess (baidfpDeriv P E (wSeq t) l k) (bilevelFixDeriv P E l) ≤
          M₁ * (κ * Real.exp (-(k : ℝ) / κ) + κ ^ 2 * Δ_t)) ∧
    (∃ M₂ ≥ 0, ∀ t ≥ 1,
      excess (bitdDeriv P E w₀ l t) (bilevelFixDeriv P E l) ≤
        M₂ * (κ * (t : ℝ) * Real.exp (-(t : ℝ) / κ))) := by
  dsimp only
  set wStar : Euc d := P.fixedPointSol l
  set κ : ℝ := (1 - P.q)⁻¹
  have h1q_pos : 0 < 1 - P.q := sub_pos.mpr P.q_lt_one
  have hκ_pos : 0 < κ := inv_pos.mpr h1q_pos
  have hκ_ge_one : 1 ≤ κ := one_le_inv₀ h1q_pos |>.mpr (sub_le_self 1 P.q_nonneg)
  have hκ_le_sq : κ ≤ κ ^ 2 := by nlinarith
  obtain ⟨R_l, hR_pos, hglolip⟩ := P.glolip_fixedPoint hl
  obtain ⟨R_El, hRE_pos, hglolipE⟩ := E.lipE_bound_at wStar hl
  set B_l : ℝ := setSupNorm (P.DPhi₂ wStar l)
  set B_El : ℝ := setSupNorm (E.DE₁ wStar l)
  set C_l : ℝ := P.L + localJumpConstant P.phiSeq P.phiDerivSeq P.phi (pair2 wStar l) / R_l
  set C_El : ℝ := E.lipE + localJumpConstant E.eSeq E.eDerivSeq E.eMap (pair2 wStar l) / R_El
  obtain ⟨hBl0, hBEl0, hC0, hCE0⟩ := bilevel_const_nonneg P E hR_pos hRE_pos
  have hgen : ∀ (wSeq : ℕ → Euc d) (D₀ : ℝ), (∀ t : ℕ, ‖wSeq t - wStar‖ ≤ D₀) →
      ∃ M₁ ≥ 0, ∀ t k : ℕ,
        let Δ_t := ‖wSeq t - wStar‖
        excess (baidfpDeriv P E (wSeq t) l k) (bilevelFixDeriv P E l) ≤
          M₁ * (κ * Real.exp (-(k : ℝ) / κ) + κ ^ 2 * Δ_t) := by
    intro wSeq D₀ hD₀
    have hD₀0 : 0 ≤ D₀ := (norm_nonneg (wSeq 0 - wStar)).trans (hD₀ 0)
    set A_k : ℝ := (B_El + C_El * D₀) * B_l
    set A_Δ : ℝ := (B_El + C_El * D₀) * (B_l + 1) * C_l + (B_l + 1) * C_El
    have hAk0 : 0 ≤ A_k := by positivity
    have hAΔ0 : 0 ≤ A_Δ := by positivity
    refine ⟨max A_k A_Δ, le_max_of_le_left hAk0, fun t k ↦ ?_⟩
    dsimp only
    set Δ_t : ℝ := ‖wSeq t - wStar‖
    have hexact := baidfp_exact_rate P E hl hR_pos hglolip hRE_pos hglolipE wSeq t k
    have hΔ_le : Δ_t ≤ D₀ := hD₀ t
    have h1 : (B_El + C_El * Δ_t) * (B_l * κ * Real.exp (-(k : ℝ) / κ)) ≤
        A_k * (κ * Real.exp (-(k : ℝ) / κ)) := by
      have h3 : (B_El + C_El * Δ_t) * (B_l * κ * Real.exp (-(k : ℝ) / κ)) =
          ((B_El + C_El * Δ_t) * B_l) * (κ * Real.exp (-(k : ℝ) / κ)) := by ring
      rw [h3]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by gcongr) hBl0)
        (mul_nonneg hκ_pos.le (Real.exp_pos _).le)
    have h2 : (B_El + C_El * Δ_t) * ((B_l + 1) * C_l * κ ^ 2 * Δ_t) +
        (B_l * κ + 1) * C_El * Δ_t ≤ A_Δ * (κ ^ 2 * Δ_t) := by
      have hleft : (B_El + C_El * Δ_t) * ((B_l + 1) * C_l * κ ^ 2 * Δ_t) ≤
          ((B_El + C_El * D₀) * (B_l + 1) * C_l) * (κ ^ 2 * Δ_t) := by
        have h3 : (B_El + C_El * Δ_t) * ((B_l + 1) * C_l * κ ^ 2 * Δ_t) =
            ((B_El + C_El * Δ_t) * (B_l + 1) * C_l) * (κ ^ 2 * Δ_t) := by ring
        rw [h3]
        exact mul_le_mul_of_nonneg_right (by gcongr) (mul_nonneg (sq_nonneg κ) (norm_nonneg _))
      have hright : (B_l * κ + 1) * C_El * Δ_t ≤ ((B_l + 1) * C_El) * (κ ^ 2 * Δ_t) := by
        have h3 : B_l * κ + 1 ≤ (B_l + 1) * κ ^ 2 := by
          calc B_l * κ + 1
              = B_l * κ + 1 * 1 := by ring
            _ ≤ B_l * κ ^ 2 + 1 * κ ^ 2 := by gcongr; nlinarith
            _ = (B_l + 1) * κ ^ 2 := by ring
        calc (B_l * κ + 1) * C_El * Δ_t
            = (B_l * κ + 1) * (C_El * Δ_t) := by ring
          _ ≤ ((B_l + 1) * κ ^ 2) * (C_El * Δ_t) :=
              mul_le_mul_of_nonneg_right h3 (mul_nonneg hCE0 (norm_nonneg _))
          _ = ((B_l + 1) * C_El) * (κ ^ 2 * Δ_t) := by ring
      calc (B_El + C_El * Δ_t) * ((B_l + 1) * C_l * κ ^ 2 * Δ_t) +
              (B_l * κ + 1) * C_El * Δ_t
          ≤ ((B_El + C_El * D₀) * (B_l + 1) * C_l) * (κ ^ 2 * Δ_t) +
              ((B_l + 1) * C_El) * (κ ^ 2 * Δ_t) := add_le_add hleft hright
        _ = A_Δ * (κ ^ 2 * Δ_t) := by dsimp only [A_Δ]; ring
    have hsplit : (B_El + C_El * Δ_t) *
          (B_l * κ * Real.exp (-(k : ℝ) / κ) + (B_l + 1) * C_l * κ ^ 2 * Δ_t) +
          (B_l * κ + 1) * C_El * Δ_t =
        (B_El + C_El * Δ_t) * (B_l * κ * Real.exp (-(k : ℝ) / κ)) +
          ((B_El + C_El * Δ_t) * ((B_l + 1) * C_l * κ ^ 2 * Δ_t) +
            (B_l * κ + 1) * C_El * Δ_t) := by ring
    dsimp only at hexact
    rw [hsplit] at hexact
    calc excess (baidfpDeriv P E (wSeq t) l k) (bilevelFixDeriv P E l)
        ≤ A_k * (κ * Real.exp (-(k : ℝ) / κ)) + A_Δ * (κ ^ 2 * Δ_t) :=
            hexact.trans (add_le_add h1 h2)
      _ ≤ max A_k A_Δ * (κ * Real.exp (-(k : ℝ) / κ)) +
            max A_k A_Δ * (κ ^ 2 * Δ_t) :=
            add_le_add
              (mul_le_mul_of_nonneg_right (le_max_left _ _)
                (mul_nonneg hκ_pos.le (Real.exp_pos _).le))
              (mul_le_mul_of_nonneg_right (le_max_right _ _)
                (mul_nonneg (sq_nonneg κ) (norm_nonneg _)))
      _ = max A_k A_Δ * (κ * Real.exp (-(k : ℝ) / κ) + κ ^ 2 * Δ_t) := by ring
  have hitd_le : ∀ t : ℕ, ‖P.itdIterate w₀ l t - wStar‖ ≤ ‖w₀ - wStar‖ := by
    intro t
    induction t with
    | zero => simp
    | succ i ih =>
      have hc := (P.contractingWith_slice hl).2.dist_le_mul (P.itdIterate w₀ l i) wStar
      rw [dist_eq_norm, dist_eq_norm, P.fixedPointSol_eq hl] at hc
      exact (hc.trans (mul_le_of_le_one_left (norm_nonneg _) P.q_lt_one.le)).trans ih
  refine ⟨hgen (P.itdIterate w₀ l) ‖w₀ - wStar‖ hitd_le, hgen, ?_⟩
  set Δ₀ : ℝ := ‖w₀ - wStar‖
  set M₂ : ℝ := (B_El + C_El * Δ₀) * (B_l + (B_l + 1) * C_l * Δ₀ * Real.exp 1) +
    (B_l + 1) * C_El * Δ₀
  have hM₂0 : 0 ≤ M₂ := by positivity
  refine ⟨M₂, hM₂0, fun t ht ↦ ?_⟩
  exact bitd_exact_rate P E hl hR_pos hglolip hRE_pos hglolipE w₀ ht

/-- Corollary of `baidfp_and_bitd_rates`: the sharp convergent $O(\kappa t e^{-t/\kappa})$ bound
from `main.tex:1532` also implies the literal $O(\kappa t e^{-\kappa/t})$ display written in the
statement of Theorem `th:aiditdhgrates` (`main.tex:1515`) for all $t \ge 1$. -/
theorem bitd_literal_rate {D : Real.OMinimalStructure} {d m r rE : ℕ}
    (P : AssLipsel D d m r) (E : AssElipGradsel D d m rE P.openLambda)
    {l : Euc m} (hl : l ∈ P.openLambda) (w₀ : Euc d) :
    let κ := (1 - P.q)⁻¹
    ∃ M₂ ≥ 0, ∀ t ≥ 1,
      excess (bitdDeriv P E w₀ l t) (bilevelFixDeriv P E l) ≤
        M₂ * (κ * (t : ℝ) * Real.exp (-κ / (t : ℝ))) := by
  dsimp only
  set κ : ℝ := (1 - P.q)⁻¹
  have hκ_pos : 0 < κ := inv_pos.mpr (sub_pos.mpr P.q_lt_one)
  obtain ⟨M₂, hM₂0, hbitd⟩ := (baidfp_and_bitd_rates P E hl w₀).2.2
  refine ⟨M₂ * Real.exp κ, by positivity, fun t ht ↦ (hbitd t ht).trans ?_⟩
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hexp : Real.exp (-(t : ℝ) / κ) ≤ Real.exp κ * Real.exp (-κ / (t : ℝ)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hdiv : κ / (t : ℝ) ≤ κ := div_le_self hκ_pos.le ht1
    have hneg : -(t : ℝ) / κ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hκ_pos.le
    simp only [neg_div] at *; linarith
  calc M₂ * (κ * (t : ℝ) * Real.exp (-(t : ℝ) / κ))
      ≤ M₂ * (κ * (t : ℝ) * (Real.exp κ * Real.exp (-κ / (t : ℝ)))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hexp (by positivity)) hM₂0
    _ = (M₂ * Real.exp κ) * (κ * (t : ℝ) * Real.exp (-κ / (t : ℝ))) := by ring

end Papers.arxiv_2403_11687
