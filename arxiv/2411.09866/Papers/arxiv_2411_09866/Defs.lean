module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lanwei Zhang, Jamie Evans, Jingge Zhu,
   "Power Allocation for Compute-and-Forward over Fading Channels", arXiv:2411.09866 (v1),
   https://arxiv.org/abs/2411.09866v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Compute-and-Forward Computation Rates and Fading Power Allocation Problems

Formalizes Section II and the problem formulations and discrete active-set setup of
Section III of Lanwei Zhang, Jamie Evans, and Jingge Zhu, *Power Allocation for
Compute-and-Forward over Fading Channels* (`arXiv:2411.09866v1`).

## Main declarations

- `Papers.arxiv_2411_09866.Vec`: canonical $L$-user Euclidean vector carrier
  `EuclideanSpace ℝ (Fin L)`.
- `Papers.arxiv_2411_09866.hadamardProd`, `Papers.arxiv_2411_09866.sqrtVec`,
  `Papers.arxiv_2411_09866.onesVec`, `Papers.arxiv_2411_09866.IsNonnegVec`: Hadamard product
  $\mathbf{x} \circ \mathbf{y}$, elementwise square root $\sqrt{\mathbf{p}}$, all-ones vector
  $\mathbf{1}_L$, and componentwise non-negativity.
- `Papers.arxiv_2411_09866.AreCollinear`, `Papers.arxiv_2411_09866.misalignment`: collinearity
  $\mathbf{h} = c \mathbf{a}$ and Cauchy–Schwarz misalignment
  $\epsilon(\mathbf{h}, \mathbf{a}) =
  \|\mathbf{h}\|^2 \|\mathbf{a}\|^2 - (\mathbf{h}^T \mathbf{a})^2$,
  with `misalignment_nonneg` and `misalignment_eq_zero_iff`.
- `Papers.arxiv_2411_09866.userCompRate`: unequal-rate compute-and-forward computation rate
  $R_{\mathrm{comp}}^{(l)}(\mathbf{h}, \mathbf{a}, \mathbf{p}, \boldsymbol{\beta})$ (Equation (1)).
- `Papers.arxiv_2411_09866.compRate`, `Papers.arxiv_2411_09866.rawRate`: equal-rate
  compute-and-forward computation rate $R_{\mathrm{comp}}(\mathbf{h}, \mathbf{a}, \mathbf{p})$
  (Equation (2)) and unclipped rate $R_m(\mathbf{p}_m)$, with
  consistency theorem `userCompRate_onesVec_eq_compRate`, Equation (26)
  ratio form `rawRate_eq_half_logb_div`, and `compRate_eq_posPart_rawRate`.
- `Papers.arxiv_2411_09866.fadingCompRate`, `Papers.arxiv_2411_09866.IsFeasibleFadingPolicy`:
  fading-channel average computation rate $R_{\mathrm{comp}}^{\mathrm{fading}}$ (Definition 1,
  Equation (3)) and feasible
  power allocation policies (Equation (4)).
- `Papers.arxiv_2411_09866.DiscreteFadingModel`, `Papers.arxiv_2411_09866.IsFeasibleDP1`,
  `Papers.arxiv_2411_09866.dp1Obj`, `Papers.arxiv_2411_09866.IsOptimalDP1`,
  `Papers.arxiv_2411_09866.activeSet`, `Papers.arxiv_2411_09866.IsOptimalActiveSet`,
  `Papers.arxiv_2411_09866.IsFeasibleDP2`, `Papers.arxiv_2411_09866.dp2Obj`,
  `Papers.arxiv_2411_09866.IsOptimalDP2`: discrete $M$-state optimization problems $DP1$
  (Equation (5)) and $DP2$ (Equation (6)), active sets (Definitions 2 and 3), and Remark 2
  user-swap non-uniqueness (`remark2_nonunique_optimal_activeSet`).

## Source correspondence

- Equation (1) `\label{eq_rate_expression_apar_l}` (`T_W_Com_v2.tex:157-160`): `userCompRate`.
- Equation (2) `\label{eq_rate_expression_apsr}` (`T_W_Com_v2.tex:164-166`): `compRate`,
  `userCompRate_onesVec_eq_compRate`.
- Definition 1 `\label{def_average_rate}`, Equation (3) `\label{eq_rate_expression_apsr_pa}`
  (`T_W_Com_v2.tex:170-175`): `fadingCompRate`.
- Equation (4) `\label{problem_general_apsr}` (`T_W_Com_v2.tex:178-184`):
  `IsFeasibleFadingPolicy`, `IsOptimalFadingPolicy`.
- Equation (5) `\label{primal_problem_discrete_apsr}` (`T_W_Com_v2.tex:203-210`): `rawRate`,
  `IsFeasibleDP1`, `dp1Obj`, `IsOptimalDP1`, `compRate_eq_posPart_rawRate`.
- Definition 2 (`T_W_Com_v2.tex:216-217`) and Definition 3 (`T_W_Com_v2.tex:219-221`):
  `activeSet`, `IsOptimalActiveSet`.
- Remark 2 (`T_W_Com_v2.tex:223-231`): `remark2Model`, `swapUsersPolicy`,
  `remark2_nonunique_optimal_activeSet`.
- Equation (6) `\label{convex_problem_discrete_apsr}` (`T_W_Com_v2.tex:256-265`): `IsFeasibleDP2`,
  `dp2Obj`, `IsOptimalDP2`.
- Equation (26) `\label{eq_R_asm}` (`T_W_Com_v2.tex:437-439`): `rawRate_eq_half_logb_div`.

## Formalization notes

None in this module (see `Papers.arxiv_2411_09866.DiscreteActiveSet` and `README.md` for Lemma 1).
-/

@[expose] public section

namespace Papers.arxiv_2411_09866

open MeasureTheory Real
open scoped InnerProductSpace BigOperators

/-- Canonical $L$-dimensional Euclidean vector space $\mathbb{R}^L$ equipped with the $\ell_2$
norm and inner product (`T_W_Com_v2.tex:153-160, 214`). -/
abbrev Vec (L : ℕ) : Type := EuclideanSpace ℝ (Fin L)

section VectorOperations

variable {L : ℕ}

/-- Positive part $x^+ = \max(0, x)$ of a real number (`T_W_Com_v2.tex:160`). -/
def posPart (x : ℝ) : ℝ := max 0 x

theorem posPart_def (x : ℝ) : posPart x = max 0 x := rfl

@[simp]
theorem posPart_nonneg (x : ℝ) : 0 ≤ posPart x := le_max_left 0 x

@[simp]
theorem posPart_eq_self_iff {x : ℝ} : posPart x = x ↔ 0 ≤ x := max_eq_right_iff

@[simp]
theorem posPart_eq_zero_iff {x : ℝ} : posPart x = 0 ↔ x ≤ 0 := max_eq_left_iff

theorem posPart_pos_iff {x : ℝ} : 0 < posPart x ↔ 0 < x := by
  simp [posPart]

theorem self_le_posPart (x : ℝ) : x ≤ posPart x := le_max_right 0 x

theorem posPart_mono : Monotone posPart := fun _ _ h ↦ max_le_max_left 0 h

/-- Positive part of base-$2$ logarithm $\log_2^+(x) = \max(0, \log_2 x)$ (`T_W_Com_v2.tex:160`). -/
noncomputable def log2Pos (x : ℝ) : ℝ := posPart (Real.logb 2 x)

theorem log2Pos_def (x : ℝ) : log2Pos x = posPart (Real.logb 2 x) := rfl

@[simp]
theorem log2Pos_nonneg (x : ℝ) : 0 ≤ log2Pos x := posPart_nonneg _

theorem half_log2Pos_eq_posPart_half_logb (x : ℝ) :
    (1 / 2 : ℝ) * log2Pos x = posPart ((1 / 2 : ℝ) * Real.logb 2 x) := by
  unfold log2Pos posPart
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hmul := mul_max_of_nonneg 0 (Real.logb 2 x) hhalf
  simpa using hmul

/-- Hadamard (entrywise) product $\mathbf{x} \circ \mathbf{y}$ on $\mathbb{R}^L$
(`T_W_Com_v2.tex:158-160`). -/
def hadamardProd (x y : Vec L) : Vec L :=
  WithLp.toLp 2 (fun l ↦ x.ofLp l * y.ofLp l)

@[simp]
theorem hadamardProd_apply (x y : Vec L) (l : Fin L) :
    (hadamardProd x y).ofLp l = x.ofLp l * y.ofLp l := rfl

theorem hadamardProd_comm (x y : Vec L) : hadamardProd x y = hadamardProd y x := by
  ext l
  simp [mul_comm]

@[simp]
theorem zero_hadamardProd (y : Vec L) : hadamardProd 0 y = 0 := by
  ext l
  simp

@[simp]
theorem hadamardProd_zero (x : Vec L) : hadamardProd x 0 = 0 := by
  ext l
  simp

/-- Elementwise square root $\sqrt{\mathbf{p}} = (\sqrt{P_1}, \ldots, \sqrt{P_L})^T$
(`T_W_Com_v2.tex:160`). -/
noncomputable def sqrtVec (p : Vec L) : Vec L :=
  WithLp.toLp 2 (fun l ↦ √(p.ofLp l))

@[simp]
theorem sqrtVec_apply (p : Vec L) (l : Fin L) :
    (sqrtVec p).ofLp l = √(p.ofLp l) := rfl

@[simp]
theorem sqrtVec_zero : sqrtVec (0 : Vec L) = 0 := by
  ext l
  simp

/-- The all-ones vector $\mathbf{1}_L \in \mathbb{R}^L$ (`T_W_Com_v2.tex:274`). -/
def onesVec (L : ℕ) : Vec L :=
  WithLp.toLp 2 (fun _ ↦ (1 : ℝ))

@[simp]
theorem onesVec_apply (l : Fin L) : (onesVec L).ofLp l = 1 := rfl

@[simp]
theorem hadamardProd_onesVec (x : Vec L) : hadamardProd x (onesVec L) = x := by
  ext l
  simp

@[simp]
theorem onesVec_hadamardProd (x : Vec L) : hadamardProd (onesVec L) x = x := by
  ext l
  simp

/-- Componentwise non-negativity $P_l \ge 0$ for all $l \in \{1, \ldots, L\}$
(`T_W_Com_v2.tex:182, 207`). -/
def IsNonnegVec (p : Vec L) : Prop :=
  ∀ l : Fin L, 0 ≤ p.ofLp l

@[simp]
theorem isNonnegVec_iff (p : Vec L) : IsNonnegVec p ↔ ∀ l : Fin L, 0 ≤ p.ofLp l := Iff.rfl

theorem isNonnegVec_zero : IsNonnegVec (0 : Vec L) := fun _ ↦ le_rfl

theorem isNonnegVec_smul_onesVec {P : ℝ} (hP : 0 ≤ P) :
    IsNonnegVec (P • onesVec L) := by
  intro l
  simp [hP]

theorem sqrtVec_smul_of_nonneg {α : ℝ} (hα : 0 ≤ α) (p : Vec L) :
    sqrtVec (α • p) = √α • sqrtVec p := by
  ext l
  simp [Real.sqrt_mul hα]

theorem sqrtVec_smul_onesVec {P : ℝ} :
    sqrtVec (P • onesVec L) = √P • onesVec L := by
  ext l
  simp

theorem hadamardProd_smul_left (c : ℝ) (x y : Vec L) :
    hadamardProd (c • x) y = c • hadamardProd x y := by
  ext l
  simp [mul_assoc]

theorem norm_sq_eq_sum (x : Vec L) :
    ‖x‖ ^ 2 = ∑ l : Fin L, (x.ofLp l) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp

theorem inner_eq_sum (x y : Vec L) :
    ⟪x, y⟫_ℝ = ∑ l : Fin L, x.ofLp l * y.ofLp l := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  exact mul_comm _ _

theorem norm_sq_hadamardProd_sqrtVec (p h : Vec L) (hp : IsNonnegVec p) :
    ‖hadamardProd (sqrtVec p) h‖ ^ 2 = ∑ l : Fin L, p.ofLp l * (h.ofLp l) ^ 2 := by
  rw [norm_sq_eq_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [hadamardProd_apply, sqrtVec_apply, mul_pow, Real.sq_sqrt (hp l)]

/-- Any nonzero integer decoding vector $\mathbf{a} \in \mathbb{Z}^L \setminus \{\mathbf{0}\}$
satisfies $\|\mathbf{a}\|^2 \ge 1$ (`T_W_Com_v2.tex:156, 385`). -/
theorem one_le_norm_sq_of_int_ne_zero {aInt : Fin L → ℤ} (ha : aInt ≠ 0) :
    1 ≤ ‖(WithLp.toLp 2 (fun l ↦ (aInt l : ℝ)) : Vec L)‖ ^ 2 := by
  have hex : ∃ l₀ : Fin L, aInt l₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact ha (funext hall)
  obtain ⟨l₀, hl₀⟩ := hex
  have h1 : (1 : ℤ) ≤ (aInt l₀) ^ 2 := by
    have hpos : 0 < (aInt l₀) ^ 2 := sq_pos_of_ne_zero hl₀
    omega
  have h1r : (1 : ℝ) ≤ ((aInt l₀ : ℝ)) ^ 2 := by exact_mod_cast h1
  rw [norm_sq_eq_sum]
  have hle := Finset.single_le_sum (f := fun l : Fin L ↦ ((aInt l : ℝ)) ^ 2)
    (fun l _ ↦ sq_nonneg _) (Finset.mem_univ l₀)
  exact le_trans h1r hle

/-- Two vectors $\mathbf{h}, \mathbf{a} \in \mathbb{R}^L$ are collinear in the sense of
`T_W_Com_v2.tex:293` if $\mathbf{h} = c \mathbf{a}$ for some $c \in \mathbb{R}$. -/
def AreCollinear (h a : Vec L) : Prop :=
  ∃ c : ℝ, h = c • a

@[simp]
theorem areCollinear_iff (h a : Vec L) :
    AreCollinear h a ↔ ∃ c : ℝ, h = c • a := Iff.rfl

theorem zero_areCollinear (a : Vec L) : AreCollinear 0 a :=
  ⟨0, by simp⟩

/-- Cauchy–Schwarz misalignment $\epsilon(\mathbf{h}, \mathbf{a}) =
\|\mathbf{h}\|^2 \|\mathbf{a}\|^2 - (\mathbf{h}^T \mathbf{a})^2$
(`T_W_Com_v2.tex:274, 311, 763`). -/
noncomputable def misalignment (h a : Vec L) : ℝ :=
  ‖h‖ ^ 2 * ‖a‖ ^ 2 - ⟪h, a⟫_ℝ ^ 2

theorem misalignment_def (h a : Vec L) :
    misalignment h a = ‖h‖ ^ 2 * ‖a‖ ^ 2 - ⟪h, a⟫_ℝ ^ 2 := rfl

@[simp]
theorem misalignment_zero_left (a : Vec L) : misalignment 0 a = 0 := by
  simp [misalignment]

@[simp]
theorem misalignment_zero_right (h : Vec L) : misalignment h 0 = 0 := by
  simp [misalignment]

theorem misalignment_smul_left (c : ℝ) (h a : Vec L) :
    misalignment (c • h) a = c ^ 2 * misalignment h a := by
  unfold misalignment
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left]
  ring

/-- Exact projection decomposition
$\|\mathbf{a}\|^2 \|\mathbf{h} - (\langle \mathbf{h}, \mathbf{a}\rangle / \|\mathbf{a}\|^2)
\mathbf{a}\|^2 = \|\mathbf{h}\|^2 \|\mathbf{a}\|^2 - \langle \mathbf{h}, \mathbf{a}\rangle^2$
for $\mathbf{a} \ne 0$. -/
theorem norm_sq_mul_norm_sub_proj_sq (h a : Vec L) (ha : a ≠ 0) :
    ‖a‖ ^ 2 * ‖h - (⟪h, a⟫_ℝ / ‖a‖ ^ 2) • a‖ ^ 2 = misalignment h a := by
  have ha_norm : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  unfold misalignment
  field_simp [ha_norm]
  ring

/-- Cauchy–Schwarz non-negativity $\|\mathbf{h}\|^2 \|\mathbf{a}\|^2 - (\mathbf{h}^T \mathbf{a})^2
\ge 0$ (`T_W_Com_v2.tex:320, 580`). -/
theorem misalignment_nonneg (h a : Vec L) : 0 ≤ misalignment h a := by
  by_cases ha : a = 0
  · subst ha
    simp
  · rw [← norm_sq_mul_norm_sub_proj_sq h a ha]
    positivity

/-- For $\mathbf{a} \ne 0$, the misalignment vanishes if and only if $\mathbf{h}$ and $\mathbf{a}$
are collinear (`T_W_Com_v2.tex:338, 580`). -/
theorem misalignment_eq_zero_iff (h : Vec L) {a : Vec L} (ha : a ≠ 0) :
    misalignment h a = 0 ↔ AreCollinear h a := by
  have ha_sq : 0 < ‖a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha)
  rw [← norm_sq_mul_norm_sub_proj_sq h a ha, mul_eq_zero]
  simp only [ne_of_gt ha_sq, false_or, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]
  constructor
  · intro h_eq
    exact ⟨⟪h, a⟫_ℝ / ‖a‖ ^ 2, h_eq⟩
  · rintro ⟨c, rfl⟩
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq,
      mul_div_cancel_right₀ c (ne_of_gt ha_sq)]

/-- For $\mathbf{a} \ne 0$, the misalignment is strictly positive if and only if $\mathbf{h}$ and
$\mathbf{a}$ are not collinear. -/
theorem misalignment_pos_iff (h : Vec L) {a : Vec L} (ha : a ≠ 0) :
    0 < misalignment h a ↔ ¬AreCollinear h a := by
  rw [← misalignment_eq_zero_iff h ha]
  have h_nonneg := misalignment_nonneg h a
  exact ⟨fun hpos hzero ↦ ne_of_gt hpos hzero,
    fun hne ↦ lt_of_le_of_ne h_nonneg (Ne.symm hne)⟩

end VectorOperations

section RateExpressions

variable {L : ℕ}

/-- Effective channel vector $\mathbf{u}(\mathbf{h}, \mathbf{p}) =
\sqrt{\mathbf{p}} \circ \mathbf{h}$ (`T_W_Com_v2.tex:158, 165`). -/
noncomputable def effChan (h p : Vec L) : Vec L :=
  hadamardProd (sqrtVec p) h

@[simp]
theorem effChan_zero_right (h : Vec L) : effChan h 0 = 0 := by
  simp [effChan]

@[simp]
theorem effChan_zero_left (p : Vec L) : effChan 0 p = 0 := by
  simp [effChan]

theorem effChan_smul_onesVec (h : Vec L) (P : ℝ) :
    effChan h (P • onesVec L) = √P • h := by
  unfold effChan
  rw [sqrtVec_smul_onesVec, hadamardProd_smul_left, onesVec_hadamardProd]

theorem effChan_smul_right {α : ℝ} (hα : 0 ≤ α) (h p : Vec L) :
    effChan h (α • p) = √α • effChan h p := by
  unfold effChan
  rw [sqrtVec_smul_of_nonneg hα, hadamardProd_smul_left]

/-- Unequal-rate compute-and-forward computation rate for user $l$
(Equation (1), `T_W_Com_v2.tex:157-160`):
$$R_{\mathrm{comp}}^{(l)}(\mathbf{h}, \mathbf{a}, \mathbf{p}, \boldsymbol{\beta}) =
\frac{1}{2}\log_2^+\!\left(\beta_l^2 \left(\|\tilde{\mathbf{a}}\|^2 -
\frac{((\sqrt{\mathbf{p}} \circ \mathbf{h})^T \tilde{\mathbf{a}})^2}
{1 + \|\sqrt{\mathbf{p}} \circ \mathbf{h}\|^2}\right)^{-1}\right), \quad
\tilde{\mathbf{a}} = \mathbf{a} \circ \boldsymbol{\beta}.$$ -/
noncomputable def userCompRate (l : Fin L) (h a p β : Vec L) : ℝ :=
  (1 / 2 : ℝ) * log2Pos ((β.ofLp l) ^ 2 *
    (‖hadamardProd a β‖ ^ 2 -
      ⟪effChan h p, hadamardProd a β⟫_ℝ ^ 2 / (1 + ‖effChan h p‖ ^ 2))⁻¹)

/-- Equal-rate ($\beta_l = 1$) compute-and-forward computation rate
(Equation (2), `T_W_Com_v2.tex:164-166`):
$$R_{\mathrm{comp}}(\mathbf{h}, \mathbf{a}, \mathbf{p}) =
\frac{1}{2}\log_2^+\!\left(\left(\|\mathbf{a}\|^2 -
\frac{((\sqrt{\mathbf{p}} \circ \mathbf{h})^T \mathbf{a})^2}
{1 + \|\sqrt{\mathbf{p}} \circ \mathbf{h}\|^2}\right)^{-1}\right).$$ -/
noncomputable def compRate (h a p : Vec L) : ℝ :=
  (1 / 2 : ℝ) * log2Pos
    ((‖a‖ ^ 2 - ⟪effChan h p, a⟫_ℝ ^ 2 / (1 + ‖effChan h p‖ ^ 2))⁻¹)

/-- Unclipped computation rate $R_m(\mathbf{p}_m)$ at channel state $\mathbf{h}_m$
(`T_W_Com_v2.tex:210`):
$$R_m(\mathbf{p}_m) = \frac{1}{2}\log_2\!\left(\left(\|\mathbf{a}\|^2 -
\frac{((\sqrt{\mathbf{p}_m} \circ \mathbf{h}_m)^T \mathbf{a})^2}
{1 + \|\sqrt{\mathbf{p}_m} \circ \mathbf{h}_m\|^2}\right)^{-1}\right).$$ -/
noncomputable def rawRate (h a p : Vec L) : ℝ :=
  (1 / 2 : ℝ) * Real.logb 2
    ((‖a‖ ^ 2 - ⟪effChan h p, a⟫_ℝ ^ 2 / (1 + ‖effChan h p‖ ^ 2))⁻¹)

/-- When $\boldsymbol{\beta} = \mathbf{1}_L$, every user $l$ has computation rate
$R_{\mathrm{comp}}^{(l)}(\mathbf{h}, \mathbf{a}, \mathbf{p}, \mathbf{1}_L) =
R_{\mathrm{comp}}(\mathbf{h}, \mathbf{a}, \mathbf{p})$ (`T_W_Com_v2.tex:163-166`). -/
@[simp]
theorem userCompRate_onesVec_eq_compRate (l : Fin L) (h a p : Vec L) :
    userCompRate l h a p (onesVec L) = compRate h a p := by
  simp [userCompRate, compRate]

theorem compRate_nonneg (h a p : Vec L) : 0 ≤ compRate h a p := by
  unfold compRate
  exact mul_nonneg (by norm_num) (log2Pos_nonneg _)

/-- Exact algebraic equivalence between the inverse-penalty expression in `T_W_Com_v2.tex:165, 210`
and the ratio expression in Equation (26) (`\label{eq_R_asm}`, `T_W_Com_v2.tex:438`). -/
theorem inv_ratePenalty_eq_div (h a p : Vec L) :
    (‖a‖ ^ 2 - ⟪effChan h p, a⟫_ℝ ^ 2 / (1 + ‖effChan h p‖ ^ 2))⁻¹ =
      (1 + ‖effChan h p‖ ^ 2) / (‖a‖ ^ 2 + misalignment (effChan h p) a) := by
  have hu_pos : 1 + ‖effChan h p‖ ^ 2 ≠ 0 := by positivity
  have hsub : ‖a‖ ^ 2 - ⟪effChan h p, a⟫_ℝ ^ 2 / (1 + ‖effChan h p‖ ^ 2) =
      (‖a‖ ^ 2 + misalignment (effChan h p) a) / (1 + ‖effChan h p‖ ^ 2) := by
    unfold misalignment
    rw [sub_div' hu_pos]
    congr 1
    ring
  rw [hsub, inv_div]

/-- For $\mathbf{a} \ne 0$, the denominator $\|\mathbf{a}\|^2 + \epsilon(\sqrt{\mathbf{p}} \circ
\mathbf{h}, \mathbf{a})$ is strictly positive. -/
theorem rateDenom_pos (h : Vec L) {a : Vec L} (ha : a ≠ 0) (p : Vec L) :
    0 < ‖a‖ ^ 2 + misalignment (effChan h p) a := by
  have ha_pos : 0 < ‖a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha)
  have h_mis : 0 ≤ misalignment (effChan h p) a := misalignment_nonneg _ _
  linarith

/-- For $\mathbf{a} \ne 0$, the argument of $\log_2$ in $R_m(\mathbf{p}_m)$ is strictly positive,
so $\log_2$ is never evaluated at non-positive totalized defaults. -/
theorem rateArg_pos (h : Vec L) {a : Vec L} (ha : a ≠ 0) (p : Vec L) :
    0 < (‖a‖ ^ 2 - ⟪effChan h p, a⟫_ℝ ^ 2 / (1 + ‖effChan h p‖ ^ 2))⁻¹ := by
  rw [inv_ratePenalty_eq_div]
  have hnum : 0 < 1 + ‖effChan h p‖ ^ 2 := by positivity
  have hden : 0 < ‖a‖ ^ 2 + misalignment (effChan h p) a := rateDenom_pos h ha p
  exact div_pos hnum hden

/-- Equation (26) (`\label{eq_R_asm}`, `T_W_Com_v2.tex:437-439`):
$$R_m(\mathbf{p}_m) = \frac{1}{2}\log_2 \frac{1 + \|\sqrt{\mathbf{p}_m} \circ \mathbf{h}_m\|^2}
{\|\mathbf{a}\|^2 + \left(\|\sqrt{\mathbf{p}_m} \circ \mathbf{h}_m\|^2 \|\mathbf{a}\|^2 -
((\sqrt{\mathbf{p}_m} \circ \mathbf{h}_m)^T \mathbf{a})^2\right)}.$$ -/
theorem rawRate_eq_half_logb_div (h a p : Vec L) :
    rawRate h a p =
      (1 / 2 : ℝ) * Real.logb 2
        ((1 + ‖effChan h p‖ ^ 2) / (‖a‖ ^ 2 + misalignment (effChan h p) a)) := by
  unfold rawRate
  rw [inv_ratePenalty_eq_div]

/-- Identity $R_{\mathrm{comp}}(\mathbf{h}_m, \mathbf{a}, \mathbf{p}_m) = R_m^+(\mathbf{p}_m)$
(`T_W_Com_v2.tex:210`). -/
@[simp]
theorem compRate_eq_posPart_rawRate (h a p : Vec L) :
    compRate h a p = posPart (rawRate h a p) := by
  unfold compRate rawRate
  exact half_log2Pos_eq_posPart_half_logb _

@[simp]
theorem rawRate_zero_right (h a : Vec L) :
    rawRate h a 0 = (1 / 2 : ℝ) * Real.logb 2 ((‖a‖ ^ 2)⁻¹) := by
  simp [rawRate]

/-- When $\|\mathbf{a}\|^2 \ge 1$ (e.g. any nonzero integer vector $\mathbf{a} \in \mathbb{Z}^L
\setminus \{0\}$), allocating zero power yields $R_m(\mathbf{0}) \le 0$ and
$R_{\mathrm{comp}}(\mathbf{h}_m, \mathbf{a}, \mathbf{0}) = 0$ (`T_W_Com_v2.tex:233, 268`). -/
theorem rawRate_zero_nonpos (h : Vec L) {a : Vec L} (ha : 1 ≤ ‖a‖ ^ 2) :
    rawRate h a 0 ≤ 0 := by
  rw [rawRate_zero_right]
  have ha_pos : 0 < ‖a‖ ^ 2 := by linarith
  have h_inv_le : (‖a‖ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha
  have h_inv_pos : 0 < (‖a‖ ^ 2)⁻¹ := inv_pos.mpr ha_pos
  have hlog : Real.logb 2 ((‖a‖ ^ 2)⁻¹) ≤ 0 :=
    Real.logb_nonpos (by norm_num) (le_of_lt h_inv_pos) h_inv_le
  linarith

theorem compRate_zero_eq_zero (h : Vec L) {a : Vec L} (ha : 1 ≤ ‖a‖ ^ 2) :
    compRate h a 0 = 0 := by
  rw [compRate_eq_posPart_rawRate, posPart_eq_zero_iff]
  exact rawRate_zero_nonpos h ha

end RateExpressions

section FadingProblemFormulation

variable {L : ℕ}

/-- Definition 1 (`\label{def_average_rate}`, Equation (3) `\label{eq_rate_expression_apsr_pa}`,
`T_W_Com_v2.tex:170-175`): achievable computation rate for a fading MAC with channel distribution
$\mu$, decoding coefficient vector $\mathbf{a}$, and power allocation policy
$\mathbf{p}(\mathbf{h})$:
$$R_{\mathrm{comp}}^{\mathrm{fading}}(\mu, \mathbf{a}, \mathbf{p}) =
\mathbb{E}_{\mathbf{h} \sim \mu}\!\left[R_{\mathrm{comp}}(\mathbf{h}, \mathbf{a},
\mathbf{p}(\mathbf{h}))\right].$$ -/
noncomputable def fadingCompRate (μ : Measure (Vec L)) (a : Vec L) (p : Vec L → Vec L) : ℝ :=
  ∫ h, compRate h a (p h) ∂μ

/-- Feasibility for the general fading MAC power allocation problem (Equation (4),
`T_W_Com_v2.tex:178-184`):
$P_l(\mathbf{h}) \ge 0$ and $\mathbb{E}_{\mathbf{h}}[P_l(\mathbf{h})] \le \bar{P}$ for every user
$l \in \{1, \ldots, L\}$, together with integrability of each user's power allocation and rate. -/
structure IsFeasibleFadingPolicy (μ : Measure (Vec L)) (a : Vec L) (Pbar : ℝ)
    (p : Vec L → Vec L) : Prop where
  /-- Each user transmits with non-negative power at every channel state. -/
  nonneg : ∀ h : Vec L, IsNonnegVec (p h)
  /-- Each user's power policy is integrable under the channel law $\mu$. -/
  integrable_power : ∀ l : Fin L, Integrable (fun h ↦ (p h).ofLp l) μ
  /-- The pointwise computation rate is integrable under $\mu$. -/
  integrable_rate : Integrable (fun h ↦ compRate h a (p h)) μ
  /-- Each user satisfies the average power constraint $\mathbb{E}[P_l(\mathbf{h})] \le \bar{P}$. -/
  avg_power_le : ∀ l : Fin L, (∫ h, (p h).ofLp l ∂μ) ≤ Pbar

/-- Global optimality for the general fading power allocation problem (Equation (4),
`T_W_Com_v2.tex:178-184`). -/
def IsOptimalFadingPolicy (μ : Measure (Vec L)) (a : Vec L) (Pbar : ℝ)
    (pStar : Vec L → Vec L) : Prop :=
  IsFeasibleFadingPolicy μ a Pbar pStar ∧
    ∀ p : Vec L → Vec L, IsFeasibleFadingPolicy μ a Pbar p →
      fadingCompRate μ a p ≤ fadingCompRate μ a pStar

end FadingProblemFormulation

section DiscreteProblemFormulation

/-- Product probability $f_m = \prod_{i=1}^L p_{i, j_i}$ of a joint channel state indexed by
$j \in \prod_{i=1}^L \mathrm{Fin}(l_i)$ for independent discrete user channel gains
(`T_W_Com_v2.tex:202-203`). -/
def productStateProb {L : ℕ} {numStates : Fin L → ℕ}
    (prob : ∀ i : Fin L, Fin (numStates i) → ℝ) (j : ∀ i : Fin L, Fin (numStates i)) : ℝ :=
  ∏ i : Fin L, prob i (j i)

/-- Joint channel state vector $\mathbf{h}_j = (h_{1, j_1}, \ldots, h_{L, j_L})^T \in \mathbb{R}^L$
for independent discrete user channel gains (`T_W_Com_v2.tex:202-203`). -/
def productStateVec {L : ℕ} {numStates : Fin L → ℕ}
    (val : ∀ i : Fin L, Fin (numStates i) → ℝ) (j : ∀ i : Fin L, Fin (numStates i)) : Vec L :=
  WithLp.toLp 2 (fun i ↦ val i (j i))

/-- If each user's discrete channel PMF sums to $1$, the product probabilities across all
$M = \prod_{i=1}^L l_i$ joint channel states sum to $1$ (`T_W_Com_v2.tex:202-203`). -/
theorem sum_productStateProb_eq_one {L : ℕ} {numStates : Fin L → ℕ}
    (prob : ∀ i : Fin L, Fin (numStates i) → ℝ)
    (hsum : ∀ i : Fin L, (∑ k : Fin (numStates i), prob i k) = 1) :
    (∑ j : (∀ i : Fin L, Fin (numStates i)), productStateProb prob j) = 1 := by
  unfold productStateProb
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun i _ ↦ hsum i

/-- Discrete $M$-state compute-and-forward fading channel model (`T_W_Com_v2.tex:202-210`). -/
structure DiscreteFadingModel (L M : ℕ) where
  /-- Channel state vectors $\mathbf{h}_1, \ldots, \mathbf{h}_M \in \mathbb{R}^L$. -/
  h : Fin M → Vec L
  /-- State probabilities $f_1, \ldots, f_M$. -/
  f : Fin M → ℝ
  /-- Predetermined integer decoding coefficient vector $\mathbf{a} \in \mathbb{R}^L$. -/
  a : Vec L
  /-- Average transmission power constraint $\bar{P}$ per user. -/
  Pbar : ℝ
  /-- Each channel state probability is strictly positive. -/
  f_pos : ∀ m : Fin M, 0 < f m
  /-- The state probabilities sum to $1$. -/
  sum_f : (∑ m : Fin M, f m) = 1
  /-- The predetermined integer decoding vector satisfies $\|\mathbf{a}\|^2 \ge 1$. -/
  one_le_norm_a_sq : 1 ≤ ‖a‖ ^ 2
  /-- The power budget is non-negative. -/
  Pbar_nonneg : 0 ≤ Pbar

namespace DiscreteFadingModel

variable {L M : ℕ} (model : DiscreteFadingModel L M)

theorem f_nonneg (m : Fin M) : 0 ≤ model.f m := le_of_lt (model.f_pos m)

theorem a_ne_zero : model.a ≠ 0 := by
  intro ha
  have h0 : ‖model.a‖ ^ 2 = 0 := by simp [ha]
  linarith [model.one_le_norm_a_sq]

theorem norm_a_sq_pos : 0 < ‖model.a‖ ^ 2 :=
  lt_of_lt_of_le zero_lt_one model.one_le_norm_a_sq

end DiscreteFadingModel

variable {L M : ℕ}

/-- A discrete power allocation policy $\mathbf{P} = (\mathbf{p}_1, \ldots, \mathbf{p}_M)$ assigning
vector $\mathbf{p}_m = (P_{1m}, \ldots, P_{Lm})^T \in \mathbb{R}^L$ to channel state $m$
(`T_W_Com_v2.tex:210`). -/
abbrev DiscretePolicy (L M : ℕ) : Type := Fin M → Vec L

/-- Feasibility of a power allocation policy $\mathbf{P}$ for problem $DP1$
(Equation (5), `T_W_Com_v2.tex:203-210`):
$\sum_{m=1}^M f_m P_{lm} \le \bar{P}$ for all $l \in \{1, \ldots, L\}$ and
$P_{lm} \ge 0$ for all $l, m$. -/
structure IsFeasibleDP1 (model : DiscreteFadingModel L M) (P : DiscretePolicy L M) : Prop where
  /-- Non-negativity $P_{lm} \ge 0$ for all users $l$ and channel states $m$. -/
  nonneg : ∀ m : Fin M, IsNonnegVec (P m)
  /-- Average power constraint $\sum_{m=1}^M f_m P_{lm} \le \bar{P}$ for each user $l$. -/
  avg_power_le : ∀ l : Fin L, (∑ m : Fin M, model.f m * (P m).ofLp l) ≤ model.Pbar

theorem isFeasibleDP1_zero (model : DiscreteFadingModel L M) :
    IsFeasibleDP1 model (0 : DiscretePolicy L M) where
  nonneg _ := isNonnegVec_zero
  avg_power_le _ := by simp [model.Pbar_nonneg]

/-- Objective function $\sum_{m=1}^M f_m R_{\mathrm{comp}}(\mathbf{h}_m, \mathbf{a}, \mathbf{p}_m)$
of problem $DP1$ (Equation (5), `T_W_Com_v2.tex:205`). -/
noncomputable def dp1Obj (model : DiscreteFadingModel L M) (P : DiscretePolicy L M) : ℝ :=
  ∑ m : Fin M, model.f m * compRate (model.h m) model.a (P m)

theorem dp1Obj_eq_sum_posPart_rawRate (model : DiscreteFadingModel L M)
    (P : DiscretePolicy L M) :
    dp1Obj model P = ∑ m : Fin M, model.f m * posPart (rawRate (model.h m) model.a (P m)) := by
  unfold dp1Obj
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [compRate_eq_posPart_rawRate]

theorem dp1Obj_nonneg (model : DiscreteFadingModel L M) (P : DiscretePolicy L M) :
    0 ≤ dp1Obj model P :=
  Finset.sum_nonneg fun m _ ↦ mul_nonneg (model.f_nonneg m) (compRate_nonneg _ _ _)

@[simp]
theorem dp1Obj_zero (model : DiscreteFadingModel L M) :
    dp1Obj model 0 = 0 := by
  unfold dp1Obj
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  change model.f m * compRate (model.h m) model.a 0 = 0
  rw [compRate_zero_eq_zero (model.h m) model.one_le_norm_a_sq, mul_zero]

/-- Global optimality of a power allocation policy $\mathbf{P}^*$ for problem $DP1$
(Equation (5), `T_W_Com_v2.tex:203-210`). -/
def IsOptimalDP1 (model : DiscreteFadingModel L M) (Pstar : DiscretePolicy L M) : Prop :=
  IsFeasibleDP1 model Pstar ∧
    ∀ P : DiscretePolicy L M, IsFeasibleDP1 model P → dp1Obj model P ≤ dp1Obj model Pstar

/-- Definition 2 (`T_W_Com_v2.tex:216-217`): the active set
$\mathcal{A}_{\mathbf{P}} = \{ m \in \{1, \ldots, M\} \mid \|\mathbf{p}_m\| > 0 \}$ of a discrete
power allocation policy $\mathbf{P}$. -/
noncomputable def activeSet (P : DiscretePolicy L M) : Finset (Fin M) :=
  have := Classical.decPred (fun m : Fin M ↦ 0 < ‖P m‖)
  Finset.univ.filter (fun m ↦ 0 < ‖P m‖)

@[simp]
theorem mem_activeSet_iff (P : DiscretePolicy L M) (m : Fin M) :
    m ∈ activeSet P ↔ 0 < ‖P m‖ := by
  classical
  simp [activeSet]

theorem mem_activeSet_iff_ne_zero (P : DiscretePolicy L M) (m : Fin M) :
    m ∈ activeSet P ↔ P m ≠ 0 := by
  rw [mem_activeSet_iff, norm_pos_iff]

theorem notMem_activeSet_iff (P : DiscretePolicy L M) (m : Fin M) :
    m ∉ activeSet P ↔ P m = 0 := by
  rw [mem_activeSet_iff_ne_zero, not_ne_iff]

@[simp]
theorem activeSet_zero : activeSet (0 : DiscretePolicy L M) = ∅ := by
  ext m
  simp

/-- Definition 3 (`T_W_Com_v2.tex:219-221`): $\mathcal{A}^*$ is an optimal active set of $DP1$ if it
is the active set $\mathcal{A}_{\mathbf{P}^*}$ of an optimal solution $\mathbf{P}^*$ of $DP1$. -/
def IsOptimalActiveSet (model : DiscreteFadingModel L M) (Astar : Finset (Fin M)) : Prop :=
  ∃ Pstar : DiscretePolicy L M, IsOptimalDP1 model Pstar ∧ activeSet Pstar = Astar

/-- Feasibility of a power allocation policy $\mathbf{P}$ on support set $\mathcal{S} \subseteq
\{1, \ldots, M\}$ for simplified problem $DP2$ (Equation (6), `T_W_Com_v2.tex:256-265`). -/
structure IsFeasibleDP2 (model : DiscreteFadingModel L M) (S : Finset (Fin M))
    (P : DiscretePolicy L M) : Prop where
  /-- Non-negativity $P_{lm} \ge 0$ for all $l \in \{1, \ldots, L\}$ and $m \in \mathcal{S}$. -/
  nonneg : ∀ m ∈ S, IsNonnegVec (P m)
  /-- Average power constraint $\sum_{m \in \mathcal{S}} f_m P_{lm} \le \bar{P}$ for user $l$. -/
  avg_power_le : ∀ l : Fin L, (∑ m ∈ S, model.f m * (P m).ofLp l) ≤ model.Pbar

/-- Objective function $\sum_{m \in \mathcal{S}} f_m R_m(\mathbf{p}_m)$ of problem $DP2$ on
support set $\mathcal{S}$ (Equation (6),
`T_W_Com_v2.tex:258-259`). -/
noncomputable def dp2Obj (model : DiscreteFadingModel L M) (S : Finset (Fin M))
    (P : DiscretePolicy L M) : ℝ :=
  ∑ m ∈ S, model.f m * rawRate (model.h m) model.a (P m)

/-- Global optimality of a power allocation policy $\mathbf{P}^*$ on support set $\mathcal{S}$ for
problem $DP2$ (Equation (6), `T_W_Com_v2.tex:256-265`). -/
def IsOptimalDP2 (model : DiscreteFadingModel L M) (S : Finset (Fin M))
    (Pstar : DiscretePolicy L M) : Prop :=
  IsFeasibleDP2 model S Pstar ∧
    ∀ P : DiscretePolicy L M, IsFeasibleDP2 model S P → dp2Obj model S P ≤ dp2Obj model S Pstar

end DiscreteProblemFormulation

section SymmetricProblemFormulation

variable {L M : ℕ}

/-- Unclipped computation rate $R_m(P_m)$ under the symmetric power allocation policy
$\mathbf{p}_m = P_m \mathbf{1}_L$ (`T_W_Com_v2.tex:274, 763`):
$$R_m(P_m) = \frac{1}{2}\log_2 \frac{1 + P_m \|\mathbf{h}_m\|^2}
{\|\mathbf{a}\|^2 + P_m \left(\|\mathbf{h}_m\|^2 \|\mathbf{a}\|^2 -
(\mathbf{h}_m^T \mathbf{a})^2\right)}.$$ -/
noncomputable def rawRateSym (h a : Vec L) (P : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.logb 2 ((1 + P * ‖h‖ ^ 2) / (‖a‖ ^ 2 + P * misalignment h a))

/-- Clipped computation rate $R_m^+(P_m) = \max(0, R_m(P_m))$ under the symmetric power allocation
policy (`T_W_Com_v2.tex:277`). -/
noncomputable def compRateSym (h a : Vec L) (P : ℝ) : ℝ :=
  posPart (rawRateSym h a P)

theorem compRateSym_def (h a : Vec L) (P : ℝ) :
    compRateSym h a P = posPart (rawRateSym h a P) := rfl

theorem compRateSym_nonneg (h a : Vec L) (P : ℝ) : 0 ≤ compRateSym h a P :=
  posPart_nonneg _

@[simp]
theorem rawRateSym_zero (h a : Vec L) :
    rawRateSym h a 0 = (1 / 2 : ℝ) * Real.logb 2 ((‖a‖ ^ 2)⁻¹) := by
  unfold rawRateSym
  simp [one_div]

theorem rawRateSym_zero_nonpos (h : Vec L) {a : Vec L} (ha : 1 ≤ ‖a‖ ^ 2) :
    rawRateSym h a 0 ≤ 0 := by
  rw [rawRateSym_zero, ← rawRate_zero_right h a]
  exact rawRate_zero_nonpos h ha

theorem compRateSym_zero_eq_zero (h : Vec L) {a : Vec L} (ha : 1 ≤ ‖a‖ ^ 2) :
    compRateSym h a 0 = 0 := by
  rw [compRateSym_def, posPart_eq_zero_iff]
  exact rawRateSym_zero_nonpos h ha

/-- For $P \ge 0$, evaluating the vector unclipped rate `rawRate` at the symmetric power vector
$\mathbf{p}_m = P \mathbf{1}_L$ coincides with `rawRateSym` (`T_W_Com_v2.tex:274`). -/
theorem rawRate_smul_onesVec_eq_rawRateSym (h a : Vec L) {P : ℝ} (hP : 0 ≤ P) :
    rawRate h a (P • onesVec L) = rawRateSym h a P := by
  rw [rawRate_eq_half_logb_div, effChan_smul_onesVec]
  unfold rawRateSym
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt hP,
    misalignment_smul_left, Real.sq_sqrt hP]

theorem compRate_smul_onesVec_eq_compRateSym (h a : Vec L) {P : ℝ} (hP : 0 ≤ P) :
    compRate h a (P • onesVec L) = compRateSym h a P := by
  rw [compRate_eq_posPart_rawRate, rawRate_smul_onesVec_eq_rawRateSym h a hP, compRateSym_def]

/-- A discrete symmetric power allocation policy $P = (P_1, \ldots, P_M) \in \mathbb{R}^M$
assigning common power $P_m$ to all users at channel state $m$ (`T_W_Com_v2.tex:274`). -/
abbrev SymmetricPolicy (M : ℕ) : Type := Fin M → ℝ

/-- Lifts a scalar symmetric policy $P : \mathrm{Fin}\ M \to \mathbb{R}$ to the $L$-user vector
policy $m \mapsto P_m \mathbf{1}_L$ (`T_W_Com_v2.tex:274`). -/
def symToPolicy (L : ℕ) (P : SymmetricPolicy M) : DiscretePolicy L M :=
  fun m ↦ P m • onesVec L

/-- Feasibility of a symmetric power allocation policy $P_1, \ldots, P_M$ for problem $DP1^{(s)}$
(Equation (7), `T_W_Com_v2.tex:275-281`):
$\sum_{m=1}^M f_m P_m \le \bar{P}$ and $P_m \ge 0$ for all $m \in \{1, \ldots, M\}$. -/
structure IsFeasibleDP1Sym (model : DiscreteFadingModel L M) (P : SymmetricPolicy M) : Prop where
  /-- Non-negativity $P_m \ge 0$ for all channel states $m$. -/
  nonneg : ∀ m : Fin M, 0 ≤ P m
  /-- Average power constraint $\sum_{m=1}^M f_m P_m \le \bar{P}$. -/
  avg_power_le : (∑ m : Fin M, model.f m * P m) ≤ model.Pbar

theorem isFeasibleDP1Sym_zero (model : DiscreteFadingModel L M) :
    IsFeasibleDP1Sym model (0 : SymmetricPolicy M) where
  nonneg _ := le_rfl
  avg_power_le := by simp [model.Pbar_nonneg]

theorem isFeasibleDP1_symToPolicy {model : DiscreteFadingModel L M} {P : SymmetricPolicy M}
    (hP : IsFeasibleDP1Sym model P) :
    IsFeasibleDP1 model (symToPolicy L P) where
  nonneg m := isNonnegVec_smul_onesVec (hP.nonneg m)
  avg_power_le l := by
    simpa [symToPolicy] using hP.avg_power_le

/-- Objective function $\sum_{m=1}^M f_m R_m^+(P_m)$ of symmetric problem $DP1^{(s)}$
(Equation (7), `T_W_Com_v2.tex:277`). -/
noncomputable def dp1SymObj (model : DiscreteFadingModel L M) (P : SymmetricPolicy M) : ℝ :=
  ∑ m : Fin M, model.f m * compRateSym (model.h m) model.a (P m)

theorem dp1Obj_symToPolicy {model : DiscreteFadingModel L M} {P : SymmetricPolicy M}
    (hP : ∀ m : Fin M, 0 ≤ P m) :
    dp1Obj model (symToPolicy L P) = dp1SymObj model P := by
  unfold dp1Obj dp1SymObj symToPolicy
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [compRate_smul_onesVec_eq_compRateSym _ _ (hP m)]

@[simp]
theorem dp1SymObj_zero (model : DiscreteFadingModel L M) :
    dp1SymObj model 0 = 0 := by
  unfold dp1SymObj
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  change model.f m * compRateSym (model.h m) model.a 0 = 0
  rw [compRateSym_zero_eq_zero (model.h m) model.one_le_norm_a_sq, mul_zero]

/-- Global optimality of a symmetric power allocation policy $P^*$ for problem $DP1^{(s)}$
(Equation (7), `T_W_Com_v2.tex:275-281`). -/
def IsOptimalDP1Sym (model : DiscreteFadingModel L M) (Pstar : SymmetricPolicy M) : Prop :=
  IsFeasibleDP1Sym model Pstar ∧
    ∀ P : SymmetricPolicy M, IsFeasibleDP1Sym model P → dp1SymObj model P ≤ dp1SymObj model Pstar

/-- Active set $\mathcal{A}_P = \{ m \in \{1, \ldots, M\} \mid P_m > 0 \}$ of a non-negative
symmetric power allocation policy $P$ (`T_W_Com_v2.tex:216, 274`). -/
noncomputable def activeSetSym (P : SymmetricPolicy M) : Finset (Fin M) :=
  have := Classical.decPred (fun m : Fin M ↦ 0 < P m)
  Finset.univ.filter (fun m ↦ 0 < P m)

@[simp]
theorem mem_activeSetSym_iff (P : SymmetricPolicy M) (m : Fin M) :
    m ∈ activeSetSym P ↔ 0 < P m := by
  classical
  simp [activeSetSym]

theorem notMem_activeSetSym_iff_eq_zero {P : SymmetricPolicy M} (hP : ∀ m, 0 ≤ P m) (m : Fin M) :
    m ∉ activeSetSym P ↔ P m = 0 := by
  rw [mem_activeSetSym_iff, not_lt]
  exact ⟨fun hle ↦ le_antisymm hle (hP m), fun heq ↦ by linarith⟩

/-- Optimal active set $\mathcal{A}^*$ for the symmetric power allocation problem $DP1^{(s)}$
(`T_W_Com_v2.tex:219, 381`). -/
def IsOptimalActiveSetSym (model : DiscreteFadingModel L M) (Astar : Finset (Fin M)) : Prop :=
  ∃ Pstar : SymmetricPolicy M, IsOptimalDP1Sym model Pstar ∧ activeSetSym Pstar = Astar

/-- Feasibility of a symmetric power allocation policy $P$ on support set $\mathcal{S} \subseteq
\{1, \ldots, M\}$ for problem $DP2^{(s)}$ (Equation (8),
`T_W_Com_v2.tex:283-291`). -/
structure IsFeasibleDP2Sym (model : DiscreteFadingModel L M) (S : Finset (Fin M))
    (P : SymmetricPolicy M) : Prop where
  /-- Non-negativity $P_m \ge 0$ for all $m \in \mathcal{S}$. -/
  nonneg : ∀ m ∈ S, 0 ≤ P m
  /-- Average power constraint $\sum_{m \in \mathcal{S}} f_m P_m \le \bar{P}$. -/
  avg_power_le : (∑ m ∈ S, model.f m * P m) ≤ model.Pbar

/-- Objective function $\sum_{m \in \mathcal{S}} f_m R_m(P_m)$ of problem $DP2^{(s)}$ on support
set $\mathcal{S}$ (Equation (8), `T_W_Com_v2.tex:285-286`). -/
noncomputable def dp2SymObj (model : DiscreteFadingModel L M) (S : Finset (Fin M))
    (P : SymmetricPolicy M) : ℝ :=
  ∑ m ∈ S, model.f m * rawRateSym (model.h m) model.a (P m)

/-- Global optimality of a symmetric power allocation policy $P^*$ on support set $\mathcal{S}$ for
problem $DP2^{(s)}$ (Equation (8), `T_W_Com_v2.tex:283-291`). -/
def IsOptimalDP2Sym (model : DiscreteFadingModel L M) (S : Finset (Fin M))
    (Pstar : SymmetricPolicy M) : Prop :=
  IsFeasibleDP2Sym model S Pstar ∧
    ∀ P : SymmetricPolicy M, IsFeasibleDP2Sym model S P →
      dp2SymObj model S P ≤ dp2SymObj model S Pstar

/-- Definition 4 (`\label{def_good_set}`, `T_W_Com_v2.tex:373-374`): the good set
$\mathcal{G} = \{ m \in \{1, \ldots, M\} \mid \|\mathbf{h}_m\|^2 >
\|\mathbf{h}_m\|^2 \|\mathbf{a}\|^2 - (\mathbf{h}_m^T \mathbf{a})^2 \}$. -/
noncomputable def goodSet (model : DiscreteFadingModel L M) : Finset (Fin M) :=
  have := Classical.decPred (fun m : Fin M ↦
    misalignment (model.h m) model.a < ‖model.h m‖ ^ 2)
  Finset.univ.filter (fun m ↦ misalignment (model.h m) model.a < ‖model.h m‖ ^ 2)

@[simp]
theorem mem_goodSet_iff (model : DiscreteFadingModel L M) (m : Fin M) :
    m ∈ goodSet model ↔ misalignment (model.h m) model.a < ‖model.h m‖ ^ 2 := by
  classical
  simp [goodSet]

/-- Definition 5 (`\label{def_bad_set}`, `T_W_Com_v2.tex:376-377`): the bad set
$\mathcal{B} = \{1, \ldots, M\} \setminus \mathcal{G}$. -/
noncomputable def badSet (model : DiscreteFadingModel L M) : Finset (Fin M) :=
  Finset.univ \ goodSet model

@[simp]
theorem mem_badSet_iff (model : DiscreteFadingModel L M) (m : Fin M) :
    m ∈ badSet model ↔ ‖model.h m‖ ^ 2 ≤ misalignment (model.h m) model.a := by
  simp [badSet, not_lt]

theorem disjoint_goodSet_badSet (model : DiscreteFadingModel L M) :
    Disjoint (goodSet model) (badSet model) :=
  Finset.disjoint_sdiff

theorem union_goodSet_badSet (model : DiscreteFadingModel L M) :
    goodSet model ∪ badSet model = Finset.univ :=
  Finset.union_sdiff_of_subset (Finset.subset_univ _)

end SymmetricProblemFormulation

section Remark2NonUniqueness

/-- The 2-user, 4-state discrete model of Remark 2 (`T_W_Com_v2.tex:223-231`):
$\mathbf{h}_1 = (0.5, 0.5)^T$, $\mathbf{h}_2 = (0.5, 1)^T$, $\mathbf{h}_3 = (1, 0.5)^T$,
$\mathbf{h}_4 = (1, 1)^T$, uniform probabilities $f_m = 0.25$, decoding coefficients
$\mathbf{a} = (1, 1)^T$, and power constraint $\bar{P} = 2$. -/
noncomputable def remark2Model : DiscreteFadingModel 2 4 where
  h m :=
    match m with
    | ⟨0, _⟩ => WithLp.toLp 2 ![0.5, 0.5]
    | ⟨1, _⟩ => WithLp.toLp 2 ![0.5, 1]
    | ⟨2, _⟩ => WithLp.toLp 2 ![1, 0.5]
    | ⟨3, _⟩ => WithLp.toLp 2 ![1, 1]
  f _ := 0.25
  a := onesVec 2
  Pbar := 2
  f_pos _ := by norm_num
  sum_f := by
    rw [Fin.sum_univ_four]
    norm_num
  one_le_norm_a_sq := by
    rw [norm_sq_eq_sum, Fin.sum_univ_two]
    norm_num [onesVec]
  Pbar_nonneg := by norm_num

/-- Permutation of the four channel states in `remark2Model` swapping state $2$ (index $1$) and
state $3$ (index $2$) (`T_W_Com_v2.tex:224-230`). -/
def remark2StateSwap : Equiv.Perm (Fin 4) :=
  Equiv.swap (1 : Fin 4) (2 : Fin 4)

@[simp]
theorem remark2StateSwap_involution (m : Fin 4) :
    remark2StateSwap (remark2StateSwap m) = m :=
  Equiv.swap_apply_self _ _ m

/-- Involution on 2-user vectors swapping user $1$ and user $2$. -/
def swapUsersVec (x : Vec 2) : Vec 2 :=
  WithLp.toLp 2 (fun l ↦ x.ofLp (Equiv.swap (0 : Fin 2) (1 : Fin 2) l))

@[simp]
theorem norm_swapUsersVec (x : Vec 2) : ‖swapUsersVec x‖ = ‖x‖ := by
  have hsq : ‖swapUsersVec x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [norm_sq_eq_sum, norm_sq_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two]
    have h0 : Equiv.swap (0 : Fin 2) (1 : Fin 2) 0 = 1 := rfl
    have h1 : Equiv.swap (0 : Fin 2) (1 : Fin 2) 1 = 0 := rfl
    dsimp [swapUsersVec]
    rw [h0, h1, add_comm]
  nlinarith [norm_nonneg (swapUsersVec x), norm_nonneg x]

/-- Dual power allocation policy obtained by simultaneously swapping the two users and swapping
channel states $2$ and $3$ (`T_W_Com_v2.tex:225-230`). -/
def swapUsersPolicy (P : DiscretePolicy 2 4) : DiscretePolicy 2 4 :=
  fun m ↦ swapUsersVec (P (remark2StateSwap m))

theorem remark2Model_h_swap (m : Fin 4) :
    remark2Model.h (remark2StateSwap m) = swapUsersVec (remark2Model.h m) := by
  fin_cases m <;>
  · ext l
    fin_cases l <;> rfl

theorem compRate_swapUsersVec (h p : Vec 2) :
    compRate (swapUsersVec h) (onesVec 2) (swapUsersVec p) = compRate h (onesVec 2) p := by
  have hu : effChan (swapUsersVec h) (swapUsersVec p) = swapUsersVec (effChan h p) := by
    ext l
    fin_cases l <;> rfl
  have hinner : ⟪swapUsersVec (effChan h p), onesVec 2⟫_ℝ = ⟪effChan h p, onesVec 2⟫_ℝ := by
    rw [inner_eq_sum, inner_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two]
    have h0 : Equiv.swap (0 : Fin 2) (1 : Fin 2) 0 = 1 := rfl
    have h1 : Equiv.swap (0 : Fin 2) (1 : Fin 2) 1 = 0 := rfl
    dsimp [swapUsersVec, onesVec]
    rw [h0, h1, add_comm]
  unfold compRate
  rw [hu, norm_swapUsersVec, hinner]

/-- Swapping users and states $2 \leftrightarrow 3$ preserves feasibility, objective value, and
optimality in `remark2Model`, mapping active set $\{2, 4\}$ (indices $\{1, 3\}$) to active set
$\{3, 4\}$ (indices $\{2, 3\}$) (`T_W_Com_v2.tex:223-231`). -/
theorem dp1Obj_swapUsersPolicy (P : DiscretePolicy 2 4) :
    dp1Obj remark2Model (swapUsersPolicy P) = dp1Obj remark2Model P := by
  unfold dp1Obj swapUsersPolicy
  rw [← Equiv.sum_comp remark2StateSwap]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [remark2StateSwap_involution, remark2Model_h_swap m]
  have hrate :
      compRate (swapUsersVec (remark2Model.h m)) remark2Model.a (swapUsersVec (P m)) =
        compRate (remark2Model.h m) remark2Model.a (P m) :=
    compRate_swapUsersVec (remark2Model.h m) (P m)
  rw [hrate]
  rfl

theorem isFeasibleDP1_swapUsersPolicy {P : DiscretePolicy 2 4}
    (hP : IsFeasibleDP1 remark2Model P) :
    IsFeasibleDP1 remark2Model (swapUsersPolicy P) where
  nonneg m l := hP.nonneg (remark2StateSwap m) (Equiv.swap (0 : Fin 2) (1 : Fin 2) l)
  avg_power_le l := by
    have hsum :
        (∑ m : Fin 4, remark2Model.f m * (swapUsersPolicy P m).ofLp l) =
          ∑ m : Fin 4, remark2Model.f m *
            (P m).ofLp (Equiv.swap (0 : Fin 2) (1 : Fin 2) l) := by
      rw [← Equiv.sum_comp remark2StateSwap]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      change remark2Model.f (remark2StateSwap m) *
          (P (remark2StateSwap (remark2StateSwap m))).ofLp (Equiv.swap (0 : Fin 2) (1 : Fin 2) l) =
        remark2Model.f m * (P m).ofLp (Equiv.swap (0 : Fin 2) (1 : Fin 2) l)
      rw [remark2StateSwap_involution]
      rfl
    rw [hsum]
    exact hP.avg_power_le (Equiv.swap (0 : Fin 2) (1 : Fin 2) l)

theorem isOptimalDP1_swapUsersPolicy {Pstar : DiscretePolicy 2 4}
    (hOpt : IsOptimalDP1 remark2Model Pstar) :
    IsOptimalDP1 remark2Model (swapUsersPolicy Pstar) := by
  refine ⟨isFeasibleDP1_swapUsersPolicy hOpt.1, fun P hP ↦ ?_⟩
  rw [dp1Obj_swapUsersPolicy]
  exact hOpt.2 P hP

/-- Remark 2 (`T_W_Com_v2.tex:223-231`): Any optimal solution $\mathbf{P}^*$ of `remark2Model`
with active set $\{2, 4\}$ (0-indexed `{1, 3}`) induces a distinct optimal solution
`swapUsersPolicy Pstar` with active set $\{3, 4\}$ (0-indexed `{2, 3}`), establishing
non-uniqueness of the optimal solution and optimal active set. -/
theorem remark2_nonunique_optimal_activeSet {Pstar : DiscretePolicy 2 4}
    (hOpt : IsOptimalDP1 remark2Model Pstar)
    (hAct : activeSet Pstar = ({1, 3} : Finset (Fin 4))) :
    IsOptimalDP1 remark2Model (swapUsersPolicy Pstar) ∧
      activeSet (swapUsersPolicy Pstar) = ({2, 3} : Finset (Fin 4)) ∧
      activeSet (swapUsersPolicy Pstar) ≠ activeSet Pstar := by
  have hSwapAct : activeSet (swapUsersPolicy Pstar) = ({2, 3} : Finset (Fin 4)) := by
    ext m
    simp only [mem_activeSet_iff, swapUsersPolicy, norm_swapUsersVec]
    have hm : remark2StateSwap m ∈ activeSet Pstar ↔
        remark2StateSwap m ∈ ({1, 3} : Finset (Fin 4)) := by
      rw [hAct]
    rw [mem_activeSet_iff] at hm
    rw [hm]
    fin_cases m <;> decide
  refine ⟨isOptimalDP1_swapUsersPolicy hOpt, hSwapAct, ?_⟩
  rw [hSwapAct, hAct]
  decide

end Remark2NonUniqueness

end Papers.arxiv_2411_09866
