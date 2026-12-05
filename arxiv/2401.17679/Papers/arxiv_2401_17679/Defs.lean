module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Bakhtawar, C. Carminati, S. Marmi,
   "Global and local minima of $\alpha$-Brjuno functions", arXiv:2401.17679 (v2),
   https://arxiv.org/abs/2401.17679, DOI: https://doi.org/10.1007/s00605-025-02074-1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.ContinuedFractions.Cylinders
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# $\alpha$-Continued Fractions and Generalized Brjuno Functions: Core Definitions

Core definitions and basic functional equations for Nakada's $\alpha$-continued fraction map
$A_\alpha : I_\alpha \to I_\alpha$ ($\alpha \in [0, 1]$, $\bar{\alpha} = \max(\alpha, 1 - \alpha)$),
its partial quotients $(a_n, \epsilon_n)$, convergents $p_n / q_n$, orbit products $\beta_n$,
partial sums $B_\alpha^{(K)}$, and generalized Brjuno functions
$B_\alpha, B_{\alpha, \nu, u} : \mathbb{R} \to \mathbb{R}_{\ge 0}^\infty$.

## Main declarations

- `goldenInv`, `goldenVal`, `silverInv`, `silverVal`: golden and silver numbers
  $g = (\sqrt{5}-1)/2$, $G = g^{-1}$, $\gamma = \sqrt{2}-1$, $\Gamma = \gamma^{-1}$.
- `alphaBar`, `alphaInterval`: normalized bound $\bar{\alpha} = \max(\alpha, 1 - \alpha)$ and
  domain $I_\alpha$.
- `alphaMod`, `alphaGaussMap`, `alphaOrbit`, `alphaDigit`, `alphaSign`, `alphaBeta`:
  $\alpha$-continued fraction dynamical system and orbit products.
- `alphaConvPair`, `alphaNumSeq`, `alphaDenSeq`, `alphaNumPrev`, `alphaDenPrev`:
  recursive convergents $p_n, q_n$, determinant law, and Möbius representation.
- `brjunoPartialSum`, `brjunoFun`, `genBrjunoFun`: partial sums $B_\alpha^{(K)}$, $\alpha$-Brjuno
  function $B_\alpha$, and generalized Brjuno function $B_{\alpha, \nu, u}$.
- `brjunoFun_eq_add_mul`, `brjunoFun_eq_partialSum_add`, `brjunoFun_goldenInv`,
  `brjunoFun_goldenInv_sq`, `brjunoFun_silverInv`: functional equations and fixed-point
  evaluations.

## Source correspondence

In `BCM.tex` (`arXiv:2401.17679v2`):
- Section 1.1 (`BCM.tex:205-241`, `\eqref{aBFun}`–`\eqref{PS}`): `alphaBar`, `alphaInterval`,
  `alphaGaussMap`, `alphaDigit`, `alphaSign`, `alphaNumSeq`, `alphaDenSeq`, `alphaBeta`,
  `brjunoFun`, `brjunoPartialSum`, `brjunoFun_eq_add_mul`, `brjunoFun_eq_partialSum_add`.
- Section 2 (`BCM.tex:334-404`): `goldenInv`, `goldenVal`, `silverInv`,
  `silverVal`.
- Section 3.4 (`BCM.tex:734-754`, `\eqref{GBF}`): `genBrjunoFun`.
-/

public section

open Filter Finset MeasureTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2401_17679

/-! ### Golden and Silver Numbers -/

section Constants

/-- The inverse golden ratio $g = (\sqrt{5} - 1) / 2 \in (0, 1)$. -/
noncomputable def goldenInv : ℝ := (Real.sqrt 5 - 1) / 2

theorem goldenInv_def : goldenInv = (Real.sqrt 5 - 1) / 2 := by rfl

/-- The golden ratio $G = g^{-1} = (\sqrt{5} + 1) / 2$. -/
noncomputable def goldenVal : ℝ := (Real.sqrt 5 + 1) / 2

theorem goldenVal_def : goldenVal = (Real.sqrt 5 + 1) / 2 := by rfl

/-- The silver ratio inverse $\gamma = \sqrt{2} - 1 \in (0, 1)$. -/
noncomputable def silverInv : ℝ := Real.sqrt 2 - 1

theorem silverInv_def : silverInv = Real.sqrt 2 - 1 := by rfl

/-- The silver ratio $\Gamma = \gamma^{-1} = \sqrt{2} + 1$. -/
noncomputable def silverVal : ℝ := Real.sqrt 2 + 1

theorem silverVal_def : silverVal = Real.sqrt 2 + 1 := by rfl

theorem goldenVal_eq_goldenRatio : goldenVal = Real.goldenRatio := by
  rw [goldenVal_def, Real.goldenRatio]; ring

theorem goldenInv_eq_goldenRatio_sub_one : goldenInv = Real.goldenRatio - 1 := by
  rw [goldenInv_def, Real.goldenRatio]; ring

theorem goldenInv_pos : 0 < goldenInv := by
  rw [goldenInv_def]; have : 1 < Real.sqrt 5 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  linarith

theorem goldenInv_lt_one : goldenInv < 1 := by
  rw [goldenInv_def]; have : Real.sqrt 5 < 3 := by
    rw [show (3 : ℝ) = Real.sqrt (3 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

theorem one_half_lt_goldenInv : (1 : ℝ) / 2 < goldenInv := by
  rw [goldenInv_def]; have : 2 < Real.sqrt 5 := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

theorem goldenInv_sq : goldenInv ^ 2 = 1 - goldenInv := by
  rw [goldenInv_def]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  linear_combination (1 / 4 : ℝ) * h5

theorem goldenInv_mul_goldenVal : goldenInv * goldenVal = 1 := by
  rw [goldenInv_def, goldenVal_def]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  linear_combination (1 / 4 : ℝ) * h5

theorem goldenVal_eq_inv_goldenInv : goldenVal = goldenInv⁻¹ :=
  eq_inv_of_mul_eq_one_right goldenInv_mul_goldenVal

theorem goldenVal_eq_one_add_goldenInv : goldenVal = 1 + goldenInv := by
  rw [goldenVal_def, goldenInv_def]; ring

theorem silverInv_pos : 0 < silverInv := by
  rw [silverInv_def]; have : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  linarith

theorem silverInv_lt_one_half : silverInv < 1 / 2 := by
  rw [silverInv_def]; have : Real.sqrt 2 < 3 / 2 := by
    rw [show (3 / 2 : ℝ) = Real.sqrt ((3 / 2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

theorem two_fifths_lt_silverInv : (2 : ℝ) / 5 < silverInv := by
  rw [silverInv_def]; have : 7 / 5 < Real.sqrt 2 := by
    rw [show (7 / 5 : ℝ) = Real.sqrt ((7 / 5) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

theorem silverInv_lt_goldenInv : silverInv < goldenInv :=
  silverInv_lt_one_half.trans one_half_lt_goldenInv

theorem silverInv_sq : silverInv ^ 2 = 1 - 2 * silverInv := by
  rw [silverInv_def]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination h2

theorem silverInv_mul_silverVal : silverInv * silverVal = 1 := by
  rw [silverInv_def, silverVal_def]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination h2

theorem silverVal_eq_inv_silverInv : silverVal = silverInv⁻¹ :=
  eq_inv_of_mul_eq_one_right silverInv_mul_silverVal

theorem silverVal_eq_two_add_silverInv : silverVal = 2 + silverInv := by
  rw [silverVal_def, silverInv_def]; ring

end Constants

/-! ### $\alpha$-Continued Fraction Map, Orbit, Digits, and Signs -/

section AlphaDynamics

/-- Normalized upper endpoint $\bar{\alpha} = \max(\alpha, 1 - \alpha) \in [1/2, 1]$
(`BCM.tex:205`). -/
noncomputable def alphaBar (α : ℝ) : ℝ := max α (1 - α)

theorem alphaBar_def (α : ℝ) : alphaBar α = max α (1 - α) := by rfl

@[simp]
theorem alphaBar_one : alphaBar 1 = 1 := by norm_num [alphaBar_def]

theorem alphaBar_half : alphaBar (1 / 2) = 1 / 2 := by norm_num [alphaBar_def]

theorem alphaBar_of_ge_half {α : ℝ} (hα : 1 / 2 ≤ α) : alphaBar α = α :=
  max_eq_left (by linarith)

theorem alphaBar_of_le_half {α : ℝ} (hα : α ≤ 1 / 2) : alphaBar α = 1 - α :=
  max_eq_right (by linarith)

theorem one_half_le_alphaBar (α : ℝ) : 1 / 2 ≤ alphaBar α := by
  rw [alphaBar_def]
  rcases le_total α (1 / 2) with h | h
  · exact le_max_of_le_right (by linarith)
  · exact le_max_of_le_left h

theorem alphaBar_pos (α : ℝ) : 0 < alphaBar α :=
  lt_of_lt_of_le (by norm_num) (one_half_le_alphaBar α)

theorem le_alphaBar (α : ℝ) : α ≤ alphaBar α :=
  le_max_left _ _

theorem one_sub_le_alphaBar (α : ℝ) : 1 - α ≤ alphaBar α :=
  le_max_right _ _

theorem alphaBar_le_one {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) : alphaBar α ≤ 1 :=
  max_le hα1 (by linarith)

theorem alphaBar_lt_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) : alphaBar α < 1 :=
  max_lt hα1 (by linarith)

theorem irrational_alphaBar {α : ℝ} (hα : Irrational α) : Irrational (alphaBar α) := by
  rcases le_total α (1 / 2) with h | h
  · rw [alphaBar_of_le_half h]
    simpa [sub_eq_add_neg, add_comm] using hα.neg.add_intCast 1
  · rwa [alphaBar_of_ge_half h]

/-- Canonical interval $I_\alpha$: $[0, \alpha)$ for $\alpha > 1/2$ and $[0, \bar{\alpha}]$ for
$\alpha \le 1/2$ (`BCM.tex:205-208`). -/
noncomputable def alphaInterval (α : ℝ) : Set ℝ :=
  if 1 / 2 < α then Ico 0 α else Icc 0 (alphaBar α)

theorem alphaInterval_def (α : ℝ) :
    alphaInterval α = if 1 / 2 < α then Ico 0 α else Icc 0 (alphaBar α) := by rfl

theorem alphaInterval_of_gt_half {α : ℝ} (hα : 1 / 2 < α) :
    alphaInterval α = Ico 0 α := by
  rw [alphaInterval_def]; split_ifs; rfl

theorem alphaInterval_of_le_half {α : ℝ} (hα : α ≤ 1 / 2) :
    alphaInterval α = Icc 0 (alphaBar α) := by
  rw [alphaInterval_def]; split_ifs with h
  · exact absurd h (not_lt_of_ge hα)
  · rfl

theorem alphaInterval_subset_Icc_alphaBar (α : ℝ) :
    alphaInterval α ⊆ Icc 0 (alphaBar α) := by
  rw [alphaInterval_def]; split_ifs with h
  · exact Ico_subset_Icc_self.trans (Icc_subset_Icc_right (le_alphaBar α))
  · exact Subset.rfl

theorem alphaInterval_subset_Icc_unit {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    alphaInterval α ⊆ Icc 0 1 :=
  (alphaInterval_subset_Icc_alphaBar α).trans (Icc_subset_Icc_right (alphaBar_le_one hα0 hα1))

/-- Initial fractional reduction $x_0 = |x - \lfloor x - \bar{\alpha} + 1 \rfloor|$ into
$I_\alpha \subseteq [0, \bar{\alpha}]$ (`BCM.tex:219`). -/
noncomputable def alphaMod (α x : ℝ) : ℝ :=
  |x - (⌊x - alphaBar α + 1⌋ : ℝ)|

theorem alphaMod_def (α x : ℝ) :
    alphaMod α x = |x - (⌊x - alphaBar α + 1⌋ : ℝ)| := by rfl

theorem alphaMod_of_ge_half {α : ℝ} (hα : 1 / 2 ≤ α) (x : ℝ) :
    alphaMod α x = |x - (⌊x - α + 1⌋ : ℝ)| := by
  rw [alphaMod_def, alphaBar_of_ge_half hα]

@[simp]
theorem alphaMod_add_one (α x : ℝ) : alphaMod α (x + 1) = alphaMod α x := by
  rw [alphaMod_def, alphaMod_def,
    show x + 1 - alphaBar α + 1 = (x - alphaBar α + 1) + (1 : ℤ) by push_cast; ring,
    Int.floor_add_intCast, Int.cast_add, Int.cast_one]
  ring_nf

@[simp]
theorem alphaMod_add_intCast (α x : ℝ) (k : ℤ) :
    alphaMod α (x + k) = alphaMod α x := by
  rw [alphaMod_def, alphaMod_def,
    show x + k - alphaBar α + 1 = (x - alphaBar α + 1) + k by ring,
    Int.floor_add_intCast, Int.cast_add]
  ring_nf

theorem alphaMod_eq_self_of_lt_alphaBar {α x : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hx0 : 0 ≤ x) (hxα : x < alphaBar α) : alphaMod α x = x := by
  rw [alphaMod_def]
  have hbar1 : alphaBar α ≤ 1 := alphaBar_le_one hα0 hα1
  have hfl : ⌊x - alphaBar α + 1⌋ = 0 :=
    Int.floor_eq_iff.mpr ⟨by norm_num; linarith [hbar1, hx0], by norm_num; linarith [hxα]⟩
  rw [hfl, Int.cast_zero, sub_zero, abs_of_nonneg hx0]

theorem alphaMod_eq_self {α x : ℝ} (hα : α ≤ 1) (hx0 : 0 ≤ x) (hxα : x < α) :
    alphaMod α x = x :=
  alphaMod_eq_self_of_lt_alphaBar (lt_of_le_of_lt hx0 hxα).le hα hx0
    (hxα.trans_le (le_alphaBar α))

theorem alphaMod_nonneg (α x : ℝ) : 0 ≤ alphaMod α x :=
  abs_nonneg _

theorem alphaMod_le_alphaBar (α x : ℝ) : alphaMod α x ≤ alphaBar α := by
  rw [alphaMod_def, abs_le]
  have hlo : (⌊x - alphaBar α + 1⌋ : ℝ) ≤ x - alphaBar α + 1 := Int.floor_le _
  have hhi : x - alphaBar α + 1 < (⌊x - alphaBar α + 1⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hbar : 1 / 2 ≤ alphaBar α := one_half_le_alphaBar α
  constructor <;> linarith

theorem alphaMod_mem_Icc_alphaBar (α x : ℝ) : alphaMod α x ∈ Icc (0 : ℝ) (alphaBar α) :=
  ⟨alphaMod_nonneg α x, alphaMod_le_alphaBar α x⟩

theorem alphaMod_lt_alphaBar_of_ne_half {α : ℝ} (hα : α ≠ 1 / 2) (x : ℝ) :
    alphaMod α x < alphaBar α := by
  rw [alphaMod_def, abs_lt]
  have hlo : (⌊x - alphaBar α + 1⌋ : ℝ) ≤ x - alphaBar α + 1 := Int.floor_le _
  have hhi : x - alphaBar α + 1 < (⌊x - alphaBar α + 1⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hbar : 1 / 2 < alphaBar α := by
    rcases lt_or_gt_of_ne hα with h | h
    · rw [alphaBar_of_le_half h.le]; linarith
    · rw [alphaBar_of_ge_half h.le]; exact h
  constructor <;> linarith

theorem alphaMod_lt_alphaBar_of_gt_half {α : ℝ} (hα : 1 / 2 < α) (x : ℝ) :
    alphaMod α x < alphaBar α :=
  alphaMod_lt_alphaBar_of_ne_half hα.ne' x

theorem alphaMod_lt_alphaBar_of_rat_irrational (q : ℚ) {x : ℝ} (hx : Irrational x) :
    alphaMod (q : ℝ) x < alphaBar (q : ℝ) := by
  rcases eq_or_ne (q : ℝ) (1 / 2) with hq | hq
  · refine lt_of_le_of_ne (alphaMod_le_alphaBar (q : ℝ) x) fun heq ↦ ?_
    have hirr : Irrational (alphaMod (q : ℝ) x) := by
      rw [alphaMod_def]
      have h1 : Irrational (x - (⌊x - alphaBar (q : ℝ) + 1⌋ : ℝ)) := hx.sub_intCast _
      rcases le_total 0 (x - (⌊x - alphaBar (q : ℝ) + 1⌋ : ℝ)) with h | h
      · rwa [abs_of_nonneg h]
      · rw [abs_of_neg (lt_of_le_of_ne h fun h0 ↦ h1.ne_zero h0)]
        exact h1.neg
    rw [heq, hq, alphaBar_half] at hirr
    exact absurd hirr (by simp)
  · exact alphaMod_lt_alphaBar_of_ne_half hq x

theorem alphaMod_mem_alphaInterval (α x : ℝ) : alphaMod α x ∈ alphaInterval α := by
  rw [alphaInterval_def]; split_ifs with h
  · refine ⟨alphaMod_nonneg α x, ?_⟩
    simpa [alphaBar_of_ge_half h.le] using alphaMod_lt_alphaBar_of_ne_half h.ne' x
  · exact alphaMod_mem_Icc_alphaBar α x

theorem alphaMod_le_of_mem_Icc {α : ℝ} (hα0 : 1 / 2 ≤ α) (x : ℝ) :
    alphaMod α x ≤ α := by
  simpa [alphaBar_of_ge_half hα0] using alphaMod_le_alphaBar α x

theorem alphaMod_mem_Icc {α : ℝ} (hα0 : 1 / 2 ≤ α) (x : ℝ) :
    alphaMod α x ∈ Icc (0 : ℝ) α :=
  ⟨alphaMod_nonneg α x, alphaMod_le_of_mem_Icc hα0 x⟩

theorem alphaMod_self {α : ℝ} (hα0 : 1 / 2 ≤ α) : alphaMod α α = |α - 1| := by
  rw [alphaMod_of_ge_half hα0, sub_self, zero_add, Int.floor_one, Int.cast_one]

theorem alphaMod_one_sub_self {α : ℝ} (hα0 : 1 / 2 ≤ α) (hα1 : α < 1) :
    alphaMod α (1 - α) = 1 - α := by
  rcases eq_or_lt_of_le hα0 with rfl | hgt
  · norm_num [alphaMod_self le_rfl]
  · exact alphaMod_eq_self hα1.le (by linarith [hα1]) (by linarith [hgt])

theorem alphaMod_one_sub_of_le_half {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) :
    alphaMod α (1 - α) = α := by
  rw [alphaMod_def, alphaBar_of_le_half hα1]
  have hsub : 1 - α - (1 - α) + 1 = 1 := by ring
  rw [hsub, Int.floor_one, Int.cast_one, show 1 - α - 1 = -α by ring, abs_neg, abs_of_nonneg hα0]

theorem alphaMod_one_sub_eq_of_lt_alphaBar {α x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1 - alphaBar α) : alphaMod α (1 - x) = x := by
  rw [alphaMod_def]
  have hbar_pos : 0 < alphaBar α := alphaBar_pos α
  have hfl : ⌊1 - x - alphaBar α + 1⌋ = 1 :=
    Int.floor_eq_iff.mpr ⟨by norm_num; linarith [hx1], by norm_num; linarith [hbar_pos, hx0]⟩
  rw [hfl, Int.cast_one, show 1 - x - 1 = -x by ring, abs_neg, abs_of_pos hx0]

theorem alphaMod_one_sub_eq_of_mem_Ioo {α x : ℝ} (hα0 : 1 / 2 ≤ α)
    (hx0 : 0 < x) (hx1 : x < 1 - α) :
    alphaMod α (1 - x) = x := by
  rw [alphaMod_of_ge_half hα0]
  have hfl : ⌊1 - x - α + 1⌋ = 1 :=
    Int.floor_eq_iff.mpr ⟨by norm_num; linarith [hx1], by norm_num; linarith [hα0, hx0]⟩
  rw [hfl, Int.cast_one, show 1 - x - 1 = -x by ring, abs_neg, abs_of_pos hx0]

/-- Nakada's $\alpha$-continued fraction map $A_\alpha : I_\alpha \to I_\alpha$
(`BCM.tex:211-214`). -/
noncomputable def alphaGaussMap (α x : ℝ) : ℝ :=
  if x = 0 then 0 else |x⁻¹ - (⌊x⁻¹ - α + 1⌋ : ℝ)|

theorem alphaGaussMap_def (α x : ℝ) :
    alphaGaussMap α x = if x = 0 then 0 else |x⁻¹ - (⌊x⁻¹ - α + 1⌋ : ℝ)| := by rfl

@[simp]
theorem alphaGaussMap_zero (α : ℝ) : alphaGaussMap α 0 = 0 := by
  simp [alphaGaussMap_def]

theorem alphaGaussMap_of_ne_zero {α x : ℝ} (hx : x ≠ 0) :
    alphaGaussMap α x = |x⁻¹ - (⌊x⁻¹ - α + 1⌋ : ℝ)| := by
  simp [alphaGaussMap_def, hx]

theorem alphaGaussMap_nonneg (α x : ℝ) : 0 ≤ alphaGaussMap α x := by
  rw [alphaGaussMap_def]; split_ifs
  · exact le_rfl
  · exact abs_nonneg _

theorem alphaGaussMap_le_alphaBar (α x : ℝ) : alphaGaussMap α x ≤ alphaBar α := by
  rw [alphaGaussMap_def]; split_ifs
  · exact (alphaBar_pos α).le
  · rw [abs_le]
    have hlo : (⌊x⁻¹ - α + 1⌋ : ℝ) ≤ x⁻¹ - α + 1 := Int.floor_le _
    have hhi : x⁻¹ - α + 1 < (⌊x⁻¹ - α + 1⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have h1 : α ≤ alphaBar α := le_alphaBar α
    have h2 : 1 - α ≤ alphaBar α := one_sub_le_alphaBar α
    constructor <;> linarith

theorem alphaGaussMap_mem_Icc_alphaBar (α x : ℝ) :
    alphaGaussMap α x ∈ Icc (0 : ℝ) (alphaBar α) :=
  ⟨alphaGaussMap_nonneg α x, alphaGaussMap_le_alphaBar α x⟩

theorem alphaGaussMap_le_of_mem_Icc {α : ℝ} (hα0 : 1 / 2 ≤ α) (x : ℝ) :
    alphaGaussMap α x ≤ α := by
  simpa [alphaBar_of_ge_half hα0] using alphaGaussMap_le_alphaBar α x

theorem alphaGaussMap_mem_Icc {α : ℝ} (hα0 : 1 / 2 ≤ α) (x : ℝ) :
    alphaGaussMap α x ∈ Icc (0 : ℝ) α :=
  ⟨alphaGaussMap_nonneg α x, alphaGaussMap_le_of_mem_Icc hα0 x⟩

theorem alphaGaussMap_lt_of_gt_half {α : ℝ} (hα0 : 1 / 2 < α) (x : ℝ) :
    alphaGaussMap α x < α := by
  rw [alphaGaussMap_def]; split_ifs
  · linarith [hα0]
  · rw [abs_lt]
    have hlo : (⌊x⁻¹ - α + 1⌋ : ℝ) ≤ x⁻¹ - α + 1 := Int.floor_le _
    have hhi : x⁻¹ - α + 1 < (⌊x⁻¹ - α + 1⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    constructor <;> linarith [hα0]

theorem alphaGaussMap_mem_alphaInterval (α x : ℝ) :
    alphaGaussMap α x ∈ alphaInterval α := by
  rw [alphaInterval_def]; split_ifs with h
  · exact ⟨alphaGaussMap_nonneg α x, alphaGaussMap_lt_of_gt_half h x⟩
  · exact alphaGaussMap_mem_Icc_alphaBar α x

/-- Irrationality is preserved by `alphaMod`. -/
theorem irrational_alphaMod {α x : ℝ} (hx : Irrational x) : Irrational (alphaMod α x) := by
  rw [alphaMod_def]
  have h1 : Irrational (x - (⌊x - alphaBar α + 1⌋ : ℝ)) := hx.sub_intCast _
  rcases le_total 0 (x - (⌊x - alphaBar α + 1⌋ : ℝ)) with h | h
  · rwa [abs_of_nonneg h]
  · rw [abs_of_neg (lt_of_le_of_ne h fun h0 ↦ h1.ne_zero h0)]
    exact h1.neg

/-- Irrationality is preserved by `alphaGaussMap`. -/
theorem irrational_alphaGaussMap {α x : ℝ} (hx : Irrational x) :
    Irrational (alphaGaussMap α x) := by
  rw [alphaGaussMap_of_ne_zero hx.ne_zero]
  have h1 : Irrational (x⁻¹ - (⌊x⁻¹ - α + 1⌋ : ℝ)) := hx.inv.sub_intCast _
  rcases le_total 0 (x⁻¹ - (⌊x⁻¹ - α + 1⌋ : ℝ)) with h | h
  · rwa [abs_of_nonneg h]
  · rw [abs_of_neg (lt_of_le_of_ne h fun h0 ↦ h1.ne_zero h0)]
    exact h1.neg

theorem alphaGaussMap_lt_of_irrational {α x : ℝ} (hα0 : 1 / 2 ≤ α)
    (hx : Irrational x) : alphaGaussMap α x < α := by
  rcases eq_or_lt_of_le hα0 with rfl | hgt
  · refine lt_of_le_of_ne (alphaGaussMap_le_of_mem_Icc le_rfl x) fun heq ↦ ?_
    have hirr : Irrational (alphaGaussMap (1 / 2) x) := irrational_alphaGaussMap hx
    rw [heq] at hirr
    exact absurd hirr (by simp)
  · exact alphaGaussMap_lt_of_gt_half hgt x

theorem alphaGaussMap_lt_alphaBar_of_rat_irrational (q : ℚ) {x : ℝ} (hx : Irrational x) :
    alphaGaussMap (q : ℝ) x < alphaBar (q : ℝ) := by
  refine lt_of_le_of_ne (alphaGaussMap_le_alphaBar (q : ℝ) x) fun heq ↦ ?_
  have hirr : Irrational (alphaGaussMap (q : ℝ) x) := irrational_alphaGaussMap hx
  rw [heq] at hirr
  rcases le_total (q : ℝ) (1 / 2) with hq | hq
  · rw [alphaBar_of_le_half hq] at hirr
    have hrat : (1 - (q : ℝ)) = ((1 - q : ℚ) : ℝ) := by push_cast; ring
    rw [hrat] at hirr; exact absurd hirr (by simp)
  · rw [alphaBar_of_ge_half hq] at hirr; exact absurd hirr (by simp)

/-- At $\alpha = 1$, `alphaGaussMap 1` coincides on $[0, 1]$ with `GenContFract.gaussMap`. -/
theorem alphaGaussMap_one_eq_gaussMap {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    alphaGaussMap 1 x = GenContFract.gaussMap x := by
  by_cases h0 : x = 0
  · subst h0; simp [GenContFract.gaussMap_zero]
  · rw [alphaGaussMap_of_ne_zero h0, GenContFract.gaussMap_eq_fract_inv]
    have hinv : 1 ≤ x⁻¹ := (one_le_inv₀ (lt_of_le_of_ne hx0 (Ne.symm h0))).mpr hx1
    have hfl : (⌊x⁻¹⌋ : ℝ) ≤ x⁻¹ := Int.floor_le _
    simp only [sub_add_cancel, Int.fract, abs_of_nonneg (sub_nonneg.mpr hfl)]

theorem alphaGaussMap_goldenInv {α : ℝ} (hα0 : goldenInv < α) (hα1 : α ≤ 1) :
    alphaGaussMap α goldenInv = goldenInv := by
  rw [alphaGaussMap_of_ne_zero goldenInv_pos.ne', ← goldenVal_eq_inv_goldenInv,
    goldenVal_eq_one_add_goldenInv]
  have hfl : ⌊1 + goldenInv - α + 1⌋ = 1 :=
    Int.floor_eq_iff.mpr ⟨by norm_num; linarith [hα1, goldenInv_pos], by norm_num; linarith [hα0]⟩
  rw [hfl, Int.cast_one, add_sub_cancel_left, abs_of_pos goldenInv_pos]

theorem alphaGaussMap_silverInv {α : ℝ} (hα0 : silverInv < α) (hα1 : α < goldenInv) :
    alphaGaussMap α silverInv = silverInv := by
  rw [alphaGaussMap_of_ne_zero silverInv_pos.ne', ← silverVal_eq_inv_silverInv,
    silverVal_eq_two_add_silverInv]
  have hfl : ⌊2 + silverInv - α + 1⌋ = 2 :=
    Int.floor_eq_iff.mpr ⟨by norm_num; linarith [hα1, goldenInv_lt_one, silverInv_pos],
      by norm_num; linarith [hα0]⟩
  rw [hfl, Int.cast_ofNat, add_sub_cancel_left, abs_of_pos silverInv_pos]

/-- The $\alpha$-continued fraction orbit $x_n$ starting at $x_0 = \mathrm{alphaMod}\ \alpha\ x$. -/
noncomputable def alphaOrbit (α x : ℝ) : ℕ → ℝ
  | 0 => alphaMod α x
  | n + 1 => alphaGaussMap α (alphaOrbit α x n)

theorem alphaOrbit_def (α x : ℝ) (n : ℕ) :
    alphaOrbit α x n = match n with
      | 0 => alphaMod α x
      | k + 1 => alphaGaussMap α (alphaOrbit α x k) := by
  cases n <;> rfl

@[simp]
theorem alphaOrbit_zero (α x : ℝ) : alphaOrbit α x 0 = alphaMod α x := by rfl

@[simp]
theorem alphaOrbit_succ (α x : ℝ) (n : ℕ) :
    alphaOrbit α x (n + 1) = alphaGaussMap α (alphaOrbit α x n) := by rfl

theorem alphaOrbit_eq_iterate_of_lt_alphaBar {α x : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hx0 : 0 ≤ x) (hxα : x < alphaBar α) (n : ℕ) :
    alphaOrbit α x n = (alphaGaussMap α)^[n] x := by
  induction n with
  | zero => exact alphaMod_eq_self_of_lt_alphaBar hα0 hα1 hx0 hxα
  | succ n ih => rw [alphaOrbit_succ, Function.iterate_succ_apply', ih]

theorem alphaOrbit_eq_iterate {α x : ℝ} (hα : α ≤ 1) (hx0 : 0 ≤ x) (hxα : x < α) (n : ℕ) :
    alphaOrbit α x n = (alphaGaussMap α)^[n] x :=
  alphaOrbit_eq_iterate_of_lt_alphaBar (lt_of_le_of_lt hx0 hxα).le hα hx0
    (hxα.trans_le (le_alphaBar α)) n

theorem alphaOrbit_nonneg (α x : ℝ) (n : ℕ) : 0 ≤ alphaOrbit α x n := by
  cases n with
  | zero => exact alphaMod_nonneg α x
  | succ n => exact alphaGaussMap_nonneg α _

theorem alphaOrbit_le_alphaBar (α x : ℝ) (n : ℕ) : alphaOrbit α x n ≤ alphaBar α := by
  cases n with
  | zero => exact alphaMod_le_alphaBar α x
  | succ n => exact alphaGaussMap_le_alphaBar α _

theorem alphaOrbit_mem_Icc_alphaBar (α x : ℝ) (n : ℕ) :
    alphaOrbit α x n ∈ Icc (0 : ℝ) (alphaBar α) :=
  ⟨alphaOrbit_nonneg α x n, alphaOrbit_le_alphaBar α x n⟩

theorem alphaOrbit_mem_alphaInterval (α x : ℝ) (n : ℕ) :
    alphaOrbit α x n ∈ alphaInterval α := by
  cases n with
  | zero => exact alphaMod_mem_alphaInterval α x
  | succ n => exact alphaGaussMap_mem_alphaInterval α _

theorem alphaOrbit_mem_Icc {α : ℝ} (hα0 : 1 / 2 ≤ α) (x : ℝ) (n : ℕ) :
    alphaOrbit α x n ∈ Icc (0 : ℝ) α := by
  simpa [alphaBar_of_ge_half hα0] using alphaOrbit_mem_Icc_alphaBar α x n

/-- Irrationality is preserved along the entire `alphaOrbit`. -/
theorem irrational_alphaOrbit {α x : ℝ} (hx : Irrational x) (n : ℕ) :
    Irrational (alphaOrbit α x n) := by
  induction n with
  | zero => exact irrational_alphaMod hx
  | succ n ih => exact irrational_alphaGaussMap ih

theorem alphaOrbit_pos_of_irrational {α x : ℝ} (hx : Irrational x) (n : ℕ) :
    0 < alphaOrbit α x n :=
  lt_of_le_of_ne (alphaOrbit_nonneg α x n) (Ne.symm (irrational_alphaOrbit hx n).ne_zero)

theorem alphaOrbit_lt_alphaBar_of_rat_irrational (q : ℚ) {x : ℝ} (hx : Irrational x) (n : ℕ) :
    alphaOrbit (q : ℝ) x n < alphaBar (q : ℝ) := by
  cases n with
  | zero => exact alphaMod_lt_alphaBar_of_rat_irrational q hx
  | succ n => exact alphaGaussMap_lt_alphaBar_of_rat_irrational q (irrational_alphaOrbit hx n)

theorem alphaOrbit_add_intCast (α x : ℝ) (k : ℤ) (n : ℕ) :
    alphaOrbit α (x + k) n = alphaOrbit α x n := by
  induction n with
  | zero => exact alphaMod_add_intCast α x k
  | succ n ih => simp [ih]

/-- The $n$-th integer partial quotient $a_n$ of the $\alpha$-expansion of $x$
(`BCM.tex:338-341`). -/
noncomputable def alphaDigit (α x : ℝ) : ℕ → ℤ
  | 0 => ⌊x - alphaBar α + 1⌋
  | k + 1 => if alphaOrbit α x k = 0 then 0 else ⌊(alphaOrbit α x k)⁻¹ - α + 1⌋

theorem alphaDigit_def (α x : ℝ) (n : ℕ) :
    alphaDigit α x n = match n with
      | 0 => ⌊x - alphaBar α + 1⌋
      | k + 1 => if alphaOrbit α x k = 0 then 0 else ⌊(alphaOrbit α x k)⁻¹ - α + 1⌋ := by
  cases n <;> rfl

@[simp]
theorem alphaDigit_zero (α x : ℝ) : alphaDigit α x 0 = ⌊x - alphaBar α + 1⌋ := by rfl

theorem alphaDigit_zero_of_ge_half {α : ℝ} (hα : 1 / 2 ≤ α) (x : ℝ) :
    alphaDigit α x 0 = ⌊x - α + 1⌋ := by
  rw [alphaDigit_zero, alphaBar_of_ge_half hα]

@[simp]
theorem alphaDigit_succ (α x : ℝ) (k : ℕ) :
    alphaDigit α x (k + 1) =
      if alphaOrbit α x k = 0 then 0 else ⌊(alphaOrbit α x k)⁻¹ - α + 1⌋ := by rfl

/-- The $n$-th sign $\epsilon_n \in \{1, -1\}$ of the $\alpha$-expansion of $x$. -/
noncomputable def alphaSign (α x : ℝ) : ℕ → ℤ
  | 0 => if (alphaDigit α x 0 : ℝ) ≤ x then 1 else -1
  | k + 1 =>
    if alphaOrbit α x k = 0 then 1
    else if (alphaDigit α x (k + 1) : ℝ) ≤ (alphaOrbit α x k)⁻¹ then 1 else -1

theorem alphaSign_def (α x : ℝ) (n : ℕ) :
    alphaSign α x n = match n with
      | 0 => if (alphaDigit α x 0 : ℝ) ≤ x then 1 else -1
      | k + 1 =>
        if alphaOrbit α x k = 0 then 1
        else if (alphaDigit α x (k + 1) : ℝ) ≤ (alphaOrbit α x k)⁻¹ then 1 else -1 := by
  cases n <;> rfl

@[simp]
theorem alphaSign_zero (α x : ℝ) :
    alphaSign α x 0 = if (alphaDigit α x 0 : ℝ) ≤ x then 1 else -1 := by rfl

@[simp]
theorem alphaSign_succ (α x : ℝ) (k : ℕ) :
    alphaSign α x (k + 1) =
      if alphaOrbit α x k = 0 then 1
      else if (alphaDigit α x (k + 1) : ℝ) ≤ (alphaOrbit α x k)⁻¹ then 1 else -1 := by rfl

theorem alphaSign_sq (α x : ℝ) (n : ℕ) : (alphaSign α x n : ℝ) ^ 2 = 1 := by
  cases n with
  | zero => simp only [alphaSign_zero]; split_ifs <;> norm_num
  | succ k => simp only [alphaSign_succ]; split_ifs <;> norm_num

theorem alphaSign_ne_zero (α x : ℝ) (n : ℕ) : alphaSign α x n ≠ 0 := by
  cases n with
  | zero => simp only [alphaSign_zero]; split_ifs <;> decide
  | succ k => simp only [alphaSign_succ]; split_ifs <;> decide

theorem eq_alphaDigit_zero_add_sign_mul_orbit (α x : ℝ) :
    x = (alphaDigit α x 0 : ℝ) + (alphaSign α x 0 : ℝ) * alphaOrbit α x 0 := by
  rw [alphaOrbit_zero, alphaMod_def, alphaSign_zero, alphaDigit_zero]
  split_ifs with h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]; push_cast; ring
  · push Not at h
    rw [abs_of_neg (sub_neg.mpr h)]; push_cast; ring

theorem inv_alphaOrbit_eq_digit_add_sign_mul {α x : ℝ} {k : ℕ} (hk : alphaOrbit α x k ≠ 0) :
    (alphaOrbit α x k)⁻¹ =
      (alphaDigit α x (k + 1) : ℝ) + (alphaSign α x (k + 1) : ℝ) * alphaOrbit α x (k + 1) := by
  rw [alphaOrbit_succ, alphaGaussMap_of_ne_zero hk]
  simp only [alphaSign_succ, alphaDigit_succ, hk, ↓reduceIte]
  split_ifs with h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]; push_cast; ring
  · push Not at h
    rw [abs_of_neg (sub_neg.mpr h)]; push_cast; ring

theorem one_le_alphaDigit_succ {α x : ℝ} (hα1 : α ≤ 1) {k : ℕ}
    (hk0 : 0 < alphaOrbit α x k) (hkα : alphaOrbit α x k ≤ α) :
    1 ≤ alphaDigit α x (k + 1) := by
  simp only [alphaDigit_succ, hk0.ne', ↓reduceIte, Int.le_floor]
  have hinv : 1 ≤ (alphaOrbit α x k)⁻¹ :=
    le_trans ((one_le_inv₀ (lt_of_lt_of_le hk0 hkα)).mpr hα1) (inv_anti₀ hk0 hkα)
  push_cast; linarith

theorem one_le_alphaDigit_succ_of_le_alphaBar {α x : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {k : ℕ}
    (hk0 : 0 < alphaOrbit α x k) :
    1 ≤ alphaDigit α x (k + 1) := by
  simp only [alphaDigit_succ, hk0.ne', ↓reduceIte, Int.le_floor]
  have hle1 : alphaOrbit α x k ≤ 1 :=
    (alphaOrbit_le_alphaBar α x k).trans (alphaBar_le_one hα0 hα1)
  have hinv : 1 ≤ (alphaOrbit α x k)⁻¹ := (one_le_inv₀ hk0).mpr hle1
  push_cast; linarith

theorem two_le_alphaDigit_succ_of_le_half {α x : ℝ} (hα : α ≤ 1 / 2) {k : ℕ}
    (hk0 : 0 < alphaOrbit α x k) (hkα : alphaOrbit α x k ≤ α) :
    2 ≤ alphaDigit α x (k + 1) := by
  simp only [alphaDigit_succ, hk0.ne', ↓reduceIte, Int.le_floor]
  have hinv : 2 ≤ (alphaOrbit α x k)⁻¹ := by
    have h1 : (2 : ℝ) ≤ α⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) (lt_of_lt_of_le hk0 hkα)]; linarith
    exact h1.trans (inv_anti₀ hk0 hkα)
  push_cast; linarith

theorem two_le_alphaDigit_succ_of_alpha_le_half {α x : ℝ} (hα : α ≤ 1 / 2) {k : ℕ}
    (hk0 : 0 < alphaOrbit α x k) :
    2 ≤ alphaDigit α x (k + 1) := by
  simp only [alphaDigit_succ, hk0.ne', ↓reduceIte, Int.le_floor]
  have h1α : 0 < 1 - α := by linarith
  have hle : alphaOrbit α x k ≤ 1 - α := by
    simpa [alphaBar_of_le_half hα] using alphaOrbit_le_alphaBar α x k
  have hinv : (1 - α)⁻¹ ≤ (alphaOrbit α x k)⁻¹ := inv_anti₀ hk0 hle
  have hadd : 1 + α ≤ (1 - α)⁻¹ := by
    rw [← one_div, le_div_iff₀ h1α]
    nlinarith [sq_nonneg α]
  push_cast; linarith

end AlphaDynamics

/-! ### Orbit Products $\beta_n$ and Recursive Convergents $p_n, q_n$ -/

section ConvergentsAndBeta

/-- Orbit product $\beta_{n-1}(x) = \prod_{i=0}^{n-1} x_i$, with `alphaBeta α x 0 = 1`
($\beta_{-1} = 1$). -/
noncomputable def alphaBeta (α x : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => alphaBeta α x n * alphaOrbit α x n

theorem alphaBeta_def (α x : ℝ) (n : ℕ) :
    alphaBeta α x n = match n with
      | 0 => 1
      | k + 1 => alphaBeta α x k * alphaOrbit α x k := by
  cases n <;> rfl

@[simp]
theorem alphaBeta_zero (α x : ℝ) : alphaBeta α x 0 = 1 := by rfl

@[simp]
theorem alphaBeta_succ (α x : ℝ) (n : ℕ) :
    alphaBeta α x (n + 1) = alphaBeta α x n * alphaOrbit α x n := by rfl

theorem alphaBeta_nonneg (α x : ℝ) (n : ℕ) : 0 ≤ alphaBeta α x n := by
  induction n with
  | zero => exact zero_le_one
  | succ n ih => exact mul_nonneg ih (alphaOrbit_nonneg α x n)

theorem alphaBeta_pos_of_orbit_ne_zero {α x : ℝ} {n : ℕ}
    (h : ∀ k < n, alphaOrbit α x k ≠ 0) : 0 < alphaBeta α x n := by
  induction n with
  | zero => exact zero_lt_one
  | succ n ih =>
    rw [alphaBeta_succ]
    exact mul_pos (ih fun k hk ↦ h k (Nat.lt_succ_of_lt hk))
      (lt_of_le_of_ne (alphaOrbit_nonneg α x n) (Ne.symm (h n (Nat.lt_succ_self n))))

theorem alphaBeta_add_intCast (α x : ℝ) (k : ℤ) (n : ℕ) :
    alphaBeta α (x + k) n = alphaBeta α x n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih, alphaOrbit_add_intCast]

/-- Recursive pair `(p_{n-1}, q_{n-1})` of $\alpha$-convergent numerators and denominators,
indexed so that `0` corresponds to `(p_{-1}, q_{-1}) = (1, 0)` and `n + 1` to `(p_n, q_n)`. -/
noncomputable def alphaConvPair (α x : ℝ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | 1 => (alphaDigit α x 0, 1)
  | n + 2 =>
    let cur := alphaConvPair α x (n + 1)
    let prev := alphaConvPair α x n
    (alphaDigit α x (n + 1) * cur.1 + alphaSign α x n * prev.1,
     alphaDigit α x (n + 1) * cur.2 + alphaSign α x n * prev.2)

theorem alphaConvPair_def (α x : ℝ) (n : ℕ) :
    alphaConvPair α x n = match n with
      | 0 => (1, 0)
      | 1 => (alphaDigit α x 0, 1)
      | m + 2 =>
        let cur := alphaConvPair α x (m + 1)
        let prev := alphaConvPair α x m
        (alphaDigit α x (m + 1) * cur.1 + alphaSign α x m * prev.1,
         alphaDigit α x (m + 1) * cur.2 + alphaSign α x m * prev.2) := by
  cases n with | zero => rfl | succ m => cases m <;> rfl

/-- The $n$-th $\alpha$-convergent numerator $p_n$ (`n ≥ 0`). -/
noncomputable def alphaNumSeq (α x : ℝ) (n : ℕ) : ℤ :=
  (alphaConvPair α x (n + 1)).1

theorem alphaNumSeq_def (α x : ℝ) (n : ℕ) :
    alphaNumSeq α x n = (alphaConvPair α x (n + 1)).1 := by rfl

/-- The $n$-th $\alpha$-convergent denominator $q_n$ (`n ≥ 0`). -/
noncomputable def alphaDenSeq (α x : ℝ) (n : ℕ) : ℤ :=
  (alphaConvPair α x (n + 1)).2

theorem alphaDenSeq_def (α x : ℝ) (n : ℕ) :
    alphaDenSeq α x n = (alphaConvPair α x (n + 1)).2 := by rfl

/-- $0$-safe predecessor numerator $p_{n-1}$, with `alphaNumPrev α x 0 = 1` ($p_{-1} = 1$). -/
noncomputable def alphaNumPrev (α x : ℝ) (n : ℕ) : ℤ :=
  (alphaConvPair α x n).1

theorem alphaNumPrev_def (α x : ℝ) (n : ℕ) :
    alphaNumPrev α x n = (alphaConvPair α x n).1 := by rfl

/-- $0$-safe predecessor denominator $q_{n-1}$, with `alphaDenPrev α x 0 = 0` ($q_{-1} = 0$). -/
noncomputable def alphaDenPrev (α x : ℝ) (n : ℕ) : ℤ :=
  (alphaConvPair α x n).2

theorem alphaDenPrev_def (α x : ℝ) (n : ℕ) :
    alphaDenPrev α x n = (alphaConvPair α x n).2 := by rfl

@[simp]
theorem alphaNumPrev_zero (α x : ℝ) : alphaNumPrev α x 0 = 1 := by rfl

@[simp]
theorem alphaDenPrev_zero (α x : ℝ) : alphaDenPrev α x 0 = 0 := by rfl

@[simp]
theorem alphaNumPrev_succ (α x : ℝ) (n : ℕ) :
    alphaNumPrev α x (n + 1) = alphaNumSeq α x n := by rfl

@[simp]
theorem alphaDenPrev_succ (α x : ℝ) (n : ℕ) :
    alphaDenPrev α x (n + 1) = alphaDenSeq α x n := by rfl

@[simp]
theorem alphaNumSeq_zero (α x : ℝ) : alphaNumSeq α x 0 = alphaDigit α x 0 := by rfl

@[simp]
theorem alphaDenSeq_zero (α x : ℝ) : alphaDenSeq α x 0 = 1 := by rfl

theorem alphaNumSeq_succ (α x : ℝ) (n : ℕ) :
    alphaNumSeq α x (n + 1) =
      alphaDigit α x (n + 1) * alphaNumSeq α x n + alphaSign α x n * alphaNumPrev α x n := by rfl

theorem alphaDenSeq_succ (α x : ℝ) (n : ℕ) :
    alphaDenSeq α x (n + 1) =
      alphaDigit α x (n + 1) * alphaDenSeq α x n + alphaSign α x n * alphaDenPrev α x n := by rfl

/-- Determinant identity $q_n p_{n-1} - p_n q_{n-1} = (-1)^n \prod_{i < n} \epsilon_i$. -/
theorem alphaDenSeq_mul_numPrev_sub (α x : ℝ) (n : ℕ) :
    alphaDenSeq α x n * alphaNumPrev α x n - alphaNumSeq α x n * alphaDenPrev α x n =
      (-1 : ℤ) ^ n * ∏ i ∈ Finset.range n, alphaSign α x i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [alphaDenSeq_succ, alphaNumSeq_succ, alphaNumPrev_succ, alphaDenPrev_succ,
      Finset.prod_range_succ, pow_succ]
    linear_combination -alphaSign α x n * ih

/-- Möbius representation
$x = (p_n + p_{n-1} \epsilon_n x_n) / (q_n + q_{n-1} \epsilon_n x_n)$. -/
theorem eq_alpha_mobius {α x : ℝ} {n : ℕ}
    (hden : (alphaDenSeq α x n : ℝ) +
      (alphaDenPrev α x n : ℝ) * (alphaSign α x n : ℝ) * alphaOrbit α x n ≠ 0)
    (horb : ∀ k < n, alphaOrbit α x k ≠ 0) :
    x = ((alphaNumSeq α x n : ℝ) +
          (alphaNumPrev α x n : ℝ) * (alphaSign α x n : ℝ) * alphaOrbit α x n) /
        ((alphaDenSeq α x n : ℝ) +
          (alphaDenPrev α x n : ℝ) * (alphaSign α x n : ℝ) * alphaOrbit α x n) := by
  induction n with
  | zero =>
    simp only [alphaNumSeq_zero, alphaNumPrev_zero, alphaDenSeq_zero, alphaDenPrev_zero,
      Int.cast_one, Int.cast_zero, zero_mul, add_zero, div_one, one_mul]
    exact eq_alphaDigit_zero_add_sign_mul_orbit α x
  | succ n ih =>
    have hn_ne : alphaOrbit α x n ≠ 0 := horb n (Nat.lt_succ_self n)
    have hstep := inv_alphaOrbit_eq_digit_add_sign_mul hn_ne
    have hden_prev : (alphaDenSeq α x n : ℝ) +
        (alphaDenPrev α x n : ℝ) * (alphaSign α x n : ℝ) * alphaOrbit α x n ≠ 0 := by
      intro h0
      apply hden
      rw [alphaDenSeq_succ, alphaDenPrev_succ]
      push_cast
      have hmul : (alphaOrbit α x n)⁻¹ *
          ((alphaDenSeq α x n : ℝ) +
            (alphaDenPrev α x n : ℝ) * (alphaSign α x n : ℝ) * alphaOrbit α x n) =
          (alphaDigit α x (n + 1) : ℝ) * (alphaDenSeq α x n : ℝ) +
            (alphaSign α x n : ℝ) * (alphaDenPrev α x n : ℝ) +
            (alphaDenSeq α x n : ℝ) *
              (alphaSign α x (n + 1) : ℝ) * alphaOrbit α x (n + 1) := by
        calc
          (alphaOrbit α x n)⁻¹ *
              ((alphaDenSeq α x n : ℝ) +
                (alphaDenPrev α x n : ℝ) * (alphaSign α x n : ℝ) * alphaOrbit α x n) =
              (alphaOrbit α x n)⁻¹ * (alphaDenSeq α x n : ℝ) +
                (alphaDenPrev α x n : ℝ) * (alphaSign α x n : ℝ) *
                  ((alphaOrbit α x n)⁻¹ * alphaOrbit α x n) := by ring
          _ = ((alphaDigit α x (n + 1) : ℝ) +
                (alphaSign α x (n + 1) : ℝ) * alphaOrbit α x (n + 1)) *
                (alphaDenSeq α x n : ℝ) +
                (alphaDenPrev α x n : ℝ) * (alphaSign α x n : ℝ) * 1 := by
              rw [← hstep, inv_mul_cancel₀ hn_ne]
          _ = _ := by ring
      rw [h0, mul_zero] at hmul
      exact hmul.symm
    have hden' : (alphaDigit α x (n + 1) : ℝ) * (alphaDenSeq α x n : ℝ) +
        (alphaSign α x n : ℝ) * (alphaDenPrev α x n : ℝ) +
        (alphaDenSeq α x n : ℝ) *
          (alphaSign α x (n + 1) : ℝ) * alphaOrbit α x (n + 1) ≠ 0 := by
      simpa [alphaDenSeq_succ, alphaDenPrev_succ] using hden
    nth_rw 1 [ih hden_prev fun k hk ↦ horb k (Nat.lt_succ_of_lt hk)]
    rw [alphaNumSeq_succ, alphaNumPrev_succ, alphaDenSeq_succ, alphaDenPrev_succ]
    push_cast
    rw [div_eq_div_iff hden_prev hden']
    have horb_id : alphaOrbit α x n *
        ((alphaDigit α x (n + 1) : ℝ) +
          (alphaSign α x (n + 1) : ℝ) * alphaOrbit α x (n + 1)) = 1 := by
      rw [← hstep, mul_inv_cancel₀ hn_ne]
    linear_combination
      ((alphaNumPrev α x n : ℝ) * (alphaDenSeq α x n : ℝ) -
        (alphaDenPrev α x n : ℝ) * (alphaNumSeq α x n : ℝ)) *
        (alphaSign α x n : ℝ) * horb_id

/-- Identity $\beta_n (q_n + q_{n-1} \epsilon_n x_n) = x_n$. -/
theorem alphaBeta_mul_den_eq_orbit {α x : ℝ} {n : ℕ}
    (horb : ∀ k < n, alphaOrbit α x k ≠ 0) :
    alphaBeta α x (n + 1) *
      ((alphaDenSeq α x n : ℝ) +
        (alphaDenPrev α x n : ℝ) * (alphaSign α x n : ℝ) * alphaOrbit α x n) =
      alphaOrbit α x n := by
  induction n with
  | zero =>
    simp [alphaBeta_succ, alphaBeta_zero]
  | succ n ih =>
    have hn_ne : alphaOrbit α x n ≠ 0 := horb n (Nat.lt_succ_self n)
    have hstep := inv_alphaOrbit_eq_digit_add_sign_mul hn_ne
    have hih := ih fun k hk ↦ horb k (Nat.lt_succ_of_lt hk)
    rw [alphaBeta_succ, alphaDenSeq_succ, alphaDenPrev_succ]
    push_cast
    have hred : alphaBeta α x (n + 1) * (alphaDenSeq α x n : ℝ) *
        ((alphaDigit α x (n + 1) : ℝ) +
          (alphaSign α x (n + 1) : ℝ) * alphaOrbit α x (n + 1)) +
        alphaBeta α x (n + 1) * (alphaSign α x n : ℝ) * (alphaDenPrev α x n : ℝ) =
        (alphaOrbit α x n)⁻¹ * (alphaBeta α x (n + 1) *
          ((alphaDenSeq α x n : ℝ) +
            (alphaDenPrev α x n : ℝ) * (alphaSign α x n : ℝ) * alphaOrbit α x n)) := by
      rw [← hstep]
      field_simp [hn_ne]
    calc
      alphaBeta α x (n + 1) * alphaOrbit α x (n + 1) *
          ((alphaDigit α x (n + 1) : ℝ) * (alphaDenSeq α x n : ℝ) +
            (alphaSign α x n : ℝ) * (alphaDenPrev α x n : ℝ) +
            (alphaDenSeq α x n : ℝ) *
              (alphaSign α x (n + 1) : ℝ) * alphaOrbit α x (n + 1)) =
          alphaOrbit α x (n + 1) *
            (alphaBeta α x (n + 1) * (alphaDenSeq α x n : ℝ) *
              ((alphaDigit α x (n + 1) : ℝ) +
                (alphaSign α x (n + 1) : ℝ) * alphaOrbit α x (n + 1)) +
              alphaBeta α x (n + 1) * (alphaSign α x n : ℝ) * (alphaDenPrev α x n : ℝ)) := by
        ring
      _ = alphaOrbit α x (n + 1) *
            ((alphaOrbit α x n)⁻¹ * (alphaBeta α x (n + 1) *
              ((alphaDenSeq α x n : ℝ) +
                (alphaDenPrev α x n : ℝ) * (alphaSign α x n : ℝ) * alphaOrbit α x n))) := by
        rw [hred]
      _ = alphaOrbit α x (n + 1) * ((alphaOrbit α x n)⁻¹ * alphaOrbit α x n) := by rw [hih]
      _ = alphaOrbit α x (n + 1) := by rw [inv_mul_cancel₀ hn_ne, mul_one]

/-- Identity `\eqref{betan}`: $\beta_n(x) = |q_n x - p_n|$ when
$q_n + q_{n-1} \epsilon_n x_n > 0$. -/
theorem alphaBeta_succ_eq_abs_sub {α x : ℝ} {n : ℕ}
    (hden : 0 < (alphaDenSeq α x n : ℝ) +
      (alphaDenPrev α x n : ℝ) * (alphaSign α x n : ℝ) * alphaOrbit α x n)
    (horb : ∀ k < n, alphaOrbit α x k ≠ 0) :
    alphaBeta α x (n + 1) = |(alphaDenSeq α x n : ℝ) * x - (alphaNumSeq α x n : ℝ)| := by
  have hmob := eq_alpha_mobius hden.ne' horb
  have hcas : (alphaDenSeq α x n : ℝ) * (alphaNumPrev α x n : ℝ) -
      (alphaNumSeq α x n : ℝ) * (alphaDenPrev α x n : ℝ) =
      (-1 : ℝ) ^ n * ∏ i ∈ Finset.range n, (alphaSign α x i : ℝ) := by
    exact_mod_cast alphaDenSeq_mul_numPrev_sub α x n
  set numX : ℝ := (alphaNumSeq α x n : ℝ) +
    (alphaNumPrev α x n : ℝ) * (alphaSign α x n : ℝ) * alphaOrbit α x n
  set denX : ℝ := (alphaDenSeq α x n : ℝ) +
    (alphaDenPrev α x n : ℝ) * (alphaSign α x n : ℝ) * alphaOrbit α x n
  have hden_ne : denX ≠ 0 := hden.ne'
  have hsub : (alphaDenSeq α x n : ℝ) * x - (alphaNumSeq α x n : ℝ) =
      ((-1 : ℝ) ^ n * ∏ i ∈ Finset.range (n + 1), (alphaSign α x i : ℝ)) *
        alphaOrbit α x n / denX := by
    rw [show (alphaDenSeq α x n : ℝ) * x - (alphaNumSeq α x n : ℝ) =
      (alphaDenSeq α x n : ℝ) * (numX / denX) - (alphaNumSeq α x n : ℝ) by rw [hmob]]
    rw [Finset.prod_range_succ]
    field_simp [hden_ne]
    dsimp only [numX, denX]
    linear_combination (alphaSign α x n : ℝ) * alphaOrbit α x n * hcas
  have habs_sign : |(-1 : ℝ) ^ n * ∏ i ∈ Finset.range (n + 1), (alphaSign α x i : ℝ)| = 1 := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Finset.abs_prod]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    cases i with
    | zero => simp only [alphaSign_zero]; split_ifs <;> norm_num
    | succ k => simp only [alphaSign_succ]; split_ifs <;> norm_num
  rw [hsub, abs_div, abs_mul, habs_sign, one_mul, abs_of_nonneg (alphaOrbit_nonneg α x n),
    abs_of_pos hden, eq_div_iff hden_ne]
  exact alphaBeta_mul_den_eq_orbit horb

end ConvergentsAndBeta

/-! ### Partial Sums and Generalized $\alpha$-Brjuno Functions -/

section BrjunoFunctions

/-- Partial sum $B_\alpha^{(K)}(x) = \sum_{j=0}^{K} \beta_{j-1}(x) \log(1 / x_j)$ (`\eqref{PS}`). -/
noncomputable def brjunoPartialSum (α x : ℝ) (K : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (K + 1), alphaBeta α x j * Real.log (1 / alphaOrbit α x j)

theorem brjunoPartialSum_def (α x : ℝ) (K : ℕ) :
    brjunoPartialSum α x K =
      ∑ j ∈ Finset.range (K + 1), alphaBeta α x j * Real.log (1 / alphaOrbit α x j) := by rfl

@[simp]
theorem brjunoPartialSum_zero (α x : ℝ) :
    brjunoPartialSum α x 0 = Real.log (1 / alphaOrbit α x 0) := by
  simp [brjunoPartialSum_def]

theorem brjunoPartialSum_succ (α x : ℝ) (K : ℕ) :
    brjunoPartialSum α x (K + 1) =
      brjunoPartialSum α x K +
        alphaBeta α x (K + 1) * Real.log (1 / alphaOrbit α x (K + 1)) := by
  rw [brjunoPartialSum_def, brjunoPartialSum_def, Finset.sum_range_succ]

/-- The $\alpha$-Brjuno function $B_\alpha : \mathbb{R} \to \mathbb{R}_{\ge 0}^\infty$
(`\eqref{aBFun}`), equal to $\top$ on $\mathbb{Q}$ and
$\sum_{j=0}^\infty \beta_{j-1}(x) \log(1/x_j)$ for $x \in \mathbb{R} \setminus \mathbb{Q}$. -/
noncomputable def brjunoFun (α x : ℝ) : ℝ≥0∞ :=
  @ite ℝ≥0∞ (Irrational x) (Classical.propDecidable (Irrational x))
    (∑' j : ℕ, ENNReal.ofReal (alphaBeta α x j * Real.log (1 / alphaOrbit α x j))) ⊤

theorem brjunoFun_def (α x : ℝ) :
    brjunoFun α x =
      @ite ℝ≥0∞ (Irrational x) (Classical.propDecidable (Irrational x))
        (∑' j : ℕ, ENNReal.ofReal (alphaBeta α x j * Real.log (1 / alphaOrbit α x j))) ⊤ := by
  rfl

@[simp]
theorem brjunoFun_of_not_irrational {α x : ℝ} (hx : ¬ Irrational x) :
    brjunoFun α x = ⊤ := by
  simp [brjunoFun_def, hx]

theorem brjunoFun_rat (α : ℝ) (q : ℚ) : brjunoFun α q = ⊤ :=
  brjunoFun_of_not_irrational (Rat.not_irrational q)

theorem brjunoFun_zero (α : ℝ) : brjunoFun α 0 = ⊤ := by
  simp

theorem brjunoFun_one (α : ℝ) : brjunoFun α 1 = ⊤ := by
  simp

theorem brjunoFun_of_irrational {α x : ℝ} (hx : Irrational x) :
    brjunoFun α x =
      ∑' j : ℕ, ENNReal.ofReal (alphaBeta α x j * Real.log (1 / alphaOrbit α x j)) := by
  simp [brjunoFun_def, hx]

/-- Generalized Brjuno function
$B_{\alpha, \nu, u}(x) = \sum_{j=0}^\infty \beta_{j-1}^\nu(x) u(x_j)$ (`\eqref{GBF}`). -/
noncomputable def genBrjunoFun (α : ℝ) (ν : ℕ) (u : ℝ → ℝ) (x : ℝ) : ℝ≥0∞ :=
  @ite ℝ≥0∞ (Irrational x) (Classical.propDecidable (Irrational x))
    (∑' j : ℕ, ENNReal.ofReal ((alphaBeta α x j) ^ ν * u (alphaOrbit α x j))) ⊤

theorem genBrjunoFun_def (α : ℝ) (ν : ℕ) (u : ℝ → ℝ) (x : ℝ) :
    genBrjunoFun α ν u x =
      @ite ℝ≥0∞ (Irrational x) (Classical.propDecidable (Irrational x))
        (∑' j : ℕ, ENNReal.ofReal ((alphaBeta α x j) ^ ν * u (alphaOrbit α x j))) ⊤ := by
  rfl

@[simp]
theorem genBrjunoFun_of_not_irrational {α : ℝ} {ν : ℕ} {u : ℝ → ℝ} {x : ℝ} (hx : ¬ Irrational x) :
    genBrjunoFun α ν u x = ⊤ := by
  simp [genBrjunoFun_def, hx]

theorem brjunoPartialSum_nonneg_of_nonneg {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {x : ℝ}
    (hx : Irrational x) (K : ℕ) : 0 ≤ brjunoPartialSum α x K := by
  refine Finset.sum_nonneg fun j _ ↦ mul_nonneg (alphaBeta_nonneg α x j) ?_
  have hpos := alphaOrbit_pos_of_irrational (α := α) hx j
  have hle := (alphaOrbit_le_alphaBar α x j).trans (alphaBar_le_one hα0 hα1)
  exact Real.log_nonneg ((one_le_div hpos).mpr hle)

theorem brjunoPartialSum_nonneg {α : ℝ} (hα0 : 1 / 2 ≤ α) (hα1 : α ≤ 1) {x : ℝ}
    (hx : Irrational x) (K : ℕ) : 0 ≤ brjunoPartialSum α x K :=
  brjunoPartialSum_nonneg_of_nonneg (by linarith) hα1 hx K

/-- $1$-periodicity of $B_\alpha$: $B_\alpha(x + k) = B_\alpha(x)$ for $k \in \mathbb{Z}$. -/
theorem brjunoFun_add_intCast (α x : ℝ) (k : ℤ) :
    brjunoFun α (x + k) = brjunoFun α x := by
  by_cases hx : Irrational x
  · have hxk : Irrational (x + k) := hx.add_intCast k
    rw [brjunoFun_of_irrational hxk, brjunoFun_of_irrational hx]
    congr 1 with j
    rw [alphaBeta_add_intCast, alphaOrbit_add_intCast]
  · have hxk : ¬ Irrational (x + k) := fun h ↦ hx (by simpa using h.add_intCast (-k))
    rw [brjunoFun_of_not_irrational hxk, brjunoFun_of_not_irrational hx]

theorem brjunoFun_add_one (α x : ℝ) : brjunoFun α (x + 1) = brjunoFun α x := by
  simpa using brjunoFun_add_intCast α x 1

/-- Reflection symmetry $B_\alpha(1 - x) = B_\alpha(x)$ for $x \in (0, 1 - \bar{\alpha})$. -/
theorem brjunoFun_one_sub_of_mem_Ioo_min {α x : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hx0 : 0 < x) (hx1 : x < 1 - alphaBar α) :
    brjunoFun α (1 - x) = brjunoFun α x := by
  have hxbar : x < alphaBar α := lt_of_lt_of_le hx1 (by linarith [one_half_le_alphaBar α])
  have horb0 : alphaOrbit α (1 - x) 0 = alphaOrbit α x 0 := by
    rw [alphaOrbit_zero, alphaOrbit_zero,
      alphaMod_one_sub_eq_of_lt_alphaBar hx0 hx1,
      alphaMod_eq_self_of_lt_alphaBar hα0 hα1 hx0.le hxbar]
  have horb : ∀ j : ℕ, alphaOrbit α (1 - x) j = alphaOrbit α x j := by
    intro j; induction j with | zero => exact horb0 | succ j ih => simp [ih]
  have hbeta : ∀ j : ℕ, alphaBeta α (1 - x) j = alphaBeta α x j := by
    intro j; induction j with | zero => rfl | succ j ih => simp [ih, horb]
  by_cases hx : Irrational x
  · have hx' : Irrational (1 - x) := by
      have h1 : Irrational (-x + (1 : ℤ)) := hx.neg.add_intCast 1
      simpa [sub_eq_add_neg, add_comm] using h1
    rw [brjunoFun_of_irrational hx', brjunoFun_of_irrational hx]
    congr 1 with j; rw [hbeta, horb]
  · have hx' : ¬ Irrational (1 - x) := by
      intro h; apply hx
      have h1 : Irrational (-(1 - x) + (1 : ℤ)) := h.neg.add_intCast 1
      simpa [sub_eq_add_neg, add_comm] using h1
    rw [brjunoFun_of_not_irrational hx', brjunoFun_of_not_irrational hx]

/-- Reflection symmetry $B_\alpha(1 - x) = B_\alpha(x)$ for $x \in (0, 1 - \alpha)$
when $\alpha \in [1/2, 1]$. -/
theorem brjunoFun_one_sub_of_mem_Ioo {α x : ℝ} (hα0 : 1 / 2 ≤ α) (hα1 : α ≤ 1)
    (hx0 : 0 < x) (hx1 : x < 1 - α) :
    brjunoFun α (1 - x) = brjunoFun α x :=
  brjunoFun_one_sub_of_mem_Ioo_min (by linarith) hα1 hx0
    (by simpa [alphaBar_of_ge_half hα0] using hx1)

/-- Symmetry $B_\alpha(\alpha) = B_\alpha(1 - \alpha)$ when $\alpha \in [0, 1)$. -/
theorem brjunoFun_self_eq_one_sub_of_nonneg {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    brjunoFun α α = brjunoFun α (1 - α) := by
  have h1 : brjunoFun α (α - 1) = brjunoFun α α := by
    simpa [sub_eq_add_neg] using brjunoFun_add_intCast α α (-1)
  have horb0 : alphaOrbit α (α - 1) 0 = alphaOrbit α (1 - α) 0 := by
    rw [alphaOrbit_zero, alphaOrbit_zero]
    rcases le_total (1 / 2) α with hge | hle
    · rw [alphaMod_one_sub_self hge hα1, alphaMod_of_ge_half hge]
      have hfl : ⌊α - 1 - α + 1⌋ = 0 := by simp
      rw [hfl, Int.cast_zero, sub_zero, abs_of_nonpos (by linarith), neg_sub]
    · rw [alphaMod_one_sub_of_le_half hα0 hle, alphaMod_def, alphaBar_of_le_half hle]
      rcases eq_or_lt_of_le hle with rfl | hlt
      · norm_num
      · have hfl : ⌊α - 1 - (1 - α) + 1⌋ = -1 :=
          Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
        rw [hfl, Int.cast_neg, Int.cast_one, show α - 1 - -1 = α by ring, abs_of_nonneg hα0]
  have horb : ∀ j : ℕ, alphaOrbit α (α - 1) j = alphaOrbit α (1 - α) j := by
    intro j; induction j with | zero => exact horb0 | succ j ih => simp [ih]
  have hbeta : ∀ j : ℕ, alphaBeta α (α - 1) j = alphaBeta α (1 - α) j := by
    intro j; induction j with | zero => rfl | succ j ih => simp [ih, horb]
  rw [← h1]
  by_cases hα : Irrational α
  · have hα_sub : Irrational (α - 1) := by
      simpa [sub_eq_add_neg] using hα.add_intCast (-1)
    have h1_sub : Irrational (1 - α) := by
      have h' : Irrational (-α + (1 : ℤ)) := hα.neg.add_intCast 1
      simpa [sub_eq_add_neg, add_comm] using h'
    rw [brjunoFun_of_irrational hα_sub, brjunoFun_of_irrational h1_sub]
    congr 1 with j; rw [hbeta, horb]
  · have hα_sub : ¬ Irrational (α - 1) := fun h ↦ hα (by simpa using h.add_intCast 1)
    have h1_sub : ¬ Irrational (1 - α) := fun h ↦ hα (by
      have h' : Irrational (-(1 - α) + (1 : ℤ)) := h.neg.add_intCast 1
      simpa [sub_eq_add_neg, add_comm] using h')
    rw [brjunoFun_of_not_irrational hα_sub, brjunoFun_of_not_irrational h1_sub]

/-- Symmetry $B_\alpha(\alpha) = B_\alpha(1 - \alpha)$ when $\alpha \in [1/2, 1)$. -/
theorem brjunoFun_self_eq_one_sub {α : ℝ} (hα0 : 1 / 2 ≤ α) (hα1 : α < 1) :
    brjunoFun α α = brjunoFun α (1 - α) :=
  brjunoFun_self_eq_one_sub_of_nonneg (by linarith) hα1

/-- Functional equation `\eqref{BFE}`: $B_\alpha(x) = -\log x + x B_\alpha(A_\alpha(x))$
for all $\alpha \in [0, 1]$ and $x \in (0, \bar{\alpha})$ whenever $A_\alpha(x) < \bar{\alpha}$. -/
theorem brjunoFun_eq_add_mul_of_lt_alphaBar {α x : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hx0 : 0 < x) (hxα : x < alphaBar α) (hAxα : alphaGaussMap α x < alphaBar α) :
    brjunoFun α x =
      ENNReal.ofReal (-Real.log x) + ENNReal.ofReal x * brjunoFun α (alphaGaussMap α x) := by
  have horb0 : alphaOrbit α x 0 = x := alphaMod_eq_self_of_lt_alphaBar hα0 hα1 hx0.le hxα
  by_cases hx : Irrational x
  · have hAx : Irrational (alphaGaussMap α x) := irrational_alphaGaussMap hx
    have horb_shift : ∀ j : ℕ, alphaOrbit α (alphaGaussMap α x) j = alphaOrbit α x (j + 1) := by
      intro j
      induction j with
      | zero =>
        rw [alphaOrbit_zero, alphaOrbit_succ, horb0]
        exact alphaMod_eq_self_of_lt_alphaBar hα0 hα1 (alphaGaussMap_nonneg α x) hAxα
      | succ j ih =>
        rw [alphaOrbit_succ, ih, ← alphaOrbit_succ]
    have hbeta_shift : ∀ j : ℕ,
        alphaBeta α x (j + 1) = x * alphaBeta α (alphaGaussMap α x) j := by
      intro j
      induction j with
      | zero => simp [horb0]
      | succ j ih =>
        rw [alphaBeta_succ, ih, alphaBeta_succ, horb_shift, mul_assoc]
    rw [brjunoFun_of_irrational hx, brjunoFun_of_irrational hAx,
      tsum_eq_zero_add'
        (f := fun j : ℕ ↦ ENNReal.ofReal (alphaBeta α x j * Real.log (1 / alphaOrbit α x j)))
        CompleteLattice.summable, ← ENNReal.tsum_mul_left]
    congr 1
    · rw [alphaBeta_zero, one_mul, horb0, one_div, Real.log_inv]
    · congr 1 with j
      have hterm : alphaBeta α x (j + 1) * Real.log (1 / alphaOrbit α x (j + 1)) =
          x * (alphaBeta α (alphaGaussMap α x) j *
            Real.log (1 / alphaOrbit α (alphaGaussMap α x) j)) := by
        rw [hbeta_shift, horb_shift]; ring
      rw [hterm, ENNReal.ofReal_mul hx0.le]
  · have hAx : ¬ Irrational (alphaGaussMap α x) := fun h ↦ by
      rw [alphaGaussMap_of_ne_zero hx0.ne'] at h
      have h1 : Irrational (x⁻¹ - (⌊x⁻¹ - α + 1⌋ : ℝ)) := by
        rcases lt_trichotomy 0 (x⁻¹ - (⌊x⁻¹ - α + 1⌋ : ℝ)) with hlt | heq | hgt
        · rwa [abs_of_pos hlt] at h
        · rw [← heq, abs_zero] at h; exact absurd h (by simp)
        · rw [abs_of_neg hgt] at h; simpa using h.neg
      have h2 : Irrational (x⁻¹) := by
        simpa using h1.add_intCast (⌊x⁻¹ - α + 1⌋)
      exact hx (by simpa using h2.inv)
    rw [brjunoFun_of_not_irrational hx, brjunoFun_of_not_irrational hAx,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hx0).ne', add_top]

/-- Functional equation `\eqref{BFE}`: $B_\alpha(x) = -\log x + x B_\alpha(A_\alpha(x))$
for all $\alpha \in [0, 1]$ and $x \in (0, \alpha)$ when $A_\alpha(x) < \alpha$. -/
theorem brjunoFun_eq_add_mul_of_lt {α x : ℝ} (hα1 : α ≤ 1)
    (hx0 : 0 < x) (hxα : x < α) (hAxα : alphaGaussMap α x < α) :
    brjunoFun α x =
      ENNReal.ofReal (-Real.log x) + ENNReal.ofReal x * brjunoFun α (alphaGaussMap α x) :=
  brjunoFun_eq_add_mul_of_lt_alphaBar (lt_trans hx0 hxα).le hα1 hx0
    (hxα.trans_le (le_alphaBar α)) (hAxα.trans_le (le_alphaBar α))

/-- Functional equation `\eqref{BFE}` for all $\alpha \in (1/2, 1]$ and $x \in (0, \alpha)$. -/
theorem brjunoFun_eq_add_mul {α x : ℝ} (hα0 : 1 / 2 < α) (hα1 : α ≤ 1)
    (hx0 : 0 < x) (hxα : x < α) :
    brjunoFun α x =
      ENNReal.ofReal (-Real.log x) + ENNReal.ofReal x * brjunoFun α (alphaGaussMap α x) :=
  brjunoFun_eq_add_mul_of_lt hα1 hx0 hxα (alphaGaussMap_lt_of_gt_half hα0 x)

/-- Functional equation `\eqref{BFE}` for all $\alpha \in [1/2, 1]$ and irrational
$x \in (0, \alpha)$. -/
theorem brjunoFun_eq_add_mul_of_irrational {α x : ℝ} (hα0 : 1 / 2 ≤ α) (hα1 : α ≤ 1)
    (hx : Irrational x) (hx0 : 0 < x) (hxα : x < α) :
    brjunoFun α x =
      ENNReal.ofReal (-Real.log x) + ENNReal.ofReal x * brjunoFun α (alphaGaussMap α x) :=
  brjunoFun_eq_add_mul_of_lt hα1 hx0 hxα (alphaGaussMap_lt_of_irrational hα0 hx)

/-- Functional equation `\eqref{BFE}` for rational $\alpha \in [0, 1]$ and irrational
$x \in (0, \bar{\alpha})$. -/
theorem brjunoFun_eq_add_mul_of_rat_irrational (q : ℚ) (hq0 : 0 ≤ (q : ℝ)) (hq1 : (q : ℝ) ≤ 1)
    {x : ℝ} (hx : Irrational x) (hx0 : 0 < x) (hxα : x < alphaBar (q : ℝ)) :
    brjunoFun (q : ℝ) x =
      ENNReal.ofReal (-Real.log x) +
        ENNReal.ofReal x * brjunoFun (q : ℝ) (alphaGaussMap (q : ℝ) x) :=
  brjunoFun_eq_add_mul_of_lt_alphaBar hq0 hq1 hx0 hxα
    (alphaGaussMap_lt_alphaBar_of_rat_irrational q hx)

/-- Functional equation `\eqref{BFE}` for $\alpha = 1/2$ and $x \in (0, 1/2)$. -/
theorem brjunoFun_half_eq_add_mul {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / 2) :
    brjunoFun (1 / 2) x =
      ENNReal.ofReal (-Real.log x) +
        ENNReal.ofReal x * brjunoFun (1 / 2) (alphaGaussMap (1 / 2) x) := by
  by_cases hA : alphaGaussMap (1 / 2) x < 1 / 2
  · exact brjunoFun_eq_add_mul_of_lt (by norm_num) hx0 hx1 hA
  · push Not at hA
    have hEq : alphaGaussMap (1 / 2) x = 1 / 2 :=
      le_antisymm (alphaGaussMap_le_of_mem_Icc le_rfl x) hA
    have hx_not_irr : ¬ Irrational x := fun hirr ↦
      (alphaGaussMap_lt_of_irrational le_rfl hirr).ne hEq
    rw [brjunoFun_of_not_irrational hx_not_irr, hEq,
      show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num, brjunoFun_rat,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hx0).ne', add_top]

/-- Iterated functional equation `\eqref{gen}` for $\alpha \in [0, 1]$ along an irrational orbit
staying strictly below $\bar{\alpha}$. -/
theorem brjunoFun_eq_partialSum_add_of_lt_alphaBar {α x : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hx : Irrational x) (hx0 : 0 < x) (hxα : x < alphaBar α) (K : ℕ)
    (hstep_lt : ∀ j ≤ K, alphaOrbit α x (j + 1) < alphaBar α) :
    brjunoFun α x =
      ENNReal.ofReal (brjunoPartialSum α x K) +
        ENNReal.ofReal (alphaBeta α x (K + 1)) * brjunoFun α ((alphaGaussMap α)^[K + 1] x) := by
  induction K with
  | zero =>
    rw [brjunoPartialSum_zero, alphaBeta_succ, alphaBeta_zero, one_mul,
      alphaOrbit_zero, alphaMod_eq_self_of_lt_alphaBar hα0 hα1 hx0.le hxα, one_div, Real.log_inv,
      Function.iterate_one]
    have hA : alphaGaussMap α x < alphaBar α := by
      simpa [alphaOrbit_succ, alphaOrbit_zero,
        alphaMod_eq_self_of_lt_alphaBar hα0 hα1 hx0.le hxα] using hstep_lt 0 le_rfl
    exact brjunoFun_eq_add_mul_of_lt_alphaBar hα0 hα1 hx0 hxα hA
  | succ K ih =>
    have ih' := ih fun j hj ↦ hstep_lt j (Nat.le_succ_of_le hj)
    set y : ℝ := (alphaGaussMap α)^[K + 1] x
    have hy_orb : y = alphaOrbit α x (K + 1) :=
      (alphaOrbit_eq_iterate_of_lt_alphaBar hα0 hα1 hx0.le hxα (K + 1)).symm
    have hy_irr : Irrational y := by rw [hy_orb]; exact irrational_alphaOrbit hx (K + 1)
    have hy0 : 0 < y := by rw [hy_orb]; exact alphaOrbit_pos_of_irrational (α := α) hx (K + 1)
    have hyα : y < alphaBar α := by
      rw [hy_orb]; exact hstep_lt K (Nat.le_succ K)
    have hAyα : alphaGaussMap α y < alphaBar α := by
      rw [hy_orb, ← alphaOrbit_succ]; exact hstep_lt (K + 1) le_rfl
    have hstep := brjunoFun_eq_add_mul_of_lt_alphaBar hα0 hα1 hy0 hyα hAyα
    have hbeta_nonneg : 0 ≤ alphaBeta α x (K + 1) := alphaBeta_nonneg α x (K + 1)
    have hps_nonneg : 0 ≤ brjunoPartialSum α x K :=
      brjunoPartialSum_nonneg_of_nonneg hα0 hα1 hx K
    have hlog_nonneg : 0 ≤ alphaBeta α x (K + 1) * Real.log (1 / y) := by
      refine mul_nonneg hbeta_nonneg ?_
      exact Real.log_nonneg ((one_le_div hy0).mpr (hyα.le.trans (alphaBar_le_one hα0 hα1)))
    have heq_sum : ENNReal.ofReal (brjunoPartialSum α x (K + 1)) =
        ENNReal.ofReal (brjunoPartialSum α x K) +
          ENNReal.ofReal (alphaBeta α x (K + 1)) * ENNReal.ofReal (-Real.log y) := by
      rw [brjunoPartialSum_succ, ← hy_orb, one_div, Real.log_inv,
        ← ENNReal.ofReal_mul hbeta_nonneg,
        ENNReal.ofReal_add hps_nonneg (by simpa [one_div, Real.log_inv] using hlog_nonneg)]
    rw [ih', hstep, mul_add, ← add_assoc, ← heq_sum, ← mul_assoc,
      ← ENNReal.ofReal_mul hbeta_nonneg, hy_orb, ← alphaBeta_succ α x (K + 1), ← hy_orb,
      ← Function.iterate_succ_apply' (alphaGaussMap α) (K + 1) x]

/-- Iterated functional equation `\eqref{gen}` for rational $\alpha \in [0, 1]$ and irrational
$x \in (0, \bar{\alpha})$. -/
theorem brjunoFun_eq_partialSum_add_of_rat (q : ℚ) (hq0 : 0 ≤ (q : ℝ)) (hq1 : (q : ℝ) ≤ 1)
    {x : ℝ} (hx : Irrational x) (hx0 : 0 < x) (hxα : x < alphaBar (q : ℝ)) (K : ℕ) :
    brjunoFun (q : ℝ) x =
      ENNReal.ofReal (brjunoPartialSum (q : ℝ) x K) +
        ENNReal.ofReal (alphaBeta (q : ℝ) x (K + 1)) *
          brjunoFun (q : ℝ) ((alphaGaussMap (q : ℝ))^[K + 1] x) :=
  brjunoFun_eq_partialSum_add_of_lt_alphaBar hq0 hq1 hx hx0 hxα K
    fun j _ ↦ alphaOrbit_lt_alphaBar_of_rat_irrational q hx (j + 1)

/-- Iterated functional equation `\eqref{gen}` for $\alpha \in [1/2, 1]$ and irrational
$x \in (0, \alpha)$. -/
theorem brjunoFun_eq_partialSum_add {α x : ℝ} (hα0 : 1 / 2 ≤ α) (hα1 : α ≤ 1)
    (hx : Irrational x) (hx0 : 0 < x) (hxα : x < α) (K : ℕ) :
    brjunoFun α x =
      ENNReal.ofReal (brjunoPartialSum α x K) +
        ENNReal.ofReal (alphaBeta α x (K + 1)) * brjunoFun α ((alphaGaussMap α)^[K + 1] x) :=
  brjunoFun_eq_partialSum_add_of_lt_alphaBar (by linarith) hα1 hx hx0
    (by rwa [alphaBar_of_ge_half hα0]) K fun j _ ↦ by
      rw [alphaBar_of_ge_half hα0]
      exact alphaGaussMap_lt_of_irrational hα0 (irrational_alphaOrbit hx j)

/-- Golden ratio evaluation $B_\alpha(g) = \frac{\log(1/g)}{1 - g} = \frac{-\log g}{1 - g}$
for $\alpha \in (g, 1]$. -/
theorem brjunoFun_goldenInv {α : ℝ} (hα0 : goldenInv < α) (hα1 : α ≤ 1) :
    brjunoFun α goldenInv = ENNReal.ofReal (-Real.log goldenInv / (1 - goldenInv)) := by
  have hirr : Irrational goldenInv := by
    rw [goldenInv_eq_goldenRatio_sub_one]
    simpa [sub_eq_add_neg] using Real.goldenRatio_irrational.add_intCast (-1)
  have horb : ∀ j : ℕ, alphaOrbit α goldenInv j = goldenInv := by
    intro j; induction j with
    | zero => exact alphaMod_eq_self hα1 goldenInv_pos.le hα0
    | succ j ih => rw [alphaOrbit_succ, ih, alphaGaussMap_goldenInv hα0 hα1]
  have hbeta : ∀ j : ℕ, alphaBeta α goldenInv j = goldenInv ^ j := by
    intro j; induction j with
    | zero => simp
    | succ j ih => rw [alphaBeta_succ, ih, horb, pow_succ]
  rw [brjunoFun_of_irrational hirr]
  have hlog_pos : 0 ≤ -Real.log goldenInv :=
    neg_nonneg.mpr (Real.log_nonpos goldenInv_pos.le goldenInv_lt_one.le)
  have hterm : ∀ j : ℕ,
      ENNReal.ofReal (alphaBeta α goldenInv j * Real.log (1 / alphaOrbit α goldenInv j)) =
        ENNReal.ofReal (-Real.log goldenInv) * (ENNReal.ofReal goldenInv) ^ j := by
    intro j
    rw [hbeta, horb, one_div, Real.log_inv, mul_comm,
      ENNReal.ofReal_mul hlog_pos, ENNReal.ofReal_pow goldenInv_pos.le]
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub 1 goldenInv_pos.le, ← div_eq_mul_inv,
    ← ENNReal.ofReal_div_of_pos (sub_pos.mpr goldenInv_lt_one)]

/-- Evaluation $B_\alpha(g^2) = -3 \log g$ for $\alpha \in (g, 1]$. -/
theorem brjunoFun_goldenInv_sq {α : ℝ} (hα0 : goldenInv < α) (hα1 : α ≤ 1) :
    brjunoFun α (goldenInv ^ 2) = ENNReal.ofReal (-3 * Real.log goldenInv) := by
  have hg2_pos : 0 < goldenInv ^ 2 := pow_pos goldenInv_pos 2
  have hg2_lt : goldenInv ^ 2 < α := by
    have h1 : goldenInv ^ 2 < goldenInv := by
      rw [goldenInv_sq]; linarith [one_half_lt_goldenInv]
    exact h1.trans hα0
  have hAg2 : alphaGaussMap α (goldenInv ^ 2) = goldenInv := by
    rw [alphaGaussMap_of_ne_zero hg2_pos.ne']
    have hinv : (goldenInv ^ 2)⁻¹ = 2 + goldenInv := by
      have hg_sq : goldenInv ^ 2 = 1 - goldenInv := goldenInv_sq
      have hmul : goldenInv ^ 2 * (2 + goldenInv) = 1 := by
        calc
          goldenInv ^ 2 * (2 + goldenInv) = 2 * goldenInv ^ 2 + goldenInv * goldenInv ^ 2 := by
            ring
          _ = 2 * (1 - goldenInv) + goldenInv * (1 - goldenInv) := by rw [hg_sq]
          _ = 2 - goldenInv - goldenInv ^ 2 := by ring
          _ = 2 - goldenInv - (1 - goldenInv) := by rw [hg_sq]
          _ = 1 := by ring
      exact (eq_inv_of_mul_eq_one_right hmul).symm
    rw [hinv]
    have hfl : ⌊2 + goldenInv - α + 1⌋ = 2 :=
      Int.floor_eq_iff.mpr ⟨by norm_num; linarith [hα1, goldenInv_pos],
        by norm_num; linarith [hα0]⟩
    rw [hfl, Int.cast_ofNat, add_sub_cancel_left, abs_of_pos goldenInv_pos]
  rw [brjunoFun_eq_add_mul (one_half_lt_goldenInv.trans hα0) hα1 hg2_pos hg2_lt, hAg2,
    brjunoFun_goldenInv hα0 hα1]
  have hlog : -Real.log (goldenInv ^ 2) = -2 * Real.log goldenInv := by
    rw [Real.log_pow]; push_cast; ring
  have hprod : goldenInv ^ 2 * (-Real.log goldenInv / (1 - goldenInv)) = -Real.log goldenInv := by
    rw [goldenInv_sq]
    have hne : 1 - goldenInv ≠ 0 := (sub_pos.mpr goldenInv_lt_one).ne'
    field_simp [hne]
  rw [hlog, ← ENNReal.ofReal_mul hg2_pos.le, hprod, ← ENNReal.ofReal_add]
  · congr 1; ring
  · have := Real.log_neg goldenInv_pos goldenInv_lt_one; linarith
  · have := Real.log_neg goldenInv_pos goldenInv_lt_one; linarith

/-- Silver ratio evaluation $B_\alpha(\gamma) = \frac{-\log \gamma}{1 - \gamma}$
for $\alpha \in (\gamma, g)$ (including $\alpha = 1/2$). -/
theorem brjunoFun_silverInv {α : ℝ} (hα0 : silverInv < α) (hα1 : α < goldenInv) :
    brjunoFun α silverInv = ENNReal.ofReal (-Real.log silverInv / (1 - silverInv)) := by
  have hirr : Irrational silverInv := by
    rw [silverInv_def]
    simpa [sub_eq_add_neg] using irrational_sqrt_two.add_intCast (-1)
  have horb : ∀ j : ℕ, alphaOrbit α silverInv j = silverInv := by
    intro j; induction j with
    | zero => exact alphaMod_eq_self (hα1.le.trans goldenInv_lt_one.le) silverInv_pos.le hα0
    | succ j ih => rw [alphaOrbit_succ, ih, alphaGaussMap_silverInv hα0 hα1]
  have hbeta : ∀ j : ℕ, alphaBeta α silverInv j = silverInv ^ j := by
    intro j; induction j with
    | zero => simp
    | succ j ih => rw [alphaBeta_succ, ih, horb, pow_succ]
  rw [brjunoFun_of_irrational hirr]
  have hlog_pos : 0 ≤ -Real.log silverInv :=
    neg_nonneg.mpr (Real.log_nonpos silverInv_pos.le (silverInv_lt_one_half.le.trans (by norm_num)))
  have hterm : ∀ j : ℕ,
      ENNReal.ofReal (alphaBeta α silverInv j * Real.log (1 / alphaOrbit α silverInv j)) =
        ENNReal.ofReal (-Real.log silverInv) * (ENNReal.ofReal silverInv) ^ j := by
    intro j
    rw [hbeta, horb, one_div, Real.log_inv, mul_comm,
      ENNReal.ofReal_mul hlog_pos, ENNReal.ofReal_pow silverInv_pos.le]
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub 1 silverInv_pos.le, ← div_eq_mul_inv,
    ← ENNReal.ofReal_div_of_pos (sub_pos.mpr (silverInv_lt_one_half.trans (by norm_num)))]

theorem brjunoFun_half_silverInv :
    brjunoFun (1 / 2) silverInv = ENNReal.ofReal (-Real.log silverInv / (1 - silverInv)) :=
  brjunoFun_silverInv silverInv_lt_one_half one_half_lt_goldenInv

end BrjunoFunctions

end Papers.arxiv_2401_17679
