module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from:
   Christopher O'Neill, Vadim Ponomarenko, and Eric Ren,
   "Perspicacious $l_p$ norm parameters", arXiv:2404.02310 (v1),
   https://arxiv.org/abs/2404.02310.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications / Changes: Formalized in Lean 4; mathematical statements and
   proofs translated and adapted; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2404_02310.MainTheorem
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Concrete Irrational Perspicacious Parameter and Gap Analysis (Section 7, Example 1)

This module formalizes **Example 1** (`paper.tex:L450-L458`) of `arXiv:2404.02310v1`:

1. **General logarithmic formula** (`example_1_r0Real_logb_half`, `paper.tex:L453`): for every
   $0 < a_1 < a_2$ and $t_0 := \log_{\frac{a_2}{a_1 + a_2}}\left(\frac{1}{2}\right)$, we have
   $t_0 > 1$, $r_0(t_0) = \frac{a_2}{a_1 + a_2}$, and the exact rational slope
   $P(t_0) = -\frac{a_2^2 - a_1^2}{2 a_1 a_2^2}$ (`example_1_slopeParam_logb_half`).
2. **Semigroup $S = \langle 2, 7 \rangle$ at $t = \log_{7/9}(1/2)$** (`example_1_two_seven`,
   `paper.tex:L455-L457`):
   - $t > 2$ and `Irrational t`,
   - $r_0(t) = \frac{7}{9}$ and exact slope $P(t) = -\frac{45}{196} < -\frac{1}{7}$, so
     $14 |P(t)| = \frac{45}{14} > 2$,
   - `IsPerspicacious 2 7 t` ($t \in \mathcal{T} \subseteq \mathcal{P}$),
   - exact gap midpoint $d = \frac{1}{2}\left(\left(\frac{58 |P(t)|}{9} + \frac{4}{7}\right) +
     \left(\frac{19 |P(t)|}{9} + \frac{11}{7}\right)\right) = \frac{805}{392} \in
     (2, 14|P(t)|) \setminus \Lambda$ with isolation radius $\varepsilon = \frac{1}{1568}$:
     $d$ is not an accumulation point of $\Delta_t(\langle 2, 7 \rangle)$, and
     $\Delta_t(x) \cap (d - \varepsilon, d + \varepsilon) = \emptyset$ whenever
     $196 K / x < \varepsilon$ for any quadratic remainder bound $K > 0$ of $\mu_t$ on $[0, 1]$.

## Source correspondence

- Example 1 (`paper.tex:L450-L458`): `example_1_r0Real_logb_half`, `example_1_slopeParam_logb_half`,
  `example_1_two_seven_irrational`, `example_1_two_seven`.
-/

@[expose] public section

namespace Papers.arxiv_2404_02310

open scoped ENNReal NNReal
open Filter Set Topology

/-- The canonical parameter $t_0(a_1, a_2) := \log_{\frac{a_2}{a_1 + a_2}}\left(\frac{1}{2}\right)$
from Example 1 (`paper.tex:L453`). -/
noncomputable def exampleParam (a₁ a₂ : ℕ) : ℝ :=
  Real.logb ((a₂ : ℝ) / ((a₁ : ℝ) + a₂)) (1 / 2)

/-- **Example 1, general identity** (`paper.tex:L453`): for all $0 < a_1 < a_2$,
$t_0 = \log_{\frac{a_2}{a_1 + a_2}}\left(\frac{1}{2}\right) > 1$ satisfies
$r_0(t_0) = \frac{a_2}{a_1 + a_2}$. -/
theorem example_1_r0Real_logb_half {a₁ a₂ : ℕ} (ha₁ : 0 < a₁) (ha : a₁ < a₂) :
    1 < exampleParam a₁ a₂ ∧
      r0Real a₁ a₂ (exampleParam a₁ a₂) = (a₂ : ℝ) / ((a₁ : ℝ) + a₂) := by
  have ha₁_pos : (0 : ℝ) < a₁ := Nat.cast_pos.mpr ha₁
  have ha₂_pos : (0 : ℝ) < a₂ := Nat.cast_pos.mpr (lt_trans ha₁ ha)
  have ha_lt : (a₁ : ℝ) < a₂ := Nat.cast_lt.mpr ha
  let b : ℝ := (a₂ : ℝ) / ((a₁ : ℝ) + a₂)
  have hb_pos : 0 < b := div_pos ha₂_pos (by positivity)
  have hb_lt1 : b < 1 := by
    dsimp [b]
    rw [div_lt_one (by positivity)]
    linarith
  have hb_gt_half : 1 / 2 < b := by
    dsimp [b]
    rw [div_lt_div_iff₀ two_pos (by positivity)]
    linarith
  have ht_gt1 : 1 < exampleParam a₁ a₂ := by
    dsimp [exampleParam]
    rw [Real.logb]
    have hlog_b_neg : Real.log b < 0 := Real.log_neg hb_pos hb_lt1
    have hlog_lt : Real.log (1 / 2) < Real.log b :=
      Real.log_lt_log (by norm_num) hb_gt_half
    exact (one_lt_div_of_neg hlog_b_neg).mpr hlog_lt
  refine ⟨ht_gt1, ?_⟩
  have hb_ico : b ∈ Ico (0 : ℝ) 1 := ⟨hb_pos.le, hb_lt1⟩
  refine eq_r0Real_of_muAt_eq ha₁ ha ht_gt1 hb_ico ?_
  have ht_pos : 0 < exampleParam a₁ a₂ := lt_trans zero_lt_one ht_gt1
  rw [muAt_ofReal_eq (a₁ := a₁) (a₂ := a₂) ht_pos (Ico_subset_Icc_self hb_ico)]
  have hu_eq : (1 - b) / (a₁ : ℝ) = (1 / (a₂ : ℝ)) * b := by
    dsimp [b]
    field_simp [ha₁_pos.ne', ha₂_pos.ne', (by positivity : (a₁ : ℝ) + a₂ ≠ 0)]
    ring
  have hv_eq : b / (a₂ : ℝ) = (1 / (a₂ : ℝ)) * b := by ring
  have hb_rpow : b ^ exampleParam a₁ a₂ = 1 / 2 :=
    Real.rpow_logb hb_pos hb_lt1.ne (by norm_num)
  rw [hu_eq, hv_eq, Real.mul_rpow (by positivity) hb_pos.le, hb_rpow]
  have hsum : (1 / (a₂ : ℝ)) ^ exampleParam a₁ a₂ * (1 / 2) +
      (1 / (a₂ : ℝ)) ^ exampleParam a₁ a₂ * (1 / 2) =
      (1 / (a₂ : ℝ)) ^ exampleParam a₁ a₂ := by ring
  rw [hsum, ← Real.rpow_mul (by positivity), mul_one_div_cancel ht_pos.ne', Real.rpow_one]

/-- Exact rational closed form for the slope $P(t_0)$ in Example 1 (`paper.tex:L455`):
for all $0 < a_1 < a_2$,
$P(\log_{a_2 / (a_1 + a_2)}(1 / 2)) = -\frac{a_2^2 - a_1^2}{2 a_1 a_2^2}$. -/
theorem example_1_slopeParam_logb_half {a₁ a₂ : ℕ} (ha₁ : 0 < a₁) (ha : a₁ < a₂) :
    slopeParam a₁ a₂ (exampleParam a₁ a₂) =
      -(((a₂ : ℝ) ^ 2 - (a₁ : ℝ) ^ 2) / (2 * (a₁ : ℝ) * (a₂ : ℝ) ^ 2)) := by
  have ha₁_pos : (0 : ℝ) < a₁ := Nat.cast_pos.mpr ha₁
  have ha₂_pos : (0 : ℝ) < a₂ := Nat.cast_pos.mpr (lt_trans ha₁ ha)
  obtain ⟨ht_gt1, hr0⟩ := example_1_r0Real_logb_half ha₁ ha
  let b : ℝ := (a₂ : ℝ) / ((a₁ : ℝ) + a₂)
  have hb_pos : 0 < b := div_pos ha₂_pos (by positivity)
  have hb_lt1 : b < 1 := by
    dsimp [b]
    rw [div_lt_one (by positivity)]
    linarith
  have hb_rpow : b ^ exampleParam a₁ a₂ = 1 / 2 :=
    Real.rpow_logb hb_pos hb_lt1.ne (by norm_num)
  have hb_t1 : b ^ (exampleParam a₁ a₂ - 1) = (1 / 2) / b := by
    rw [Real.rpow_sub hb_pos, hb_rpow, Real.rpow_one]
  rw [slopeParam_eq ha₁ ha ht_gt1, hr0]
  change -(1 / (a₂ : ℝ)) * ((1 - b ^ (exampleParam a₁ a₂ - 1)) / (1 - b)) = _
  rw [hb_t1]
  dsimp [b]
  field_simp [ha₁_pos.ne', ha₂_pos.ne', (by positivity : (a₁ : ℝ) + a₂ ≠ 0)]
  ring

/-- For $S = \langle 2, 7 \rangle$, $t = \log_{7/9}(1/2)$ is irrational and satisfies $t > 2$
(`paper.tex:L448, L455`). -/
theorem example_1_two_seven_irrational :
    2 < exampleParam 2 7 ∧ Irrational (exampleParam 2 7) := by
  have hb_pos : (0 : ℝ) < 7 / 9 := by norm_num
  have hb_ne1 : (7 / 9 : ℝ) ≠ 1 := by norm_num
  have ht_eq : exampleParam 2 7 = Real.logb (7 / 9) (1 / 2) := by
    unfold exampleParam
    norm_num
  have hslope : slopeParam 2 7 (exampleParam 2 7) = -45 / 196 := by
    rw [example_1_slopeParam_logb_half (by decide) (by decide)]
    norm_num
  have ht_gt1 := (example_1_r0Real_logb_half (a₁ := 2) (a₂ := 7) (by decide) (by decide)).1
  have ht_gt2 : 2 < exampleParam 2 7 := by
    rw [← one_div_lt_abs_slopeParam_iff_two_lt (a₁ := 2) (a₂ := 7) (by decide) (by decide) ht_gt1,
      hslope]
    norm_num
  refine ⟨ht_gt2, ?_⟩
  rintro ⟨q, hq⟩
  have hq_pos : 0 < q := by
    have hpos : (0 : ℝ) < (q : ℝ) := by linarith
    exact Rat.cast_pos.mp hpos
  let p : ℕ := q.num.toNat
  let n : ℕ := q.den
  have hn_pos : 0 < n := q.pos
  have hp_pos : 0 < p := by
    have hnum : 0 < q.num := Rat.num_pos.mpr hq_pos
    dsimp [p]
    omega
  have hq_frac : (q : ℝ) = (p : ℝ) / (n : ℝ) := by
    have hp_z : (p : ℤ) = q.num := Int.toNat_of_nonneg (Rat.num_pos.mpr hq_pos).le
    have hp_r : (p : ℝ) = (q.num : ℝ) := by exact_mod_cast hp_z
    rw [Rat.cast_def, hp_r]
  have hrpow : ((7 / 9 : ℝ) ^ ((p : ℝ) / (n : ℝ))) = 1 / 2 := by
    rw [← hq_frac, hq, ht_eq]
    exact Real.rpow_logb hb_pos hb_ne1 (by norm_num)
  have hpow_eq : ((7 / 9 : ℝ) ^ p) = (1 / 2 : ℝ) ^ n := by
    have h1 : (((7 / 9 : ℝ) ^ ((p : ℝ) / (n : ℝ))) ^ (n : ℝ)) = (1 / 2 : ℝ) ^ (n : ℝ) := by
      rw [hrpow]
    rw [← Real.rpow_mul hb_pos.le, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn_pos.ne'),
      Real.rpow_natCast, Real.rpow_natCast] at h1
    exact h1
  have hnat_cast : ((2 ^ n * 7 ^ p : ℕ) : ℝ) = ((9 ^ p : ℕ) : ℝ) := by
    push_cast
    have h9_ne : (9 : ℝ) ^ p ≠ 0 := by positivity
    have h2_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
    rw [div_pow, one_div, inv_pow] at hpow_eq
    field_simp [h9_ne, h2_ne] at hpow_eq
    linarith
  have hnat_eq : 2 ^ n * 7 ^ p = 9 ^ p := Nat.cast_injective hnat_cast
  have hdvd2 : 2 ∣ 2 ^ n * 7 ^ p :=
    dvd_mul_of_dvd_left (dvd_pow_self 2 hn_pos.ne') _
  rw [hnat_eq] at hdvd2
  have hodd : ¬ (2 ∣ 9 ^ p) := by
    have hcop : Nat.Coprime 2 9 := by decide
    exact fun hd ↦ absurd (Nat.Prime.dvd_of_dvd_pow Nat.prime_two hd) (by decide)
  exact hodd hdvd2

/-- **Example 1** (`paper.tex:L450-L458`): for $S = \langle 2, 7 \rangle$ and
$t = \log_{7/9}(1/2)$, we have $r_0(t) = \frac{7}{9}$, $P(t) = -\frac{45}{196} < -\frac{1}{7}$,
$14 |P(t)| = \frac{45}{14} > 2$, `IsPerspicacious 2 7 t`, and the midpoint
$d = \frac{1}{2}\left(\left(\frac{58 |P(t)|}{9} + \frac{4}{7}\right) +
\left(\frac{19 |P(t)|}{9} + \frac{11}{7}\right)\right) = \frac{805}{392} \in (2, 14|P(t)|)$
with $\varepsilon = \frac{1}{4}\left(d - \left(\frac{58 |P(t)|}{9} + \frac{4}{7}\right)\right)
= \frac{1}{1568}$ is not an accumulation point of $\Delta_t(\langle 2, 7 \rangle)$ and satisfies
$\Delta_t(x) \cap (d - \varepsilon, d + \varepsilon) = \emptyset$ whenever $196 K / x < \varepsilon$
for any quadratic remainder bound $K > 0$ of $\mu_t$ on $[0, 1]$. -/
theorem example_1_two_seven :
    let t := exampleParam 2 7
    let P := slopeParam 2 7 t
    let d := ((58 * |P| / 9 + 4 / 7) + (19 * |P| / 9 + 11 / 7)) / 2
    let ε := (d - (58 * |P| / 9 + 4 / 7)) / 4
    Irrational t ∧
      r0Real 2 7 t = 7 / 9 ∧
      P = -45 / 196 ∧
      |(2 : ℝ) * 7 * P| = 45 / 14 ∧
      IsPerspicacious 2 7 t ∧
      d = 805 / 392 ∧
      ε = 1 / 1568 ∧
      d ∈ Ioo (2 : ℝ) |(2 : ℝ) * 7 * P| ∧
      d ∉ gapLattice 2 7 9 t ∧
      ¬ AccPt d (𝓟 (tDeltaSet (ENNReal.ofReal t) (twoGenSemigroup 2 7))) ∧
      (∀ {K : ℝ}, 0 < K →
        (∀ r₁ ∈ Icc (0 : ℝ) 1, ∀ r₂ ∈ Icc (0 : ℝ) 1,
          |muAt 2 7 (ENNReal.ofReal t) r₁ +
              (r₂ - r₁) * deriv (muAt 2 7 (ENNReal.ofReal t)) r₁ -
              muAt 2 7 (ENNReal.ofReal t) r₂| ≤ K * (r₂ - r₁) ^ 2) →
        ∀ {x : ℕ}, 0 < x → 196 * K / (x : ℝ) < ε →
          Disjoint (tDeltaSetAt (ENNReal.ofReal t) (twoGenSemigroup 2 7) x)
            (Ioo (d - ε) (d + ε))) := by
  dsimp only
  obtain ⟨ht_gt2, hirr⟩ := example_1_two_seven_irrational
  have ht_gt1 : 1 < exampleParam 2 7 := lt_trans one_lt_two ht_gt2
  have hr0 : r0Real 2 7 (exampleParam 2 7) = 7 / 9 := by
    rw [(example_1_r0Real_logb_half (a₁ := 2) (a₂ := 7) (by decide) (by decide)).2]
    norm_num
  have hP : slopeParam 2 7 (exampleParam 2 7) = -45 / 196 := by
    rw [example_1_slopeParam_logb_half (a₁ := 2) (a₂ := 7) (by decide) (by decide)]
    norm_num
  have h14P : |(2 : ℝ) * 7 * slopeParam 2 7 (exampleParam 2 7)| = 45 / 14 := by
    rw [hP]
    norm_num
  have hrat_q : r0Real 2 7 (exampleParam 2 7) = ((7 / 9 : ℚ) : ℝ) := by
    rw [hr0]
    norm_num
  have hden_q : (7 / 9 : ℚ).den = 9 := by norm_num
  have h14P_gt : (2 : ℝ) < |(2 : ℝ) * 7 * slopeParam 2 7 (exampleParam 2 7)| := by
    rw [h14P]
    norm_num
  have hpersp : IsPerspicacious 2 7 (exampleParam 2 7) :=
    proposition_3_edgecase (by decide) (by decide) (by decide) ht_gt1
      ⟨7 / 9, hrat_q.symm⟩ h14P_gt
  let P_val : ℝ := slopeParam 2 7 (exampleParam 2 7)
  let d_val : ℝ := ((58 * |P_val| / 9 + 4 / 7) + (19 * |P_val| / 9 + 11 / 7)) / 2
  let ε_val : ℝ := (d_val - (58 * |P_val| / 9 + 4 / 7)) / 4
  have hd_eq : d_val = 805 / 392 := by
    dsimp [d_val, P_val]
    rw [hP]
    norm_num
  have hε_eq : ε_val = 1 / 1568 := by
    dsimp [ε_val, d_val, P_val]
    rw [hP]
    norm_num
  have hd_ioo : d_val ∈ Ioo (2 : ℝ) |(2 : ℝ) * 7 * P_val| := by
    change d_val ∈ Ioo (2 : ℝ) |(2 : ℝ) * 7 * slopeParam 2 7 (exampleParam 2 7)|
    rw [hd_eq, h14P]
    constructor
    · norm_num
    · norm_num
  have hd_lat_dist : ∀ z ∈ gapLattice 2 7 9 (exampleParam 2 7), 4 * ε_val ≤ |d_val - z| := by
    rintro z ⟨j₁, j₂, rfl⟩
    rw [hd_eq, hε_eq, hP]
    have hz_rew :
        (805 : ℝ) / 392 - ((j₁ : ℝ) * |-45 / 196| / ((9 : ℕ) : ℝ) + (j₂ : ℝ) / ((7 : ℕ) : ℝ)) =
          ((805 : ℤ) - 2 * (5 * (j₁ : ℤ) + 28 * (j₂ : ℤ)) : ℤ) / (392 : ℝ) := by
      push_cast
      norm_num
      ring
    rw [hz_rew, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 392)]
    let m_int : ℤ := 805 - 2 * (5 * (j₁ : ℤ) + 28 * (j₂ : ℤ))
    have hm_ne : m_int ≠ 0 := by
      dsimp [m_int]
      omega
    have hm_ge1 : (1 : ℝ) ≤ |(m_int : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |m_int| := Int.one_le_abs hm_ne
      exact_mod_cast h1
    have hdiv_ge : (1 : ℝ) / 392 ≤ |(m_int : ℝ)| / 392 :=
      div_le_div_of_nonneg_right hm_ge1 (by norm_num)
    change 4 * (1 / 1568 : ℝ) ≤ |(m_int : ℝ)| / 392
    linarith
  have hd_not_lat : d_val ∉ gapLattice 2 7 9 (exampleParam 2 7) := by
    intro hmem
    have hle := hd_lat_dist d_val hmem
    rw [sub_self, abs_zero, hε_eq] at hle
    norm_num at hle
  have hnot_acc :
      ¬ AccPt d_val (𝓟 (tDeltaSet (ENNReal.ofReal (exampleParam 2 7)) (twoGenSemigroup 2 7))) := by
    have hacc := notMem_closure_tDeltaSet_of_notMem_gapLattice (a₁ := 2) (a₂ := 7)
      (by decide) (by decide) (by decide) ht_gt1 hrat_q hd_ioo
    rw [hden_q] at hacc
    exact hacc hd_not_lat
  refine ⟨hirr, hr0, hP, h14P, hpersp, hd_eq, hε_eq, hd_ioo, hd_not_lat, hnot_acc, ?_⟩
  intro K hK hquad x hx_pos hx_large
  have hε_pos : 0 < ε_val := by
    rw [hε_eq]
    norm_num
  have hd_low : 4 * ε_val ≤ d_val - (2 : ℝ) := by
    rw [hε_eq, hd_eq]
    norm_num
  have hd_high : 4 * ε_val ≤ |(2 : ℝ) * 7 * slopeParam 2 7 (exampleParam 2 7)| - d_val := by
    rw [hε_eq, hd_eq, h14P]
    norm_num
  have hd_lat' : ∀ z ∈ gapLattice 2 7 (7 / 9 : ℚ).den (exampleParam 2 7),
      4 * ε_val ≤ |d_val - z| := by
    rw [hden_q]
    exact hd_lat_dist
  have hx_large' : K * ((2 : ℝ) * 7) ^ 2 / (x : ℝ) < ε_val := by
    have heq : K * ((2 : ℝ) * 7) ^ 2 = 196 * K := by ring
    rw [heq]
    exact hx_large
  exact disjoint_tDeltaSetAt_Ioo_of_quad_bound (by decide) (by decide) (by decide) ht_gt1
    hrat_q hK hquad hε_pos hd_low hd_high hd_lat' hx_pos hx_large'

end Papers.arxiv_2404_02310
