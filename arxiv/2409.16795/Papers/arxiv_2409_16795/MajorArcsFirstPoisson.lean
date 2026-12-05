module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Jörg Brüdern and Simon L. Rydin Myerson, "Expander estimates for cubes",
arXiv:2409.16795v2, https://arxiv.org/abs/2409.16795v2.
Original paper copyright (c) 2024-2025 Jörg Brüdern and Simon L. Rydin Myerson,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See Papers/arxiv-2409.16795/README.md.
-/

public import Papers.arxiv_2409_16795.MajorArcsDefs
public import Papers.arxiv_2409_16795.QuadraticWeyl

import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Major Arcs: First Application of Poisson Summation

This module formalizes Section 3 of Jörg Brüdern and Simon L. Rydin Myerson,
*"Expander estimates for cubes"* (`arXiv:2409.16795`), applying Theorem 2.1 (`\label{quadWeyl}`)
to evaluate the quadratic Weyl sums inside $F_w(\alpha)$ on the major arcs $\mathfrak{M}$ and
truncating the divisor sum over $d \mid w$ to the squarefree smooth locus $D(\alpha, w)$.

## Main declarations

- `Papers.«arxiv-2409.16795».inv_mul_quadGaussSum_mul_left`: general common-divisor scaling
  identity $(q/g)^{-1} S(q/g, a_1/g, a_2/g) = q^{-1} S(q, a_1, a_2)$.
- `Papers.«arxiv-2409.16795».norm_cubicDiffWeylSum_sub_firstPoisson_le`: Lemma 3.1 (`\label{L34}`),
  evaluating $F_w(\alpha)$ on $\mathfrak{M}(q, a)$ in terms of complete quadratic Gauss sums and
  dyadic oscillatory integrals $J$, up to $O_\varepsilon(P^{1 + \varepsilon})$ uniformly in $w$.
- `Papers.«arxiv-2409.16795».norm_cubicDiffWeylSum_sub_majorTruncCubicSum_le`: Lemma 3.3
  (`\label{L36}`), replacing $F_w(\alpha)$ on $\mathfrak{M}(q, a)$ by the truncated sum
  $F^*_w(\alpha)$ up to $O_\varepsilon(P^{1 + \varepsilon})$ uniformly in $w$.

## Source correspondence

- `expander-accepted-arxiv.tex` (`\label{L34}`, `\eqref{39}`,
  lines 468–497): `inv_mul_quadGaussSum_mul_left`,
  `norm_cubicDiffWeylSum_sub_firstPoisson_le`.
- `expander-accepted-arxiv.tex` (`\label{L36}`, lines 528–536):
  `norm_cubicDiffWeylSum_sub_majorTruncCubicSum_le`.
-/

@[expose] public section

namespace Papers.arxiv_2409_16795

open CircleMethod Finset Filter
open scoped ArithmeticFunction.Moebius

/-! ### Auxiliary log/divisor bounds and Gauss sum common-divisor scaling -/

/-- Sub-polynomial bound for powers of $\log P + 1$ on $P \ge 1$. -/
theorem exists_log_add_one_pow_le_rpow {k : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ (1 : ℝ), ∀ P ≥ (1 : ℝ), (Real.log P + 1) ^ k ≤ C * P ^ ε := by
  by_cases hk : k = 0
  · subst hk; exact ⟨1, le_rfl, fun P hP ↦ by simpa using Real.one_le_rpow hP hε.le⟩
  · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
    have h1 : (fun x : ℝ ↦ Real.log (3 * x)) =o[Filter.atTop] (fun x : ℝ ↦ (3 * x) ^ (ε / k)) :=
      (isLittleO_log_rpow_atTop (r := ε / k) (by positivity)).comp_tendsto
        (tendsto_id.const_mul_atTop (by norm_num))
    have h2 : (fun x : ℝ ↦ (3 * x) ^ (ε / k)) =O[Filter.atTop] (fun x : ℝ ↦ x ^ (ε / k)) := by
      refine Asymptotics.IsBigO.of_bound (3 ^ (ε / k)) ?_
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
        Real.mul_rpow (by norm_num) hx]
    have ho : (fun x : ℝ ↦ (Real.log (3 * x)) ^ k) =o[Filter.atTop] (fun x : ℝ ↦ x ^ ε) := by
      refine ((h1.trans_isBigO h2).pow hk_pos).congr' (Filter.Eventually.of_forall fun _ ↦ rfl) ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
      rw [← Real.rpow_natCast (x ^ (ε / k)) k, ← Real.rpow_mul hx.le,
        div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hk)]
    obtain ⟨P₀, hP₀⟩ := Filter.eventually_atTop.mp (ho.bound zero_lt_one)
    have hexp1 : (1 : ℝ) ≤ Real.log 3 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have h := Real.exp_bound' (x := 1) (n := 4) zero_le_one (by norm_num)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial_zero, Nat.factorial_succ, one_pow, Nat.cast_one,
        Nat.cast_ofNat, div_one] at h
      norm_num at h
      linarith
    have hlog_le : ∀ P : ℝ, 1 ≤ P → Real.log P + 1 ≤ Real.log (3 * P) := fun P hP ↦ by
      rw [Real.log_mul (by norm_num) (by linarith)]
      linarith
    set C : ℝ := max 1 ((Real.log (3 * max 1 P₀)) ^ k)
    refine ⟨C, le_max_left _ _, fun P hP ↦ ?_⟩
    have hpow_le : (Real.log P + 1) ^ k ≤ (Real.log (3 * P)) ^ k :=
      pow_le_pow_left₀ (add_nonneg (Real.log_nonneg hP) zero_le_one) (hlog_le P hP) k
    refine hpow_le.trans ?_
    by_cases hP_ge : P₀ ≤ P
    · have hb := hP₀ P hP_ge
      rw [Real.norm_of_nonneg (pow_nonneg (Real.log_nonneg (by linarith)) k),
        Real.norm_of_nonneg (by positivity), one_mul] at hb
      exact hb.trans (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
    · calc (Real.log (3 * P)) ^ k ≤ (Real.log (3 * max 1 P₀)) ^ k := pow_le_pow_left₀
            (Real.log_nonneg (by linarith))
            (Real.log_le_log (by linarith) (by linarith [le_max_right (1 : ℝ) P₀])) k
        _ ≤ C * 1 := by linarith [le_max_right (1 : ℝ) ((Real.log (3 * max 1 P₀)) ^ k)]
        _ ≤ C * P ^ ε := mul_le_mul_of_nonneg_left (Real.one_le_rpow hP hε.le)
            (le_trans zero_le_one (le_max_left _ _))

/-- Sum of $\gcd(q, h)^{1/2}$ over $1 \le h \le X$ is bounded by $\tau(q) X$ for $X \ge 0$ and
$q \ge 1$. -/
theorem sum_Icc_gcd_rpow_half_le {q : ℕ} (hq : 1 ≤ q) (X : ℝ) (hX : 0 ≤ X) :
    ∑ h ∈ Finset.Icc 1 ⌊X⌋₊, (Nat.gcd q h : ℝ) ^ (1 / 2 : ℝ) ≤ (q.divisors.card : ℝ) * X := by
  have hq0 : q ≠ 0 := by omega
  have hle_sum : ∀ h ∈ Finset.Icc 1 ⌊X⌋₊,
      (Nat.gcd q h : ℝ) ^ (1 / 2 : ℝ) ≤
        ∑ g ∈ q.divisors, if g ∣ h then (g : ℝ) ^ (1 / 2 : ℝ) else 0 := fun h _ ↦ by
    have hg_mem : Nat.gcd q h ∈ q.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left q h, hq0⟩
    exact Finset.single_le_sum (fun g _ ↦ by split_ifs <;> positivity) hg_mem |>.trans_eq'
      (by simp [Nat.gcd_dvd_right q h])
  calc ∑ h ∈ Finset.Icc 1 ⌊X⌋₊, (Nat.gcd q h : ℝ) ^ (1 / 2 : ℝ)
      ≤ ∑ h ∈ Finset.Icc 1 ⌊X⌋₊, ∑ g ∈ q.divisors, if g ∣ h then (g : ℝ) ^ (1 / 2 : ℝ) else 0 :=
        Finset.sum_le_sum hle_sum
    _ = ∑ g ∈ q.divisors, (g : ℝ) ^ (1 / 2 : ℝ) *
          (((Finset.Icc 1 ⌊X⌋₊).filter (g ∣ ·)).card : ℝ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ g ∈ q.divisors, (g : ℝ) ^ (1 / 2 : ℝ) * (X / (g : ℝ)) := by
        refine Finset.sum_le_sum fun g hg ↦ ?_
        have hg_pos : 0 < g := Nat.pos_of_mem_divisors hg
        have hg_posR : (0 : ℝ) < g := Nat.cast_pos.mpr hg_pos
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hsub : (Finset.Icc 1 ⌊X⌋₊).filter (g ∣ ·) ⊆
            (Finset.Icc 1 (⌊X⌋₊ / g)).image (g * ·) := by
          intro h hh
          rw [Finset.mem_filter, Finset.mem_Icc] at hh
          rcases hh.2 with ⟨k, rfl⟩
          have hk1 : 1 ≤ k := by
            by_contra hk0
            have : k = 0 := by omega
            subst this; simp at hh
          exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr
            ⟨hk1, (Nat.le_div_iff_mul_le hg_pos).mpr (mul_comm g k ▸ hh.1.2)⟩, rfl⟩
        have hcard : (((Finset.Icc 1 ⌊X⌋₊).filter (g ∣ ·)).card : ℝ) ≤ (⌊X⌋₊ / g : ℕ) := by
          exact_mod_cast (Finset.card_le_card hsub).trans
            (Finset.card_image_le.trans (by simp [Nat.card_Icc]))
        have hdiv : ((⌊X⌋₊ / g : ℕ) : ℝ) ≤ X / g := by
          rw [le_div_iff₀ hg_posR]
          exact (by exact_mod_cast Nat.div_mul_le_self ⌊X⌋₊ g :
            ((⌊X⌋₊ / g : ℕ) : ℝ) * g ≤ ⌊X⌋₊).trans (Nat.floor_le hX)
        exact hcard.trans hdiv
    _ ≤ ∑ _g ∈ q.divisors, X := by
        refine Finset.sum_le_sum fun g hg ↦ ?_
        have hg1 : 1 ≤ g := Nat.pos_of_mem_divisors hg
        have hg_posR : (0 : ℝ) < g := Nat.cast_pos.mpr hg1
        have hg_ge1 : (1 : ℝ) ≤ g := by exact_mod_cast hg1
        have hpow : (g : ℝ) ^ (1 / 2 : ℝ) * (g : ℝ)⁻¹ ≤ 1 := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hg_posR,
            show (1 / 2 : ℝ) + (-1 : ℝ) = -(1 / 2 : ℝ) by norm_num]
          exact Real.rpow_le_one_of_one_le_of_nonpos hg_ge1 (by norm_num)
        calc (g : ℝ) ^ (1 / 2 : ℝ) * (X / g) = X * ((g : ℝ) ^ (1 / 2 : ℝ) * (g : ℝ)⁻¹) := by ring
          _ ≤ X * 1 := mul_le_mul_of_nonneg_left hpow hX
          _ = X := mul_one X
    _ = (q.divisors.card : ℝ) * X := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Common-divisor scaling for complete quadratic Gauss sums: for $q \ge 1$ and $g \ge 1$ with
$g \mid q$, $g \mid a_1$, and $g \mid a_2$,
$(q / g)^{-1} S(q / g, a_1 / g, a_2 / g) = q^{-1} S(q, a_1, a_2)$. -/
theorem inv_mul_quadGaussSum_mul_left {q g : ℕ} (hq : 1 ≤ q) (hg : g ∣ q) {a₁ a₂ : ℤ}
    (ha₁ : (g : ℤ) ∣ a₁) (ha₂ : (g : ℤ) ∣ a₂) :
    ((q / g : ℕ) : ℂ)⁻¹ * quadGaussSum (q / g) (a₁ / (g : ℤ)) (a₂ / (g : ℤ)) =
      (q : ℂ)⁻¹ * quadGaussSum q a₁ a₂ := by
  have hg_pos : 1 ≤ g := Nat.pos_of_dvd_of_pos hg hq
  have hqg_pos : 1 ≤ q / g := Nat.div_pos (Nat.le_of_dvd hq hg) hg_pos
  have ha₁' : a₁ = (g : ℤ) * (a₁ / (g : ℤ)) := (Int.mul_ediv_cancel' ha₁).symm
  have ha₂' : a₂ = (g : ℤ) * (a₂ / (g : ℤ)) := (Int.mul_ediv_cancel' ha₂).symm
  have hq' : q = g * (q / g) := (Nat.mul_div_cancel' hg).symm
  set a₁' := a₁ / (g : ℤ)
  set a₂' := a₂ / (g : ℤ)
  set q₀ := q / g
  set D₀ := Nat.gcd a₁'.natAbs (Nat.gcd a₂'.natAbs q₀)
  have hD_eq : Nat.gcd a₁.natAbs (Nat.gcd a₂.natAbs q) = g * D₀ := by
    have h1 : a₁.natAbs = g * a₁'.natAbs := by
      conv_lhs => rw [ha₁', Int.natAbs_mul, Int.natAbs_natCast]
    have h2 : a₂.natAbs = g * a₂'.natAbs := by
      conv_lhs => rw [ha₂', Int.natAbs_mul, Int.natAbs_natCast]
    conv_lhs => rw [h1, h2, hq', Nat.gcd_mul_left, Nat.gcd_mul_left]
  have hq_div : q / Nat.gcd a₁.natAbs (Nat.gcd a₂.natAbs q) = q₀ / D₀ := by
    rw [hD_eq, hq', Nat.mul_div_mul_left _ _ hg_pos]
  have ha₁_div : a₁ / (Nat.gcd a₁.natAbs (Nat.gcd a₂.natAbs q) : ℤ) = a₁' / (D₀ : ℤ) := by
    rw [hD_eq, Nat.cast_mul]
    conv_lhs => rw [ha₁']
    exact Int.mul_ediv_mul_of_pos _ _ (by exact_mod_cast hg_pos)
  have ha₂_div : a₂ / (Nat.gcd a₁.natAbs (Nat.gcd a₂.natAbs q) : ℤ) = a₂' / (D₀ : ℤ) := by
    rw [hD_eq, Nat.cast_mul]
    conv_lhs => rw [ha₂']
    exact Int.mul_ediv_mul_of_pos _ _ (by exact_mod_cast hg_pos)
  rw [inv_mul_quadGaussSum_eq_gcd hq a₁ a₂, inv_mul_quadGaussSum_eq_gcd hqg_pos a₁' a₂',
    hq_div, ha₁_div, ha₂_div]

/-! ### Lemma 3.1 (`\label{L34}`): First Poisson summation on major arcs -/

private lemma gcd_three_mul_coprime_le {q h a d₀ : ℕ} (hq : 1 ≤ q) (ha : Nat.Coprime a q)
    (hd₀ : Nat.Coprime d₀ q) :
    Nat.gcd (3 * a * h * d₀) q ≤ 3 * Nat.gcd q h := by
  have hcop : Nat.Coprime (a * d₀) q := ha.mul_left hd₀
  have hmul : 3 * a * h * d₀ = (3 * h) * (a * d₀) := by ring
  rw [hmul, Nat.gcd_comm _ q, Nat.Coprime.gcd_mul_right_cancel_right (3 * h) hcop]
  have hdvd : Nat.gcd q (3 * h) ∣ 3 * Nat.gcd q h := by
    rw [← Nat.gcd_mul_left]
    exact Nat.dvd_gcd (dvd_mul_of_dvd_right (Nat.gcd_dvd_left q (3 * h)) 3)
      (Nat.gcd_dvd_right q (3 * h))
  exact Nat.le_of_dvd (Nat.mul_pos (by norm_num) (Nat.gcd_pos_of_pos_left h hq)) hdvd

private lemma norm_quadWeylSumDyadic_sub_firstPoisson_term_le {P : ℝ} (hP : 1 ≤ P)
    {q a d h : ℕ} (hq1 : 1 ≤ q) (hqP : (q : ℝ) ≤ P) (ha : Nat.Coprime a q)
    (hd1 : 1 ≤ d) (hh1 : 1 ≤ h) (hhd : (d : ℝ) * (h : ℝ) ≤ Real.sqrt P)
    {α : ℝ} (hα : α ∈ cubeMajorArc P (Real.sqrt P) q a) :
    let β := α - (a : ℝ) / q
    ‖stdExp (α * (d : ℝ) ^ 3 * (h : ℝ) ^ 3) *
        quadWeylSumDyadic (3 * α * (d : ℝ) ^ 3 * (h : ℝ) ^ 2)
          (3 * α * (d : ℝ) ^ 3 * (h : ℝ)) (P / d) -
      stdExp (α * (d : ℝ) ^ 3 * (h : ℝ) ^ 3) *
        ((q : ℂ)⁻¹ * quadGaussSum q (3 * (a : ℤ) * (d : ℤ) ^ 3 * (h : ℤ) ^ 2)
          (3 * (a : ℤ) * (d : ℤ) ^ 3 * (h : ℤ))) *
        ((d : ℂ)⁻¹ * dyadicQuadOscIntegral (3 * (h : ℝ) ^ 2 * (d : ℝ) ^ 2 * β)
          (3 * (h : ℝ) * (d : ℝ) * β) P)‖ ≤
      2 * C_quadWeyl * (3 : ℝ) ^ (1 / 2 : ℝ) * (Nat.gcd q h : ℝ) ^ (1 / 2 : ℝ) *
        (3 * P) ^ (1 / 2 : ℝ) * (Real.log P + 1) := by
  intro β
  have hP_pos : 0 < P := lt_of_lt_of_le zero_lt_one hP
  have hH_pos : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP_pos
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have hα_arc := (mem_cubeMajorArc_iff.mp hα).2
  let g : ℕ := Nat.gcd q (d ^ 3)
  let q₀ : ℕ := q / g
  let d₀ : ℕ := d ^ 3 / g
  have hg_dvd_q : g ∣ q := Nat.gcd_dvd_left q (d ^ 3)
  have hg_dvd_d3 : g ∣ d ^ 3 := Nat.gcd_dvd_right q (d ^ 3)
  have hg_pos : 1 ≤ g := Nat.pos_of_dvd_of_pos hg_dvd_q hq1
  have hq₀1 : 1 ≤ q₀ := Nat.div_pos (Nat.le_of_dvd hq1 hg_dvd_q) hg_pos
  have hq₀_le_q : q₀ ≤ q := Nat.div_le_self q g
  have hq₀_posR : (0 : ℝ) < q₀ := Nat.cast_pos.mpr hq₀1
  have hcop_q₀_d₀ : Nat.Coprime d₀ q₀ := (Nat.coprime_div_gcd_div_gcd hg_pos).symm
  have hcop_a_q₀ : Nat.Coprime a q₀ := ha.coprime_dvd_right (Nat.div_dvd_of_dvd hg_dvd_q)
  let a₁ : ℤ := 3 * (a : ℤ) * (h : ℤ) ^ 2 * (d₀ : ℤ)
  let a₂ : ℤ := 3 * (a : ℤ) * (h : ℤ) * (d₀ : ℤ)
  let α₁ : ℝ := 3 * α * (d : ℝ) ^ 3 * (h : ℝ) ^ 2
  let α₂ : ℝ := 3 * α * (d : ℝ) ^ 3 * (h : ℝ)
  have hβ_bound : |β| ≤ 1 / (6 * Real.sqrt P * P * (q : ℝ)) := by
    have h1 : |(q : ℝ) * β| ≤ 1 / (6 * Real.sqrt P * P) := by
      rwa [show (q : ℝ) * β = (q : ℝ) * α - (a : ℝ) by dsimp only [β]; field_simp [hq_pos.ne']]
    rw [abs_mul, abs_of_pos hq_pos] at h1
    rw [le_div_iff₀ (by positivity)]
    have h2 : (q : ℝ) * |β| * (6 * Real.sqrt P * P) ≤ 1 := (le_div_iff₀ (by positivity)).mp h1
    linarith
  have hrat : (a : ℝ) * (d : ℝ) ^ 3 / (q : ℝ) = (a : ℝ) * (d₀ : ℝ) / (q₀ : ℝ) := by
    have hq_eq : (q : ℝ) = (g : ℝ) * (q₀ : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel' hg_dvd_q).symm
    have hd_eq : (d : ℝ) ^ 3 = (g : ℝ) * (d₀ : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel' hg_dvd_d3).symm
    have hg_neR : (g : ℝ) ≠ 0 := by positivity
    rw [hq_eq, hd_eq]; field_simp [hg_neR, hq₀_posR.ne']
  have hdiff1 : α₁ - (a₁ : ℝ) / (q₀ : ℝ) = 3 * (h : ℝ) ^ 2 * (d : ℝ) ^ 3 * β := by
    dsimp only [α₁, a₁, β]
    push_cast
    have h1 : 3 * (a : ℝ) * (h : ℝ) ^ 2 * (d₀ : ℝ) / (q₀ : ℝ) =
        3 * ((a : ℝ) * (d₀ : ℝ) / (q₀ : ℝ)) * (h : ℝ) ^ 2 := by ring
    rw [h1, ← hrat]; ring
  have hdiff2 : α₂ - (a₂ : ℝ) / (q₀ : ℝ) = 3 * (h : ℝ) * (d : ℝ) ^ 3 * β := by
    dsimp only [α₂, a₂, β]
    push_cast
    have h1 : 3 * (a : ℝ) * (h : ℝ) * (d₀ : ℝ) / (q₀ : ℝ) =
        3 * ((a : ℝ) * (d₀ : ℝ) / (q₀ : ℝ)) * (h : ℝ) := by ring
    rw [h1, ← hrat]; ring
  have hβ₁_le : |α₁ - (a₁ : ℝ) / (q₀ : ℝ)| ≤ 1 / (2 * (q₀ : ℝ)) := by
    rw [hdiff1, abs_mul, abs_of_nonneg (by positivity)]
    have hhd_cube : 3 * (h : ℝ) ^ 2 * (d : ℝ) ^ 3 ≤ 3 * Real.sqrt P * P := by
      have hsq : (d : ℝ) ^ 2 * (h : ℝ) ^ 2 ≤ P := by
        have := mul_le_mul hhd hhd (by positivity) hH_pos.le
        rw [Real.mul_self_sqrt hP_pos.le] at this
        linarith [show ((d : ℝ) * h) * ((d : ℝ) * h) = (d : ℝ) ^ 2 * (h : ℝ) ^ 2 by ring]
      have hd_le_H : (d : ℝ) ≤ Real.sqrt P := by
        have h1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh1
        nlinarith
      calc 3 * (h : ℝ) ^ 2 * (d : ℝ) ^ 3
          = 3 * (d : ℝ) * ((d : ℝ) ^ 2 * (h : ℝ) ^ 2) := by ring
        _ ≤ 3 * Real.sqrt P * P := mul_le_mul (by linarith) hsq (by positivity) (by positivity)
    calc 3 * (h : ℝ) ^ 2 * (d : ℝ) ^ 3 * |β|
        ≤ (3 * Real.sqrt P * P) * (1 / (6 * Real.sqrt P * P * (q : ℝ))) :=
          mul_le_mul hhd_cube hβ_bound (abs_nonneg _) (by positivity)
      _ = 1 / (2 * (q : ℝ)) := by field_simp [hH_pos.ne', hP_pos.ne', hq_pos.ne']; ring
      _ ≤ 1 / (2 * (q₀ : ℝ)) := by gcongr
  have hgauss_id :
      (q₀ : ℂ)⁻¹ * quadGaussSum q₀ a₁ a₂ =
        (q : ℂ)⁻¹ * quadGaussSum q (3 * (a : ℤ) * (d : ℤ) ^ 3 * (h : ℤ) ^ 2)
          (3 * (a : ℤ) * (d : ℤ) ^ 3 * (h : ℤ)) := by
    obtain ⟨k, hk⟩ := hg_dvd_d3
    have hd₀_eq : d₀ = k := by
      dsimp only [d₀]
      rw [hk, Nat.mul_div_cancel_left _ hg_pos]
    have hgd1 : (g : ℤ) ∣ 3 * (a : ℤ) * (d : ℤ) ^ 3 * (h : ℤ) ^ 2 :=
      ⟨3 * (a : ℤ) * (k : ℤ) * (h : ℤ) ^ 2, by
        have hkZ : (d : ℤ) ^ 3 = (g : ℤ) * (k : ℤ) := by exact_mod_cast hk
        rw [hkZ]; ring⟩
    have hgd2 : (g : ℤ) ∣ 3 * (a : ℤ) * (d : ℤ) ^ 3 * (h : ℤ) :=
      ⟨3 * (a : ℤ) * (k : ℤ) * (h : ℤ), by
        have hkZ : (d : ℤ) ^ 3 = (g : ℤ) * (k : ℤ) := by exact_mod_cast hk
        rw [hkZ]; ring⟩
    have ha₁_eq : (3 * (a : ℤ) * (d : ℤ) ^ 3 * (h : ℤ) ^ 2) / (g : ℤ) = a₁ := by
      have hkZ : (d : ℤ) ^ 3 = (g : ℤ) * (k : ℤ) := by exact_mod_cast hk
      rw [show 3 * (a : ℤ) * (d : ℤ) ^ 3 * (h : ℤ) ^ 2 =
          (g : ℤ) * (3 * (a : ℤ) * (k : ℤ) * (h : ℤ) ^ 2) by rw [hkZ]; ring,
        Int.mul_ediv_cancel_left _ (by positivity)]
      dsimp only [a₁]; rw [hd₀_eq]; ring
    have ha₂_eq : (3 * (a : ℤ) * (d : ℤ) ^ 3 * (h : ℤ)) / (g : ℤ) = a₂ := by
      have hkZ : (d : ℤ) ^ 3 = (g : ℤ) * (k : ℤ) := by exact_mod_cast hk
      rw [show 3 * (a : ℤ) * (d : ℤ) ^ 3 * (h : ℤ) =
          (g : ℤ) * (3 * (a : ℤ) * (k : ℤ) * (h : ℤ)) by rw [hkZ]; ring,
        Int.mul_ediv_cancel_left _ (by positivity)]
      dsimp only [a₂]; rw [hd₀_eq]; ring
    have hmain := inv_mul_quadGaussSum_mul_left hq1 hg_dvd_q hgd1 hgd2
    rwa [ha₁_eq, ha₂_eq] at hmain
  have hJ_scale :
      dyadicQuadOscIntegral (3 * (h : ℝ) ^ 2 * (d : ℝ) ^ 3 * β)
          (3 * (h : ℝ) * (d : ℝ) ^ 3 * β) (P / d) =
        (d : ℝ)⁻¹ * dyadicQuadOscIntegral (3 * (h : ℝ) ^ 2 * (d : ℝ) ^ 2 * β)
          (3 * (h : ℝ) * (d : ℝ) * β) P := by
    have h1 := dyadicQuadOscIntegral_scale hd_pos
      (3 * (h : ℝ) ^ 2 * (d : ℝ) ^ 2 * β) (3 * (h : ℝ) * (d : ℝ) * β) P
    convert h1 using 1
    congr 1 <;> ring
  have hmain_id :
      ((q : ℂ)⁻¹ * quadGaussSum q (3 * (a : ℤ) * (d : ℤ) ^ 3 * (h : ℤ) ^ 2)
          (3 * (a : ℤ) * (d : ℤ) ^ 3 * (h : ℤ))) *
        ((d : ℂ)⁻¹ * dyadicQuadOscIntegral (3 * (h : ℝ) ^ 2 * (d : ℝ) ^ 2 * β)
          (3 * (h : ℝ) * (d : ℝ) * β) P) =
      (q₀ : ℂ)⁻¹ * quadGaussSum q₀ a₁ a₂ *
        (quadOscIntegral (α₁ - (a₁ : ℝ) / q₀) (α₂ - (a₂ : ℝ) / q₀) (2 * (P / d)) -
         quadOscIntegral (α₁ - (a₁ : ℝ) / q₀) (α₂ - (a₂ : ℝ) / q₀) (P / d)) := by
    have hd_inv : ((d : ℂ)⁻¹) * dyadicQuadOscIntegral (3 * (h : ℝ) ^ 2 * (d : ℝ) ^ 2 * β)
        (3 * (h : ℝ) * (d : ℝ) * β) P =
        dyadicQuadOscIntegral (3 * (h : ℝ) ^ 2 * (d : ℝ) ^ 3 * β)
          (3 * (h : ℝ) * (d : ℝ) ^ 3 * β) (P / d) := by
      rw [hJ_scale, Complex.ofReal_inv, Complex.ofReal_natCast]
    rw [← hgauss_id, hd_inv, dyadicQuadOscIntegral_eq_sub, ← hdiff1, ← hdiff2]
  have hsum_id :
      quadWeylSumDyadic α₁ α₂ (P / d) =
        quadWeylSum α₁ α₂ (2 * (P / d)) - quadWeylSum α₁ α₂ (P / d) :=
    quadWeylSumDyadic_eq_sub (by positivity) α₁ α₂
  rw [show quadWeylSumDyadic (3 * α * (d : ℝ) ^ 3 * (h : ℝ) ^ 2)
      (3 * α * (d : ℝ) ^ 3 * (h : ℝ)) (P / d) = quadWeylSumDyadic α₁ α₂ (P / d) from rfl,
    show stdExp (α * (d : ℝ) ^ 3 * (h : ℝ) ^ 3) * quadWeylSumDyadic α₁ α₂ (P / d) -
      stdExp (α * (d : ℝ) ^ 3 * (h : ℝ) ^ 3) *
        ((q : ℂ)⁻¹ * quadGaussSum q (3 * (a : ℤ) * (d : ℤ) ^ 3 * (h : ℤ) ^ 2)
          (3 * (a : ℤ) * (d : ℤ) ^ 3 * (h : ℤ))) *
        ((d : ℂ)⁻¹ * dyadicQuadOscIntegral (3 * (h : ℝ) ^ 2 * (d : ℝ) ^ 2 * β)
          (3 * (h : ℝ) * (d : ℝ) * β) P) =
      stdExp (α * (d : ℝ) ^ 3 * (h : ℝ) ^ 3) *
        (quadWeylSumDyadic α₁ α₂ (P / d) -
          ((q : ℂ)⁻¹ * quadGaussSum q (3 * (a : ℤ) * (d : ℤ) ^ 3 * (h : ℤ) ^ 2)
            (3 * (a : ℤ) * (d : ℤ) ^ 3 * (h : ℤ))) *
          ((d : ℂ)⁻¹ * dyadicQuadOscIntegral (3 * (h : ℝ) ^ 2 * (d : ℝ) ^ 2 * β)
            (3 * (h : ℝ) * (d : ℝ) * β) P)) by ring,
    hmain_id, hsum_id,
    show (quadWeylSum α₁ α₂ (2 * (P / d)) - quadWeylSum α₁ α₂ (P / d)) -
      (q₀ : ℂ)⁻¹ * quadGaussSum q₀ a₁ a₂ *
        (quadOscIntegral (α₁ - (a₁ : ℝ) / q₀) (α₂ - (a₂ : ℝ) / q₀) (2 * (P / d)) -
         quadOscIntegral (α₁ - (a₁ : ℝ) / q₀) (α₂ - (a₂ : ℝ) / q₀) (P / d)) =
      (quadWeylSum α₁ α₂ (2 * (P / d)) - (q₀ : ℂ)⁻¹ * quadGaussSum q₀ a₁ a₂ *
          quadOscIntegral (α₁ - (a₁ : ℝ) / q₀) (α₂ - (a₂ : ℝ) / q₀) (2 * (P / d))) -
        (quadWeylSum α₁ α₂ (P / d) - (q₀ : ℂ)⁻¹ * quadGaussSum q₀ a₁ a₂ *
          quadOscIntegral (α₁ - (a₁ : ℝ) / q₀) (α₂ - (a₂ : ℝ) / q₀) (P / d)) by ring,
    norm_mul, norm_stdExp, one_mul]
  have hE2 := norm_quadWeylSum_sub_approx_le (X := 2 * (P / d)) (a₂ := a₂) (α₁ := α₁) (α₂ := α₂)
    (by positivity) hq₀1 hβ₁_le
  have hE1 := norm_quadWeylSum_sub_approx_le (X := P / d) (a₂ := a₂) (α₁ := α₁) (α₂ := α₂)
    (by positivity) hq₀1 hβ₁_le
  have hgcd_le : (Nat.gcd a₂.natAbs q₀ : ℝ) ^ (1 / 2 : ℝ) ≤
      (3 : ℝ) ^ (1 / 2 : ℝ) * (Nat.gcd q h : ℝ) ^ (1 / 2 : ℝ) := by
    have ha₂_abs : a₂.natAbs = 3 * a * h * d₀ := by
      simp only [a₂, Int.natAbs_mul, Int.natAbs_natCast]; rfl
    have hnat : Nat.gcd a₂.natAbs q₀ ≤ 3 * Nat.gcd q h := by
      rw [ha₂_abs]
      exact (gcd_three_mul_coprime_le hq₀1 hcop_a_q₀ hcop_q₀_d₀).trans
        (Nat.mul_le_mul_left 3 (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left h hq1)
          (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left q₀ h) (Nat.div_dvd_of_dvd hg_dvd_q))
            (Nat.gcd_dvd_right q₀ h))))
    rw [← Real.mul_rpow (by norm_num) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hnat) (by norm_num)
  have hrad_bound : ∀ c : ℝ, 0 ≤ c → c ≤ 2 →
      ((q₀ : ℝ) + (q₀ : ℝ) * (c * (P / d)) ^ 2 * |α₂ - (a₂ : ℝ) / q₀|) ^ (1 / 2 : ℝ) ≤
        (3 * P) ^ (1 / 2 : ℝ) := fun c hc0 hc2 ↦ by
    refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
    have hq₀_leP : (q₀ : ℝ) ≤ P := (Nat.cast_le.mpr hq₀_le_q).trans hqP
    have hterm : (q₀ : ℝ) * (c * (P / d)) ^ 2 * |α₂ - (a₂ : ℝ) / q₀| ≤ 2 * P := by
      rw [hdiff2, abs_mul, abs_of_nonneg (by positivity)]
      have hc2_le : c ^ 2 ≤ 4 := by nlinarith
      have hhd_le : (h : ℝ) * (d : ℝ) ≤ Real.sqrt P := by linarith
      calc (q₀ : ℝ) * (c * (P / d)) ^ 2 * (3 * (h : ℝ) * (d : ℝ) ^ 3 * |β|)
          ≤ (q : ℝ) * (4 * (P ^ 2 / (d : ℝ) ^ 2)) *
              (3 * (h : ℝ) * (d : ℝ) ^ 3 * (1 / (6 * Real.sqrt P * P * (q : ℝ)))) := by
            gcongr
            rw [mul_pow, div_pow]
            exact mul_le_mul_of_nonneg_right hc2_le (by positivity)
        _ = 2 * ((h : ℝ) * (d : ℝ) / Real.sqrt P) * P := by
            field_simp [hq_pos.ne', hd_pos.ne', hH_pos.ne', hP_pos.ne']; ring
        _ ≤ 2 * 1 * P := by
            gcongr; exact (div_le_one hH_pos).mpr hhd_le
        _ = 2 * P := by ring
    linarith
  have hlog_le : Real.log (q₀ : ℝ) + 1 ≤ Real.log P + 1 := by
    gcongr; exact (Nat.cast_le.mpr hq₀_le_q).trans hqP
  have hlog_nn : 0 ≤ Real.log (q₀ : ℝ) + 1 :=
    add_nonneg (Real.log_nonneg (by exact_mod_cast hq₀1)) zero_le_one
  have hC_nn : 0 ≤ C_quadWeyl := C_quadWeyl_pos.le
  have hterm_bound : ∀ c : ℝ, 0 ≤ c → c ≤ 2 →
      C_quadWeyl * (Nat.gcd a₂.natAbs q₀ : ℝ) ^ (1 / 2 : ℝ) *
          ((q₀ : ℝ) + (q₀ : ℝ) * (c * (P / d)) ^ 2 * |α₂ - (a₂ : ℝ) / q₀|) ^ (1 / 2 : ℝ) *
          (Real.log (q₀ : ℝ) + 1) ≤
        C_quadWeyl * (3 : ℝ) ^ (1 / 2 : ℝ) * (Nat.gcd q h : ℝ) ^ (1 / 2 : ℝ) *
          (3 * P) ^ (1 / 2 : ℝ) * (Real.log P + 1) := fun c hc0 hc2 ↦ by
    calc C_quadWeyl * (Nat.gcd a₂.natAbs q₀ : ℝ) ^ (1 / 2 : ℝ) *
            ((q₀ : ℝ) + (q₀ : ℝ) * (c * (P / d)) ^ 2 * |α₂ - (a₂ : ℝ) / q₀|) ^ (1 / 2 : ℝ) *
            (Real.log (q₀ : ℝ) + 1)
        ≤ C_quadWeyl * ((3 : ℝ) ^ (1 / 2 : ℝ) * (Nat.gcd q h : ℝ) ^ (1 / 2 : ℝ)) *
            (3 * P) ^ (1 / 2 : ℝ) * (Real.log P + 1) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hgcd_le hC_nn)
            (hrad_bound c hc0 hc2) (by positivity) (by positivity)) hlog_le hlog_nn
            (by positivity)
      _ = C_quadWeyl * (3 : ℝ) ^ (1 / 2 : ℝ) * (Nat.gcd q h : ℝ) ^ (1 / 2 : ℝ) *
            (3 * P) ^ (1 / 2 : ℝ) * (Real.log P + 1) := by ring
  have hE2' := hE2.trans (hterm_bound 2 (by norm_num) le_rfl)
  have hE1' := hE1.trans (by
    simpa only [one_mul] using hterm_bound 1 zero_le_one (by norm_num))
  exact (norm_sub_le _ _).trans ((add_le_add hE2' hE1').trans_eq (by ring))

/-- Lemma 3.1 (`\label{L34}`): first application of Poisson summation on major arcs.
For every $\varepsilon > 0$, there exists $C > 0$ such that uniformly for $P \ge 1$, $w \ge 1$,
$1 \le q \le P$, $\gcd(a, q) = 1$, and $\alpha \in \mathfrak{M}(q, a)$ with
$\beta = \alpha - a/q$,
$\bigl|F_w(\alpha) - \sum_{d \mid w} \frac{\mu(d)}{q d} \sum_{1 \le h \le \sqrt{P}/d}
e(\alpha d^3 h^3) S(q, 3 a d^3 h^2, 3 a d^3 h) J(3 h^2 d^2 \beta, 3 h d \beta; P)\bigr|
\le C P^{1 + \varepsilon}$. -/
theorem norm_cubicDiffWeylSum_sub_firstPoisson_le :
    ∀ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (P : ℝ), 1 ≤ P → ∀ (w : ℕ), 1 ≤ w →
      ∀ {q a : ℕ}, 1 ≤ q → q ≤ ⌊P⌋₊ → Nat.Coprime a q →
        ∀ {α : ℝ}, α ∈ cubeMajorArc P (Real.sqrt P) q a →
          let β := α - (a : ℝ) / q
          ‖cubicDiffWeylSum P (Real.sqrt P) w α -
              ∑ d ∈ w.divisors, ((μ d : ℂ) / ((q : ℂ) * (d : ℂ))) *
                ∑ h ∈ Finset.Icc 1 ⌊Real.sqrt P / d⌋₊,
                  stdExp (α * (d : ℝ) ^ 3 * (h : ℝ) ^ 3) *
                    quadGaussSum q (3 * (a : ℤ) * (d : ℤ) ^ 3 * (h : ℤ) ^ 2)
                      (3 * (a : ℤ) * (d : ℤ) ^ 3 * (h : ℤ)) *
                    dyadicQuadOscIntegral (3 * (h : ℝ) ^ 2 * (d : ℝ) ^ 2 * β)
                      (3 * (h : ℝ) * (d : ℝ) * β) P‖ ≤ C * P ^ (1 + ε) := by
  intro ε hε
  obtain ⟨C_log, hC_log_ge1, hlog_le⟩ :=
    exists_log_add_one_pow_le_rpow (k := 2) (by positivity : 0 < ε / 2)
  set C_div : ℝ := Nat.divisorRpowBoundConst (ε / 2)
  have hC_div_pos : 0 < C_div := Nat.divisorRpowBoundConst_pos (by positivity)
  set C : ℝ := 6 * C_quadWeyl * C_div * C_log
  have hC_pos : 0 < C := mul_pos (mul_pos (mul_pos (by norm_num) C_quadWeyl_pos) hC_div_pos)
    (lt_of_lt_of_le zero_lt_one hC_log_ge1)
  refine ⟨C, hC_pos, fun P hP w hw q a hq1 hqP ha α hα ↦ ?_⟩
  intro β
  have hP_pos : 0 < P := lt_of_lt_of_le zero_lt_one hP
  have hH_pos : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP_pos
  have hqP_R : (q : ℝ) ≤ P := (Nat.le_floor_iff hP_pos.le).mp hqP
  rw [cubicDiffWeylSum_eq_sum_divisors_quadWeylSumDyadic hP_pos.le hH_pos.le hw α,
    ← Finset.sum_sub_distrib]
  have hterm_norm : ∀ d ∈ w.divisors,
      ‖(μ d : ℂ) * ∑ h ∈ Finset.Icc 1 ⌊Real.sqrt P / d⌋₊,
          stdExp (α * (d : ℝ) ^ 3 * (h : ℝ) ^ 3) *
            quadWeylSumDyadic (3 * α * (d : ℝ) ^ 3 * (h : ℝ) ^ 2)
              (3 * α * (d : ℝ) ^ 3 * (h : ℝ)) (P / d) -
        ((μ d : ℂ) / ((q : ℂ) * (d : ℂ))) * ∑ h ∈ Finset.Icc 1 ⌊Real.sqrt P / d⌋₊,
          stdExp (α * (d : ℝ) ^ 3 * (h : ℝ) ^ 3) *
            quadGaussSum q (3 * (a : ℤ) * (d : ℤ) ^ 3 * (h : ℤ) ^ 2)
              (3 * (a : ℤ) * (d : ℤ) ^ 3 * (h : ℤ)) *
            dyadicQuadOscIntegral (3 * (h : ℝ) ^ 2 * (d : ℝ) ^ 2 * β)
              (3 * (h : ℝ) * (d : ℝ) * β) P‖ ≤
      if d ≤ ⌊Real.sqrt P⌋₊ then
        2 * C_quadWeyl * (3 : ℝ) ^ (1 / 2 : ℝ) * (3 * P) ^ (1 / 2 : ℝ) * (Real.log P + 1) *
          ((q.divisors.card : ℝ) * (Real.sqrt P / d))
      else 0 := by
    intro d hd
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
    have hd_posR : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
    by_cases hd_le : d ≤ ⌊Real.sqrt P⌋₊
    · simp only [hd_le, ↓reduceIte]
      have hμ_le : ‖(μ d : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
      have hfact :
          (μ d : ℂ) * ∑ h ∈ Finset.Icc 1 ⌊Real.sqrt P / d⌋₊,
              stdExp (α * (d : ℝ) ^ 3 * (h : ℝ) ^ 3) *
                quadWeylSumDyadic (3 * α * (d : ℝ) ^ 3 * (h : ℝ) ^ 2)
                  (3 * α * (d : ℝ) ^ 3 * (h : ℝ)) (P / d) -
            ((μ d : ℂ) / ((q : ℂ) * (d : ℂ))) * ∑ h ∈ Finset.Icc 1 ⌊Real.sqrt P / d⌋₊,
              stdExp (α * (d : ℝ) ^ 3 * (h : ℝ) ^ 3) *
                quadGaussSum q (3 * (a : ℤ) * (d : ℤ) ^ 3 * (h : ℤ) ^ 2)
                  (3 * (a : ℤ) * (d : ℤ) ^ 3 * (h : ℤ)) *
                dyadicQuadOscIntegral (3 * (h : ℝ) ^ 2 * (d : ℝ) ^ 2 * β)
                  (3 * (h : ℝ) * (d : ℝ) * β) P =
          (μ d : ℂ) * ∑ h ∈ Finset.Icc 1 ⌊Real.sqrt P / d⌋₊,
            (stdExp (α * (d : ℝ) ^ 3 * (h : ℝ) ^ 3) *
                quadWeylSumDyadic (3 * α * (d : ℝ) ^ 3 * (h : ℝ) ^ 2)
                  (3 * α * (d : ℝ) ^ 3 * (h : ℝ)) (P / d) -
              stdExp (α * (d : ℝ) ^ 3 * (h : ℝ) ^ 3) *
                ((q : ℂ)⁻¹ * quadGaussSum q (3 * (a : ℤ) * (d : ℤ) ^ 3 * (h : ℤ) ^ 2)
                  (3 * (a : ℤ) * (d : ℤ) ^ 3 * (h : ℤ))) *
                ((d : ℂ)⁻¹ * dyadicQuadOscIntegral (3 * (h : ℝ) ^ 2 * (d : ℝ) ^ 2 * β)
                  (3 * (h : ℝ) * (d : ℝ) * β) P)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        have hinv : ((μ d : ℂ) / ((q : ℂ) * (d : ℂ))) = (μ d : ℂ) * ((q : ℂ)⁻¹ * (d : ℂ)⁻¹) := by
          rw [div_eq_mul_inv, mul_inv]
        rw [hinv]
        ring
      rw [hfact, norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) hμ_le).trans ?_
      have hsum_term :
          ‖∑ h ∈ Finset.Icc 1 ⌊Real.sqrt P / d⌋₊,
            (stdExp (α * (d : ℝ) ^ 3 * (h : ℝ) ^ 3) *
                quadWeylSumDyadic (3 * α * (d : ℝ) ^ 3 * (h : ℝ) ^ 2)
                  (3 * α * (d : ℝ) ^ 3 * (h : ℝ)) (P / d) -
              stdExp (α * (d : ℝ) ^ 3 * (h : ℝ) ^ 3) *
                ((q : ℂ)⁻¹ * quadGaussSum q (3 * (a : ℤ) * (d : ℤ) ^ 3 * (h : ℤ) ^ 2)
                  (3 * (a : ℤ) * (d : ℤ) ^ 3 * (h : ℤ))) *
                ((d : ℂ)⁻¹ * dyadicQuadOscIntegral (3 * (h : ℝ) ^ 2 * (d : ℝ) ^ 2 * β)
                  (3 * (h : ℝ) * (d : ℝ) * β) P))‖ ≤
          ∑ h ∈ Finset.Icc 1 ⌊Real.sqrt P / d⌋₊,
            (2 * C_quadWeyl * (3 : ℝ) ^ (1 / 2 : ℝ) * (3 * P) ^ (1 / 2 : ℝ) *
              (Real.log P + 1)) * (Nat.gcd q h : ℝ) ^ (1 / 2 : ℝ) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h hh ↦ ?_)
        rw [Finset.mem_Icc] at hh
        have hhd : (d : ℝ) * (h : ℝ) ≤ Real.sqrt P := by
          have h1 : (h : ℝ) ≤ Real.sqrt P / d := (Nat.le_floor_iff (by positivity)).mp hh.2
          exact (mul_le_mul_of_nonneg_left h1 hd_posR.le).trans_eq (mul_div_cancel₀ _ hd_posR.ne')
        exact (norm_quadWeylSumDyadic_sub_firstPoisson_term_le
          hP hq1 hqP_R ha hd1 hh.1 hhd hα).trans_eq (by ring)
      refine hsum_term.trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_Icc_gcd_rpow_half_le hq1 _ (by positivity))
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) C_quadWeyl_pos.le)
          (by positivity)) (by positivity))
          (add_nonneg (Real.log_nonneg hP) zero_le_one))
    · push Not at hd_le
      have hd_gt : Real.sqrt P < (d : ℝ) := (Nat.floor_lt hH_pos.le).mp hd_le
      have hdiv_lt : Real.sqrt P / d < 1 := (div_lt_one hd_posR).mpr hd_gt
      have hfl0 : ⌊Real.sqrt P / d⌋₊ = 0 := Nat.floor_eq_zero.mpr hdiv_lt
      simp only [show ¬ d ≤ ⌊Real.sqrt P⌋₊ by omega, ↓reduceIte, hfl0, Finset.Icc_eq_empty_of_lt
        Nat.zero_lt_one, Finset.sum_empty, mul_zero, sub_self, norm_zero, le_refl]
  have hsum1 :
      ‖∑ d ∈ w.divisors,
        ((μ d : ℂ) * ∑ h ∈ Finset.Icc 1 ⌊Real.sqrt P / d⌋₊,
            stdExp (α * (d : ℝ) ^ 3 * (h : ℝ) ^ 3) *
              quadWeylSumDyadic (3 * α * (d : ℝ) ^ 3 * (h : ℝ) ^ 2)
                (3 * α * (d : ℝ) ^ 3 * (h : ℝ)) (P / d) -
          ((μ d : ℂ) / ((q : ℂ) * (d : ℂ))) * ∑ h ∈ Finset.Icc 1 ⌊Real.sqrt P / d⌋₊,
            stdExp (α * (d : ℝ) ^ 3 * (h : ℝ) ^ 3) *
              quadGaussSum q (3 * (a : ℤ) * (d : ℤ) ^ 3 * (h : ℤ) ^ 2)
                (3 * (a : ℤ) * (d : ℤ) ^ 3 * (h : ℤ)) *
              dyadicQuadOscIntegral (3 * (h : ℝ) ^ 2 * (d : ℝ) ^ 2 * β)
                (3 * (h : ℝ) * (d : ℝ) * β) P)‖ ≤
      ∑ d ∈ Finset.Icc 1 ⌊Real.sqrt P⌋₊,
        2 * C_quadWeyl * (3 : ℝ) ^ (1 / 2 : ℝ) * (3 * P) ^ (1 / 2 : ℝ) * (Real.log P + 1) *
          ((q.divisors.card : ℝ) * (Real.sqrt P / d)) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm_norm).trans ?_)
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by
      have := C_quadWeyl_pos.le
      have := add_nonneg (Real.log_nonneg hP) zero_le_one
      positivity)
    intro d hd
    rw [Finset.mem_filter, Nat.mem_divisors] at hd
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd.1.1 (by omega), hd.2⟩
  have hsqrt_fl1 : 1 ≤ ⌊Real.sqrt P⌋₊ := by
    rw [Nat.le_floor_iff hH_pos.le, Nat.cast_one]
    exact (Real.le_sqrt' zero_lt_one).mpr (by linarith)
  have hharm : ∑ d ∈ Finset.Icc 1 ⌊Real.sqrt P⌋₊, (d : ℝ)⁻¹ ≤ Real.log P + 1 := by
    refine (Nat.sum_Icc_inv_le_log_add_one hsqrt_fl1).trans ?_
    have hfl_le : (⌊Real.sqrt P⌋₊ : ℝ) ≤ P :=
      (Nat.floor_le hH_pos.le).trans (Real.sqrt_le_iff.mpr ⟨hP_pos.le, by nlinarith⟩)
    gcongr
  have hsum2 :
      (∑ d ∈ Finset.Icc 1 ⌊Real.sqrt P⌋₊,
        2 * C_quadWeyl * (3 : ℝ) ^ (1 / 2 : ℝ) * (3 * P) ^ (1 / 2 : ℝ) * (Real.log P + 1) *
          ((q.divisors.card : ℝ) * (Real.sqrt P / d))) ≤
      6 * C_quadWeyl * (q.divisors.card : ℝ) * P * (Real.log P + 1) ^ 2 := by
    have hrew : (∑ d ∈ Finset.Icc 1 ⌊Real.sqrt P⌋₊,
        2 * C_quadWeyl * (3 : ℝ) ^ (1 / 2 : ℝ) * (3 * P) ^ (1 / 2 : ℝ) * (Real.log P + 1) *
          ((q.divisors.card : ℝ) * (Real.sqrt P / d))) =
        (2 * C_quadWeyl * (3 : ℝ) ^ (1 / 2 : ℝ) * (3 * P) ^ (1 / 2 : ℝ) * (Real.log P + 1) *
          (q.divisors.card : ℝ) * Real.sqrt P) *
          ∑ d ∈ Finset.Icc 1 ⌊Real.sqrt P⌋₊, (d : ℝ)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ by ring
    rw [hrew]
    have h3_sq : (3 : ℝ) ^ (1 / 2 : ℝ) * (3 * P) ^ (1 / 2 : ℝ) * Real.sqrt P = 3 * P := by
      rw [Real.mul_rpow (by norm_num) hP_pos.le, Real.sqrt_eq_rpow]
      calc (3 : ℝ) ^ (1 / 2 : ℝ) * ((3 : ℝ) ^ (1 / 2 : ℝ) * P ^ (1 / 2 : ℝ)) * P ^ (1 / 2 : ℝ)
          = ((3 : ℝ) ^ (1 / 2 : ℝ) * (3 : ℝ) ^ (1 / 2 : ℝ)) *
              (P ^ (1 / 2 : ℝ) * P ^ (1 / 2 : ℝ)) := by ring
        _ = 3 * P := by
            rw [← Real.rpow_add (by norm_num), ← Real.rpow_add hP_pos]
            norm_num
    have hcoef_nn : 0 ≤ 2 * C_quadWeyl * (3 : ℝ) ^ (1 / 2 : ℝ) * (3 * P) ^ (1 / 2 : ℝ) *
        (Real.log P + 1) * (q.divisors.card : ℝ) * Real.sqrt P := by
      have := C_quadWeyl_pos.le
      have := add_nonneg (Real.log_nonneg hP) zero_le_one
      positivity
    refine (mul_le_mul_of_nonneg_left hharm hcoef_nn).trans_eq ?_
    calc 2 * C_quadWeyl * (3 : ℝ) ^ (1 / 2 : ℝ) * (3 * P) ^ (1 / 2 : ℝ) *
          (Real.log P + 1) * (q.divisors.card : ℝ) * Real.sqrt P * (Real.log P + 1)
        = 2 * C_quadWeyl * (q.divisors.card : ℝ) *
            ((3 : ℝ) ^ (1 / 2 : ℝ) * (3 * P) ^ (1 / 2 : ℝ) * Real.sqrt P) *
            (Real.log P + 1) ^ 2 := by ring
      _ = 6 * C_quadWeyl * (q.divisors.card : ℝ) * P * (Real.log P + 1) ^ 2 := by
          rw [h3_sq]; ring
  have hdiv_bound : (q.divisors.card : ℝ) ≤ C_div * P ^ (ε / 2) := by
    have h1 := Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow (by positivity : 0 < ε / 2) q
    refine h1.trans ?_
    gcongr
  have hlog_sq_bound : (Real.log P + 1) ^ 2 ≤ C_log * P ^ (ε / 2) := hlog_le P hP
  refine (hsum1.trans hsum2).trans ?_
  calc 6 * C_quadWeyl * (q.divisors.card : ℝ) * P * (Real.log P + 1) ^ 2
      ≤ 6 * C_quadWeyl * (C_div * P ^ (ε / 2)) * P * (C_log * P ^ (ε / 2)) := by
        have := C_quadWeyl_pos.le
        have := add_nonneg (Real.log_nonneg hP) zero_le_one
        gcongr
    _ = C * (P * (P ^ (ε / 2) * P ^ (ε / 2))) := by dsimp only [C]; ring
    _ = C * P ^ (1 + ε) := by
        rw [← Real.rpow_add hP_pos, show ε / 2 + ε / 2 = ε by ring,
          ← Real.rpow_one_add' hP_pos.le (by positivity)]

/-! ### Lemma 3.3 (`\label{L36}`): Truncation of the divisor sum to $D(\alpha, w)$ -/

/-- Lemma 3.3 (`\label{L36}`): truncation to the squarefree smooth divisor set $D(\alpha, w)$.
For every $\varepsilon > 0$, there exists $C > 0$ such that uniformly for $P \ge 1$, $w \ge 1$,
$1 \le q \le P$, $\gcd(a, q) = 1$, and $\alpha \in \mathfrak{M}(q, a)$ with
$\beta = \alpha - a/q$,
$\|F_w(\alpha) - F^*_w(\alpha)\| \le C P^{1 + \varepsilon}$. -/
theorem norm_cubicDiffWeylSum_sub_majorTruncCubicSum_le :
    ∀ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (P : ℝ), 1 ≤ P → ∀ (w : ℕ), 1 ≤ w →
      ∀ {q a : ℕ}, 1 ≤ q → q ≤ ⌊P⌋₊ → Nat.Coprime a q →
        ∀ {α : ℝ}, α ∈ cubeMajorArc P (Real.sqrt P) q a →
          let β := α - (a : ℝ) / q
          ‖cubicDiffWeylSum P (Real.sqrt P) w α -
              majorTruncCubicSum P β w q a α‖ ≤ C * P ^ (1 + ε) := by
  intro ε hε
  obtain ⟨C₁, hC₁, hL34⟩ := norm_cubicDiffWeylSum_sub_firstPoisson_le ε hε
  obtain ⟨C_log, hC_log_ge1, hlog_le⟩ := exists_log_add_one_pow_le_rpow (k := 2) hε
  refine ⟨C₁ + 96 * C_log, by positivity, fun P hP w hw q a hq1 hqP ha α hα ↦ ?_⟩
  intro β
  have hP_pos : 0 < P := lt_of_lt_of_le zero_lt_one hP
  have hH_pos : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP_pos
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
  have hL34_inst := hL34 P hP w hw hq1 hqP ha hα
  dsimp only at hL34_inst
  let T : ℕ → ℂ := fun d ↦
    ((μ d : ℂ) / ((q : ℂ) * (d : ℂ))) * ∑ h ∈ Finset.Icc 1 ⌊Real.sqrt P / d⌋₊,
      stdExp (α * (d : ℝ) ^ 3 * (h : ℝ) ^ 3) *
        quadGaussSum q (3 * (a : ℤ) * (d : ℤ) ^ 3 * (h : ℤ) ^ 2)
          (3 * (a : ℤ) * (d : ℤ) ^ 3 * (h : ℤ)) *
        dyadicQuadOscIntegral (3 * (h : ℝ) ^ 2 * (d : ℝ) ^ 2 * β)
          (3 * (h : ℝ) * (d : ℝ) * β) P
  have hsub : (∑ d ∈ w.divisors, T d) - majorTruncCubicSum P β w q a α =
      ∑ d ∈ w.divisors.filter (fun d ↦ d ∉ majorTruncDivisorSet P β w), T d := by
    rw [majorTruncCubicSum_def]
    have hsplit := Finset.sum_filter_add_sum_filter_not w.divisors
      (fun d ↦ d ∈ majorTruncDivisorSet P β w) T
    have hflt : w.divisors.filter (fun d ↦ d ∈ majorTruncDivisorSet P β w) =
        majorTruncDivisorSet P β w := by
      ext d; simp only [Finset.mem_filter, mem_majorTruncDivisorSet_iff, Nat.mem_divisors]
      tauto
    rw [hflt] at hsplit
    exact sub_eq_of_eq_add' hsplit.symm
  have htail_term : ∀ d ∈ w.divisors.filter (fun d ↦ d ∉ majorTruncDivisorSet P β w),
      ‖T d‖ ≤ if d ≤ ⌊Real.sqrt P⌋₊ then
        96 * P * (d : ℝ)⁻¹ * ∑ h ∈ Finset.Icc 1 ⌊Real.sqrt P / d⌋₊, (h : ℝ)⁻¹
      else 0 := by
    intro d hd
    rw [Finset.mem_filter, Nat.mem_divisors] at hd
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd.1.1 (by omega)
    have hd_posR : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
    by_cases hd_le : d ≤ ⌊Real.sqrt P⌋₊
    · simp only [hd_le, ↓reduceIte]
      have hd_le_H : (d : ℝ) ≤ Real.sqrt P := (Nat.le_floor_iff hH_pos.le).mp hd_le
      by_cases hsqf : Squarefree d
      · have hβ_gt : 1 / (48 * P ^ 2) < (d : ℝ) * |β| := by
          by_contra hle
          push Not at hle
          exact hd.2 (mem_majorTruncDivisorSet_iff.mpr ⟨hd.1.1, hd.1.2, hsqf, hd_le_H, hle⟩)
        have hμ_le : ‖(μ d : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_intCast]
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
        dsimp only [T]
        rw [norm_mul, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
        have hsum_le :
            ‖∑ h ∈ Finset.Icc 1 ⌊Real.sqrt P / d⌋₊,
              stdExp (α * (d : ℝ) ^ 3 * (h : ℝ) ^ 3) *
                quadGaussSum q (3 * (a : ℤ) * (d : ℤ) ^ 3 * (h : ℤ) ^ 2)
                  (3 * (a : ℤ) * (d : ℤ) ^ 3 * (h : ℤ)) *
                dyadicQuadOscIntegral (3 * (h : ℝ) ^ 2 * (d : ℝ) ^ 2 * β)
                  (3 * (h : ℝ) * (d : ℝ) * β) P‖ ≤
            ∑ h ∈ Finset.Icc 1 ⌊Real.sqrt P / d⌋₊, (q : ℝ) * (96 * P / (h : ℝ)) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h hh ↦ ?_)
          rw [Finset.mem_Icc] at hh
          have hh_posR : (0 : ℝ) < h := Nat.cast_pos.mpr hh.1
          rw [norm_mul, norm_mul, norm_stdExp, one_mul]
          have hS : ‖quadGaussSum q (3 * (a : ℤ) * (d : ℤ) ^ 3 * (h : ℤ) ^ 2)
              (3 * (a : ℤ) * (d : ℤ) ^ 3 * (h : ℤ))‖ ≤ (q : ℝ) := by
            rw [quadGaussSum_def]
            exact (norm_sum_le _ _).trans_eq (by simp [Nat.card_Icc])
          have hJ := norm_dyadicQuadOscIntegral_cubicDiff_le hP_pos.le hh_posR.le hd_posR.le β
          have hden : (h : ℝ) / 48 ≤ 1 + P ^ 2 * (h : ℝ) * (d : ℝ) * |β| := by
            have h1 : 1 / 48 ≤ P ^ 2 * ((d : ℝ) * |β|) := by
              have hmul := mul_le_mul_of_nonneg_left hβ_gt.le (sq_nonneg P)
              have h1' : P ^ 2 * (1 / (48 * P ^ 2)) = 1 / 48 := by field_simp [hP_pos.ne']
              linarith
            have h2 : P ^ 2 * (h : ℝ) * (d : ℝ) * |β| = (h : ℝ) * (P ^ 2 * ((d : ℝ) * |β|)) := by
              ring
            nlinarith
          have hJ' : ‖dyadicQuadOscIntegral (3 * (h : ℝ) ^ 2 * (d : ℝ) ^ 2 * β)
              (3 * (h : ℝ) * (d : ℝ) * β) P‖ ≤ 96 * P / (h : ℝ) := by
            refine hJ.trans ?_
            rw [div_le_div_iff₀ (by positivity) hh_posR]
            nlinarith
          exact mul_le_mul hS hJ' (norm_nonneg _) hq_pos.le
        calc ‖(μ d : ℂ)‖ / ((q : ℝ) * (d : ℝ)) * ‖∑ h ∈ Finset.Icc 1 ⌊Real.sqrt P / d⌋₊, _‖
            ≤ (1 / ((q : ℝ) * (d : ℝ))) *
                ∑ h ∈ Finset.Icc 1 ⌊Real.sqrt P / d⌋₊, (q : ℝ) * (96 * P / (h : ℝ)) := by
              gcongr
          _ = 96 * P * (d : ℝ)⁻¹ * ∑ h ∈ Finset.Icc 1 ⌊Real.sqrt P / d⌋₊, (h : ℝ)⁻¹ := by
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun h _ ↦ ?_
              field_simp [hq_pos.ne', hd_posR.ne']
      · have hμ0 : μ d = 0 := ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsqf
        dsimp only [T]
        rw [hμ0, Int.cast_zero, zero_div, zero_mul, norm_zero]
        positivity
    · push Not at hd_le
      have hd_gt : Real.sqrt P < (d : ℝ) := (Nat.floor_lt hH_pos.le).mp hd_le
      have hfl0 : ⌊Real.sqrt P / d⌋₊ = 0 := Nat.floor_eq_zero.mpr ((div_lt_one hd_posR).mpr hd_gt)
      dsimp only [T]
      simp only [show ¬ d ≤ ⌊Real.sqrt P⌋₊ by omega, ↓reduceIte, hfl0,
        Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty, mul_zero, norm_zero, le_refl]
  have hsqrt_fl1 : 1 ≤ ⌊Real.sqrt P⌋₊ := by
    rw [Nat.le_floor_iff hH_pos.le, Nat.cast_one]
    exact (Real.le_sqrt' zero_lt_one).mpr (by linarith)
  have hharm : ∑ d ∈ Finset.Icc 1 ⌊Real.sqrt P⌋₊, (d : ℝ)⁻¹ ≤ Real.log P + 1 := by
    refine (Nat.sum_Icc_inv_le_log_add_one hsqrt_fl1).trans ?_
    have hfl_le : (⌊Real.sqrt P⌋₊ : ℝ) ≤ P :=
      (Nat.floor_le hH_pos.le).trans (Real.sqrt_le_iff.mpr ⟨hP_pos.le, by nlinarith⟩)
    gcongr
  have htail_bound : ‖(∑ d ∈ w.divisors, T d) - majorTruncCubicSum P β w q a α‖ ≤
      96 * P * (Real.log P + 1) ^ 2 := by
    rw [hsub]
    calc ‖∑ d ∈ w.divisors.filter (fun d ↦ d ∉ majorTruncDivisorSet P β w), T d‖
        ≤ ∑ d ∈ w.divisors.filter (fun d ↦ d ∉ majorTruncDivisorSet P β w), ‖T d‖ :=
          norm_sum_le _ _
      _ ≤ ∑ d ∈ w.divisors.filter (fun d ↦ d ∉ majorTruncDivisorSet P β w),
            (if d ≤ ⌊Real.sqrt P⌋₊ then
              96 * P * (d : ℝ)⁻¹ * ∑ h ∈ Finset.Icc 1 ⌊Real.sqrt P / d⌋₊, (h : ℝ)⁻¹
            else 0) := Finset.sum_le_sum htail_term
      _ = ∑ d ∈ (w.divisors.filter (fun d ↦ d ∉ majorTruncDivisorSet P β w)).filter
              (· ≤ ⌊Real.sqrt P⌋₊),
            96 * P * (d : ℝ)⁻¹ * ∑ h ∈ Finset.Icc 1 ⌊Real.sqrt P / d⌋₊, (h : ℝ)⁻¹ := by
          rw [← Finset.sum_filter]
      _ ≤ ∑ d ∈ Finset.Icc 1 ⌊Real.sqrt P⌋₊,
            96 * P * (d : ℝ)⁻¹ * ∑ h ∈ Finset.Icc 1 ⌊Real.sqrt P / d⌋₊, (h : ℝ)⁻¹ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
          intro d hd
          simp only [Finset.mem_filter, Nat.mem_divisors] at hd
          exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd.1.1.1 (by omega), hd.2⟩
      _ ≤ ∑ d ∈ Finset.Icc 1 ⌊Real.sqrt P⌋₊, 96 * P * (Real.log P + 1) * (d : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun d hd ↦ ?_
          rw [Finset.mem_Icc] at hd
          have hinner : ∑ h ∈ Finset.Icc 1 ⌊Real.sqrt P / d⌋₊, (h : ℝ)⁻¹ ≤ Real.log P + 1 := by
            rcases eq_or_ne ⌊Real.sqrt P / d⌋₊ 0 with h0 | hne
            · rw [h0, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty]
              exact add_nonneg (Real.log_nonneg hP) zero_le_one
            · refine (Nat.sum_Icc_inv_le_log_add_one (Nat.one_le_iff_ne_zero.mpr hne)).trans ?_
              have hfl_le : (⌊Real.sqrt P / d⌋₊ : ℝ) ≤ P := by
                refine (Nat.floor_le (by positivity)).trans ?_
                calc Real.sqrt P / d ≤ Real.sqrt P / 1 := by
                      gcongr; exact_mod_cast hd.1
                  _ = Real.sqrt P := div_one _
                  _ ≤ P := Real.sqrt_le_iff.mpr ⟨hP_pos.le, by nlinarith⟩
              gcongr
          calc 96 * P * (d : ℝ)⁻¹ * ∑ h ∈ Finset.Icc 1 ⌊Real.sqrt P / d⌋₊, (h : ℝ)⁻¹
              ≤ 96 * P * (d : ℝ)⁻¹ * (Real.log P + 1) := by gcongr
            _ = 96 * P * (Real.log P + 1) * (d : ℝ)⁻¹ := by ring
      _ = 96 * P * (Real.log P + 1) * ∑ d ∈ Finset.Icc 1 ⌊Real.sqrt P⌋₊, (d : ℝ)⁻¹ := by
          rw [← Finset.mul_sum]
      _ ≤ 96 * P * (Real.log P + 1) * (Real.log P + 1) := by
          have hnn : 0 ≤ 96 * P * (Real.log P + 1) :=
            mul_nonneg (by positivity) (add_nonneg (Real.log_nonneg hP) zero_le_one)
          exact mul_le_mul_of_nonneg_left hharm hnn
      _ = 96 * P * (Real.log P + 1) ^ 2 := by ring
  have hlog_sq_bound : (Real.log P + 1) ^ 2 ≤ C_log * P ^ ε := hlog_le P hP
  have htail_rpow : ‖(∑ d ∈ w.divisors, T d) - majorTruncCubicSum P β w q a α‖ ≤
      96 * C_log * P ^ (1 + ε) := by
    refine htail_bound.trans ?_
    calc 96 * P * (Real.log P + 1) ^ 2
        ≤ 96 * P * (C_log * P ^ ε) := by gcongr
      _ = 96 * C_log * (P * P ^ ε) := by ring
      _ = 96 * C_log * P ^ (1 + ε) := by rw [← Real.rpow_one_add' hP_pos.le (by positivity)]
  have htri : cubicDiffWeylSum P (Real.sqrt P) w α - majorTruncCubicSum P β w q a α =
      (cubicDiffWeylSum P (Real.sqrt P) w α - ∑ d ∈ w.divisors, T d) +
        ((∑ d ∈ w.divisors, T d) - majorTruncCubicSum P β w q a α) := by ring
  rw [htri]
  exact (norm_add_le _ _).trans (by linarith)

end Papers.arxiv_2409_16795
