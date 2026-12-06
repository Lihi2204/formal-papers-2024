module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mümün Can, Levent Kargın, Mehmet Cenkci,
   Ayhan Dil, "On certain harmonic zeta functions", arXiv:2403.07123,
   https://arxiv.org/abs/2403.07123. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_07123.Defs
public import Papers.arxiv_2403_07123.HurwitzZetaPos
public import Papers.arxiv_2403_07123.HankelContinuation
public import Papers.arxiv_2403_07123.ZetaAValues
public import Papers.arxiv_2403_07123.HarmonicZetaAnalytic

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Multiplication Laws and Harmonic Stieltjes Identities (`prop-raabe`, `hgRaabe`, `ghm`)

Formalizes the Raabe-type multiplication theorem for $\zeta_H(s, a/k)$ in terms of
$\zeta_{A(k)}(s)$, the $k = 1$ identification $\zeta_H(s, 1) = \zeta_{A(1)}(s)$ and
$\gamma_H(m, 1) = \gamma_{A(1)}(m)$, the modular Stieltjes sum $\sum_{a=1}^k \gamma(0, a/k)$,
the multiplication law for $\gamma_H(n, a/k)$, and the closed-form evaluations of $\gamma_H(m, 1)$
and $\gamma_H(m, 1/2)$ from `C_H_Zeta.tex` (§2, §3, §5).

## Main declarations

- `proposition_raabe`, `proposition_raabe_neg_two_mul`: multiplication theorem
  $\sum_{a=1}^k \zeta_H(s, a/k) = k^{s+1} \zeta_{A(k)}(s)$ away from poles and at $-2m$.
- `zetaH_one_eq_zetaA_one`, `gammaH_one_eq_gammaA_one`: $k = 1$ specializations relating
  $\zeta_H(\cdot, 1)$ to $\zeta_{A(1)}$ and $\gamma_H(m, 1)$ to $\gamma_{A(1)}(m)$.
- `sum_stieltjesConst_zero_div`: $\sum_{a=1}^k \gamma(0, a/k) = k(\log k + \gamma)$ via the
  simple-pole residue of `proposition_raabe` at $s = 1$.
- `corollary_hgRaabe`: multiplication identity (`hgRaabe`) for $\sum_{a=1}^k \gamma_H(n, a/k)$.
- `corollary_ghm`: repaired evaluation formula (`ghm`) for $\gamma_H(m, 1)$.
- `corollary_ghm1b2_1`: repaired evaluation formula (`ghm1b2-1`, Eq. `ev2a`) for
  $\gamma_H(m, 1/2)$.

## Source correspondence (`C_H_Zeta.tex`)

- Proposition `prop-raabe` (Eq. `Raabe`, L340–345 & L635–663): `proposition_raabe`,
  `proposition_raabe_neg_two_mul`, `zetaH_one_eq_zetaA_one`.
- Laurent matching at $s = 1$ (L819–832): `gammaH_one_eq_gammaA_one`,
  `sum_stieltjesConst_zero_div`.
- Corollary `hgRaabe` (Eq. `hgRaabe`, L836–847): `corollary_hgRaabe`.
- Corollary `ghm` (L937–949): `corollary_ghm`.
- Corollary `ghm1b2-1` (Eq. `ev2a`, L1404–1415): `corollary_ghm1b2_1`.

## Formalization notes

- Corollary `ghm` (`C_H_Zeta.tex`:942, 945): L942 prints a product
  $+\gamma(m+1)\frac{(-1)^m \psi^{(m+1)}(1)}{m+1}$ instead of the difference
  $+\gamma(m+1) - \frac{(-1)^m \psi^{(m+1)}(1)}{m+1}$, and L945 prints
  $-(-1)^{m-v}\psi^{(m-v)}(1)\gamma(v)$ inside $(-1)^m \sum_{v=0}^m \binom{m}{v}(\cdots)$
  instead of $-(-1)^v\psi^{(m-v)}(1)\gamma(v)$; `corollary_ghm` formalizes the repaired formula.
- Corollary `ghm1b2-1` / Eq. `(ev2a)` (`C_H_Zeta.tex`:1408): prints $\frac{\ln 2}{n+2}$ with a
  stray $n$ in place of $m$; `corollary_ghm1b2_1` formalizes the repaired formula with $m + 2$.
-/

public section

open Complex Real Filter MeasureTheory Finset
open scoped Topology

namespace Papers.arxiv_2403_07123

/-! ### 1. Pole-Exclusion and Dirichlet-Series Helpers for `proposition_raabe` -/

private lemma not_mem_zetaPoles_neg_two_mul {m : ℕ} (hm : 1 ≤ m) :
    -2 * (m : ℂ) ∉ ({(1 : ℂ), 0} ∪ Set.range (fun j : ℕ ↦ 1 - 2 * ((j + 1 : ℕ) : ℂ))) := by
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, not_or,
    not_exists]
  refine ⟨⟨fun h ↦ ?_, fun h ↦ ?_⟩, fun j hj ↦ ?_⟩
  · have hre := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.mul_re, Complex.re_ofNat,
      Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero, Complex.one_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  · have hre := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.mul_re, Complex.re_ofNat,
      Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero, Complex.zero_re] at hre
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  · have hre := congrArg Complex.re hj
    simp only [Complex.neg_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero, Complex.sub_re,
      Complex.one_re] at hre
    have hZ : 1 - 2 * ((j : ℤ) + 1) = -2 * (m : ℤ) := by exact_mod_cast hre
    omega

private lemma eventually_not_mem_zetaPoles_one :
    ∀ᶠ s : ℂ in 𝓝[≠] (1 : ℂ),
      s ∉ ({(1 : ℂ), 0} ∪ Set.range (fun j : ℕ ↦ 1 - 2 * ((j + 1 : ℕ) : ℂ))) := by
  filter_upwards [inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds (1 : ℂ) one_pos))
    self_mem_nhdsWithin] with s ⟨hsb, hs1⟩
  have hnorm : ‖s - 1‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hsb
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, not_or,
    not_exists]
  refine ⟨⟨hs1, fun h0 ↦ by rw [h0, zero_sub, norm_neg, norm_one] at hnorm; linarith⟩,
    fun j hj ↦ ?_⟩
  have hre : ‖s - 1‖ = 2 * ((j : ℝ) + 1) := by
    rw [← hj, show 1 - 2 * ((j + 1 : ℕ) : ℂ) - 1 = ((-(2 * ((j : ℝ) + 1)) : ℝ) : ℂ) by
        push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) j]

private lemma periodicHarmonic_mul_add {k n a : ℕ} (hk : 1 ≤ k) (ha1 : 1 ≤ a) (hak : a ≤ k) :
    periodicHarmonic k (n * k + a) = ∑ j ∈ Finset.range (n + 1), (1 : ℝ) / (j * k + a) := by
  rw [periodicHarmonic_def]
  have hind : ∀ r : ℕ, (periodIndicator k (n * k + a) r : ℝ) / r =
      if r % k = (n * k + a) % k then (1 : ℝ) / r else 0 := by
    intro r; rw [periodIndicator_def]; split_ifs <;> simp
  rw [Finset.sum_congr rfl fun r _ ↦ hind r, ← Finset.sum_filter]
  refine (Finset.sum_bij (fun j _ ↦ j * k + a) (fun j hj ↦ ?_) (fun j₁ _ j₂ _ h ↦ ?_)
    (fun r hr ↦ ?_) (fun j _ ↦ by push_cast; rfl)).symm
  · have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by nlinarith⟩, ?_⟩
    rw [add_comm (j * k) a, mul_comm j k, Nat.add_mul_mod_self_left,
      add_comm (n * k) a, mul_comm n k, Nat.add_mul_mod_self_left]
  · exact Nat.eq_of_mul_eq_mul_right hk (by omega)
  · obtain ⟨hr_icc, hr_mod⟩ := Finset.mem_filter.mp hr
    obtain ⟨hr1, hr_le⟩ := Finset.mem_Icc.mp hr_icc
    rw [add_comm (n * k) a, mul_comm n k, Nat.add_mul_mod_self_left] at hr_mod
    rcases lt_or_eq_of_le hak with hak_lt | hak_eq
    · rw [Nat.mod_eq_of_lt hak_lt] at hr_mod
      have hdiv := Nat.div_add_mod r k
      have hq_le : r / k ≤ n := Nat.le_of_mul_le_mul_left (by nlinarith) hk
      exact ⟨r / k, Finset.mem_range.mpr (by omega), by nlinarith⟩
    · rw [hak_eq, Nat.mod_self] at hr_mod
      have hdiv := Nat.div_add_mod r k
      rw [hr_mod, add_zero] at hdiv
      have hkr : k ≤ r := by
        by_contra hlt
        rw [Nat.mod_eq_of_lt (by omega)] at hr_mod
        omega
      have hq_pos : 1 ≤ r / k := Nat.div_pos hkr hk
      have hq_le : r / k ≤ n + 1 := Nat.le_of_mul_le_mul_left (by nlinarith) hk
      refine ⟨r / k - 1, Finset.mem_range.mpr (by omega), ?_⟩
      have hsub1 : (r / k - 1) * k + k = r / k * k := by
        have := Nat.sub_add_cancel hq_pos
        calc (r / k - 1) * k + k = (r / k - 1 + 1) * k := by ring
          _ = r / k * k := by rw [this]
      rw [hak_eq]
      nlinarith

private lemma shiftedHarmonic_div_eq {k : ℕ} (hk : 1 ≤ k) (n : ℕ) {a : ℕ} (ha1 : 1 ≤ a)
    (hak : a ≤ k) (s : ℂ) :
    shiftedHarmonic n (((a : ℝ) / k : ℝ) : ℂ) / ((n : ℂ) + (((a : ℝ) / k : ℝ) : ℂ)) ^ s =
      (k : ℂ) ^ (s + 1) *
        ((periodicHarmonic k (n * k + a) : ℂ) / ((n * k + a : ℕ) : ℂ) ^ s) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsh : shiftedHarmonic n (((a : ℝ) / k : ℝ) : ℂ) =
      (k : ℂ) * (periodicHarmonic k (n * k + a) : ℂ) := by
    rw [shiftedHarmonic_def, periodicHarmonic_mul_add hk ha1 hak, Complex.ofReal_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hden : (j : ℂ) + (((a : ℝ) / k : ℝ) : ℂ) = ((j * k + a : ℕ) : ℂ) / (k : ℂ) := by
      push_cast; field_simp [hk_ne]
    rw [hden, inv_div]
    push_cast; ring
  have hpow : ((n : ℂ) + (((a : ℝ) / k : ℝ) : ℂ)) ^ s * (k : ℂ) ^ s =
      ((n * k + a : ℕ) : ℂ) ^ s := by
    have hbase : (n : ℂ) + (((a : ℝ) / k : ℝ) : ℂ) =
        ((((n * k + a : ℕ) : ℝ) / (k : ℝ) : ℝ) : ℂ) := by
      push_cast; field_simp [hk_ne]
    have hnn : 0 ≤ ((n * k + a : ℕ) : ℝ) / (k : ℝ) := by positivity
    rw [hbase, ← Complex.ofReal_natCast k, ← Complex.mul_cpow_ofReal_nonneg hnn hk_pos.le s,
      ← Complex.ofReal_mul, div_mul_cancel₀ _ hk_pos.ne', Complex.ofReal_natCast]
  have hks_ne : (k : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hk_ne)
  have hnum_ne : ((n * k + a : ℕ) : ℂ) ^ s ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (.inl (Nat.cast_ne_zero.mpr (by omega)))
  have hden_ne : ((n : ℂ) + (((a : ℝ) / k : ℝ) : ℂ)) ^ s ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hpow; exact hnum_ne hpow.symm
  have hks1 : (k : ℂ) ^ (s + 1) = (k : ℂ) ^ s * (k : ℂ) := by
    rw [Complex.cpow_add _ _ hk_ne, Complex.cpow_one]
  rw [hsh, hks1, ← hpow]
  field_simp [hden_ne, hks_ne]

private lemma proposition_raabe_of_re_gt_one {k : ℕ} (hk : 1 ≤ k) {s : ℂ} (hs : 1 < s.re) :
    ∑ a ∈ Finset.Icc 1 k, zetaH s ((a : ℝ) / k) = (k : ℂ) ^ (s + 1) * zetaA k s := by
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk1_ne : (k : ℂ) ^ (s + 1) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hk_ne)
  let f : ℕ → ℂ := fun m ↦ (periodicHarmonic k (m + 1) : ℂ) / ((m + 1 : ℕ) : ℂ) ^ s
  let g : Fin k → ℕ → ℂ := fun i m ↦ if m % k = i.1 then f m else 0
  have hg_sum : ∀ i : Fin k, HasSum (g i)
      (((k : ℂ) ^ (s + 1))⁻¹ * zetaH s (((i.1 + 1 : ℕ) : ℝ) / k)) := fun i ↦ by
    have ha1 : 1 ≤ i.1 + 1 := by omega
    have hak : i.1 + 1 ≤ k := i.2
    have ha_pos : 0 < ((i.1 + 1 : ℕ) : ℝ) / k := by positivity
    have hz : HasSum (fun n : ℕ ↦ (k : ℂ) ^ (s + 1) * f (n * k + i.1))
        (zetaH s (((i.1 + 1 : ℕ) : ℝ) / k)) := by
      refine (hasSum_zetaH ha_pos hs).congr_fun fun n ↦ ?_
      dsimp only [f]
      rw [show n * k + i.1 + 1 = n * k + (i.1 + 1) by omega]
      exact (shiftedHarmonic_div_eq hk n ha1 hak s).symm
    have hz' : HasSum (fun n ↦ f (n * k + i.1))
        (((k : ℂ) ^ (s + 1))⁻¹ * zetaH s (((i.1 + 1 : ℕ) : ℝ) / k)) := by
      refine (hz.mul_left ((k : ℂ) ^ (s + 1))⁻¹).congr_fun fun n ↦ ?_
      rw [← mul_assoc, inv_mul_cancel₀ hk1_ne, one_mul]
    let φ : ℕ → ℕ := fun n ↦ n * k + i.1
    have hφ_inj : Function.Injective φ := fun n₁ n₂ h ↦
      Nat.eq_of_mul_eq_mul_right hk (Nat.add_right_cancel h)
    have hφ_supp : ∀ m ∉ Set.range φ, g i m = 0 := fun m hm ↦ by
      dsimp only [g]
      split_ifs with hmod
      · exact absurd ⟨m / k, by dsimp [φ]; rw [← hmod, mul_comm, Nat.div_add_mod]⟩ hm
      · rfl
    have hmod_eq : ∀ n : ℕ, (n * k + i.1) % k = i.1 := fun n ↦ by
      rw [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.2]
    have hg_comp : (fun n ↦ g i (φ n)) = fun n ↦ f (φ n) := by
      ext n
      dsimp only [g, φ]
      simp [hmod_eq n]
    rw [← Function.Injective.hasSum_iff hφ_inj hφ_supp]
    change HasSum (fun n ↦ g i (φ n)) _
    rw [hg_comp]
    exact hz'
  have hsum_all : HasSum f
      (∑ i : Fin k, ((k : ℂ) ^ (s + 1))⁻¹ * zetaH s (((i.1 + 1 : ℕ) : ℝ) / k)) := by
    refine (hasSum_sum fun i (_ : i ∈ Finset.univ) ↦ hg_sum i).congr_fun fun m ↦ ?_
    dsimp only [g]
    rw [Finset.sum_eq_single ⟨m % k, Nat.mod_lt m hk⟩]
    · simp
    · intro j _ hj; rw [ite_eq_right]; intro heq; exact hj (Fin.ext heq.symm)
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have heq_inv := hsum_all.unique (hasSum_zetaA hk hs)
  have heq_fin :
      ∑ i : Fin k, zetaH s (((i.1 + 1 : ℕ) : ℝ) / k) = (k : ℂ) ^ (s + 1) * zetaA k s := by
    calc ∑ i : Fin k, zetaH s (((i.1 + 1 : ℕ) : ℝ) / k)
        = (k : ℂ) ^ (s + 1) *
            ∑ i : Fin k, ((k : ℂ) ^ (s + 1))⁻¹ * zetaH s (((i.1 + 1 : ℕ) : ℝ) / k) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← mul_assoc, mul_inv_cancel₀ hk1_ne, one_mul]
      _ = (k : ℂ) ^ (s + 1) * zetaA k s := by rw [heq_inv]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ zetaH s (((j + 1 : ℕ) : ℝ) / k)), Finset.range_eq_Ico,
    Finset.sum_Ico_add' (fun a : ℕ ↦ zetaH s ((a : ℝ) / k)) 0 k 1, zero_add,
    Finset.Ico_add_one_right_eq_Icc] at heq_fin
  exact heq_fin

/-! ### 2. Raabe Multiplication Theorem (`prop-raabe`) and $k = 1$ Specializations -/

/-- Raabe multiplication property for $\zeta_H(s, a/k)$ (`C_H_Zeta.tex`, Proposition
`prop-raabe`, Eq. `Raabe`, L340–345 & L635–663): for $k \ge 1$ and
$s \notin \{1, 0\} \cup \{1 - 2j : j \ge 1\}$,
$$\sum_{a=1}^k \zeta_H\left(s, \frac{a}{k}\right) = k^{s+1} \zeta_{A(k)}(s).$$ -/
theorem proposition_raabe {k : ℕ} (hk : 1 ≤ k) {s : ℂ}
    (hs : s ∉ ({(1 : ℂ), 0} ∪ Set.range (fun j : ℕ ↦ 1 - 2 * ((j + 1 : ℕ) : ℂ)))) :
    ∑ a ∈ Finset.Icc 1 k, zetaH s ((a : ℝ) / k) = (k : ℂ) ^ (s + 1) * zetaA k s := by
  let S : Set ℂ := {(1 : ℂ), 0} ∪ Set.range (fun j : ℕ ↦ 1 - 2 * ((j + 1 : ℕ) : ℂ))
  let α : ℝ := min 0 (s.re - 1)
  let U : Set ℂ := {w : ℂ | α < w.re} \ S
  have hpre : IsPreconnected U := isPreconnected_re_gt_sdiff_of_subset_one_sub_nat α fun w hw ↦ by
    rcases hw with (rfl | rfl) | ⟨j, rfl⟩
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨2 * (j + 1), by push_cast; ring⟩
  have hLHS : AnalyticOnNhd ℂ (fun z : ℂ ↦ ∑ a ∈ Finset.Icc 1 k, zetaH z ((a : ℝ) / k)) U := by
    intro z hz
    refine Finset.analyticAt_fun_sum _ fun a ha ↦ ?_
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    exact analyticOnNhd_zetaH (by positivity : 0 < (a : ℝ) / k) z hz.2
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow : AnalyticOnNhd ℂ (fun z : ℂ ↦ (k : ℂ) ^ (z + 1)) U := fun z _ ↦
    ((differentiable_id.add_const 1).const_cpow (Or.inl hk_ne)).analyticAt z
  have hRHS : AnalyticOnNhd ℂ (fun z : ℂ ↦ (k : ℂ) ^ (z + 1) * zetaA k z) U :=
    hpow.mul ((analyticOnNhd_zetaA hk).mono fun _ hw ↦ hw.2)
  have hev : (fun z : ℂ ↦ ∑ a ∈ Finset.Icc 1 k, zetaH z ((a : ℝ) / k)) =ᶠ[𝓝 (2 : ℂ)]
      (fun z : ℂ ↦ (k : ℂ) ^ (z + 1) * zetaA k z) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by simp : (1 : ℝ) < (2 : ℂ).re)] with z hz
    exact proposition_raabe_of_re_gt_one hk hz
  have h2_mem : (2 : ℂ) ∈ U := by
    refine ⟨by dsimp [α]; linarith [min_le_left (0 : ℝ) (s.re - 1)], ?_⟩
    simp only [S, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range,
      not_or, not_exists]
    refine ⟨⟨by norm_num, by norm_num⟩, fun j heq ↦ ?_⟩
    have hre := congrArg Complex.re heq
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat,
      Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero] at hre
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hs_mem : s ∈ U := ⟨by dsimp [α]; linarith [min_le_right (0 : ℝ) (s.re - 1)], hs⟩
  exact hLHS.eqOn_of_preconnected_of_eventuallyEq hRHS hpre h2_mem hev hs_mem

/-- Raabe multiplication identity specialized to negative even integers $s = -2m$ ($m \ge 1$). -/
theorem proposition_raabe_neg_two_mul {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    ∑ a ∈ Finset.Icc 1 k, zetaH (-2 * (m : ℂ)) ((a : ℝ) / k) =
      (k : ℂ) ^ (-2 * (m : ℂ) + 1) * zetaA k (-2 * (m : ℂ)) :=
  proposition_raabe hk (not_mem_zetaPoles_neg_two_mul hm)

/-- Specialization of `proposition_raabe` at $k = 1$: $\zeta_H(s, 1) = \zeta_{A(1)}(s)$ away from
$\{1, 0\} \cup \{1 - 2j : j \ge 1\}$. -/
theorem zetaH_one_eq_zetaA_one {s : ℂ}
    (hs : s ∉ ({(1 : ℂ), 0} ∪ Set.range (fun j : ℕ ↦ 1 - 2 * ((j + 1 : ℕ) : ℂ)))) :
    zetaH s 1 = zetaA 1 s := by
  have h := proposition_raabe (k := 1) le_rfl hs
  simpa using h

/-- Equality of harmonic and periodic-harmonic Stieltjes constants at $k = 1$:
$\gamma_H(m, 1) = \gamma_{A(1)}(m)$ for all $m \in \mathbb{N}$. -/
theorem gammaH_one_eq_gammaA_one (m : ℕ) : gammaH m 1 = gammaA 1 m := by
  obtain ⟨h, hh_an, hh_ev⟩ := exists_analyticAt_zetaH_one zero_lt_one
  have hev_A : (fun z : ℂ ↦ zetaA 1 z - ((1 : ℕ) : ℂ)⁻¹ / (z - 1) ^ 2 -
      ((Real.eulerMascheroniConstant : ℂ) / (1 : ℕ)) / (z - 1)) =ᶠ[𝓝[≠] (1 : ℂ)] h := by
    filter_upwards [hh_ev, eventually_not_mem_zetaPoles_one] with z hz hzp
    rw [← zetaH_one_eq_zetaA_one hzp]
    simpa [stieltjesConst_zero_one] using hz
  rw [← laurentCoeffAtOne_zetaH zero_lt_one m, laurentCoeffAtOne_eq_of_analyticAt m hh_an hh_ev,
    gammaA_def, laurentCoeffAtOne_eq_of_analyticAt m hh_an hev_A]

/-! ### 3. Laurent-Coefficient Helpers and Modular Stieltjes Identities -/

private lemma exists_analyticAt_laurent_sum {ι : Type*} (t : Finset ι)
    {f : ι → ℂ → ℂ} {c₂ c₁ : ι → ℂ}
    (hf : ∀ i ∈ t, ∃ h : ℂ → ℂ, AnalyticAt ℂ h 1 ∧
      (fun z ↦ f i z - c₂ i / (z - 1) ^ 2 - c₁ i / (z - 1)) =ᶠ[𝓝[≠] (1 : ℂ)] h) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h 1 ∧
      (fun z ↦ (∑ i ∈ t, f i z) - (∑ i ∈ t, c₂ i) / (z - 1) ^ 2 -
        (∑ i ∈ t, c₁ i) / (z - 1)) =ᶠ[𝓝[≠] (1 : ℂ)] h := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨fun _ ↦ 0, analyticAt_const, Eventually.of_forall fun z ↦ by simp⟩
  | @insert a t ha ih =>
    have ha_reg := hf a (Finset.mem_insert_self a t)
    have ht_reg := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    obtain ⟨h, hh_an, hh_ev⟩ := exists_analyticAt_laurent_add ha_reg ht_reg
    refine ⟨h, hh_an, ?_⟩
    filter_upwards [hh_ev] with z hz
    simpa [Finset.sum_insert ha] using hz

private lemma laurentCoeffAtOne_sum {ι : Type*} (t : Finset ι)
    {f : ι → ℂ → ℂ} {c₂ c₁ : ι → ℂ} (m : ℕ)
    (hf : ∀ i ∈ t, ∃ h : ℂ → ℂ, AnalyticAt ℂ h 1 ∧
      (fun z ↦ f i z - c₂ i / (z - 1) ^ 2 - c₁ i / (z - 1)) =ᶠ[𝓝[≠] (1 : ℂ)] h) :
    laurentCoeffAtOne (fun z ↦ ∑ i ∈ t, f i z) (∑ i ∈ t, c₂ i) (∑ i ∈ t, c₁ i) m =
      ∑ i ∈ t, laurentCoeffAtOne (f i) (c₂ i) (c₁ i) m := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [laurentCoeffAtOne_eq_of_analyticAt (h := fun _ : ℂ ↦ (0 : ℂ)) m analyticAt_const
      (Eventually.of_forall fun z ↦ by simp)]
    cases m with
    | zero => simp
    | succ n => simp
  | @insert a t ha ih =>
    have ha_reg := hf a (Finset.mem_insert_self a t)
    have ht_reg := exists_analyticAt_laurent_sum t fun i hi ↦
      hf i (Finset.mem_insert_of_mem hi)
    have hadd := laurentCoeffAtOne_add m ha_reg ht_reg
    have ih' := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfun : (fun z ↦ ∑ i ∈ insert a t, f i z) = fun z ↦ f a z + ∑ i ∈ t, f i z :=
      funext fun z ↦ Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih']

private lemma exists_analyticAt_sum_zetaH_div_one {k : ℕ} (hk : 1 ≤ k) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h 1 ∧
      (fun z ↦ (∑ a ∈ Finset.Icc 1 k, zetaH z ((a : ℝ) / k)) - (k : ℂ) / (z - 1) ^ 2 -
        (∑ a ∈ Finset.Icc 1 k, stieltjesConst 0 ((a : ℝ) / k)) / (z - 1)) =ᶠ[𝓝[≠] (1 : ℂ)] h := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hterm : ∀ a ∈ Finset.Icc 1 k, ∃ h : ℂ → ℂ, AnalyticAt ℂ h 1 ∧
      (fun z ↦ zetaH z ((a : ℝ) / k) - (1 : ℂ) / (z - 1) ^ 2 -
        stieltjesConst 0 ((a : ℝ) / k) / (z - 1)) =ᶠ[𝓝[≠] (1 : ℂ)] h := fun a ha ↦ by
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ha).1
    exact exists_analyticAt_zetaH_one (div_pos ha_pos hk_pos)
  obtain ⟨h, hh_an, hh_ev⟩ := exists_analyticAt_laurent_sum (Finset.Icc 1 k) hterm
  have hcard : ∑ _a ∈ Finset.Icc 1 k, (1 : ℂ) = (k : ℂ) := by simp
  rw [hcard] at hh_ev
  exact ⟨h, hh_an, hh_ev⟩

private lemma exists_analyticAt_cpow_add_one_mul_zetaA_one {k : ℕ} (hk : 1 ≤ k) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h 1 ∧
      (fun z ↦ (k : ℂ) ^ (z + 1) * zetaA k z - (k : ℂ) / (z - 1) ^ 2 -
        ((k : ℂ) * (Complex.log k + Real.eulerMascheroniConstant)) / (z - 1)) =ᶠ[𝓝[≠]
          (1 : ℂ)] h := by
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 := exists_analyticAt_laurent_cpow_mul (k := (k : ℂ)) hk_ne
    (exists_analyticAt_zetaA_one hk)
  obtain ⟨h, hh_an, hh_ev⟩ := exists_analyticAt_laurent_const_mul (k : ℂ) h1
  refine ⟨h, hh_an, ?_⟩
  have hc2 : (k : ℂ) * ((k : ℂ) * (k : ℂ)⁻¹) = (k : ℂ) := by field_simp [hk_ne]
  have hc1 : (k : ℂ) * ((k : ℂ) * ((Real.eulerMascheroniConstant : ℂ) / k +
      (k : ℂ)⁻¹ * Complex.log k)) =
      (k : ℂ) * (Complex.log k + Real.eulerMascheroniConstant) := by
    field_simp [hk_ne]; ring
  rw [hc2, hc1] at hh_ev
  filter_upwards [hh_ev] with z hz
  have hpow : (k : ℂ) ^ (z + 1) = (k : ℂ) * (k : ℂ) ^ z := by
    rw [Complex.cpow_add _ _ hk_ne, Complex.cpow_one, mul_comm]
  simpa [hpow, mul_assoc] using hz

/-- Modular Stieltjes sum identity from the simple-pole residue of `proposition_raabe` at $s = 1$:
$$\sum_{a=1}^k \gamma\left(0, \frac{a}{k}\right) = k(\log k + \gamma) \qquad (k \ge 1).$$ -/
theorem sum_stieltjesConst_zero_div {k : ℕ} (hk : 1 ≤ k) :
    ∑ a ∈ Finset.Icc 1 k, stieltjesConst 0 ((a : ℝ) / k) =
      (k : ℂ) * (Complex.log k + Real.eulerMascheroniConstant) := by
  obtain ⟨hL, hhL_an, hhL_ev⟩ := exists_analyticAt_sum_zetaH_div_one hk
  obtain ⟨hR, hhR_an, hhR_ev⟩ := exists_analyticAt_cpow_add_one_mul_zetaA_one hk
  let F : ℂ → ℂ := fun z ↦
    (z - 1) * (∑ a ∈ Finset.Icc 1 k, zetaH z ((a : ℝ) / k) - (k : ℂ) / (z - 1) ^ 2)
  have hsub0 : Tendsto (fun z : ℂ ↦ z - 1) (𝓝[≠] (1 : ℂ)) (𝓝 0) := by
    have hc : ContinuousAt (fun z : ℂ ↦ z - 1) 1 := by fun_prop
    simpa using hc.continuousWithinAt.tendsto
  have htL : Tendsto F (𝓝[≠] (1 : ℂ))
      (𝓝 (∑ a ∈ Finset.Icc 1 k, stieltjesConst 0 ((a : ℝ) / k))) := by
    have hlim : Tendsto (fun z : ℂ ↦ (z - 1) * hL z +
        ∑ a ∈ Finset.Icc 1 k, stieltjesConst 0 ((a : ℝ) / k))
        (𝓝[≠] (1 : ℂ)) (𝓝 (∑ a ∈ Finset.Icc 1 k, stieltjesConst 0 ((a : ℝ) / k))) := by
      simpa using
        (hsub0.mul hhL_an.continuousAt.continuousWithinAt.tendsto).add tendsto_const_nhds
    refine hlim.congr' ?_
    filter_upwards [hhL_ev, self_mem_nhdsWithin] with z hz (hz1 : z ≠ 1)
    have hzw : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    dsimp only [F]
    have hz' : ∑ a ∈ Finset.Icc 1 k, zetaH z ((a : ℝ) / k) =
        hL z + (k : ℂ) / (z - 1) ^ 2 +
          (∑ a ∈ Finset.Icc 1 k, stieltjesConst 0 ((a : ℝ) / k)) / (z - 1) := by
      linear_combination hz
    rw [hz']
    field_simp [hzw]; ring
  have htR : Tendsto F (𝓝[≠] (1 : ℂ))
      (𝓝 ((k : ℂ) * (Complex.log k + Real.eulerMascheroniConstant))) := by
    have hlim : Tendsto (fun z : ℂ ↦ (z - 1) * hR z +
        (k : ℂ) * (Complex.log k + Real.eulerMascheroniConstant))
        (𝓝[≠] (1 : ℂ)) (𝓝 ((k : ℂ) * (Complex.log k + Real.eulerMascheroniConstant))) := by
      simpa using
        (hsub0.mul hhR_an.continuousAt.continuousWithinAt.tendsto).add tendsto_const_nhds
    refine hlim.congr' ?_
    filter_upwards [hhR_ev, eventually_not_mem_zetaPoles_one, self_mem_nhdsWithin] with z hz hzp
      (hz1 : z ≠ 1)
    have hzw : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    dsimp only [F]
    rw [proposition_raabe hk hzp]
    have hz' : (k : ℂ) ^ (z + 1) * zetaA k z =
        hR z + (k : ℂ) / (z - 1) ^ 2 +
          ((k : ℂ) * (Complex.log k + Real.eulerMascheroniConstant)) / (z - 1) := by
      linear_combination hz
    rw [hz']
    field_simp [hzw]; ring
  exact tendsto_nhds_unique htL htR

/-! ### 4. Harmonic Stieltjes Identities (`hgRaabe`, `ghm`, `ghm1b2-1`) -/

/-- Multiplication identity for harmonic Hurwitz Stieltjes constants (`C_H_Zeta.tex`, Corollary
`hgRaabe`, Eq. `hgRaabe`, L836–847): for $k \ge 1$ and $n \in \mathbb{N}$,
$$\sum_{a=1}^k \gamma_H\left(n, \frac{a}{k}\right) = (-1)^n \left(\frac{\ln k}{n + 2} +
  \gamma\right) \frac{k \ln^{n+1} k}{n + 1} + k^2 \sum_{j=0}^n \binom{n}{j} (-1)^{n-j}
  \gamma_{A(k)}(j) \ln^{n-j} k.$$ -/
theorem corollary_hgRaabe {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    ∑ a ∈ Finset.Icc 1 k, gammaH n ((a : ℝ) / k) =
      (-1 : ℂ) ^ n * ((Complex.log k / ((n : ℂ) + 2) + Real.eulerMascheroniConstant) *
          (k : ℂ) * (Complex.log k) ^ (n + 1) / ((n : ℂ) + 1)) +
        (k : ℂ) ^ 2 * ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℂ) * (-1 : ℂ) ^ (n - j) * gammaA k j * (Complex.log k) ^ (n - j) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlog_k : (Real.log (k : ℝ) : ℂ) = Complex.log k := by
    rw [Complex.ofReal_log hk_pos.le, Complex.ofReal_natCast]
  have hterm : ∀ a ∈ Finset.Icc 1 k, ∃ h : ℂ → ℂ, AnalyticAt ℂ h 1 ∧
      (fun z ↦ zetaH z ((a : ℝ) / k) - (1 : ℂ) / (z - 1) ^ 2 -
        stieltjesConst 0 ((a : ℝ) / k) / (z - 1)) =ᶠ[𝓝[≠] (1 : ℂ)] h := fun a ha ↦ by
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ha).1
    exact exists_analyticAt_zetaH_one (div_pos ha_pos hk_pos)
  have hLHS_sum :
      laurentCoeffAtOne (fun z ↦ ∑ a ∈ Finset.Icc 1 k, zetaH z ((a : ℝ) / k)) (k : ℂ)
          ((k : ℂ) * (Complex.log k + Real.eulerMascheroniConstant)) n =
        ∑ a ∈ Finset.Icc 1 k, gammaH n ((a : ℝ) / k) := by
    have hs := laurentCoeffAtOne_sum (Finset.Icc 1 k) n hterm
    have hcard : ∑ _a ∈ Finset.Icc 1 k, (1 : ℂ) = (k : ℂ) := by simp
    rw [hcard, sum_stieltjesConst_zero_div hk] at hs
    rw [hs]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ha).1
    exact laurentCoeffAtOne_zetaH (div_pos ha_pos hk_pos) n
  obtain ⟨hR, hhR_an, hhR_ev⟩ := exists_analyticAt_cpow_add_one_mul_zetaA_one hk
  have hL_ev : (fun z ↦ (∑ a ∈ Finset.Icc 1 k, zetaH z ((a : ℝ) / k)) - (k : ℂ) / (z - 1) ^ 2 -
      ((k : ℂ) * (Complex.log k + Real.eulerMascheroniConstant)) / (z - 1)) =ᶠ[𝓝[≠] (1 : ℂ)]
      hR := by
    filter_upwards [hhR_ev, eventually_not_mem_zetaPoles_one] with z hz hzp
    rw [proposition_raabe hk hzp]; exact hz
  have hmatch :
      laurentCoeffAtOne (fun z ↦ ∑ a ∈ Finset.Icc 1 k, zetaH z ((a : ℝ) / k)) (k : ℂ)
          ((k : ℂ) * (Complex.log k + Real.eulerMascheroniConstant)) n =
        laurentCoeffAtOne (fun z ↦ (k : ℂ) ^ (z + 1) * zetaA k z) (k : ℂ)
          ((k : ℂ) * (Complex.log k + Real.eulerMascheroniConstant)) n := by
    rw [laurentCoeffAtOne_eq_of_analyticAt n hhR_an hL_ev,
      laurentCoeffAtOne_eq_of_analyticAt n hhR_an hhR_ev]
  have hA_reg := exists_analyticAt_zetaA_one hk
  have hcpow_reg := exists_analyticAt_laurent_cpow_mul (k := (k : ℂ)) hk_ne hA_reg
  have hconst_mul := laurentCoeffAtOne_const_mul (k : ℂ) n hcpow_reg
  have hcpow_mul := laurentCoeffAtOne_ofReal_cpow_mul hk_pos n hA_reg
  rw [Complex.ofReal_natCast, hlog_k] at hcpow_mul
  have hfun_eq : (fun z ↦ (k : ℂ) * ((k : ℂ) ^ z * zetaA k z)) =
      fun z ↦ (k : ℂ) ^ (z + 1) * zetaA k z := by
    ext z
    rw [← mul_assoc, show (k : ℂ) * (k : ℂ) ^ z = (k : ℂ) ^ (z + 1) by
      rw [Complex.cpow_add _ _ hk_ne, Complex.cpow_one, mul_comm]]
  have hc2 : (k : ℂ) * ((k : ℂ) * (k : ℂ)⁻¹) = (k : ℂ) := by field_simp [hk_ne]
  have hc1 : (k : ℂ) * ((k : ℂ) * ((Real.eulerMascheroniConstant : ℂ) / k +
      (k : ℂ)⁻¹ * Complex.log k)) =
      (k : ℂ) * (Complex.log k + Real.eulerMascheroniConstant) := by
    field_simp [hk_ne]; ring
  rw [hfun_eq, hc2, hc1] at hconst_mul
  rw [← hLHS_sum, hmatch, hconst_mul, hcpow_mul]
  simp_rw [← gammaA_def]
  have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hn2 : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : n + 2 ≠ 0)
  have hlog_pow : Complex.log k ^ (n + 2) = Complex.log k ^ (n + 1) * Complex.log k :=
    pow_succ _ _
  calc (k : ℂ) * ((-1 : ℂ) ^ n *
          ((k : ℂ) * (k : ℂ)⁻¹ * Complex.log k ^ (n + 2) / (((n : ℂ) + 1) * ((n : ℂ) + 2)) +
            (k : ℂ) * ((Real.eulerMascheroniConstant : ℂ) / k) * Complex.log k ^ (n + 1) /
              ((n : ℂ) + 1)) +
          (k : ℂ) * ∑ j ∈ Finset.range (n + 1),
            (n.choose j : ℂ) * (-1 : ℂ) ^ (n - j) * Complex.log k ^ (n - j) * gammaA k j)
      = (-1 : ℂ) ^ n * ((k : ℂ) * ((Complex.log k ^ (n + 1) * Complex.log k) /
            (((n : ℂ) + 1) * ((n : ℂ) + 2)) +
            (Real.eulerMascheroniConstant : ℂ) * Complex.log k ^ (n + 1) / ((n : ℂ) + 1))) +
          (k : ℂ) ^ 2 * ∑ j ∈ Finset.range (n + 1),
            (n.choose j : ℂ) * (-1 : ℂ) ^ (n - j) * gammaA k j * Complex.log k ^ (n - j) := by
        rw [mul_add, ← mul_assoc (k : ℂ) (k : ℂ), ← sq, mul_inv_cancel₀ hk_ne, one_mul,
          mul_div_cancel₀ _ hk_ne, hlog_pow]
        congr 1
        · ring
        · congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = _ := by
        congr 1
        field_simp [hn1, hn2]

/-- Repaired evaluation formula for $\gamma_H(m) = \gamma_H(m, 1)$ (`C_H_Zeta.tex`, Corollary
`ghm`, L937–949; cf. `[KDCC, Proposition 13]`): for $m \in \mathbb{N}$,
$$\gamma_H(m, 1) = (-1)^m \zeta^{(m)}(2) + \gamma(m + 1) -
  \frac{(-1)^m \psi^{(m+1)}(1)}{m + 1} +
  (-1)^m \sum_{v=0}^m \binom{m}{v}\bigl(g_{m-v} i_{v,1} -
    (-1)^v \psi^{(m-v)}(1) \gamma(v)\bigr).$$ -/
theorem corollary_ghm (m : ℕ) :
    gammaH m 1 =
      (-1 : ℂ) ^ m * iteratedDeriv m riemannZeta 2 + stieltjesConst (m + 1) 1 -
        (-1 : ℂ) ^ m * Complex.polygamma (m + 1) 1 / ((m : ℂ) + 1) +
        (-1 : ℂ) ^ m * ∑ v ∈ Finset.range (m + 1),
          (m.choose v : ℂ) * (invGammaDerivAtOne (m - v) * zetaAI v 1 -
            (-1 : ℂ) ^ v * Complex.polygamma (m - v) 1 * stieltjesConst v 1) := by
  rw [gammaH_one_eq_gammaA_one, gammaA_one]

/-- Repaired closed-form formula for $\gamma_H(m, 1/2)$ (`C_H_Zeta.tex`, Corollary `ghm1b2-1`,
Eq. `ev2a`, L1404–1415, fixing $n + 2 \mapsto m + 2$): for $m \in \mathbb{N}$,
$$\gamma_H\left(m, \frac{1}{2}\right) = -\gamma_H(m, 1) +
  (-1)^m \left(\frac{\ln 2}{m + 2} + \gamma\right) \frac{2 \ln^{m+1} 2}{m + 1} +
  4 \sum_{j=0}^m \binom{m}{j} (-1)^{m-j} \gamma_{A(2)}(j) \ln^{m-j} 2.$$ -/
theorem corollary_ghm1b2_1 (m : ℕ) :
    gammaH m (1 / 2) =
      -gammaH m 1 +
        (-1 : ℂ) ^ m * ((Real.log 2 / ((m : ℂ) + 2) + Real.eulerMascheroniConstant) * 2 *
          (Real.log 2 : ℂ) ^ (m + 1) / ((m : ℂ) + 1)) +
        4 * ∑ j ∈ Finset.range (m + 1),
          (m.choose j : ℂ) * (-1 : ℂ) ^ (m - j) * gammaA 2 j * (Real.log 2 : ℂ) ^ (m - j) := by
  have h := corollary_hgRaabe (k := 2) (by omega) m
  have hsum : ∑ a ∈ Finset.Icc (1 : ℕ) 2, gammaH m ((a : ℝ) / ((2 : ℕ) : ℝ)) =
      gammaH m (1 / 2) + gammaH m 1 := by
    rw [show Finset.Icc (1 : ℕ) 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
    norm_num
  have hlog2 : Complex.log (2 : ℂ) = (Real.log 2 : ℂ) := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hsum] at h
  norm_num at h
  rw [hlog2] at h
  linear_combination h

end Papers.arxiv_2403_07123
