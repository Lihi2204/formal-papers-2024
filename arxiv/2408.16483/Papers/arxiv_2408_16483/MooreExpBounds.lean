module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michiel Lassuyt, Emma Vancayseele, Wouter
   Deleersnyder, David Dudal, Sebbe Stouten, Koen Van Den Abeele, "A Novel Interpolation-Based
   Method for Solving the One-Dimensional Wave Equation on a Domain with a Moving Boundary",
   arXiv:2408.16483, https://arxiv.org/abs/2408.16483, DOI:
   https://doi.org/10.1007/s00033-025-02499-6. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_16483.MooreExpSetup
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Convolution Inversion and Analytic Kernel Estimates for Moore's Exponential Series

This module supplies the algebraic convolution inversion and elementary calculus bounds used in
`Papers.arxiv_2408_16483.MooreExpBaseCases` and `Papers.arxiv_2408_16483.MooreDivergence` to
establish the unconditional divergence of Moore's perturbation series for $L(t) = e^{-k t}$
(`\label{sec:moore_coefs_convergence}`, `main.tex:236-269`):

1. **Normalized sequence $S_\ell$, kernel $K(\ell, i)$, and residual $\rho_\ell$**:
   - $S_0 = 1$ and $S_\ell = \tilde{c}_\ell (\pi e)^{2\ell}$ for $\ell \ge 1$.
   - $K(\ell, i) = \left(\frac{|2\ell - 2i - 1|}{2\ell - 1}\right)^{2\ell - 1} e^{2i}$.
   - $\rho_\ell = \sum_{i = 0}^\ell \frac{(-1)^i \pi^{2i}}{(2i + 1)!} S_{\ell - i}$, which for
     $\ell \ge 1$ equals $\sum_{i = 1}^\ell (1 - K(\ell, i)) \frac{(-1)^i \pi^{2i}}{(2i + 1)!}
     S_{\ell - i}$.
   - Exact convolution inversion $S_n = \sum_{\ell = 0}^n \beta_{n - \ell} \rho_\ell$ and
     first-difference identity for $S_n - S_{n - 1}$.
2. **Elementary kernel bounds**:
   - Taylor bounds on $\ln(1 - u)$ and $1 - e^{-x}$.
   - Sharp two-sided Taylor estimates for $1 - K(n, i)$ for $1 \le i \le 5$ and $n \ge 35$.
   - Uniform tail bound $|1 - K(n, i)| \le \frac{8 i^2}{2 n - 1}$ for all $1 \le i \le n$
     when $n \ge 8$.
   - Rational enclosures for $\pi^2$ and $(\pi e)^2$.
-/

public section

namespace Papers.arxiv_2408_16483

open Real Set Filter Topology
open scoped BigOperators

/-! ### 1. Normalized Sequence $S_\ell$, Kernel $K(\ell, i)$, Residual $\rho_\ell$, and Inversion -/

/-- Sign-normalized rescaled coefficient: equals $1$ at $\ell = 0$ and $\tilde{c}_\ell$ for
$\ell \ge 1$. -/
noncomputable def expTildeNorm (ℓ : ℕ) : ℝ :=
  if ℓ = 0 then 1 else mooreExpTildeCoeff ℓ

@[simp]
lemma expTildeNorm_zero : expTildeNorm 0 = 1 := by
  simp [expTildeNorm]

lemma expTildeNorm_of_pos {ℓ : ℕ} (hℓ : 0 < ℓ) :
    expTildeNorm ℓ = mooreExpTildeCoeff ℓ := by
  simp [expTildeNorm, ne_of_gt hℓ]

/-- Rescaled coefficient sequence $S_\ell = a_\ell (\pi e)^{2\ell}$ where $a_0 = 1$ and
$a_\ell = \tilde{c}_\ell$ for $\ell \ge 1$. -/
noncomputable def mooreS (ℓ : ℕ) : ℝ :=
  expTildeNorm ℓ * (Real.pi * Real.exp 1) ^ (2 * ℓ)

lemma mooreS_def (ℓ : ℕ) :
    mooreS ℓ = expTildeNorm ℓ * (Real.pi * Real.exp 1) ^ (2 * ℓ) := by
  rfl

@[simp]
lemma mooreS_zero : mooreS 0 = 1 := by
  simp [mooreS_def]

lemma mooreS_of_pos {ℓ : ℕ} (hℓ : 0 < ℓ) :
    mooreS ℓ = mooreExpTildeCoeff ℓ * (Real.pi * Real.exp 1) ^ (2 * ℓ) := by
  rw [mooreS_def, expTildeNorm_of_pos hℓ]

/-- Positive normalized finite-$\ell$ weight
$$K(\ell, i) = \left(\frac{|2 \ell - 2 i - 1|}{2 \ell - 1}\right)^{2 \ell - 1} e^{2 i}.$$ -/
noncomputable def mooreKernel (ℓ i : ℕ) : ℝ :=
  (|2 * (ℓ : ℝ) - 2 * (i : ℝ) - 1| / (2 * (ℓ : ℝ) - 1)) ^ (2 * ℓ - 1) *
    Real.exp (2 * (i : ℝ))

lemma mooreKernel_def (ℓ i : ℕ) :
    mooreKernel ℓ i =
      (|2 * (ℓ : ℝ) - 2 * (i : ℝ) - 1| / (2 * (ℓ : ℝ) - 1)) ^ (2 * ℓ - 1) *
        Real.exp (2 * (i : ℝ)) := by
  rfl

/-- Exact recurrence for $a_\ell = \text{expTildeNorm}(\ell)$ ($\ell \ge 1$) with nonnegative
weights $\left(\frac{|2\ell - 2i - 1|}{2\ell - 1}\right)^{2\ell - 1}$. -/
theorem expTildeNorm_rec {ℓ : ℕ} (hℓ : 0 < ℓ) :
    expTildeNorm ℓ =
      ∑ i ∈ Finset.Icc 1 ℓ,
        (|2 * (ℓ : ℝ) - 2 * (i : ℝ) - 1| / (2 * (ℓ : ℝ) - 1)) ^ (2 * ℓ - 1) *
          ((-1 : ℝ) ^ (i + 1) / ((2 * i + 1).factorial : ℝ)) * expTildeNorm (ℓ - i) := by
  rw [expTildeNorm_of_pos hℓ, mooreExpTildeCoeff_rec hℓ]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi2 : i ≤ ℓ := (Finset.mem_Icc.mp hi).2
  by_cases hil : i = ℓ
  · subst hil
    simp only [Nat.sub_self, mooreExpTildeCoeff_zero, expTildeNorm_zero]
    have hnum : 2 * (i : ℝ) - 2 * (i : ℝ) - 1 = -1 := by ring
    have hodd : Odd (2 * i - 1) := ⟨i - 1, by omega⟩
    rw [hnum, abs_neg, abs_one, neg_div, Odd.neg_pow hodd]
    ring
  · have hlt : i < ℓ := lt_of_le_of_ne hi2 hil
    have hsub_pos : 0 < ℓ - i := by omega
    have hpos : (0 : ℝ) < 2 * (ℓ : ℝ) - 2 * (i : ℝ) - 1 := by
      have : (i : ℝ) + 1 ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : i + 1 ≤ ℓ)
      linarith
    rw [expTildeNorm_of_pos hsub_pos, abs_of_pos hpos]

/-- Exact recurrence for $S_\ell$ ($\ell \ge 1$) in terms of the kernel $K(\ell, i)$:
$$S_\ell = \sum_{i = 1}^\ell K(\ell, i)
  \frac{(-1)^{i + 1} \pi^{2 i}}{(2 i + 1)!} S_{\ell - i}.$$ -/
theorem mooreS_rec {ℓ : ℕ} (hℓ : 0 < ℓ) :
    mooreS ℓ =
      ∑ i ∈ Finset.Icc 1 ℓ,
        mooreKernel ℓ i * ((-1 : ℝ) ^ (i + 1) * Real.pi ^ (2 * i) /
          ((2 * i + 1).factorial : ℝ)) * mooreS (ℓ - i) := by
  rw [mooreS_def, expTildeNorm_rec hℓ, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi2 : i ≤ ℓ := (Finset.mem_Icc.mp hi).2
  rw [mooreKernel_def, mooreS_def]
  have hpow_pe :
      (Real.pi * Real.exp 1) ^ (2 * ℓ) =
        Real.exp (2 * (i : ℝ)) * Real.pi ^ (2 * i) * (Real.pi * Real.exp 1) ^ (2 * (ℓ - i)) := by
    have hsplit : 2 * ℓ = 2 * i + 2 * (ℓ - i) := by omega
    rw [hsplit, pow_add, mul_pow, ← Real.exp_nat_mul]
    simp only [Nat.cast_mul, Nat.cast_ofNat, mul_one]
    ring
  rw [hpow_pe]
  ring

/-- Residual sequence $\rho_\ell = \sum_{i = 0}^\ell \frac{(-1)^i \pi^{2i}}{(2i + 1)!}
S_{\ell - i}$. -/
noncomputable def mooreRho (ℓ : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (ℓ + 1),
    ((-1 : ℝ) ^ i * Real.pi ^ (2 * i) / ((2 * i + 1).factorial : ℝ)) * mooreS (ℓ - i)

lemma mooreRho_def (ℓ : ℕ) :
    mooreRho ℓ =
      ∑ i ∈ Finset.range (ℓ + 1),
        ((-1 : ℝ) ^ i * Real.pi ^ (2 * i) / ((2 * i + 1).factorial : ℝ)) * mooreS (ℓ - i) := by
  rfl

@[simp]
lemma mooreRho_zero : mooreRho 0 = 1 := by
  simp [mooreRho_def]

/-- Kernel-difference formula for $\rho_\ell$ ($\ell \ge 1$):
$$\rho_\ell = \sum_{i = 1}^\ell \bigl(1 - K(\ell, i)\bigr)
  \frac{(-1)^i \pi^{2 i}}{(2 i + 1)!} S_{\ell - i}.$$ -/
theorem mooreRho_eq_kernel_sum {ℓ : ℕ} (hℓ : 0 < ℓ) :
    mooreRho ℓ =
      ∑ i ∈ Finset.Icc 1 ℓ,
        (1 - mooreKernel ℓ i) *
          ((-1 : ℝ) ^ i * Real.pi ^ (2 * i) / ((2 * i + 1).factorial : ℝ)) *
          mooreS (ℓ - i) := by
  rw [mooreRho_def, Finset.sum_range_succ']
  simp only [pow_zero, mul_zero, zero_add, Nat.factorial_one, Nat.cast_one, mul_one, div_one,
    one_mul, Nat.sub_zero]
  have hshift :
      ∑ k ∈ Finset.range ℓ,
          ((-1 : ℝ) ^ (k + 1) * Real.pi ^ (2 * (k + 1)) / ((2 * (k + 1) + 1).factorial : ℝ)) *
            mooreS (ℓ - (k + 1)) =
        ∑ i ∈ Finset.Icc 1 ℓ,
          ((-1 : ℝ) ^ i * Real.pi ^ (2 * i) / ((2 * i + 1).factorial : ℝ)) * mooreS (ℓ - i) := by
    have hIco : Finset.Icc 1 ℓ = Finset.Ico 1 (ℓ + 1) := rfl
    rw [hIco, Finset.sum_Ico_eq_sum_range]
    have hsub : ℓ + 1 - 1 = ℓ := by omega
    rw [hsub]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [add_comm 1 k]
  rw [hshift, mooreS_rec hℓ, add_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pow_succ (-1 : ℝ) i]
  ring

/-- Exact convolution inversion identity:
$$S_n = \sum_{\ell = 0}^n \beta_{n - \ell} \rho_\ell.$$ -/
theorem mooreS_eq_sum_cscBeta_mul_mooreRho (n : ℕ) :
    mooreS n = ∑ ℓ ∈ Finset.range (n + 1), cscBeta (n - ℓ) * mooreRho ℓ := by
  have h1 :
      ∑ ℓ ∈ Finset.range (n + 1), cscBeta (n - ℓ) * mooreRho ℓ =
        ∑ ℓ ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (ℓ + 1),
          cscBeta (n - ℓ) *
            (((-1 : ℝ) ^ i * Real.pi ^ (2 * i) / ((2 * i + 1).factorial : ℝ)) *
              mooreS (ℓ - i)) := by
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [mooreRho_def, Finset.mul_sum]
  rw [h1]
  have hreidx :
      (∑ ℓ ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (ℓ + 1),
          cscBeta (n - ℓ) *
            (((-1 : ℝ) ^ i * Real.pi ^ (2 * i) / ((2 * i + 1).factorial : ℝ)) *
              mooreS (ℓ - i))) =
      ∑ m ∈ Finset.range (n + 1), mooreS m *
        ∑ i ∈ Finset.range (n - m + 1),
          ((-1 : ℝ) ^ i * Real.pi ^ (2 * i) / ((2 * i + 1).factorial : ℝ)) *
            cscBeta (n - m - i) := by
    let F : ℕ × ℕ → ℝ := fun p ↦
      cscBeta (n - (p.1 + p.2)) *
        (((-1 : ℝ) ^ p.2 * Real.pi ^ (2 * p.2) / ((2 * p.2 + 1).factorial : ℝ)) *
          mooreS p.1)
    have hL :
        (∑ ℓ ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (ℓ + 1),
            cscBeta (n - ℓ) *
              (((-1 : ℝ) ^ i * Real.pi ^ (2 * i) / ((2 * i + 1).factorial : ℝ)) *
                mooreS (ℓ - i))) =
        ∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p ↦ p.1 + p.2 ≤ n),
          F p := by
      rw [Finset.sum_sigma']
      refine Finset.sum_nbij (fun s ↦ (s.1 - s.2, s.2)) ?_ ?_ ?_ ?_
      · intro s hs
        simp only [Finset.mem_sigma, Finset.mem_range] at hs
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        omega
      · intro ⟨a1, b1⟩ hs1 ⟨a2, b2⟩ hs2 heq
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hs1 hs2
        simp only [Prod.mk.injEq] at heq
        have hb : b1 = b2 := heq.2
        have ha : a1 = a2 := by omega
        subst ha; subst hb; rfl
      · intro ⟨p1, p2⟩ hp
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
        refine ⟨⟨p1 + p2, p2⟩, ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]
          omega
        · simp only [Prod.mk.injEq]
          exact ⟨by omega, trivial⟩
      · intro s hs
        simp only [Finset.mem_sigma, Finset.mem_range] at hs
        dsimp only [F]
        have hadd : s.1 - s.2 + s.2 = s.1 := by omega
        rw [hadd]
    have hR :
        (∑ m ∈ Finset.range (n + 1), mooreS m *
          ∑ i ∈ Finset.range (n - m + 1),
            ((-1 : ℝ) ^ i * Real.pi ^ (2 * i) / ((2 * i + 1).factorial : ℝ)) *
              cscBeta (n - m - i)) =
        ∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p ↦ p.1 + p.2 ≤ n),
          F p := by
      have hmul :
          (∑ m ∈ Finset.range (n + 1), mooreS m *
            ∑ i ∈ Finset.range (n - m + 1),
              ((-1 : ℝ) ^ i * Real.pi ^ (2 * i) / ((2 * i + 1).factorial : ℝ)) *
                cscBeta (n - m - i)) =
          ∑ m ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n - m + 1),
            mooreS m *
              (((-1 : ℝ) ^ i * Real.pi ^ (2 * i) / ((2 * i + 1).factorial : ℝ)) *
                cscBeta (n - m - i)) := by
        refine Finset.sum_congr rfl fun m _ ↦ Finset.mul_sum ..
      rw [hmul, Finset.sum_sigma']
      refine Finset.sum_nbij (fun s ↦ (s.1, s.2)) ?_ ?_ ?_ ?_
      · intro s hs
        simp only [Finset.mem_sigma, Finset.mem_range] at hs
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        omega
      · intro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ heq
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        rfl
      · intro ⟨p1, p2⟩ hp
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
        refine ⟨⟨p1, p2⟩, ?_, rfl⟩
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]
        omega
      · intro s hs
        simp only [Finset.mem_sigma, Finset.mem_range] at hs
        dsimp only [F]
        have hsub : n - s.1 - s.2 = n - (s.1 + s.2) := by omega
        rw [hsub]
        ring
    exact hL.trans hR.symm
  rw [hreidx]
  have hinner : ∀ m ∈ Finset.range (n + 1),
      ∑ i ∈ Finset.range (n - m + 1),
          ((-1 : ℝ) ^ i * Real.pi ^ (2 * i) / ((2 * i + 1).factorial : ℝ)) *
            cscBeta (n - m - i) =
        if m = n then 1 else 0 := by
    intro m hm
    have hm_le : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    set k := n - m
    have hfac :
        (∑ i ∈ Finset.range (k + 1),
          ((-1 : ℝ) ^ i * Real.pi ^ (2 * i) / ((2 * i + 1).factorial : ℝ)) * cscBeta (k - i)) =
        Real.pi ^ (2 * k) *
          ∑ i ∈ Finset.range (k + 1),
            ((-1 : ℝ) ^ i / ((2 * i + 1).factorial : ℝ)) * cscTaylorCoeff (k - i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [cscBeta_def]
      have hpi : Real.pi ^ (2 * i) * Real.pi ^ (2 * (k - i)) = Real.pi ^ (2 * k) := by
        rw [← pow_add]; congr 1; omega
      calc
        (-1 : ℝ) ^ i * Real.pi ^ (2 * i) / ((2 * i + 1).factorial : ℝ) *
            (cscTaylorCoeff (k - i) * Real.pi ^ (2 * (k - i)))
          = (Real.pi ^ (2 * i) * Real.pi ^ (2 * (k - i))) *
              ((-1 : ℝ) ^ i / ((2 * i + 1).factorial : ℝ) * cscTaylorCoeff (k - i)) := by
            ring
        _ = Real.pi ^ (2 * k) *
              ((-1 : ℝ) ^ i / ((2 * i + 1).factorial : ℝ) * cscTaylorCoeff (k - i)) := by
            rw [hpi]
    rw [hfac, sum_sinCoeff_mul_cscTaylorCoeff k]
    by_cases hmn : m = n
    · have hk0 : k = 0 := by omega
      simp [hmn, hk0]
    · have hk0 : k ≠ 0 := by omega
      simp [hmn, hk0]
  have hsum_eq :
      (∑ m ∈ Finset.range (n + 1), mooreS m *
        ∑ i ∈ Finset.range (n - m + 1),
          ((-1 : ℝ) ^ i * Real.pi ^ (2 * i) / ((2 * i + 1).factorial : ℝ)) *
            cscBeta (n - m - i)) =
      ∑ m ∈ Finset.range (n + 1), if m = n then mooreS m else 0 := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [hinner m hm]
    split_ifs <;> simp
  rw [hsum_eq, Finset.sum_ite_eq']
  simp

/-- Exact first-difference identity for $S_n - S_{n - 1}$ ($n \ge 1$):
$$S_n - S_{n - 1} = (\beta_n - \beta_{n - 1}) + \rho_n +
  \sum_{\ell = 1}^{n - 1} (\beta_{n - \ell} - \beta_{n - 1 - \ell}) \rho_\ell.$$ -/
theorem mooreS_sub_prev {n : ℕ} (hn : 1 ≤ n) :
    mooreS n - mooreS (n - 1) =
      (cscBeta n - cscBeta (n - 1)) + mooreRho n +
        ∑ ℓ ∈ Finset.Icc 1 (n - 1),
          (cscBeta (n - ℓ) - cscBeta (n - 1 - ℓ)) * mooreRho ℓ := by
  have hsn := mooreS_eq_sum_cscBeta_mul_mooreRho n
  have hsp := mooreS_eq_sum_cscBeta_mul_mooreRho (n - 1)
  have hn1 : n - 1 + 1 = n := by omega
  rw [hsn, hsp, hn1, Finset.sum_range_succ, Nat.sub_self, cscBeta_zero, one_mul]
  have hsub :
      (∑ ℓ ∈ Finset.range n, cscBeta (n - ℓ) * mooreRho ℓ) -
        (∑ ℓ ∈ Finset.range n, cscBeta (n - 1 - ℓ) * mooreRho ℓ) =
      ∑ ℓ ∈ Finset.range n, (cscBeta (n - ℓ) - cscBeta (n - 1 - ℓ)) * mooreRho ℓ := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ℓ _ ↦ by ring
  have hsplit :
      ∑ ℓ ∈ Finset.range n, (cscBeta (n - ℓ) - cscBeta (n - 1 - ℓ)) * mooreRho ℓ =
        (cscBeta n - cscBeta (n - 1)) +
          ∑ ℓ ∈ Finset.Icc 1 (n - 1),
            (cscBeta (n - ℓ) - cscBeta (n - 1 - ℓ)) * mooreRho ℓ := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, mooreRho_zero, mul_one]
    rw [add_comm]
    congr 1
    rw [Nat.succ_sub_one]
    have hIco : Finset.Icc 1 m = Finset.Ico 1 (m + 1) := rfl
    rw [hIco, Finset.sum_Ico_eq_sum_range]
    have hsubm : m + 1 - 1 = m := by omega
    rw [hsubm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [add_comm 1 k]
  linarith

/-! ### 2. Elementary Calculus Bounds on $\ln(1 - u)$, $1 - e^{-x}$, and $1 - K(n, i)$ -/

/-- Upper Taylor bound $\ln(1 - u) \le -u - \frac{u^2}{2} - \frac{u^3}{3}$ for $0 \le u < 1$. -/
theorem log_one_sub_le_cubic {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    Real.log (1 - u) ≤ -u - u ^ 2 / 2 - u ^ 3 / 3 := by
  let f : ℝ → ℝ := fun t ↦ -t - t ^ 2 / 2 - t ^ 3 / 3 - Real.log (1 - t)
  have hderiv : ∀ t, t < 1 → HasDerivAt f (-1 - t - t ^ 2 + 1 / (1 - t)) t := by
    intro t ht1
    have h1t : 1 - t ≠ 0 := by linarith
    have h1 : HasDerivAt (fun x : ℝ ↦ -x - x ^ 2 / 2 - x ^ 3 / 3) (-1 - t - t ^ 2) t := by
      have ha := (hasDerivAt_id' t).neg
      have hb := (hasDerivAt_pow 2 t).div_const 2
      have hc := (hasDerivAt_pow 3 t).div_const 3
      convert (ha.sub hb).sub hc using 1
      ring
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) ((-1) / (1 - t)) t := by
      have hin : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := by
        simpa using (hasDerivAt_id' t).const_sub (1 : ℝ)
      exact hin.log h1t
    convert h1.sub h2 using 1
    ring
  have hmono : MonotoneOn f (Icc 0 u) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
    · apply ContinuousOn.sub
      · fun_prop
      · refine ContinuousOn.log (by fun_prop) fun t ht ↦ ?_
        linarith [ht.2]
    · intro t ht
      rw [interior_Icc] at ht
      exact (hderiv t (by linarith [ht.2])).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht0 : 0 < t := ht.1
      have h1t : 0 < 1 - t := by linarith [ht.2]
      rw [(hderiv t (by linarith [ht.2])).deriv]
      have hsimp : -1 - t - t ^ 2 + 1 / (1 - t) = t ^ 3 / (1 - t) := by
        field_simp [ne_of_gt h1t]
        ring
      rw [hsimp]
      positivity
  have h0u := hmono (left_mem_Icc.mpr hu0) (right_mem_Icc.mpr hu0) hu0
  simp only [f, neg_zero, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0),
    zero_div, sub_zero, Real.log_one] at h0u
  linarith

/-- Lower Taylor bound
$-u - \frac{u^2}{2} - \frac{u^3}{3} - \frac{u^4}{4 (1 - u)} \le \ln(1 - u)$ for $0 \le u < 1$. -/
theorem log_one_sub_ge_quartic {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    -u - u ^ 2 / 2 - u ^ 3 / 3 - u ^ 4 / (4 * (1 - u)) ≤ Real.log (1 - u) := by
  let f : ℝ → ℝ := fun t ↦ Real.log (1 - t) + t + t ^ 2 / 2 + t ^ 3 / 3 + t ^ 4 / (4 * (1 - t))
  have hderiv : ∀ t, t < 1 →
      HasDerivAt f
        ((-1) / (1 - t) + (1 + t + t ^ 2) +
          (4 * t ^ 3 * (4 * (1 - t)) - t ^ 4 * (-4)) / (4 * (1 - t)) ^ 2) t := by
    intro t ht1
    have h1t : 1 - t ≠ 0 := by linarith
    have h4t : 4 * (1 - t) ≠ 0 := mul_ne_zero (by norm_num) h1t
    have hin : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := by
      simpa using (hasDerivAt_id' t).const_sub (1 : ℝ)
    have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) ((-1) / (1 - t)) t :=
      hin.log h1t
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x) + x) ((-1) / (1 - t) + 1) t :=
      hlog.add (hasDerivAt_id' t)
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x) + x + x ^ 2 / 2)
        ((-1) / (1 - t) + 1 + 2 * t ^ 1 / 2) t :=
      h1.add ((hasDerivAt_pow 2 t).div_const 2)
    have h3 : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x) + x + x ^ 2 / 2 + x ^ 3 / 3)
        ((-1) / (1 - t) + 1 + 2 * t ^ 1 / 2 + 3 * t ^ 2 / 3) t :=
      h2.add ((hasDerivAt_pow 3 t).div_const 3)
    have hrat : HasDerivAt (fun x : ℝ ↦ x ^ 4 / (4 * (1 - x)))
        ((4 * t ^ 3 * (4 * (1 - t)) - t ^ 4 * (-4)) / (4 * (1 - t)) ^ 2) t := by
      have hnum : HasDerivAt (fun x : ℝ ↦ x ^ 4) (4 * t ^ 3) t := by
        simpa using hasDerivAt_pow 4 t
      have hden : HasDerivAt (fun x : ℝ ↦ 4 * (1 - x)) (-4) t := by
        simpa using hin.const_mul 4
      exact hnum.div hden h4t
    convert h3.add hrat using 1
    ring
  have hmono : MonotoneOn f (Icc 0 u) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
    · apply ContinuousOn.add
      · apply ContinuousOn.add
        · apply ContinuousOn.add
          · apply ContinuousOn.add
            · refine ContinuousOn.log (by fun_prop) fun t ht ↦ ?_
              linarith [ht.2]
            · fun_prop
          · fun_prop
        · fun_prop
      · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht ↦ ?_
        linarith [ht.2]
    · intro t ht
      rw [interior_Icc] at ht
      exact (hderiv t (by linarith [ht.2])).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have h1t : 0 < 1 - t := by linarith [ht.2]
      rw [(hderiv t (by linarith [ht.2])).deriv]
      have hsimp :
          (-1) / (1 - t) + (1 + t + t ^ 2) +
              (4 * t ^ 3 * (4 * (1 - t)) - t ^ 4 * (-4)) / (4 * (1 - t)) ^ 2 =
            t ^ 4 / (4 * (1 - t) ^ 2) := by
        field_simp [ne_of_gt h1t]
        ring
      rw [hsimp]
      positivity
  have h0u := hmono (left_mem_Icc.mpr hu0) (right_mem_Icc.mpr hu0) hu0
  simp only [f, sub_zero, Real.log_one, add_zero, zero_pow (by norm_num : 2 ≠ 0),
    zero_pow (by norm_num : 3 ≠ 0), zero_pow (by norm_num : 4 ≠ 0), zero_div] at h0u
  linarith

/-- Simple lower bound $-\frac{u}{1 - u} \le \ln(1 - u)$ for $u < 1$. -/
theorem log_one_sub_ge_simple {u : ℝ} (hu1 : u < 1) :
    -u / (1 - u) ≤ Real.log (1 - u) := by
  have h1u : 0 < 1 - u := by linarith
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u)
  rw [Real.log_inv] at hlog
  have hsimp : (1 - u)⁻¹ - 1 = u / (1 - u) := by
    field_simp [ne_of_gt h1u]
    ring
  rw [hsimp] at hlog
  rw [neg_div]
  linarith

/-- Elementary Taylor bounds for $1 - e^{-x}$ ($x \ge 0$):
$$x - \frac{x^2}{2} \le 1 - e^{-x} \le x - \frac{x^2}{2} + \frac{x^3}{6}.$$ -/
theorem one_sub_exp_neg_bounds {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 2 / 2 ≤ 1 - Real.exp (-x) ∧
      1 - Real.exp (-x) ≤ x - x ^ 2 / 2 + x ^ 3 / 6 := by
  have hlb : ∀ y : ℝ, 0 ≤ y → y - y ^ 2 / 2 ≤ 1 - Real.exp (-y) := by
    intro y hy
    let g : ℝ → ℝ := fun t ↦ 1 - Real.exp (-t) - t + t ^ 2 / 2
    have hmono : MonotoneOn g (Icc 0 y) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 y) (by fun_prop)
        (fun t _ ↦ by fun_prop)
      intro t _
      have hd : HasDerivAt g (Real.exp (-t) - 1 + t) t := by
        have h1 : HasDerivAt (fun z : ℝ ↦ Real.exp (-z)) (-Real.exp (-t)) t := by
          simpa using (hasDerivAt_id' t).neg.exp
        have h2 := (hasDerivAt_pow 2 t).div_const 2
        convert (((hasDerivAt_const t (1 : ℝ)).sub h1).sub (hasDerivAt_id' t)).add h2 using 1
        ring
      rw [hd.deriv]
      linarith [Real.add_one_le_exp (-t)]
    have h0y := hmono (left_mem_Icc.mpr hy) (right_mem_Icc.mpr hy) hy
    simp only [g, neg_zero, Real.exp_zero, sub_self, zero_pow (by norm_num : 2 ≠ 0),
      zero_div, add_zero] at h0y
    linarith
  refine ⟨hlb x hx, ?_⟩
  let h : ℝ → ℝ := fun t ↦ t - t ^ 2 / 2 + t ^ 3 / 6 - (1 - Real.exp (-t))
  have hmono : MonotoneOn h (Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x) (by fun_prop) (fun t _ ↦ by fun_prop)
    intro t ht
    rw [interior_Icc] at ht
    have hd : HasDerivAt h (1 - t + t ^ 2 / 2 - Real.exp (-t)) t := by
      have h1 : HasDerivAt (fun z : ℝ ↦ Real.exp (-z)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_id' t).neg.exp
      have h2 := (hasDerivAt_pow 2 t).div_const 2
      have h3 := (hasDerivAt_pow 3 t).div_const 6
      convert (((hasDerivAt_id' t).sub h2).add h3).sub ((hasDerivAt_const t (1 : ℝ)).sub h1)
        using 1
      ring
    rw [hd.deriv]
    linarith [hlb t (le_of_lt ht.1)]
  have h0x := hmono (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx
  simp only [h, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0),
    zero_div, sub_self, add_zero, neg_zero, Real.exp_zero] at h0x
  linarith

/-- Exponential representation of the kernel $K(n, i)$ for $1 \le i \le n - 1$. -/
theorem mooreKernel_eq_exp {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n - 1) :
    mooreKernel n i =
      Real.exp ((2 * (n : ℝ) - 1) *
        (2 * (i : ℝ) / (2 * (n : ℝ) - 1) +
          Real.log (1 - 2 * (i : ℝ) / (2 * (n : ℝ) - 1)))) := by
  have hN_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
    linarith
  have hnum_pos : (0 : ℝ) < 2 * (n : ℝ) - 2 * (i : ℝ) - 1 := by
    have : (i : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : i + 1 ≤ n)
    linarith
  have hratio : 1 - 2 * (i : ℝ) / (2 * (n : ℝ) - 1) =
      (2 * (n : ℝ) - 2 * (i : ℝ) - 1) / (2 * (n : ℝ) - 1) := by
    field_simp [ne_of_gt hN_pos]
    ring
  have hratio_pos : 0 < (2 * (n : ℝ) - 2 * (i : ℝ) - 1) / (2 * (n : ℝ) - 1) :=
    div_pos hnum_pos hN_pos
  have hcast : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
    have : 1 ≤ 2 * n := by omega
    rw [Nat.cast_sub this]
    push_cast
    ring
  have hexp_pow := Real.exp_nat_mul
    (Real.log ((2 * (n : ℝ) - 2 * (i : ℝ) - 1) / (2 * (n : ℝ) - 1))) (2 * n - 1)
  rw [hcast] at hexp_pow
  rw [mooreKernel_def, abs_of_pos hnum_pos, hratio, mul_add, Real.exp_add,
    mul_div_cancel₀ _ (ne_of_gt hN_pos), hexp_pow, Real.exp_log hratio_pos, mul_comm]

/-- Kernel range $0 \le 1 - K(n, i) \le \frac{8 i^2}{2 n - 1}$ for all $1 \le i \le n - 1$. -/
theorem one_sub_mooreKernel_bounds_interior {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n - 1) :
    0 ≤ 1 - mooreKernel n i ∧
      1 - mooreKernel n i ≤ 8 * (i : ℝ) ^ 2 / (2 * (n : ℝ) - 1) := by
  set N : ℝ := 2 * (n : ℝ) - 1
  set u : ℝ := 2 * (i : ℝ) / N
  have hN_pos : 0 < N := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
    linarith
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u < 1 := by
    rw [div_lt_one hN_pos]
    have : (i : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : i + 1 ≤ n)
    linarith
  rw [mooreKernel_eq_exp hi1 hin]
  constructor
  · have hlog : u + Real.log (1 - u) ≤ 0 := by
      have h1 := log_one_sub_le_cubic hu0 hu1
      have hnonneg : 0 ≤ u ^ 2 / 2 + u ^ 3 / 3 := by positivity
      linarith
    have hmul : N * (u + Real.log (1 - u)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt hN_pos) hlog
    linarith [Real.exp_le_one_iff.mpr hmul]
  · by_cases hhalf : 2 * (i : ℝ) ≤ N / 2
    · have hlog := log_one_sub_ge_simple hu1
      have hdiff : -(4 * (i : ℝ) ^ 2 / (N - 2 * (i : ℝ))) ≤ N * (u + Real.log (1 - u)) := by
        have hN2i : 0 < N - 2 * (i : ℝ) := by linarith
        have hstep : N * (u + (-u / (1 - u))) = -(4 * (i : ℝ) ^ 2 / (N - 2 * (i : ℝ))) := by
          have h1u : 1 - u = (N - 2 * (i : ℝ)) / N := by
            simp only [u]
            field_simp [ne_of_gt hN_pos]
          rw [h1u]
          simp only [u]
          field_simp [ne_of_gt hN_pos, ne_of_gt hN2i]
          ring
        rw [← hstep]
        exact mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hN_pos)
      have h1 : 1 - Real.exp (N * (u + Real.log (1 - u))) ≤
          4 * (i : ℝ) ^ 2 / (N - 2 * (i : ℝ)) := by
        have hexp : Real.exp (-(4 * (i : ℝ) ^ 2 / (N - 2 * (i : ℝ)))) ≤
            Real.exp (N * (u + Real.log (1 - u))) :=
          Real.exp_le_exp.mpr hdiff
        have hlin := Real.add_one_le_exp (-(4 * (i : ℝ) ^ 2 / (N - 2 * (i : ℝ))))
        linarith
      have h2 : 4 * (i : ℝ) ^ 2 / (N - 2 * (i : ℝ)) ≤ 8 * (i : ℝ) ^ 2 / N := by
        have hN2i : N / 2 ≤ N - 2 * (i : ℝ) := by linarith
        have hN2i_pos : 0 < N - 2 * (i : ℝ) := by linarith
        rw [div_le_div_iff₀ hN2i_pos hN_pos]
        nlinarith [sq_nonneg (i : ℝ)]
      exact h1.trans h2
    · push Not at hhalf
      have hexp_pos : 0 < Real.exp (N * (u + Real.log (1 - u))) := Real.exp_pos _
      have hi_ge1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
      have h1le : 1 ≤ 8 * (i : ℝ) ^ 2 / N := by
        rw [le_div_iff₀ hN_pos]
        nlinarith
      linarith

/-- Global tail bound $|1 - K(n, i)| \le \frac{8 i^2}{2 n - 1}$ for all $n \ge 8$ and
$1 \le i \le n$. -/
theorem abs_one_sub_mooreKernel_le {n i : ℕ} (hn : 8 ≤ n) (hi1 : 1 ≤ i) (hin : i ≤ n) :
    |1 - mooreKernel n i| ≤ 8 * (i : ℝ) ^ 2 / (2 * (n : ℝ) - 1) := by
  by_cases hil : i ≤ n - 1
  · have h := one_sub_mooreKernel_bounds_interior hi1 hil
    rw [abs_of_nonneg h.1]
    exact h.2
  · have hieq : i = n := by omega
    rw [hieq]
    have hN_ge : (15 : ℝ) ≤ 2 * (n : ℝ) - 1 := by
      have : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hN_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
    have hK_nonneg : 0 ≤ mooreKernel n n := by
      rw [mooreKernel_def]
      positivity
    have hK_le_one : mooreKernel n n ≤ 1 := by
      rw [mooreKernel_def]
      have hnum : |2 * (n : ℝ) - 2 * (n : ℝ) - 1| = 1 := by norm_num
      rw [hnum]
      have he2 : Real.exp 2 ≤ 8 := by
        have he1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
          rw [← Real.exp_add]; norm_num
        rw [hsq]
        nlinarith [Real.exp_pos 1]
      have hexp_n : Real.exp (2 * (n : ℝ)) ≤ (8 : ℝ) ^ n := by
        have h2n : Real.exp (2 * (n : ℝ)) = (Real.exp 2) ^ n := by
          rw [← Real.exp_nat_mul, mul_comm]
        rw [h2n]
        exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos 2)) he2 n
      have hpow_den : (8 : ℝ) ^ n ≤ (2 * (n : ℝ) - 1) ^ (2 * n - 1) := by
        have h1 : (8 : ℝ) ^ n ≤ (2 * (n : ℝ) - 1) ^ n :=
          pow_le_pow_left₀ (by norm_num) (by linarith) n
        have h2 : (2 * (n : ℝ) - 1) ^ n ≤ (2 * (n : ℝ) - 1) ^ (2 * n - 1) :=
          pow_le_pow_right₀ (by linarith) (by omega)
        exact h1.trans h2
      rw [one_div, inv_pow, mul_comm, ← div_eq_mul_inv]
      rw [div_le_one (pow_pos hN_pos _)]
      exact hexp_n.trans hpow_den
    have habs : |1 - mooreKernel n n| ≤ 1 := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    have h1le : 1 ≤ 8 * (n : ℝ) ^ 2 / (2 * (n : ℝ) - 1) := by
      rw [le_div_iff₀ hN_pos]
      have : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    exact habs.trans h1le

/-- Sharp two-sided Taylor bounds on $1 - K(n, i)$ for $1 \le i \le 5$ and $n \ge 35$
($N = 2 n - 1 \ge 69$). -/
theorem one_sub_mooreKernel_sharp {n i : ℕ} (hn : 35 ≤ n) (hi1 : 1 ≤ i) (hi5 : i ≤ 5) :
    let N : ℝ := 2 * (n : ℝ) - 1
    let xLo : ℝ := 2 * (i : ℝ) ^ 2 / N + 8 * (i : ℝ) ^ 3 / (3 * N ^ 2)
    let xHi : ℝ := xLo + 4 * (i : ℝ) ^ 4 / (N ^ 2 * (N - 2 * (i : ℝ)))
    xLo - xLo ^ 2 / 2 ≤ 1 - mooreKernel n i ∧
      1 - mooreKernel n i ≤ xHi - xHi ^ 2 / 2 + xHi ^ 3 / 6 := by
  intro N xLo xHi
  have hN_ge : (69 : ℝ) ≤ N := by
    have : (35 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    simp only [N]; linarith
  have hN_pos : 0 < N := by linarith
  have hi_le : (i : ℝ) ≤ 5 := by exact_mod_cast hi5
  have hi_ge : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
  have hN2i : (59 : ℝ) ≤ N - 2 * (i : ℝ) := by linarith
  have hN2i_pos : 0 < N - 2 * (i : ℝ) := by linarith
  have hin : i ≤ n - 1 := by omega
  set u : ℝ := 2 * (i : ℝ) / N
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u < 1 := by
    rw [div_lt_one hN_pos]
    linarith
  set x : ℝ := -(N * (u + Real.log (1 - u)))
  have hK : mooreKernel n i = Real.exp (-x) := by
    rw [mooreKernel_eq_exp hi1 hin]
    simp only [x, neg_neg, N, u]
  have hx_lo : xLo ≤ x := by
    have hlog := log_one_sub_le_cubic hu0 hu1
    have hstep : -N * (u + (-u - u ^ 2 / 2 - u ^ 3 / 3)) = xLo := by
      simp only [xLo, u]
      field_simp [ne_of_gt hN_pos]
      ring
    have hmul : N * (u + Real.log (1 - u)) ≤ N * (u + (-u - u ^ 2 / 2 - u ^ 3 / 3)) :=
      mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hN_pos)
    simp only [x]
    linarith
  have hx_hi : x ≤ xHi := by
    have hlog := log_one_sub_ge_quartic hu0 hu1
    have h1u : 1 - u = (N - 2 * (i : ℝ)) / N := by
      simp only [u]
      field_simp [ne_of_gt hN_pos]
    have hstep : -N * (u + (-u - u ^ 2 / 2 - u ^ 3 / 3 - u ^ 4 / (4 * (1 - u)))) = xHi := by
      rw [h1u]
      simp only [xHi, xLo, u]
      field_simp [ne_of_gt hN_pos, ne_of_gt hN2i_pos]
      ring
    have hmul : N * (u + (-u - u ^ 2 / 2 - u ^ 3 / 3 - u ^ 4 / (4 * (1 - u)))) ≤
        N * (u + Real.log (1 - u)) :=
      mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hN_pos)
    simp only [x]
    linarith
  have hxLo_nonneg : 0 ≤ xLo := by positivity
  have hxHi_nonneg : 0 ≤ xHi := by positivity
  rw [hK]
  constructor
  · have h1 : 1 - Real.exp (-xLo) ≤ 1 - Real.exp (-x) := by
      have : Real.exp (-x) ≤ Real.exp (-xLo) := Real.exp_le_exp.mpr (by linarith)
      linarith
    exact (one_sub_exp_neg_bounds hxLo_nonneg).1.trans h1
  · have h1 : 1 - Real.exp (-x) ≤ 1 - Real.exp (-xHi) := by
      have : Real.exp (-xHi) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
      linarith
    exact h1.trans (one_sub_exp_neg_bounds hxHi_nonneg).2

/-- Rational enclosure for $\pi^2$ from Mathlib's decimal bounds. -/
theorem pi_sq_bounds :
    (986960 : ℝ) / 100000 ≤ Real.pi ^ 2 ∧ Real.pi ^ 2 ≤ (986961 : ℝ) / 100000 := by
  have hlo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hhi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  constructor <;> nlinarith

/-- Rational enclosure for $(\pi e)^2$ from Mathlib's decimal bounds. -/
theorem pi_mul_exp_sq_bounds :
    (729270 : ℝ) / 10000 ≤ (Real.pi * Real.exp 1) ^ 2 ∧
      (Real.pi * Real.exp 1) ^ 2 ≤ (729271 : ℝ) / 10000 := by
  have hplo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hphi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have helo : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hehi : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have hprod_lo : (3.141592 : ℝ) * 2.7182818283 < Real.pi * Real.exp 1 := by nlinarith
  have hprod_hi : Real.pi * Real.exp 1 < (3.141593 : ℝ) * 2.7182818286 := by nlinarith
  constructor <;> nlinarith

end Papers.arxiv_2408_16483
