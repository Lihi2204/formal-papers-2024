module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke, Robert Frontczak, Taras Goy,
   "Combinatorial sums, series and integrals involving odd harmonic numbers", arXiv:2401.02470,
   https://arxiv.org/abs/2401.02470v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kunle Adegoke, Robert Frontczak, and Taras Goy, "Combinatorial sums, series and integrals involving
odd harmonic numbers", arXiv:2401.02470 (arXiv:2401.02470v1), https://arxiv.org/abs/2401.02470v1.
Original paper copyright © 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2401_02470/README.md.
-/

public import Papers.arxiv_2401_02470.CatalanHarmonicSums

import Papers.arxiv_2401_02470.BoyadzhievSeries
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub
import TauCeti.Combinatorics.Enumerative.Catalan

/-!
# Hyperharmonic Binomial Sums, Theorems 6–9, Corollary 10, and the Spieß Identity

Formalization of Section 2 (`L217` endpoint divergence, `Theorem 6`, `Remark 3`, `Theorem 7`,
`Corollary 8`, `Theorem 9`, `Corollary 10`, and the Spieß harmonic convolution) of Adegoke,
Frontczak, and Goy (*Combinatorial sums, series and integrals involving odd harmonic numbers*,
`arXiv:2401.02470v1`), proved entirely under standard Lean axioms.

## Main declarations

* Endpoint divergence (`L217`): `not_summable_centralBinom_mul_one_fourth_pow`,
  `not_tendsto_sum_centralBinom_one_fourth`.
* Hyperharmonic & shifted-harmonic series: `hasSum_choose_add_mul_harmonic_sub_mul_pow`,
  `harmonic_add_eq`, `hasSum_choose_add_div_mul_pow`.
* `Theorem 6` & `Remark 3` (`L320–356`): `sum_choose_add_mul_centralBinom_mul_oddHarmonic`,
  `sum_centralBinom_mul_oddHarmonic_div_four_pow`,
  `sum_choose_add_mul_centralBinom_mul_oddHarmonic_eq_catalanExt`.
* `Theorem 7`, `Corollary 8`, `Theorem 9`, Spieß identity, & `Corollary 10` (`L366–435`):
  `sum_Icc_choose_add_mul_centralBinom_div_mul_oddHarmonic`,
  `sum_Icc_centralBinom_mul_four_pow_div_mul_oddHarmonic`,
  `sum_Icc_harmonic_sub_div_eq_two_mul`, `sum_Ico_one_div_mul_sub`,
  `sum_choose_add_mul_centralBinom_mul_harmonic_mul_oddHarmonic`,
  `sum_harmonic_mul_harmonic`, `sum_centralBinom_mul_four_pow_mul_oddHarmonic_mul_harmonic`.
-/

public section

namespace Papers.arxiv_2401_02470

open Filter Finset Real
open scoped BigOperators Topology

/-! ### Endpoint Divergence at x = 1/4 (Proof of Theorem 1, L217) -/

/-- Divergence at the right endpoint $x = 1/4$ (`Section 2`, proof of `Theorem 1`, `L217`):
$\sum_{n=0}^\infty \binom{2n}{n} (1/4)^n$ is not summable. -/
theorem not_summable_centralBinom_mul_one_fourth_pow :
    ¬ Summable (fun n : ℕ ↦ (Nat.centralBinom n : ℝ) * (1 / 4 : ℝ) ^ n) := fun h ↦
  Real.not_summable_centralBinomHalf
    (h.congr fun n ↦ by rw [Real.centralBinomHalf_def, one_div_pow, mul_one_div])

/-- Divergence of partial sums at $x = 1/4$ (`Section 2`, proof of `Theorem 1`, `L217`):
$\sum_{n=0}^{N-1} \binom{2n}{n} (1/4)^n$ has no finite limit as $N \to \infty$. -/
theorem not_tendsto_sum_centralBinom_one_fourth :
    ¬ ∃ L : ℝ, Tendsto
      (fun N : ℕ ↦ ∑ n ∈ range N, (Nat.centralBinom n : ℝ) * (1 / 4 : ℝ) ^ n) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  exact not_summable_centralBinom_mul_one_fourth_pow
    ((hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ by positivity) L).mpr hL).summable

/-! ### Shared Indexing and Generating-Series Helpers -/

private lemma choose_add_symm (a b : ℕ) : (a + b).choose b = (a + b).choose a := by
  rw [← Nat.choose_symm (by omega : a ≤ a + b)]; congr 1; omega

private lemma four_pow_mul_half (n : ℕ) :
    (4 : ℝ) ^ n * (1 / 2 : ℝ) = (2 : ℝ) ^ (2 * (n : ℤ) - 1) := by
  rw [zpow_sub₀ (by norm_num), zpow_one, show (2 : ℝ) ^ (2 * (n : ℤ)) = (4 : ℝ) ^ n by
    rw [show 2 * (n : ℤ) = ((2 * n : ℕ) : ℤ) by push_cast; ring, zpow_natCast, pow_mul]; norm_num]
  ring

private lemma sum_Icc_one_eq_sum_range (f : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Icc 1 n, f j = ∑ k ∈ range n, f (k + 1) :=
  sum_bij (fun j _ ↦ j - 1) (fun _ hj ↦ mem_range.mpr (by rw [mem_Icc] at hj; omega))
    (fun _ hj₁ _ hj₂ _ ↦ by rw [mem_Icc] at hj₁ hj₂; omega)
    (fun k hk ↦ ⟨k + 1, mem_Icc.mpr ⟨by omega, mem_range.mp hk⟩, by omega⟩)
    fun j hj ↦ by rw [show j - 1 + 1 = j by rw [mem_Icc] at hj; omega]

private lemma sum_Icc_one_reflect (f : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Icc 1 n, f j = ∑ j ∈ range n, f (n - j) :=
  sum_bij (fun j _ ↦ n - j) (fun _ hj ↦ mem_range.mpr (by rw [mem_Icc] at hj; omega))
    (fun _ hj₁ _ hj₂ _ ↦ by rw [mem_Icc] at hj₁ hj₂; omega)
    (fun k hk ↦ ⟨n - k, mem_Icc.mpr ⟨by rw [mem_range] at hk; omega, by omega⟩,
      by rw [mem_range] at hk; omega⟩)
    fun j hj ↦ by rw [show n - (n - j) = j by rw [mem_Icc] at hj; omega]

private lemma sum_range_mul_neg_catalanExt (g : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ range (n + 1), g j * (-catalanExt ((n : ℤ) - (j : ℤ) - 1)) =
      (1 / 2 : ℝ) * g n - ∑ j ∈ Icc 1 n, g (j - 1) * (catalan (n - j) : ℝ) := by
  rw [sum_range_succ, show (n : ℤ) - (n : ℤ) - 1 = -1 by ring, catalanExt_neg_one,
    sum_Icc_one_eq_sum_range]
  have hhead : ∑ j ∈ range n, g j * (-catalanExt ((n : ℤ) - (j : ℤ) - 1)) =
      -∑ k ∈ range n, g k * (catalan (n - (k + 1)) : ℝ) := by
    rw [← sum_neg_distrib]; refine sum_congr rfl fun j hj ↦ ?_
    have hjn : j < n := mem_range.mp hj
    rw [show (n : ℤ) - (j : ℤ) - 1 = ((n - (j + 1) : ℕ) : ℤ) by omega, catalanExt_natCast]; ring
  rw [hhead, show ∑ k ∈ range n, g (k + 1 - 1) * (catalan (n - (k + 1)) : ℝ) =
    ∑ k ∈ range n, g k * (catalan (n - (k + 1)) : ℝ) by rfl]; ring

private lemma hasSum_half_sqrt_one_sub_four_mul {x : ℝ} (hx : |x| < 1 / 4) :
    HasSum (fun m : ℕ ↦ (-catalanExt ((m : ℤ) - 1)) * x ^ m)
      (1 / 2 * Real.sqrt (1 - 4 * x)) := by
  have hshift : HasSum (fun m : ℕ ↦ if m = 0 then (0 : ℝ) else -(catalan (m - 1) : ℝ) * x ^ m)
      (-(1 / 2 - 1 / 2 * Real.sqrt (1 - 4 * x))) := by
    refine (hasSum_nat_add_iff' 1).mp ?_; simp only [sum_range_one, ↓reduceIte, sub_zero]
    refine (hasSum_catalan_mul_pow_succ hx).neg.congr_fun fun n ↦ ?_
    rw [show n + 1 = 1 + n by omega, ite_eq_right_iff.mpr (by omega), Nat.add_sub_cancel_left]
    ring
  have hadd := (hasSum_single 0 fun _ hm ↦ ite_eq_right hm :
    HasSum (fun m : ℕ ↦ if m = 0 then (1 / 2 : ℝ) else 0) (1 / 2)).add hshift
  simp only [↓reduceIte] at hadd
  rw [show (1 / 2 : ℝ) + -(1 / 2 - 1 / 2 * Real.sqrt (1 - 4 * x)) =
      1 / 2 * Real.sqrt (1 - 4 * x) by ring] at hadd
  exact hadd.congr_fun fun m ↦ by rcases m with _ | k <;> [norm_num; simp]

/-! ### Hyperharmonic and Shifted Harmonic Identities -/

private lemma sum_range_choose_add_mul_harmonic_sub (n p : ℕ) :
    ∑ j ∈ range (n + 1),
        ((j + p).choose j : ℝ) * ((harmonic (j + p) : ℝ) - (harmonic p : ℝ)) =
      ((n + p + 1).choose n : ℝ) * ((harmonic (n + p + 1) : ℝ) - (harmonic (p + 1) : ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    have hpas : ((n + p + 2).choose (n + 1) : ℝ) =
        ((n + p + 1).choose n : ℝ) + ((n + p + 1).choose (n + 1) : ℝ) := by
      exact_mod_cast Nat.choose_succ_succ (n + p + 1) n
    have hnat : (n + p + 2).choose (p + 1) * (p + 1) = (n + p + 1).choose p * (n + p + 2) := by
      have h0 := Nat.choose_succ_right_eq (n + p + 1) p
      rw [show n + p + 1 - p = n + 1 by omega] at h0
      rw [Nat.choose_succ_succ (n + p + 1) p, add_mul, h0]; ring
    have hR : ((n + p + 2).choose (n + 1) : ℝ) * ((p : ℝ) + 1) =
        ((n + p + 1).choose (n + 1) : ℝ) * ((n : ℝ) + (p : ℝ) + 2) := by
      rw [show n + p + 2 = (n + 1) + (p + 1) by omega, show n + p + 1 = (n + 1) + p by omega,
        ← choose_add_symm (n + 1) (p + 1), ← choose_add_symm (n + 1) p,
        show (n + 1) + (p + 1) = n + p + 2 by omega, show (n + 1) + p = n + p + 1 by omega]
      exact_mod_cast hnat
    rw [show n + 1 + p + 1 = n + p + 2 by omega, show n + 1 + p = n + p + 1 by omega,
      show n + p + 2 = (n + p + 1) + 1 by omega, harmonic_succ (n + p + 1), harmonic_succ p,
      Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
    push_cast at hR ⊢
    rw [show n + p + 1 + 1 = n + p + 2 by omega] at hpas hR ⊢
    rw [hpas] at hR ⊢
    field_simp [show (p : ℝ) + 1 ≠ 0 by positivity, show (n : ℝ) + (p : ℝ) + 2 ≠ 0 by positivity]
    linarith [hR]

/-- Shifted hyperharmonic generating series:
$\sum_{n=0}^\infty \binom{n+p}{n} (H_{n+p} - H_p) x^n = -\frac{\ln(1-x)}{(1-x)^{p+1}}$
for all $p \in \mathbb{N}$ and $|x| < 1$. -/
theorem hasSum_choose_add_mul_harmonic_sub_mul_pow (p : ℕ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ ((n + p).choose n : ℝ) *
        ((harmonic (n + p) : ℝ) - (harmonic p : ℝ)) * x ^ n)
      (-Real.log (1 - x) / (1 - x) ^ (p + 1)) := by
  induction p with
  | zero => simpa using hasSum_harmonic_mul_pow hx
  | succ p ih =>
    have hx1 : 1 - x ≠ 0 := by linarith [abs_lt.mp hx]
    have hcp := hasSum_pow_cauchy_product ih (by simpa using hasSum_geometric_of_abs_lt_one hx :
      HasSum (fun n : ℕ ↦ (1 : ℝ) * x ^ n) (1 - x)⁻¹)
    rw [show (-Real.log (1 - x) / (1 - x) ^ (p + 1)) * (1 - x)⁻¹ =
        -Real.log (1 - x) / (1 - x) ^ (p + 1 + 1) by
      rw [pow_succ (1 - x) (p + 1)]; field_simp [hx1, pow_ne_zero (p + 1) hx1]] at hcp
    exact hcp.congr_fun fun n ↦ by
      simp only [mul_one, sum_range_choose_add_mul_harmonic_sub,
        show n + (p + 1) = n + p + 1 by omega]

/-- **Theorem 9**, special case (`Section 2`, `L411`):
$H_{n+p} = H_n + \frac{1}{\binom{n+p}{n}} \sum_{k=1}^p \frac{1}{k} \binom{n+p-k}{n}$
for all $n, p \in \mathbb{N}$. -/
theorem harmonic_add_eq (n p : ℕ) :
    (harmonic (n + p) : ℝ) = (harmonic n : ℝ) +
      (∑ k ∈ Icc 1 p, ((n + p - k).choose n : ℝ) / (k : ℝ)) / ((n + p).choose n : ℝ) := by
  let a : ℕ → ℝ := fun m ↦
    ((m + p).choose m : ℝ) * ((harmonic (m + p) : ℝ) - (harmonic p : ℝ) - (harmonic m : ℝ))
  let b : ℕ → ℝ := fun m ↦ -(harmonic p : ℝ) * ((m + p).choose m : ℝ) +
    ∑ k ∈ Icc 1 p, ((m + p - k).choose m : ℝ) / (k : ℝ)
  let f : ℝ → ℝ := fun x ↦ -(harmonic p : ℝ) / (1 - x) ^ (p + 1) +
    ∑ k ∈ Icc 1 p, 1 / ((k : ℝ) * (1 - x) ^ (p - k + 1))
  have heq := eq_of_hasSum_pow (a := a) (b := b) (f := f) (by norm_num : (0 : ℝ) < 1)
    (fun x hx ↦ by
      have hx1 : 1 - x ≠ 0 := by linarith [abs_lt.mp hx]
      have hsub := (hasSum_choose_add_mul_harmonic_sub_mul_pow p hx).sub
        (hasSum_choose_add_mul_harmonic_mul_pow p hx)
      have hsum_eq : (∑ k ∈ Icc 1 p, (1 - x) ^ k / (k : ℝ)) / (1 - x) ^ (p + 1) =
          ∑ k ∈ Icc 1 p, 1 / ((k : ℝ) * (1 - x) ^ (p - k + 1)) := by
        rw [sum_div]; refine sum_congr rfl fun k hk ↦ ?_
        have hkp : k ≤ p := (mem_Icc.mp hk).2
        rw [show (1 - x) ^ (p + 1) = (1 - x) ^ k * (1 - x) ^ (p - k + 1) by
          rw [← pow_add, show k + (p - k + 1) = p + 1 by omega]]
        field_simp [pow_ne_zero k hx1, pow_ne_zero (p - k + 1) hx1]
      rw [show -Real.log (1 - x) / (1 - x) ^ (p + 1) -
          ((harmonic p : ℝ) - Real.log (1 - x) - ∑ k ∈ Icc 1 p, (1 - x) ^ k / (k : ℝ)) /
            (1 - x) ^ (p + 1) = f x by dsimp [f]; rw [← hsum_eq]; ring] at hsub
      exact hsub.congr_fun fun m ↦ by dsimp [a]; ring)
    (fun x hx ↦ by
      have h0 : HasSum (fun m : ℕ ↦ (-(harmonic p : ℝ) * ((m + p).choose m : ℝ)) * x ^ m)
          (-(harmonic p : ℝ) / (1 - x) ^ (p + 1)) := by
        have hs := (hasSum_choose_add_mul_pow p hx).mul_left (-(harmonic p : ℝ))
        rw [show -(harmonic p : ℝ) * (1 / (1 - x) ^ (p + 1)) =
            -(harmonic p : ℝ) / (1 - x) ^ (p + 1) by ring] at hs
        exact hs.congr_fun fun m ↦ by rw [choose_add_symm m p]; ring
      have hk_sum : ∀ k ∈ Icc 1 p, HasSum (fun m : ℕ ↦ (((m + p - k).choose m : ℝ) / (k : ℝ)) *
          x ^ m) (1 / ((k : ℝ) * (1 - x) ^ (p - k + 1))) := fun k hk ↦ by
        have hkp : k ≤ p := (mem_Icc.mp hk).2
        have hs := (hasSum_choose_add_mul_pow (p - k) hx).mul_left (1 / (k : ℝ))
        rw [one_div_mul_one_div] at hs
        exact hs.congr_fun fun m ↦ by
          rw [choose_add_symm m (p - k), show m + (p - k) = m + p - k by omega]; ring
      exact (h0.add ((hasSum_sum hk_sum).congr_fun fun m ↦ by rw [← sum_mul])).congr_fun
        fun m ↦ by dsimp [b]; ring)
    n
  dsimp only [a, b] at heq
  have hpos : ((n + p).choose n : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : n ≤ n + p)).ne'
  have hdiv : (∑ k ∈ Icc 1 p, ((n + p - k).choose n : ℝ) / (k : ℝ)) / ((n + p).choose n : ℝ) =
      (harmonic (n + p) : ℝ) - (harmonic n : ℝ) := (div_eq_iff hpos).mpr (by linarith [heq])
  linarith [hdiv]

/-! ### Theorem 6 and Remark 3 -/

private lemma hasSum_half_sqrt_mul_neg_log_div_pow (q : ℕ) {x : ℝ} (hx : |x| < 1 / 4) :
    HasSum (fun n : ℕ ↦ (∑ j ∈ range (n + 1),
        ((j + q).choose j : ℝ) * (4 : ℝ) ^ j * ((harmonic (j + q) : ℝ) - (harmonic q : ℝ)) *
          (-catalanExt ((n : ℤ) - (j : ℤ) - 1))) * x ^ n)
      (1 / 2 * Real.sqrt (1 - 4 * x) * (-Real.log (1 - 4 * x) / (1 - 4 * x) ^ (q + 1))) := by
  have h4x : |4 * x| < 1 := by rw [abs_mul, abs_of_pos (by norm_num)]; linarith
  have h1 : HasSum (fun m : ℕ ↦ (((m + q).choose m : ℝ) * (4 : ℝ) ^ m *
      ((harmonic (m + q) : ℝ) - (harmonic q : ℝ))) * x ^ m)
      (-Real.log (1 - 4 * x) / (1 - 4 * x) ^ (q + 1)) :=
    (hasSum_choose_add_mul_harmonic_sub_mul_pow q h4x).congr_fun fun m ↦ by rw [mul_pow]; ring
  have hcp := hasSum_pow_cauchy_product h1 (hasSum_half_sqrt_one_sub_four_mul hx)
  rw [mul_comm (-Real.log (1 - 4 * x) / (1 - 4 * x) ^ (q + 1))] at hcp
  refine hcp.congr_fun fun n ↦ congrArg (· * x ^ n) (sum_congr rfl fun j hj ↦ ?_)
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [show ((n - j : ℕ) : ℤ) - 1 = (n : ℤ) - (j : ℤ) - 1 by omega]

/-- **Remark 3** (`Section 2`, `L356`): extended-Catalan form of Theorem 6 using
$C_{-1} = -1/2$, valid for all $n, p \in \mathbb{N}$. -/
theorem sum_choose_add_mul_centralBinom_mul_oddHarmonic_eq_catalanExt (n p : ℕ) :
    ∑ j ∈ range (n + 1), ((p + j).choose j : ℝ) * (Nat.centralBinom (n - j) : ℝ) *
        (4 : ℝ) ^ j * Harmonic.oddHarmonic (n - j) 1 =
      -∑ j ∈ range (n + 1), ((p + j + 1).choose j : ℝ) * (4 : ℝ) ^ j *
        catalanExt ((n : ℤ) - (j : ℤ) - 1) *
          ((harmonic (p + j + 1) : ℝ) - (harmonic (p + 1) : ℝ)) := by
  let a : ℕ → ℝ := fun m ↦ ∑ j ∈ range (m + 1), ((p + j).choose j : ℝ) *
    (Nat.centralBinom (m - j) : ℝ) * (4 : ℝ) ^ j * Harmonic.oddHarmonic (m - j) 1
  let b : ℕ → ℝ := fun m ↦ -∑ j ∈ range (m + 1), ((p + j + 1).choose j : ℝ) * (4 : ℝ) ^ j *
    catalanExt ((m : ℤ) - (j : ℤ) - 1) * ((harmonic (p + j + 1) : ℝ) - (harmonic (p + 1) : ℝ))
  let f : ℝ → ℝ := fun x ↦
    1 / 2 * Real.sqrt (1 - 4 * x) * (-Real.log (1 - 4 * x) / (1 - 4 * x) ^ (p + 2))
  refine eq_of_hasSum_pow (a := a) (b := b) (f := f) (by norm_num : (0 : ℝ) < 1 / 4)
    (fun x hx ↦ ?_) (fun x hx ↦ ?_) n
  · have h4x : |4 * x| < 1 := by rw [abs_mul, abs_of_pos (by norm_num)]; linarith
    have hpos : 0 < 1 - 4 * x := by linarith [abs_lt.mp hx]
    have hchoose : HasSum (fun m : ℕ ↦ (((p + m).choose m : ℝ) * (4 : ℝ) ^ m) * x ^ m)
        (1 / (1 - 4 * x) ^ (p + 1)) :=
      (hasSum_choose_add_mul_pow p h4x).congr_fun fun m ↦ by
        rw [add_comm p m, ← choose_add_symm m p, mul_pow]; ring
    have hcp := hasSum_pow_cauchy_product hchoose (hasSum_centralBinom_mul_oddHarmonic_mul_pow hx)
    rw [show 1 / (1 - 4 * x) ^ (p + 1) * (-Real.log (1 - 4 * x) / (2 * Real.sqrt (1 - 4 * x))) =
        f x by
      dsimp [f]; rw [show p + 2 = (p + 1) + 1 by omega, pow_succ (1 - 4 * x) (p + 1)]
      field_simp [Real.sqrt_ne_zero'.mpr hpos, hpos.ne', pow_ne_zero (p + 1) hpos.ne']
      rw [Real.sq_sqrt hpos.le]; ring] at hcp
    exact hcp.congr_fun fun m ↦ congrArg (· * x ^ m) (sum_congr rfl fun j _ ↦ by ring)
  · refine (hasSum_half_sqrt_mul_neg_log_div_pow (p + 1) hx).congr_fun fun m ↦
      congrArg (· * x ^ m) ?_
    dsimp [b]; rw [← sum_neg_distrib]
    exact sum_congr rfl fun j _ ↦ by rw [show j + (p + 1) = p + j + 1 by omega]; ring

/-- **Theorem 6** (`Section 2`, `\eqref{thm2_id}`, `L320–321`):
$\sum_{j=0}^n \binom{p+j}{j}\binom{2(n-j)}{n-j} 4^j O_{n-j} =
2^{2n-1}\binom{n+p+1}{n}(H_{n+p+1} - H_{p+1}) -
\sum_{j=1}^n \binom{p+j}{j-1} 4^{j-1} C_{n-j}(H_{p+j} - H_{p+1})$
for all $n, p \in \mathbb{N}$. -/
theorem sum_choose_add_mul_centralBinom_mul_oddHarmonic (n p : ℕ) :
    ∑ j ∈ range (n + 1), ((p + j).choose j : ℝ) * (Nat.centralBinom (n - j) : ℝ) *
        (4 : ℝ) ^ j * Harmonic.oddHarmonic (n - j) 1 =
      (2 : ℝ) ^ (2 * (n : ℤ) - 1) * ((n + p + 1).choose n : ℝ) *
          ((harmonic (n + p + 1) : ℝ) - (harmonic (p + 1) : ℝ)) -
        ∑ j ∈ Icc 1 n, ((p + j).choose (j - 1) : ℝ) * (4 : ℝ) ^ (j - 1) * (catalan (n - j) : ℝ) *
          ((harmonic (p + j) : ℝ) - (harmonic (p + 1) : ℝ)) := by
  rw [sum_choose_add_mul_centralBinom_mul_oddHarmonic_eq_catalanExt]
  have hcat : -∑ j ∈ range (n + 1), ((p + j + 1).choose j : ℝ) * (4 : ℝ) ^ j *
        catalanExt ((n : ℤ) - (j : ℤ) - 1) *
        ((harmonic (p + j + 1) : ℝ) - (harmonic (p + 1) : ℝ)) =
      ∑ j ∈ range (n + 1), (((p + j + 1).choose j : ℝ) * (4 : ℝ) ^ j *
        ((harmonic (p + j + 1) : ℝ) - (harmonic (p + 1) : ℝ))) *
        (-catalanExt ((n : ℤ) - (j : ℤ) - 1)) := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun j _ ↦ by ring
  rw [hcat, sum_range_mul_neg_catalanExt _ n, show p + n + 1 = n + p + 1 by omega]
  have htail : ∑ j ∈ Icc 1 n, ((p + (j - 1) + 1).choose (j - 1) : ℝ) * (4 : ℝ) ^ (j - 1) *
        ((harmonic (p + (j - 1) + 1) : ℝ) - (harmonic (p + 1) : ℝ)) * (catalan (n - j) : ℝ) =
      ∑ j ∈ Icc 1 n, ((p + j).choose (j - 1) : ℝ) * (4 : ℝ) ^ (j - 1) * (catalan (n - j) : ℝ) *
        ((harmonic (p + j) : ℝ) - (harmonic (p + 1) : ℝ)) :=
    sum_congr rfl fun j hj ↦ by
      have hj1 : 1 ≤ j := (mem_Icc.mp hj).1; rw [show p + (j - 1) + 1 = p + j by omega]; ring
  rw [htail]; linear_combination ((n + p + 1).choose n : ℝ) *
    ((harmonic (n + p + 1) : ℝ) - (harmonic (p + 1) : ℝ)) * four_pow_mul_half n

/-- **Theorem 6**, $p = 0$ specialization (`Section 2`, `L326–327`):
$\sum_{j=0}^n \binom{2j}{j} \frac{O_j}{4^j} = \frac{n+1}{2} (H_{n+1} - 1) -
\sum_{j=1}^n \frac{j\, C_{n-j}}{4^{n+1-j}} (H_j - 1)$
for all $n \in \mathbb{N}$. -/
theorem sum_centralBinom_mul_oddHarmonic_div_four_pow (n : ℕ) :
    ∑ j ∈ range (n + 1), (Nat.centralBinom j : ℝ) * Harmonic.oddHarmonic j 1 / (4 : ℝ) ^ j =
      ((n : ℝ) + 1) / 2 * ((harmonic (n + 1) : ℝ) - 1) -
        ∑ j ∈ Icc 1 n, (j : ℝ) * (catalan (n - j) : ℝ) / (4 : ℝ) ^ (n + 1 - j) *
          ((harmonic j : ℝ) - 1) := by
  have h := congrArg (· / (4 : ℝ) ^ n) (sum_choose_add_mul_centralBinom_mul_oddHarmonic n 0)
  have hH1 : (harmonic 1 : ℝ) = 1 := by norm_num [harmonic_succ]
  have hlhs : (∑ j ∈ range (n + 1), ((0 + j).choose j : ℝ) * (Nat.centralBinom (n - j) : ℝ) *
        (4 : ℝ) ^ j * Harmonic.oddHarmonic (n - j) 1) / (4 : ℝ) ^ n =
      ∑ j ∈ range (n + 1), (Nat.centralBinom j : ℝ) * Harmonic.oddHarmonic j 1 / (4 : ℝ) ^ j := by
    rw [sum_div, ← Finset.sum_range_reflect (fun j ↦ (Nat.centralBinom j : ℝ) *
      Harmonic.oddHarmonic j 1 / (4 : ℝ) ^ j) (n + 1)]
    refine sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
    simp only [zero_add, Nat.choose_self, Nat.cast_one, one_mul, Nat.add_sub_cancel]
    rw [show (4 : ℝ) ^ n = (4 : ℝ) ^ j * (4 : ℝ) ^ (n - j) by
      rw [← pow_add, Nat.add_sub_of_le hjn]]
    field_simp [pow_ne_zero j (by norm_num : (4 : ℝ) ≠ 0),
      pow_ne_zero (n - j) (by norm_num : (4 : ℝ) ≠ 0)]
  have hrhs1 : (2 : ℝ) ^ (2 * (n : ℤ) - 1) * ((n + 0 + 1).choose n : ℝ) *
        ((harmonic (n + 0 + 1) : ℝ) - (harmonic (0 + 1) : ℝ)) / (4 : ℝ) ^ n =
      ((n : ℝ) + 1) / 2 * ((harmonic (n + 1) : ℝ) - 1) := by
    rw [show (n + 0 + 1).choose n = n + 1 by
        rw [add_zero, add_comm n 1, choose_add_symm 1 n, Nat.choose_one_right, add_comm],
      show n + 0 + 1 = n + 1 by omega, show (0 + 1 : ℕ) = 1 by rfl, hH1]
    push_cast; rw [← four_pow_mul_half n]; field_simp [show (4 : ℝ) ^ n ≠ 0 by positivity]
  have hrhs2 : (∑ j ∈ Icc 1 n, ((0 + j).choose (j - 1) : ℝ) * (4 : ℝ) ^ (j - 1) *
        (catalan (n - j) : ℝ) * ((harmonic (0 + j) : ℝ) - (harmonic (0 + 1) : ℝ))) / (4 : ℝ) ^ n =
      ∑ j ∈ Icc 1 n, (j : ℝ) * (catalan (n - j) : ℝ) / (4 : ℝ) ^ (n + 1 - j) *
        ((harmonic j : ℝ) - 1) := by
    rw [sum_div]; refine sum_congr rfl fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (mem_Icc.mp hj).1; have hjn : j ≤ n := (mem_Icc.mp hj).2
    rw [show (0 + j).choose (j - 1) = j by
        rw [zero_add, ← Nat.choose_symm (by omega : j - 1 ≤ j),
          show j - (j - 1) = 1 by omega, Nat.choose_one_right],
      zero_add, show (0 + 1 : ℕ) = 1 by rfl, hH1, show (4 : ℝ) ^ n = (4 : ℝ) ^ (j - 1) *
        (4 : ℝ) ^ (n + 1 - j) by rw [← pow_add, show j - 1 + (n + 1 - j) = n by omega]]
    field_simp [pow_ne_zero (j - 1) (by norm_num : (4 : ℝ) ≠ 0),
      pow_ne_zero (n + 1 - j) (by norm_num : (4 : ℝ) ≠ 0)]
  rw [hlhs, sub_div, hrhs1, hrhs2] at h; exact h

/-! ### Theorem 7 and Corollary 8 -/

/-- Boyadzhiev's reciprocal shifted-binomial generating series (`Section 2`, `L381`):
$\sum_{n=1}^\infty \binom{n+p}{n} \frac{x^n}{n} =
-H_p - \ln(1-x) + \sum_{k=1}^p \frac{1}{k(1-x)^k}$
for all $p \in \mathbb{N}$ and $|x| < 1$. -/
theorem hasSum_choose_add_div_mul_pow (p : ℕ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else ((n + p).choose n : ℝ) / (n : ℝ) * x ^ n)
      (-(harmonic p : ℝ) - Real.log (1 - x) +
        ∑ k ∈ Icc 1 p, 1 / ((k : ℝ) * (1 - x) ^ k)) := by
  induction p with
  | zero =>
    simp only [harmonic_zero, Rat.cast_zero, neg_zero, zero_sub,
      Icc_eq_empty_of_lt (by omega : (0 : ℕ) < 1), sum_empty, add_zero]
    exact (Real.hasSum_pow_div_natCast hx).congr_fun fun n ↦ by
      rcases n with _ | m <;> simp [div_eq_mul_inv, mul_comm]
  | succ p ih =>
    have hs : HasSum (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else ((n + p).choose p : ℝ) * x ^ n)
        (1 / (1 - x) ^ (p + 1) - 1) := by
      refine (hasSum_nat_add_iff' 1).mp ?_; simp only [sum_range_one, ↓reduceIte, sub_zero]
      have h1 := (hasSum_nat_add_iff' 1).mpr (hasSum_choose_add_mul_pow p hx)
      simp only [sum_range_one, zero_add, Nat.choose_self, Nat.cast_one, pow_zero, mul_one] at h1
      exact h1.congr_fun fun m ↦ by rw [ite_eq_right_iff.mpr (by omega), add_comm m 1]
    have hcomb := ih.add (hs.mul_left (1 / ((p : ℝ) + 1)))
    rw [show -(harmonic p : ℝ) - Real.log (1 - x) + ∑ k ∈ Icc 1 p, 1 / ((k : ℝ) * (1 - x) ^ k) +
          1 / ((p : ℝ) + 1) * (1 / (1 - x) ^ (p + 1) - 1) =
        -(harmonic (p + 1) : ℝ) - Real.log (1 - x) +
          ∑ k ∈ Icc 1 (p + 1), 1 / ((k : ℝ) * (1 - x) ^ k) by
      rw [sum_Icc_succ_top (by omega), harmonic_succ, Rat.cast_add, Rat.cast_inv,
        Rat.cast_natCast]
      have hx1 : (1 - x) ^ (p + 1) ≠ 0 := pow_ne_zero (p + 1) (by linarith [abs_lt.mp hx])
      push_cast; field_simp [show (p : ℝ) + 1 ≠ 0 by positivity, hx1]; ring] at hcomb
    refine hcomb.congr_fun fun n ↦ ?_
    rcases n with _ | m
    · simp
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      have hpas : ((m + 1 + (p + 1)).choose (m + 1) : ℝ) =
          ((m + 1 + p).choose m : ℝ) + ((m + 1 + p).choose (m + 1) : ℝ) := by
        rw [show m + 1 + (p + 1) = (m + 1 + p) + 1 by omega]
        exact_mod_cast Nat.choose_succ_succ (m + 1 + p) m
      have hR : ((m + 1 + p).choose m : ℝ) / ((m + 1 : ℕ) : ℝ) =
          ((m + 1 + p).choose p : ℝ) / ((p : ℝ) + 1) := by
        have hnat := Nat.choose_succ_right_eq (m + 1 + p) m
        rw [show m + 1 + p - m = p + 1 by omega, ← choose_add_symm (m + 1) p] at hnat
        have hR' : ((m + 1 + p).choose p : ℝ) * ((m + 1 : ℕ) : ℝ) =
            ((m + 1 + p).choose m : ℝ) * ((p + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at hR' ⊢; rw [div_eq_div_iff (by positivity) (by positivity)]; exact hR'.symm
      rw [hpas, add_div, hR]; ring

/-- **Theorem 7** (`Section 2`, `L366–368`):
for all $n \ge 1$ and $p \in \mathbb{N}$,
$\sum_{j=1}^n \binom{p+j}{j}\binom{2(n-j)}{n-j} \frac{4^j}{j} O_{n-j} =
-\binom{2n}{n} H_p O_n + 2^{2n-1} S_n - \sum_{j=0}^{n-1} 4^{n-j-1} C_j S_{n-j-1} +
\frac{1}{2}\sum_{k=1}^p \frac{1}{k}\left(4^n \binom{n+k}{n}(H_{n+k}-H_k) -
\frac{1}{2}\sum_{j=1}^n \binom{j+k-1}{j-1} 4^j (H_{k+j-1}-H_k) C_{n-j}\right)$,
where $S_n = \sum_{m=1}^n \frac{H_{n-m}}{m}$. -/
theorem sum_Icc_choose_add_mul_centralBinom_div_mul_oddHarmonic (n p : ℕ) (hn : 1 ≤ n) :
    ∑ j ∈ Icc 1 n, ((p + j).choose j : ℝ) * (Nat.centralBinom (n - j) : ℝ) *
        ((4 : ℝ) ^ j / (j : ℝ)) * Harmonic.oddHarmonic (n - j) 1 =
      -(Nat.centralBinom n : ℝ) * (harmonic p : ℝ) * Harmonic.oddHarmonic n 1 +
        (2 : ℝ) ^ (2 * n - 1) * (∑ m ∈ Icc 1 n, (harmonic (n - m) : ℝ) / (m : ℝ)) -
        ∑ j ∈ range n, (4 : ℝ) ^ (n - j - 1) * (catalan j : ℝ) *
          (∑ m ∈ Icc 1 (n - j - 1), (harmonic (n - j - 1 - m) : ℝ) / (m : ℝ)) +
        1 / 2 * ∑ k ∈ Icc 1 p, 1 / (k : ℝ) *
          ((4 : ℝ) ^ n * ((n + k).choose n : ℝ) * ((harmonic (n + k) : ℝ) - (harmonic k : ℝ)) -
            1 / 2 * ∑ j ∈ Icc 1 n, ((j + k - 1).choose (j - 1) : ℝ) * (4 : ℝ) ^ j *
              ((harmonic (k + j - 1) : ℝ) - (harmonic k : ℝ)) * (catalan (n - j) : ℝ)) := by
  let a1 : ℕ → ℝ := fun m ↦ if m = 0 then 0 else ((m + p).choose m : ℝ) * (4 : ℝ) ^ m / (m : ℝ)
  let b1 : ℕ → ℝ := fun m ↦ (Nat.centralBinom m : ℝ) * Harmonic.oddHarmonic m 1
  let c2 : ℕ → ℝ := fun m ↦ (4 : ℝ) ^ m * ∑ r ∈ Icc 1 m, (harmonic (m - r) : ℝ) / (r : ℝ)
  let a : ℕ → ℝ := fun m ↦ ∑ j ∈ range (m + 1), a1 j * b1 (m - j)
  let b : ℕ → ℝ := fun m ↦ -(harmonic p : ℝ) * b1 m +
    ∑ j ∈ range (m + 1), (-catalanExt ((j : ℤ) - 1)) * c2 (m - j) +
    ∑ k ∈ Icc 1 p, 1 / (k : ℝ) * ∑ j ∈ range (m + 1),
      ((j + k).choose j : ℝ) * (4 : ℝ) ^ j * ((harmonic (j + k) : ℝ) - (harmonic k : ℝ)) *
        (-catalanExt ((m : ℤ) - (j : ℤ) - 1))
  let f : ℝ → ℝ := fun x ↦ (-(harmonic p : ℝ) - Real.log (1 - 4 * x) +
    ∑ k ∈ Icc 1 p, 1 / ((k : ℝ) * (1 - 4 * x) ^ k)) *
      (-Real.log (1 - 4 * x) / (2 * Real.sqrt (1 - 4 * x)))
  have heq := eq_of_hasSum_pow (a := a) (b := b) (f := f) (by norm_num : (0 : ℝ) < 1 / 4)
    (fun x hx ↦ by
      have h4x : |4 * x| < 1 := by rw [abs_mul, abs_of_pos (by norm_num)]; linarith
      have ha1 : HasSum (fun m ↦ a1 m * x ^ m) (-(harmonic p : ℝ) - Real.log (1 - 4 * x) +
          ∑ k ∈ Icc 1 p, 1 / ((k : ℝ) * (1 - 4 * x) ^ k)) := by
        refine (hasSum_choose_add_div_mul_pow p h4x).congr_fun fun m ↦ ?_
        rcases m with _ | k <;> [simp [a1]; simp only [a1, Nat.add_eq_zero_iff, one_ne_zero,
          and_false, ↓reduceIte, mul_pow]]
        ring
      exact hasSum_pow_cauchy_product ha1 (hasSum_centralBinom_mul_oddHarmonic_mul_pow hx))
    (fun x hx ↦ by
      have hpos : 0 < 1 - 4 * x := by linarith [abs_lt.mp hx]
      have hsq : Real.sqrt (1 - 4 * x) ^ 2 = 1 - 4 * x := Real.sq_sqrt hpos.le
      have hrt : Real.sqrt (1 - 4 * x) ≠ 0 := by positivity
      have h14 : 1 - 4 * x ≠ 0 := hpos.ne'
      have hp1 : HasSum (fun m ↦ (-(harmonic p : ℝ) * b1 m) * x ^ m)
          (-(harmonic p : ℝ) * (-Real.log (1 - 4 * x) / (2 * Real.sqrt (1 - 4 * x)))) :=
        ((hasSum_centralBinom_mul_oddHarmonic_mul_pow hx).mul_left _).congr_fun fun m ↦ by
          dsimp [b1]; ring
      have hp2 := hasSum_pow_cauchy_product (hasSum_half_sqrt_one_sub_four_mul hx)
        (hasSum_sum_harmonic_div_mul_pow hx)
      have hk : ∀ k ∈ Icc 1 p, HasSum (fun m ↦ (1 / (k : ℝ) * ∑ j ∈ range (m + 1),
            ((j + k).choose j : ℝ) * (4 : ℝ) ^ j * ((harmonic (j + k) : ℝ) - (harmonic k : ℝ)) *
              (-catalanExt ((m : ℤ) - (j : ℤ) - 1))) * x ^ m)
          (1 / (k : ℝ) * (1 / 2 * Real.sqrt (1 - 4 * x) *
            (-Real.log (1 - 4 * x) / (1 - 4 * x) ^ (k + 1)))) := fun k _ ↦
        ((hasSum_half_sqrt_mul_neg_log_div_pow k hx).mul_left (1 / (k : ℝ))).congr_fun
          fun m ↦ by ring
      have htot := (hp1.add hp2).add ((hasSum_sum hk).congr_fun fun m ↦ by rw [← sum_mul])
      have hsum_eq : ∑ k ∈ Icc 1 p, 1 / (k : ℝ) * (1 / 2 * Real.sqrt (1 - 4 * x) *
              (-Real.log (1 - 4 * x) / (1 - 4 * x) ^ (k + 1))) =
            (∑ k ∈ Icc 1 p, 1 / ((k : ℝ) * (1 - 4 * x) ^ k)) *
              (-Real.log (1 - 4 * x) / (2 * Real.sqrt (1 - 4 * x))) := by
        rw [sum_mul]; refine sum_congr rfl fun k _ ↦ ?_
        rw [pow_succ (1 - 4 * x) k]; field_simp [hrt, h14, pow_ne_zero k h14]; rw [hsq]
      rw [show -(harmonic p : ℝ) * (-Real.log (1 - 4 * x) / (2 * Real.sqrt (1 - 4 * x))) +
            1 / 2 * Real.sqrt (1 - 4 * x) * (Real.log (1 - 4 * x) ^ 2 / (1 - 4 * x)) +
            ∑ k ∈ Icc 1 p, 1 / (k : ℝ) * (1 / 2 * Real.sqrt (1 - 4 * x) *
              (-Real.log (1 - 4 * x) / (1 - 4 * x) ^ (k + 1))) = f x by
        dsimp [f]; rw [hsum_eq]; field_simp [hrt, h14]; rw [hsq]; ring] at htot
      exact htot.congr_fun fun m ↦ by dsimp [b, c2]; ring)
    n
  have hlhs : a n = ∑ j ∈ Icc 1 n, ((p + j).choose j : ℝ) * (Nat.centralBinom (n - j) : ℝ) *
      ((4 : ℝ) ^ j / (j : ℝ)) * Harmonic.oddHarmonic (n - j) 1 := by
    dsimp [a, a1, b1]; rw [sum_range_succ']
    simp only [↓reduceIte, zero_mul, add_zero, sum_Icc_one_eq_sum_range]
    exact sum_congr rfl fun k _ ↦ by
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]; rw [add_comm (k + 1) p]
      ring
  have hp2_eq : ∑ j ∈ range (n + 1), (-catalanExt ((j : ℤ) - 1)) * c2 (n - j) =
      (2 : ℝ) ^ (2 * n - 1) * (∑ m ∈ Icc 1 n, (harmonic (n - m) : ℝ) / (m : ℝ)) -
        ∑ j ∈ range n, (4 : ℝ) ^ (n - j - 1) * (catalan j : ℝ) *
          (∑ m ∈ Icc 1 (n - j - 1), (harmonic (n - j - 1 - m) : ℝ) / (m : ℝ)) := by
    rw [sum_range_succ']
    simp only [Nat.sub_zero, Nat.cast_zero, zero_sub, catalanExt_neg_one, neg_div, neg_neg]
    dsimp [c2]
    have hpow2 : (4 : ℝ) ^ n * (1 / 2 : ℝ) = (2 : ℝ) ^ (2 * n - 1) := by
      have h2 := four_pow_mul_half n
      rwa [show (2 * (n : ℤ) - 1 : ℤ) = ((2 * n - 1 : ℕ) : ℤ) by omega, zpow_natCast] at h2
    have htail : ∑ k ∈ range n, -catalanExt ((k : ℤ) + 1 - 1) * (4 ^ (n - (k + 1)) *
          ∑ r ∈ Icc 1 (n - (k + 1)), (harmonic (n - (k + 1) - r) : ℝ) / (r : ℝ)) =
        -∑ j ∈ range n, (4 : ℝ) ^ (n - j - 1) * (catalan j : ℝ) *
          (∑ m ∈ Icc 1 (n - j - 1), (harmonic (n - j - 1 - m) : ℝ) / (m : ℝ)) := by
      rw [← sum_neg_distrib]; refine sum_congr rfl fun j _ ↦ ?_
      rw [add_sub_cancel_right, catalanExt_natCast, show n - (j + 1) = n - j - 1 by omega]; ring
    rw [add_comm, htail]
    linear_combination (∑ r ∈ Icc 1 n, (harmonic (n - r) : ℝ) / (r : ℝ)) * hpow2
  have hp3_eq : ∑ k ∈ Icc 1 p, 1 / (k : ℝ) * ∑ j ∈ range (n + 1), ((j + k).choose j : ℝ) *
        (4 : ℝ) ^ j * ((harmonic (j + k) : ℝ) - (harmonic k : ℝ)) *
        (-catalanExt ((n : ℤ) - (j : ℤ) - 1)) =
      1 / 2 * ∑ k ∈ Icc 1 p, 1 / (k : ℝ) *
        ((4 : ℝ) ^ n * ((n + k).choose n : ℝ) * ((harmonic (n + k) : ℝ) - (harmonic k : ℝ)) -
          1 / 2 * ∑ j ∈ Icc 1 n, ((j + k - 1).choose (j - 1) : ℝ) * (4 : ℝ) ^ j *
            ((harmonic (k + j - 1) : ℝ) - (harmonic k : ℝ)) * (catalan (n - j) : ℝ)) := by
    rw [mul_sum]; refine sum_congr rfl fun k _ ↦ ?_
    rw [sum_range_mul_neg_catalanExt (fun j ↦ ((j + k).choose j : ℝ) * (4 : ℝ) ^ j *
      ((harmonic (j + k) : ℝ) - (harmonic k : ℝ))) n]
    have htail : ∑ j ∈ Icc 1 n, ((j - 1 + k).choose (j - 1) : ℝ) * (4 : ℝ) ^ (j - 1) *
          ((harmonic (j - 1 + k) : ℝ) - (harmonic k : ℝ)) * (catalan (n - j) : ℝ) =
        1 / 4 * ∑ j ∈ Icc 1 n, ((j + k - 1).choose (j - 1) : ℝ) * (4 : ℝ) ^ j *
          ((harmonic (k + j - 1) : ℝ) - (harmonic k : ℝ)) * (catalan (n - j) : ℝ) := by
      rw [mul_sum]; refine sum_congr rfl fun j hj ↦ ?_
      have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
      rw [show j - 1 + k = j + k - 1 by omega, show k + j - 1 = j + k - 1 by omega,
        show (4 : ℝ) ^ j = 4 * (4 : ℝ) ^ (j - 1) by
          rw [← pow_succ', show j - 1 + 1 = j by omega]]; ring
    rw [htail]; ring
  dsimp only [b, b1] at heq; rw [hlhs, hp2_eq, hp3_eq] at heq; linear_combination heq

/-- **Theorem 7**, $p = 0$ specialization (`Section 2`, `L375`):
$\sum_{j=1}^n \binom{2(n-j)}{n-j} \frac{4^j}{j} O_{n-j} =
2^{2n-1} S_n - \sum_{j=1}^n 4^{j-1} C_{n-j} S_{j-1}$
for all $n \ge 1$. -/
theorem sum_Icc_centralBinom_mul_four_pow_div_mul_oddHarmonic (n : ℕ) (hn : 1 ≤ n) :
    ∑ j ∈ Icc 1 n, (Nat.centralBinom (n - j) : ℝ) * ((4 : ℝ) ^ j / (j : ℝ)) *
        Harmonic.oddHarmonic (n - j) 1 =
      (2 : ℝ) ^ (2 * n - 1) * (∑ m ∈ Icc 1 n, (harmonic (n - m) : ℝ) / (m : ℝ)) -
        ∑ j ∈ Icc 1 n, (4 : ℝ) ^ (j - 1) * (catalan (n - j) : ℝ) *
          (∑ m ∈ Icc 1 (j - 1), (harmonic (j - 1 - m) : ℝ) / (m : ℝ)) := by
  have h := sum_Icc_choose_add_mul_centralBinom_div_mul_oddHarmonic n 0 hn
  simp only [zero_add, Nat.choose_self, Nat.cast_one, one_mul, harmonic_zero, Rat.cast_zero,
    mul_zero, Icc_eq_empty_of_lt (by omega : (0 : ℕ) < 1), sum_empty, zero_add] at h
  have hbij : ∑ j ∈ Icc 1 n, (4 : ℝ) ^ (j - 1) * (catalan (n - j) : ℝ) *
        (∑ m ∈ Icc 1 (j - 1), (harmonic (j - 1 - m) : ℝ) / (m : ℝ)) =
      ∑ j ∈ range n, (4 : ℝ) ^ (n - j - 1) * (catalan j : ℝ) *
        (∑ m ∈ Icc 1 (n - j - 1), (harmonic (n - j - 1 - m) : ℝ) / (m : ℝ)) := by
    rw [sum_Icc_one_reflect]
    exact sum_congr rfl fun j hj ↦ by rw [Nat.sub_sub_self (mem_range.mp hj).le]
  rw [h, hbij]; ring

/-- **Corollary 8** (`Section 2`, `L395`):
$\sum_{m=1}^n \frac{H_{n-m}}{m} = 2 \sum_{m=1}^n \frac{H_{m-1}}{m}$
for all $n \in \mathbb{N}$. -/
theorem sum_Icc_harmonic_sub_div_eq_two_mul (n : ℕ) :
    ∑ m ∈ Icc 1 n, (harmonic (n - m) : ℝ) / (m : ℝ) =
      2 * ∑ m ∈ Icc 1 n, (harmonic (m - 1) : ℝ) / (m : ℝ) := by
  let a : ℕ → ℝ := fun m ↦ (4 : ℝ) ^ m * ∑ k ∈ Icc 1 m, (harmonic (m - k) : ℝ) / (k : ℝ)
  let b : ℕ → ℝ := fun m ↦ ∑ j ∈ range (m + 1),
    (2 * (4 : ℝ) ^ j * ((harmonic (j - 1) : ℝ) / (j : ℝ))) * (4 : ℝ) ^ (m - j)
  let f : ℝ → ℝ := fun x ↦ Real.log (1 - 4 * x) ^ 2 / (1 - 4 * x)
  have heq := eq_of_hasSum_pow (a := a) (b := b) (f := f) (by norm_num : (0 : ℝ) < 1 / 4)
    (fun x hx ↦ hasSum_sum_harmonic_div_mul_pow hx)
    (fun x hx ↦ by
      have h4x : |4 * x| < 1 := by rw [abs_mul, abs_of_pos (by norm_num)]; linarith
      have h1 : HasSum (fun j : ℕ ↦ (2 * (4 : ℝ) ^ j * ((harmonic (j - 1) : ℝ) / (j : ℝ))) *
          x ^ j) (Real.log (1 - 4 * x) ^ 2) := by
        have hs := (hasSum_harmonic_sub_one_div_mul_pow h4x).mul_left 2
        rw [show 2 * (1 / 2 * Real.log (1 - 4 * x) ^ 2) = Real.log (1 - 4 * x) ^ 2 by ring] at hs
        exact hs.congr_fun fun j ↦ by rw [mul_pow]; ring
      have h2 : HasSum (fun j : ℕ ↦ (4 : ℝ) ^ j * x ^ j) (1 / (1 - 4 * x)) := by
        simpa only [← one_div] using (hasSum_geometric_of_abs_lt_one h4x).congr_fun
          fun j ↦ by rw [mul_pow]
      have hcp := hasSum_pow_cauchy_product h1 h2
      rwa [show Real.log (1 - 4 * x) ^ 2 * (1 / (1 - 4 * x)) = f x by dsimp [f]; ring] at hcp)
    n
  have hb : b n = (4 : ℝ) ^ n * (2 * ∑ m ∈ Icc 1 n, (harmonic (m - 1) : ℝ) / (m : ℝ)) := by
    dsimp [b]; rw [sum_range_succ']
    simp only [pow_zero, Nat.cast_zero, div_zero, mul_zero, zero_mul, add_zero,
      sum_Icc_one_eq_sum_range, mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkn : k < n := mem_range.mp hk
    rw [show (4 : ℝ) ^ n = (4 : ℝ) ^ (k + 1) * (4 : ℝ) ^ (n - (k + 1)) by
      rw [← pow_add, Nat.add_sub_of_le (by omega : k + 1 ≤ n)]]; ring
  dsimp only [a] at heq; rw [hb] at heq
  exact mul_left_cancel₀ (by positivity : (4 : ℝ) ^ n ≠ 0) heq

/-- Partial-fraction identity for the inductive proof of **Corollary 8** (`Section 2`, `L401`):
$\sum_{j=1}^{n-1} \frac{1}{j(n-j)} = \frac{2H_{n-1}}{n}$ for all $n \ge 1$. -/
theorem sum_Ico_one_div_mul_sub (n : ℕ) (hn : 1 ≤ n) :
    ∑ j ∈ Ico 1 n, (1 : ℝ) / ((j : ℝ) * ((n : ℝ) - (j : ℝ))) =
      2 * (harmonic (n - 1) : ℝ) / (n : ℝ) := by
  have hharm : ∑ j ∈ Ico 1 n, (1 : ℝ) / (j : ℝ) = (harmonic (n - 1) : ℝ) := by
    rw [show Ico 1 n = Icc 1 (n - 1) by ext j; simp only [mem_Ico, mem_Icc]; omega,
      ← Harmonic.genHarmonic_one, Harmonic.genHarmonic_def]
    exact sum_congr rfl fun j _ ↦ by rw [Real.rpow_neg_one, one_div]
  have hrev : ∑ j ∈ Ico 1 n, (1 : ℝ) / ((n : ℝ) - (j : ℝ)) = ∑ j ∈ Ico 1 n, (1 : ℝ) / (j : ℝ) :=
    sum_bij (fun j _ ↦ n - j)
      (fun _ hj ↦ mem_Ico.mpr ⟨by rw [mem_Ico] at hj; omega, by rw [mem_Ico] at hj; omega⟩)
      (fun _ hj₁ _ hj₂ _ ↦ by rw [mem_Ico] at hj₁ hj₂; omega)
      (fun k hk ↦ ⟨n - k, mem_Ico.mpr ⟨by rw [mem_Ico] at hk; omega,
        by rw [mem_Ico] at hk; omega⟩, by rw [mem_Ico] at hk; omega⟩)
      fun j hj ↦ by rw [Nat.cast_sub (mem_Ico.mp hj).2.le]
  have hpf : ∑ j ∈ Ico 1 n, (1 : ℝ) / ((j : ℝ) * ((n : ℝ) - (j : ℝ))) =
      1 / (n : ℝ) * ∑ j ∈ Ico 1 n, ((1 : ℝ) / (j : ℝ) + (1 : ℝ) / ((n : ℝ) - (j : ℝ))) := by
    rw [mul_sum]; refine sum_congr rfl fun j hj ↦ ?_
    have hj1 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (mem_Ico.mp hj).1
    have hnj : (0 : ℝ) < (n : ℝ) - (j : ℝ) := sub_pos.mpr (by exact_mod_cast (mem_Ico.mp hj).2)
    field_simp [hj1.ne', hnj.ne', show (n : ℝ) ≠ 0 by positivity]; ring
  rw [hpf, sum_add_distrib, hrev, hharm]; ring

/-! ### Theorem 9 -/

/-- **Theorem 9** (`Section 2`, `L406–407`):
$\sum_{j=0}^n \binom{j+p}{j}\binom{2(n-j)}{n-j} 4^j H_j O_{n-j} =
\sum_{j=0}^n \binom{j+p}{j}\binom{2(n-j)}{n-j} 4^j O_{n-j} H_{j+p} -
\sum_{k=1}^p \frac{1}{k} \sum_{j=0}^n \binom{j+p-k}{j}\binom{2(n-j)}{n-j} 4^j O_{n-j}$
for all $n, p \in \mathbb{N}$. -/
theorem sum_choose_add_mul_centralBinom_mul_harmonic_mul_oddHarmonic (n p : ℕ) :
    ∑ j ∈ range (n + 1), ((j + p).choose j : ℝ) * (Nat.centralBinom (n - j) : ℝ) *
        (4 : ℝ) ^ j * (harmonic j : ℝ) * Harmonic.oddHarmonic (n - j) 1 =
      ∑ j ∈ range (n + 1), ((j + p).choose j : ℝ) * (Nat.centralBinom (n - j) : ℝ) *
          (4 : ℝ) ^ j * Harmonic.oddHarmonic (n - j) 1 * (harmonic (j + p) : ℝ) -
        ∑ k ∈ Icc 1 p, 1 / (k : ℝ) *
          ∑ j ∈ range (n + 1), ((j + p - k).choose j : ℝ) *
            (Nat.centralBinom (n - j) : ℝ) * (4 : ℝ) ^ j * Harmonic.oddHarmonic (n - j) 1 := by
  have hrhs1 : ∑ j ∈ range (n + 1), ((j + p).choose j : ℝ) * (Nat.centralBinom (n - j) : ℝ) *
        (4 : ℝ) ^ j * Harmonic.oddHarmonic (n - j) 1 * (harmonic (j + p) : ℝ) =
      ∑ j ∈ range (n + 1), ((j + p).choose j : ℝ) * (Nat.centralBinom (n - j) : ℝ) *
          (4 : ℝ) ^ j * (harmonic j : ℝ) * Harmonic.oddHarmonic (n - j) 1 +
        ∑ j ∈ range (n + 1), (Nat.centralBinom (n - j) : ℝ) * (4 : ℝ) ^ j *
          Harmonic.oddHarmonic (n - j) 1 *
            ∑ k ∈ Icc 1 p, ((j + p - k).choose j : ℝ) / (k : ℝ) := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun j _ ↦ ?_
    have hch : ((j + p).choose j : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega : j ≤ j + p)).ne'
    rw [harmonic_add_eq j p, mul_add]; field_simp [hch]
  rw [hrhs1, add_sub_assoc, eq_comm, add_eq_left, sub_eq_zero]
  simp_rw [mul_sum]; rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

/-! ### Spieß Convolution Identity and Corollary 10 -/

private lemma two_mul_sum_Icc_harmonic_sub_one_div (n : ℕ) :
    2 * ∑ k ∈ Icc 1 n, (harmonic (k - 1) : ℝ) / (k : ℝ) =
      (harmonic n : ℝ) ^ 2 - Harmonic.genHarmonic n 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), mul_add, ih, Nat.add_sub_cancel, harmonic_succ, Rat.cast_add,
      Rat.cast_inv, Rat.cast_natCast, genHarmonic_two_succ]
    push_cast; field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]; ring

private lemma sum_Icc_harmonic_sub_div_eq_harmonic_sq_sub (n : ℕ) :
    ∑ m ∈ Icc 1 n, (harmonic (n - m) : ℝ) / (m : ℝ) =
      (harmonic n : ℝ) ^ 2 - Harmonic.genHarmonic n 2 := by
  rw [sum_Icc_harmonic_sub_div_eq_two_mul, two_mul_sum_Icc_harmonic_sub_one_div]

/-- **Spieß harmonic convolution identity** (`Section 2`, `L435`):
$\sum_{j=0}^n H_j H_{n-j} = (n+1)\left((1 - H_{n+1})^2 + 1 - H_{n+1}^{(2)}\right)$
for all $n \in \mathbb{N}$. -/
theorem sum_harmonic_mul_harmonic (n : ℕ) :
    ∑ j ∈ range (n + 1), (harmonic j : ℝ) * (harmonic (n - j) : ℝ) =
      ((n : ℝ) + 1) *
        ((1 - (harmonic (n + 1) : ℝ)) ^ 2 + 1 - Harmonic.genHarmonic (n + 1) 2) := by
  induction n with
  | zero => simp [harmonic_succ, Harmonic.genHarmonic_one_left]
  | succ n ih =>
    have hdiff : ∑ j ∈ range (n + 2), (harmonic j : ℝ) * (harmonic (n + 1 - j) : ℝ) -
          ∑ j ∈ range (n + 1), (harmonic j : ℝ) * (harmonic (n - j) : ℝ) =
        ∑ m ∈ Icc 1 (n + 1), (harmonic (n + 1 - m) : ℝ) / (m : ℝ) := by
      rw [sum_range_succ, Nat.sub_self, harmonic_zero, Rat.cast_zero, mul_zero, add_zero,
        ← sum_sub_distrib, sum_Icc_one_reflect]
      refine sum_congr rfl fun j hj ↦ ?_
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [show n + 1 - (n + 1 - j) = j by omega, show n + 1 - j = (n - j) + 1 by omega,
        harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
      push_cast [Nat.cast_sub hjn, Nat.cast_sub (by omega : j ≤ n + 1)]; ring
    rw [sum_Icc_harmonic_sub_div_eq_harmonic_sq_sub (n + 1), ih] at hdiff
    have halg : ((n : ℝ) + 2) * ((1 - (harmonic (n + 2) : ℝ)) ^ 2 + 1 -
          Harmonic.genHarmonic (n + 2) 2) -
        ((n : ℝ) + 1) * ((1 - (harmonic (n + 1) : ℝ)) ^ 2 + 1 -
          Harmonic.genHarmonic (n + 1) 2) =
        (harmonic (n + 1) : ℝ) ^ 2 - Harmonic.genHarmonic (n + 1) 2 := by
      rw [harmonic_succ (n + 1), Rat.cast_add, Rat.cast_inv, Rat.cast_natCast,
        genHarmonic_two_succ (n + 1)]
      push_cast; field_simp [show (n : ℝ) + 2 ≠ 0 by positivity]; ring
    rw [show ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 by push_cast; ring]; linarith [hdiff, halg]

/-- **Corollary 10** (`Section 2`, `L425–426`):
$\sum_{j=0}^n \binom{2j}{j} 4^{n-j} O_j H_{n-j} =
2^{2n-1}(n+1)\left((1-H_{n+1})^2 + 1 - H_{n+1}^{(2)}\right) -
\sum_{j=1}^n C_{n-j} 4^{j-1} j \left((1-H_j)^2 + 1 - H_j^{(2)}\right)$
for all $n \in \mathbb{N}$. -/
theorem sum_centralBinom_mul_four_pow_mul_oddHarmonic_mul_harmonic (n : ℕ) :
    ∑ j ∈ range (n + 1), (Nat.centralBinom j : ℝ) * (4 : ℝ) ^ (n - j) *
        Harmonic.oddHarmonic j 1 * (harmonic (n - j) : ℝ) =
      (2 : ℝ) ^ (2 * (n : ℤ) - 1) * ((n : ℝ) + 1) *
          ((1 - (harmonic (n + 1) : ℝ)) ^ 2 + 1 - Harmonic.genHarmonic (n + 1) 2) -
        ∑ j ∈ Icc 1 n, (catalan (n - j) : ℝ) * (4 : ℝ) ^ (j - 1) * (j : ℝ) *
          ((1 - (harmonic j : ℝ)) ^ 2 + 1 - Harmonic.genHarmonic j 2) := by
  let T : ℕ → ℝ := fun m ↦
    ((m : ℝ) + 1) * ((1 - (harmonic (m + 1) : ℝ)) ^ 2 + 1 - Harmonic.genHarmonic (m + 1) 2)
  let a1 : ℕ → ℝ := fun m ↦ (Nat.centralBinom m : ℝ) * Harmonic.oddHarmonic m 1
  let b1 : ℕ → ℝ := fun m ↦ (4 : ℝ) ^ m * (harmonic m : ℝ)
  let a : ℕ → ℝ := fun m ↦ ∑ j ∈ range (m + 1), a1 j * b1 (m - j)
  let b : ℕ → ℝ := fun m ↦
    ∑ j ∈ range (m + 1), ((4 : ℝ) ^ j * T j) * (-catalanExt ((m : ℤ) - (j : ℤ) - 1))
  let f : ℝ → ℝ := fun x ↦
    (-Real.log (1 - 4 * x) / (2 * Real.sqrt (1 - 4 * x))) * (-Real.log (1 - 4 * x) / (1 - 4 * x))
  have heq := eq_of_hasSum_pow (a := a) (b := b) (f := f) (by norm_num : (0 : ℝ) < 1 / 4)
    (fun x hx ↦ hasSum_pow_cauchy_product (hasSum_centralBinom_mul_oddHarmonic_mul_pow hx)
      (hasSum_four_pow_mul_harmonic_mul_pow hx))
    (fun x hx ↦ by
      have hsq : HasSum (fun m : ℕ ↦ ((4 : ℝ) ^ m * T m) * x ^ m)
          ((-Real.log (1 - 4 * x) / (1 - 4 * x)) ^ 2) := by
        have hcp := hasSum_pow_cauchy_product (hasSum_four_pow_mul_harmonic_mul_pow hx)
          (hasSum_four_pow_mul_harmonic_mul_pow hx)
        rw [← sq] at hcp; refine hcp.congr_fun fun m ↦ congrArg (· * x ^ m) ?_
        dsimp [T]; rw [← sum_harmonic_mul_harmonic m, mul_sum]; refine sum_congr rfl fun j hj ↦ ?_
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
        rw [show (4 : ℝ) ^ m = (4 : ℝ) ^ j * (4 : ℝ) ^ (m - j) by
          rw [← pow_add, Nat.add_sub_of_le hjm]]; ring
      have hcp := hasSum_pow_cauchy_product hsq (hasSum_half_sqrt_one_sub_four_mul hx)
      have hpos : 0 < 1 - 4 * x := by linarith [abs_lt.mp hx]
      rw [show (-Real.log (1 - 4 * x) / (1 - 4 * x)) ^ 2 * (1 / 2 * Real.sqrt (1 - 4 * x)) =
          f x by
        dsimp [f]; field_simp [Real.sqrt_ne_zero'.mpr hpos, hpos.ne']
        rw [Real.sq_sqrt hpos.le]; ring] at hcp
      refine hcp.congr_fun fun m ↦ congrArg (· * x ^ m) (sum_congr rfl fun j hj ↦ ?_)
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [show ((m - j : ℕ) : ℤ) - 1 = (m : ℤ) - (j : ℤ) - 1 by omega])
    n
  have hlhs : a n = ∑ j ∈ range (n + 1), (Nat.centralBinom j : ℝ) * (4 : ℝ) ^ (n - j) *
      Harmonic.oddHarmonic j 1 * (harmonic (n - j) : ℝ) := by
    dsimp [a, a1, b1]; exact sum_congr rfl fun j _ ↦ by ring
  have hrhs : b n = (2 : ℝ) ^ (2 * (n : ℤ) - 1) * T n -
      ∑ j ∈ Icc 1 n, (catalan (n - j) : ℝ) * (4 : ℝ) ^ (j - 1) * (j : ℝ) *
        ((1 - (harmonic j : ℝ)) ^ 2 + 1 - Harmonic.genHarmonic j 2) := by
    dsimp [b]; rw [sum_range_mul_neg_catalanExt (fun j ↦ (4 : ℝ) ^ j * T j) n]
    have htail : ∑ j ∈ Icc 1 n, (4 : ℝ) ^ (j - 1) * T (j - 1) * (catalan (n - j) : ℝ) =
        ∑ j ∈ Icc 1 n, (catalan (n - j) : ℝ) * (4 : ℝ) ^ (j - 1) * (j : ℝ) *
          ((1 - (harmonic j : ℝ)) ^ 2 + 1 - Harmonic.genHarmonic j 2) :=
      sum_congr rfl fun j hj ↦ by
        have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
        dsimp [T]; rw [show j - 1 + 1 = j by omega, Nat.cast_sub hj1, Nat.cast_one]; ring
    rw [htail]; linear_combination T n * four_pow_mul_half n
  rw [hlhs, hrhs] at heq; dsimp only [T] at heq; linear_combination heq

end Papers.arxiv_2401_02470
