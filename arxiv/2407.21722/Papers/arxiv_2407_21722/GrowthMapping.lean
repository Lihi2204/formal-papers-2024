module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Abel, Ana Maria Acu, Margareta
   Heilmann, Ioan Rasa, "Commutativity and spectral properties for a general class of
   Szasz-Mirakjan-Durrmeyer operators", arXiv:2407.21722, https://arxiv.org/abs/2407.21722.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_21722.Defs

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Growth-Space Mapping, Linearity, and Continuity for $S_{n,j}$

Summability, linearity, positivity, monotonicity, polynomial preservation ($e_0$ and $e_j$ for
$j \ge 1$), equivalence with `MeasureTheory.szaszDurrmeyer` at $j = 0$, continuity on $\mathbb{R}$,
and the exponential growth-space mapping $E_A \to E_{An/(n-A)} \subseteq E_{2A}$ for the
generalized Szász–Mirakjan–Durrmeyer operators $S_{n,j}$.

## Main declarations

* `Papers.arxiv_2407_21722.summable_szaszMirakjanDurrmeyer`: convergence of the defining series
  for $f \in E_A$, $0 \le A < n$.
* `Papers.arxiv_2407_21722.szaszMirakjanDurrmeyer_zero_eq_szaszDurrmeyer`: $S_{n,0} f = S_n f$.
* `Papers.arxiv_2407_21722.szaszMirakjanDurrmeyer_add`,
  `Papers.arxiv_2407_21722.szaszMirakjanDurrmeyer_smul`,
  `Papers.arxiv_2407_21722.szaszMirakjanDurrmeyer_nonneg`,
  `Papers.arxiv_2407_21722.szaszMirakjanDurrmeyer_mono`: positive linearity on $E_A$.
* `Papers.arxiv_2407_21722.szaszMirakjanDurrmeyer_one`,
  `Papers.arxiv_2407_21722.szaszMirakjanDurrmeyer_monomial_self`: preservation of $e_0$ and
  $e_j$ ($j \ge 1$).
* `Papers.arxiv_2407_21722.continuous_szaszMirakjanDurrmeyer`: continuity of $S_{n,j} f$ on
  $\mathbb{R}$.
* `Papers.arxiv_2407_21722.szaszMirakjanDurrmeyer_mem_expGrowthSubmodule`,
  `Papers.arxiv_2407_21722.szaszMirakjanDurrmeyer_mem_expGrowthSubmodule_two_mul`: mapping
  $E_A \to E_{An/(n-A)}$ ($n > A$) and $E_A \to E_{2A}$ ($n > 2A$).

## Source correspondence

* `main.tex` Section 1 (L125–145) and Section 2 (L177–186).

## Formalization Notes

None in this module.
-/

public section

open Filter Function MeasureTheory Set Topology

namespace Papers.arxiv_2407_21722

/-- Series identity for the exponential test function: for $0 \le A < n$, $j \in \mathbb{Z}$, and
$m \in \mathbb{N}$,
$$s_{n, k_0 + m}(x) \, n \, \frac{n^{m_0 + m}}{(n - A)^{m_0 + m + 1}}
  = \left(\frac{n - A}{n}\right)^{j - 1} e^{\frac{A n}{n - A} x}
    s_{\frac{n^2}{n - A}, k_0 + m}(x).$$ -/
private lemma term_exp_eq (A n : ℝ) (j : ℤ) (hAn : A < n) (hn : 0 < n) (m : ℕ) (x : ℝ) :
    MeasureTheory.szaszBasis n ((max 0 j).toNat + m) x *
        (n * (n ^ ((max 0 (-j)).toNat + m) / (n - A) ^ (((max 0 (-j)).toNat + m) + 1))) =
      ((n - A) / n) ^ (j - 1) * Real.exp (A * n / (n - A) * x) *
        MeasureTheory.szaszBasis (n ^ 2 / (n - A)) ((max 0 j).toNat + m) x := by
  have hsub : 0 < n - A := sub_pos.mpr hAn
  have hsub0 : n - A ≠ 0 := hsub.ne'
  have hn0 : n ≠ 0 := hn.ne'
  let k₀ : ℕ := (max 0 j).toNat
  let m₀ : ℕ := (max 0 (-j)).toNat
  change MeasureTheory.szaszBasis n (k₀ + m) x *
      (n * (n ^ (m₀ + m) / (n - A) ^ (m₀ + m + 1))) =
    ((n - A) / n) ^ (j - 1) * Real.exp (A * n / (n - A) * x) *
      MeasureTheory.szaszBasis (n ^ 2 / (n - A)) (k₀ + m) x
  have hdiff : (k₀ : ℤ) - (m₀ : ℤ) = j := by dsimp [k₀, m₀]; omega
  rw [MeasureTheory.szaszBasis_apply, MeasureTheory.szaszBasis_apply]
  have hexp : Real.exp (-(n * x)) =
      Real.exp (A * n / (n - A) * x) * Real.exp (-(n ^ 2 / (n - A) * x)) := by
    rw [← Real.exp_add]
    congr 1
    field_simp [hsub0]
    ring
  have hpowN : (n ^ 2 / (n - A) * x) ^ (k₀ + m) =
      (n / (n - A)) ^ (k₀ + m) * (n * x) ^ (k₀ + m) := by
    rw [← mul_pow]
    congr 1
    field_simp [hsub0]
  have hzpow : ((n - A) / n) ^ (j - 1) * (n / (n - A)) ^ (k₀ + m) =
      n * n ^ (m₀ + m) / (n - A) ^ (m₀ + m + 1) := by
    have h1 : ((n - A) / n) ^ (j - 1) = (n / (n - A)) ^ (1 - j) := by
      rw [← inv_div n (n - A), inv_zpow, ← zpow_neg]
      congr 1
      ring
    have h2 : 1 - j + ((k₀ + m : ℕ) : ℤ) = ((m₀ + m + 1 : ℕ) : ℤ) := by
      push_cast
      omega
    rw [h1, ← zpow_natCast (n / (n - A)) (k₀ + m), ← zpow_add₀ (div_ne_zero hn0 hsub0), h2,
      zpow_natCast, div_pow, pow_succ]
    ring
  rw [hexp, hpowN]
  calc (n * x) ^ (k₀ + m) / ((k₀ + m).factorial : ℝ) *
        (Real.exp (A * n / (n - A) * x) * Real.exp (-(n ^ 2 / (n - A) * x))) *
        (n * (n ^ (m₀ + m) / (n - A) ^ (m₀ + m + 1)))
    _ = (n * n ^ (m₀ + m) / (n - A) ^ (m₀ + m + 1)) * Real.exp (A * n / (n - A) * x) *
          ((n * x) ^ (k₀ + m) / ((k₀ + m).factorial : ℝ) *
            Real.exp (-(n ^ 2 / (n - A) * x))) := by ring
    _ = (((n - A) / n) ^ (j - 1) * (n / (n - A)) ^ (k₀ + m)) *
          Real.exp (A * n / (n - A) * x) *
          ((n * x) ^ (k₀ + m) / ((k₀ + m).factorial : ℝ) *
            Real.exp (-(n ^ 2 / (n - A) * x))) := by rw [hzpow]
    _ = ((n - A) / n) ^ (j - 1) * Real.exp (A * n / (n - A) * x) *
          ((n / (n - A)) ^ (k₀ + m) * (n * x) ^ (k₀ + m) / ((k₀ + m).factorial : ℝ) *
            Real.exp (-(n ^ 2 / (n - A) * x))) := by ring

private lemma abs_integral_szaszBasis_mul_le {A n : ℝ} (hn : 0 ≤ n) (hAn : A < n) (l : ℕ)
    {f : ℝ → ℝ} (hf : f ∈ MeasureTheory.expGrowthSubmodule A) {K : ℝ}
    (hbound : ∀ t ≥ 0, |f t| ≤ K * Real.exp (A * t)) :
    |∫ t in Set.Ici (0 : ℝ), MeasureTheory.szaszBasis n l t * f t| ≤
      K * (n ^ l / (n - A) ^ (l + 1)) := by
  calc |∫ t in Set.Ici (0 : ℝ), MeasureTheory.szaszBasis n l t * f t|
    _ ≤ ∫ t in Set.Ici (0 : ℝ), |MeasureTheory.szaszBasis n l t * f t| := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun t ↦ MeasureTheory.szaszBasis n l t * f t)
    _ ≤ ∫ t in Set.Ici (0 : ℝ), K * (MeasureTheory.szaszBasis n l t * Real.exp (A * t)) := by
        refine integral_mono_ae
          (integrableOn_szaszBasis_mul_of_mem hAn l hf).abs
          ((integrableOn_szaszBasis_mul_exp_Ici hAn l).const_mul K) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
        rw [abs_mul, abs_of_nonneg (MeasureTheory.szaszBasis_nonneg hn ht l)]
        calc MeasureTheory.szaszBasis n l t * |f t|
          _ ≤ MeasureTheory.szaszBasis n l t * (K * Real.exp (A * t)) :=
              mul_le_mul_of_nonneg_left (hbound t ht) (MeasureTheory.szaszBasis_nonneg hn ht l)
          _ = K * (MeasureTheory.szaszBasis n l t * Real.exp (A * t)) := by ring
    _ = K * (n ^ l / (n - A) ^ (l + 1)) := by
        rw [integral_const_mul, integral_szaszBasis_mul_exp_Ici hAn l]

/-- Summability of the defining series of $(S_{n,j} f)(x)$ for $f \in E_A$, $0 \le A < n$, and
$x \in \mathbb{R}$ (including norm summability). -/
theorem summable_norm_szaszMirakjanDurrmeyer {A n : ℝ} (hA : 0 ≤ A) (hAn : A < n) (j : ℤ)
    {f : ℝ → ℝ} (hf : f ∈ MeasureTheory.expGrowthSubmodule A) (x : ℝ) :
    Summable (fun m : ℕ ↦ ‖MeasureTheory.szaszBasis n ((max 0 j).toNat + m) x *
      (n * ∫ t in Set.Ici (0 : ℝ),
        MeasureTheory.szaszBasis n ((max 0 (-j)).toNat + m) t * f t)‖) := by
  have hn : 0 < n := hA.trans_lt hAn
  have hsub : 0 < n - A := sub_pos.mpr hAn
  rcases (MeasureTheory.mem_expGrowthSubmodule_iff.mp hf).exists_bound with ⟨K, _, hbound⟩
  let N : ℝ := n ^ 2 / (n - A)
  let C : ℝ := K * Real.exp (n * (|x| - x)) *
    ((n - A) / n) ^ (j - 1) * Real.exp (A * n / (n - A) * |x|)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    (((MeasureTheory.summable_szaszBasis N |x|).comp_injective
      (fun a b (hab : (max 0 j).toNat + a = (max 0 j).toNat + b) ↦ by omega)).mul_left C)
  have hint_bound : |∫ t in Set.Ici (0 : ℝ),
      MeasureTheory.szaszBasis n ((max 0 (-j)).toNat + m) t * f t| ≤
      K * (n ^ ((max 0 (-j)).toNat + m) / (n - A) ^ (((max 0 (-j)).toNat + m) + 1)) :=
    abs_integral_szaszBasis_mul_le hn.le hAn _ hf hbound
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hn,
    MeasureTheory.abs_szaszBasis_of_nonneg hn.le]
  calc Real.exp (n * (|x| - x)) * MeasureTheory.szaszBasis n ((max 0 j).toNat + m) |x| *
        (n * |∫ t in Set.Ici (0 : ℝ),
          MeasureTheory.szaszBasis n ((max 0 (-j)).toNat + m) t * f t|)
    _ ≤ Real.exp (n * (|x| - x)) * MeasureTheory.szaszBasis n ((max 0 j).toNat + m) |x| *
          (n * (K * (n ^ ((max 0 (-j)).toNat + m) /
            (n - A) ^ (((max 0 (-j)).toNat + m) + 1)))) := by
        gcongr
        exact mul_nonneg (Real.exp_pos _).le
          (MeasureTheory.szaszBasis_nonneg hn.le (abs_nonneg _) _)
    _ = K * Real.exp (n * (|x| - x)) *
          (MeasureTheory.szaszBasis n ((max 0 j).toNat + m) |x| *
            (n * (n ^ ((max 0 (-j)).toNat + m) /
              (n - A) ^ (((max 0 (-j)).toNat + m) + 1)))) := by ring
    _ = C * MeasureTheory.szaszBasis N ((max 0 j).toNat + m) |x| := by
        rw [term_exp_eq A n j hAn hn m |x|]
        dsimp [C, N]
        ring

/-- Summability of the series defining $(S_{n,j} f)(x)$ for $f \in E_A$ and $0 \le A < n$. -/
theorem summable_szaszMirakjanDurrmeyer {A n : ℝ} (hA : 0 ≤ A) (hAn : A < n) (j : ℤ)
    {f : ℝ → ℝ} (hf : f ∈ MeasureTheory.expGrowthSubmodule A) (x : ℝ) :
    Summable (fun m : ℕ ↦ MeasureTheory.szaszBasis n ((max 0 j).toNat + m) x *
      (n * ∫ t in Set.Ici (0 : ℝ),
        MeasureTheory.szaszBasis n ((max 0 (-j)).toNat + m) t * f t)) :=
  (summable_norm_szaszMirakjanDurrmeyer hA hAn j hf x).of_norm

/-- Equivalence with `MeasureTheory.szaszDurrmeyer` when $j = 0$: for $f \in E_A$ and
$0 \le A < n$, $S_{n,0} f = S_n f$. -/
theorem szaszMirakjanDurrmeyer_zero_eq_szaszDurrmeyer {A n : ℝ} (hA : 0 ≤ A) (hAn : A < n)
    {f : ℝ → ℝ} (hf : f ∈ MeasureTheory.expGrowthSubmodule A) (x : ℝ) :
    szaszMirakjanDurrmeyer n 0 f x = MeasureTheory.szaszDurrmeyer n f x := by
  have hn : 0 < n := hA.trans_lt hAn
  rw [szaszMirakjanDurrmeyer_of_nonpos le_rfl, MeasureTheory.szaszDurrmeyer_apply]
  simp only [neg_zero, Int.toNat_zero, add_zero]
  let μ := volume.restrict (Set.Ici (0 : ℝ))
  let F : ℕ → ℝ → ℝ := fun k t ↦
    n * (MeasureTheory.szaszBasis n k x * (MeasureTheory.szaszBasis n k t * f t))
  have hF_int (k : ℕ) : Integrable (F k) μ := by
    have heq : F k = fun t ↦ (n * MeasureTheory.szaszBasis n k x) *
        (MeasureTheory.szaszBasis n k t * f t) := by ext t; dsimp [F]; ring
    rw [heq]
    exact (integrableOn_szaszBasis_mul_of_mem hAn k hf).const_mul _
  have hF_sum : Summable fun k : ℕ ↦ ∫ t, ‖F k t‖ ∂μ := by
    rcases (MeasureTheory.mem_expGrowthSubmodule_iff.mp hf).exists_bound with ⟨K, _, hbound⟩
    let N : ℝ := n ^ 2 / (n - A)
    let C : ℝ := K * Real.exp (n * (|x| - x)) * ((n - A) / n) ^ (-1 : ℤ) *
      Real.exp (A * n / (n - A) * |x|)
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) ((MeasureTheory.summable_szaszBasis N |x|).mul_left C)
    have heq_norm : ∫ t, ‖F k t‖ ∂μ =
        |MeasureTheory.szaszBasis n k x| * (n * ∫ t in Set.Ici (0 : ℝ),
          MeasureTheory.szaszBasis n k t * |f t|) := by
      have h1 : ∀ t ∈ Set.Ici (0 : ℝ), ‖F k t‖ =
          (n * |MeasureTheory.szaszBasis n k x|) * (MeasureTheory.szaszBasis n k t * |f t|) := by
        intro t ht
        rw [Real.norm_eq_abs]
        dsimp [F]
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos hn,
          abs_of_nonneg (MeasureTheory.szaszBasis_nonneg hn.le ht k)]
        ring
      rw [setIntegral_congr_fun measurableSet_Ici h1, integral_const_mul]
      ring
    rw [heq_norm, MeasureTheory.abs_szaszBasis_of_nonneg hn.le]
    have hint : ∫ t in Set.Ici (0 : ℝ), MeasureTheory.szaszBasis n k t * |f t| ≤
        K * (n ^ k / (n - A) ^ (k + 1)) := by
      calc ∫ t in Set.Ici (0 : ℝ), MeasureTheory.szaszBasis n k t * |f t|
        _ ≤ ∫ t in Set.Ici (0 : ℝ),
              K * (MeasureTheory.szaszBasis n k t * Real.exp (A * t)) := by
            refine integral_mono_ae
              (MeasureTheory.Integrable.congr (integrableOn_szaszBasis_mul_of_mem hAn k hf).abs
                (ae_restrict_of_forall_mem measurableSet_Ici fun t ht ↦ by
                  dsimp only
                  rw [abs_mul, abs_of_nonneg (MeasureTheory.szaszBasis_nonneg hn.le ht k)]))
              ((integrableOn_szaszBasis_mul_exp_Ici hAn k).const_mul K) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
            rw [mul_left_comm]
            exact mul_le_mul_of_nonneg_left (hbound t ht)
              (MeasureTheory.szaszBasis_nonneg hn.le ht k)
        _ = K * (n ^ k / (n - A) ^ (k + 1)) := by
            rw [integral_const_mul, integral_szaszBasis_mul_exp_Ici hAn k]
    calc Real.exp (n * (|x| - x)) * MeasureTheory.szaszBasis n k |x| *
          (n * ∫ t in Set.Ici (0 : ℝ), MeasureTheory.szaszBasis n k t * |f t|)
      _ ≤ Real.exp (n * (|x| - x)) * MeasureTheory.szaszBasis n k |x| *
            (n * (K * (n ^ k / (n - A) ^ (k + 1)))) := by
          gcongr
          exact mul_nonneg (Real.exp_pos _).le
            (MeasureTheory.szaszBasis_nonneg hn.le (abs_nonneg _) k)
      _ = K * Real.exp (n * (|x| - x)) *
            (MeasureTheory.szaszBasis n k |x| * (n * (n ^ k / (n - A) ^ (k + 1)))) := by ring
      _ = C * MeasureTheory.szaszBasis N k |x| := by
          have hterm := term_exp_eq A n 0 hAn hn k |x|
          simp only [max_self, neg_zero, Int.toNat_zero, zero_add, zero_sub] at hterm
          rw [hterm]
          dsimp [C, N]
          ring
  have hterm (k : ℕ) :
      MeasureTheory.szaszBasis n k x * (n * ∫ t in Set.Ici (0 : ℝ),
        MeasureTheory.szaszBasis n k t * f t) = ∫ t, F k t ∂μ := by
    dsimp [F, μ]
    rw [← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ici fun t _ ↦ ?_
    ring
  simp_rw [hterm]
  rw [integral_tsum_of_summable_integral_norm hF_int hF_sum]
  dsimp [μ]
  refine setIntegral_congr_fun measurableSet_Ici fun t _ ↦ ?_
  have hker : ∀ k : ℕ, F k t =
      (n * f t) * (MeasureTheory.szaszBasis n k x * MeasureTheory.szaszBasis n k t) := by
    intro k; dsimp [F]; ring
  simp_rw [hker, tsum_mul_left, MeasureTheory.szaszDurrmeyerKernel_apply]
  ring

/-- Additivity of $S_{n,j}$ on $E_A$ for $0 \le A < n$. -/
theorem szaszMirakjanDurrmeyer_add {A n : ℝ} (hA : 0 ≤ A) (hAn : A < n) (j : ℤ)
    {f g : ℝ → ℝ} (hf : f ∈ MeasureTheory.expGrowthSubmodule A)
    (hg : g ∈ MeasureTheory.expGrowthSubmodule A) (x : ℝ) :
    szaszMirakjanDurrmeyer n j (f + g) x =
      szaszMirakjanDurrmeyer n j f x + szaszMirakjanDurrmeyer n j g x := by
  have hs1 := summable_szaszMirakjanDurrmeyer hA hAn j hf x
  have hs2 := summable_szaszMirakjanDurrmeyer hA hAn j hg x
  simp only [szaszMirakjanDurrmeyer_apply, Pi.add_apply]
  have hterm : ∀ m : ℕ, MeasureTheory.szaszBasis n ((max 0 j).toNat + m) x *
      (n * ∫ t in Set.Ici (0 : ℝ),
        MeasureTheory.szaszBasis n ((max 0 (-j)).toNat + m) t * (f t + g t)) =
      MeasureTheory.szaszBasis n ((max 0 j).toNat + m) x *
        (n * ∫ t in Set.Ici (0 : ℝ),
          MeasureTheory.szaszBasis n ((max 0 (-j)).toNat + m) t * f t) +
      MeasureTheory.szaszBasis n ((max 0 j).toNat + m) x *
        (n * ∫ t in Set.Ici (0 : ℝ),
          MeasureTheory.szaszBasis n ((max 0 (-j)).toNat + m) t * g t) := fun m ↦ by
    have hi1 := integrableOn_szaszBasis_mul_of_mem hAn ((max 0 (-j)).toNat + m) hf
    have hi2 := integrableOn_szaszBasis_mul_of_mem hAn ((max 0 (-j)).toNat + m) hg
    have hmul : ∀ t, MeasureTheory.szaszBasis n ((max 0 (-j)).toNat + m) t * (f t + g t) =
        MeasureTheory.szaszBasis n ((max 0 (-j)).toNat + m) t * f t +
          MeasureTheory.szaszBasis n ((max 0 (-j)).toNat + m) t * g t := fun t ↦ by ring
    simp_rw [hmul]
    rw [integral_add hi1 hi2]
    ring
  simp_rw [hterm, hs1.tsum_add hs2]
  ring

/-- Homogeneity of $S_{n,j}$ under scalar multiplication. -/
theorem szaszMirakjanDurrmeyer_smul (n : ℝ) (j : ℤ) (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    szaszMirakjanDurrmeyer n j (c • f) x = c * szaszMirakjanDurrmeyer n j f x := by
  simp only [szaszMirakjanDurrmeyer_apply, Pi.smul_apply, smul_eq_mul]
  have hterm : ∀ m : ℕ, MeasureTheory.szaszBasis n ((max 0 j).toNat + m) x *
      (n * ∫ t in Set.Ici (0 : ℝ),
        MeasureTheory.szaszBasis n ((max 0 (-j)).toNat + m) t * (c * f t)) =
      c * (MeasureTheory.szaszBasis n ((max 0 j).toNat + m) x *
        (n * ∫ t in Set.Ici (0 : ℝ),
          MeasureTheory.szaszBasis n ((max 0 (-j)).toNat + m) t * f t)) := fun m ↦ by
    have heq : (fun t ↦ MeasureTheory.szaszBasis n ((max 0 (-j)).toNat + m) t * (c * f t)) =
        fun t ↦ c * (MeasureTheory.szaszBasis n ((max 0 (-j)).toNat + m) t * f t) := by
      ext t; ring
    rw [heq, integral_const_mul]
    ring
  simp_rw [hterm, tsum_mul_left]
  ring

/-- Subtraction linearity of $S_{n,j}$ on $E_A$ for $0 \le A < n$. -/
theorem szaszMirakjanDurrmeyer_sub {A n : ℝ} (hA : 0 ≤ A) (hAn : A < n) (j : ℤ)
    {f g : ℝ → ℝ} (hf : f ∈ MeasureTheory.expGrowthSubmodule A)
    (hg : g ∈ MeasureTheory.expGrowthSubmodule A) (x : ℝ) :
    szaszMirakjanDurrmeyer n j (f - g) x =
      szaszMirakjanDurrmeyer n j f x - szaszMirakjanDurrmeyer n j g x := by
  have hsplit : f - g = f + (-1 : ℝ) • g := by ext t; simp; ring
  rw [hsplit, szaszMirakjanDurrmeyer_add hA hAn j hf
    ((MeasureTheory.expGrowthSubmodule A).smul_mem (-1) hg), szaszMirakjanDurrmeyer_smul]
  ring

/-- Finite sum linearity of $S_{n,j}$ on $E_A$ for $0 \le A < n$. -/
theorem szaszMirakjanDurrmeyer_sum {ι : Type*} (s : Finset ι) {A n : ℝ} (hA : 0 ≤ A) (hAn : A < n)
    (j : ℤ) {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, f i ∈ MeasureTheory.expGrowthSubmodule A) (x : ℝ) :
    szaszMirakjanDurrmeyer n j (∑ i ∈ s, f i) x =
      ∑ i ∈ s, szaszMirakjanDurrmeyer n j (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [szaszMirakjanDurrmeyer_apply]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha_mem : f a ∈ MeasureTheory.expGrowthSubmodule A := hf a (Finset.mem_insert_self a s)
    have hs_mem : (∑ i ∈ s, f i) ∈ MeasureTheory.expGrowthSubmodule A :=
      (MeasureTheory.expGrowthSubmodule A).sum_mem fun i hi ↦
        hf i (Finset.mem_insert_of_mem hi)
    rw [szaszMirakjanDurrmeyer_add hA hAn j ha_mem hs_mem x,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Positivity of $S_{n,j}$ on $[0, \infty)$ for $0 < n$ and $x \ge 0$. -/
theorem szaszMirakjanDurrmeyer_nonneg {n x : ℝ} (hn : 0 < n) (hx : 0 ≤ x) (j : ℤ)
    {f : ℝ → ℝ} (hf : ∀ t ≥ 0, 0 ≤ f t) :
    0 ≤ szaszMirakjanDurrmeyer n j f x := by
  rw [szaszMirakjanDurrmeyer_apply]
  refine add_nonneg ?_ ?_
  · refine mul_nonneg (hf 0 le_rfl) (Finset.sum_nonneg fun k _ ↦ ?_)
    exact MeasureTheory.szaszBasis_nonneg hn.le hx k
  · refine tsum_nonneg fun m ↦ mul_nonneg (MeasureTheory.szaszBasis_nonneg hn.le hx _) ?_
    refine mul_nonneg hn.le (integral_nonneg_of_ae ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    exact mul_nonneg (MeasureTheory.szaszBasis_nonneg hn.le ht _) (hf t ht)

/-- Monotonicity of $S_{n,j}$ on $E_A$ for $0 \le A < n$ and $x \ge 0$. -/
theorem szaszMirakjanDurrmeyer_mono {A n x : ℝ} (hA : 0 ≤ A) (hAn : A < n) (hx : 0 ≤ x) (j : ℤ)
    {f g : ℝ → ℝ} (hf : f ∈ MeasureTheory.expGrowthSubmodule A)
    (hg : g ∈ MeasureTheory.expGrowthSubmodule A) (hfg : ∀ t ≥ 0, f t ≤ g t) :
    szaszMirakjanDurrmeyer n j f x ≤ szaszMirakjanDurrmeyer n j g x := by
  have hn : 0 < n := hA.trans_lt hAn
  have hnn : 0 ≤ szaszMirakjanDurrmeyer n j (g - f) x :=
    szaszMirakjanDurrmeyer_nonneg hn hx j fun t ht ↦ sub_nonneg.mpr (hfg t ht)
  rw [szaszMirakjanDurrmeyer_sub hA hAn j hg hf] at hnn
  linarith

/-- Preservation of the constant function $e_0 = 1$: $(S_{n,j} e_0)(x) = 1$ for $0 < n$ and all
$j \in \mathbb{Z}, x \in \mathbb{R}$ (Section 1). -/
@[simp]
theorem szaszMirakjanDurrmeyer_one {n : ℝ} (hn : 0 < n) (j : ℤ) (x : ℝ) :
    szaszMirakjanDurrmeyer n j (fun _ ↦ 1) x = 1 := by
  rw [szaszMirakjanDurrmeyer_apply]
  have hint (m : ℕ) :
      n * ∫ t in Set.Ici (0 : ℝ), MeasureTheory.szaszBasis n ((max 0 (-j)).toNat + m) t * 1 =
        1 := by
    simp_rw [mul_one]
    rw [MeasureTheory.integral_szaszBasis_Ici hn _, mul_one_div_cancel hn.ne']
  simp_rw [hint, mul_one, one_mul]
  by_cases hj : 0 ≤ j
  · have hmax : (max 0 j).toNat = j.toNat := by omega
    rw [hmax]
    have hsplit := (MeasureTheory.summable_szaszBasis n x).sum_add_tsum_nat_add j.toNat
    simp_rw [add_comm _ j.toNat] at hsplit
    rw [hsplit, MeasureTheory.tsum_szaszBasis]
  · have hjneg : j < 0 := not_le.mp hj
    have h1 : j.toNat = 0 := Int.toNat_of_nonpos hjneg.le
    have h2 : (max 0 j).toNat = 0 := by omega
    rw [h1, h2]
    simp [MeasureTheory.tsum_szaszBasis]

/-- Preservation of the monomial $e_j$ for $j \ge 1$ (Section 1):
$(S_{n,j} e_j)(x) = x^j$ for $0 < n$ and $x \in \mathbb{R}$. -/
theorem szaszMirakjanDurrmeyer_monomial_self {n : ℝ} (hn : 0 < n) {j : ℤ} (hj : 1 ≤ j) (x : ℝ) :
    szaszMirakjanDurrmeyer n j (fun t ↦ t ^ j.toNat) x = x ^ j.toNat := by
  rw [szaszMirakjanDurrmeyer_of_nonneg (by omega)]
  have hjne : j.toNat ≠ 0 := by omega
  rw [zero_pow hjne, zero_mul, zero_add]
  have hterm (m : ℕ) :
      MeasureTheory.szaszBasis n (j.toNat + m) x *
          (n * ∫ t in Set.Ici (0 : ℝ), MeasureTheory.szaszBasis n m t * t ^ j.toNat) =
        x ^ j.toNat * MeasureTheory.szaszBasis n m x := by
    rw [integral_szaszBasis_mul_pow_Ici hn m j.toNat, MeasureTheory.szaszBasis_apply,
      MeasureTheory.szaszBasis_apply, mul_pow, mul_pow]
    have hjz : n ^ (-((j.toNat : ℤ) + 1)) = (n ^ (j.toNat + 1))⁻¹ := by
      rw [zpow_neg]
      norm_cast
    rw [hjz, add_comm j.toNat m, pow_add, pow_add, pow_succ]
    have hn0 : n ≠ 0 := hn.ne'
    have hfac1 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hfac2 : ((m + j.toNat).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (m + j.toNat).factorial_ne_zero
    field_simp [hn0, hfac1, hfac2]
  simp_rw [hterm, tsum_mul_left, MeasureTheory.tsum_szaszBasis, mul_one]

/-- Exponential growth bound for $S_{n,j} f$ (compare `[Snj2, Remark 3]`): for $f \in E_A$ with
$|f(t)| \le K e^{At}$ on $[0, \infty)$, $0 \le A < n$, and $x \ge 0$,
$|(S_{n,j} f)(x)| \le K \left(1 + \left(\frac{n-A}{n}\right)^{j-1}
e^{\frac{An}{n-A} x}\right)$. -/
theorem abs_szaszMirakjanDurrmeyer_le {A n : ℝ} (hA : 0 ≤ A) (hAn : A < n) (j : ℤ)
    {f : ℝ → ℝ} (hf : f ∈ MeasureTheory.expGrowthSubmodule A)
    {K : ℝ} (hK : 0 < K) (hbound : ∀ t ≥ 0, |f t| ≤ K * Real.exp (A * t))
    {x : ℝ} (hx : 0 ≤ x) :
    |szaszMirakjanDurrmeyer n j f x| ≤
      K * (1 + ((n - A) / n) ^ (j - 1) * Real.exp (A * n / (n - A) * x)) := by
  have hn : 0 < n := hA.trans_lt hAn
  have hsub : 0 < n - A := sub_pos.mpr hAn
  let N : ℝ := n ^ 2 / (n - A)
  have hN : 0 < N := by positivity
  have h1 : |f 0 * (∑ k ∈ Finset.range j.toNat, MeasureTheory.szaszBasis n k x)| ≤ K := by
    rw [abs_mul, abs_of_nonneg (Finset.sum_nonneg fun k _ ↦
      MeasureTheory.szaszBasis_nonneg hn.le hx k)]
    have hsum_le : (∑ k ∈ Finset.range j.toNat, MeasureTheory.szaszBasis n k x) ≤ 1 := by
      have htot := (MeasureTheory.hasSum_szaszBasis n x).tsum_eq
      rw [← htot]
      exact Summable.sum_le_tsum (Finset.range j.toNat)
        (fun k _ ↦ MeasureTheory.szaszBasis_nonneg hn.le hx k)
        (MeasureTheory.summable_szaszBasis n x)
    have hf0 : |f 0| ≤ K := by simpa using hbound 0 le_rfl
    calc |f 0| * ∑ k ∈ Finset.range j.toNat, MeasureTheory.szaszBasis n k x
      _ ≤ K * 1 := mul_le_mul hf0 hsum_le (Finset.sum_nonneg fun _ _ ↦
          MeasureTheory.szaszBasis_nonneg hn.le hx _) hK.le
      _ = K := mul_one K
  have hsum_abs : |∑' m : ℕ, MeasureTheory.szaszBasis n ((max 0 j).toNat + m) x *
        (n * ∫ t in Set.Ici (0 : ℝ),
          MeasureTheory.szaszBasis n ((max 0 (-j)).toNat + m) t * f t)| ≤
      K * (((n - A) / n) ^ (j - 1) * Real.exp (A * n / (n - A) * x)) := by
    let C : ℝ := K * ((n - A) / n) ^ (j - 1) * Real.exp (A * n / (n - A) * x)
    have hmaj : Summable fun m : ℕ ↦ C * MeasureTheory.szaszBasis N ((max 0 j).toNat + m) x :=
      ((MeasureTheory.summable_szaszBasis N x).comp_injective
        (fun a b (hab : (max 0 j).toNat + a = (max 0 j).toNat + b) ↦ by omega)).mul_left C
    have hterm_le (m : ℕ) : ‖MeasureTheory.szaszBasis n ((max 0 j).toNat + m) x *
        (n * ∫ t in Set.Ici (0 : ℝ),
          MeasureTheory.szaszBasis n ((max 0 (-j)).toNat + m) t * f t)‖ ≤
        C * MeasureTheory.szaszBasis N ((max 0 j).toNat + m) x := by
      have hint_bound : |∫ t in Set.Ici (0 : ℝ),
          MeasureTheory.szaszBasis n ((max 0 (-j)).toNat + m) t * f t| ≤
          K * (n ^ ((max 0 (-j)).toNat + m) /
            (n - A) ^ (((max 0 (-j)).toNat + m) + 1)) :=
        abs_integral_szaszBasis_mul_le hn.le hAn _ hf hbound
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hn,
        abs_of_nonneg (MeasureTheory.szaszBasis_nonneg hn.le hx _)]
      calc MeasureTheory.szaszBasis n ((max 0 j).toNat + m) x *
            (n * |∫ t in Set.Ici (0 : ℝ),
              MeasureTheory.szaszBasis n ((max 0 (-j)).toNat + m) t * f t|)
        _ ≤ MeasureTheory.szaszBasis n ((max 0 j).toNat + m) x *
              (n * (K * (n ^ ((max 0 (-j)).toNat + m) /
                (n - A) ^ (((max 0 (-j)).toNat + m) + 1)))) := by
            gcongr
            exact MeasureTheory.szaszBasis_nonneg hn.le hx _
        _ = K * (MeasureTheory.szaszBasis n ((max 0 j).toNat + m) x *
              (n * (n ^ ((max 0 (-j)).toNat + m) /
                (n - A) ^ (((max 0 (-j)).toNat + m) + 1)))) := by ring
        _ = C * MeasureTheory.szaszBasis N ((max 0 j).toNat + m) x := by
            rw [term_exp_eq A n j hAn hn m x]
            dsimp [C, N]
            ring
    have htsum_N : (∑' m : ℕ, MeasureTheory.szaszBasis N ((max 0 j).toNat + m) x) ≤ 1 := by
      have hsplit := (MeasureTheory.summable_szaszBasis N x).sum_add_tsum_nat_add (max 0 j).toNat
      simp_rw [add_comm _ (max 0 j).toNat] at hsplit
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (max 0 j).toNat, MeasureTheory.szaszBasis N k x :=
        Finset.sum_nonneg fun k _ ↦ MeasureTheory.szaszBasis_nonneg hN.le hx k
      rw [MeasureTheory.tsum_szaszBasis] at hsplit
      linarith
    calc |∑' m : ℕ, MeasureTheory.szaszBasis n ((max 0 j).toNat + m) x *
          (n * ∫ t in Set.Ici (0 : ℝ),
            MeasureTheory.szaszBasis n ((max 0 (-j)).toNat + m) t * f t)|
      _ ≤ ∑' m : ℕ, ‖MeasureTheory.szaszBasis n ((max 0 j).toNat + m) x *
            (n * ∫ t in Set.Ici (0 : ℝ),
              MeasureTheory.szaszBasis n ((max 0 (-j)).toNat + m) t * f t)‖ :=
          norm_tsum_le_tsum_norm (summable_norm_szaszMirakjanDurrmeyer hA hAn j hf x)
      _ ≤ ∑' m : ℕ, C * MeasureTheory.szaszBasis N ((max 0 j).toNat + m) x :=
          (summable_norm_szaszMirakjanDurrmeyer hA hAn j hf x).tsum_le_tsum hterm_le hmaj
      _ = C * ∑' m : ℕ, MeasureTheory.szaszBasis N ((max 0 j).toNat + m) x := tsum_mul_left
      _ ≤ C * 1 := by
          have hCnn : 0 ≤ C := by dsimp [C]; positivity
          gcongr
      _ = K * (((n - A) / n) ^ (j - 1) * Real.exp (A * n / (n - A) * x)) := by
          dsimp [C]; ring
  rw [szaszMirakjanDurrmeyer_apply]
  calc |f 0 * (∑ k ∈ Finset.range j.toNat, MeasureTheory.szaszBasis n k x) +
        ∑' m : ℕ, MeasureTheory.szaszBasis n ((max 0 j).toNat + m) x *
          (n * ∫ t in Set.Ici (0 : ℝ),
            MeasureTheory.szaszBasis n ((max 0 (-j)).toNat + m) t * f t)|
    _ ≤ |f 0 * (∑ k ∈ Finset.range j.toNat, MeasureTheory.szaszBasis n k x)| +
          |∑' m : ℕ, MeasureTheory.szaszBasis n ((max 0 j).toNat + m) x *
            (n * ∫ t in Set.Ici (0 : ℝ),
              MeasureTheory.szaszBasis n ((max 0 (-j)).toNat + m) t * f t)| := abs_add_le _ _
    _ ≤ K + K * (((n - A) / n) ^ (j - 1) * Real.exp (A * n / (n - A) * x)) :=
        add_le_add h1 hsum_abs
    _ = K * (1 + ((n - A) / n) ^ (j - 1) * Real.exp (A * n / (n - A) * x)) := by ring

/-- Continuity of $S_{n,j} f$ on all of $\mathbb{R}$ for $f \in E_A$ and $0 \le A < n$. -/
@[fun_prop]
theorem continuous_szaszMirakjanDurrmeyer {A n : ℝ} (hA : 0 ≤ A) (hAn : A < n) (j : ℤ)
    {f : ℝ → ℝ} (hf : f ∈ MeasureTheory.expGrowthSubmodule A) :
    Continuous (szaszMirakjanDurrmeyer n j f) := by
  have hn : 0 < n := hA.trans_lt hAn
  have hsub : 0 < n - A := sub_pos.mpr hAn
  rcases (MeasureTheory.mem_expGrowthSubmodule_iff.mp hf).exists_bound with ⟨K, _, hbound⟩
  let N : ℝ := n ^ 2 / (n - A)
  rw [szaszMirakjanDurrmeyer_def]
  refine Continuous.add (by fun_prop) (continuous_iff_continuousAt.mpr fun x₀ ↦ ?_)
  let R : ℝ := |x₀| + 1
  let S : Set ℝ := Metric.closedBall 0 R
  have hR : 0 ≤ R := by positivity
  have hmem : S ∈ 𝓝 x₀ := Metric.closedBall_mem_nhds_of_mem (by simp [R])
  let C : ℝ := K * Real.exp (2 * n * R) *
    ((n - A) / n) ^ (j - 1) * Real.exp (A * n / (n - A) * R)
  have hS : Continuous fun q : S ↦ ∑' m : ℕ, MeasureTheory.szaszBasis n ((max 0 j).toNat + m) q.1 *
      (n * ∫ t in Set.Ici (0 : ℝ),
        MeasureTheory.szaszBasis n ((max 0 (-j)).toNat + m) t * f t) := by
    refine continuous_tsum
      (fun m ↦ ((MeasureTheory.continuous_szaszBasis n _).comp continuous_subtype_val).mul
        continuous_const)
      (((MeasureTheory.summable_szaszBasis N R).comp_injective
        (fun a b (hab : (max 0 j).toNat + a = (max 0 j).toNat + b) ↦ by omega)).mul_left C)
      fun m q ↦ ?_
    have hqR : |q.1| ≤ R := by
      simpa only [S, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using q.2
    have hbx : |MeasureTheory.szaszBasis n ((max 0 j).toNat + m) q.1| ≤
        Real.exp (2 * n * R) * MeasureTheory.szaszBasis n ((max 0 j).toNat + m) R := by
      rw [MeasureTheory.abs_szaszBasis_of_nonneg hn.le]
      have hexp_q : Real.exp (n * (|q.1| - q.1)) * Real.exp (-(n * |q.1|)) ≤
          Real.exp (2 * n * R) * Real.exp (-(n * R)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hneg : -R ≤ q.1 := (abs_le.mp hqR).1
        nlinarith
      rw [MeasureTheory.szaszBasis_apply, MeasureTheory.szaszBasis_apply]
      calc Real.exp (n * (|q.1| - q.1)) *
            ((n * |q.1|) ^ ((max 0 j).toNat + m) / (((max 0 j).toNat + m).factorial : ℝ) *
              Real.exp (-(n * |q.1|)))
        _ = (n * |q.1|) ^ ((max 0 j).toNat + m) / (((max 0 j).toNat + m).factorial : ℝ) *
              (Real.exp (n * (|q.1| - q.1)) * Real.exp (-(n * |q.1|))) := by ring
        _ ≤ (n * R) ^ ((max 0 j).toNat + m) / (((max 0 j).toNat + m).factorial : ℝ) *
              (Real.exp (2 * n * R) * Real.exp (-(n * R))) := by
            gcongr
        _ = Real.exp (2 * n * R) * ((n * R) ^ ((max 0 j).toNat + m) /
              (((max 0 j).toNat + m).factorial : ℝ) * Real.exp (-(n * R))) := by ring
    have hint_bound : |∫ t in Set.Ici (0 : ℝ),
        MeasureTheory.szaszBasis n ((max 0 (-j)).toNat + m) t * f t| ≤
        K * (n ^ ((max 0 (-j)).toNat + m) /
          (n - A) ^ (((max 0 (-j)).toNat + m) + 1)) :=
      abs_integral_szaszBasis_mul_le hn.le hAn _ hf hbound
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hn]
    calc |MeasureTheory.szaszBasis n ((max 0 j).toNat + m) q.1| *
          (n * |∫ t in Set.Ici (0 : ℝ),
            MeasureTheory.szaszBasis n ((max 0 (-j)).toNat + m) t * f t|)
      _ ≤ (Real.exp (2 * n * R) * MeasureTheory.szaszBasis n ((max 0 j).toNat + m) R) *
            (n * (K * (n ^ ((max 0 (-j)).toNat + m) /
              (n - A) ^ (((max 0 (-j)).toNat + m) + 1)))) := by
          gcongr
          exact mul_nonneg (Real.exp_pos _).le (MeasureTheory.szaszBasis_nonneg hn.le hR _)
      _ = K * Real.exp (2 * n * R) *
            (MeasureTheory.szaszBasis n ((max 0 j).toNat + m) R *
              (n * (n ^ ((max 0 (-j)).toNat + m) /
                (n - A) ^ (((max 0 (-j)).toNat + m) + 1)))) := by ring
      _ = C * MeasureTheory.szaszBasis N ((max 0 j).toNat + m) R := by
          rw [term_exp_eq A n j hAn hn m R]
          dsimp [C, N]
          ring
  exact (continuousOn_iff_continuous_domRestrict.mpr hS).continuousAt hmem

/-- Growth-space mapping property for $S_{n,j}$ (`[Snj2, Lemma 2]`): if $0 \le A < n$ and
$f \in E_A$, then $S_{n,j} f \in E_{A n / (n - A)}$. -/
theorem szaszMirakjanDurrmeyer_mem_expGrowthSubmodule {A n : ℝ} (hA : 0 ≤ A) (hAn : A < n)
    (j : ℤ) {f : ℝ → ℝ} (hf : f ∈ MeasureTheory.expGrowthSubmodule A) :
    szaszMirakjanDurrmeyer n j f ∈ MeasureTheory.expGrowthSubmodule (A * n / (n - A)) := by
  have hn : 0 < n := hA.trans_lt hAn
  have hsub : 0 < n - A := sub_pos.mpr hAn
  have hloc : LocallyIntegrableOn (szaszMirakjanDurrmeyer n j f) (Set.Ici (0 : ℝ)) volume :=
    (continuous_szaszMirakjanDurrmeyer hA hAn j hf).continuousOn.locallyIntegrableOn
      measurableSet_Ici
  rcases (MeasureTheory.mem_expGrowthSubmodule_iff.mp hf).exists_bound with ⟨K, hK, hbound⟩
  let K' : ℝ := K * (1 + ((n - A) / n) ^ (j - 1))
  refine MeasureTheory.mem_expGrowthSubmodule_iff.mpr
    ((MeasureTheory.hasExpGrowthOnIci_iff (A * n / (n - A))
      (szaszMirakjanDurrmeyer n j f)).mpr ⟨hloc, K', by positivity, fun x hx ↦ ?_⟩)
  have hle := abs_szaszMirakjanDurrmeyer_le hA hAn j hf hK hbound hx
  have hexp_ge : 1 ≤ Real.exp (A * n / (n - A) * x) :=
    Real.one_le_exp (mul_nonneg (div_nonneg (mul_nonneg hA hn.le) hsub.le) hx)
  calc |szaszMirakjanDurrmeyer n j f x|
    _ ≤ K * (1 + ((n - A) / n) ^ (j - 1) * Real.exp (A * n / (n - A) * x)) := hle
    _ ≤ K * (Real.exp (A * n / (n - A) * x) +
          ((n - A) / n) ^ (j - 1) * Real.exp (A * n / (n - A) * x)) := by
        gcongr
    _ = K' * Real.exp (A * n / (n - A) * x) := by
        dsimp [K']
        ring

/-- Growth-space mapping into $E_{2A}$ (Section 1): if $0 \le A$, $2 A < n$, and $f \in E_A$, then
$S_{n,j} f \in E_{2A}$. -/
theorem szaszMirakjanDurrmeyer_mem_expGrowthSubmodule_two_mul {A n : ℝ} (hA : 0 ≤ A)
    (h2An : 2 * A < n) (j : ℤ) {f : ℝ → ℝ} (hf : f ∈ MeasureTheory.expGrowthSubmodule A) :
    szaszMirakjanDurrmeyer n j f ∈ MeasureTheory.expGrowthSubmodule (2 * A) := by
  have hAn : A < n := by linarith
  have hsub : 0 < n - A := sub_pos.mpr hAn
  have hle : A * n / (n - A) ≤ 2 * A := by
    rw [div_le_iff₀ hsub]
    nlinarith
  exact MeasureTheory.expGrowthSubmodule_mono hle
    (szaszMirakjanDurrmeyer_mem_expGrowthSubmodule hA hAn j hf)

end Papers.arxiv_2407_21722
