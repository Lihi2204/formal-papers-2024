module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Brennecke, Adrien Schertzer, "On
   the Replica Symmetry of a Variant of the Sherrington-Kirkpatrick Spin Glass",
   arXiv:2412.04336, https://arxiv.org/abs/2412.04336, DOI: https://doi.org/10.1214/25-ecp697.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_04336.Defs

/-!
# Source Discrepancy Counterexamples for Brennecke–Schertzer (`arXiv:2412.04336`)

Compiling Lean 4 counterexamples documenting two minor statement discrepancies in
`main.tex` (before `\end{document}`):

1. **Boundary $|m| = 1$ in `\label{thm:main}`**: line 118 introduces $m \in (-1, 1)$, whereas line
   140 quantifies over $|m| > m_*$. At $|m| = 1 > m_*$, $Z_{N,\beta,m} = 1$ identically and
   $\mathrm{AT}_m = \mathrm{HT}_m = [0, \infty)$.
2. **Typographical second logarithm in line 140**: line 140 repeats $\log \frac{1+m}{2}$ in the
   second term, whereas `\label{eq:bient}` (line 238) defines $I(s)$ with $\log \frac{1-s}{2}$.
   The repeated-argument formula fails both strict concavity on $[-1, 1]$ and the uniform binomial
   entropy upper bound $\binom{N}{k} \le C \exp(N I(-1 + 2k/N))$.

## Main declarations

- `Papers.arxiv_2412_04336.bolthausenPartition_eq_one_of_abs_eq_one`
- `Papers.arxiv_2412_04336.bolthausenATSet_eq_bolthausenHighTempSet_of_abs_eq_one`
- `not_exists_mem_bolthausenATSet_notMem_bolthausenHighTempSet_of_abs_eq_one`
- `Papers.arxiv_2412_04336.typo_binaryEntropy_refutes_concavity_and_binomial_bound`

## Source correspondence

- `main.tex`, lines 118, 139–141, and line 238.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2412_04336

/-- At $|m| = 1$, the product spin weight concentrates on a single aligned configuration with
$\widehat{\sigma}_i = 0$, so $Z_{N,\beta,m}(g) = 1$ identically. -/
theorem bolthausenPartition_eq_one_of_abs_eq_one {m : ℝ} (hm : |m| = 1) (N : ℕ) (β : ℝ)
    (g : Fin N × Fin N → ℝ) : bolthausenPartition N β m g = 1 := by
  suffices h1 : bolthausenPartition N β 1 g = 1 by
    rcases abs_eq (zero_le_one' ℝ) |>.mp hm with rfl | rfl
    · exact h1
    · simpa using h1
  rw [bolthausenPartition_eq_sum, Finset.sum_eq_single (fun _ ↦ true)]
  · simp [bolthausenSpinWeight_def, bolthausenHamiltonian_def]
  · intro σ _ hne
    obtain ⟨i₀, hi₀⟩ : ∃ i : Fin N, σ i = false := by
      by_contra! hall; exact hne (funext fun i ↦ Bool.eq_true_of_ne_false (hall i))
    rw [show bolthausenSpinWeight N 1 σ = 0 from bolthausenSpinWeight_def N 1 σ ▸
      Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀]), zero_mul]
  · simp

/-- At $|m| = 1$, both $\mathrm{AT}_m$ and $\mathrm{HT}_m$ equal $[0, \infty)$. -/
theorem bolthausenATSet_eq_bolthausenHighTempSet_of_abs_eq_one {m : ℝ} (hm : |m| = 1) :
    bolthausenATSet m = bolthausenHighTempSet m := by
  have hmsq : m ^ 2 = 1 := by rw [← sq_abs, hm, one_pow]
  ext β
  simp only [mem_bolthausenATSet_iff, mem_bolthausenHighTempSet_iff, hmsq, sub_self, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_le_one, and_true]
  simp_rw [bolthausenPartition_eq_one_of_abs_eq_one hm, Real.log_one, mul_zero, integral_zero,
    tendsto_const_nhds, and_true]

/-- Boundary $|m| = 1$ refutation justifying $m \in (-1, 1)$ when quantifying over $|m| > m_*$:
at $|m| = 1$, $|m| > m_*$ holds yet every $\beta \in \mathrm{AT}_m$ lies in $\mathrm{HT}_m$. -/
theorem not_exists_mem_bolthausenATSet_notMem_bolthausenHighTempSet_of_abs_eq_one {m : ℝ}
    (hm : |m| = 1) :
    bolthausenCriticalMag < |m| ∧ ¬ ∃ β ∈ bolthausenATSet m, β ∉ bolthausenHighTempSet m := by
  refine ⟨hm ▸ bolthausenCriticalMag_lt_one, ?_⟩
  rw [bolthausenATSet_eq_bolthausenHighTempSet_of_abs_eq_one hm]; simp

private lemma four_pow_le_choose_four_mul_three_mul (r : ℕ) :
    4 ^ r ≤ Nat.choose (4 * r) (3 * r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hvand : Nat.choose (4 * r) (3 * r) * Nat.choose 4 3 ≤
        Nat.choose (4 * r + 4) (3 * r + 3) := by
      rw [Nat.add_choose_eq]
      exact Finset.single_le_sum
        (f := fun ij : ℕ × ℕ ↦ Nat.choose (4 * r) ij.1 * Nat.choose 4 ij.2)
        (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_antidiagonal.mpr rfl : (3 * r, 3) ∈ Finset.antidiagonal (3 * r + 3))
    have hc : Nat.choose 4 3 = 4 := by decide
    rw [pow_succ]; exact (Nat.mul_le_mul_right 4 ih).trans (hc ▸ hvand)

/-- Refutation of the typographical formula
$s \mapsto -\frac{1+s}{2} \log \frac{1+s}{2} - \frac{1-s}{2} \log \frac{1+s}{2}$: it is neither
strictly concave on $[-1, 1]$ nor compatible with the uniform binomial entropy bound
$\binom{N}{k} \le C \exp(N I(-1 + 2k/N))$. -/
theorem typo_binaryEntropy_refutes_concavity_and_binomial_bound :
    ¬ StrictConcaveOn ℝ (Set.Icc (-1) 1)
        (fun s : ℝ ↦
          -((1 + s) / 2) * Real.log ((1 + s) / 2) - ((1 - s) / 2) * Real.log ((1 + s) / 2)) ∧
      ¬ ∃ C > 0, ∀ N ≥ 1, ∀ k ≤ N, (Nat.choose N k : ℝ) ≤ C * Real.exp ((N : ℝ) *
        (-((1 + (-1 + 2 * (k : ℝ) / (N : ℝ))) / 2) *
            Real.log ((1 + (-1 + 2 * (k : ℝ) / (N : ℝ))) / 2) -
          ((1 - (-1 + 2 * (k : ℝ) / (N : ℝ))) / 2) *
            Real.log ((1 + (-1 + 2 * (k : ℝ) / (N : ℝ))) / 2))) := by
  have hsimp (s : ℝ) :
      -((1 + s) / 2) * Real.log ((1 + s) / 2) - ((1 - s) / 2) * Real.log ((1 + s) / 2) =
        -Real.log ((1 + s) / 2) := by ring
  constructor
  · intro hconc
    have hmid := @hconc.2 0 ⟨by norm_num, by norm_num⟩ 1 ⟨by norm_num, by norm_num⟩ (by norm_num)
      (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    simp only [smul_eq_mul, hsimp] at hmid
    rw [show (1 + (0 : ℝ)) / 2 = 2⁻¹ by norm_num, Real.log_inv, neg_neg,
      show -Real.log ((1 + (1 : ℝ)) / 2) = 0 by norm_num,
      show (1 + ((1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * 1)) / 2 = (4 / 3 : ℝ)⁻¹ by norm_num,
      Real.log_inv, neg_neg] at hmid
    have h2 : 2 * Real.log (4 / 3) = Real.log (16 / 9) := by
      rw [← show (4 / 3 : ℝ) ^ 2 = 16 / 9 by norm_num, Real.log_pow]; ring
    linarith [Real.log_lt_log (by norm_num : (0 : ℝ) < 16 / 9) (by norm_num : (16 / 9 : ℝ) < 2)]
  · rintro ⟨C, hC, hbound⟩
    let r : ℕ := max 1 (Nat.ceil (4 * C) + 1)
    have hr1 : 1 ≤ r := le_max_left _ _
    have hrgt : 4 * C < (r : ℝ) := by
      have hrcast : (Nat.ceil (4 * C) : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast le_max_right 1 _
      linarith [Nat.le_ceil (4 * C)]
    have hrne : (r : ℝ) ≠ 0 := by positivity
    have hspec := hbound (4 * r) (by omega) (3 * r) (by omega)
    rw [hsimp, show (1 + (-1 + 2 * ((3 * r : ℕ) : ℝ) / ((4 * r : ℕ) : ℝ))) / 2 = (4 / 3 : ℝ)⁻¹ by
      push_cast; field_simp [hrne]; norm_num, Real.log_inv, neg_neg,
      show Real.exp (((4 * r : ℕ) : ℝ) * Real.log (4 / 3)) = (256 / 81 : ℝ) ^ r by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 4 / 3), pow_mul]; norm_num]
      at hspec
    have hchoose : (4 : ℝ) ^ r ≤ (Nat.choose (4 * r) (3 * r) : ℝ) := by
      exact_mod_cast four_pow_le_choose_four_mul_three_mul r
    have hleC : (81 / 64 : ℝ) ^ r ≤ C := le_of_mul_le_mul_right
      ((show (81 / 64 : ℝ) ^ r * (256 / 81 : ℝ) ^ r = (4 : ℝ) ^ r by rw [← mul_pow]; norm_num
        ).trans_le (hchoose.trans hspec)) (by positivity)
    have hbern : 1 + (r : ℝ) * (17 / 64) ≤ (81 / 64 : ℝ) ^ r := by
      rw [show (81 / 64 : ℝ) = 1 + 17 / 64 by norm_num]; exact one_add_mul_le_pow (by norm_num) r
    linarith

end Papers.arxiv_2412_04336
