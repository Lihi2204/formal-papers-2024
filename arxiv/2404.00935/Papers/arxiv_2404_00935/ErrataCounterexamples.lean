module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gil Kalai, Yosef Rinott, Tomer Shoham,
   "Random Circuit Sampling: Fourier Expansion and Statistics", arXiv:2404.00935 (v1),
   https://arxiv.org/abs/2404.00935. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00935.FourierEstimators
public import Papers.arxiv_2404_00935.FidelityEstimators

/-!
# Witness Counterexamples and Sharp Repairs for Source Statement Discrepancies

Formalizes concrete Born-rule counterexamples (on genuine `StdSimplex ℝ≥0 (Fin n → Bool)`
probability distributions and `porterThomasMeasure`) and general refutations for the four source
statement discrepancies in `arXiv:2404.00935v1` (`main.tex`),
together with their sharp repaired identities.

## Main declarations

- `Papers.arxiv_2404_00935.oneQubitAmpEx`,
  `Papers.arxiv_2404_00935.oneQubitP`,
  `Papers.arxiv_2404_00935.oneQubitBornSimplex`,
  `Papers.arxiv_2404_00935.oneQubitSample`,
  `Papers.arxiv_2404_00935.oneQubitTripleSample`: concrete non-uniform $1$-qubit Born-rule
  distribution $(16/25, 9/25)$ and empirical sample witnesses.
- `Papers.arxiv_2404_00935.paperSecondarySignal_sum_eq`,
  `Papers.arxiv_2404_00935.erratum_paperSecondarySignal_sum_ne_one`,
  `Papers.arxiv_2404_00935.erratum_paperSecondarySignal_fails_symmReadout`,
  `Papers.arxiv_2404_00935.erratum_unnormReadoutSignal_sum_ne_one`: refutation of unnormalized
  secondary-signal formulas (`main.tex:482, 959`) and link to `condReadoutDist`.
- `Papers.arxiv_2404_00935.erratum_sum_levelStatU_Icc_ne`,
  `Papers.arxiv_2404_00935.erratum_sum_levelStatU_Icc_witness`: general and $1$-qubit
  refutation of omitting $U_0 = N / 2^n$ (`main.tex:808`).
- `Papers.arxiv_2404_00935.erratum_paperLambdaEstimator_expect_ne`,
  `Papers.arxiv_2404_00935.erratum_paperLambdaEstimator_top_ne_formula`,
  `Papers.arxiv_2404_00935.erratum_levelStatU_mul_ne`,
  `Papers.arxiv_2404_00935.erratum_fxebSample_cubeInner_ne`,
  `Papers.arxiv_2404_00935.erratum_fourierCoeff_sampleCounts_top_ne`,
  `Papers.arxiv_2404_00935.erratum_sampleMean_secondary_ne`: counterexamples for missing
  $2^n$ and $N$ normalization constants (`main.tex:825, 879, 881, 892, 894, 963–966`).
- `Papers.arxiv_2404_00935.erratum_estimatorU_porterThomas_ne_general`,
  `Papers.arxiv_2404_00935.erratum_estimatorU_porterThomas_witness`: general and $1$-qubit
  disproof of Porter–Thomas unbiasedness of $U$ (`main.tex:2703`), contrasted with the
  $(2^n + 1)/(2^n - 1)$ rescaling and `estimatorTSq`.

## Source correspondence

- `main.tex` (`arXiv:2404.00935v1`):
  - Equation (7) (line 482) vs Equation (18) (line 959).
  - Positive-degree sum $\sum_{k=1}^n U_k$ (line 808) vs Equation (13) (line 810).
  - Equation (14) (line 825), Equation (15) (line 892), Equation (19) (lines 963–966), and
    Fourier normalization formulas (lines 879, 881, 894).
  - Appendix B claim of random-circuit unbiasedness of $U$ (line 2703).

## Formalization notes

All four statement discrepancies summarized in `README.md#formalization-notes` are witnessed here
on canonical Born-rule and Porter–Thomas probability distributions satisfying every standing
assumption of `arXiv:2404.00935v1`.
-/

public section
noncomputable section

namespace Papers.arxiv_2404_00935

open scoped BigOperators NNReal
open BooleanFunction Convexity MeasureTheory TauCeti.Probability

private lemma univ_boolCube_eq (n : ℕ) :
    (@Finset.univ (Fin n → Bool) BooleanFunction.instFintypeBoolCube) =
      (@Finset.univ (Fin n → Bool) Pi.instFintype) := by
  ext x
  simp [@Finset.mem_univ _ Pi.instFintype]

private lemma sum_fin_one_bool (g : (Fin 1 → Bool) → ℝ) :
    (∑ x : Fin 1 → Bool, g x) = g (fun _ ↦ false) + g (fun _ ↦ true) := by
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool]
  exact add_comm _ _

private lemma powersetCard_one_fin_one :
    (Finset.univ : Finset (Fin 1)).powersetCard 1 = {Finset.univ} := by
  simpa [Finset.card_fin] using Finset.powersetCard_self (Finset.univ : Finset (Fin 1))

private lemma finset_univ_fin_one : (Finset.univ : Finset (Fin 1)) = {0} := by
  ext i
  simp [Fin.eq_zero i]

/-! ### Concrete 1-Qubit Born-Rule Witness ($n = 1$) -/

section OneQubitWitness

/-- Concrete $1$-qubit quantum state amplitude vector $z(0) = 4/5$, $z(1) = 3/5$. -/
def oneQubitAmpEx (x : Fin 1 → Bool) : ℂ :=
  if x 0 then (3 / 5 : ℂ) else (4 / 5 : ℂ)

lemma oneQubitAmpEx_def (x : Fin 1 → Bool) :
    oneQubitAmpEx x = if x 0 then (3 / 5 : ℂ) else (4 / 5 : ℂ) := by rfl

/-- Value of `oneQubitAmpEx` on bitstring `0`. -/
lemma oneQubitAmpEx_false : oneQubitAmpEx (fun _ ↦ false) = (4 / 5 : ℂ) := by
  simp [oneQubitAmpEx_def]

/-- Value of `oneQubitAmpEx` on bitstring `1`. -/
lemma oneQubitAmpEx_true : oneQubitAmpEx (fun _ ↦ true) = (3 / 5 : ℂ) := by
  simp [oneQubitAmpEx_def]

/-- Unit normalization $\sum_{x \in \Omega_1} \|z(x)\|^2 = 1$ of `oneQubitAmpEx`. -/
lemma sum_oneQubitAmpEx_norm_sq : ∑ x : Fin 1 → Bool, ‖oneQubitAmpEx x‖ ^ 2 = 1 := by
  rw [sum_fin_one_bool, oneQubitAmpEx_false, oneQubitAmpEx_true]
  norm_num [Complex.norm_div]

/-- Concrete $1$-qubit Born-rule distribution $P(0) = 16/25$, $P(1) = 9/25$ on $\Omega_1$. -/
def oneQubitP (x : Fin 1 → Bool) : ℝ :=
  bornRuleDist oneQubitAmpEx x

lemma oneQubitP_def (x : Fin 1 → Bool) :
    oneQubitP x = bornRuleDist oneQubitAmpEx x := by rfl

@[simp, grind =]
lemma oneQubitP_apply (x : Fin 1 → Bool) :
    oneQubitP x = ‖oneQubitAmpEx x‖ ^ 2 := by
  rw [oneQubitP_def, bornRuleDist_apply]

/-- Value of `oneQubitP` on bitstring `0`: $16 / 25$. -/
lemma oneQubitP_false : oneQubitP (fun _ ↦ false) = 16 / 25 := by
  rw [oneQubitP_apply, oneQubitAmpEx_false]
  norm_num [Complex.norm_div]

/-- Value of `oneQubitP` on bitstring `1`: $9 / 25$. -/
lemma oneQubitP_true : oneQubitP (fun _ ↦ true) = 9 / 25 := by
  rw [oneQubitP_apply, oneQubitAmpEx_true]
  norm_num [Complex.norm_div]

/-- Normalization $\sum_{x \in \Omega_1} P(x) = 1$ for `oneQubitP`. -/
lemma sum_oneQubitP : ∑ x : Fin 1 → Bool, oneQubitP x = 1 := by
  rw [sum_fin_one_bool, oneQubitP_false, oneQubitP_true]
  norm_num

/-- Nonnegativity of `oneQubitP`. -/
lemma oneQubitP_nonneg (x : Fin 1 → Bool) : 0 ≤ oneQubitP x := by
  rw [oneQubitP_def]
  exact bornRuleDist_nonneg oneQubitAmpEx x

/-- Non-uniformity witness showing `oneQubitP` differs from $2^{-1}$. -/
lemma oneQubitP_nonuniform : ∃ x : Fin 1 → Bool, oneQubitP x ≠ ((2 : ℝ) ^ 1)⁻¹ := by
  refine ⟨fun _ ↦ false, ?_⟩
  rw [oneQubitP_false]
  norm_num

/-- Bundled `StdSimplex ℝ≥0 (Fin 1 → Bool)` for the concrete $1$-qubit Born-rule witness
$(16/25, 9/25)$. -/
def oneQubitBornSimplex : StdSimplex ℝ≥0 (Fin 1 → Bool) :=
  bornRuleSimplex oneQubitAmpEx sum_oneQubitAmpEx_norm_sq

lemma oneQubitBornSimplex_def :
    oneQubitBornSimplex = bornRuleSimplex oneQubitAmpEx sum_oneQubitAmpEx_norm_sq := by rfl

@[simp, grind =]
lemma oneQubitBornSimplex_weights_coe (x : Fin 1 → Bool) :
    (oneQubitBornSimplex.weights x : ℝ) = ‖oneQubitAmpEx x‖ ^ 2 := by
  rw [oneQubitBornSimplex_def, bornRuleSimplex_weights_coe]

/-- Coercion of `oneQubitBornSimplex` weights to `oneQubitP`. -/
lemma oneQubitBornSimplex_weights_coe_eq (x : Fin 1 → Bool) :
    (oneQubitBornSimplex.weights x : ℝ) = oneQubitP x := by
  rw [oneQubitBornSimplex_weights_coe, oneQubitP_apply]

/-- Concrete $N = 2$ empirical sample `z : Fin 2 → (Fin 1 → Bool)` mapping both indices to the
all-zero bitstring `fun _ ↦ false`. -/
def oneQubitSample (_j : Fin 2) : Fin 1 → Bool :=
  fun _ ↦ false

lemma oneQubitSample_def (j : Fin 2) : oneQubitSample j = fun _ ↦ false := by rfl

@[simp, grind =]
lemma oneQubitSample_apply (j : Fin 2) : oneQubitSample j = fun _ ↦ false := by rfl

/-- Empirical count of bitstring `0` in `oneQubitSample`. -/
lemma sampleCounts_oneQubitSample_false :
    sampleCounts oneQubitSample (fun _ ↦ false) = 2 := by
  rw [sampleCounts_apply]
  simp [oneQubitSample_apply]

/-- Empirical count of bitstring `1` in `oneQubitSample`. -/
lemma sampleCounts_oneQubitSample_true :
    sampleCounts oneQubitSample (fun _ ↦ true) = 0 := by
  rw [sampleCounts_apply]
  have hne : (fun _ : Fin 1 ↦ false) ≠ (fun _ : Fin 1 ↦ true) := by decide
  simp [oneQubitSample_apply, hne]

/-- Even-weight sample count in `oneQubitSample`. -/
lemma evenWeightSampleCount_oneQubitSample : evenWeightSampleCount oneQubitSample = 2 := by
  rw [evenWeightSampleCount_apply]
  simp [oneQubitSample_apply]

/-- Odd-weight sample count in `oneQubitSample`. -/
lemma oddWeightSampleCount_oneQubitSample : oddWeightSampleCount oneQubitSample = 0 := by
  rw [oddWeightSampleCount_apply]
  simp [oneQubitSample_apply]

/-- Concrete $N = 3$ empirical sample `z : Fin 3 → (Fin 1 → Bool)` mapping all three indices to
`fun _ ↦ false` (with $N = 3 \ne 2^1$). -/
def oneQubitTripleSample (_j : Fin 3) : Fin 1 → Bool :=
  fun _ ↦ false

lemma oneQubitTripleSample_def (j : Fin 3) : oneQubitTripleSample j = fun _ ↦ false := by rfl

@[simp, grind =]
lemma oneQubitTripleSample_apply (j : Fin 3) : oneQubitTripleSample j = fun _ ↦ false := by rfl

/-- Empirical count of bitstring `0` in `oneQubitTripleSample`. -/
lemma sampleCounts_oneQubitTripleSample_false :
    sampleCounts oneQubitTripleSample (fun _ ↦ false) = 3 := by
  rw [sampleCounts_apply]
  simp [oneQubitTripleSample_apply]

/-- Empirical count of bitstring `1` in `oneQubitTripleSample`. -/
lemma sampleCounts_oneQubitTripleSample_true :
    sampleCounts oneQubitTripleSample (fun _ ↦ true) = 0 := by
  rw [sampleCounts_apply]
  have hne : (fun _ : Fin 1 ↦ false) ≠ (fun _ : Fin 1 ↦ true) := by decide
  simp [oneQubitTripleSample_apply, hne]

end OneQubitWitness

/-! ### Erratum 1: Unnormalized Secondary Signal (`main.tex:482, 959`) -/

section Erratum1SecondarySignal

private lemma sum_noiseOp_prob {n : ℕ} (ρ : ℝ) {P : (Fin n → Bool) → ℝ}
    (hP : ∑ x : Fin n → Bool, P x = 1) :
    ∑ x : Fin n → Bool, noiseOp ρ P x = 1 := by
  have hexp := cubeExpect_noiseOp ρ P
  rw [cubeExpect_def, cubeExpect_def, Fintype.card_fin, univ_boolCube_eq, hP] at hexp
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  exact (div_left_inj₀ h2).mp hexp

/-- Total mass of `paperSecondarySignal q P` for any probability distribution $P$ on $\Omega_n$:
$\sum_x (T_{1-2q} P(x) - (1-2q)^n P(x)) = 1 - (1 - 2q)^n$. -/
theorem paperSecondarySignal_sum_eq {n : ℕ} (q : ℝ) {P : (Fin n → Bool) → ℝ}
    (hP : ∑ x : Fin n → Bool, P x = 1) :
    ∑ x : Fin n → Bool, paperSecondarySignal q P x = 1 - (1 - 2 * q) ^ n := by
  simp_rw [paperSecondarySignal_def]
  rw [Finset.sum_sub_distrib, sum_noiseOp_prob (1 - 2 * q) hP, ← Finset.mul_sum, hP, mul_one]

/-- Total mass of `unnormReadoutSignal q P`: $\sum_x (T_{1-2q} P(x) - (1-q)^n P(x)) =
1 - (1 - q)^n$ for any probability distribution $P$ on $\Omega_n$. -/
theorem unnormReadoutSignal_sum_eq {n : ℕ} (q : ℝ) {P : (Fin n → Bool) → ℝ}
    (hP : ∑ x : Fin n → Bool, P x = 1) :
    ∑ x : Fin n → Bool, unnormReadoutSignal q P x = 1 - (1 - q) ^ n := by
  simp_rw [unnormReadoutSignal_apply]
  rw [Finset.sum_sub_distrib, sum_noiseOp_prob (1 - 2 * q) hP, ← Finset.mul_sum, hP, mul_one]

/-- Exact total mass $1/2$ of `paperSecondarySignal (1 / 4) oneQubitP`. -/
theorem paperSecondarySignal_oneQubit_sum_eq :
    ∑ x : Fin 1 → Bool, paperSecondarySignal (1 / 4) oneQubitP x = 1 / 2 := by
  rw [paperSecondarySignal_sum_eq (1 / 4) sum_oneQubitP]
  norm_num

/-- Counterexample showing that at $n = 1$, $q = 1 / 4 \in (0, 1 / 2)$, and `oneQubitP`,
`paperSecondarySignal (1 / 4) oneQubitP` has total mass $1 / 2 \ne 1$ and hence is not a
normalized probability distribution. -/
theorem erratum_paperSecondarySignal_sum_ne_one :
    ∑ x : Fin 1 → Bool, paperSecondarySignal (1 / 4) oneQubitP x ≠ 1 := by
  rw [paperSecondarySignal_oneQubit_sum_eq]
  norm_num

/-- Counterexample showing that substituting the unnormalized `paperSecondarySignal` into the
symmetric-readout mixture at $n = 1$, $q = 1 / 4$, $\phi_g = 1 / 2$, $\phi = \phi_g (1 - q)$
fails strictly at $x = (0)$. -/
theorem erratum_paperSecondarySignal_fails_symmReadout :
    let q : ℝ := 1 / 4
    let φg : ℝ := 1 / 2
    let φ : ℝ := φg * (1 - q) ^ 1
    φ * oneQubitP (fun _ ↦ false) +
        (φg - φ) * paperSecondarySignal q oneQubitP (fun _ ↦ false) +
        (1 - φg) * ((2 : ℝ) ^ 1)⁻¹ ≠
      twoParamNoiseDist φg q oneQubitP (fun _ ↦ false) := by
  dsimp only
  rw [paperSecondarySignal_def, twoParamNoiseDist_apply, noiseOp_fin_one_false,
    oneQubitP_false, oneQubitP_true]
  norm_num

/-- Exact total mass $1 / 4$ of `unnormReadoutSignal (1 / 4) oneQubitP`. -/
theorem unnormReadoutSignal_oneQubit_sum_eq :
    ∑ x : Fin 1 → Bool, unnormReadoutSignal (1 / 4) oneQubitP x = 1 / 4 := by
  rw [unnormReadoutSignal_sum_eq (1 / 4) sum_oneQubitP]
  norm_num

/-- `unnormReadoutSignal (1 / 4) oneQubitP` sums to $1 / 4 \ne 1$, showing normalization by
$1 - (1 - q)^n$ is essential. -/
theorem erratum_unnormReadoutSignal_sum_ne_one :
    ∑ x : Fin 1 → Bool, unnormReadoutSignal (1 / 4) oneQubitP x ≠ 1 := by
  rw [unnormReadoutSignal_oneQubit_sum_eq]
  norm_num

/-- Normalization check on `oneQubitP`: `condReadoutDist (1 / 4) oneQubitP` sums to $1$. -/
theorem repair_condReadoutDist_oneQubit_sum :
    ∑ x : Fin 1 → Bool, condReadoutDist (1 / 4) oneQubitP x = 1 :=
  sum_condReadoutDist (by decide) (by norm_num) (by norm_num) sum_oneQubitP

/-- Exact symmetric-readout mixture decomposition on `oneQubitP` at $q = 1 / 4$ and
$\phi_g = 1 / 2$ using `condReadoutDist`. -/
theorem repair_symmReadout_oneQubit (x : Fin 1 → Bool) :
    let q : ℝ := 1 / 4
    let φg : ℝ := 1 / 2
    let φ : ℝ := φg * (1 - q) ^ 1
    φ * oneQubitP x + (φg - φ) * condReadoutDist q oneQubitP x + (1 - φg) * ((2 : ℝ) ^ 1)⁻¹ =
      twoParamNoiseDist φg q oneQubitP x :=
  symmReadout_primary_secondary_decomp (by decide) (by norm_num) (by norm_num) (1 / 2) oneQubitP x

end Erratum1SecondarySignal

/-! ### Erratum 2: Missing $U_0 = N / 2^n$ in the Positive-Degree Sum (`main.tex:808`) -/

section Erratum2PositiveDegreeSum

/-- General refutation of omitting the degree-$0$ baseline: for every $n \in \mathbb{N}$,
$N \ge 1$, probability distribution $P$ on $\Omega_n$, and sample
$z : \mathrm{Fin}\,N \to \Omega_n$, the positive-degree sum $\sum_{k=1}^n U_k(z)$ is strictly
less than $\sum_{j=1}^N P(z_j)$ (by $U_0 = N / 2^n > 0$). -/
theorem erratum_sum_levelStatU_Icc_ne {n N : ℕ} (hN : 1 ≤ N) {P : (Fin n → Bool) → ℝ}
    (hP : ∑ x : Fin n → Bool, P x = 1) (z : Fin N → (Fin n → Bool)) :
    ∑ k ∈ Finset.Icc 1 n, levelStatU k P z ≠ ∑ j : Fin N, P (z j) := by
  rw [sum_levelStatU_Icc hP z]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hpos : (0 : ℝ) < (N : ℝ) / (2 : ℝ) ^ n := div_pos hNpos (by positivity)
  linarith

/-- One-qubit positive-degree sum witness: on `oneQubitP` ($n = 1$) and `oneQubitSample` ($N = 2$),
$\sum_{k=1}^1 U_k = 7 / 25 \ne 32 / 25 = \sum_{j=1}^2 P(z_j)$. -/
theorem erratum_sum_levelStatU_Icc_witness :
    ∑ k ∈ Finset.Icc 1 1, levelStatU k oneQubitP oneQubitSample ≠
      ∑ j : Fin 2, oneQubitP (oneQubitSample j) :=
  erratum_sum_levelStatU_Icc_ne (by decide) sum_oneQubitP oneQubitSample

/-- Exact cross-entropy degree decomposition on `oneQubitP` and `oneQubitSample`:
$\mathcal{F}_{\mathrm{XEB}} = \frac{2^1}{2} \sum_{k=1}^1 U_k$. -/
theorem repair_fxebSample_oneQubit :
    fxebSample oneQubitP oneQubitSample =
      ((2 : ℝ) ^ 1 / (2 : ℝ)) * ∑ k ∈ Finset.Icc 1 1, levelStatU k oneQubitP oneQubitSample :=
  fxebSample_eq_sum_levelStatU (by decide) sum_oneQubitP oneQubitSample

end Erratum2PositiveDegreeSum

/-! ### Erratum 3: Missing Normalization Factors $2^n$ and $N$ (`main.tex:825, 879–894, 963–966`) -/

section Erratum3Normalizations

/-- Exact scaling relation `paperLambdaEstimator k P counts = 2^n * N * normLambdaEstimator k P N
counts` whenever $N \ne 0$. -/
theorem paperLambdaEstimator_eq_mul_normLambdaEstimator {n N : ℕ} (hN : N ≠ 0) (k : ℕ)
    (P : (Fin n → Bool) → ℝ) (counts : (Fin n → Bool) → ℕ) :
    paperLambdaEstimator k P counts =
      ((2 : ℝ) ^ n * (N : ℝ)) * normLambdaEstimator k P N counts := by
  have hmul : (2 : ℝ) ^ n * (N : ℝ) ≠ 0 :=
    mul_ne_zero (by positivity) (Nat.cast_ne_zero.mpr hN)
  rw [paperLambdaEstimator_def, normLambdaEstimator_def, mul_div_assoc',
    mul_div_mul_left _ _ hmul]

/-- Multinomial expectation of the unnormalized literal ratio `paperLambdaEstimator` under
Google's noise model: $\mathbb{E}[\Lambda_k^{\mathrm{raw}}] = 2^n N\,\phi$. -/
theorem integral_paperLambdaEstimator_googleNoise {n k : ℕ} (hk : 1 ≤ k) {N : ℕ} (hN : N ≠ 0)
    (φ : ℝ) (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1) (w : StdSimplex ℝ≥0 (Fin n → Bool))
    (hγ : gammaLevel k (fun x ↦ (w.weights x : ℝ)) ≠ 0) :
    ∫ counts, paperLambdaEstimator k (fun x ↦ (w.weights x : ℝ)) counts
        ∂multinomialMeasure N (googleNoiseSimplex φ hφ0 hφ1 w) =
      (2 : ℝ) ^ n * (N : ℝ) * φ := by
  simp_rw [paperLambdaEstimator_eq_mul_normLambdaEstimator hN]
  rw [integral_const_mul, integral_normLambdaEstimator_googleNoise hk hN φ hφ0 hφ1 w hγ, mul_assoc]

/-- Top-degree Walsh–Fourier coefficient $\widehat{P}(\{0\}) = 7 / 50$ of `oneQubitP`. -/
lemma fourierCoeff_oneQubitP_univ :
    fourierCoeff oneQubitP (Finset.univ : Finset (Fin 1)) = 7 / 50 := by
  rw [finset_univ_fin_one, fourierCoeff_fin_one_singleton, oneQubitP_false, oneQubitP_true]
  norm_num

/-- Degree-$1$ Walsh–Fourier energy $\gamma_1(P) = (7 / 50)^2$ of `oneQubitP`. -/
lemma gammaLevel_one_oneQubitP : gammaLevel 1 oneQubitP = (7 / 50 : ℝ) ^ 2 := by
  rw [gammaLevel_eq_fourierWeight, fourierWeight_def, powersetCard_one_fin_one,
    Finset.sum_singleton, fourierCoeff_oneQubitP_univ]

/-- Exact multinomial expectation $2^1 \cdot 2 \cdot (1 / 2) = 2$ of `paperLambdaEstimator` on
`oneQubitBornSimplex` at $k = 1$, $N = 2$, $\phi = 1 / 2$. -/
theorem paperLambdaEstimator_oneQubit_expect_eq :
    ∫ counts, paperLambdaEstimator 1 oneQubitP counts
        ∂multinomialMeasure 2 (googleNoiseSimplex (1 / 2) (by norm_num) (by norm_num)
          oneQubitBornSimplex) = 2 := by
  have hw : (fun x : Fin 1 → Bool ↦ (oneQubitBornSimplex.weights x : ℝ)) = oneQubitP :=
    funext oneQubitBornSimplex_weights_coe_eq
  have hγ : gammaLevel 1 (fun x ↦ (oneQubitBornSimplex.weights x : ℝ)) ≠ 0 := by
    rw [hw, gammaLevel_one_oneQubitP]
    norm_num
  have hint := integral_paperLambdaEstimator_googleNoise (n := 1) (k := 1) (N := 2)
    le_rfl (by decide) (1 / 2) (by norm_num) (by norm_num) oneQubitBornSimplex hγ
  rw [hw] at hint
  rw [hint]
  norm_num

/-- Bias witness for `paperLambdaEstimator`: on `oneQubitBornSimplex` ($n = 1$), $N = 2$,
$\phi = 1 / 2$, $k = 1$, the multinomial expectation of `paperLambdaEstimator` equals
$2 \ne 1 / 2$. -/
theorem erratum_paperLambdaEstimator_expect_ne :
    ∫ counts, paperLambdaEstimator 1 oneQubitP counts
        ∂multinomialMeasure 2 (googleNoiseSimplex (1 / 2) (by norm_num) (by norm_num)
          oneQubitBornSimplex) ≠ 1 / 2 := by
  rw [paperLambdaEstimator_oneQubit_expect_eq]
  norm_num

/-- Unbiasedness check on `oneQubitBornSimplex`: `normLambdaEstimator` has exact multinomial
expectation $1 / 2$ at $n = 1$, $N = 2$, $\phi = 1 / 2$, $k = 1$. -/
theorem repair_normLambdaEstimator_oneQubit_expect :
    ∫ counts, normLambdaEstimator 1 oneQubitP 2 counts
        ∂multinomialMeasure 2 (googleNoiseSimplex (1 / 2) (by norm_num) (by norm_num)
          oneQubitBornSimplex) = 1 / 2 := by
  have hw : (fun x : Fin 1 → Bool ↦ (oneQubitBornSimplex.weights x : ℝ)) = oneQubitP :=
    funext oneQubitBornSimplex_weights_coe_eq
  have hγ : gammaLevel 1 (fun x ↦ (oneQubitBornSimplex.weights x : ℝ)) ≠ 0 := by
    rw [hw, gammaLevel_one_oneQubitP]
    norm_num
  have hint := integral_normLambdaEstimator_googleNoise (n := 1) (k := 1) (N := 2)
    le_rfl (by decide) (1 / 2) (by norm_num) (by norm_num) oneQubitBornSimplex hγ
  rwa [hw] at hint

/-- Top-degree mismatch for `paperLambdaEstimator`: at $n = 1$, $N = 2$, `oneQubitP`, and
`counts := sampleCounts oneQubitSample`, `paperLambdaEstimator 1 oneQubitP counts` equals
$100 / 7 \ne 25 / 7 = N^{-1} \widehat{A}([1]) / \widehat{P}([1])$. -/
theorem erratum_paperLambdaEstimator_top_ne_formula :
    let counts := sampleCounts oneQubitSample
    paperLambdaEstimator 1 oneQubitP counts ≠
      (2 : ℝ)⁻¹ * (fourierCoeff (fun x ↦ (counts x : ℝ)) Finset.univ /
        fourierCoeff oneQubitP Finset.univ) := by
  dsimp only
  have hPn : fourierCoeff oneQubitP (Finset.univ : Finset (Fin 1)) ≠ 0 := by
    rw [fourierCoeff_oneQubitP_univ]
    norm_num
  have hsc : (fun x ↦ (sampleCounts oneQubitSample x : ℝ)) = sampleCountsReal oneQubitSample :=
    funext fun x ↦ (sampleCountsReal_def oneQubitSample x).symm
  have hA : fourierCoeff (fun x ↦ (sampleCounts oneQubitSample x : ℝ))
      (Finset.univ : Finset (Fin 1)) = 1 := by
    rw [hsc, fourierCoeff_sampleCountsReal_univ, evenWeightSampleCount_oneQubitSample,
      oddWeightSampleCount_oneQubitSample]
    norm_num
  rw [paperLambdaEstimator_top oneQubitP (sampleCounts oneQubitSample) hPn, hA,
    fourierCoeff_oneQubitP_univ]
  norm_num

/-- Top-degree ratio identity for `normLambdaEstimator`: on `oneQubitP` and `oneQubitSample`,
`normLambdaEstimator 1 oneQubitP 2 counts` equals
$2^{-1} \widehat{A}([1]) / \widehat{P}([1])$. -/
theorem repair_normLambdaEstimator_top_oneQubit :
    let counts := sampleCounts oneQubitSample
    normLambdaEstimator 1 oneQubitP 2 counts =
      (2 : ℝ)⁻¹ * (fourierCoeff (fun x ↦ (counts x : ℝ)) Finset.univ /
        fourierCoeff oneQubitP Finset.univ) := by
  have hPn : fourierCoeff oneQubitP (Finset.univ : Finset (Fin 1)) ≠ 0 := by
    rw [fourierCoeff_oneQubitP_univ]
    norm_num
  exact normLambdaEstimator_top oneQubitP (by decide) (sampleCounts oneQubitSample) hPn

/-- Level-$1$ spectral scaling counterexample: on `oneQubitP` ($n = 1$) and `oneQubitSample`
($N = 2$), $2^1 U_1 = 14 / 25 \ne 7 / 50 = \frac{2^1}{2} \sum_{|S|=1}
\widehat{A}(S)\,\widehat{P}(S)$. -/
theorem erratum_levelStatU_mul_ne :
    (2 : ℝ) ^ 1 * levelStatU 1 oneQubitP oneQubitSample ≠
      ((2 : ℝ) ^ 1 / 2) * ∑ S ∈ (Finset.univ : Finset (Fin 1)).powersetCard 1,
        fourierCoeff (sampleCountsReal oneQubitSample) S * fourierCoeff oneQubitP S := by
  have hU : levelStatU 1 oneQubitP oneQubitSample =
      (2 : ℝ) ^ 1 * ∑ S ∈ (Finset.univ : Finset (Fin 1)).powersetCard 1,
        fourierCoeff (sampleCountsReal oneQubitSample) S * fourierCoeff oneQubitP S :=
    levelStatU_eq_sum_fourierCoeff 1 oneQubitP oneQubitSample
  have hsum : ∑ S ∈ (Finset.univ : Finset (Fin 1)).powersetCard 1,
      fourierCoeff (sampleCountsReal oneQubitSample) S * fourierCoeff oneQubitP S = 7 / 50 := by
    rw [powersetCard_one_fin_one, Finset.sum_singleton, fourierCoeff_sampleCountsReal_univ,
      evenWeightSampleCount_oneQubitSample, oddWeightSampleCount_oneQubitSample,
      fourierCoeff_oneQubitP_univ]
    norm_num
  rw [hU, hsum]
  norm_num

/-- Exact inner-product identity for $\mathcal{F}_{\mathrm{XEB}}$:
$\mathcal{F}_{\mathrm{XEB}}(z) = \frac{2^{2n}}{N} \langle A, P \rangle - 1$. -/
theorem fxebSample_eq_cubeInner_sub_one {n N : ℕ} (P : (Fin n → Bool) → ℝ)
    (z : Fin N → (Fin n → Bool)) :
    fxebSample P z = ((2 : ℝ) ^ n * (2 : ℝ) ^ n / (N : ℝ)) *
      cubeInner (sampleCountsReal z) P - 1 := by
  rw [fxebSample_def, ← Finset.mul_sum, sum_sample_eq_two_pow_mul_cubeInner]
  ring

/-- Inner-product mismatch witness for `fxebSample`: on `oneQubitP` ($n = 1$) and
`oneQubitSample` ($N = 2$), `fxebSample` equals $7 / 25 \ne 16 / 25 = \frac{2^1}{2}
\langle A, P \rangle$. -/
theorem erratum_fxebSample_cubeInner_ne :
    fxebSample oneQubitP oneQubitSample ≠
      ((2 : ℝ) ^ 1 / 2) * cubeInner (sampleCountsReal oneQubitSample) oneQubitP := by
  have hci : cubeInner (sampleCountsReal oneQubitSample) oneQubitP = 16 / 25 := by
    rw [cubeInner_def, cubeExpect_def, Fintype.card_fin, univ_boolCube_eq, sum_fin_one_bool,
      sampleCountsReal_def, sampleCountsReal_def, sampleCounts_oneQubitSample_false,
      sampleCounts_oneQubitSample_true, oneQubitP_false, oneQubitP_true]
    norm_num
  rw [fxebSample_eq_cubeInner_sub_one, hci]
  norm_num

/-- Top-degree Fourier normalization witness: on `oneQubitSample` ($n = 1$, $N = 2$),
$\widehat{A}([1]) = 1 \ne 2 = N_{\mathrm{even}} - N_{\mathrm{odd}}$ (due to the $2^{-n}$
inner-product factor). -/
theorem erratum_fourierCoeff_sampleCounts_top_ne :
    fourierCoeff (sampleCountsReal oneQubitSample) Finset.univ ≠
      (evenWeightSampleCount oneQubitSample : ℝ) -
        (oddWeightSampleCount oneQubitSample : ℝ) := by
  rw [fourierCoeff_sampleCountsReal_univ, evenWeightSampleCount_oneQubitSample,
    oddWeightSampleCount_oneQubitSample]
  norm_num

/-- Exact identity relating empirical sample mean and `cubeInner` on $\Omega_n$:
$\frac{1}{N} \sum_{j=1}^N g(z_j) = \frac{2^n}{N} \langle A, g \rangle$. -/
theorem sampleMean_eq_two_pow_div_mul_cubeInner {n N : ℕ} (g : (Fin n → Bool) → ℝ)
    (z : Fin N → (Fin n → Bool)) :
    (N : ℝ)⁻¹ * (∑ j : Fin N, g (z j)) =
      ((2 : ℝ) ^ n / (N : ℝ)) * cubeInner (sampleCountsReal z) g := by
  rw [sum_sample_eq_two_pow_mul_cubeInner, div_eq_inv_mul]
  ring

/-- General inequality between empirical sample mean and `cubeInner`: whenever $N \ge 1$,
$N \ne 2^n$, and the sample sum $\sum_j g(z_j) \ne 0$, the sample mean differs from
`cubeInner (sampleCountsReal z) g`. -/
theorem sampleMean_condReadoutDist_ne_cubeInner {n N : ℕ} (hN : N ≠ 0) (hne : N ≠ 2 ^ n)
    (g : (Fin n → Bool) → ℝ) (z : Fin N → (Fin n → Bool))
    (hg : ∑ j : Fin N, g (z j) ≠ 0) :
    (N : ℝ)⁻¹ * (∑ j : Fin N, g (z j)) ≠ cubeInner (sampleCountsReal z) g := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hN2 : (2 : ℝ) ^ n ≠ (N : ℝ) := by
    intro heq
    apply hne
    exact_mod_cast heq.symm
  intro hEq
  have h1 := sampleMean_eq_two_pow_div_mul_cubeInner g z
  rw [hEq] at h1
  have hci0 : cubeInner (sampleCountsReal z) g ≠ 0 := by
    intro hzero
    apply hg
    rw [sum_sample_eq_two_pow_mul_cubeInner, hzero, mul_zero]
  have hratio : (2 : ℝ) ^ n / (N : ℝ) = 1 := by
    have hmul : ((2 : ℝ) ^ n / (N : ℝ) - 1) * cubeInner (sampleCountsReal z) g = 0 := by
      linarith
    rcases mul_eq_zero.mp hmul with h | h
    · linarith
    · exact absurd h hci0
  rw [div_eq_one_iff_eq hNr] at hratio
  exact hN2 hratio

private lemma condReadoutDist_oneQubit_false :
    condReadoutDist (1 / 4) oneQubitP (fun _ ↦ false) = 9 / 25 := by
  rw [condReadoutDist_apply, noiseOp_fin_one_false, oneQubitP_false, oneQubitP_true]
  norm_num

private lemma unnormReadoutSignal_oneQubit_false :
    unnormReadoutSignal (1 / 4) oneQubitP (fun _ ↦ false) = 9 / 100 := by
  rw [unnormReadoutSignal_apply, noiseOp_fin_one_false, oneQubitP_false, oneQubitP_true]
  norm_num

/-- Two-step sample-mean counterexample for secondary readout signals: on `oneQubitP` ($n = 1$),
$q = 1 / 4$, and `oneQubitTripleSample` ($N = 3 \ne 2^1$), the empirical sample mean $9 / 25$
differs from `cubeInner (sampleCountsReal z) condReadoutDist` ($27 / 50$), which in turn differs
from `cubeInner (sampleCountsReal z) unnormReadoutSignal` ($27 / 200$). -/
theorem erratum_sampleMean_secondary_ne :
    ((3 : ℝ)⁻¹ * ∑ j : Fin 3, condReadoutDist (1 / 4) oneQubitP (oneQubitTripleSample j) ≠
        cubeInner (sampleCountsReal oneQubitTripleSample)
          (condReadoutDist (1 / 4) oneQubitP)) ∧
      (cubeInner (sampleCountsReal oneQubitTripleSample) (condReadoutDist (1 / 4) oneQubitP) ≠
        cubeInner (sampleCountsReal oneQubitTripleSample)
          (unnormReadoutSignal (1 / 4) oneQubitP)) := by
  have hmean : (3 : ℝ)⁻¹ *
      ∑ j : Fin 3, condReadoutDist (1 / 4) oneQubitP (oneQubitTripleSample j) = 9 / 25 := by
    simp_rw [oneQubitTripleSample_apply, condReadoutDist_oneQubit_false]
    norm_num
  have hci_cond : cubeInner (sampleCountsReal oneQubitTripleSample)
      (condReadoutDist (1 / 4) oneQubitP) = 27 / 50 := by
    rw [cubeInner_def, cubeExpect_def, Fintype.card_fin, univ_boolCube_eq, sum_fin_one_bool,
      sampleCountsReal_def, sampleCountsReal_def, sampleCounts_oneQubitTripleSample_false,
      sampleCounts_oneQubitTripleSample_true, condReadoutDist_oneQubit_false]
    norm_num
  have hci_unnorm : cubeInner (sampleCountsReal oneQubitTripleSample)
      (unnormReadoutSignal (1 / 4) oneQubitP) = 27 / 200 := by
    rw [cubeInner_def, cubeExpect_def, Fintype.card_fin, univ_boolCube_eq, sum_fin_one_bool,
      sampleCountsReal_def, sampleCountsReal_def, sampleCounts_oneQubitTripleSample_false,
      sampleCounts_oneQubitTripleSample_true, unnormReadoutSignal_oneQubit_false]
    norm_num
  rw [hmean, hci_cond, hci_unnorm]
  constructor <;> norm_num

/-- On `oneQubitSample` ($n = 1$, $N = 2$), the coincidence $N = 2^n$ makes the sample mean equal
`cubeInner (sampleCountsReal z) condReadoutDist` ($9 / 25$), yet the normalization factor between
`condReadoutDist` and `unnormReadoutSignal` still separates both from $9 / 100$. -/
theorem erratum_sampleMean_secondary_oneQubitSample_ne :
    ((2 : ℝ)⁻¹ * ∑ j : Fin 2, condReadoutDist (1 / 4) oneQubitP (oneQubitSample j) ≠
        cubeInner (sampleCountsReal oneQubitSample)
          (unnormReadoutSignal (1 / 4) oneQubitP)) ∧
      (cubeInner (sampleCountsReal oneQubitSample) (condReadoutDist (1 / 4) oneQubitP) ≠
        cubeInner (sampleCountsReal oneQubitSample)
          (unnormReadoutSignal (1 / 4) oneQubitP)) := by
  have hmean : (2 : ℝ)⁻¹ *
      ∑ j : Fin 2, condReadoutDist (1 / 4) oneQubitP (oneQubitSample j) = 9 / 25 := by
    simp_rw [oneQubitSample_apply, condReadoutDist_oneQubit_false]
    norm_num
  have hci_cond : cubeInner (sampleCountsReal oneQubitSample)
      (condReadoutDist (1 / 4) oneQubitP) = 9 / 25 := by
    rw [cubeInner_def, cubeExpect_def, Fintype.card_fin, univ_boolCube_eq, sum_fin_one_bool,
      sampleCountsReal_def, sampleCountsReal_def, sampleCounts_oneQubitSample_false,
      sampleCounts_oneQubitSample_true, condReadoutDist_oneQubit_false]
    norm_num
  have hci_unnorm : cubeInner (sampleCountsReal oneQubitSample)
      (unnormReadoutSignal (1 / 4) oneQubitP) = 9 / 100 := by
    rw [cubeInner_def, cubeExpect_def, Fintype.card_fin, univ_boolCube_eq, sum_fin_one_bool,
      sampleCountsReal_def, sampleCountsReal_def, sampleCounts_oneQubitSample_false,
      sampleCounts_oneQubitSample_true, unnormReadoutSignal_oneQubit_false]
    norm_num
  rw [hmean, hci_cond, hci_unnorm]
  constructor <;> norm_num

end Erratum3Normalizations

/-! ### Erratum 4: Finite-$n$ Bias of $U$ over Porter–Thomas Random Circuits (`main.tex:2703`) -/

section Erratum4PorterThomasBias

/-- Strict two-sided bound $0 < \mathbb{E}_{w \sim \mathrm{PT}}[\mathbb{E}[U]] < \phi$ for all
$n \ge 1$, $N \ge 1$, and $\phi \in (0, 1]$, quantifying the finite-qubit bias factor
$(2^n - 1) / (2^n + 1) \in (0, 1)$. -/
theorem erratum_estimatorU_porterThomas_pos_lt_general {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N)
    {φ : ℝ} (hφ0 : 0 < φ) (hφ1 : φ ≤ 1) :
    0 < ∫ w, (∫ counts, estimatorU (fun x ↦ ((ptCircuitSimplex n w).weights x : ℝ)) N counts
        ∂multinomialMeasure N (googleNoiseSimplex φ hφ0.le hφ1 (ptCircuitSimplex n w)))
        ∂porterThomasMeasure n ∧
      ∫ w, (∫ counts, estimatorU (fun x ↦ ((ptCircuitSimplex n w).weights x : ℝ)) N counts
        ∂multinomialMeasure N (googleNoiseSimplex φ hφ0.le hφ1 (ptCircuitSimplex n w)))
        ∂porterThomasMeasure n < φ := by
  have hN0 : N ≠ 0 := Nat.ne_of_gt hN
  rw [integral_porterThomas_integral_estimatorU hN0 hφ0.le hφ1]
  have h2ge : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
    calc
      (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.pow_le_pow_right (by omega) hn
  have hnum_pos : (0 : ℝ) < (2 : ℝ) ^ n - 1 := by linarith
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ n + 1 := by linarith
  have hfrac_pos : 0 < ((2 : ℝ) ^ n - 1) / ((2 : ℝ) ^ n + 1) := div_pos hnum_pos hden_pos
  have hfrac_lt : ((2 : ℝ) ^ n - 1) / ((2 : ℝ) ^ n + 1) < 1 := by
    rw [div_lt_one hden_pos]
    linarith
  exact ⟨mul_pos hfrac_pos hφ0, mul_lt_of_lt_one_left hφ0 hfrac_lt⟩

/-- General finite-$n$ Porter–Thomas bias of `estimatorU`: for every $n \ge 1$, $N \ge 1$, and
$\phi \in (0, 1]$, the Porter–Thomas random-circuit expectation of $U$ is strictly less than
$\phi$. -/
theorem erratum_estimatorU_porterThomas_ne_general {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N)
    {φ : ℝ} (hφ0 : 0 < φ) (hφ1 : φ ≤ 1) :
    ∫ w, (∫ counts, estimatorU (fun x ↦ ((ptCircuitSimplex n w).weights x : ℝ)) N counts
        ∂multinomialMeasure N (googleNoiseSimplex φ hφ0.le hφ1 (ptCircuitSimplex n w)))
        ∂porterThomasMeasure n ≠ φ :=
  (erratum_estimatorU_porterThomas_pos_lt_general hn hN hφ0 hφ1).2.ne

/-- Exact Porter–Thomas random-circuit expectation $1 / 6$ of $U$ at $n = 1$, $N = 2$,
$\phi = 1 / 2$. -/
theorem estimatorU_porterThomas_witness_eq :
    ∫ w, (∫ counts, estimatorU (fun x ↦ ((ptCircuitSimplex 1 w).weights x : ℝ)) 2 counts
        ∂multinomialMeasure 2 (googleNoiseSimplex (1 / 2) (by norm_num) (by norm_num)
          (ptCircuitSimplex 1 w)))
        ∂porterThomasMeasure 1 = 1 / 6 := by
  rw [integral_porterThomas_integral_estimatorU (by decide) (by norm_num) (by norm_num)]
  norm_num

/-- One-qubit Porter–Thomas bias witness for $U$: at $n = 1$, $N = 2$, $\phi = 1 / 2$, the
Porter–Thomas random-circuit expectation of $U$ equals $1 / 6 \ne 1 / 2$. -/
theorem erratum_estimatorU_porterThomas_witness :
    ∫ w, (∫ counts, estimatorU (fun x ↦ ((ptCircuitSimplex 1 w).weights x : ℝ)) 2 counts
        ∂multinomialMeasure 2 (googleNoiseSimplex (1 / 2) (by norm_num) (by norm_num)
          (ptCircuitSimplex 1 w)))
        ∂porterThomasMeasure 1 ≠ 1 / 2 := by
  rw [estimatorU_porterThomas_witness_eq]
  norm_num

/-- Exact Porter–Thomas unbiasedness at $n = 1$, $N = 2$, $\phi = 1 / 2$ after rescaling $U$ by
$(2^n + 1) / (2^n - 1) = 3$: $\mathbb{E}[3 U] = 1 / 2$. -/
theorem repair_rescaled_estimatorU_porterThomas_witness :
    ∫ w, (∫ counts, (((2 : ℝ) ^ 1 + 1) / ((2 : ℝ) ^ 1 - 1)) *
        estimatorU (fun x ↦ ((ptCircuitSimplex 1 w).weights x : ℝ)) 2 counts
        ∂multinomialMeasure 2 (googleNoiseSimplex (1 / 2) (by norm_num) (by norm_num)
          (ptCircuitSimplex 1 w)))
        ∂porterThomasMeasure 1 = 1 / 2 :=
  integral_porterThomas_integral_rescaled_estimatorU (n := 1) (N := 2) le_rfl (by decide)
    (by norm_num) (by norm_num)

/-- Contrasting exact Porter–Thomas unbiasedness of $T^2$ at $n = 1$, $N = 2$, $\phi = 1 / 2$:
$\mathbb{E}[T^2] = (1 / 2)^2$. -/
theorem repair_estimatorTSq_porterThomas_witness :
    ∫ w, (∫ counts, estimatorTSq 1 2 counts
        ∂multinomialMeasure 2 (googleNoiseSimplex (1 / 2) (by norm_num) (by norm_num)
          (ptCircuitSimplex 1 w)))
        ∂porterThomasMeasure 1 = (1 / 2 : ℝ) ^ 2 :=
  integral_porterThomas_integral_estimatorTSq (n := 1) (N := 2) le_rfl (by decide)
    (by norm_num) (by norm_num)

end Erratum4PorterThomasBias

end Papers.arxiv_2404_00935
