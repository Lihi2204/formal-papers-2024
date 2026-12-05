module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddhant Dutta, Nouhaila Innan, Sadok Ben
   Yahia, Muhammad Shafique, David Esteban Bernal Neira, "MQFL-FHE: Multimodal Quantum Federated
   Learning Framework with Fully Homomorphic Encryption", arXiv:2412.01858,
   https://arxiv.org/abs/2412.01858, DOI: https://doi.org/10.1109/IJCNN64981.2025.11228914.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Papers.arxiv_2412_01858.QuantumCircuits
public import TauCeti.RingTheory.Cyclotomic.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# CKKS Cyclotomic Ring Arithmetic, Homomorphic Encryption, and Weighted FedAvg

Formalizes the CKKS cyclotomic polynomial ring, RLWE homomorphic addition / multiplication /
relinearization, uniform FedAvg, and sample-weighted MQFL-FHE aggregation of `arXiv:2412.01858`
(Section 3 `main.tex:122–129`; Section 4.1 Eqs. (1)–(2), (4) `main.tex:146–161`; Section 4.2
Algorithm 1 & Eqs. (7), (9) `main.tex:176–237`) on canonical `Mathlib`, `TauCeti.Cyclotomic`, and
`Cslib.Quantum` carriers under standard Lean axioms.

## Main definitions

* `ckksPolyDegree`, `ckksCyclotomicOrder`, `ckksModulusBitSizes`, `ckksScalingFactor`: the
  paper's concrete CKKS configuration (`N = 8192 = 2^13`, bit sizes `[60, 40, 40, 60]`, scale
  `2^40`, `main.tex:154`).
* `CKKSCiphertext`, `CKKSTripleCiphertext`: two-component RLWE ciphertexts and three-component
  expanded product ciphertexts over `TauCeti.Cyclotomic e` (`main.tex:126`).
* `CKKSCiphertext.add`, `CKKSCiphertext.mulRaw`, `CKKSTripleCiphertext.relinearize`,
  `CKKSCiphertext.decryptRing`, `CKKSCiphertext.decryptComplex`: exact ring-level homomorphic
  addition, three-component multiplication, two-component relinearization, and complex decryption.
* `fedAvg`, `totalSamples`, `clientWeight`, `weightedFedAvg`: uniform FedAvg (§3 `main.tex:124`,
  Eq. (4) `main.tex:160`) and sample-weighted MQFL-FHE server aggregation (Algorithm 1 lines
  201–206, Eq. (9) `main.tex:233–236`).
* `noisyAggregationRound`: multi-round communication recurrence modeling Algorithm 1 line 218.

## Main results

* `cyclotomic_two_pow_succ`, `ckks_paper_params`: proves `Φ_{2^{k+1}}(X) = X^{2^k} + 1` in `ℤ[X]`
  (in particular `Φ_{16384}(X) = X^{8192} + 1`), modulus bit sum `200`, and positive scale `2^40`.
* `CKKSCiphertext.decryptRing_add`, `CKKSCiphertext.decryptComplex_add`,
  `CKKSCiphertext.decryptRing_mulRaw`, `CKKSTripleCiphertext.decryptRing_relinearize`: exact
  algebraic homomorphic correctness and explicit cross-term + relinearization noise propagation
  (`main.tex:126, 128`).
* `ckks_homomorphic_sum_eq_coeff_sum`, `eq2_substitution_ne_homomorphic_sum`: formalization note
  with compiling witness for Eq. (2) (`main.tex:152`).
* `clientWeight_nonneg`, `sum_clientWeight_eq_one`, `weightedFedAvg_uniform`,
  `norm_weightedFedAvg_error_le_weighted_avg`, `norm_weightedFedAvg_error_le_sup`,
  `norm_fedAvg_error_le`: exact convex-combination weights and noise non-amplification bounds for
  encrypted FedAvg and Algorithm 1 weighted aggregation.
* `fedAvg_ne_sum_witness`: formalization note witness documenting the omitted `1 / K` factor in
  `main.tex:128` relative to `main.tex:124`.
* `noisyAggregationRound_drift_le`: linear-in-rounds `R * B` upper bound on classical additive
  multi-round FHE drift.
* `mqfl_fhe_pqc_end_to_end_stability`: end-to-end MQFL-FHE stability bound combining Algorithm 1
  encrypted weighted FedAvg of PQC parameters with the Eq. (6) PQC perturbation and global
  unitary confinement bounds.
-/

public section

namespace Papers.arxiv_2412_01858

open Polynomial

/-! ### 1. CKKS cyclotomic polynomial ring `ℤ[X] / (X^n + 1)` (`main.tex:146–154`) -/

/-- For every power of two `n = 2^k`, the `(2n)`-th cyclotomic polynomial over `ℤ` is
`Φ_{2^{k+1}}(X) = X^{2^k} + 1`, so `TauCeti.Cyclotomic (2 ^ (k + 1))` realizes the CKKS ring
`ℤ[X] / (X^{2^k} + 1)`. -/
theorem cyclotomic_two_pow_succ (k : ℕ) :
    Polynomial.cyclotomic (2 ^ (k + 1)) ℤ = Polynomial.X ^ (2 ^ k) + 1 := by
  rw [Polynomial.cyclotomic_prime_pow_eq_geom_sum Nat.prime_two, Finset.sum_range_succ,
    Finset.sum_range_one, pow_zero, pow_one, add_comm]

/-- Polynomial modulus degree `n = 8192 = 2^13` used in Section 4.1 (`main.tex:154`). -/
def ckksPolyDegree : ℕ := 8192

/-- Cyclotomic order `2n = 16384 = 2^14` corresponding to `X^{8192} + 1 = Φ_{16384}(X)`. -/
def ckksCyclotomicOrder : ℕ := 2 * ckksPolyDegree

/-- Coefficient modulus prime bit sizes `[60, 40, 40, 60]` specified in Section 4.1
(`main.tex:154`). -/
def ckksModulusBitSizes : List ℕ := [60, 40, 40, 60]

/-- Global fixed-point scaling factor `Δ = 2^40` specified in Section 4.1 (`main.tex:154`). -/
def ckksScalingFactor : ℝ := (2 : ℝ) ^ (40 : ℕ)

/-- Verification of the Section 4.1 CKKS configuration (`main.tex:154`):
`Φ_{16384}(X) = X^{8192} + 1`, prime modulus bit sizes sum to `200`, and `Δ = 2^40 > 0`. -/
theorem ckks_paper_params :
    Polynomial.cyclotomic ckksCyclotomicOrder ℤ = Polynomial.X ^ ckksPolyDegree + 1 ∧
      ckksModulusBitSizes.sum = 200 ∧ 0 < ckksScalingFactor := by
  refine ⟨?_, by decide, by unfold ckksScalingFactor; positivity⟩
  have h1 : ckksCyclotomicOrder = 2 ^ (13 + 1) := by decide
  have h2 : ckksPolyDegree = 2 ^ 13 := by decide
  rw [h1, h2]
  exact cyclotomic_two_pow_succ 13

/-! ### 2. Two-component CKKS/RLWE ciphertexts, 3-component multiplication & relinearization -/

/-- Two-component CKKS / RLWE ciphertext `(c₀, c₁)` over the exact cyclotomic ring
`TauCeti.Cyclotomic e` (`main.tex:126, 148`). -/
@[ext]
structure CKKSCiphertext (e : ℕ) where
  /-- Constant polynomial component `c₀`. -/
  c0 : TauCeti.Cyclotomic e
  /-- Secret-key-coupled polynomial component `c₁`. -/
  c1 : TauCeti.Cyclotomic e

/-- Three-component expanded product ciphertext `(d₀, d₁, d₂)` produced by homomorphic
multiplication before relinearization (`main.tex:126`). -/
@[ext]
structure CKKSTripleCiphertext (e : ℕ) where
  /-- Constant component `d₀`. -/
  d0 : TauCeti.Cyclotomic e
  /-- Linear component `d₁`. -/
  d1 : TauCeti.Cyclotomic e
  /-- Quadratic component `d₂`. -/
  d2 : TauCeti.Cyclotomic e

namespace CKKSCiphertext

variable {e : ℕ}

/-- Zero ciphertext `(0, 0)`. -/
def zero : CKKSCiphertext e := ⟨0, 0⟩

/-- Homomorphic ciphertext addition `(c₀, c₁) + (c'₀, c'₁) = (c₀ + c'₀, c₁ + c'₁)`
(`main.tex:126`). -/
def add (ct₁ ct₂ : CKKSCiphertext e) : CKKSCiphertext e :=
  ⟨ct₁.c0 + ct₂.c0, ct₁.c1 + ct₂.c1⟩

/-- Homomorphic integer-plaintext scalar multiplication `a • (c₀, c₁) = (a • c₀, a • c₁)`. -/
def smulInt (a : ℤ) (ct : CKKSCiphertext e) : CKKSCiphertext e :=
  ⟨a • ct.c0, a • ct.c1⟩

/-- Raw homomorphic multiplication expanding two 2-component ciphertexts into a 3-component
ciphertext `(c₀ c'₀, c₀ c'₁ + c₁ c'₀, c₁ c'₁)` (`main.tex:126`). -/
def mulRaw (ct₁ ct₂ : CKKSCiphertext e) : CKKSTripleCiphertext e :=
  ⟨ct₁.c0 * ct₂.c0, ct₁.c0 * ct₂.c1 + ct₁.c1 * ct₂.c0, ct₁.c1 * ct₂.c1⟩

/-- Ring-level linear decryption `Dec_s(c₀, c₁) = c₀ + c₁ · s ∈ ℤ[X]/(Φ_e)`. -/
def decryptRing (s : TauCeti.Cyclotomic e) (ct : CKKSCiphertext e) : TauCeti.Cyclotomic e :=
  ct.c0 + ct.c1 * s

/-- Linear decryption of an explicit ciphertext pair `⟨c₀, c₁⟩`. -/
theorem decryptRing_mk (s c0 c1 : TauCeti.Cyclotomic e) :
    (CKKSCiphertext.mk c0 c1).decryptRing s = c0 + c1 * s :=
  (rfl)

/-- Complex-slot approximate decryption `Δ⁻¹ · σ(c₀ + c₁ · s) ∈ ℂ` via
`TauCeti.Cyclotomic.complexEmbedding` (`main.tex:126, 148, 154`). -/
noncomputable def decryptComplex [NeZero e] (Δ : ℝ) (s : TauCeti.Cyclotomic e)
    (ct : CKKSCiphertext e) : ℂ :=
  ((Δ : ℂ)⁻¹) * TauCeti.Cyclotomic.complexEmbedding (ct.decryptRing s)

/-- Homomorphic addition is exact at the ring decryption level (`main.tex:126`):
`Dec_s(ct₁ + ct₂) = Dec_s(ct₁) + Dec_s(ct₂)`. -/
theorem decryptRing_add (s : TauCeti.Cyclotomic e) (ct₁ ct₂ : CKKSCiphertext e) :
    (ct₁.add ct₂).decryptRing s = ct₁.decryptRing s + ct₂.decryptRing s := by
  simp only [add, decryptRing]
  ring

/-- Homomorphic addition is exact under complex-slot CKKS decryption (`main.tex:126`):
`Dec_ℂ(ct₁ + ct₂) = Dec_ℂ(ct₁) + Dec_ℂ(ct₂)`. -/
theorem decryptComplex_add [NeZero e] (Δ : ℝ) (s : TauCeti.Cyclotomic e)
    (ct₁ ct₂ : CKKSCiphertext e) :
    (ct₁.add ct₂).decryptComplex Δ s = ct₁.decryptComplex Δ s + ct₂.decryptComplex Δ s := by
  simp only [decryptComplex, decryptRing_add, map_add, mul_add]

/-- Homomorphic integer scalar multiplication commutes with ring decryption. -/
theorem decryptRing_smulInt (s : TauCeti.Cyclotomic e) (a : ℤ) (ct : CKKSCiphertext e) :
    (ct.smulInt a).decryptRing s = a • ct.decryptRing s := by
  simp only [smulInt, decryptRing, smul_add, smul_mul_assoc]

/-- Exact error-propagation formula for homomorphic addition of two noisy CKKS ciphertexts:
if `Dec_ℂ(ct_i) = w_i + e_i`, then `Dec_ℂ(ct₁ + ct₂) = (w₁ + w₂) + (e₁ + e₂)` (`main.tex:126`). -/
theorem decryptComplex_add_error [NeZero e] (Δ : ℝ) (s : TauCeti.Cyclotomic e)
    (ct₁ ct₂ : CKKSCiphertext e) (w₁ w₂ e₁ e₂ : ℂ)
    (h₁ : ct₁.decryptComplex Δ s = w₁ + e₁) (h₂ : ct₂.decryptComplex Δ s = w₂ + e₂) :
    (ct₁.add ct₂).decryptComplex Δ s = (w₁ + w₂) + (e₁ + e₂) := by
  rw [decryptComplex_add, h₁, h₂]
  ring

end CKKSCiphertext

namespace CKKSTripleCiphertext

variable {e : ℕ}

/-- Exact 3-component ring decryption of an expanded product ciphertext (`main.tex:126`). -/
def decryptRing (s : TauCeti.Cyclotomic e) (t : CKKSTripleCiphertext e) : TauCeti.Cyclotomic e :=
  t.d0 + t.d1 * s + t.d2 * s ^ 2

/-- Relinearization `Relin(d₀, d₁, d₂) = (d₀ + d₂ r₀, d₁ + d₂ r₁)` reducing a 3-component product
ciphertext back to 2 components using a relinearization key `rk = (r₀, r₁)` (`main.tex:126`). -/
def relinearize (rk : CKKSCiphertext e) (t : CKKSTripleCiphertext e) : CKKSCiphertext e :=
  ⟨t.d0 + t.d2 * rk.c0, t.d1 + t.d2 * rk.c1⟩

end CKKSTripleCiphertext

namespace CKKSCiphertext

variable {e : ℕ}

/-- Exact ring identity for 3-component homomorphic multiplication (`main.tex:126`):
`Dec_s(mulRaw ct₁ ct₂) = Dec_s(ct₁) * Dec_s(ct₂)`. -/
theorem decryptRing_mulRaw (s : TauCeti.Cyclotomic e) (ct₁ ct₂ : CKKSCiphertext e) :
    (ct₁.mulRaw ct₂).decryptRing s = ct₁.decryptRing s * ct₂.decryptRing s := by
  simp only [mulRaw, CKKSTripleCiphertext.decryptRing, decryptRing]
  ring

/-- Exact ring decryption and noise accumulation under relinearized homomorphic multiplication
(`main.tex:126, 128`): if `Dec_s(ct_i) = m_i + e_i` and `Dec_s(rk) = s² + e_rk`, then
`Dec_s(Relin(ct₁ · ct₂)) = m₁ m₂ + (m₁ e₂ + m₂ e₁ + e₁ e₂ + c₁ c'₁ e_rk)`. -/
theorem decryptRing_relinearize_mulRaw (s : TauCeti.Cyclotomic e)
    (ct₁ ct₂ rk : CKKSCiphertext e) (m₁ m₂ e₁ e₂ e_rk : TauCeti.Cyclotomic e)
    (h₁ : ct₁.decryptRing s = m₁ + e₁) (h₂ : ct₂.decryptRing s = m₂ + e₂)
    (hrk : rk.decryptRing s = s ^ 2 + e_rk) :
    ((ct₁.mulRaw ct₂).relinearize rk).decryptRing s =
      m₁ * m₂ + (m₁ * e₂ + m₂ * e₁ + e₁ * e₂ + ct₁.c1 * ct₂.c1 * e_rk) := by
  have hrel : ((ct₁.mulRaw ct₂).relinearize rk).decryptRing s =
      (ct₁.mulRaw ct₂).decryptRing s + ct₁.c1 * ct₂.c1 * (rk.decryptRing s - s ^ 2) := by
    simp only [mulRaw, CKKSTripleCiphertext.relinearize, CKKSTripleCiphertext.decryptRing,
      decryptRing]
    ring
  rw [hrel, decryptRing_mulRaw, h₁, h₂, hrk]
  ring

end CKKSCiphertext

/-! ### 3. Formalization note on Eq. (1)–(2) (`main.tex:148, 152`) -/

/-- Exact homomorphic sum of `M` Eq. (1) polynomial encodings `∑_{j=0}^N c_{i,j} X^j + E_i`
evaluated at a fixed root of unity `X`: coefficients sum termwise at the same evaluation point `X`,
while errors add as `∑_i E_i`. -/
theorem ckks_homomorphic_sum_eq_coeff_sum {M N : ℕ} (c : Fin M → Fin (N + 1) → ℂ)
    (X : ℂ) (E : Fin M → ℂ) :
    (∑ i : Fin M, ((∑ j : Fin (N + 1), c i j * X ^ (j : ℕ)) + E i)) =
      (∑ j : Fin (N + 1), (∑ i : Fin M, c i j) * X ^ (j : ℕ)) + ∑ i : Fin M, E i := by
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]

/-- **Formalization note witness on Eq. (2) (`main.tex:152`)**:
substituting `∑_i g_i` for the root of unity `X` in `∑_{j=0}^N c_j (∑_i g_i)^j` (with `E = E' = 0`)
does not equal the sum of Eq. (1) evaluations `∑_i ∑_{j=0}^N c_j X^j` in general. Concretely, for
`M = 2`, `N = 2`, `c = ![1, 1, 1]`, `X = 1`, `g = ![1, 1]`: the true homomorphic sum is `6`, while
`∑_{j=0}^2 c_j (g₀ + g₁)^j = 1 + 2 + 4 = 7 ≠ 6`. -/
theorem eq2_substitution_ne_homomorphic_sum :
    let c : Fin 3 → ℂ := ![1, 1, 1]
    let g : Fin 2 → ℂ := ![1, 1]
    let X : ℂ := 1
    (∑ _i : Fin 2, ∑ j : Fin 3, c j * X ^ (j : ℕ)) ≠
      ∑ j : Fin 3, c j * (∑ i : Fin 2, g i) ^ (j : ℕ) := by
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, pow_zero, pow_one, one_mul]
  norm_num

/-! ### 4. Federated Averaging (§3, Eq. (4)) and Algorithm 1 Weighted Aggregation (Eq. (9)) -/

section FedAvg

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Uniform FedAvg global aggregation `w_global = (1 / K) ∑_{k=1}^K w_k` (§3 `main.tex:124`,
Eq. (4) `main.tex:160`). -/
noncomputable def fedAvg {K : ℕ} (w : Fin K → V) : V :=
  ((K : ℝ)⁻¹) • ∑ k : Fin K, w k

/-- Total sample count `n_total = ∑_{k=1}^N n_k` (Algorithm 1 line 202, `main.tex:202`). -/
def totalSamples {N : ℕ} (n : Fin N → ℕ) : ℕ :=
  ∑ k : Fin N, n k

/-- `totalSamples n > 0` whenever some client holds at least one sample. -/
theorem totalSamples_pos {N : ℕ} {n : Fin N → ℕ} {k : Fin N} (hk : 0 < n k) :
    0 < totalSamples n :=
  lt_of_lt_of_le hk (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k))

/-- Sample-proportional client weight `n_k / n_total` (Algorithm 1 line 205, Eq. (9)
`main.tex:205, 234`). -/
noncomputable def clientWeight {N : ℕ} (n : Fin N → ℕ) (k : Fin N) : ℝ :=
  (n k : ℝ) / (totalSamples n : ℝ)

/-- Weighted MQFL-FHE aggregation `S = ∑_{k=1}^N (n_k / n_total) • w_k` (Algorithm 1 lines
201–206, Eq. (9) `main.tex:233–236`). -/
noncomputable def weightedFedAvg {N : ℕ} (n : Fin N → ℕ) (w : Fin N → V) : V :=
  ∑ k : Fin N, clientWeight n k • w k

/-- Every client aggregation weight is nonnegative. -/
theorem clientWeight_nonneg {N : ℕ} (n : Fin N → ℕ) (k : Fin N) :
    0 ≤ clientWeight n k := by
  unfold clientWeight
  positivity

/-- Client weights form a probability simplex (`∑_k n_k / n_total = 1`) whenever `n_total > 0`. -/
theorem sum_clientWeight_eq_one {N : ℕ} {n : Fin N → ℕ} (htot : 0 < totalSamples n) :
    ∑ k : Fin N, clientWeight n k = 1 := by
  have hpos : (0 : ℝ) < (totalSamples n : ℝ) := by exact_mod_cast htot
  simp only [clientWeight, ← Finset.sum_div]
  have hnum : (∑ k : Fin N, (n k : ℝ)) = (totalSamples n : ℝ) := by
    unfold totalSamples
    push_cast
    rfl
  rw [hnum, div_self hpos.ne']

/-- Aggregating identical client models returns that same model (`n_total > 0`). -/
theorem weightedFedAvg_const {N : ℕ} {n : Fin N → ℕ} (htot : 0 < totalSamples n) (v : V) :
    weightedFedAvg n (fun _ => v) = v := by
  rw [weightedFedAvg, ← Finset.sum_smul, sum_clientWeight_eq_one htot, one_smul]

/-- When all `N > 0` clients hold the same positive sample count `c > 0`, Algorithm 1 weighted
aggregation reduces identically to uniform FedAvg (§3, Eq. (4)). -/
theorem weightedFedAvg_uniform {N c : ℕ} (hN : 0 < N) (hc : 0 < c) (w : Fin N → V) :
    weightedFedAvg (fun _ => c) w = fedAvg w := by
  have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hc_ne : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  have hwt (k : Fin N) : clientWeight (fun _ => c) k = (N : ℝ)⁻¹ := by
    simp only [clientWeight, totalSamples, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Nat.cast_mul]
    rw [div_eq_iff (mul_ne_zero hN_ne hc_ne)]
    field_simp [hN_ne]
  simp only [weightedFedAvg, hwt, ← Finset.smul_sum, fedAvg]

/-- Linearity of Algorithm 1 weighted aggregation on decrypted noisy updates:
if `w_dec k = w k + e k`, then `weightedFedAvg n w_dec - weightedFedAvg n w = weightedFedAvg n e`.
-/
theorem weightedFedAvg_error_eq {N : ℕ} (n : Fin N → ℕ) (w e : Fin N → V) :
    weightedFedAvg n (fun k => w k + e k) - weightedFedAvg n w = weightedFedAvg n e := by
  simp only [weightedFedAvg, smul_add, Finset.sum_add_distrib, add_sub_cancel_left]

/-- Weighted triangle-inequality error bound for Algorithm 1 encrypted aggregation:
`‖S_dec - S_ideal‖ ≤ ∑_{k=1}^N (n_k / n_total) ‖e_k‖`. -/
theorem norm_weightedFedAvg_error_le_weighted_avg {N : ℕ} (n : Fin N → ℕ) (w e : Fin N → V) :
    ‖weightedFedAvg n (fun k => w k + e k) - weightedFedAvg n w‖ ≤
      ∑ k : Fin N, clientWeight n k * ‖e k‖ := by
  rw [weightedFedAvg_error_eq, weightedFedAvg]
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun k _ => ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (clientWeight_nonneg n k)]

/-- Worst-case noise non-amplification under Algorithm 1 weighted aggregation (Eq. (9)):
if `n_total > 0` and every client's decryption error satisfies `‖e_k‖ ≤ B`, then the aggregated
global decryption error also satisfies `‖S_dec - S_ideal‖ ≤ B`. -/
theorem norm_weightedFedAvg_error_le_sup {N : ℕ} {n : Fin N → ℕ} (htot : 0 < totalSamples n)
    (w e : Fin N → V) {B : ℝ} (hB : ∀ k : Fin N, ‖e k‖ ≤ B) :
    ‖weightedFedAvg n (fun k => w k + e k) - weightedFedAvg n w‖ ≤ B := by
  calc ‖weightedFedAvg n (fun k => w k + e k) - weightedFedAvg n w‖
      ≤ ∑ k : Fin N, clientWeight n k * ‖e k‖ := norm_weightedFedAvg_error_le_weighted_avg n w e
    _ ≤ ∑ k : Fin N, clientWeight n k * B := by
        refine Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (hB k) (clientWeight_nonneg n k)
    _ = (∑ k : Fin N, clientWeight n k) * B := (Finset.sum_mul _ _ _).symm
    _ = B := by rw [sum_clientWeight_eq_one htot, one_mul]

/-- Worst-case noise non-amplification under uniform FedAvg (§3 `main.tex:124`, Eq. (4)):
if `K > 0` and every client's decryption error satisfies `‖e_k‖ ≤ B`, then
`‖fedAvg (w + e) - fedAvg w‖ ≤ B`. -/
theorem norm_fedAvg_error_le {K : ℕ} (hK : 0 < K) (w e : Fin K → V) {B : ℝ}
    (hB : ∀ k : Fin K, ‖e k‖ ≤ B) :
    ‖fedAvg (fun k => w k + e k) - fedAvg w‖ ≤ B := by
  have htot : 0 < totalSamples (fun _ : Fin K => (1 : ℕ)) := by
    simpa [totalSamples] using hK
  rw [← weightedFedAvg_uniform hK Nat.one_pos, ← weightedFedAvg_uniform hK Nat.one_pos]
  exact norm_weightedFedAvg_error_le_sup htot w e hB

/-- **Formalization note witness on §3 (`main.tex:124` vs. `main.tex:128`)**:
for `K = 2` clients with `w₁ = w₂ = 1`, uniform FedAvg gives `fedAvg ![1, 1] = 1`, whereas the
unscaled sum written in `main.tex:128` (`w₁ + ⋯ + w_K`) gives `2 ≠ 1`. -/
theorem fedAvg_ne_sum_witness :
    fedAvg (![(1 : ℝ), 1]) = 1 ∧ (∑ k : Fin 2, (![(1 : ℝ), 1]) k) = 2 ∧
      fedAvg (![(1 : ℝ), 1]) ≠ ∑ k : Fin 2, (![(1 : ℝ), 1]) k := by
  simp only [fedAvg, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
  norm_num

end FedAvg

/-! ### 5. Multi-round Algorithm 1 drift accumulation (`main.tex:128, 218`) -/

section Drift

variable {V : Type*} [NormedAddCommGroup V]

/-- Additive multi-round communication evolution (`main.tex:218`): starting from `w₀`, round `r`
adds ideal update `Δ_r` plus FHE aggregation error `err_r`. -/
def noisyAggregationRound (w₀ : V) (Δ err : ℕ → V) : ℕ → V
  | 0 => w₀
  | r + 1 => noisyAggregationRound w₀ Δ err r + Δ r + err r

/-- After `R` communication rounds, additive FHE errors accumulate linearly:
if `‖err r‖ ≤ B` for every `r < R`, then the deviation between noisy and ideal trajectories is at
most `R * B` (quantifying classical FHE noise growth in `main.tex:128, 452`). -/
theorem noisyAggregationRound_drift_le (w₀ : V) (Δ err : ℕ → V) {B : ℝ} (R : ℕ)
    (herr : ∀ r < R, ‖err r‖ ≤ B) :
    ‖noisyAggregationRound w₀ Δ err R - noisyAggregationRound w₀ Δ (fun _ => 0) R‖ ≤
      (R : ℝ) * B := by
  induction R with
  | zero =>
      simp [noisyAggregationRound]
  | succ r ih =>
      have hprev := ih (fun k hk => herr k (Nat.lt_succ_of_lt hk))
      have hcur : ‖err r‖ ≤ B := herr r (Nat.lt_succ_self r)
      have hdiff :
          noisyAggregationRound w₀ Δ err (r + 1) -
              noisyAggregationRound w₀ Δ (fun _ => 0) (r + 1) =
            (noisyAggregationRound w₀ Δ err r - noisyAggregationRound w₀ Δ (fun _ => 0) r) +
              err r := by
        simp only [noisyAggregationRound, add_zero]
        abel
      rw [hdiff, Nat.cast_succ, add_mul, one_mul]
      calc ‖(noisyAggregationRound w₀ Δ err r - noisyAggregationRound w₀ Δ (fun _ => 0) r) +
              err r‖
          ≤ ‖noisyAggregationRound w₀ Δ err r - noisyAggregationRound w₀ Δ (fun _ => 0) r‖ +
              ‖err r‖ := norm_add_le _ _
        _ ≤ (r : ℝ) * B + B := add_le_add hprev hcur

end Drift

/-! ### 6. End-to-end MQFL-FHE PQC stability (Algorithm 1 + Eq. (6) + Appendix A) -/

/-- **End-to-end MQFL-FHE PQC stability theorem**:
let `N` clients hold local `L`-layer, `n`-qubit PQC parameter tables `θ_k` with sample counts
`n_k` (`n_total > 0`), and suppose CKKS encryption/decryption perturbs each client's parameter
`θ_k l i` by `e_k l i` with `|e_k l i| ≤ ε`. Let `θ_ideal` and `θ_dec` be the ideal and decrypted
Algorithm 1 sample-weighted global PQC parameter tables. Then for every quantum state
`ψ : Cslib.Quantum.Qubits n`, the decrypted global PQC output `M(θ_dec) |ψ⟩` satisfies both:
1. the sharp `L¹` bound `‖M(θ_dec) |ψ⟩ - M(θ_ideal) |ψ⟩‖ ≤ ((L * n : ℝ) * ε / 2) * ‖|ψ⟩‖`, and
2. global unitary confinement `‖M(θ_dec) |ψ⟩ - M(θ_ideal) |ψ⟩‖ ≤ 2 * ‖|ψ⟩‖`. -/
theorem mqfl_fhe_pqc_end_to_end_stability {N L n : ℕ} {samples : Fin N → ℕ}
    (htot : 0 < totalSamples samples) (θ e : Fin N → Fin L → Fin n → ℝ) {ε : ℝ}
    (hε : ∀ k l i, |e k l i| ≤ ε) (ψ : Cslib.Quantum.Qubits n) :
    let θ_ideal : Fin L → Fin n → ℝ := fun l i => weightedFedAvg samples (fun k => θ k l i)
    let θ_dec : Fin L → Fin n → ℝ :=
      fun l i => weightedFedAvg samples (fun k => θ k l i + e k l i)
    ‖Cslib.Quantum.Circuit.eval (pqcCircuit θ_dec) ψ -
        Cslib.Quantum.Circuit.eval (pqcCircuit θ_ideal) ψ‖ ≤
        (((L * n : ℕ) : ℝ) * ε / 2) * ‖ψ‖ ∧
      ‖Cslib.Quantum.Circuit.eval (pqcCircuit θ_dec) ψ -
        Cslib.Quantum.Circuit.eval (pqcCircuit θ_ideal) ψ‖ ≤ 2 * ‖ψ‖ := by
  intro θ_ideal θ_dec
  refine ⟨?_, pqcCircuit_param_perturbation_le_two_norm θ_ideal θ_dec ψ⟩
  refine (pqcCircuit_param_perturbation_l1_bound θ_ideal θ_dec ψ).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg ψ)
  have hcoord (l : Fin L) (i : Fin n) : |θ_dec l i - θ_ideal l i| ≤ ε := by
    have hbound := norm_weightedFedAvg_error_le_sup htot (fun k => θ k l i) (fun k => e k l i)
      (B := ε) (fun k => by simpa [Real.norm_eq_abs] using hε k l i)
    simpa [θ_dec, θ_ideal, Real.norm_eq_abs] using hbound
  have hsum : (∑ l : Fin L, ∑ i : Fin n, |θ_dec l i - θ_ideal l i|) ≤ ((L * n : ℕ) : ℝ) * ε := by
    calc (∑ l : Fin L, ∑ i : Fin n, |θ_dec l i - θ_ideal l i|)
        ≤ ∑ _l : Fin L, ∑ _i : Fin n, ε :=
          Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun i _ => hcoord l i
      _ = ((L * n : ℕ) : ℝ) * ε := by
          simp [Nat.cast_mul, mul_assoc]
  linarith

end Papers.arxiv_2412_01858
