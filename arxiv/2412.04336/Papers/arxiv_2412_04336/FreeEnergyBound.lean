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

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Powerset

/-!
# Restricted Free-Energy Upper Bound and Supercritical Slice Negativity

Binomial entropy counting estimate, Gaussian slice-field maximum MGF bound, temperature
differentiation under the Gaussian expectation, iterated $\limsup$ upper bound on the
magnetization-restricted free energy, and strict negativity in the supercritical regime for
Christian Brennecke and Adrien Schertzer, *On the Replica Symmetry of a Variant of the
Sherrington-Kirkpatrick Spin Glass* (`main.tex`, lines 209–275).

## Main declarations

- `Papers.arxiv_2412_04336.natChoose_le_exp_bolthausenBinaryEntropy`,
  `Papers.arxiv_2412_04336.card_bolthausenMagFiber_eq_choose`.
- `Papers.arxiv_2412_04336.bolthausenSliceField`,
  `Papers.arxiv_2412_04336.bolthausenSliceMax`,
  `Papers.arxiv_2412_04336.integral_bolthausenSliceField_sq`,
  `Papers.arxiv_2412_04336.integral_bolthausenSliceMax_div_sqrt_le`.
- `Papers.arxiv_2412_04336.hasDerivAt_bolthausenRestrictedFreeEnergy`,
  `Papers.arxiv_2412_04336.deriv_bolthausenRestrictedFreeEnergy_le`,
  `Papers.arxiv_2412_04336.bolthausenRestrictedFreeEnergy_nonpos`,
  `Papers.arxiv_2412_04336.limsup_limsup_bolthausenRestrictedFreeEnergy_le_of_nonneg`,
  `Papers.arxiv_2412_04336.limsup_limsup_bolthausenRestrictedFreeEnergy_le`,
  `Papers.arxiv_2412_04336.eventually_limsup_bolthausenRestrictedFreeEnergy_lt_zero`.

## Source correspondence

In `main.tex` (`arXiv:2412.04336`):
- Lines 218–226: `bolthausenSliceField`, `bolthausenSliceMax`,
  `hasDerivAt_bolthausenRestrictedFreeEnergy`, `deriv_bolthausenRestrictedFreeEnergy_le`.
- Lines 227–249: `natChoose_le_exp_bolthausenBinaryEntropy`,
  `card_bolthausenMagFiber_eq_choose`, `integral_bolthausenSliceField_sq`,
  `integral_bolthausenSliceMax_div_sqrt_le`.
- Lines 251–268: `bolthausenRestrictedFreeEnergy_nonpos`,
  `limsup_limsup_bolthausenRestrictedFreeEnergy_le_of_nonneg`,
  `limsup_limsup_bolthausenRestrictedFreeEnergy_le`.
- Lines 209–213, 269–275:
  `eventually_limsup_bolthausenRestrictedFreeEnergy_lt_zero`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2412_04336

/-! ### Binomial entropy bound and magnetization fiber cardinality -/

/-- Non-asymptotic binomial entropy upper bound
$\binom{N}{k} \le \exp(N I(-1 + 2k/N))$ for $N \ne 0$ and $0 \le k \le N$. -/
theorem natChoose_le_exp_bolthausenBinaryEntropy {N k : ℕ} (hN : N ≠ 0) (hk : k ≤ N) :
    (Nat.choose N k : ℝ) ≤
      Real.exp ((N : ℝ) * bolthausenBinaryEntropy (-1 + 2 * (k : ℝ) / (N : ℝ))) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk0
  · simp
  rcases eq_or_lt_of_le hk with hkN | hkN
  · subst hkN; rw [show -1 + 2 * (k : ℝ) / (k : ℝ) = 1 by field_simp [hNpos.ne']; ring,
      bolthausenBinaryEntropy_one, mul_zero, Real.exp_zero, Nat.choose_self, Nat.cast_one]
  set p : ℝ := (k : ℝ) / (N : ℝ); set q : ℝ := ((N - k : ℕ) : ℝ) / (N : ℝ)
  have hp : 0 < p := div_pos (Nat.cast_pos.mpr hk0) hNpos
  have hq : 0 < q := div_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hkN)) hNpos
  have hpq : p + q = 1 := by
    dsimp only [p, q]; rw [Nat.cast_sub hk, ← add_div, add_sub_cancel, div_self hNpos.ne']
  have h1 : (1 + (-1 + 2 * (k : ℝ) / (N : ℝ))) / 2 = p := by dsimp only [p]; ring
  have h2 : (1 - (-1 + 2 * (k : ℝ) / (N : ℝ))) / 2 = q := by
    dsimp only [q]; rw [Nat.cast_sub hk]; field_simp [hNpos.ne']; ring
  have hexp : Real.exp ((N : ℝ) * bolthausenBinaryEntropy (-1 + 2 * (k : ℝ) / (N : ℝ))) =
      (p ^ k * q ^ (N - k))⁻¹ := by
    rw [bolthausenBinaryEntropy_def, h1, h2, show (N : ℝ) * (-p * Real.log p - q * Real.log q) =
        -(((k : ℝ) * Real.log p) + (((N - k : ℕ) : ℝ) * Real.log q)) by
        dsimp only [p, q]; field_simp [hNpos.ne']; ring,
      Real.exp_neg, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hp,
      Real.exp_log hq]
  have hbinom : (Nat.choose N k : ℝ) * (p ^ k * q ^ (N - k)) ≤ 1 := by
    have hsum := add_pow p q N; rw [hpq, one_pow] at hsum
    linarith [Finset.single_le_sum (f := fun m ↦ p ^ m * q ^ (N - m) * (Nat.choose N m : ℝ))
      (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))]
  rwa [hexp, inv_eq_one_div, le_div_iff₀ (mul_pos (pow_pos hp k) (pow_pos hq (N - k)))]

private def trueCoords {N : ℕ} (σ : Fin N → Bool) : Finset (Fin N) :=
  Finset.univ.filter fun i ↦ σ i = true

private lemma bolthausenSampleMag_eq_neg_one_add {N : ℕ} (hN : N ≠ 0) (σ : Fin N → Bool) :
    bolthausenSampleMag σ = -1 + 2 * ((trueCoords σ).card : ℝ) / (N : ℝ) := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hpt (i : Fin N) : isingSpin (σ i) = 2 * (if σ i = true then (1 : ℝ) else 0) - 1 := by
    cases σ i <;> simp; norm_num
  rw [bolthausenSampleMag_def]; simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_boole, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  change (N : ℝ)⁻¹ * (2 * ((trueCoords σ).card : ℝ) - (N : ℝ)) = _; field_simp [hNne]; ring

/-- Exact cardinality of the empirical magnetization fiber
$|\{\sigma \in \{-1, 1\}^N : s_\sigma = -1 + 2k/N\}| = \binom{N}{k}$ for $N \ne 0$ and
$0 \le k \le N$. -/
theorem card_bolthausenMagFiber_eq_choose {N k : ℕ} (hN : N ≠ 0) (hk : k ≤ N) :
    (Finset.univ.filter fun σ : Fin N → Bool ↦
      bolthausenSampleMag σ = -1 + 2 * (k : ℝ) / (N : ℝ)).card = Nat.choose N k := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  have hbij : (Finset.univ.filter fun σ : Fin N → Bool ↦
      bolthausenSampleMag σ = -1 + 2 * (k : ℝ) / (N : ℝ)).card =
      ((Finset.univ : Finset (Fin N)).powersetCard k).card := by
    refine Finset.card_bij (fun σ _ ↦ trueCoords σ)
      (fun σ hσ ↦ ?_) (fun σ₁ _ σ₂ _ h ↦ ?_) (fun A hA ↦ ?_)
    · rw [Finset.mem_filter, bolthausenSampleMag_eq_neg_one_add hN] at hσ
      have h1 : 2 * ((trueCoords σ).card : ℝ) = 2 * (k : ℝ) :=
        (div_left_inj₀ hNpos.ne').mp (by linarith [hσ.2])
      exact Finset.mem_powersetCard.mpr
        ⟨Finset.filter_subset _ _, by exact_mod_cast (by linarith : ((trueCoords σ).card : ℝ) = k)⟩
    · ext i; have hi : i ∈ trueCoords σ₁ ↔ i ∈ trueCoords σ₂ := by rw [h]
      simp only [trueCoords, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      cases h1 : σ₁ i <;> cases h2 : σ₂ i <;> simp_all
    · refine ⟨fun i ↦ decide (i ∈ A), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [bolthausenSampleMag_eq_neg_one_add hN,
          show trueCoords (fun i ↦ decide (i ∈ A)) = A by ext i; simp [trueCoords],
          (Finset.mem_powersetCard.mp hA).2]
      · ext i; simp [trueCoords]
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, ← Nat.choose_symm hk]

/-! ### Gaussian slice field and slice maximum -/

/-- Gaussian slice field $X_\sigma = \frac{1}{\sqrt{2N}} \sum_{1 \le i, j \le N} g_{ij}
\widehat{\sigma}_i \widehat{\sigma}_j$ with $\widehat{\sigma}_i = \sigma_i - m$. -/
noncomputable def bolthausenSliceField {N : ℕ} (m : ℝ) (g : Fin N × Fin N → ℝ)
    (σ : Fin N → Bool) : ℝ :=
  (Real.sqrt (2 * (N : ℝ)))⁻¹ *
    ∑ p : Fin N × Fin N, g p * (isingSpin (σ p.1) - m) * (isingSpin (σ p.2) - m)

/-- Maximum Gaussian slice field $M_{N,m,\varepsilon} = \max \{ X_\sigma : \sigma \in
S_{N,m,\varepsilon} \}$ (defaulting to $0$ when the slice is empty). -/
noncomputable def bolthausenSliceMax (N : ℕ) (m ε : ℝ) (g : Fin N × Fin N → ℝ) : ℝ :=
  if hS : (bolthausenMagSlice N m ε).Nonempty then
    (bolthausenMagSlice N m ε).sup' hS (bolthausenSliceField m g)
  else 0

private noncomputable def spinPair {N : ℕ} (m : ℝ) (σ : Fin N → Bool) (p : Fin N × Fin N) : ℝ :=
  (isingSpin (σ p.1) - m) * (isingSpin (σ p.2) - m)

private noncomputable def sliceCouplingSum {N : ℕ} (m : ℝ) (g : Fin N × Fin N → ℝ)
    (σ : Fin N → Bool) : ℝ :=
  ∑ p : Fin N × Fin N, (g p / Real.sqrt 2) * spinPair m σ p

private noncomputable def sliceCenteredSqSum {N : ℕ} (m : ℝ) (σ : Fin N → Bool) : ℝ :=
  ∑ p : Fin N × Fin N, spinPair m σ p ^ 2

private lemma integrable_eval_coupling (N : ℕ) (p : Fin N × Fin N) :
    Integrable (fun g : Fin N × Fin N → ℝ ↦ g p) (bolthausenCouplingMeasure N) :=
  (memLp_eval_two_bolthausenCouplingMeasure N p).integrable one_le_two

private lemma sliceCenteredSqSum_eq {N : ℕ} (hN : N ≠ 0) (m : ℝ) (σ : Fin N → Bool) :
    sliceCenteredSqSum m σ = (N : ℝ) ^ 2 * (1 + m ^ 2 - 2 * m * bolthausenSampleMag σ) ^ 2 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  simp only [sliceCenteredSqSum, spinPair, mul_pow, Fintype.sum_prod_type, ← Finset.sum_mul_sum]
  have hsum : (∑ i : Fin N, (isingSpin (σ i) - m) ^ 2) =
      (N : ℝ) * (1 + m ^ 2 - 2 * m * bolthausenSampleMag σ) := by
    rw [← sum_centered_sq_eq hN m σ]; field_simp [hNpos.ne']
  rw [hsum]; ring

private lemma sliceCenteredSqSum_le {N : ℕ} (m : ℝ) (σ : Fin N → Bool) :
    sliceCenteredSqSum m σ ≤ (N : ℝ) ^ 2 * (1 + |m|) ^ 4 := by
  have hsq (i : Bool) : (isingSpin i - m) ^ 2 ≤ (1 + |m|) ^ 2 := (sq_abs _).symm.trans_le
    (pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans_eq (by rw [abs_isingSpin])) 2)
  have hterm (p : Fin N × Fin N) : spinPair m σ p ^ 2 ≤ (1 + |m|) ^ 4 := by
    rw [spinPair, mul_pow]
    exact (mul_le_mul (hsq _) (hsq _) (sq_nonneg _) (sq_nonneg _)).trans_eq (by ring)
  refine (Finset.sum_le_sum fun p _ ↦ hterm p).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul]; ring

private lemma bolthausenSliceField_eq_sum {N : ℕ} (m : ℝ) (g : Fin N × Fin N → ℝ)
    (σ : Fin N → Bool) : bolthausenSliceField m g σ =
      ∑ p : Fin N × Fin N, ((Real.sqrt (2 * (N : ℝ)))⁻¹ * spinPair m σ p) * g p := by
  rw [bolthausenSliceField, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by dsimp only [spinPair]; ring

private lemma integral_coord_mul_bolthausenCouplingMeasure {N : ℕ} (p q : Fin N × Fin N) :
    (∫ g, g p * g q ∂bolthausenCouplingMeasure N) = if p = q then (N : ℝ)⁻¹ else 0 := by
  set μ := bolthausenCouplingMeasure N
  have hμ : μ = Measure.pi fun _ : Fin N × Fin N ↦ gaussianReal 0 (N : ℝ≥0)⁻¹ := rfl
  have hindep : iIndepFun (fun r (g : Fin N × Fin N → ℝ) ↦ g r) μ :=
    hμ ▸ iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  by_cases hpq : p = q
  · subst hpq; simp only [↓reduceIte, ← sq]
    have hmp := measurePreserving_eval (fun _ : Fin N × Fin N ↦ gaussianReal 0 (N : ℝ≥0)⁻¹) p
    have hvar : Var[id; Measure.map (Function.eval p) μ] = Var[fun g ↦ g p; μ] :=
      variance_map (μ := μ) aemeasurable_id hmp.measurable.aemeasurable
    have hvar_eq : Var[fun g ↦ g p; μ] = (N : ℝ)⁻¹ := by
      rw [← hvar, hμ, hmp.map_eq, variance_id_gaussianReal, NNReal.coe_inv, NNReal.coe_natCast]
    have hvar_def := variance_eq_sub (memLp_eval_two_bolthausenCouplingMeasure N p)
    simp only [integral_eval_bolthausenCouplingMeasure, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, sub_zero] at hvar_def
    exact hvar_def.symm.trans hvar_eq
  · simp only [hpq, ↓reduceIte]
    have hcov := (hindep.indepFun hpq).covariance_eq_zero
      (memLp_eval_two_bolthausenCouplingMeasure N p) (memLp_eval_two_bolthausenCouplingMeasure N q)
    rwa [covariance_eq_sub (memLp_eval_two_bolthausenCouplingMeasure N p)
      (memLp_eval_two_bolthausenCouplingMeasure N q), integral_eval_bolthausenCouplingMeasure,
      integral_eval_bolthausenCouplingMeasure, mul_zero, sub_zero] at hcov

/-- Second moment $\mathbb{E}[X_\sigma^2] = \frac{1}{2}(1 + m^2 - 2 m s_\sigma)^2$ for
$N \ne 0$. -/
theorem integral_bolthausenSliceField_sq {N : ℕ} (hN : N ≠ 0) (m : ℝ) (σ : Fin N → Bool) :
    (∫ g, bolthausenSliceField m g σ ^ 2 ∂bolthausenCouplingMeasure N) =
      (1 / 2 : ℝ) * (1 + m ^ 2 - 2 * m * bolthausenSampleMag σ) ^ 2 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  set μ := bolthausenCouplingMeasure N
  set c : Fin N × Fin N → ℝ := fun p ↦ (Real.sqrt (2 * (N : ℝ)))⁻¹ * spinPair m σ p
  have hX (g : Fin N × Fin N → ℝ) :
      bolthausenSliceField m g σ ^ 2 = ∑ p, ∑ q, (c p * c q) * (g p * g q) := by
    rw [bolthausenSliceField_eq_sum, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  have hint_pq (p q : Fin N × Fin N) : Integrable (fun g ↦ (c p * c q) * (g p * g q)) μ :=
    ((memLp_eval_two_bolthausenCouplingMeasure N p).integrable_mul
      (memLp_eval_two_bolthausenCouplingMeasure N q)).const_mul _
  simp_rw [hX]; rw [integral_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦ hint_pq p q]
  have hinner (p : Fin N × Fin N) :
      (∫ g, ∑ q, (c p * c q) * (g p * g q) ∂μ) = c p ^ 2 * (N : ℝ)⁻¹ := by
    rw [integral_finsetSum _ fun q _ ↦ hint_pq p q]
    dsimp only [μ]; simp_rw [integral_const_mul, integral_coord_mul_bolthausenCouplingMeasure p]
    rw [Finset.sum_eq_single p (fun q _ hqp ↦ by simp [hqp.symm]) (by simp), sq]; simp
  simp_rw [hinner, ← Finset.sum_mul]
  have hcsq : (∑ p, c p ^ 2) = (2 * (N : ℝ))⁻¹ * sliceCenteredSqSum m σ := by
    dsimp only [c]
    simp_rw [mul_pow, inv_pow, Real.sq_sqrt (show 0 ≤ 2 * (N : ℝ) by positivity),
      ← Finset.mul_sum]; rfl
  rw [hcsq, sliceCenteredSqSum_eq hN]; field_simp [hNpos.ne']

private lemma integral_exp_mul_bolthausenSliceField {N : ℕ} (hN : N ≠ 0) (m a : ℝ)
    (σ : Fin N → Bool) :
    (∫ g, Real.exp (a * bolthausenSliceField m g σ) ∂bolthausenCouplingMeasure N) =
      Real.exp ((a ^ 2 / 4) * (1 + m ^ 2 - 2 * m * bolthausenSampleMag σ) ^ 2) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  set c : Fin N × Fin N → ℝ := fun p ↦ a * ((Real.sqrt (2 * (N : ℝ)))⁻¹ * spinPair m σ p)
  have hlin (g : Fin N × Fin N → ℝ) : a * bolthausenSliceField m g σ = ∑ p, c p * g p := by
    rw [bolthausenSliceField_eq_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by dsimp only [c]; ring
  simp_rw [hlin]; rw [integral_exp_sum_bolthausenCouplingMeasure hN]; congr 1
  have hcsq : (∑ p, c p ^ 2) = (a ^ 2 / (2 * (N : ℝ))) * sliceCenteredSqSum m σ := by
    dsimp only [c]
    simp_rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * (N : ℝ)), ← Finset.mul_sum]
    dsimp only [sliceCenteredSqSum]; ring
  rw [hcsq, sliceCenteredSqSum_eq hN]; field_simp [hNpos.ne']; ring

private lemma bolthausenSliceMax_eq_sup'_of_nonempty {N : ℕ} {m ε : ℝ}
    (hS : (bolthausenMagSlice N m ε).Nonempty) (g : Fin N × Fin N → ℝ) :
    bolthausenSliceMax N m ε g = (bolthausenMagSlice N m ε).sup' hS (bolthausenSliceField m g) := by
  unfold bolthausenSliceMax; split_ifs; rfl

private lemma continuous_bolthausenSliceMax_of_nonempty {N : ℕ} {m ε : ℝ}
    (hS : (bolthausenMagSlice N m ε).Nonempty) : Continuous (bolthausenSliceMax N m ε) := by
  have heq : bolthausenSliceMax N m ε =
      (bolthausenMagSlice N m ε).sup' hS (fun σ g ↦ bolthausenSliceField m g σ) := by
    ext g; rw [bolthausenSliceMax_eq_sup'_of_nonempty hS, Finset.sup'_apply]
  rw [heq]; refine Continuous.finset_sup' hS fun σ _ ↦ ?_; simp_rw [bolthausenSliceField]; fun_prop

private lemma integrable_bolthausenSliceMax (N : ℕ) (m ε : ℝ) :
    Integrable (bolthausenSliceMax N m ε) (bolthausenCouplingMeasure N) := by
  by_cases hS : (bolthausenMagSlice N m ε).Nonempty
  · have hint_f (σ : Fin N → Bool) :
        Integrable (fun g ↦ bolthausenSliceField m g σ) (bolthausenCouplingMeasure N) := by
      simp_rw [bolthausenSliceField]; exact (integrable_finsetSum _ fun p _ ↦
        ((integrable_eval_coupling N p).mul_const _).mul_const _).const_mul _
    refine (integrable_finsetSum (bolthausenMagSlice N m ε) fun σ _ ↦ (hint_f σ).norm).mono'
      (continuous_bolthausenSliceMax_of_nonempty hS).aestronglyMeasurable (ae_of_all _ fun g ↦ ?_)
    simp only [Real.norm_eq_abs, bolthausenSliceMax_eq_sup'_of_nonempty hS, abs_le]
    have ⟨σ₀, hσ₀⟩ := hS; refine ⟨?_, Finset.sup'_le hS _ fun σ hσ ↦ (le_abs_self _).trans
      (Finset.single_le_sum (f := fun τ ↦ |bolthausenSliceField m g τ|)
        (fun _ _ ↦ abs_nonneg _) hσ)⟩
    have hle := Finset.single_le_sum (f := fun τ ↦ |bolthausenSliceField m g τ|)
      (fun _ _ ↦ abs_nonneg _) hσ₀
    have hsup := Finset.le_sup' (fun σ ↦ bolthausenSliceField m g σ) hσ₀
    linarith [neg_abs_le (bolthausenSliceField m g σ₀)]
  · have heq : bolthausenSliceMax N m ε = 0 := by ext g; unfold bolthausenSliceMax; split_ifs; rfl
    rw [heq]; exact integrable_zero _ _ _

/-- Exponential-moment upper bound on the normalized slice maximum
$\mathbb{E}[M_{N,m,\varepsilon}] / \sqrt{N}$ for $N \ne 0$, a nonempty slice $S_{N,m,\varepsilon}$,
and $t > 0$. -/
theorem integral_bolthausenSliceMax_div_sqrt_le {N : ℕ} (hN : N ≠ 0) {m ε : ℝ}
    (hS : (bolthausenMagSlice N m ε).Nonempty) {t : ℝ} (ht : 0 < t) :
    (∫ g, bolthausenSliceMax N m ε g ∂bolthausenCouplingMeasure N) / Real.sqrt (N : ℝ) ≤
      t⁻¹ * (Real.log (2 * (N : ℝ)) / (N : ℝ)) + t⁻¹ * sSup ((fun s : ℝ ↦
          (t ^ 2 / 4) * (1 + m ^ 2 - 2 * m * s) ^ 2 + bolthausenBinaryEntropy s) ''
            (Set.Icc (m - ε) (m + ε) ∩ Set.Icc (-1) 1)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  set μ := bolthausenCouplingMeasure N; set α : ℝ := Real.sqrt (N : ℝ) * t
  set S : Finset (Fin N → Bool) := bolthausenMagSlice N m ε
  have hint_exp_field (σ : Fin N → Bool) :
      Integrable (fun g ↦ Real.exp (α * bolthausenSliceField m g σ)) μ := by
    have hlin : (fun g ↦ Real.exp (α * bolthausenSliceField m g σ)) = fun g ↦ Real.exp (∑ p,
        (α * ((Real.sqrt (2 * (N : ℝ)))⁻¹ * spinPair m σ p)) * g p) := by
      ext g; congr 1; rw [bolthausenSliceField_eq_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    rw [hlin]; exact integrable_exp_sum_bolthausenCouplingMeasure N _
  have hpw (g : Fin N × Fin N → ℝ) :
      Real.exp (α * bolthausenSliceMax N m ε g) ≤
        ∑ σ ∈ S, Real.exp (α * bolthausenSliceField m g σ) := by
    obtain ⟨σ, hσ, heq⟩ := Finset.exists_mem_eq_sup' hS (fun σ ↦ bolthausenSliceField m g σ)
    rw [bolthausenSliceMax_eq_sup'_of_nonempty hS, heq]
    exact Finset.single_le_sum (f := fun τ ↦ Real.exp (α * bolthausenSliceField m g τ))
      (fun _ _ ↦ (Real.exp_pos _).le) hσ
  have hint_exp_max : Integrable (fun g ↦ Real.exp (α * bolthausenSliceMax N m ε g)) μ := by
    refine (integrable_finsetSum S fun σ _ ↦ hint_exp_field σ).mono'
      (Real.continuous_exp.comp (continuous_const.mul
        (continuous_bolthausenSliceMax_of_nonempty hS))).aestronglyMeasurable
      (ae_of_all _ fun g ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hpw g
  have hjensen :
      Real.exp (α * ∫ g, bolthausenSliceMax N m ε g ∂μ) ≤ ∑ σ ∈ S,
        Real.exp ((N : ℝ) * (t ^ 2 / 4) * (1 + m ^ 2 - 2 * m * bolthausenSampleMag σ) ^ 2) := by
    have h1 := convexOn_exp.map_integral_le (μ := μ) Real.continuous_exp.continuousOn
      isClosed_univ (ae_of_all _ fun _ ↦ Set.mem_univ _)
      ((integrable_bolthausenSliceMax N m ε).const_mul α) hint_exp_max
    simp only [integral_const_mul] at h1; refine h1.trans ((integral_mono hint_exp_max
      (integrable_finsetSum S fun σ _ ↦ hint_exp_field σ) hpw).trans_eq ?_)
    rw [integral_finsetSum S fun σ _ ↦ hint_exp_field σ]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [integral_exp_mul_bolthausenSliceField hN m α σ]
    congr 1; dsimp only [α]; rw [mul_pow, Real.sq_sqrt hNpos.le]; ring
  set I_slice : Set ℝ := Set.Icc (m - ε) (m + ε) ∩ Set.Icc (-1) 1
  set Φ : ℝ → ℝ := fun s ↦ (t ^ 2 / 4) * (1 + m ^ 2 - 2 * m * s) ^ 2 + bolthausenBinaryEntropy s
  have hΦ_bdd : BddAbove (Φ '' I_slice) :=
    ((isCompact_Icc.inter isCompact_Icc).image (by dsimp only [Φ]; fun_prop)).bddAbove
  set K_slice : Finset ℕ := (Finset.range (N + 1)).filter fun k ↦
    (-1 + 2 * (k : ℝ) / (N : ℝ)) ∈ Set.Icc (m - ε) (m + ε)
  have hS_decomp : (∑ σ ∈ S, Real.exp ((N : ℝ) * (t ^ 2 / 4) *
        (1 + m ^ 2 - 2 * m * bolthausenSampleMag σ) ^ 2)) ≤
      (2 * (N : ℝ)) * Real.exp ((N : ℝ) * sSup (Φ '' I_slice)) := by
    have hpart : S = K_slice.biUnion (fun k ↦ Finset.univ.filter fun σ : Fin N → Bool ↦
        bolthausenSampleMag σ = -1 + 2 * (k : ℝ) / (N : ℝ)) := by
      ext σ; simp only [S, mem_bolthausenMagSlice_iff, Finset.mem_biUnion, K_slice,
        Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and]
      refine ⟨fun hσ ↦ ⟨(trueCoords σ).card, ?_, bolthausenSampleMag_eq_neg_one_add hN σ⟩,
        fun ⟨_, ⟨_, hk_mem⟩, hσk⟩ ↦ hσk ▸ hk_mem⟩
      rw [← bolthausenSampleMag_eq_neg_one_add hN σ]
      exact ⟨Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin N)), hσ⟩
    have hdisj : (K_slice : Set ℕ).PairwiseDisjoint (fun k ↦ Finset.univ.filter
        fun σ : Fin N → Bool ↦ bolthausenSampleMag σ = -1 + 2 * (k : ℝ) / (N : ℝ)) := by
      intro k₁ _ k₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro σ h1 h2
      rw [Finset.mem_filter] at h1 h2; have h3 : 2 * (k₁ : ℝ) = 2 * (k₂ : ℝ) :=
        (div_left_inj₀ hNpos.ne').mp (by linarith [h1.2, h2.2])
      exact hne (Nat.cast_injective (by linarith : (k₁ : ℝ) = k₂))
    rw [hpart, Finset.sum_biUnion hdisj]; have hfiber_le (k : ℕ) (hk : k ∈ K_slice) :
        (∑ σ ∈ Finset.univ.filter (fun σ : Fin N → Bool ↦
            bolthausenSampleMag σ = -1 + 2 * (k : ℝ) / (N : ℝ)),
          Real.exp ((N : ℝ) * (t ^ 2 / 4) * (1 + m ^ 2 - 2 * m * bolthausenSampleMag σ) ^ 2)) ≤
        Real.exp ((N : ℝ) * sSup (Φ '' I_slice)) := by
      have hk_le : k ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
      have hs_mem : (-1 + 2 * (k : ℝ) / (N : ℝ)) ∈ I_slice := by
        have hpos_k : (0 : ℝ) ≤ 2 * (k : ℝ) / (N : ℝ) := by positivity
        refine ⟨(Finset.mem_filter.mp hk).2, ⟨by linarith, ?_⟩⟩
        have hdiv : (k : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr (by exact_mod_cast hk_le)
        rw [mul_div_assoc]; linarith
      rw [Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2],
        Finset.sum_const, card_bolthausenMagFiber_eq_choose hN hk_le, nsmul_eq_mul]
      calc (Nat.choose N k : ℝ) * Real.exp ((N : ℝ) * (t ^ 2 / 4) *
              (1 + m ^ 2 - 2 * m * (-1 + 2 * (k : ℝ) / (N : ℝ))) ^ 2)
          ≤ Real.exp ((N : ℝ) * bolthausenBinaryEntropy (-1 + 2 * (k : ℝ) / (N : ℝ))) *
              Real.exp ((N : ℝ) * (t ^ 2 / 4) *
                (1 + m ^ 2 - 2 * m * (-1 + 2 * (k : ℝ) / (N : ℝ))) ^ 2) :=
            mul_le_mul_of_nonneg_right (natChoose_le_exp_bolthausenBinaryEntropy hN hk_le)
              (Real.exp_pos _).le
        _ = Real.exp ((N : ℝ) * Φ (-1 + 2 * (k : ℝ) / (N : ℝ))) := by
            rw [← Real.exp_add]; congr 1; dsimp only [Φ]; ring
        _ ≤ Real.exp ((N : ℝ) * sSup (Φ '' I_slice)) := Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (le_csSup hΦ_bdd (Set.mem_image_of_mem Φ hs_mem)) hNpos.le)
    refine (Finset.sum_le_sum hfiber_le).trans ?_; rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_le : (K_slice.card : ℝ) ≤ 2 * (N : ℝ) := by
      have h1 : K_slice.card ≤ N + 1 :=
        (Finset.card_filter_le _ _).trans_eq (Finset.card_range (N + 1))
      have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN; exact_mod_cast (show K_slice.card ≤ 2 * N by omega)
    exact mul_le_mul_of_nonneg_right hcard_le (Real.exp_pos _).le
  have hlog := Real.log_le_log (Real.exp_pos _) (hjensen.trans hS_decomp)
  rw [Real.log_exp, Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp] at hlog
  have hdiv := div_le_div_of_nonneg_right hlog (mul_pos hNpos ht).le
  have hlhs : (α * ∫ g, bolthausenSliceMax N m ε g ∂μ) / ((N : ℝ) * t) =
      (∫ g, bolthausenSliceMax N m ε g ∂μ) / Real.sqrt (N : ℝ) := by
    calc (α * ∫ g, bolthausenSliceMax N m ε g ∂μ) / ((N : ℝ) * t)
        = (Real.sqrt (N : ℝ) * t * ∫ g, bolthausenSliceMax N m ε g ∂μ) /
            ((Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) * t) := by
            dsimp only [α]; rw [Real.mul_self_sqrt hNpos.le]
      _ = (∫ g, bolthausenSliceMax N m ε g ∂μ) / Real.sqrt (N : ℝ) := by
            field_simp [hNpos.ne', ht.ne']
  have hrhs : (Real.log (2 * (N : ℝ)) + (N : ℝ) * sSup (Φ '' I_slice)) / ((N : ℝ) * t) =
      t⁻¹ * (Real.log (2 * (N : ℝ)) / (N : ℝ)) + t⁻¹ * sSup (Φ '' I_slice) := by
    field_simp [hNpos.ne', ht.ne']
  linarith

/-! ### Temperature derivative and restricted free-energy upper bound -/

private noncomputable def restrictedFreeEnergyIntegrand (N : ℕ) (m ε b : ℝ)
    (g : Fin N × Fin N → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * Real.log (bolthausenRestrictedPartition N b m ε g)

private noncomputable def restrictedFreeEnergyDerivIntegrand (N : ℕ) (m ε b : ℝ)
    (g : Fin N × Fin N → ℝ) : ℝ := (N : ℝ)⁻¹ * (∑ σ ∈ bolthausenMagSlice N m ε,
    bolthausenSpinWeight N m σ * Real.exp (bolthausenHamiltonian b m g σ) *
      (sliceCouplingSum m g σ - (b / (2 * (N : ℝ))) * sliceCenteredSqSum m σ)) /
    bolthausenRestrictedPartition N b m ε g

private lemma hasDerivAt_restrictedFreeEnergyIntegrand {N : ℕ} {m ε : ℝ}
    (hm : m ∈ Set.Ioo (-1) 1) (hS : (bolthausenMagSlice N m ε).Nonempty)
    (g : Fin N × Fin N → ℝ) (b : ℝ) :
    HasDerivAt (fun x ↦ restrictedFreeEnergyIntegrand N m ε x g)
      (restrictedFreeEnergyDerivIntegrand N m ε b g) b := by
  have hH (σ : Fin N → Bool) : HasDerivAt (fun x ↦ bolthausenHamiltonian x m g σ)
      (sliceCouplingSum m g σ - (b / (2 * (N : ℝ))) * sliceCenteredSqSum m σ) b := by
    have heq : (fun x ↦ bolthausenHamiltonian x m g σ) = fun x ↦
        x * sliceCouplingSum m g σ - (x ^ 2 / (4 * (N : ℝ))) * sliceCenteredSqSum m σ := by
      ext x; simp only [bolthausenHamiltonian_def, sliceCouplingSum, sliceCenteredSqSum,
        spinPair, mul_pow, Finset.mul_sum]
      exact congrArg₂ (· - ·) (Finset.sum_congr rfl fun p _ ↦ by ring) rfl
    rw [heq]; have h1 := (hasDerivAt_id b).mul_const (sliceCouplingSum m g σ)
    have h2 := ((hasDerivAt_pow 2 b).div_const (4 * (N : ℝ))).mul_const (sliceCenteredSqSum m σ)
    rw [show sliceCouplingSum m g σ - (b / (2 * (N : ℝ))) * sliceCenteredSqSum m σ =
      1 * sliceCouplingSum m g σ -
        (2 * b ^ (2 - 1) / (4 * (N : ℝ))) * sliceCenteredSqSum m σ by ring]; exact h1.sub h2
  have hZ : HasDerivAt (fun x ↦ bolthausenRestrictedPartition N x m ε g)
      (∑ σ ∈ bolthausenMagSlice N m ε,
        bolthausenSpinWeight N m σ * Real.exp (bolthausenHamiltonian b m g σ) *
          (sliceCouplingSum m g σ - (b / (2 * (N : ℝ))) * sliceCenteredSqSum m σ)) b := by
    have heq : (fun x ↦ bolthausenRestrictedPartition N x m ε g) = fun x ↦
        ∑ σ ∈ bolthausenMagSlice N m ε,
          bolthausenSpinWeight N m σ * Real.exp (bolthausenHamiltonian x m g σ) := by
      ext x; exact bolthausenRestrictedPartition_eq_sum N x m ε g
    rw [heq]; refine HasDerivAt.fun_sum fun σ _ ↦ ?_
    simpa only [Function.comp_def, mul_assoc] using
      ((Real.hasDerivAt_exp _).comp b (hH σ)).const_mul (bolthausenSpinWeight N m σ)
  simpa only [restrictedFreeEnergyIntegrand, restrictedFreeEnergyDerivIntegrand, mul_div_assoc]
    using (hZ.log (bolthausenRestrictedPartition_pos hm hS b g).ne').const_mul (N : ℝ)⁻¹

private lemma integrable_and_hasDerivAt_bolthausenRestrictedFreeEnergy {N : ℕ} {m ε : ℝ}
    (hm : m ∈ Set.Ioo (-1) 1) (hS : (bolthausenMagSlice N m ε).Nonempty) (β : ℝ) :
    Integrable (restrictedFreeEnergyDerivIntegrand N m ε β) (bolthausenCouplingMeasure N) ∧
      HasDerivAt (fun b ↦ bolthausenRestrictedFreeEnergy N b m ε)
        (∫ g, restrictedFreeEnergyDerivIntegrand N m ε β g ∂bolthausenCouplingMeasure N) β := by
  set μ := bolthausenCouplingMeasure N; set Z := bolthausenRestrictedPartition N
  let bound : (Fin N × Fin N → ℝ) → ℝ := fun g ↦
    (N : ℝ)⁻¹ * ((1 + |m|) ^ 2 * (∑ p, |g p|) + ((|β| + 1) / 2) * (N : ℝ) * (1 + |m|) ^ 4)
  have hbound_int : Integrable bound μ :=
    (((integrable_finsetSum _ fun p _ ↦ by simpa [Real.norm_eq_abs] using
      (integrable_eval_coupling N p).norm).const_mul _).add (integrable_const _)).const_mul _
  have hmeas (b : ℝ) : AEStronglyMeasurable (restrictedFreeEnergyIntegrand N m ε b) μ :=
    (continuous_const.mul ((continuous_bolthausenRestrictedPartition N b m ε).log
      fun g ↦ (bolthausenRestrictedPartition_pos hm hS b g).ne')).aestronglyMeasurable
  have hmeas' : AEStronglyMeasurable (restrictedFreeEnergyDerivIntegrand N m ε β) μ := by
    have hcont : Continuous (restrictedFreeEnergyDerivIntegrand N m ε β) := by
      unfold restrictedFreeEnergyDerivIntegrand sliceCouplingSum spinPair
      simp_rw [bolthausenHamiltonian_def]
      refine Continuous.div ?_ (continuous_bolthausenRestrictedPartition N β m ε)
        (fun g ↦ (bolthausenRestrictedPartition_pos hm hS β g).ne'); fun_prop
    exact hcont.aestronglyMeasurable
  have hbound (g : Fin N × Fin N → ℝ) (b : ℝ) (hb : b ∈ Metric.ball β 1) :
      ‖restrictedFreeEnergyDerivIntegrand N m ε b g‖ ≤ bound g := by
    have hb_abs : |b| ≤ |β| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at hb; linarith [abs_sub_abs_le_abs_sub b β]
    have hspin (i : Bool) : |isingSpin i - m| ≤ 1 + |m| :=
      (abs_sub _ _).trans_eq (by rw [abs_isingSpin])
    have hD (σ : Fin N → Bool) :
        |sliceCouplingSum m g σ - (b / (2 * (N : ℝ))) * sliceCenteredSqSum m σ| ≤
        (1 + |m|) ^ 2 * (∑ p, |g p|) + ((|β| + 1) / 2) * (N : ℝ) * (1 + |m|) ^ 4 := by
      have ht1 : |sliceCouplingSum m g σ| ≤ (1 + |m|) ^ 2 * (∑ p, |g p|) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum fun p _ ↦ ?_).trans_eq (Finset.mul_sum _ _ _).symm)
        rw [spinPair, ← mul_assoc, abs_mul, abs_mul, abs_div,
          abs_of_pos (by positivity : (0 : ℝ) < Real.sqrt 2)]
        have h1 : |g p| / Real.sqrt 2 ≤ |g p| :=
          div_le_self (abs_nonneg _) (Real.sqrt_one ▸ Real.sqrt_le_sqrt (by norm_num))
        have h2 : |isingSpin (σ p.1) - m| * |isingSpin (σ p.2) - m| ≤ (1 + |m|) ^ 2 := by
          simpa only [sq] using mul_le_mul (hspin _) (hspin _) (abs_nonneg _) (by positivity)
        nlinarith [abs_nonneg (g p), div_nonneg (abs_nonneg (g p)) (Real.sqrt_nonneg 2)]
      have ht2 : |(b / (2 * (N : ℝ))) * sliceCenteredSqSum m σ| ≤
          ((|β| + 1) / 2) * (N : ℝ) * (1 + |m|) ^ 4 := by
        rcases eq_or_ne N 0 with rfl | hN
        · simp [sliceCenteredSqSum]
        · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
          have hsum_nn : 0 ≤ sliceCenteredSqSum m σ := Finset.sum_nonneg fun _ _ ↦ by positivity
          rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (N : ℝ)),
            abs_of_nonneg hsum_nn]
          exact (mul_le_mul (div_le_div_of_nonneg_right hb_abs (by positivity))
            (sliceCenteredSqSum_le m σ) hsum_nn (by positivity)).trans_eq
            (by field_simp [hNpos.ne'])
      exact (abs_sub _ _).trans (add_le_add ht1 ht2)
    have hZpos : 0 < Z b m ε g := bolthausenRestrictedPartition_pos hm hS b g
    rw [Real.norm_eq_abs, restrictedFreeEnergyDerivIntegrand, abs_div, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)), abs_of_pos hZpos, div_le_iff₀ hZpos]
    have hnum : |∑ σ ∈ bolthausenMagSlice N m ε,
        bolthausenSpinWeight N m σ * Real.exp (bolthausenHamiltonian b m g σ) *
          (sliceCouplingSum m g σ - (b / (2 * (N : ℝ))) * sliceCenteredSqSum m σ)| ≤
        Z b m ε g * ((1 + |m|) ^ 2 * (∑ p, |g p|) + ((|β| + 1) / 2) * (N : ℝ) * (1 + |m|) ^ 4) := by
      change _ ≤ bolthausenRestrictedPartition N b m ε g *
          ((1 + |m|) ^ 2 * (∑ p, |g p|) + ((|β| + 1) / 2) * (N : ℝ) * (1 + |m|) ^ 4)
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [bolthausenRestrictedPartition_eq_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun σ _ ↦ ?_
      have hw : 0 < bolthausenSpinWeight N m σ * Real.exp (bolthausenHamiltonian b m g σ) :=
        mul_pos (bolthausenSpinWeight_pos hm σ) (Real.exp_pos _)
      rw [abs_mul, abs_of_pos hw]; exact mul_le_mul_of_nonneg_left (hD σ) hw.le
    calc (N : ℝ)⁻¹ * |∑ σ ∈ bolthausenMagSlice N m ε, _| ≤ (N : ℝ)⁻¹ * (Z b m ε g * _) :=
          mul_le_mul_of_nonneg_left hnum (inv_nonneg.mpr (Nat.cast_nonneg N))
      _ = bound g * Z b m ε g := by ring
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds β zero_lt_one)
    (Eventually.of_forall hmeas)
    ((integrable_log_bolthausenRestrictedPartition hm hS β).const_mul _)
    hmeas' (ae_of_all _ hbound) hbound_int
    (ae_of_all _ fun g b _ ↦ hasDerivAt_restrictedFreeEnergyIntegrand hm hS g b)

/-- Differentiation under the Gaussian integral for the restricted free energy
$\beta \mapsto F_{N,\beta,m}^{\le \varepsilon}$ when $m \in (-1, 1)$ and $S_{N,m,\varepsilon}$ is
nonempty. -/
theorem hasDerivAt_bolthausenRestrictedFreeEnergy {N : ℕ} {m ε : ℝ} (hm : m ∈ Set.Ioo (-1) 1)
    (hS : (bolthausenMagSlice N m ε).Nonempty) (β : ℝ) :
    HasDerivAt (fun b ↦ bolthausenRestrictedFreeEnergy N b m ε)
      (∫ g, (N : ℝ)⁻¹ * (∑ σ ∈ bolthausenMagSlice N m ε,
        bolthausenSpinWeight N m σ * Real.exp (bolthausenHamiltonian β m g σ) *
          ((∑ p : Fin N × Fin N,
              (g p / Real.sqrt 2) * (isingSpin (σ p.1) - m) * (isingSpin (σ p.2) - m)) -
            (β / (2 * (N : ℝ))) * ∑ p : Fin N × Fin N,
              (isingSpin (σ p.1) - m) ^ 2 * (isingSpin (σ p.2) - m) ^ 2)) /
        bolthausenRestrictedPartition N β m ε g ∂bolthausenCouplingMeasure N) β := by
  simpa only [restrictedFreeEnergyDerivIntegrand, sliceCouplingSum, sliceCenteredSqSum,
    spinPair, mul_pow, mul_assoc]
    using (integrable_and_hasDerivAt_bolthausenRestrictedFreeEnergy hm hS β).2

/-- Temperature derivative upper bound
$\frac{d}{d\beta} F_{N,\beta,m}^{\le \varepsilon} \le
\frac{\mathbb{E}[M_{N,m,\varepsilon}]}{\sqrt{N}} - \frac{\beta}{2}(1 - m^2)^2 + 2\beta\varepsilon$
for $N \ne 0$, $m \in (0, 1)$, $\beta \ge 0$, and nonempty slice $S_{N,m,\varepsilon}$. -/
theorem deriv_bolthausenRestrictedFreeEnergy_le {N : ℕ} (hN : N ≠ 0) {m β ε : ℝ}
    (hm : m ∈ Set.Ioo 0 1) (hβ : 0 ≤ β) (hS : (bolthausenMagSlice N m ε).Nonempty) :
    deriv (fun b ↦ bolthausenRestrictedFreeEnergy N b m ε) β ≤
      (∫ g, bolthausenSliceMax N m ε g ∂bolthausenCouplingMeasure N) / Real.sqrt (N : ℝ) -
        (β / 2) * (1 - m ^ 2) ^ 2 + 2 * β * ε := by
  have hm' : m ∈ Set.Ioo (-1) 1 := ⟨by linarith [hm.1], hm.2⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  set μ := bolthausenCouplingMeasure N; set S := bolthausenMagSlice N m ε
  obtain ⟨hint_lhs, hderiv⟩ := integrable_and_hasDerivAt_bolthausenRestrictedFreeEnergy hm' hS β
  rw [hderiv.deriv]; have hpw (g : Fin N × Fin N → ℝ) :
      restrictedFreeEnergyDerivIntegrand N m ε β g ≤
        bolthausenSliceMax N m ε g / Real.sqrt (N : ℝ) +
          (-(β / 2) * (1 - m ^ 2) ^ 2 + 2 * β * ε) := by
    have hZpos : 0 < bolthausenRestrictedPartition N β m ε g :=
      bolthausenRestrictedPartition_pos hm' hS β g
    rw [restrictedFreeEnergyDerivIntegrand, div_le_iff₀ hZpos]
    have hterm (σ : Fin N → Bool) (hσ : σ ∈ S) :
        (N : ℝ)⁻¹ * (sliceCouplingSum m g σ - (β / (2 * (N : ℝ))) * sliceCenteredSqSum m σ) ≤
          bolthausenSliceMax N m ε g / Real.sqrt (N : ℝ) +
            (-(β / 2) * (1 - m ^ 2) ^ 2 + 2 * β * ε) := by
      have h1 : (N : ℝ)⁻¹ * sliceCouplingSum m g σ =
          bolthausenSliceField m g σ / Real.sqrt (N : ℝ) := by
        rw [sliceCouplingSum, bolthausenSliceField_eq_sum, div_eq_mul_inv,
          mul_comm _ (Real.sqrt (N : ℝ))⁻¹, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hsqN : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hNpos.le
        rw [Real.sqrt_mul (by norm_num) (N : ℝ)]; field_simp [hNpos.ne']; rw [sq, hsqN]; ring
      have h1_le : bolthausenSliceField m g σ / Real.sqrt (N : ℝ) ≤
          bolthausenSliceMax N m ε g / Real.sqrt (N : ℝ) := by
        rw [bolthausenSliceMax_eq_sup'_of_nonempty hS]; exact div_le_div_of_nonneg_right
          (Finset.le_sup' (fun τ ↦ bolthausenSliceField m g τ) hσ) (Real.sqrt_nonneg _)
      have h2 : (N : ℝ)⁻¹ * ((β / (2 * (N : ℝ))) * sliceCenteredSqSum m σ) =
          (β / 2) * (1 + m ^ 2 - 2 * m * bolthausenSampleMag σ) ^ 2 := by
        rw [sliceCenteredSqSum_eq hN]; field_simp [hNpos.ne']
      have hs := mem_bolthausenMagSlice_iff.mp hσ; set d : ℝ := bolthausenSampleMag σ - m
      have hd_le : d ≤ ε := by dsimp only [d]; linarith [hs.2]
      have hε_nn : 0 ≤ ε := by linarith [hs.1, hs.2]
      have hsq_lo : (1 - m ^ 2) ^ 2 - 4 * ε ≤ (1 + m ^ 2 - 2 * m * bolthausenSampleMag σ) ^ 2 := by
        have hm1 : 0 < 1 - m ^ 2 := by nlinarith [hm.1, hm.2]
        have hmprod : m * (1 - m ^ 2) ≤ 1 := by nlinarith [hm.1, hm.2]
        rw [show 1 + m ^ 2 - 2 * m * bolthausenSampleMag σ = (1 - m ^ 2) - 2 * m * d by
          dsimp only [d]; ring]
        nlinarith [sq_nonneg (2 * m * d), mul_nonneg (by positivity : (0 : ℝ) ≤ 4)
          (mul_nonneg hm.1.le hm1.le)]
      have h2_ge : (β / 2) * (1 - m ^ 2) ^ 2 - 2 * β * ε ≤
          (β / 2) * (1 + m ^ 2 - 2 * m * bolthausenSampleMag σ) ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_left hsq_lo (by positivity : 0 ≤ β / 2)]
      rw [mul_sub, h1, h2]; linarith
    calc (N : ℝ)⁻¹ * (∑ σ ∈ S,
            bolthausenSpinWeight N m σ * Real.exp (bolthausenHamiltonian β m g σ) * _)
        = ∑ σ ∈ S, (bolthausenSpinWeight N m σ * Real.exp (bolthausenHamiltonian β m g σ)) *
            ((N : ℝ)⁻¹ * _) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun σ _ ↦ by ring
      _ ≤ ∑ σ ∈ S, (bolthausenSpinWeight N m σ * Real.exp (bolthausenHamiltonian β m g σ)) *
            (bolthausenSliceMax N m ε g / Real.sqrt (N : ℝ) +
              (-(β / 2) * (1 - m ^ 2) ^ 2 + 2 * β * ε)) := Finset.sum_le_sum fun σ hσ ↦
          mul_le_mul_of_nonneg_left (hterm σ hσ)
            (mul_pos (bolthausenSpinWeight_pos hm' σ) (Real.exp_pos _)).le
      _ = (bolthausenSliceMax N m ε g / Real.sqrt (N : ℝ) +
            (-(β / 2) * (1 - m ^ 2) ^ 2 + 2 * β * ε)) *
          bolthausenRestrictedPartition N β m ε g := by
        rw [← Finset.sum_mul, bolthausenRestrictedPartition_eq_sum]; ring
  have hint_rhs : Integrable (fun g ↦ bolthausenSliceMax N m ε g / Real.sqrt (N : ℝ) +
      (-(β / 2) * (1 - m ^ 2) ^ 2 + 2 * β * ε)) μ :=
    ((integrable_bolthausenSliceMax N m ε).div_const _).add (integrable_const _)
  refine (integral_mono hint_lhs hint_rhs hpw).trans_eq ?_
  rw [integral_add ((integrable_bolthausenSliceMax N m ε).div_const _) (integrable_const _),
    integral_div, integral_const, probReal_univ, one_smul]; ring

private lemma bolthausenHamiltonian_eq_sub (N : ℕ) (β m : ℝ) (g : Fin N × Fin N → ℝ)
    (σ : Fin N → Bool) : bolthausenHamiltonian β m g σ =
      (∑ p, ((β / Real.sqrt 2) * spinPair m σ p) * g p) -
        (β ^ 2 / (4 * (N : ℝ))) * sliceCenteredSqSum m σ := by
  simp only [bolthausenHamiltonian_def, sliceCenteredSqSum, spinPair, mul_pow]
  exact congrArg₂ (· - ·) (Finset.sum_congr rfl fun p _ ↦ by ring) rfl

private lemma integrable_exp_bolthausenHamiltonian (N : ℕ) (β m : ℝ) (σ : Fin N → Bool) :
    Integrable (fun g ↦ Real.exp (bolthausenHamiltonian β m g σ))
      (bolthausenCouplingMeasure N) := by
  have hlin : (fun g ↦ Real.exp (bolthausenHamiltonian β m g σ)) = fun g ↦
      Real.exp (∑ p, ((β / Real.sqrt 2) * spinPair m σ p) * g p) *
      Real.exp (-((β ^ 2 / (4 * (N : ℝ))) * sliceCenteredSqSum m σ)) := by
    ext g; rw [bolthausenHamiltonian_eq_sub, sub_eq_add_neg, Real.exp_add]
  rw [hlin]; exact (integrable_exp_sum_bolthausenCouplingMeasure N _).mul_const _

/-- Nonpositivity $F_{N,\beta,m}^{\le \varepsilon} \le 0$ for $N \ne 0$, $m \in (-1, 1)$, and
nonempty slice $S_{N,m,\varepsilon}$. -/
theorem bolthausenRestrictedFreeEnergy_nonpos {N : ℕ} (hN : N ≠ 0) {m ε : ℝ}
    (hm : m ∈ Set.Ioo (-1) 1) (hS : (bolthausenMagSlice N m ε).Nonempty) (β : ℝ) :
    bolthausenRestrictedFreeEnergy N β m ε ≤ 0 := by
  have hm' : m ∈ Set.Icc (-1) 1 := ⟨hm.1.le, hm.2.le⟩; set μ := bolthausenCouplingMeasure N
  rw [bolthausenRestrictedFreeEnergy_def, integral_const_mul]
  refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (Nat.cast_nonneg N)) ?_
  have hint_Z : Integrable (bolthausenRestrictedPartition N β m ε) μ := by
    have heq : bolthausenRestrictedPartition N β m ε = fun g ↦ ∑ σ ∈ bolthausenMagSlice N m ε,
        bolthausenSpinWeight N m σ * Real.exp (bolthausenHamiltonian β m g σ) := by
      ext g; exact bolthausenRestrictedPartition_eq_sum N β m ε g
    rw [heq]; exact integrable_finsetSum _ fun σ _ ↦
      (integrable_exp_bolthausenHamiltonian N β m σ).const_mul _
  have hjensen := convexOn_exp.map_integral_le (μ := μ)
    Real.continuous_exp.continuousOn isClosed_univ (ae_of_all _ fun _ ↦ Set.mem_univ _)
    (integrable_log_bolthausenRestrictedPartition hm hS β) (hint_Z.congr (ae_of_all _ fun g ↦
      (Real.exp_log (bolthausenRestrictedPartition_pos hm hS β g)).symm))
  simp_rw [Real.exp_log (bolthausenRestrictedPartition_pos hm hS β _)] at hjensen
  rw [integral_bolthausenRestrictedPartition hN] at hjensen
  have hsum_le : (∑ σ ∈ bolthausenMagSlice N m ε, bolthausenSpinWeight N m σ) ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun σ _ _ ↦ bolthausenSpinWeight_nonneg hm' σ).trans_eq (sum_bolthausenSpinWeight N m)
  have hlog := Real.log_le_log (Real.exp_pos _) (hjensen.trans hsum_le)
  rwa [Real.log_exp, Real.log_one] at hlog

private lemma eventually_nonempty_bolthausenMagSlice {m ε : ℝ} (hm : m ∈ Set.Ioo 0 1)
    (hε : 0 < ε) : ∀ᶠ N : ℕ in atTop, (bolthausenMagSlice N m ε).Nonempty := by
  rw [eventually_atTop]; refine ⟨max 1 (Nat.ceil (2 / ε) + 1), fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN; have hNne : N ≠ 0 := by omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hNne)
  let p : ℝ := (1 + m) / 2; let k : ℕ := Nat.floor ((N : ℝ) * p)
  have hk_le : k ≤ N := Nat.floor_le_of_le (by dsimp only [p]; nlinarith [hm.2])
  have hk_lo : (k : ℝ) ≤ (N : ℝ) * p := Nat.floor_le (by dsimp only [p]; nlinarith [hm.1])
  have hk_hi : (N : ℝ) * p < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have h2N : 2 ≤ (N : ℝ) * ε := by
    have hceil : (Nat.ceil (2 / ε) : ℝ) + 1 ≤ (N : ℝ) := by
      exact_mod_cast le_trans (le_max_right _ _) hN
    exact ((div_lt_iff₀ hε).mp (by linarith [Nat.le_ceil (2 / ε)])).le
  let σ : Fin N → Bool := fun i ↦ decide (i.val < k)
  refine ⟨σ, mem_bolthausenMagSlice_iff.mpr ?_⟩
  have htc : (trueCoords σ).card = k := by
    rw [show trueCoords σ = Finset.univ.filter fun i : Fin N ↦ i.val < k by
      ext i; simp [trueCoords, σ]]
    refine (Finset.card_bij (fun i _ ↦ i.val)
      (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun a ha ↦ ⟨⟨a, lt_of_lt_of_le (Finset.mem_range.mp ha) hk_le⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩)).trans
      (Finset.card_range k)
  rw [bolthausenSampleMag_eq_neg_one_add hNne, htc,
    show -1 + 2 * (k : ℝ) / (N : ℝ) = (-(N : ℝ) + 2 * (k : ℝ)) / (N : ℝ) by field_simp [hNpos.ne']]
  have h2p : 2 * ((N : ℝ) * p) = (N : ℝ) * (1 + m) := by dsimp only [p]; ring
  exact ⟨(le_div_iff₀ hNpos).mpr (by linarith), (div_le_iff₀ hNpos).mpr (by linarith)⟩

private lemma bolthausenRestrictedFreeEnergy_ge_const {N : ℕ} (hN : N ≠ 0) {m ε : ℝ}
    (hm : m ∈ Set.Ioo 0 1) (hS : (bolthausenMagSlice N m ε).Nonempty) (β : ℝ) :
    Real.log ((1 - m) / 2) - β ^ 2 * (1 + m) ^ 4 / 4 ≤ bolthausenRestrictedFreeEnergy N β m ε := by
  have hm' : m ∈ Set.Ioo (-1) 1 := ⟨by linarith [hm.1], hm.2⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  set μ := bolthausenCouplingMeasure N; obtain ⟨σ₀, hσ₀⟩ := hS
  have hw_lo : ((1 - m) / 2) ^ N ≤ bolthausenSpinWeight N m σ₀ := by
    rw [bolthausenSpinWeight_def]
    calc ((1 - m) / 2) ^ N = ∏ _ : Fin N, ((1 - m) / 2) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ i : Fin N, ((1 + m * isingSpin (σ₀ i)) / 2) := by
          gcongr with i _
          · intro _ _; linarith [hm.2]
          · cases σ₀ i <;> simp; linarith [hm.1, hm.2]
  have hlog_lo (g : Fin N × Fin N → ℝ) :
      (N : ℝ) * Real.log ((1 - m) / 2) + bolthausenHamiltonian β m g σ₀ ≤
        Real.log (bolthausenRestrictedPartition N β m ε g) := by
    have hZ_lo : ((1 - m) / 2) ^ N * Real.exp (bolthausenHamiltonian β m g σ₀) ≤
        bolthausenRestrictedPartition N β m ε g := by
      rw [bolthausenRestrictedPartition_eq_sum]
      exact (mul_le_mul_of_nonneg_right hw_lo (Real.exp_pos _).le).trans
        (Finset.single_le_sum (fun σ _ ↦
          mul_nonneg (bolthausenSpinWeight_pos hm' σ).le (Real.exp_pos _).le) hσ₀)
    have h1 := Real.log_le_log (mul_pos (pow_pos (by linarith [hm.2]) N) (Real.exp_pos _)) hZ_lo
    rwa [Real.log_mul (pow_ne_zero N (by linarith [hm.2])) (Real.exp_ne_zero _),
      Real.log_pow, Real.log_exp] at h1
  have hint_sum : Integrable (fun g ↦ ∑ p, ((β / Real.sqrt 2) * spinPair m σ₀ p) * g p) μ :=
    integrable_finsetSum _ fun p _ ↦ (integrable_eval_coupling N p).const_mul _
  have hint_H : Integrable (fun g ↦ bolthausenHamiltonian β m g σ₀) μ := by
    simp_rw [bolthausenHamiltonian_eq_sub]; exact hint_sum.sub (integrable_const _)
  have hint_H_val : (∫ g, bolthausenHamiltonian β m g σ₀ ∂μ) =
      -(β ^ 2 / (4 * (N : ℝ))) * sliceCenteredSqSum m σ₀ := by
    simp_rw [bolthausenHamiltonian_eq_sub]
    rw [integral_sub hint_sum (integrable_const _), integral_finsetSum _ fun p _ ↦
      (integrable_eval_coupling N p).const_mul _]
    simp_rw [integral_const_mul, integral_eval_bolthausenCouplingMeasure, mul_zero,
      Finset.sum_const_zero, zero_sub, integral_const, probReal_univ, one_smul]; ring
  have hH_ge : -(N : ℝ) * (β ^ 2 * (1 + m) ^ 4 / 4) ≤ ∫ g, bolthausenHamiltonian β m g σ₀ ∂μ := by
    rw [hint_H_val]; have hsum := sliceCenteredSqSum_le m σ₀; rw [abs_of_pos hm.1] at hsum
    have hmul : (β ^ 2 / (4 * (N : ℝ))) * sliceCenteredSqSum m σ₀ ≤
        (N : ℝ) * (β ^ 2 * (1 + m) ^ 4 / 4) :=
      (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by field_simp [hNpos.ne'])
    linarith
  rw [bolthausenRestrictedFreeEnergy_def, integral_const_mul]
  have hint_mono := integral_mono ((integrable_const _).add hint_H)
    (integrable_log_bolthausenRestrictedPartition hm' ⟨σ₀, hσ₀⟩ β) hlog_lo
  simp only [Pi.add_apply] at hint_mono
  rw [integral_add (integrable_const _) hint_H, integral_const, probReal_univ, one_smul]
    at hint_mono
  have hdiv := mul_le_mul_of_nonneg_left (by linarith :
    (N : ℝ) * (Real.log ((1 - m) / 2) - β ^ 2 * (1 + m) ^ 4 / 4) ≤
      ∫ g, Real.log (bolthausenRestrictedPartition N β m ε g) ∂μ) (inv_nonneg.mpr hNpos.le)
  rwa [show (N : ℝ)⁻¹ * ((N : ℝ) * (Real.log ((1 - m) / 2) - β ^ 2 * (1 + m) ^ 4 / 4)) =
    Real.log ((1 - m) / 2) - β ^ 2 * (1 + m) ^ 4 / 4 by field_simp [hNpos.ne']] at hdiv

private lemma inner_limsup_bounds {m β ε : ℝ} (hm : m ∈ Set.Ioo 0 1) (hε : 0 < ε) :
    Real.log ((1 - m) / 2) - β ^ 2 * (1 + m) ^ 4 / 4 ≤
      Filter.limsup (fun N : ℕ ↦ bolthausenRestrictedFreeEnergy N β m ε) atTop ∧
    Filter.limsup (fun N : ℕ ↦ bolthausenRestrictedFreeEnergy N β m ε) atTop ≤ 0 := by
  have hm' : m ∈ Set.Ioo (-1) 1 := ⟨by linarith [hm.1], hm.2⟩
  have hev : ∀ᶠ N : ℕ in atTop, N ≠ 0 ∧ (bolthausenMagSlice N m ε).Nonempty :=
    (eventually_ne_atTop 0).and (eventually_nonempty_bolthausenMagSlice hm hε)
  refine ⟨le_limsup_of_frequently_le ((hev.mono fun N ⟨hN, hS⟩ ↦
      bolthausenRestrictedFreeEnergy_ge_const hN hm hS β).frequently)
      ⟨0, hev.mono fun N ⟨hN, hS⟩ ↦ bolthausenRestrictedFreeEnergy_nonpos hN hm' hS β⟩,
    limsup_le_of_le (isCoboundedUnder_le_of_eventually_le atTop (hev.mono fun N ⟨hN, hS⟩ ↦
      bolthausenRestrictedFreeEnergy_ge_const hN hm hS β))
      (hev.mono fun N ⟨hN, hS⟩ ↦ bolthausenRestrictedFreeEnergy_nonpos hN hm' hS β)⟩

/-- Parametric iterated $\limsup$ upper bound on the restricted free energy obtained by
integrating the temperature derivative from any starting inverse temperature $\beta_0 \ge 0$ to
$\beta \ge 0$ for $m \in (0, 1)$. -/
theorem limsup_limsup_bolthausenRestrictedFreeEnergy_le_of_nonneg {m β β₀ : ℝ}
    (hm : m ∈ Set.Ioo 0 1) (hβ : 0 ≤ β) (hβ₀ : 0 ≤ β₀) :
    Filter.limsup (fun ε : ℝ ↦
      Filter.limsup (fun N : ℕ ↦ bolthausenRestrictedFreeEnergy N β m ε) atTop) (𝓝[>] 0) ≤
      if β < β₀ then 0
      else (β - β₀) * (1 - m ^ 2) * Real.sqrt (bolthausenBinaryEntropy m) -
        ((β ^ 2 - β₀ ^ 2) / 4) * (1 - m ^ 2) ^ 2 := by
  have hm' : m ∈ Set.Ioo (-1) 1 := ⟨by linarith [hm.1], hm.2⟩
  have hm1 : 0 < 1 - m ^ 2 := by nlinarith [hm.1, hm.2]
  have hIm_pos : 0 < bolthausenBinaryEntropy m := bolthausenBinaryEntropy_pos hm'
  set β_c : ℝ := 2 * (1 - m ^ 2)⁻¹ * Real.sqrt (bolthausenBinaryEntropy m)
  have hβc_pos : 0 < β_c := by positivity
  have houter_cobdd : IsCoboundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ))
      (fun ε : ℝ ↦ Filter.limsup (fun N : ℕ ↦ bolthausenRestrictedFreeEnergy N β m ε) atTop) :=
    isCoboundedUnder_le_of_eventually_le (𝓝[>] 0)
      (eventually_mem_nhdsWithin.mono fun ε hε ↦ (inner_limsup_bounds hm hε).1)
  split_ifs with hlt
  · exact limsup_le_of_le houter_cobdd
      (eventually_mem_nhdsWithin.mono fun ε hε ↦ (inner_limsup_bounds hm hε).2)
  · push Not at hlt
    set Φ : ℝ → ℝ := fun s ↦ (β_c ^ 2 / 4) * (1 + m ^ 2 - 2 * m * s) ^ 2 + bolthausenBinaryEntropy s
    have hΦm : β_c⁻¹ * Φ m = (1 - m ^ 2) * Real.sqrt (bolthausenBinaryEntropy m) := by
      have hsq := Real.sq_sqrt hIm_pos.le; dsimp only [Φ, β_c]
      rw [show 1 + m ^ 2 - 2 * m * m = 1 - m ^ 2 by ring]
      field_simp [hm1.ne', (Real.sqrt_pos.mpr hIm_pos).ne']; rw [hsq]; ring
    by_cases heq : β = β₀
    · subst heq; simp only [sub_self, zero_mul, zero_div]
      exact limsup_le_of_le houter_cobdd
        (eventually_mem_nhdsWithin.mono fun ε hε ↦ (inner_limsup_bounds hm hε).2)
    have hβ_gt : β₀ < β := lt_of_le_of_ne hlt (Ne.symm heq)
    have hΦ_cont : ContinuousAt Φ m := (by dsimp only [Φ]; fun_prop : Continuous Φ).continuousAt
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hpos_coeff : 0 < β_c⁻¹ + 2 * β := by linarith [inv_pos.mpr hβc_pos, hβ]
    set η : ℝ := δ / ((β - β₀) * (β_c⁻¹ + 2 * β))
    have hη : 0 < η := div_pos hδ (mul_pos (sub_pos.mpr hβ_gt) hpos_coeff)
    obtain ⟨r, hr, hcont_ball⟩ := Metric.continuousAt_iff.mp hΦ_cont η hη
    refine limsup_le_of_le houter_cobdd (mem_of_superset
      (Ioo_mem_nhdsGT (lt_min hr hη)) fun ε hε ↦ ?_)
    have hε_pos : 0 < ε := hε.1; have hε_r : ε < r := lt_of_lt_of_le hε.2 (min_le_left _ _)
    have hε_le_η : ε ≤ η := le_trans hε.2.le (min_le_right _ _)
    set I_slice : Set ℝ := Set.Icc (m - ε) (m + ε) ∩ Set.Icc (-1) 1
    have hsSup_le : sSup (Φ '' I_slice) ≤ Φ m + η := by
      refine csSup_le (Set.Nonempty.image Φ ⟨m, ⟨by linarith, by linarith⟩,
        ⟨by linarith [hm.1], by linarith [hm.2]⟩⟩) ?_
      rintro _ ⟨s, hs, rfl⟩; have hdist : dist s m < r := by
        rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩
      linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hcont_ball hdist)).2]
    have hev_N : ∀ᶠ N : ℕ in atTop, bolthausenRestrictedFreeEnergy N β m ε ≤
          (β - β₀) * (β_c⁻¹ * (Real.log (2 * (N : ℝ)) / (N : ℝ)) +
            β_c⁻¹ * (Φ m + η) + 2 * β * ε) - ((β ^ 2 - β₀ ^ 2) / 4) * (1 - m ^ 2) ^ 2 := by
      refine ((eventually_ne_atTop 0).and (eventually_nonempty_bolthausenMagSlice hm hε_pos)).mono
        fun N ⟨hN, hS⟩ ↦ ?_
      set F := bolthausenRestrictedFreeEnergy N
      let g : ℝ → ℝ := fun b ↦ F b m ε + (b ^ 2 / 4) * (1 - m ^ 2) ^ 2; have hg_deriv (b : ℝ) :
          HasDerivAt g (deriv (fun x ↦ F x m ε) b + (b / 2) * (1 - m ^ 2) ^ 2) b := by
        have hd := (integrable_and_hasDerivAt_bolthausenRestrictedFreeEnergy hm' hS b).2
        have hd' : HasDerivAt (fun x ↦ F x m ε) (deriv (fun x ↦ F x m ε) b) b := hd.deriv ▸ hd
        convert hd'.add (((hasDerivAt_pow 2 b).div_const 4).mul_const ((1 - m ^ 2) ^ 2)) using 1
        ring
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g
        (fun b ↦ deriv (fun x ↦ F x m ε) b + (b / 2) * (1 - m ^ 2) ^ 2)
        hβ_gt (fun b _ ↦ (hg_deriv b).continuousAt.continuousWithinAt) (fun b _ ↦ hg_deriv b)
      have hc_bound : deriv (fun x ↦ F x m ε) c + (c / 2) * (1 - m ^ 2) ^ 2 ≤
          (∫ g, bolthausenSliceMax N m ε g ∂bolthausenCouplingMeasure N) / Real.sqrt (N : ℝ) +
            2 * β * ε := by
        have h1 := deriv_bolthausenRestrictedFreeEnergy_le hN hm (le_trans hβ₀ hc.1.le) hS
        nlinarith [hc.2, hε_pos]
      have hM_bound := integral_bolthausenSliceMax_div_sqrt_le hN hS hβc_pos
      have hslope_le : (g β - g β₀) / (β - β₀) ≤
          β_c⁻¹ * (Real.log (2 * (N : ℝ)) / (N : ℝ)) + β_c⁻¹ * (Φ m + η) + 2 * β * ε := by
        rw [← hslope]; linarith [mul_le_mul_of_nonneg_left hsSup_le (inv_nonneg.mpr hβc_pos.le)]
      have hdiff : g β - g β₀ ≤ (β - β₀) * (β_c⁻¹ * (Real.log (2 * (N : ℝ)) / (N : ℝ)) +
            β_c⁻¹ * (Φ m + η) + 2 * β * ε) := by
        linarith [(div_le_iff₀ (sub_pos.mpr hβ_gt)).mp hslope_le]
      have hFβ₀ := bolthausenRestrictedFreeEnergy_nonpos hN hm' hS β₀; dsimp only [g] at hdiff
      linarith [show (β ^ 2 / 4) * (1 - m ^ 2) ^ 2 - (β₀ ^ 2 / 4) * (1 - m ^ 2) ^ 2 =
        ((β ^ 2 - β₀ ^ 2) / 4) * (1 - m ^ 2) ^ 2 by ring]
    have hlim_rhs : Tendsto (fun N : ℕ ↦
        (β - β₀) * (β_c⁻¹ * (Real.log (2 * (N : ℝ)) / (N : ℝ)) +
          β_c⁻¹ * (Φ m + η) + 2 * β * ε) - ((β ^ 2 - β₀ ^ 2) / 4) * (1 - m ^ 2) ^ 2) atTop
        (𝓝 ((β - β₀) * (β_c⁻¹ * 0 + β_c⁻¹ * (Φ m + η) + 2 * β * ε) -
          ((β ^ 2 - β₀ ^ 2) / 4) * (1 - m ^ 2) ^ 2)) := by
      have hlog0 : Tendsto (fun N : ℕ ↦ Real.log (2 * (N : ℝ)) / (N : ℝ)) atTop (𝓝 0) := by
        have heq : (fun N : ℕ ↦ Real.log (2 * (N : ℝ)) / (N : ℝ)) =
            fun N : ℕ ↦ (Real.log 2) / (N : ℝ) + (Real.log (N : ℝ)) / (N : ℝ) := by
          ext N; rcases eq_or_ne N 0 with rfl | hN0
          · simp
          · rw [Real.log_mul two_ne_zero (Nat.cast_ne_zero.mpr hN0), add_div]
        have hlogN : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
          simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
        rw [heq, ← add_zero (0 : ℝ)]; exact (tendsto_const_nhds.div_atTop
          tendsto_natCast_atTop_atTop).add (hlogN.comp tendsto_natCast_atTop_atTop)
      exact (((hlog0.const_mul _).add tendsto_const_nhds).add tendsto_const_nhds
        |>.const_mul _).sub tendsto_const_nhds
    have hlimsup_le := ((limsup_le_limsup hev_N (isCoboundedUnder_le_of_eventually_le atTop
      (((eventually_ne_atTop 0).and (eventually_nonempty_bolthausenMagSlice hm hε_pos)).mono
        fun N ⟨hN, hS⟩ ↦ bolthausenRestrictedFreeEnergy_ge_const hN hm hS β))
      hlim_rhs.isBoundedUnder_le).trans_eq hlim_rhs.limsup_eq)
    have herr : (β - β₀) * (β_c⁻¹ * 0 + β_c⁻¹ * (Φ m + η) + 2 * β * ε) -
        ((β ^ 2 - β₀ ^ 2) / 4) * (1 - m ^ 2) ^ 2 ≤
        (β - β₀) * (1 - m ^ 2) * Real.sqrt (bolthausenBinaryEntropy m) -
          ((β ^ 2 - β₀ ^ 2) / 4) * (1 - m ^ 2) ^ 2 + δ := by
      have hδ_eq : η * ((β - β₀) * (β_c⁻¹ + 2 * β)) = δ :=
        div_mul_cancel₀ δ (mul_pos (sub_pos.mpr hβ_gt) hpos_coeff).ne'
      have hlin_err : (β - β₀) * (β_c⁻¹ * η + 2 * β * ε) ≤ δ := by
        have h1 : β_c⁻¹ * η + 2 * β * ε ≤ (β_c⁻¹ + 2 * β) * η := by
          nlinarith [inv_nonneg.mpr hβc_pos.le, hβ, hε_le_η]
        nlinarith [mul_le_mul_of_nonneg_left h1 (sub_pos.mpr hβ_gt).le]
      have hmain : (β - β₀) * (β_c⁻¹ * Φ m) =
          (β - β₀) * (1 - m ^ 2) * Real.sqrt (bolthausenBinaryEntropy m) := by rw [hΦm]; ring
      linarith
    exact hlimsup_le.trans herr

/-- Iterated $\limsup$ upper bound on the restricted free energy for $m \in (0, 1)$ and
$\beta \ge 0$, with $\beta_c = 2(1 - m^2)^{-1}\sqrt{I(m)}$. -/
theorem limsup_limsup_bolthausenRestrictedFreeEnergy_le {m β : ℝ} (hm : m ∈ Set.Ioo 0 1)
    (hβ : 0 ≤ β) :
    let β_c := 2 * (1 - m ^ 2)⁻¹ * Real.sqrt (bolthausenBinaryEntropy m)
    Filter.limsup (fun ε : ℝ ↦
      Filter.limsup (fun N : ℕ ↦ bolthausenRestrictedFreeEnergy N β m ε) atTop) (𝓝[>] 0) ≤
      if β < β_c then 0 else -(1 / 4 : ℝ) * (β - β_c) ^ 2 * (1 - m ^ 2) ^ 2 := by
  dsimp only
  have hm1 : 0 < 1 - m ^ 2 := by nlinarith [hm.1, hm.2]
  set β_c : ℝ := 2 * (1 - m ^ 2)⁻¹ * Real.sqrt (bolthausenBinaryEntropy m)
  have hβc_nn : 0 ≤ β_c := by positivity
  refine (limsup_limsup_bolthausenRestrictedFreeEnergy_le_of_nonneg hm hβ hβc_nn).trans_eq ?_
  split_ifs with hlt
  · rfl
  · have hsqrt : (1 - m ^ 2) * Real.sqrt (bolthausenBinaryEntropy m) =
        (β_c / 2) * (1 - m ^ 2) ^ 2 := by
      dsimp only [β_c]; field_simp [hm1.ne']
    rw [mul_assoc, hsqrt]; ring

/-- Strict negativity of $\limsup_{N \to \infty} F_{N,\beta,m}^{\le \varepsilon}$ for all
sufficiently small $\varepsilon > 0$ when $m \in (m_*, 1)$ and
$\beta > 2(1 - m^2)^{-1}\sqrt{I(m)}$. -/
theorem eventually_limsup_bolthausenRestrictedFreeEnergy_lt_zero {m β : ℝ}
    (hm : m ∈ Set.Ioo bolthausenCriticalMag 1)
    (hβ : 2 * (1 - m ^ 2)⁻¹ * Real.sqrt (bolthausenBinaryEntropy m) < β) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Filter.limsup (fun N : ℕ ↦ bolthausenRestrictedFreeEnergy N β m ε) atTop < 0 := by
  have hm01 : m ∈ Set.Ioo 0 1 := ⟨bolthausenCriticalMag_pos.trans hm.1, hm.2⟩
  have hm1 : 0 < 1 - m ^ 2 := by nlinarith [hm01.1, hm01.2]
  have hIm_pos : 0 < bolthausenBinaryEntropy m :=
    bolthausenBinaryEntropy_pos ⟨by linarith [hm01.1], hm01.2⟩
  set β_c : ℝ := 2 * (1 - m ^ 2)⁻¹ * Real.sqrt (bolthausenBinaryEntropy m)
  have hβc_pos : 0 < β_c := by positivity
  have hlim := limsup_limsup_bolthausenRestrictedFreeEnergy_le hm01 (hβc_pos.trans hβ).le
  dsimp only at hlim; split_ifs at hlim with hlt
  · exact absurd hlt (not_lt.mpr hβ.le)
  · have hneg : -(1 / 4 : ℝ) * (β - β_c) ^ 2 * (1 - m ^ 2) ^ 2 < 0 := by
      nlinarith [sq_pos_of_pos (sub_pos.mpr hβ), sq_pos_of_pos hm1]
    exact eventually_lt_of_limsup_lt (hlim.trans_lt hneg)
      ⟨0, eventually_mem_nhdsWithin.mono fun ε hε ↦ (inner_limsup_bounds hm01 hε).2⟩

end Papers.arxiv_2412_04336
