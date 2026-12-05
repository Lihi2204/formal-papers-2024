module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tewodros Amdeberhan, George E. Andrews,
   Roberto Tauraso, "Further study on MacMahon-type sums of divisors", arXiv:2409.20400v1,
   https://arxiv.org/abs/2409.20400, DOI: https://doi.org/10.1007/s40993-024-00611-9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_20400.CyclotomicTaylor
public import Papers.arxiv_2409_20400.QuasiModularPosTwo

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic

/-!
# Quasimodular Structure for $a \in \{-1, 0, 1\}$ and All-Parameter Unification

Formalization of Theorem 8.3, the parity obstruction in Remark 8.1
(`line 694`), and the unified all-parameter quasimodularity theorem for every
$a \in \{-2, -1, 0, 1, 2\}$ in Amdeberhan–Andrews–Tauraso, *Further study on MacMahon-type sums of
divisors* (`arXiv:2409.20400v1`), all proved under standard Lean axioms.

## Main declarations

- `cyclotomicLevel_ne_zero`, `cyclotomicLevel_dvd_twelve`, `cyclotomicLevel_dvd_twentyFour`:
  level divisibility properties $N_a \in \{3, 4, 6\} \mid 12 \mid 24$ for $a \in \{-1, 0, 1\}$.
- `iteratedDeriv_varthetaHalf_div_basePoint_eq_normalizedThetaQuotDeriv`,
  `cyclotomicConvCoeff_mem_mixedQuasiModularSubmodule`: bridge from iterated $z$-derivatives of
  $\vartheta_{1/2}(\tau, z) / \vartheta_{1/2}(\tau, z_a)$ to `normalizedThetaQuotDeriv` and strong
  induction showing `cyclotomicConvCoeff a n ∈ mixedQuasiModularSubmodule (Gamma1 N_a) n`.
- `macMahonUpper_mem_mixedQuasiModularSubmodule_of_mem_cyclotomic`,
  `macMahonUpper_mem_mixedQuasiModularSubmodule_gamma1_twelve`,
  `macMahonUpper_mem_mixedQuasiModularSubmodule_gamma1_twentyFour`,
  `exists_isCongruenceSubgroup_macMahonUpper_mem_mixedQuasiModularSubmodule`: **Theorem 8.3** at
  sharp level $\Gamma_1(N_a)$ and uniform congruence levels $\Gamma_1(12)$
  and $\Gamma_1(24)$ with weight bound $t$.
- `quasiModularSubmodule_eq_bot_of_neg_one_mem_of_odd`,
  `macMahonUpper_one_notMem_mixedQuasiModularSubmodule_gamma0`,
  `not_forall_macMahonUpper_mem_mixedQuasiModularSubmodule_gamma0_twentyFour`,
  `macMahonUpper_one_ne_zero_of_mem_cyclotomic`: **Remark 8.1 parity obstruction** refuting
  $U_t(a, q) \in \widetilde{M}_{\le t}(\Gamma_0(24))$ for odd $t$ (specifically $t = 1$) across all
  $a \in \{-1, 0, 1\}$ and every $\Gamma_0(N)$ ($N \ge 1$).
- `macMahonSubgroup`, `macMahonWeight`, `isCongruenceSubgroup_macMahonSubgroup`,
  `macMahonUpper_mem_mixedQuasiModularSubmodule_of_mem_macMahonParamSet`,
  `macMahonUpper_mem_mixedQuasiModularSubmodule_gamma1_twelve_of_mem_macMahonParamSet`,
  `macMahonUpper_mem_mixedQuasiModularSubmodule_gamma1_twentyFour_of_mem_macMahonParamSet`:
  **unified all-parameter quasimodularity theorem** across all $a \in \{-2, -1, 0, 1, 2\}$.

## Source correspondence

- `main.tex` (`arXiv:2409.20400v1`):
  - Section 8, Theorem 8.3 (`\label{QM01-1}`, lines 641–691):
    `cyclotomicConvCoeff_mem_mixedQuasiModularSubmodule`,
    `macMahonUpper_mem_mixedQuasiModularSubmodule_of_mem_cyclotomic`,
    `macMahonUpper_mem_mixedQuasiModularSubmodule_gamma1_twelve`,
    `macMahonUpper_mem_mixedQuasiModularSubmodule_gamma1_twentyFour`,
    `exists_isCongruenceSubgroup_macMahonUpper_mem_mixedQuasiModularSubmodule`.
  - Section 8, Remark 8.1 (line 694):
    `quasiModularSubmodule_eq_bot_of_neg_one_mem_of_odd`,
    `macMahonUpper_one_notMem_mixedQuasiModularSubmodule_gamma0`,
    `not_forall_macMahonUpper_mem_mixedQuasiModularSubmodule_gamma0_twentyFour`.
  - Abstract & Introduction (lines 94, 114):
    `macMahonUpper_mem_mixedQuasiModularSubmodule_of_mem_macMahonParamSet`,
    `macMahonUpper_mem_mixedQuasiModularSubmodule_gamma1_twelve_of_mem_macMahonParamSet`,
    `macMahonUpper_mem_mixedQuasiModularSubmodule_gamma1_twentyFour_of_mem_macMahonParamSet`.

## Formalization notes

- **Section 8, Remark 8.1 (`main.tex` line 694, `arXiv:2409.20400v1`)**: conjectures that
  $U_t(a, q) \in \widetilde{M}_{\le t}(\Gamma_0(24))$ for $a \in \{-1, 0, 1\}$. Because
  $-I \in \Gamma_0(N)$ for every $N \ge 1$, every odd-weight quasimodular subspace on $\Gamma_0(N)$
  vanishes (`quasiModularSubmodule_eq_bot_of_neg_one_mem_of_odd`), whereas
  $U_1(a, q(\tau)) + \frac{1}{2(a + 2)}$ is a nonzero weight-$1$ modular form on $\Gamma_1(N_a)$
  (`macMahonUpper_one_notMem_mixedQuasiModularSubmodule_gamma0`). Thus $U_1(a, q) \notin
  \widetilde{M}_{\le W}(\Gamma_0(N))$ for every $N \ge 1$, $W \in \mathbb{N}$, and
  $a \in \{-1, 0, 1\}$, and replacing $\Gamma_0(24)$ by $\Gamma_1(12)$ (or $\Gamma_1(24)$) yields
  the valid uniform containment (`macMahonUpper_mem_mixedQuasiModularSubmodule_gamma1_twelve`,
  `macMahonUpper_mem_mixedQuasiModularSubmodule_gamma1_twentyFour`).
-/

public noncomputable section

open UpperHalfPlane hiding I
open Real Complex Filter Function Derivative Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped Manifold MatrixGroups ModularForm Topology

namespace Papers.arxiv_2409_20400

open ModularForm

/-! ### 1. Convolution Coefficient Quasimodularity via Taylor-Jet Bridge -/

section ConvolutionQuasiModular

/-- The congruence level `cyclotomicLevel a ∈ {3, 4, 6}` is nonzero for every `a : ℤ`. -/
theorem cyclotomicLevel_ne_zero (a : ℤ) : cyclotomicLevel a ≠ 0 := by
  rw [cyclotomicLevel_def]; split_ifs <;> decide

/-- For $a \in \{-1, 0, 1\}$, `cyclotomicLevel a` divides `12`. -/
theorem cyclotomicLevel_dvd_twelve {a : ℤ} (ha : a ∈ ({-1, 0, 1} : Finset ℤ)) :
    cyclotomicLevel a ∣ 12 := by
  rcases Finset.mem_insert.mp ha with rfl | h1
  · simp
  · rcases Finset.mem_insert.mp h1 with rfl | h2
    · simp
    · obtain rfl := Finset.mem_singleton.mp h2; simp

/-- For $a \in \{-1, 0, 1\}$, `cyclotomicLevel a` divides `24`. -/
theorem cyclotomicLevel_dvd_twentyFour {a : ℤ} (ha : a ∈ ({-1, 0, 1} : Finset ℤ)) :
    cyclotomicLevel a ∣ 24 :=
  (cyclotomicLevel_dvd_twelve ha).trans (by decide)

/-- Conversion between `iteratedDeriv m (fun z ↦ varthetaHalf τ z / varthetaHalf τ z₀) z₀` and
`normalizedThetaQuotDeriv z₀ m τ`. -/
theorem iteratedDeriv_varthetaHalf_div_basePoint_eq_normalizedThetaQuotDeriv
    (z₀ : ℂ) (m : ℕ) (τ : ℍ) :
    iteratedDeriv m (fun z : ℂ ↦ varthetaHalf τ z / varthetaHalf τ z₀) z₀ =
      (2 * π * I) ^ m * normalizedThetaQuotDeriv z₀ m τ := by
  have hfun : (fun z : ℂ ↦ varthetaHalf τ z / varthetaHalf τ z₀) =
      fun z : ℂ ↦ (varthetaHalf τ z₀)⁻¹ * varthetaHalf τ z := by
    ext z; rw [div_eq_inv_mul]
  rw [hfun, iteratedDeriv_const_mul_field, iteratedDeriv_eq_pow_mul_iterate_normalizedZDeriv,
    normalizedThetaQuotDeriv_apply]
  ring

/-- Mixed-weight quasimodularity of the half-binomial convolution coefficient
`cyclotomicConvCoeff a n` on $\Gamma_1(N_a)$ of weight at most `n` for $a \in \{-1, 0, 1\}$. -/
theorem cyclotomicConvCoeff_mem_mixedQuasiModularSubmodule {a : ℤ}
    (ha : a ∈ ({-1, 0, 1} : Finset ℤ)) (n : ℕ) :
    cyclotomicConvCoeff a n ∈ mixedQuasiModularSubmodule (Gamma1 (cyclotomicLevel a)) n := by
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    set z₀ : ℂ := cyclotomicBasePoint a
    set Γ : Subgroup SL(2, ℤ) := Gamma1 (cyclotomicLevel a)
    set c : ℂ := (m.factorial : ℂ) * deriv (cyclotomicCoord a) z₀ ^ m
    have hc : c ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
      (pow_ne_zero m (deriv_cyclotomicCoord_basePoint_ne_zero ha))
    have hrel : c • cyclotomicConvCoeff a m =
        (2 * π * I) ^ m • normalizedThetaQuotDeriv z₀ m -
          ∑ k ∈ Finset.range m,
            (iteratedDeriv m (fun z : ℂ ↦ cyclotomicCoord a z ^ k) z₀) •
              cyclotomicConvCoeff a k := by
      ext τ
      have hjet := iteratedDeriv_varthetaHalf_div_basePoint ha m τ
      rw [iteratedDeriv_varthetaHalf_div_basePoint_eq_normalizedThetaQuotDeriv] at hjet
      simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      linear_combination -hjet
    have hrhs : (2 * π * I) ^ m • normalizedThetaQuotDeriv z₀ m -
        ∑ k ∈ Finset.range m,
          (iteratedDeriv m (fun z : ℂ ↦ cyclotomicCoord a z ^ k) z₀) •
            cyclotomicConvCoeff a k ∈ mixedQuasiModularSubmodule Γ m := by
      refine sub_mem (Submodule.smul_mem _ _
        (normalizedThetaQuotDeriv_mem_mixedQuasiModularSubmodule ha m)) ?_
      refine Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _ ?_
      exact mono_weight_mixedQuasiModularSubmodule
        (Nat.le_of_lt (Finset.mem_range.mp hk)) (ih k (Finset.mem_range.mp hk))
    rw [← hrel] at hrhs
    simpa [smul_smul, inv_mul_cancel₀ hc] using
      Submodule.smul_mem (mixedQuasiModularSubmodule Γ m) c⁻¹ hrhs

end ConvolutionQuasiModular

/-! ### 2. Theorem 8.3 for $a \in \{-1, 0, 1\}$ -/

section TheoremQM01

/-- **Theorem 8.3 (`\label{QM01-1}`, sharp level)**: for $a \in \{-1, 0, 1\}$ and every
$t \in \mathbb{N}$, $U_t(a, q(\tau)) \in \widetilde{M}_{\le t}(\Gamma_1(N_a))$ where $N_1 = 3$,
$N_0 = 4$, and $N_{-1} = 6$. -/
theorem macMahonUpper_mem_mixedQuasiModularSubmodule_of_mem_cyclotomic {a : ℤ}
    (ha : a ∈ ({-1, 0, 1} : Finset ℤ)) (t : ℕ) :
    macMahonUpper (a : ℂ) t ∈ mixedQuasiModularSubmodule (Gamma1 (cyclotomicLevel a)) t := by
  induction t using Nat.strong_induction_on with
  | ind m ih =>
    have hrel : macMahonUpper (a : ℂ) m =
        cyclotomicConvCoeff a m -
          ∑ j ∈ Finset.range m,
            ((1 / ((a : ℂ) + 2) ^ (j + 1)) * halfBinom (j + 1)) •
              macMahonUpper (a : ℂ) (m - (j + 1)) := by
      ext τ
      have heq := cyclotomicConvCoeff_eq_add_sum a m τ
      simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      linear_combination -heq
    rw [hrel]
    refine sub_mem (cyclotomicConvCoeff_mem_mixedQuasiModularSubmodule ha m) ?_
    refine Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ ?_
    have hlt : m - (j + 1) < m := by
      have hjm := Finset.mem_range.mp hj; omega
    exact mono_weight_mixedQuasiModularSubmodule hlt.le (ih (m - (j + 1)) hlt)

/-- Uniform level-$12$ form of **Theorem 8.3**: for every
$a \in \{-1, 0, 1\}$ and $t \in \mathbb{N}$,
$U_t(a, q(\tau)) \in \widetilde{M}_{\le t}(\Gamma_1(12))$. -/
theorem macMahonUpper_mem_mixedQuasiModularSubmodule_gamma1_twelve {a : ℤ}
    (ha : a ∈ ({-1, 0, 1} : Finset ℤ)) (t : ℕ) :
    macMahonUpper (a : ℂ) t ∈ mixedQuasiModularSubmodule (Gamma1 12) t :=
  anti_group_mixedQuasiModularSubmodule
    (Gamma1_le_Gamma1_of_dvd (cyclotomicLevel_dvd_twelve ha)) t
    (macMahonUpper_mem_mixedQuasiModularSubmodule_of_mem_cyclotomic ha t)

/-- Uniform level-$24$ form of **Theorem 8.3** repairing the subgroup in
Remark 8.1: $U_t(a, q(\tau)) \in \widetilde{M}_{\le t}(\Gamma_1(24))$ for every
$a \in \{-1, 0, 1\}$ and $t \in \mathbb{N}$. -/
theorem macMahonUpper_mem_mixedQuasiModularSubmodule_gamma1_twentyFour {a : ℤ}
    (ha : a ∈ ({-1, 0, 1} : Finset ℤ)) (t : ℕ) :
    macMahonUpper (a : ℂ) t ∈ mixedQuasiModularSubmodule (Gamma1 24) t :=
  anti_group_mixedQuasiModularSubmodule
    (Gamma1_le_Gamma1_of_dvd (by decide : 12 ∣ 24)) t
    (macMahonUpper_mem_mixedQuasiModularSubmodule_gamma1_twelve ha t)

/-- **Theorem 8.3 (`\label{QM01-1}`, congruence-subgroup statement)**: for each fixed
$a \in \{-1, 0, 1\}$, there exists a congruence subgroup $\Gamma \le \mathrm{SL}_2(\mathbb{Z})$
such that $U_t(a, q(\tau)) \in \widetilde{M}_{\le t}(\Gamma)$ for every $t \in \mathbb{N}$. -/
theorem exists_isCongruenceSubgroup_macMahonUpper_mem_mixedQuasiModularSubmodule {a : ℤ}
    (ha : a ∈ ({-1, 0, 1} : Finset ℤ)) :
    ∃ Γ : Subgroup SL(2, ℤ), IsCongruenceSubgroup Γ ∧
      ∀ t : ℕ, macMahonUpper (a : ℂ) t ∈ mixedQuasiModularSubmodule Γ t :=
  ⟨Gamma1 (cyclotomicLevel a),
    ⟨cyclotomicLevel a, cyclotomicLevel_ne_zero a, Gamma_le_Gamma1 (cyclotomicLevel a)⟩,
    macMahonUpper_mem_mixedQuasiModularSubmodule_of_mem_cyclotomic ha⟩

end TheoremQM01

/-! ### 3. Remark 8.1 ($\Gamma_0(24)$ Parity Obstruction) and Non-Vacuity -/

section ParityObstruction

/-- If $-I \in \Gamma \le \mathrm{SL}_2(\mathbb{Z})$ and $\Gamma$ has finite index, then every
odd-weight quasimodular space $\widetilde{M}_k^{\le p}(\Gamma)$ vanishes. -/
theorem quasiModularSubmodule_eq_bot_of_neg_one_mem_of_odd {Γ : Subgroup SL(2, ℤ)}
    [Γ.FiniteIndex] (hneg : (-1 : SL(2, ℤ)) ∈ Γ) {k : ℤ} (hk : Odd k) (p : ℕ) :
    quasiModularSubmodule Γ k p = ⊥ := by
  rw [eq_bot_iff]; intro f hf
  obtain ⟨g, hg⟩ := (kanekoZagierEquiv Γ k p).surjective ⟨f, hf⟩
  have hg0 : g = 0 := by
    ext j τ
    have hkj : Odd (k - 2 * (j : ℤ)) := by
      obtain ⟨m, rfl⟩ := hk; exact ⟨m - (j : ℤ), by ring⟩
    have hneg_map : (-1 : GL (Fin 2) ℝ) ∈ Γ.map (mapGL ℝ) := ⟨-1, hneg, by simp⟩
    have hzero : g j = 0 := ModularForm.eq_zero_of_neg_one_mem hneg_map hkj (g j)
    rw [hzero]; rfl
  have hval := congrArg Subtype.val hg
  rw [hg0, map_zero, Submodule.coe_zero] at hval
  exact (Submodule.mem_bot ℂ).mpr hval.symm

private lemma norm_qParam_I_lt : ‖Function.Periodic.qParam 1 UpperHalfPlane.I‖ < 1 / 64 := by
  have hq_eq : Function.Periodic.qParam 1 UpperHalfPlane.I = cexp ((-2 * π : ℝ) : ℂ) := by
    simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one, UpperHalfPlane.coe_I]
    congr 1; push_cast; rw [mul_assoc, mul_assoc, I_mul_I]; ring
  rw [hq_eq, Complex.norm_exp, Complex.ofReal_re]
  have hpi : (3 : ℝ) < π := Real.pi_gt_three
  have hexp1 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hexp6 : (64 : ℝ) < Real.exp 6 := by
    have hpow : (2 : ℝ) ^ 6 < (Real.exp 1) ^ 6 := pow_lt_pow_left₀ hexp1 (by norm_num) (by decide)
    have hmul : Real.exp 6 = (Real.exp 1) ^ 6 := by
      rw [← Real.exp_nat_mul]; simp
    rw [hmul]; linarith
  have hlt : Real.exp (-2 * π) < Real.exp (-6) := Real.exp_lt_exp.mpr (by linarith)
  have h64 : Real.exp (-6) < 1 / 64 := by
    rw [Real.exp_neg, one_div]; exact inv_lt_inv₀ (by positivity) (by norm_num) |>.mpr hexp6
  exact hlt.trans h64

private lemma norm_macMahonUpper_one_I_lt {a : ℤ} (ha : a ∈ ({-1, 0, 1} : Finset ℤ)) :
    ‖macMahonUpper (a : ℂ) 1 UpperHalfPlane.I‖ < 1 / 12 := by
  set q : ℂ := Function.Periodic.qParam 1 UpperHalfPlane.I
  have hq_lt : ‖q‖ < 1 / 64 := norm_qParam_I_lt
  have hq1 : ‖q‖ < 1 := hq_lt.trans (by norm_num)
  have ha_le : ‖(a : ℂ)‖ ≤ 1 := by
    rcases Finset.mem_insert.mp ha with rfl | h1
    · simp
    · rcases Finset.mem_insert.mp h1 with rfl | h2
      · simp
      · obtain rfl := Finset.mem_singleton.mp h2; simp
  have hterm_le (n : ℕ) : ‖macMahonTerm (a : ℂ) q (n + 1)‖ ≤ 2 * ‖q‖ ^ (n + 1) := by
    have hqn_le : ‖q‖ ^ (n + 1) ≤ 1 / 64 := by
      have hpow : ‖q‖ ^ (n + 1) ≤ ‖q‖ ^ 1 :=
        pow_le_pow_of_le_one (norm_nonneg q) hq1.le (Nat.le_add_left 1 n)
      rw [pow_one] at hpow; exact hpow.trans hq_lt.le
    have hadd_le : ‖(a : ℂ) * q ^ (n + 1) + q ^ (2 * (n + 1))‖ ≤ 1 / 2 := by
      have h2n : ‖q ^ (2 * (n + 1))‖ ≤ (1 / 64) ^ 2 := by
        rw [norm_pow, mul_comm 2, pow_mul]
        exact pow_le_pow_left₀ (by positivity) hqn_le 2
      have h1n : ‖(a : ℂ) * q ^ (n + 1)‖ ≤ 1 / 64 := by
        rw [norm_mul, norm_pow]
        exact (mul_le_mul ha_le hqn_le (by positivity) (by norm_num)).trans (by norm_num)
      exact (norm_add_le _ _).trans (by linarith)
    have hden_ge : (1 / 2 : ℝ) ≤ ‖1 + (a : ℂ) * q ^ (n + 1) + q ^ (2 * (n + 1))‖ := by
      have hsub := norm_sub_norm_le (1 : ℂ) (-((a : ℂ) * q ^ (n + 1) + q ^ (2 * (n + 1))))
      rw [norm_one, norm_neg, sub_neg_eq_add, ← add_assoc] at hsub
      linarith
    rw [macMahonTerm_def, norm_div, norm_pow]
    exact (div_le_div_of_nonneg_left (by positivity) (by norm_num) hden_ge).trans (by
      rw [div_div_eq_mul_div, div_one]; ring_nf; rfl)
  have hs_norm : Summable fun n : ℕ ↦ ‖macMahonTerm (a : ℂ) q (n + 1)‖ :=
    summable_norm_macMahonTerm (a : ℂ) hq1
  have hs_geom : Summable fun n : ℕ ↦ 2 * ‖q‖ ^ (n + 1) :=
    (((summable_geometric_of_lt_one (norm_nonneg q) hq1).mul_left ‖q‖).congr fun n ↦ by
      rw [pow_succ']).mul_left 2
  have hsum_eq : (∑' n : ℕ, 2 * ‖q‖ ^ (n + 1)) = 2 * ‖q‖ * (1 - ‖q‖)⁻¹ := by
    simp_rw [pow_succ', ← mul_assoc]
    rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg q) hq1]
  rw [macMahonUpper_apply, macMahonSeries_one]
  refine lt_of_le_of_lt
    ((norm_tsum_le_tsum_norm hs_norm).trans (hs_norm.tsum_le_tsum hterm_le hs_geom)) ?_
  rw [hsum_eq]
  have hden_ge : (63 / 64 : ℝ) < 1 - ‖q‖ := by linarith
  have hinv_lt : (1 - ‖q‖)⁻¹ < 64 / 63 := by
    rw [show (64 / 63 : ℝ) = (63 / 64)⁻¹ by norm_num]
    exact inv_strictAnti₀ (by norm_num) hden_ge
  have hmul : 2 * ‖q‖ * (1 - ‖q‖)⁻¹ < 2 * (1 / 64) * (64 / 63) :=
    mul_lt_mul' (by linarith) hinv_lt (by positivity) (by norm_num)
  linarith

private lemma cyclotomic_weight_one_modular_ne_zero {a : ℤ}
    (ha : a ∈ ({-1, 0, 1} : Finset ℤ)) :
    (fun τ : ℍ ↦ macMahonUpper (a : ℂ) 1 τ + 1 / (2 * ((a : ℂ) + 2))) ≠ 0 := by
  intro h0
  have hI := congrFun h0 UpperHalfPlane.I
  rw [Pi.zero_apply] at hI
  have hc_ge : (1 / 6 : ℝ) ≤ ‖(1 : ℂ) / (2 * ((a : ℂ) + 2))‖ := by
    rcases Finset.mem_insert.mp ha with rfl | h1
    · norm_num [show ((-1 : ℤ) : ℂ) + 2 = 1 by norm_num]
    · rcases Finset.mem_insert.mp h1 with rfl | h2
      · norm_num [show ((0 : ℤ) : ℂ) + 2 = 2 by norm_num]
      · obtain rfl := Finset.mem_singleton.mp h2
        norm_num [show ((1 : ℤ) : ℂ) + 2 = 3 by norm_num]
  have hnorm_u := norm_macMahonUpper_one_I_lt ha
  have hnorm_sum : (1 / 12 : ℝ) <
      ‖macMahonUpper (a : ℂ) 1 UpperHalfPlane.I + 1 / (2 * ((a : ℂ) + 2))‖ := by
    have hsub := norm_sub_norm_le (1 / (2 * ((a : ℂ) + 2)))
      (-macMahonUpper (a : ℂ) 1 UpperHalfPlane.I)
    rw [norm_neg, sub_neg_eq_add, add_comm (1 / (2 * ((a : ℂ) + 2)))] at hsub
    linarith
  rw [hI, norm_zero] at hnorm_sum
  linarith

private lemma sum_range_ite_le' {M K : ℕ} (hKM : K ≤ M) (f : ℕ → ℍ → ℂ) :
    (∑ k ∈ Finset.range (M + 1), if k ≤ K then f k else 0) =
      ∑ k ∈ Finset.range (K + 1), f k := by
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hKM))
    (fun k _ hk ↦ ite_eq_right fun hle ↦ hk (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)))]
  exact Finset.sum_congr rfl fun k hk ↦ ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

private lemma mixedQuasiModularSubmodule_eq_iSup_prod' (Γ : Subgroup SL(2, ℤ)) (W : ℕ) :
    mixedQuasiModularSubmodule Γ W =
      ⨆ kp : Fin (W + 1) × ℕ, quasiModularSubmodule Γ (kp.1 : ℤ) kp.2 := by
  rw [mixedQuasiModularSubmodule_def]; apply le_antisymm
  · exact iSup₂_le fun k hk ↦ iSup_le fun p ↦ le_iSup
      (fun kp : Fin (W + 1) × ℕ ↦ quasiModularSubmodule Γ (kp.1 : ℤ) kp.2)
      (⟨k, Finset.mem_range.mp hk⟩, p)
  · exact iSup_le fun kp ↦ le_iSup₂_of_le (kp.1 : ℕ) (Finset.mem_range.mpr kp.1.isLt)
      (le_iSup (fun p : ℕ ↦ quasiModularSubmodule Γ ((kp.1 : ℕ) : ℤ) p) kp.2)

/-- **Remark 8.1 obstruction (`main.tex` line 694)**: for every $a \in \{-1, 0, 1\}$, every
$N \ge 1$, and every $W \in \mathbb{N}$, $U_1(a, q(\tau)) \notin \widetilde{M}_{\le W}(\Gamma_0(N))$
(in particular $U_1(a, q(\tau)) \notin \widetilde{M}_{\le 1}(\Gamma_0(24))$). -/
theorem macMahonUpper_one_notMem_mixedQuasiModularSubmodule_gamma0 {a : ℤ}
    (ha : a ∈ ({-1, 0, 1} : Finset ℤ)) (N : ℕ) [NeZero N] (W : ℕ) :
    macMahonUpper (a : ℂ) 1 ∉ mixedQuasiModularSubmodule (Gamma0 N) W := by
  intro hU1
  let f : ℍ → ℂ := fun τ ↦ macMahonUpper (a : ℂ) 1 τ + 1 / (2 * ((a : ℂ) + 2))
  have hf_mix : f ∈ mixedQuasiModularSubmodule (Gamma0 N) W := by
    change macMahonUpper (a : ℂ) 1 + Function.const ℍ (1 / (2 * ((a : ℂ) + 2))) ∈ _
    exact add_mem hU1 (const_mem_mixedQuasiModularSubmodule (Gamma0 N) W _)
  have hf_pure : f ∈ quasiModularSubmodule (Gamma1 (cyclotomicLevel a)) 1 0 := by
    have hsc : ((2 * π * I) / deriv (cyclotomicCoord a) (cyclotomicBasePoint a)) •
        normalizedThetaQuotDeriv (cyclotomicBasePoint a) 1 = f := by
      ext τ
      have h2piI : (2 * (π : ℂ) * I) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          I_ne_zero
      have hdy := deriv_cyclotomicCoord_basePoint_ne_zero ha
      rw [Pi.smul_apply, smul_eq_mul, normalizedThetaQuotDeriv_one_eq ha τ]
      dsimp [f]
      field_simp [h2piI, hdy]
    rw [← hsc]
    exact Submodule.smul_mem _ _ (normalizedThetaQuotDeriv_mem_quasiModularSubmodule ha 1)
  have hfin : ∃ (K p : ℕ) (g : ℕ → ℍ → ℂ),
      (∀ k ≤ K, g k ∈ quasiModularSubmodule (Gamma0 N) (k : ℤ) p) ∧
        f = ∑ k ∈ Finset.range (K + 1), g k := by
    rw [mixedQuasiModularSubmodule_eq_iSup_prod'] at hf_mix
    refine Submodule.iSup_induction _
      (motive := fun x : ℍ → ℂ ↦ ∃ (K p : ℕ) (g : ℕ → ℍ → ℂ),
        (∀ k ≤ K, g k ∈ quasiModularSubmodule (Gamma0 N) (k : ℤ) p) ∧
          x = ∑ k ∈ Finset.range (K + 1), g k) hf_mix ?_ ?_ ?_
    · rintro ⟨k, p⟩ x hx
      refine ⟨(k : ℕ), p, fun m ↦ if m = (k : ℕ) then x else 0, fun m _ ↦ ?_, by simp⟩
      dsimp only; split_ifs with hmk
      · rwa [hmk]
      · exact zero_mem _
    · exact ⟨0, 0, fun _ ↦ 0, fun _ _ ↦ zero_mem _, by simp⟩
    · rintro x y ⟨K₁, p₁, g₁, hg₁, rfl⟩ ⟨K₂, p₂, g₂, hg₂, rfl⟩
      refine ⟨max K₁ K₂, max p₁ p₂,
        fun m ↦ (if m ≤ K₁ then g₁ m else 0) + (if m ≤ K₂ then g₂ m else 0), fun m _ ↦ ?_, ?_⟩
      · dsimp only; refine add_mem ?_ ?_
        · split_ifs with hm
          · exact mono_depth_quasiModularSubmodule (le_max_left p₁ p₂) (hg₁ m hm)
          · exact zero_mem _
        · split_ifs with hm
          · exact mono_depth_quasiModularSubmodule (le_max_right p₁ p₂) (hg₂ m hm)
          · exact zero_mem _
      · rw [Finset.sum_add_distrib, sum_range_ite_le' (le_max_left K₁ K₂),
          sum_range_ite_le' (le_max_right K₁ K₂)]
  obtain ⟨K, p, g, hg, hf_sum⟩ := hfin
  have : (Gamma0 N).FiniteIndex :=
    IsCongruenceSubgroup.finiteIndex ⟨N, NeZero.ne N, Gamma_le_Gamma0 N⟩
  have hg1_zero : 1 ≤ K → g 1 = 0 := fun h1K ↦ by
    have hbot := quasiModularSubmodule_eq_bot_of_neg_one_mem_of_odd
      (neg_one_mem_Gamma0 (N := N)) odd_one p
    have hg1 := hg 1 h1K
    rw [Nat.cast_one, hbot, Submodule.mem_bot] at hg1
    exact hg1
  set M : ℕ := Nat.lcm (cyclotomicLevel a) N
  have hM_ne : M ≠ 0 := Nat.lcm_ne_zero (cyclotomicLevel_ne_zero a) (NeZero.ne N)
  set Γ' : Subgroup SL(2, ℤ) := Gamma M
  have : Γ'.FiniteIndex := IsCongruenceSubgroup.finiteIndex ⟨M, hM_ne, le_rfl⟩
  have hΓ'_1 : Γ' ≤ Gamma1 (cyclotomicLevel a) :=
    (Gamma_le_Gamma_of_dvd (Nat.dvd_lcm_left (cyclotomicLevel a) N)).trans (Gamma_le_Gamma1 _)
  have hΓ'_0 : Γ' ≤ Gamma0 N :=
    (Gamma_le_Gamma_of_dvd (Nat.dvd_lcm_right (cyclotomicLevel a) N)).trans (Gamma_le_Gamma0 N)
  set K' : ℕ := max K 1
  let h : ℕ → ℍ → ℂ := fun k ↦
    (if k = 1 then -f else 0) + (if k ≤ K ∧ k ≠ 1 then g k else 0)
  have hh_mem : ∀ k ≤ K', h k ∈ quasiModularSubmodule Γ' (k : ℤ) p := fun k _ ↦ by
    refine add_mem ?_ ?_
    · split_ifs with hk1
      · subst hk1
        exact neg_mem (mono_depth_quasiModularSubmodule (Nat.zero_le p)
          (anti_group_quasiModularSubmodule hΓ'_1 1 0 hf_pure))
      · exact zero_mem _
    · split_ifs with hk
      · exact anti_group_quasiModularSubmodule hΓ'_0 (k : ℤ) p (hg k hk.1)
      · exact zero_mem _
  have hsum_g : (∑ k ∈ Finset.range (K' + 1), if k ≤ K ∧ k ≠ 1 then g k else 0) = f := by
    have heq : (∑ k ∈ Finset.range (K' + 1), if k ≤ K ∧ k ≠ 1 then g k else 0) =
        ∑ k ∈ Finset.range (K' + 1), if k ≤ K then g k else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : k ≤ K
      · by_cases hk1 : k = 1
        · subst hk1; simp [hg1_zero hk]
        · simp [hk, hk1]
      · simp [hk]
    rw [heq, sum_range_ite_le' (le_max_left K 1), ← hf_sum]
  have h1K' : 1 ∈ Finset.range (K' + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_right K 1))
  have hh_sum : ∑ k ∈ Finset.range (K' + 1), h k = 0 := by
    simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', h1K', ↓reduceIte, hsum_g,
      neg_add_cancel]
  have hh1 := eq_zero_of_sum_mem_quasiModularSubmodule hh_mem hh_sum 1 (le_max_right K 1)
  have hf_zero : f = 0 := by
    dsimp [h] at hh1
    simp only [↓reduceIte, not_true_eq_false, and_false, add_zero] at hh1
    exact neg_eq_zero.mp hh1
  exact cyclotomic_weight_one_modular_ne_zero ha hf_zero

/-- Explicit refutation of Remark 8.1 (`main.tex` line 694): $U_t(a, q)$ does not belong to
$\widetilde{M}_{\le t}(\Gamma_0(24))$ for all $t \in \mathbb{N}$ (it already fails at $t = 1$)
for any $a \in \{-1, 0, 1\}$. -/
theorem not_forall_macMahonUpper_mem_mixedQuasiModularSubmodule_gamma0_twentyFour {a : ℤ}
    (ha : a ∈ ({-1, 0, 1} : Finset ℤ)) :
    ¬ ∀ t : ℕ, macMahonUpper (a : ℂ) t ∈ mixedQuasiModularSubmodule (Gamma0 24) t :=
  fun h ↦ macMahonUpper_one_notMem_mixedQuasiModularSubmodule_gamma0 ha 24 1 (h 1)

/-- Non-vacuity witness: $U_1(a, q(\tau)) \neq 0$ for every $a \in \{-1, 0, 1\}$. -/
theorem macMahonUpper_one_ne_zero_of_mem_cyclotomic {a : ℤ}
    (ha : a ∈ ({-1, 0, 1} : Finset ℤ)) : macMahonUpper (a : ℂ) 1 ≠ 0 :=
  fun h0 ↦ macMahonUpper_one_notMem_mixedQuasiModularSubmodule_gamma0 ha 24 1
    (h0.symm ▸ zero_mem _)

end ParityObstruction

/-! ### 4. Unified All-Parameter Quasimodularity ($a \in \{-2, -1, 0, 1, 2\}$) -/

section AllParameters

/-- Sharp congruence subgroup hosting $U_t(a, q(\tau))$ across $a \in \{-2, -1, 0, 1, 2\}$:
$\mathrm{SL}_2(\mathbb{Z})$ at $a = -2$, $\Gamma_0(2)$ at $a = 2$, and $\Gamma_1(N_a)$ for
$a \in \{-1, 0, 1\}$. -/
def macMahonSubgroup (a : ℤ) : Subgroup SL(2, ℤ) :=
  if a = -2 then ⊤ else if a = 2 then Gamma0 2 else Gamma1 (cyclotomicLevel a)

theorem macMahonSubgroup_def (a : ℤ) :
    macMahonSubgroup a =
      if a = -2 then ⊤ else if a = 2 then Gamma0 2 else Gamma1 (cyclotomicLevel a) := (rfl)

/-- Sharp mixed-weight degree bound for $U_t(a, q(\tau))$: $2t$ for $a = \pm 2$ and $t$ for
$a \in \{-1, 0, 1\}$. -/
def macMahonWeight (a : ℤ) (t : ℕ) : ℕ :=
  if a = -2 ∨ a = 2 then 2 * t else t

theorem macMahonWeight_def (a : ℤ) (t : ℕ) :
    macMahonWeight a t = if a = -2 ∨ a = 2 then 2 * t else t := (rfl)

/-- Every subgroup `macMahonSubgroup a` for $a \in \{-2, -1, 0, 1, 2\}$ is a congruence subgroup
of $\mathrm{SL}_2(\mathbb{Z})$. -/
theorem isCongruenceSubgroup_macMahonSubgroup {a : ℤ} (ha : a ∈ macMahonParamSet) :
    IsCongruenceSubgroup (macMahonSubgroup a) := by
  rw [macMahonSubgroup_def]
  rcases mem_macMahonParamSet.mp ha with rfl | rfl | rfl | rfl | rfl
  · simp only [↓reduceIte]; exact ⟨1, one_ne_zero, le_top⟩
  · simp only [show (-1 : ℤ) ≠ -2 by decide, show (-1 : ℤ) ≠ 2 by decide, ↓reduceIte]
    exact ⟨cyclotomicLevel (-1), cyclotomicLevel_ne_zero (-1), Gamma_le_Gamma1 _⟩
  · simp only [show (0 : ℤ) ≠ -2 by decide, show (0 : ℤ) ≠ 2 by decide, ↓reduceIte]
    exact ⟨cyclotomicLevel 0, cyclotomicLevel_ne_zero 0, Gamma_le_Gamma1 _⟩
  · simp only [show (1 : ℤ) ≠ -2 by decide, show (1 : ℤ) ≠ 2 by decide, ↓reduceIte]
    exact ⟨cyclotomicLevel 1, cyclotomicLevel_ne_zero 1, Gamma_le_Gamma1 _⟩
  · simp only [show (2 : ℤ) ≠ -2 by decide, ↓reduceIte]
    exact ⟨2, by decide, Gamma_le_Gamma0 2⟩

/-- **Unified all-parameter quasimodularity (sharp level and weight)**: for every
$a \in \{-2, -1, 0, 1, 2\}$ and every $t \in \mathbb{N}$,
$U_t(a, q(\tau)) \in \widetilde{M}_{\le \mathrm{macMahonWeight}(a, t)}
(\mathrm{macMahonSubgroup}(a))$.
-/
theorem macMahonUpper_mem_mixedQuasiModularSubmodule_of_mem_macMahonParamSet {a : ℤ}
    (ha : a ∈ macMahonParamSet) (t : ℕ) :
    macMahonUpper (a : ℂ) t ∈
      mixedQuasiModularSubmodule (macMahonSubgroup a) (macMahonWeight a t) := by
  rw [macMahonSubgroup_def, macMahonWeight_def]
  rcases mem_macMahonParamSet.mp ha with rfl | rfl | rfl | rfl | rfl
  · simpa using macMahonUpper_neg_two_mem_mixedQuasiModularSubmodule t
  · simpa using macMahonUpper_mem_mixedQuasiModularSubmodule_of_mem_cyclotomic
      (a := -1) (by simp) t
  · simpa using macMahonUpper_mem_mixedQuasiModularSubmodule_of_mem_cyclotomic
      (a := 0) (by simp) t
  · simpa using macMahonUpper_mem_mixedQuasiModularSubmodule_of_mem_cyclotomic
      (a := 1) (by simp) t
  · simpa using macMahonUpper_two_mem_mixedQuasiModularSubmodule t

/-- **Unified all-parameter quasimodularity on $\Gamma_1(12)$**: for every
$a \in \{-2, -1, 0, 1, 2\}$ and every $t \in \mathbb{N}$,
$U_t(a, q(\tau)) \in \widetilde{M}_{\le 2t}(\Gamma_1(12))$. -/
theorem macMahonUpper_mem_mixedQuasiModularSubmodule_gamma1_twelve_of_mem_macMahonParamSet
    {a : ℤ} (ha : a ∈ macMahonParamSet) (t : ℕ) :
    macMahonUpper (a : ℂ) t ∈ mixedQuasiModularSubmodule (Gamma1 12) (2 * t) := by
  rcases mem_macMahonParamSet.mp ha with rfl | rfl | rfl | rfl | rfl
  · simpa using anti_group_mixedQuasiModularSubmodule le_top (2 * t)
      (macMahonUpper_neg_two_mem_mixedQuasiModularSubmodule t)
  · exact mono_weight_mixedQuasiModularSubmodule (by omega)
      (macMahonUpper_mem_mixedQuasiModularSubmodule_gamma1_twelve (a := -1) (by simp) t)
  · exact mono_weight_mixedQuasiModularSubmodule (by omega)
      (macMahonUpper_mem_mixedQuasiModularSubmodule_gamma1_twelve (a := 0) (by simp) t)
  · exact mono_weight_mixedQuasiModularSubmodule (by omega)
      (macMahonUpper_mem_mixedQuasiModularSubmodule_gamma1_twelve (a := 1) (by simp) t)
  · have hsub : Gamma1 12 ≤ Gamma0 2 :=
      (Gamma1_in_Gamma0 12).trans (Gamma0_le_Gamma0_of_dvd (by decide : 2 ∣ 12))
    simpa using anti_group_mixedQuasiModularSubmodule hsub (2 * t)
      (macMahonUpper_two_mem_mixedQuasiModularSubmodule t)

/-- **Unified all-parameter quasimodularity on $\Gamma_1(24)$**: for every
$a \in \{-2, -1, 0, 1, 2\}$ and every $t \in \mathbb{N}$,
$U_t(a, q(\tau)) \in \widetilde{M}_{\le 2t}(\Gamma_1(24))$. -/
theorem macMahonUpper_mem_mixedQuasiModularSubmodule_gamma1_twentyFour_of_mem_macMahonParamSet
    {a : ℤ} (ha : a ∈ macMahonParamSet) (t : ℕ) :
    macMahonUpper (a : ℂ) t ∈ mixedQuasiModularSubmodule (Gamma1 24) (2 * t) :=
  anti_group_mixedQuasiModularSubmodule (Gamma1_le_Gamma1_of_dvd (by decide : 12 ∣ 24)) (2 * t)
    (macMahonUpper_mem_mixedQuasiModularSubmodule_gamma1_twelve_of_mem_macMahonParamSet ha t)

end AllParameters

end Papers.arxiv_2409_20400

end
