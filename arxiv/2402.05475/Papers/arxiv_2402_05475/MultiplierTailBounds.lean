module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kushpel, "Optimal linear
   approximation and isometric extensions", arXiv:2402.05475v1, https://arxiv.org/abs/2402.05475.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2402.05475/README.md.
-/

public import Papers.arxiv_2402_05475.MultiplierDuality
public import PaperLib.Analysis.Fourier.CircleFractionalIntegral

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Multiplier Tail Convergence and Preabsolute-Width Upper Bounds

Operator-norm Cauchy convergence and quantitative tail estimates for `truncMultiplierCLM` across
all smoothness regimes in Section 3 of Alexander Kushpel, *"Optimal linear approximation and
isometric extensions"* (`arXiv:2402.05475v1`), proved under standard Lean axioms:

1. **Harmonic block sums and `L^p`–`L^q` comparisons**: exact Fourier coefficients and a.e.
   representatives of finite `harmBlockLpCLM` sums, `q ≤ p` norm monotonicity, and tail identities
   for `truncMultiplierCLM M - truncMultiplierCLM N`.
2. **Power and super-small smoothness tail bounds (`1 < p, q < ∞`)**: `q ≤ p` Stechkin bounds,
   `p < q` periodic Hardy–Littlewood–Sobolev bounds (`AddCircle.eLpNorm_monotoneCosMultiplier_le`),
   and unified `φ(k) * k ^ (-max (1 / p - 1 / q) 0)` convergence and width upper bounds.
3. **Exponential smoothness tail bounds**: level-set block Nikolskii–Stechkin bounds for
   `exp (-μ k ^ γ)` (`0 < γ < 1`, `μ > 0`) and single-mode geometric tail bounds for `γ ≥ 1`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2402_05475

local instance instFactPosTwoPiTail : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### 1. Finite Harmonic Block Sums and `L^p`–`L^q` Tail Identities -/

section HarmBlockSums

private lemma coeFn_sum_smul_harmBlockLpCLM {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (s : Finset ℕ) (hs : ∀ k ∈ s, 1 ≤ k) (c : ℕ → ℝ) (g : CircleHaarLp p) :
    ((∑ k ∈ s, c k • harmBlockLpCLM k p q g : CircleHaarLp q) :
        AddCircle (2 * Real.pi) → ℝ) =ᵐ[AddCircle.haarAddCircle]
      fun x ↦ ∑ k ∈ s, c k * AddCircle.harmBlock k g x := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero ℝ q AddCircle.haarAddCircle
  | @insert k s hks ih =>
    have hk1 : 1 ≤ k := hs k (Finset.mem_insert_self k s)
    have ih' := ih fun m hm ↦ hs m (Finset.mem_insert_of_mem hm)
    rw [Finset.sum_insert hks]
    filter_upwards [Lp.coeFn_add (c k • harmBlockLpCLM k p q g)
        (∑ m ∈ s, c m • harmBlockLpCLM m p q g),
      Lp.coeFn_smul (c k) (harmBlockLpCLM k p q g),
      coeFn_harmBlockLpCLM hk1 p q g, ih'] with x hadd hsm hk_ae htail
    rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, hk_ae, htail, Finset.sum_insert hks]

private lemma coeFn_sum_smul_harmBlockLp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (s : Finset ℕ) (hs : ∀ k ∈ s, 1 ≤ k) (c : ℕ → ℝ) (g : CircleHaarLp p) :
    ((∑ k ∈ s, c k • AddCircle.harmBlockLp k g : CircleHaarLp p) :
        AddCircle (2 * Real.pi) → ℝ) =ᵐ[AddCircle.haarAddCircle]
      fun x ↦ ∑ k ∈ s, c k * AddCircle.harmBlock k g x := by
  have heq : (∑ k ∈ s, c k • AddCircle.harmBlockLp k g : CircleHaarLp p) =
      ∑ k ∈ s, c k • harmBlockLpCLM k p p g :=
    Finset.sum_congr rfl fun k hk ↦ by rw [harmBlockLpCLM_self_eq (hs k hk) p g]
  rw [heq]
  exact coeFn_sum_smul_harmBlockLpCLM s hs c g

private lemma realCosCoeff_sum_smul_harmBlockLpCLM {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (s : Finset ℕ) (hs : ∀ k ∈ s, 1 ≤ k) (c : ℕ → ℝ) (g : CircleHaarLp p) (j : ℕ) :
    AddCircle.realCosCoeff
        ((∑ k ∈ s, c k • harmBlockLpCLM k p q g : CircleHaarLp q) :
          AddCircle (2 * Real.pi) → ℝ) j =
      if j ∈ s then c j * AddCircle.realCosCoeff g j else 0 := by
  classical
  rw [← realCosCoeffCLM_apply j q, map_sum]
  have hterm : (∑ k ∈ s, realCosCoeffCLM j q (c k • harmBlockLpCLM k p q g)) =
      ∑ k ∈ s, if j = k then c k * AddCircle.realCosCoeff g k else 0 :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [map_smul, smul_eq_mul, realCosCoeffCLM_apply,
        realCosCoeff_harmBlockLpCLM (hs k hk) p q g j]
      split_ifs <;> simp
  rw [hterm]
  split_ifs with hj
  · exact (Finset.sum_eq_single j
      (fun k _ hkj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hkj)
      (fun h ↦ absurd hj h)).trans (ite_eq_left_iff.mpr fun h ↦ absurd rfl h)
  · exact Finset.sum_eq_zero fun k hk ↦
      ite_eq_right_iff.mpr fun h ↦ absurd (h.symm ▸ hk) hj

private lemma realSinCoeff_sum_smul_harmBlockLpCLM {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (s : Finset ℕ) (hs : ∀ k ∈ s, 1 ≤ k) (c : ℕ → ℝ) (g : CircleHaarLp p) (j : ℕ) :
    AddCircle.realSinCoeff
        ((∑ k ∈ s, c k • harmBlockLpCLM k p q g : CircleHaarLp q) :
          AddCircle (2 * Real.pi) → ℝ) j =
      if j ∈ s then c j * AddCircle.realSinCoeff g j else 0 := by
  classical
  rw [← realSinCoeffCLM_apply j q, map_sum]
  have hterm : (∑ k ∈ s, realSinCoeffCLM j q (c k • harmBlockLpCLM k p q g)) =
      ∑ k ∈ s, if j = k then c k * AddCircle.realSinCoeff g k else 0 :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [map_smul, smul_eq_mul, realSinCoeffCLM_apply,
        realSinCoeff_harmBlockLpCLM (hs k hk) p q g j]
      split_ifs <;> simp
  rw [hterm]
  split_ifs with hj
  · exact (Finset.sum_eq_single j
      (fun k _ hkj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hkj)
      (fun h ↦ absurd hj h)).trans (ite_eq_left_iff.mpr fun h ↦ absurd rfl h)
  · exact Finset.sum_eq_zero fun k hk ↦
      ite_eq_right_iff.mpr fun h ↦ absurd (h.symm ▸ hk) hj

private lemma realCosCoeff_sum_smul_harmBlockLp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (s : Finset ℕ) (hs : ∀ k ∈ s, 1 ≤ k) (c : ℕ → ℝ) (g : CircleHaarLp p) (j : ℕ) :
    AddCircle.realCosCoeff
        ((∑ k ∈ s, c k • AddCircle.harmBlockLp k g : CircleHaarLp p) :
          AddCircle (2 * Real.pi) → ℝ) j =
      if j ∈ s then c j * AddCircle.realCosCoeff g j else 0 := by
  have heq : (∑ k ∈ s, c k • AddCircle.harmBlockLp k g : CircleHaarLp p) =
      ∑ k ∈ s, c k • harmBlockLpCLM k p p g :=
    Finset.sum_congr rfl fun k hk ↦ by rw [harmBlockLpCLM_self_eq (hs k hk) p g]
  rw [heq]
  exact realCosCoeff_sum_smul_harmBlockLpCLM s hs c g j

private lemma realSinCoeff_sum_smul_harmBlockLp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (s : Finset ℕ) (hs : ∀ k ∈ s, 1 ≤ k) (c : ℕ → ℝ) (g : CircleHaarLp p) (j : ℕ) :
    AddCircle.realSinCoeff
        ((∑ k ∈ s, c k • AddCircle.harmBlockLp k g : CircleHaarLp p) :
          AddCircle (2 * Real.pi) → ℝ) j =
      if j ∈ s then c j * AddCircle.realSinCoeff g j else 0 := by
  have heq : (∑ k ∈ s, c k • AddCircle.harmBlockLp k g : CircleHaarLp p) =
      ∑ k ∈ s, c k • harmBlockLpCLM k p p g :=
    Finset.sum_congr rfl fun k hk ↦ by rw [harmBlockLpCLM_self_eq (hs k hk) p g]
  rw [heq]
  exact realSinCoeff_sum_smul_harmBlockLpCLM s hs c g j

private lemma norm_sum_smul_harmBlockLpCLM_le_of_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hqp : q ≤ p) (s : Finset ℕ) (hs : ∀ k ∈ s, 1 ≤ k) (c : ℕ → ℝ) (g : CircleHaarLp p) :
    ‖∑ k ∈ s, c k • harmBlockLpCLM k p q g‖ ≤
      ‖∑ k ∈ s, c k • AddCircle.harmBlockLp k g‖ := by
  let u : CircleHaarLp q := ∑ k ∈ s, c k • harmBlockLpCLM k p q g
  let v : CircleHaarLp p := ∑ k ∈ s, c k • AddCircle.harmBlockLp k g
  have hae : (u : AddCircle (2 * Real.pi) → ℝ) =ᵐ[AddCircle.haarAddCircle]
      (v : AddCircle (2 * Real.pi) → ℝ) :=
    (coeFn_sum_smul_harmBlockLpCLM s hs c g).trans (coeFn_sum_smul_harmBlockLp s hs c g).symm
  have hel : eLpNorm (u : AddCircle (2 * Real.pi) → ℝ) q AddCircle.haarAddCircle ≤
      eLpNorm (v : AddCircle (2 * Real.pi) → ℝ) p AddCircle.haarAddCircle := by
    rw [eLpNorm_congr_ae hae]
    exact MeasureTheory.eLpNorm_le_eLpNorm_of_exponent_le hqp
  rw [Lp.norm_def, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp v).eLpNorm_ne_top hel

private lemma truncMultiplierCLM_sub_eq {lam : ℕ → ℝ} {β : ℝ} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {N M : ℕ} (hNM : N ≤ M) (f : CircleHaarLp p) :
    truncMultiplierCLM lam β p q hp1 hp_top M f -
        truncMultiplierCLM lam β p q hp1 hp_top N f =
      ∑ k ∈ Finset.Ioc N M,
        lam k • harmBlockLpCLM k p q (AddCircle.phaseShiftLp (2 * Real.pi) p hp1 hp_top β f) := by
  let g := AddCircle.phaseShiftLp (2 * Real.pi) p hp1 hp_top β f
  have hIoc1 : ∀ k ∈ Finset.Ioc N M, 1 ≤ k := fun k hk ↦ by
    have := (Finset.mem_Ioc.mp hk).1; omega
  refine ext_realCosSinCoeff_Lp (p := q) ?_ ?_ ?_
  · rw [← realCosCoeffCLM_apply 0 q, map_sub, realCosCoeffCLM_apply, realCosCoeffCLM_apply,
      realCosCoeff_truncMultiplierCLM, realCosCoeff_truncMultiplierCLM,
      realCosCoeff_sum_smul_harmBlockLpCLM (Finset.Ioc N M) hIoc1 lam g 0]
    simp
  · intro j hj
    rw [← realCosCoeffCLM_apply j q, map_sub, realCosCoeffCLM_apply, realCosCoeffCLM_apply,
      realCosCoeff_truncMultiplierCLM, realCosCoeff_truncMultiplierCLM,
      realCosCoeff_sum_smul_harmBlockLpCLM (Finset.Ioc N M) hIoc1 lam g j,
      realCosCoeff_phaseShiftLp p hp1 hp_top β f hj]
    by_cases hjN : j ≤ N <;> by_cases hjM : j ≤ M
    · have hj1 : j ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨hj, hjM⟩
      have hj2 : j ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hj, hjN⟩
      have hj3 : j ∉ Finset.Ioc N M := by simp [Finset.mem_Ioc]; omega
      simp [hj1, hj2, hj3]
    · omega
    · have hj1 : j ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨hj, hjM⟩
      have hj2 : j ∉ Finset.Icc 1 N := by simp [Finset.mem_Icc]; omega
      have hj3 : j ∈ Finset.Ioc N M := Finset.mem_Ioc.mpr ⟨by omega, hjM⟩
      simp [hj1, hj2, hj3]
    · have hj1 : j ∉ Finset.Icc 1 M := by simp [Finset.mem_Icc]; omega
      have hj2 : j ∉ Finset.Icc 1 N := by simp [Finset.mem_Icc]; omega
      have hj3 : j ∉ Finset.Ioc N M := by simp [Finset.mem_Ioc]; omega
      simp [hj1, hj2, hj3]
  · intro j hj
    rw [← realSinCoeffCLM_apply j q, map_sub, realSinCoeffCLM_apply, realSinCoeffCLM_apply,
      realSinCoeff_truncMultiplierCLM, realSinCoeff_truncMultiplierCLM,
      realSinCoeff_sum_smul_harmBlockLpCLM (Finset.Ioc N M) hIoc1 lam g j,
      realSinCoeff_phaseShiftLp p hp1 hp_top β f hj]
    by_cases hjN : j ≤ N <;> by_cases hjM : j ≤ M
    · have hj1 : j ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨hj, hjM⟩
      have hj2 : j ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hj, hjN⟩
      have hj3 : j ∉ Finset.Ioc N M := by simp [Finset.mem_Ioc]; omega
      simp [hj1, hj2, hj3]
    · omega
    · have hj1 : j ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨hj, hjM⟩
      have hj2 : j ∉ Finset.Icc 1 N := by simp [Finset.mem_Icc]; omega
      have hj3 : j ∈ Finset.Ioc N M := Finset.mem_Ioc.mpr ⟨by omega, hjM⟩
      simp [hj1, hj2, hj3]
    · have hj1 : j ∉ Finset.Icc 1 M := by simp [Finset.mem_Icc]; omega
      have hj2 : j ∉ Finset.Icc 1 N := by simp [Finset.mem_Icc]; omega
      have hj3 : j ∉ Finset.Ioc N M := by simp [Finset.mem_Ioc]; omega
      simp [hj1, hj2, hj3]

private lemma norm_sum_smul_harmBlockLpCLM_le_band {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p ≤ q) {A B : ℕ} (hAB : A ≤ B) (hA1 : 1 ≤ A) (c : ℕ → ℝ) (g : CircleHaarLp p) :
    ‖∑ k ∈ Finset.Icc A B, c k • harmBlockLpCLM k p q g‖ ≤
      40 * ((B - A + 1 : ℕ) : ℝ) ^ (1 / p.toReal - 1 / q.toReal) *
        ‖∑ k ∈ Finset.Icc A B, c k • AddCircle.harmBlockLp k g‖ := by
  let u : CircleHaarLp q := ∑ k ∈ Finset.Icc A B, c k • harmBlockLpCLM k p q g
  let v : CircleHaarLp p := ∑ k ∈ Finset.Icc A B, c k • AddCircle.harmBlockLp k g
  have hIcc1 : ∀ k ∈ Finset.Icc A B, 1 ≤ k := fun k hk ↦ hA1.trans (Finset.mem_Icc.mp hk).1
  have hae : (u : AddCircle (2 * Real.pi) → ℝ) =ᵐ[AddCircle.haarAddCircle]
      (v : AddCircle (2 * Real.pi) → ℝ) :=
    (coeFn_sum_smul_harmBlockLpCLM _ hIcc1 c g).trans (coeFn_sum_smul_harmBlockLp _ hIcc1 c g).symm
  have hcos : ∀ k : ℕ, k ∉ Finset.Icc A B → AddCircle.realCosCoeff v k = 0 := fun k hk ↦ by
    dsimp only [v]
    rw [realCosCoeff_sum_smul_harmBlockLp _ hIcc1 c g k, ite_eq_right_iff.mpr fun h ↦ absurd h hk]
  have hsin : ∀ k : ℕ, k ∉ Finset.Icc A B → AddCircle.realSinCoeff v k = 0 := fun k hk ↦ by
    dsimp only [v]
    rw [realSinCoeff_sum_smul_harmBlockLp _ hIcc1 c g k, ite_eq_right_iff.mpr fun h ↦ absurd h hk]
  have hnik := AddCircle.eLpNorm_lp_real_band_le hpq hAB v hcos hsin
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hae]
  have hfin : ENNReal.ofReal (40 * ((B - A + 1 : ℕ) : ℝ) ^ (1 / p.toReal - 1 / q.toReal)) *
      eLpNorm (v : AddCircle (2 * Real.pi) → ℝ) p AddCircle.haarAddCircle ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp v).eLpNorm_ne_top
  have htoReal := ENNReal.toReal_mono hfin hnik
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at htoReal

end HarmBlockSums

/-! ### 2. General Monotone (`q ≤ p`) and Hardy–Littlewood–Sobolev (`p < q`) Tail Bounds -/

section PowerAndSuperSmallTails

private lemma cauchySeq_of_tail_bound {E : Type*} [NormedAddCommGroup E]
    {F : ℕ → E} {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0))
    (hbound : ∀ {N M : ℕ}, N < M → ‖F M - F N‖ ≤ a (N + 1)) : CauchySeq F := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp ha) ε hε
  refine ⟨N₀ + 1, fun m hm n hn ↦ ?_⟩
  rcases lt_trichotomy m n with hmn | rfl | hnm
  · have hdist : dist (F m) (F n) = ‖F n - F m‖ := by rw [dist_eq_norm, norm_sub_rev]
    rw [hdist]
    have hlt : ‖a (m + 1)‖ < ε := by simpa [Real.dist_eq] using hN₀ (m + 1) (by omega)
    exact (hbound hmn).trans_lt ((le_abs_self _).trans_lt (by simpa [Real.norm_eq_abs] using hlt))
  · simp [hε]
  · have hdist : dist (F m) (F n) = ‖F m - F n‖ := dist_eq_norm (F m) (F n)
    rw [hdist]
    have hlt : ‖a (n + 1)‖ < ε := by simpa [Real.dist_eq] using hN₀ (n + 1) (by omega)
    exact (hbound hnm).trans_lt ((le_abs_self _).trans_lt (by simpa [Real.norm_eq_abs] using hlt))

private lemma norm_limit_sub_le_of_tendsto {E : Type*} [NormedAddCommGroup E]
    {F : ℕ → E} {T : E} (hT : Tendsto F atTop (𝓝 T)) (N : ℕ) {B : ℝ}
    (hbound : ∀ M : ℕ, N < M → ‖F M - F N‖ ≤ B) : ‖T - F N‖ ≤ B := by
  have ht : Tendsto (fun M ↦ ‖F M - F N‖) atTop (𝓝 ‖T - F N‖) :=
    ((continuous_norm.comp (continuous_id.sub continuous_const)).tendsto T).comp hT
  exact le_of_tendsto ht (eventually_atTop.mpr ⟨N + 1, fun M hM ↦ hbound M (by omega)⟩)

/-- Uniform operator-norm tail bound for `truncMultiplierCLM` when `1 < q ≤ p < ∞`. -/
theorem exists_norm_truncMultiplierCLM_sub_le_of_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (hqp : q ≤ p) :
    ∃ C > 0, ∀ {lam : ℕ → ℝ} (β : ℝ),
      (∀ k, 1 ≤ k → 0 ≤ lam k) → AntitoneOn lam (Set.Ici 1) →
      ∀ {N M : ℕ}, N < M →
        ‖truncMultiplierCLM lam β p q hp1 hp_top M -
            truncMultiplierCLM lam β p q hp1 hp_top N‖ ≤
          C * lam (N + 1) := by
  obtain ⟨C_S, hCS_pos, hCS⟩ :=
    AddCircle.exists_norm_sum_Ioc_smul_harmBlockLp_le (2 * Real.pi) p hp1 hp_top
  obtain ⟨C_P, hCP_pos, hCP⟩ := AddCircle.exists_norm_phaseShiftLp_le (2 * Real.pi) p hp1 hp_top
  refine ⟨2 * C_S * C_P, by positivity, fun {lam} β hnn hanti {N M} hNM ↦ ?_⟩
  have hlamN_nn : 0 ≤ lam (N + 1) := hnn (N + 1) (by omega)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
  rw [sub_apply, truncMultiplierCLM_sub_eq hp1 hp_top hNM.le f]
  let g := AddCircle.phaseShiftLp (2 * Real.pi) p hp1 hp_top β f
  have hIoc1 : ∀ k ∈ Finset.Ioc N M, 1 ≤ k := fun k hk ↦ by
    have := (Finset.mem_Ioc.mp hk).1; omega
  have hnn_Ioc : ∀ k ∈ Finset.Ioc N M, 0 ≤ lam k := fun k hk ↦ hnn k (hIoc1 k hk)
  have hanti_Ioc : AntitoneOn lam (Set.Ioc N M) := fun a ha b hb hab ↦
    hanti (Nat.succ_le_of_lt ((Nat.zero_le N).trans_lt ha.1))
      (Nat.succ_le_of_lt ((Nat.zero_le N).trans_lt hb.1)) hab
  calc ‖∑ k ∈ Finset.Ioc N M, lam k • harmBlockLpCLM k p q g‖
      ≤ ‖∑ k ∈ Finset.Ioc N M, lam k • AddCircle.harmBlockLp k g‖ :=
        norm_sum_smul_harmBlockLpCLM_le_of_le hqp (Finset.Ioc N M) hIoc1 lam g
    _ ≤ 2 * C_S * lam (N + 1) * ‖g‖ := hCS hNM hnn_Ioc hanti_Ioc g
    _ ≤ 2 * C_S * lam (N + 1) * (C_P * ‖f‖) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact ((AddCircle.phaseShiftLp (2 * Real.pi) p hp1 hp_top β).le_opNorm f).trans
          (mul_le_mul_of_nonneg_right (hCP β) (norm_nonneg f))
    _ = (2 * C_S * C_P * lam (N + 1)) * ‖f‖ := by ring

/-- Operator-norm convergence and tail bound for `truncMultiplierCLM` when `1 < q ≤ p < ∞`. -/
theorem exists_tendsto_truncMultiplierCLM_of_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (hqp : q ≤ p) :
    ∃ C > 0, ∀ {lam : ℕ → ℝ} (β : ℝ),
      (∀ k, 1 ≤ k → 0 ≤ lam k) → AntitoneOn lam (Set.Ici 1) → Tendsto lam atTop (𝓝 0) →
      ∃ T : CircleHaarLp p →L[ℝ] CircleHaarLp q,
        Tendsto (truncMultiplierCLM lam β p q hp1 hp_top) atTop (𝓝 T) ∧
        ∀ N : ℕ, ‖T - truncMultiplierCLM lam β p q hp1 hp_top N‖ ≤ C * lam (N + 1) := by
  obtain ⟨C, hC_pos, hbound⟩ := exists_norm_truncMultiplierCLM_sub_le_of_le hp1 hp_top hqp
  refine ⟨C, hC_pos, fun {lam} β hnn hanti hlim ↦ ?_⟩
  have hC_lim : Tendsto (fun k : ℕ ↦ C * lam k) atTop (𝓝 0) := by
    simpa [mul_zero] using hlim.const_mul C
  have hcauchy : CauchySeq (truncMultiplierCLM lam β p q hp1 hp_top) :=
    cauchySeq_of_tail_bound hC_lim fun {N M} hNM ↦ hbound β hnn hanti hNM
  obtain ⟨T, hT⟩ := exists_multiplierOpCLM_of_cauchySeq hp1 hp_top hcauchy
  exact ⟨T, hT, fun N ↦ norm_limit_sub_le_of_tendsto hT N fun M hNM ↦ hbound β hnn hanti hNM⟩

private lemma one_div_sub_one_div_pos_lt_one {p q : ℝ≥0∞} (hp1 : 1 < p) (hpq : p < q)
    (hq_top : q ≠ ∞) :
    0 < 1 / p.toReal - 1 / q.toReal ∧ 1 / p.toReal - 1 / q.toReal < 1 := by
  have hp_top : p ≠ ∞ := (lt_trans hpq (lt_top_iff_ne_top.mpr hq_top)).ne
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp_top
  have hp_gt1 : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hpq_real : p.toReal < q.toReal := ENNReal.toReal_strict_mono hq_top hpq
  have h1 : 1 / q.toReal < 1 / p.toReal := one_div_lt_one_div_of_lt hp_pos hpq_real
  have h2 : 1 / p.toReal < 1 := (div_lt_one hp_pos).mpr hp_gt1
  have hq_nn : 0 ≤ 1 / q.toReal := by positivity
  exact ⟨sub_pos.mpr h1, by linarith⟩

/-- Uniform periodic Hardy–Littlewood–Sobolev operator-norm tail bound for `truncMultiplierCLM`
when `1 < p < q < ∞` and `lam k ≤ φ k * k ^ (-(1/p - 1/q))`. -/
theorem exists_norm_truncMultiplierCLM_sub_le_of_lt_rpow {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp1 : 1 < p) (hpq : p < q) (hq_top : q ≠ ∞) :
    ∃ C > 0, ∀ {lam φ : ℕ → ℝ} (β : ℝ),
      (∀ k, 1 ≤ k → 0 ≤ lam k) → AntitoneOn lam (Set.Ici 1) →
      (∀ k, 1 ≤ k → 0 ≤ φ k) → AntitoneOn φ (Set.Ici 1) →
      (∀ k, 1 ≤ k → lam k ≤ φ k * (k : ℝ) ^ (-(1 / p.toReal - 1 / q.toReal))) →
      ∀ {N M : ℕ}, N < M →
        ‖truncMultiplierCLM lam β p q hp1
              (lt_trans hpq (lt_top_iff_ne_top.mpr hq_top)).ne M -
            truncMultiplierCLM lam β p q hp1
              (lt_trans hpq (lt_top_iff_ne_top.mpr hq_top)).ne N‖ ≤
          C * φ (N + 1) := by
  have hp_top : p ≠ ∞ := (lt_trans hpq (lt_top_iff_ne_top.mpr hq_top)).ne
  have hq1 : 1 < q := hp1.trans hpq
  let p₀ : ℝ≥0 := p.toNNReal
  let q₀ : ℝ≥0 := q.toNNReal
  have hp₀_coe : (p₀ : ℝ≥0∞) = p := ENNReal.coe_toNNReal hp_top
  have hq₀_coe : (q₀ : ℝ≥0∞) = q := ENNReal.coe_toNNReal hq_top
  have hp₀1 : 1 < p₀ := by rw [← ENNReal.coe_lt_coe, ENNReal.coe_one, hp₀_coe]; exact hp1
  have hq₀1 : 1 < q₀ := by rw [← ENNReal.coe_lt_coe, ENNReal.coe_one, hq₀_coe]; exact hq1
  let r : ℝ := 1 / p.toReal - 1 / q.toReal
  obtain ⟨hr0, hr1⟩ := one_div_sub_one_div_pos_lt_one hp1 hpq hq_top
  have hpq_inv : (q₀ : ℝ)⁻¹ = (p₀ : ℝ)⁻¹ - r := by
    have hp_eq : (p₀ : ℝ) = p.toReal := rfl
    have hq_eq : (q₀ : ℝ) = q.toReal := rfl
    dsimp [r]; rw [hp_eq, hq_eq, one_div, one_div]; ring
  obtain ⟨C_H, hCH_pos, hCH⟩ :=
    AddCircle.eLpNorm_monotoneCosMultiplier_le hp₀1 hq₀1 hr0 hr1 hpq_inv
  obtain ⟨C_S, hCS_pos, hCS⟩ :=
    AddCircle.exists_norm_realFourierPartialSumLp_le (2 * Real.pi) p hp1 hp_top
  obtain ⟨C_P, hCP_pos, hCP⟩ := AddCircle.exists_norm_phaseShiftLp_le (2 * Real.pi) p hp1 hp_top
  refine ⟨C_H * (1 + C_S) * C_P, by positivity,
    fun {lam φ} β hlam_nn hlam_anti hφ_nn hφ_anti hdom {N M} hNM ↦ ?_⟩
  have hφN_nn : 0 ≤ φ (N + 1) := hφ_nn (N + 1) (by omega)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
  rw [sub_apply, truncMultiplierCLM_sub_eq hp1 hp_top hNM.le f]
  let g : CircleHaarLp p := AddCircle.phaseShiftLp (2 * Real.pi) p hp1 hp_top β f
  let S_N_g : CircleHaarLp p := AddCircle.realFourierPartialSumLp (2 * Real.pi) p hp1 hp_top N g
  let h : CircleHaarLp p := g - S_N_g
  let lam_tail : ℕ → ℝ := fun k ↦ if k ≤ N then lam (N + 1) else lam k
  have htail_anti : Antitone lam_tail := fun j k hjk ↦ by
    dsimp only [lam_tail]
    by_cases hjN : j ≤ N <;> by_cases hkN : k ≤ N
    · simp only [hjN, hkN, ↓reduceIte, le_rfl]
    · simp only [hjN, hkN, ↓reduceIte]
      exact hlam_anti (by omega : 1 ≤ N + 1) (by omega : 1 ≤ k) (by omega)
    · exact absurd (hjk.trans hkN) hjN
    · simp only [hjN, hkN, ↓reduceIte]
      exact hlam_anti (by omega : 1 ≤ j) (by omega : 1 ≤ k) hjk
  have htail_nn (k : ℕ) : 0 ≤ lam_tail k := by
    dsimp only [lam_tail]
    split_ifs with hkN
    · exact hlam_nn (N + 1) (by omega)
    · exact hlam_nn k (by omega)
  have htail_dom (k : ℕ) (hk : 1 ≤ k) : lam_tail k ≤ φ (N + 1) * (k : ℝ) ^ (-r) := by
    dsimp only [lam_tail]
    split_ifs with hkN
    · refine (hdom (N + 1) (by omega)).trans (mul_le_mul_of_nonneg_left ?_ hφN_nn)
      exact Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hk)
        (by exact_mod_cast (by omega : k ≤ N + 1)) (by linarith)
    · refine (hdom k hk).trans
        (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg k) _))
      exact hφ_anti (by omega : 1 ≤ N + 1) hk (by omega)
  have hIoc1 : ∀ k ∈ Finset.Ioc N M, 1 ≤ k := fun k hk ↦ by
    have := (Finset.mem_Ioc.mp hk).1; omega
  have hcos_h (k : ℕ) (hk : 1 ≤ k) :
      AddCircle.realCosCoeff (h : AddCircle (2 * Real.pi) → ℝ) k =
        if k ≤ N then 0 else AddCircle.realCosCoeff g k := by
    rw [← realCosCoeffCLM_apply k p h]
    dsimp only [h]
    rw [map_sub, realCosCoeffCLM_apply, realCosCoeffCLM_apply,
      show S_N_g = realFourierPartialSumLpCLM p p N g by
        rw [realFourierPartialSumLpCLM_self_eq p hp1 hp_top N],
      realCosCoeff_realFourierPartialSumLpCLM]
    by_cases hkN : k ≤ N
    · rw [ite_eq_left_iff.mpr fun h1 ↦ absurd (Finset.mem_Icc.mpr ⟨hk, hkN⟩) h1,
        ite_eq_left_iff.mpr fun h1 ↦ absurd hkN h1, sub_self]
    · rw [ite_eq_right_iff.mpr fun h1 ↦ absurd (Finset.mem_Icc.mp h1).2 hkN,
        ite_eq_right_iff.mpr fun h1 ↦ absurd h1 hkN, sub_zero]
  have hsin_h (k : ℕ) (hk : 1 ≤ k) :
      AddCircle.realSinCoeff (h : AddCircle (2 * Real.pi) → ℝ) k =
        if k ≤ N then 0 else AddCircle.realSinCoeff g k := by
    rw [← realSinCoeffCLM_apply k p h]
    dsimp only [h]
    rw [map_sub, realSinCoeffCLM_apply, realSinCoeffCLM_apply,
      show S_N_g = realFourierPartialSumLpCLM p p N g by
        rw [realFourierPartialSumLpCLM_self_eq p hp1 hp_top N],
      realSinCoeff_realFourierPartialSumLpCLM]
    by_cases hkN : k ≤ N
    · rw [ite_eq_left_iff.mpr fun h1 ↦ absurd (Finset.mem_Icc.mpr ⟨hk, hkN⟩) h1,
        ite_eq_left_iff.mpr fun h1 ↦ absurd hkN h1, sub_self]
    · rw [ite_eq_right_iff.mpr fun h1 ↦ absurd (Finset.mem_Icc.mp h1).2 hkN,
        ite_eq_right_iff.mpr fun h1 ↦ absurd h1 hkN, sub_zero]
  let sumLp : CircleHaarLp q := ∑ k ∈ Finset.Ioc N M, lam k • harmBlockLpCLM k p q g
  have hmc_eq : AddCircle.monotoneCosMultiplier lam_tail M (h : AddCircle (2 * Real.pi) → ℝ) =
      fun x ↦ ∑ k ∈ Finset.Ioc N M, lam k * AddCircle.harmBlock k g x := by
    ext x
    rw [AddCircle.monotoneCosMultiplier_apply]
    have hsplit : Finset.Icc 1 M = Finset.Icc 1 (min N M) ∪ Finset.Ioc N M := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 1 (min N M)) (Finset.Ioc N M) :=
      Finset.disjoint_left.mpr fun k h1 h2 ↦ by
        simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hhead : ∑ k ∈ Finset.Icc 1 (min N M),
        lam_tail k *
          ((2 * (fourierCoeff (fun y ↦ ((h y : ℝ) : ℂ)) (k : ℤ)).re) *
              AddCircle.realFourierCos (2 * Real.pi) k x +
            (-2 * (fourierCoeff (fun y ↦ ((h y : ℝ) : ℂ)) (k : ℤ)).im) *
              AddCircle.realFourierSin (2 * Real.pi) k x) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2.trans (min_le_left _ _)
      have hc0 : 2 * (fourierCoeff (fun y ↦ ((h y : ℝ) : ℂ)) (k : ℤ)).re = 0 := by
        simpa [AddCircle.realCosCoeff_def, hkN] using hcos_h k hk1
      have hs0 : -2 * (fourierCoeff (fun y ↦ ((h y : ℝ) : ℂ)) (k : ℤ)).im = 0 := by
        simpa [AddCircle.realSinCoeff_def, hkN] using hsin_h k hk1
      rw [hc0, hs0, zero_mul, zero_mul, add_zero, mul_zero]
    rw [hhead, zero_add]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkN_lt : N < k := (Finset.mem_Ioc.mp hk).1
    have hk1 : 1 ≤ k := by omega
    have hk0 : k ≠ 0 := by omega
    have hnotN : ¬ k ≤ N := by omega
    have hlt_eq : lam_tail k = lam k := by
      dsimp only [lam_tail]; exact ite_eq_right_iff.mpr fun h1 ↦ absurd h1 hnotN
    have hc_eq : 2 * (fourierCoeff (fun y ↦ ((h y : ℝ) : ℂ)) (k : ℤ)).re =
        AddCircle.realCosCoeff g k := by
      simpa [AddCircle.realCosCoeff_def, hnotN] using hcos_h k hk1
    have hs_eq : -2 * (fourierCoeff (fun y ↦ ((h y : ℝ) : ℂ)) (k : ℤ)).im =
        AddCircle.realSinCoeff g k := by
      simpa [AddCircle.realSinCoeff_def, hnotN] using hsin_h k hk1
    rw [hlt_eq, hc_eq, hs_eq, AddCircle.harmBlock_apply,
      ite_eq_right_iff.mpr fun h1 ↦ absurd h1 hk0]
  have hae_sum : (sumLp : AddCircle (2 * Real.pi) → ℝ) =ᵐ[AddCircle.haarAddCircle]
      AddCircle.monotoneCosMultiplier lam_tail M (h : AddCircle (2 * Real.pi) → ℝ) := by
    rw [hmc_eq]; exact coeFn_sum_smul_harmBlockLpCLM (Finset.Ioc N M) hIoc1 lam g
  have hch := hCH hφN_nn htail_anti htail_nn htail_dom M (h : AddCircle (2 * Real.pi) → ℝ)
  rw [hq₀_coe, hp₀_coe] at hch
  have hnorm_sum : ‖sumLp‖ ≤ C_H * φ (N + 1) * ‖h‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hae_sum]
    have hfin : ENNReal.ofReal (C_H * φ (N + 1)) *
        eLpNorm (h : AddCircle (2 * Real.pi) → ℝ) p AddCircle.haarAddCircle ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp h).eLpNorm_ne_top
    have htoReal := ENNReal.toReal_mono hfin hch
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at htoReal
  have hnorm_h : ‖h‖ ≤ (1 + C_S) * ‖g‖ := by
    have hSg : ‖S_N_g‖ ≤ C_S * ‖g‖ :=
      ((AddCircle.realFourierPartialSumLp (2 * Real.pi) p hp1 hp_top N).le_opNorm g).trans
        (mul_le_mul_of_nonneg_right (hCS N) (norm_nonneg g))
    calc ‖g - S_N_g‖ ≤ ‖g‖ + ‖S_N_g‖ := norm_sub_le g S_N_g
      _ ≤ ‖g‖ + C_S * ‖g‖ := add_le_add le_rfl hSg
      _ = (1 + C_S) * ‖g‖ := by ring
  have hnorm_g : ‖g‖ ≤ C_P * ‖f‖ :=
    ((AddCircle.phaseShiftLp (2 * Real.pi) p hp1 hp_top β).le_opNorm f).trans
      (mul_le_mul_of_nonneg_right (hCP β) (norm_nonneg f))
  calc ‖sumLp‖ ≤ C_H * φ (N + 1) * ‖h‖ := hnorm_sum
    _ ≤ C_H * φ (N + 1) * ((1 + C_S) * (C_P * ‖f‖)) := by
        refine mul_le_mul_of_nonneg_left (hnorm_h.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left hnorm_g (by positivity)
    _ = (C_H * (1 + C_S) * C_P * φ (N + 1)) * ‖f‖ := by ring

/-- Operator-norm convergence and Hardy–Littlewood–Sobolev tail bound for `truncMultiplierCLM`
when `1 < p < q < ∞`. -/
theorem exists_tendsto_truncMultiplierCLM_of_lt_rpow {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp1 : 1 < p) (hpq : p < q) (hq_top : q ≠ ∞) :
    ∃ C > 0, ∀ {lam φ : ℕ → ℝ} (β : ℝ),
      (∀ k, 1 ≤ k → 0 ≤ lam k) → AntitoneOn lam (Set.Ici 1) →
      (∀ k, 1 ≤ k → 0 ≤ φ k) → AntitoneOn φ (Set.Ici 1) → Tendsto φ atTop (𝓝 0) →
      (∀ k, 1 ≤ k → lam k ≤ φ k * (k : ℝ) ^ (-(1 / p.toReal - 1 / q.toReal))) →
      ∃ T : CircleHaarLp p →L[ℝ] CircleHaarLp q,
        Tendsto (truncMultiplierCLM lam β p q hp1
          (lt_trans hpq (lt_top_iff_ne_top.mpr hq_top)).ne) atTop (𝓝 T) ∧
        ∀ N : ℕ,
          ‖T - truncMultiplierCLM lam β p q hp1
              (lt_trans hpq (lt_top_iff_ne_top.mpr hq_top)).ne N‖ ≤
            C * φ (N + 1) := by
  have hp_top : p ≠ ∞ := (lt_trans hpq (lt_top_iff_ne_top.mpr hq_top)).ne
  obtain ⟨C, hC_pos, hbound⟩ := exists_norm_truncMultiplierCLM_sub_le_of_lt_rpow hp1 hpq hq_top
  refine ⟨C, hC_pos, fun {lam φ} β hlam_nn hlam_anti hφ_nn hφ_anti hφ_lim hdom ↦ ?_⟩
  have hC_lim : Tendsto (fun k : ℕ ↦ C * φ k) atTop (𝓝 0) := by
    simpa [mul_zero] using hφ_lim.const_mul C
  have hcauchy : CauchySeq (truncMultiplierCLM lam β p q hp1 hp_top) :=
    cauchySeq_of_tail_bound hC_lim fun {N M} hNM ↦
      hbound β hlam_nn hlam_anti hφ_nn hφ_anti hdom hNM
  obtain ⟨T, hT⟩ := exists_multiplierOpCLM_of_cauchySeq hp1 hp_top hcauchy
  exact ⟨T, hT, fun N ↦ norm_limit_sub_le_of_tendsto hT N fun M hNM ↦
    hbound β hlam_nn hlam_anti hφ_nn hφ_anti hdom hNM⟩

/-- Unified convergence and tail bound for super-small / power-modified multipliers
`lam k := φ k * k ^ (-max (1 / p - 1 / q) 0)` across all `1 < p, q < ∞` and `β : ℝ`. -/
theorem exists_tendsto_truncMultiplierCLM_superSmall {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (hq1 : 1 < q) (hq_top : q ≠ ∞) :
    ∃ C > 0, ∀ {φ : ℕ → ℝ} (β : ℝ),
      (∀ k, 1 ≤ k → 0 ≤ φ k) → AntitoneOn φ (Set.Ici 1) → Tendsto φ atTop (𝓝 0) →
      let lam : ℕ → ℝ := fun k ↦ φ k * (k : ℝ) ^ (-max (1 / p.toReal - 1 / q.toReal) 0)
      ∃ T : CircleHaarLp p →L[ℝ] CircleHaarLp q,
        Tendsto (truncMultiplierCLM lam β p q hp1 hp_top) atTop (𝓝 T) ∧
        ∀ N : ℕ, ‖T - truncMultiplierCLM lam β p q hp1 hp_top N‖ ≤ C * φ (N + 1) := by
  rcases le_or_gt q p with hqp | hpq
  · obtain ⟨C, hC_pos, hle⟩ := exists_tendsto_truncMultiplierCLM_of_le hp1 hp_top hqp
    refine ⟨C, hC_pos, fun {φ} β hφ_nn hφ_anti hφ_lim ↦ ?_⟩
    intro lam
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp_top
    have hqp_real : q.toReal ≤ p.toReal := ENNReal.toReal_mono hp_top hqp
    have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans hq1).ne' hq_top
    have hle_zero : 1 / p.toReal - 1 / q.toReal ≤ 0 :=
      sub_nonpos.mpr (one_div_le_one_div_of_le hq_pos hqp_real)
    have hmax : max (1 / p.toReal - 1 / q.toReal) 0 = 0 := max_eq_right hle_zero
    have hlam_eq (k : ℕ) : lam k = φ k := by
      dsimp [lam]; rw [hmax, neg_zero, Real.rpow_zero, mul_one]
    have hlam_eq_fun : lam = φ := funext hlam_eq
    rw [hlam_eq_fun]
    exact hle β hφ_nn hφ_anti hφ_lim
  · obtain ⟨C, hC_pos, hlt⟩ := exists_tendsto_truncMultiplierCLM_of_lt_rpow hp1 hpq hq_top
    refine ⟨C, hC_pos, fun {φ} β hφ_nn hφ_anti hφ_lim ↦ ?_⟩
    intro lam
    obtain ⟨hr0, -⟩ := one_div_sub_one_div_pos_lt_one hp1 hpq hq_top
    have hmax : max (1 / p.toReal - 1 / q.toReal) 0 = 1 / p.toReal - 1 / q.toReal :=
      max_eq_left hr0.le
    have hlam_nn (k : ℕ) (hk : 1 ≤ k) : 0 ≤ lam k :=
      mul_nonneg (hφ_nn k hk) (Real.rpow_nonneg (Nat.cast_nonneg k) _)
    have hlam_anti : AntitoneOn lam (Set.Ici 1) := by
      intro j hj k hk hjk
      have hj1 : 1 ≤ j := hj
      have hk1 : 1 ≤ k := hk
      have hφ_jk : φ k ≤ φ j := hφ_anti hj hk hjk
      have hrp_jk : (k : ℝ) ^ (-max (1 / p.toReal - 1 / q.toReal) 0) ≤
          (j : ℝ) ^ (-max (1 / p.toReal - 1 / q.toReal) 0) :=
        Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hj1) (by exact_mod_cast hjk)
          (by rw [hmax]; linarith)
      exact mul_le_mul hφ_jk hrp_jk (Real.rpow_nonneg (Nat.cast_nonneg k) _) (hφ_nn j hj1)
    have hdom (k : ℕ) (_ : 1 ≤ k) :
        lam k ≤ φ k * (k : ℝ) ^ (-(1 / p.toReal - 1 / q.toReal)) := by
      dsimp [lam]; rw [hmax]
    exact hlt β hlam_nn hlam_anti hφ_nn hφ_anti hφ_lim hdom

end PowerAndSuperSmallTails

/-! ### 3. Exponential Smoothness Tail Bounds (`0 < γ < 1` and `γ ≥ 1`) -/

section ExponentialTails

private lemma rpow_add_one_sub_le_of_one_lt {θ u : ℝ} (hθ : 1 < θ) (hu : 0 < u) :
    (u + 1) ^ θ - u ^ θ ≤ θ * (u + 1) ^ (θ - 1) := by
  have hderiv : ∀ x ∈ Set.Icc u (u + 1),
      HasDerivAt (fun t : ℝ ↦ t ^ θ) (θ * x ^ (θ - 1)) x := fun x hx ↦ by
    have hxpos : 0 < x := lt_of_lt_of_le hu hx.1
    convert (hasDerivAt_id x).rpow_const (Or.inl hxpos.ne') (p := θ) using 1
    · rfl
    · simp only [id_eq]; ring
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ θ)
    (fun t : ℝ ↦ θ * t ^ (θ - 1)) (by linarith : u < u + 1)
    (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ hderiv x (Set.Ioo_subset_Icc_self hx))
  rw [show u + 1 - u = 1 by ring, div_one] at hslope
  rw [← hslope]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (lt_trans hu hξ.1).le hξ.2.le (by linarith)) (by positivity)

private lemma sub_rpow_add_ceil_le {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (N j : ℕ) :
    let u : ℝ := (N + 1 : ℝ) ^ γ + (j : ℝ)
    ((Nat.ceil ((u + 1) ^ (1 / γ)) - Nat.ceil (u ^ (1 / γ)) : ℕ) : ℝ) ≤
      (1 / γ + 1) * (N + 1 : ℝ) ^ (1 - γ) * (j + 2 : ℝ) ^ (1 / γ - 1) := by
  intro u
  have hθ : 1 < 1 / γ := one_lt_one_div hγ0 hγ1
  have hθ1 : 0 < 1 / γ - 1 := sub_pos.mpr hθ
  have hN1 : (1 : ℝ) ≤ (N + 1 : ℝ) := by exact_mod_cast (by omega : 1 ≤ N + 1)
  have hN_pow1 : 1 ≤ (N + 1 : ℝ) ^ γ := Real.one_le_rpow hN1 hγ0.le
  have hu1 : 1 ≤ u := by dsimp [u]; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hu_pos : 0 < u := by positivity
  have hmono : Nat.ceil (u ^ (1 / γ)) ≤ Nat.ceil ((u + 1) ^ (1 / γ)) :=
    Nat.ceil_mono (Real.rpow_le_rpow hu_pos.le (by linarith) (by positivity))
  have hceil_lt : (Nat.ceil ((u + 1) ^ (1 / γ)) : ℝ) < (u + 1) ^ (1 / γ) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hceil_ge : u ^ (1 / γ) ≤ (Nat.ceil (u ^ (1 / γ)) : ℝ) := Nat.le_ceil _
  have hmvt := rpow_add_one_sub_le_of_one_lt hθ hu_pos
  have hu1_ge1 : (1 : ℝ) ≤ (u + 1) ^ (1 / γ - 1) :=
    Real.one_le_rpow (by linarith) hθ1.le
  have hu_prod : u + 1 ≤ (N + 1 : ℝ) ^ γ * (j + 2 : ℝ) := by
    have hj_nn : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
    dsimp [u]
    calc (N + 1 : ℝ) ^ γ + (j : ℝ) + 1
        = (N + 1 : ℝ) ^ γ + 1 * ((j : ℝ) + 1) := by ring
      _ ≤ (N + 1 : ℝ) ^ γ + (N + 1 : ℝ) ^ γ * ((j : ℝ) + 1) := by
          gcongr
      _ = (N + 1 : ℝ) ^ γ * ((j : ℝ) + 2) := by ring
  have hrpow_u : (u + 1) ^ (1 / γ - 1) ≤
      (N + 1 : ℝ) ^ (1 - γ) * (j + 2 : ℝ) ^ (1 / γ - 1) := by
    refine (Real.rpow_le_rpow (by positivity) hu_prod hθ1.le).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
      show γ * (1 / γ - 1) = 1 - γ by field_simp [hγ0.ne']]
  calc ((Nat.ceil ((u + 1) ^ (1 / γ)) - Nat.ceil (u ^ (1 / γ)) : ℕ) : ℝ)
      = (Nat.ceil ((u + 1) ^ (1 / γ)) : ℝ) - (Nat.ceil (u ^ (1 / γ)) : ℝ) :=
        Nat.cast_sub hmono
    _ ≤ ((u + 1) ^ (1 / γ) + 1) - u ^ (1 / γ) := by linarith
    _ = ((u + 1) ^ (1 / γ) - u ^ (1 / γ)) + 1 := by ring
    _ ≤ (1 / γ) * (u + 1) ^ (1 / γ - 1) + (u + 1) ^ (1 / γ - 1) := by linarith
    _ = (1 / γ + 1) * (u + 1) ^ (1 / γ - 1) := by ring
    _ ≤ (1 / γ + 1) * ((N + 1 : ℝ) ^ (1 - γ) * (j + 2 : ℝ) ^ (1 / γ - 1)) :=
        mul_le_mul_of_nonneg_left hrpow_u (by positivity)
    _ = (1 / γ + 1) * (N + 1 : ℝ) ^ (1 - γ) * (j + 2 : ℝ) ^ (1 / γ - 1) := by ring

private lemma levelSet_biUnion_Ico_eq {N M J : ℕ} {b : ℕ → ℕ} (hb0 : b 0 = N + 1)
    (hb_mono : Monotone b) (hbJ : M + 1 ≤ b J) :
    Finset.Ioc N M =
      (Finset.range J).biUnion fun j ↦ Finset.Ico (b j) (min (b (j + 1)) (M + 1)) := by
  ext k
  simp only [Finset.mem_Ioc, Finset.mem_biUnion, Finset.mem_range, Finset.mem_Ico, lt_min_iff]
  constructor
  · rintro ⟨hkN, hkM⟩
    have hex : ∃ j : ℕ, k < b j := ⟨J, by omega⟩
    classical
    let m := Nat.find hex
    have hm_spec : k < b m := Nat.find_spec hex
    have hm_pos : 1 ≤ m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      have : k < b 0 := hm0 ▸ hm_spec
      omega
    refine ⟨m - 1, ?_, ?_, hm_spec.trans_eq (by rw [Nat.sub_add_cancel hm_pos]), by omega⟩
    · by_contra hle
      have hJm : J ≤ m - 1 := by omega
      have hJ_lt : m ≤ J := Nat.find_min' hex (by omega : k < b J)
      omega
    · by_contra hlt
      push Not at hlt
      exact Nat.find_min hex (by omega : m - 1 < m) hlt
  · rintro ⟨j, _, hbj, _, hkM⟩
    have hN1 : N + 1 ≤ b j := hb0 ▸ hb_mono (Nat.zero_le j)
    omega

private lemma levelSet_pairwiseDisjoint (J M : ℕ) {b : ℕ → ℕ} (hb_mono : Monotone b) :
    (Finset.range J : Set ℕ).PairwiseDisjoint
      (fun j ↦ Finset.Ico (b j) (min (b (j + 1)) (M + 1))) := by
  intro j₁ _ j₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro k hk1 hk2
  simp only [Finset.mem_Ico, lt_min_iff] at hk1 hk2
  rcases lt_or_gt_of_ne hne with h12 | h21
  · have hle : b (j₁ + 1) ≤ b j₂ := hb_mono h12
    omega
  · have hle : b (j₂ + 1) ≤ b j₁ := hb_mono h21
    omega

/-- Uniform operator-norm tail bound for `exp (-μ * k ^ γ)` with `0 < γ < 1`, `μ > 0`, and
`1 < p, q < ∞`. -/
theorem exists_tendsto_truncMultiplierCLM_exp_subone {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (hq1 : 1 < q) (hq_top : q ≠ ∞)
    {γ μ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hμ : 0 < μ) (β : ℝ) :
    let lam : ℕ → ℝ := fun k ↦ Real.exp (-μ * (k : ℝ) ^ γ)
    ∃ T : CircleHaarLp p →L[ℝ] CircleHaarLp q,
      Tendsto (truncMultiplierCLM lam β p q hp1 hp_top) atTop (𝓝 T) ∧
      ∃ C > 0, ∀ N : ℕ,
        ‖T - truncMultiplierCLM lam β p q hp1 hp_top N‖ ≤
          C * ((N + 1 : ℝ) ^ ((1 - γ) * max (1 / p.toReal - 1 / q.toReal) 0)) *
            Real.exp (-μ * (N + 1 : ℝ) ^ γ) := by
  intro lam
  have hlam_nn (k : ℕ) (_ : 1 ≤ k) : 0 ≤ lam k := (Real.exp_pos _).le
  have hlam_anti : AntitoneOn lam (Set.Ici 1) := by
    intro j hj k hk hjk
    dsimp [lam]
    apply Real.exp_le_exp.mpr
    have hp : (j : ℝ) ^ γ ≤ (k : ℝ) ^ γ :=
      Real.rpow_le_rpow (Nat.cast_nonneg j) (by exact_mod_cast hjk) hγ0.le
    nlinarith [hμ]
  rcases le_or_gt q p with hqp | hpq
  · have hlam_lim : Tendsto lam atTop (𝓝 0) := by
      have hrp : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ γ) atTop atTop :=
        (tendsto_rpow_atTop hγ0).comp tendsto_natCast_atTop_atTop
      have harg : Tendsto (fun k : ℕ ↦ -μ * (k : ℝ) ^ γ) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hμ) hrp
      exact Real.tendsto_exp_atBot.comp harg
    obtain ⟨C, hC_pos, hle⟩ := exists_tendsto_truncMultiplierCLM_of_le hp1 hp_top hqp
    obtain ⟨T, hT, htail⟩ := hle β hlam_nn hlam_anti hlam_lim
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp_top
    have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans hq1).ne' hq_top
    have hqp_real : q.toReal ≤ p.toReal := ENNReal.toReal_mono hp_top hqp
    have hmax : max (1 / p.toReal - 1 / q.toReal) 0 = 0 :=
      max_eq_right (sub_nonpos.mpr (one_div_le_one_div_of_le hq_pos hqp_real))
    refine ⟨T, hT, C, hC_pos, fun N ↦ ?_⟩
    refine (htail N).trans_eq ?_
    dsimp only [lam]
    rw [hmax, mul_zero, Real.rpow_zero, mul_one, Nat.cast_add, Nat.cast_one]
  · obtain ⟨hr0, -⟩ := one_div_sub_one_div_pos_lt_one hp1 hpq hq_top
    let r : ℝ := 1 / p.toReal - 1 / q.toReal
    have hmax : max (1 / p.toReal - 1 / q.toReal) 0 = r := max_eq_left hr0.le
    obtain ⟨C_S, hCS_pos, hCS⟩ :=
      AddCircle.exists_norm_sum_Ioc_smul_harmBlockLp_le (2 * Real.pi) p hp1 hp_top
    obtain ⟨C_P, hCP_pos, hCP⟩ := AddCircle.exists_norm_phaseShiftLp_le (2 * Real.pi) p hp1 hp_top
    let k₀ : ℕ := Nat.ceil ((1 / γ - 1) * r)
    let qg : ℝ := Real.exp (-μ)
    have hqg_norm : ‖qg‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hμ)
    have hs_pow : Summable (fun m : ℕ ↦ (m : ℝ) ^ k₀ * qg ^ m) :=
      summable_pow_mul_geometric_of_norm_lt_one k₀ hqg_norm
    let S_pow : ℝ := ∑' m : ℕ, (m : ℝ) ^ k₀ * qg ^ m
    let C : ℝ :=
      80 * C_S * C_P * (1 / γ + 1) ^ r * ((Real.exp μ) ^ 2 * (S_pow + 1))
    have hS_pow_nn : 0 ≤ S_pow := tsum_nonneg fun m ↦ by positivity
    have hC_pos : 0 < C := by positivity
    have htail_bound : ∀ {N M : ℕ}, N < M →
        ‖truncMultiplierCLM lam β p q hp1 hp_top M -
            truncMultiplierCLM lam β p q hp1 hp_top N‖ ≤
          C * ((N + 1 : ℝ) ^ ((1 - γ) * r)) * Real.exp (-μ * (N + 1 : ℝ) ^ γ) := by
      intro N M hNM
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
      rw [sub_apply, truncMultiplierCLM_sub_eq hp1 hp_top hNM.le f]
      let g : CircleHaarLp p := AddCircle.phaseShiftLp (2 * Real.pi) p hp1 hp_top β f
      have hnorm_g : ‖g‖ ≤ C_P * ‖f‖ :=
        ((AddCircle.phaseShiftLp (2 * Real.pi) p hp1 hp_top β).le_opNorm f).trans
          (mul_le_mul_of_nonneg_right (hCP β) (norm_nonneg f))
      let b : ℕ → ℕ := fun j ↦ Nat.ceil (((N + 1 : ℝ) ^ γ + (j : ℝ)) ^ (1 / γ))
      have hb0 : b 0 = N + 1 := by
        dsimp [b]
        rw [Nat.cast_zero, add_zero, ← Real.rpow_mul (by positivity),
          mul_one_div_cancel hγ0.ne', Real.rpow_one]
        exact_mod_cast Nat.ceil_natCast (N + 1)
      have hb_mono : Monotone b := fun j₁ j₂ hj ↦
        Nat.ceil_mono (Real.rpow_le_rpow (by positivity) (by gcongr) (by positivity))
      let J : ℕ := Nat.ceil ((M + 1 : ℝ) ^ γ)
      have hbJ : M + 1 ≤ b J := by
        have hJ_ge : (M + 1 : ℝ) ^ γ ≤ (J : ℝ) := Nat.le_ceil _
        have hsum_ge : (M + 1 : ℝ) ^ γ ≤ (N + 1 : ℝ) ^ γ + (J : ℝ) := by
          linarith [Real.rpow_nonneg (by positivity : 0 ≤ (N + 1 : ℝ)) γ]
        have hrp : (M + 1 : ℝ) ≤ ((N + 1 : ℝ) ^ γ + (J : ℝ)) ^ (1 / γ) := by
          calc (M + 1 : ℝ) = ((M + 1 : ℝ) ^ γ) ^ (1 / γ) := by
                rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hγ0.ne', Real.rpow_one]
            _ ≤ ((N + 1 : ℝ) ^ γ + (J : ℝ)) ^ (1 / γ) :=
                Real.rpow_le_rpow (by positivity) hsum_ge (by positivity)
        have hceil := hrp.trans (Nat.le_ceil _)
        dsimp only [b]
        exact_mod_cast hceil
      have hpart := levelSet_biUnion_Ico_eq hb0 hb_mono hbJ
      rw [hpart, Finset.sum_biUnion (levelSet_pairwiseDisjoint J M hb_mono)]
      let B : ℕ → Finset ℕ := fun j ↦ Finset.Ico (b j) (min (b (j + 1)) (M + 1))
      have hblock (j : ℕ) :
          ‖∑ k ∈ B j, lam k • harmBlockLpCLM k p q g‖ ≤
            (80 * C_S * (1 / γ + 1) ^ r * ((N + 1 : ℝ) ^ ((1 - γ) * r)) *
              Real.exp (-μ * (N + 1 : ℝ) ^ γ) * ‖g‖) *
              (((j + 2 : ℕ) : ℝ) ^ k₀ * qg ^ j) := by
        by_cases hne : (B j).Nonempty
        · let A₀ : ℕ := b j
          let U₀ : ℕ := min (b (j + 1)) (M + 1) - 1
          have hA₀1 : 1 ≤ A₀ := by
            have := hb_mono (Nat.zero_le j)
            dsimp [A₀]; omega
          have hAU : A₀ ≤ U₀ := by
            obtain ⟨k₀', hk₀'⟩ := hne
            simp only [B, Finset.mem_Ico, lt_min_iff] at hk₀'
            dsimp [A₀, U₀]; omega
          have hB_eq_Icc : B j = Finset.Icc A₀ U₀ := by
            ext k; simp only [B, Finset.mem_Ico, Finset.mem_Icc, A₀, U₀]; omega
          have hB_eq_Ioc : B j = Finset.Ioc (A₀ - 1) U₀ := by
            ext k; simp only [B, Finset.mem_Ico, Finset.mem_Ioc, A₀, U₀]; omega
          have hnik : ‖∑ k ∈ B j, lam k • harmBlockLpCLM k p q g‖ ≤
              40 * ((U₀ - A₀ + 1 : ℕ) : ℝ) ^ r *
                ‖∑ k ∈ B j, lam k • AddCircle.harmBlockLp k g‖ := by
            rw [hB_eq_Icc]
            exact norm_sum_smul_harmBlockLpCLM_le_band hpq.le hAU hA₀1 lam g
          have hstech : ‖∑ k ∈ B j, lam k • AddCircle.harmBlockLp k g‖ ≤
              2 * C_S * lam A₀ * ‖g‖ := by
            rw [hB_eq_Ioc]
            have hlt : A₀ - 1 < U₀ := by omega
            have hnn_Ioc : ∀ k ∈ Finset.Ioc (A₀ - 1) U₀, 0 ≤ lam k := fun k _ ↦
              (Real.exp_pos _).le
            have hanti_Ioc : AntitoneOn lam (Set.Ioc (A₀ - 1) U₀) := fun a ha b hb hab ↦
              hlam_anti (Nat.succ_le_of_lt ((Nat.zero_le (A₀ - 1)).trans_lt ha.1))
                (Nat.succ_le_of_lt ((Nat.zero_le (A₀ - 1)).trans_lt hb.1)) hab
            have h1 := hCS hlt hnn_Ioc hanti_Ioc g
            rwa [Nat.sub_add_cancel hA₀1] at h1
          have hUA_le : ((U₀ - A₀ + 1 : ℕ) : ℝ) ≤ ((b (j + 1) - b j : ℕ) : ℝ) := by
            exact_mod_cast (by dsimp [A₀, U₀]; omega : U₀ - A₀ + 1 ≤ b (j + 1) - b j)
          have hsub_ceil : ((b (j + 1) - b j : ℕ) : ℝ) ≤
              (1 / γ + 1) * (N + 1 : ℝ) ^ (1 - γ) * (j + 2 : ℝ) ^ (1 / γ - 1) := by
            simpa [b, Nat.cast_add, Nat.cast_one, add_assoc] using sub_rpow_add_ceil_le hγ0 hγ1 N j
          have hlen_le := hUA_le.trans hsub_ceil
          have hrpow_len : ((U₀ - A₀ + 1 : ℕ) : ℝ) ^ r ≤
              (1 / γ + 1) ^ r * (N + 1 : ℝ) ^ ((1 - γ) * r) *
                (j + 2 : ℝ) ^ ((1 / γ - 1) * r) := by
            refine (Real.rpow_le_rpow (Nat.cast_nonneg _) hlen_le hr0.le).trans_eq ?_
            rw [Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
          have hj2_le : (j + 2 : ℝ) ^ ((1 / γ - 1) * r) ≤ ((j + 2 : ℕ) : ℝ) ^ k₀ := by
            have hj2_ge1 : (1 : ℝ) ≤ (j + 2 : ℝ) := by exact_mod_cast (by omega : 1 ≤ j + 2)
            calc (j + 2 : ℝ) ^ ((1 / γ - 1) * r)
                ≤ (j + 2 : ℝ) ^ (k₀ : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hj2_ge1 (Nat.le_ceil _)
              _ = ((j + 2 : ℕ) : ℝ) ^ k₀ := by push_cast; rw [Real.rpow_natCast]
          have hlam_A₀ : lam A₀ ≤ Real.exp (-μ * (N + 1 : ℝ) ^ γ) * qg ^ j := by
            have hpow_ge : (N + 1 : ℝ) ^ γ + (j : ℝ) ≤ (A₀ : ℝ) ^ γ := by
              have hle_ceil : ((N + 1 : ℝ) ^ γ + (j : ℝ)) ^ (1 / γ) ≤ (A₀ : ℝ) :=
                Nat.le_ceil _
              calc (N + 1 : ℝ) ^ γ + (j : ℝ)
                  = (((N + 1 : ℝ) ^ γ + (j : ℝ)) ^ (1 / γ)) ^ γ := by
                    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hγ0.ne',
                      Real.rpow_one]
                _ ≤ (A₀ : ℝ) ^ γ := Real.rpow_le_rpow (by positivity) hle_ceil hγ0.le
            dsimp [lam, qg]
            calc Real.exp (-μ * (A₀ : ℝ) ^ γ)
                ≤ Real.exp (-μ * ((N + 1 : ℝ) ^ γ + (j : ℝ))) :=
                  Real.exp_le_exp.mpr (by nlinarith [hμ])
              _ = Real.exp (-μ * (N + 1 : ℝ) ^ γ + (j : ℝ) * (-μ)) := by congr 1; ring
              _ = Real.exp (-μ * (N + 1 : ℝ) ^ γ) * Real.exp ((j : ℝ) * (-μ)) :=
                  Real.exp_add _ _
              _ = Real.exp (-μ * (N + 1 : ℝ) ^ γ) * (Real.exp (-μ)) ^ j := by
                  rw [← Real.exp_nat_mul]
          have hrpow_nn : 0 ≤ ((U₀ - A₀ + 1 : ℕ) : ℝ) ^ r := by positivity
          calc ‖∑ k ∈ B j, lam k • harmBlockLpCLM k p q g‖
              ≤ 40 * ((U₀ - A₀ + 1 : ℕ) : ℝ) ^ r * (2 * C_S * lam A₀ * ‖g‖) :=
                hnik.trans (mul_le_mul_of_nonneg_left hstech (by positivity))
            _ ≤ 40 * ((1 / γ + 1) ^ r * (N + 1 : ℝ) ^ ((1 - γ) * r) * ((j + 2 : ℕ) : ℝ) ^ k₀) *
                  (2 * C_S * (Real.exp (-μ * (N + 1 : ℝ) ^ γ) * qg ^ j) * ‖g‖) := by
                have hlen_final : ((U₀ - A₀ + 1 : ℕ) : ℝ) ^ r ≤
                    (1 / γ + 1) ^ r * (N + 1 : ℝ) ^ ((1 - γ) * r) *
                      ((j + 2 : ℕ) : ℝ) ^ k₀ :=
                  hrpow_len.trans (mul_le_mul_of_nonneg_left hj2_le (by positivity))
                gcongr
            _ = (80 * C_S * (1 / γ + 1) ^ r * ((N + 1 : ℝ) ^ ((1 - γ) * r)) *
                  Real.exp (-μ * (N + 1 : ℝ) ^ γ) * ‖g‖) *
                  (((j + 2 : ℕ) : ℝ) ^ k₀ * qg ^ j) := by ring
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, norm_zero]
          positivity
      have hsum_geom : ∑ j ∈ Finset.range J, ((j + 2 : ℕ) : ℝ) ^ k₀ * qg ^ j ≤
          (Real.exp μ) ^ 2 * (S_pow + 1) := by
        have hfac (j : ℕ) : ((j + 2 : ℕ) : ℝ) ^ k₀ * qg ^ j =
            (Real.exp μ) ^ 2 * (((j + 2 : ℕ) : ℝ) ^ k₀ * qg ^ (j + 2)) := by
          have hexp : Real.exp μ * qg = 1 := by
            dsimp [qg]; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          calc ((j + 2 : ℕ) : ℝ) ^ k₀ * qg ^ j
              = ((j + 2 : ℕ) : ℝ) ^ k₀ * qg ^ j * (Real.exp μ * qg) ^ 2 := by
                rw [hexp, one_pow, mul_one]
            _ = (Real.exp μ) ^ 2 * (((j + 2 : ℕ) : ℝ) ^ k₀ * qg ^ (j + 2)) := by
                rw [pow_add]; ring
        simp_rw [hfac]
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have himg_sub : (Finset.range J).image (fun j : ℕ ↦ j + 2) ⊆ Finset.range (J + 2) := by
          intro m hm
          rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
          rw [Finset.mem_range] at hj ⊢; omega
        have hsum_eq : ∑ j ∈ Finset.range J, ((j + 2 : ℕ) : ℝ) ^ k₀ * qg ^ (j + 2) =
            ∑ m ∈ (Finset.range J).image (fun j : ℕ ↦ j + 2), ((m : ℕ) : ℝ) ^ k₀ * qg ^ m :=
          (Finset.sum_image (f := fun m : ℕ ↦ ((m : ℕ) : ℝ) ^ k₀ * qg ^ m)
            fun _ _ _ _ h ↦ add_left_injective 2 h).symm
        rw [hsum_eq]
        refine ((Finset.sum_le_sum_of_subset_of_nonneg himg_sub
          fun _ _ _ ↦ by positivity).trans
            (hs_pow.sum_le_tsum (Finset.range (J + 2)) fun _ _ ↦ by positivity)).trans ?_
        dsimp [S_pow]; linarith
      calc ‖∑ j ∈ Finset.range J, ∑ k ∈ B j, lam k • harmBlockLpCLM k p q g‖
          ≤ ∑ j ∈ Finset.range J, ‖∑ k ∈ B j, lam k • harmBlockLpCLM k p q g‖ :=
            norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range J,
              (80 * C_S * (1 / γ + 1) ^ r * ((N + 1 : ℝ) ^ ((1 - γ) * r)) *
                Real.exp (-μ * (N + 1 : ℝ) ^ γ) * ‖g‖) *
                (((j + 2 : ℕ) : ℝ) ^ k₀ * qg ^ j) :=
            Finset.sum_le_sum fun j _ ↦ hblock j
        _ = (80 * C_S * (1 / γ + 1) ^ r * ((N + 1 : ℝ) ^ ((1 - γ) * r)) *
                Real.exp (-μ * (N + 1 : ℝ) ^ γ) * ‖g‖) *
              ∑ j ∈ Finset.range J, ((j + 2 : ℕ) : ℝ) ^ k₀ * qg ^ j :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (80 * C_S * (1 / γ + 1) ^ r * ((N + 1 : ℝ) ^ ((1 - γ) * r)) *
                Real.exp (-μ * (N + 1 : ℝ) ^ γ) * (C_P * ‖f‖)) *
              ((Real.exp μ) ^ 2 * (S_pow + 1)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hnorm_g (by positivity))
              hsum_geom (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
        _ = (C * ((N + 1 : ℝ) ^ ((1 - γ) * r)) * Real.exp (-μ * (N + 1 : ℝ) ^ γ)) * ‖f‖ := by
            dsimp [C]; ring
    have hlim_zero : Tendsto
        (fun N : ℕ ↦ C * ((N : ℝ) ^ ((1 - γ) * r)) * Real.exp (-μ * (N : ℝ) ^ γ))
        atTop (𝓝 0) := by
      have hkγ_atTop : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ γ) atTop atTop :=
        (tendsto_rpow_atTop hγ0).comp tendsto_natCast_atTop_atTop
      have ht_x : Tendsto
          (fun x : ℝ ↦ x ^ (((1 - γ) * r) / γ) * Real.exp (-μ * x)) atTop (𝓝 0) :=
        tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (((1 - γ) * r) / γ) μ hμ
      have ht_k : Tendsto
          (fun k : ℕ ↦ C * (((k : ℝ) ^ γ) ^ (((1 - γ) * r) / γ) * Real.exp (-μ * (k : ℝ) ^ γ)))
          atTop (𝓝 0) := by
        simpa [mul_zero] using (ht_x.comp hkγ_atTop).const_mul C
      refine ht_k.congr' (Eventually.of_forall fun k ↦ ?_)
      dsimp only
      have hk_nn : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      rw [← Real.rpow_mul hk_nn, mul_div_cancel₀ _ hγ0.ne']
      exact (mul_assoc _ _ _).symm
    have hcauchy : CauchySeq (truncMultiplierCLM lam β p q hp1 hp_top) :=
      cauchySeq_of_tail_bound hlim_zero fun {N M} hNM ↦ by
        simpa [Nat.cast_add, Nat.cast_one] using htail_bound hNM
    obtain ⟨T, hT⟩ := exists_multiplierOpCLM_of_cauchySeq hp1 hp_top hcauchy
    refine ⟨T, hT, C, hC_pos, fun N ↦ ?_⟩
    rw [hmax]
    exact norm_limit_sub_le_of_tendsto hT N fun M hNM ↦ htail_bound hNM

private lemma rpow_add_ge_add_rpow_of_one_le {a b γ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hγ : 1 ≤ γ) : a ^ γ + b ^ γ ≤ (a + b) ^ γ := by
  have hγ_ne : γ ≠ 0 := (zero_lt_one.trans_le hγ).ne'
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [Real.zero_rpow hγ_ne]
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · simp [Real.zero_rpow hγ_ne]
    · have hab_pos : 0 < a + b := add_pos ha_pos hb_pos
      have h1 : (a / (a + b)) ^ γ ≤ a / (a + b) :=
        Real.rpow_le_self_of_le_one (by positivity)
          ((div_le_one hab_pos).mpr (by linarith)) hγ
      have h2 : (b / (a + b)) ^ γ ≤ b / (a + b) :=
        Real.rpow_le_self_of_le_one (by positivity)
          ((div_le_one hab_pos).mpr (by linarith)) hγ
      have hsum : (a / (a + b)) ^ γ + (b / (a + b)) ^ γ ≤ 1 := by
        calc (a / (a + b)) ^ γ + (b / (a + b)) ^ γ
            ≤ a / (a + b) + b / (a + b) := add_le_add h1 h2
          _ = 1 := by field_simp [hab_pos.ne']
      have hmul := mul_le_mul_of_nonneg_right hsum (Real.rpow_nonneg hab_pos.le γ)
      rw [one_mul, add_mul, Real.div_rpow ha_pos.le hab_pos.le,
        Real.div_rpow hb_pos.le hab_pos.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hab_pos γ).ne',
        div_mul_cancel₀ _ (Real.rpow_pos_of_pos hab_pos γ).ne'] at hmul
      exact hmul

/-- Superadditive lower bound `(N + 1 + j : ℝ) ^ γ ≥ (N + 1 : ℝ) ^ γ + j` for `γ ≥ 1`. -/
theorem nat_add_rpow_ge_add_nat_of_one_le {γ : ℝ} (hγ : 1 ≤ γ) (N j : ℕ) :
    (N + 1 : ℝ) ^ γ + (j : ℝ) ≤ ((N + 1 + j : ℕ) : ℝ) ^ γ := by
  push_cast
  have h1 := rpow_add_ge_add_rpow_of_one_le (by positivity : 0 ≤ (N + 1 : ℝ))
    (Nat.cast_nonneg j) hγ
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · have hj1 : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj
    have hj_pow : (j : ℝ) ≤ (j : ℝ) ^ γ := Real.self_le_rpow_of_one_le hj1 hγ
    linarith [show (N : ℝ) + 1 + (j : ℝ) = ((N : ℝ) + 1) + (j : ℝ) by ring]

/-- Uniform operator-norm tail bound for `exp (-μ * k ^ γ)` with `1 ≤ γ`, `μ > 0`, and all
`1 < p < ∞`, `1 ≤ q ≤ ∞`. -/
theorem exists_tendsto_truncMultiplierCLM_exp_ge_one {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) {γ μ : ℝ} (hγ : 1 ≤ γ) (hμ : 0 < μ) (β : ℝ) :
    let lam : ℕ → ℝ := fun k ↦ Real.exp (-μ * (k : ℝ) ^ γ)
    ∃ T : CircleHaarLp p →L[ℝ] CircleHaarLp q,
      Tendsto (truncMultiplierCLM lam β p q hp1 hp_top) atTop (𝓝 T) ∧
      ∃ C > 0, ∀ N : ℕ,
        ‖T - truncMultiplierCLM lam β p q hp1 hp_top N‖ ≤
          C * Real.exp (-μ * (N + 1 : ℝ) ^ γ) := by
  intro lam
  obtain ⟨C_S, hCS_pos, hCS⟩ :=
    AddCircle.exists_norm_realFourierPartialSumLp_le (2 * Real.pi) p hp1 hp_top
  obtain ⟨C_P, hCP_pos, hCP⟩ := AddCircle.exists_norm_phaseShiftLp_le (2 * Real.pi) p hp1 hp_top
  let qg : ℝ := Real.exp (-μ)
  have hqg_pos : 0 < qg := Real.exp_pos (-μ)
  have hqg_lt1 : qg < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hμ)
  let S_geom : ℝ := (1 - qg)⁻¹
  have hS_geom_pos : 0 < S_geom := inv_pos.mpr (sub_pos.mpr hqg_lt1)
  let C : ℝ := 80 * C_S * C_P * S_geom
  have hC_pos : 0 < C := by positivity
  have htail_bound : ∀ {N M : ℕ}, N < M →
      ‖truncMultiplierCLM lam β p q hp1 hp_top M -
          truncMultiplierCLM lam β p q hp1 hp_top N‖ ≤
        C * Real.exp (-μ * (N + 1 : ℝ) ^ γ) := by
    intro N M hNM
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
    rw [sub_apply, truncMultiplierCLM_sub_eq hp1 hp_top hNM.le f]
    let g : CircleHaarLp p := AddCircle.phaseShiftLp (2 * Real.pi) p hp1 hp_top β f
    have hnorm_g : ‖g‖ ≤ C_P * ‖f‖ :=
      ((AddCircle.phaseShiftLp (2 * Real.pi) p hp1 hp_top β).le_opNorm f).trans
        (mul_le_mul_of_nonneg_right (hCP β) (norm_nonneg f))
    have hmode (k : ℕ) (hk : 1 ≤ k) : ‖harmBlockLpCLM k p q g‖ ≤ 80 * C_S * ‖g‖ := by
      have h1 : ‖AddCircle.harmBlockLp k g‖ ≤ 2 * C_S * ‖g‖ := by
        have hdiff : AddCircle.harmBlockLp k g =
            AddCircle.realFourierPartialSumLp (2 * Real.pi) p hp1 hp_top k g -
              AddCircle.realFourierPartialSumLp (2 * Real.pi) p hp1 hp_top (k - 1) g := by
          apply Lp.ext
          filter_upwards [AddCircle.coeFn_harmBlockLp k g,
            Lp.coeFn_sub
              (AddCircle.realFourierPartialSumLp (2 * Real.pi) p hp1 hp_top k g)
              (AddCircle.realFourierPartialSumLp (2 * Real.pi) p hp1 hp_top (k - 1) g),
            AddCircle.coeFn_realFourierPartialSumLp (T := 2 * Real.pi) p hp1 hp_top k g,
            AddCircle.coeFn_realFourierPartialSumLp (T := 2 * Real.pi) p hp1 hp_top (k - 1) g]
            with x h1 h2 h3 h4
          have hk0 : k ≠ 0 := by omega
          rw [h1, h2, Pi.sub_apply, h3, h4, AddCircle.harmBlock_apply,
            ite_eq_right_iff.mpr fun h ↦ absurd h hk0,
            AddCircle.realFourierPartialSum_apply, AddCircle.realFourierPartialSum_apply,
            show Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) by
              ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
            Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_sub_cancel_right]
        rw [hdiff]
        have ha := ((AddCircle.realFourierPartialSumLp (2 * Real.pi) p hp1 hp_top k).le_opNorm
          g).trans (mul_le_mul_of_nonneg_right (hCS k) (norm_nonneg g))
        have hb := ((AddCircle.realFourierPartialSumLp (2 * Real.pi) p hp1 hp_top (k - 1)).le_opNorm
          g).trans (mul_le_mul_of_nonneg_right (hCS (k - 1)) (norm_nonneg g))
        linarith [norm_sub_le
          (AddCircle.realFourierPartialSumLp (2 * Real.pi) p hp1 hp_top k g)
          (AddCircle.realFourierPartialSumLp (2 * Real.pi) p hp1 hp_top (k - 1) g)]
      have hsing : harmBlockLpCLM k p q g =
          ∑ m ∈ Finset.Icc k k, (1 : ℝ) • harmBlockLpCLM m p q g := by simp
      have hsing_p : AddCircle.harmBlockLp k g =
          ∑ m ∈ Finset.Icc k k, (1 : ℝ) • AddCircle.harmBlockLp m g := by simp
      rcases le_or_gt q p with hqp | hpq
      · have hle : ‖harmBlockLpCLM k p q g‖ ≤ ‖AddCircle.harmBlockLp k g‖ := by
          rw [hsing, hsing_p]
          exact norm_sum_smul_harmBlockLpCLM_le_of_le hqp (Finset.Icc k k)
            (fun m hm ↦ by rw [Finset.mem_Icc] at hm; omega) (fun _ ↦ 1) g
        exact hle.trans (h1.trans (by nlinarith [hCS_pos, norm_nonneg g]))
      · have hband : ‖harmBlockLpCLM k p q g‖ ≤ 40 * ‖AddCircle.harmBlockLp k g‖ := by
          rw [hsing, hsing_p]
          have hb := norm_sum_smul_harmBlockLpCLM_le_band hpq.le (le_refl k) hk (fun _ ↦ 1) g
          simpa using hb
        exact hband.trans (by linarith)
    have hshift : Finset.Ioc N M = (Finset.range (M - N)).image (fun j ↦ N + 1 + j) := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨k - (N + 1), by omega, by omega⟩, by rintro ⟨j, hj, rfl⟩; omega⟩
    have hlam_mode (j : ℕ) :
        lam (N + 1 + j) ≤ Real.exp (-μ * (N + 1 : ℝ) ^ γ) * qg ^ j := by
      dsimp [lam, qg]
      calc Real.exp (-μ * ((N + 1 + j : ℕ) : ℝ) ^ γ)
          ≤ Real.exp (-μ * ((N + 1 : ℝ) ^ γ + (j : ℝ))) :=
            Real.exp_le_exp.mpr
              (by nlinarith [hμ, nat_add_rpow_ge_add_nat_of_one_le hγ N j])
        _ = Real.exp (-μ * (N + 1 : ℝ) ^ γ + (j : ℝ) * (-μ)) := by congr 1; ring
        _ = Real.exp (-μ * (N + 1 : ℝ) ^ γ) * Real.exp ((j : ℝ) * (-μ)) := Real.exp_add _ _
        _ = Real.exp (-μ * (N + 1 : ℝ) ^ γ) * (Real.exp (-μ)) ^ j := by
            rw [← Real.exp_nat_mul]
    have hgeom_sum : ∑ j ∈ Finset.range (M - N), qg ^ j ≤ S_geom :=
      (summable_geometric_of_lt_one hqg_pos.le hqg_lt1).sum_le_tsum (Finset.range (M - N))
        (fun _ _ ↦ by positivity) |>.trans_eq (tsum_geometric_of_lt_one hqg_pos.le hqg_lt1)
    calc ‖∑ k ∈ Finset.Ioc N M, lam k • harmBlockLpCLM k p q g‖
        ≤ ∑ k ∈ Finset.Ioc N M, ‖lam k • harmBlockLpCLM k p q g‖ := norm_sum_le _ _
      _ = ∑ j ∈ Finset.range (M - N), ‖lam (N + 1 + j) • harmBlockLpCLM (N + 1 + j) p q g‖ := by
          rw [hshift, Finset.sum_image (fun a _ b _ h ↦ by omega)]
      _ ≤ ∑ j ∈ Finset.range (M - N),
            (Real.exp (-μ * (N + 1 : ℝ) ^ γ) * qg ^ j) * (80 * C_S * ‖g‖) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul (hlam_mode j) (hmode (N + 1 + j) (by omega)) (norm_nonneg _)
            (by positivity)
      _ = (Real.exp (-μ * (N + 1 : ℝ) ^ γ) * (80 * C_S * ‖g‖)) *
            ∑ j ∈ Finset.range (M - N), qg ^ j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ (Real.exp (-μ * (N + 1 : ℝ) ^ γ) * (80 * C_S * (C_P * ‖f‖))) * S_geom := by
          refine mul_le_mul
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm_g (by positivity))
              (Real.exp_pos _).le)
            hgeom_sum (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
      _ = (C * Real.exp (-μ * (N + 1 : ℝ) ^ γ)) * ‖f‖ := by dsimp [C]; ring
  have hlim_zero : Tendsto (fun N : ℕ ↦ C * Real.exp (-μ * (N : ℝ) ^ γ)) atTop (𝓝 0) := by
    have hrp : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ γ) atTop atTop :=
      (tendsto_rpow_atTop (zero_lt_one.trans_le hγ)).comp tendsto_natCast_atTop_atTop
    have harg : Tendsto (fun k : ℕ ↦ -μ * (k : ℝ) ^ γ) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hμ) hrp
    simpa [mul_zero] using (Real.tendsto_exp_atBot.comp harg).const_mul C
  have hcauchy : CauchySeq (truncMultiplierCLM lam β p q hp1 hp_top) :=
    cauchySeq_of_tail_bound hlim_zero fun {N M} hNM ↦ by
      simpa [Nat.cast_add, Nat.cast_one] using htail_bound hNM
  obtain ⟨T, hT⟩ := exists_multiplierOpCLM_of_cauchySeq hp1 hp_top hcauchy
  exact ⟨T, hT, C, hC_pos, fun N ↦ norm_limit_sub_le_of_tendsto hT N fun M hNM ↦ htail_bound hNM⟩

end ExponentialTails

end Papers.arxiv_2402_05475
