module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seth Hardy, "Bounds for Exponential Sums
   With Random Multiplicative Coefficients", arXiv:2401.16256, https://arxiv.org/abs/2401.16256,
   DOI: https://doi.org/10.1093/imrn/rnae234. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_16256.Defs
import Papers.arxiv_2401_16256.UpperBound.BrunTitchmarshReduction
import Papers.arxiv_2401_16256.UpperBound.NoVariation
import Papers.arxiv_2401_16256.UpperBound.Variation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Conditional Variance Bound and Rough Upper Bound (`arXiv:2401.16256`)

This module completes the upper-bound half of Seth Hardy, *Bounds for exponential sums with
random multiplicative coefficients* (`arXiv:2401.16256`) under standard Lean axioms.
Specifically, it provides the Bernstein derivative and net discretization bounds for normalized
random trigonometric polynomials, combines the deterministic Brun--Titchmarsh reduction with
the unshifted and shifted progression variance bounds to establish the asymptotic almost sure
conditional variance bound over the Dirichlet discretization grid, and deduces the asymptotic
almost sure $(\log N)^{7/4 + \varepsilon}$ upper bound for the $N^{0.8}$-rough normalized
random trigonometric polynomial of a Steinhaus random multiplicative function via conditional
$2k$-th moments at $k = \lceil \log N \rceil$.

## Main declarations

- `Papers.arxiv_2401_16256.bernstein_trigPoly_deriv_le`,
  `Papers.arxiv_2401_16256.maxRandomTrigPoly_le_two_mul_sup'_of_net`,
  `Papers.arxiv_2401_16256.maxRandomTrigPoly_le_two_mul_sup'_dirichletGrid`:
  Bernstein's derivative inequality and factor-$2$ discretization of `maxRandomTrigPoly` to any
  $(4\pi N)^{-1}$-dense net modulo $1$ and to `CircleMethod.dirichletGrid N`.
- `Papers.arxiv_2401_16256.proposition_cond_var_bound`:
  asymptotic almost sure $O((\log N)^{5/2 + \varepsilon})$ bound for `maxCondVarGrid` of a
  Steinhaus random multiplicative function.
- `Papers.arxiv_2401_16256.theorem_upper_bound_unit_const`,
  `Papers.arxiv_2401_16256.theorem_upper_bound`:
  asymptotic almost sure $(\log N)^{7/4 + \varepsilon}$ upper bounds (with unit constant and
  existential constant) for `maxRoughTrigPoly` of a Steinhaus random multiplicative function.
- `Papers.arxiv_2401_16256.exists_steinhaus_upper_bound_witness`:
  joint non-vacuity witness instantiating a genuine Steinhaus random multiplicative function on
  the infinite product space `Nat.Primes → ℂ` satisfying both the conditional variance bound
  and the rough trigonometric polynomial upper bound.

## Source correspondence

`main.tex` (`arXiv:2401.16256`):
- `\label{sb:uboutline}` (`main.tex:122-128`): `bernstein_trigPoly_deriv_le`,
  `maxRandomTrigPoly_le_two_mul_sup'_of_net`, `maxRandomTrigPoly_le_two_mul_sup'_dirichletGrid`.
- `\label{p:mainprop}` (`main.tex:278-282, 294-317`): `proposition_cond_var_bound`.
- `\label{T:ub}`, `\label{s:completionoft2}` (`main.tex:81-84, 435-454`):
  `theorem_upper_bound_unit_const`, `theorem_upper_bound`, `exists_steinhaus_upper_bound_witness`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory PaperLib.RandomMultiplicative Finset Filter
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2401_16256

/-! ### Bernstein derivative bound and net discretization for random trigonometric polynomials -/

/-- Bernstein derivative inequality for $1$-periodic trigonometric polynomials: if
$\bigl|\sum_{n=1}^N a_n e(n\theta)\bigr| \le M$ for every $\theta \in [0, 1]$, then the real
derivative satisfies $\bigl|\frac{d}{d\theta}\sum_{n=1}^N a_n e(n\theta)\bigr| \le 2\pi N M$ at
every $\theta \in \mathbb{R}$. -/
theorem bernstein_trigPoly_deriv_le (N : ℕ) (a : ℕ → ℂ) {M : ℝ}
    (hM : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ‖∑ n ∈ Finset.Icc 1 N, a n * CircleMethod.stdExp ((n : ℝ) * θ)‖ ≤ M)
    (θ : ℝ) :
    ‖deriv (fun t : ℝ ↦ ∑ n ∈ Finset.Icc 1 N, a n * CircleMethod.stdExp ((n : ℝ) * t)) θ‖ ≤
      2 * Real.pi * (N : ℝ) * M :=
  CircleMethod.norm_deriv_trigPoly_Icc_le N a hM θ

/-- Net discretization bound for normalized random trigonometric polynomials: for any $N \ge 1$
and any nonempty finite set $D \subset \mathbb{R}$ that approximates every $\theta \in [0, 1]$
within distance $(4\pi N)^{-1}$ modulo $1$, the uniform maximum of $|P_N(\theta; \omega)|$ on
$[0, 1]$ is at most twice its maximum over $D$. -/
theorem maxRandomTrigPoly_le_two_mul_sup'_of_net {Ω : Type*} (f : ℕ → Ω → ℂ) {N : ℕ}
    (hN : 1 ≤ N) {D : Finset ℝ} (hD : D.Nonempty)
    (hnet : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ∃ θ' ∈ D, Real.distInt (θ - θ') ≤ 1 / (4 * Real.pi * (N : ℝ)))
    (ω : Ω) :
    maxRandomTrigPoly f N ω ≤ 2 * D.sup' hD (fun θ ↦ ‖randomTrigPoly f N ω θ‖) := by
  rw [maxRandomTrigPoly_le_iff]
  intro θ _
  have hdisc :=
    CircleMethod.norm_trigPoly_Icc_le_two_mul_sup'_of_net hN (fun n ↦ f n ω) hD hnet θ
  rw [norm_randomTrigPoly]
  calc (1 / Real.sqrt (N : ℝ)) *
          ‖∑ n ∈ Finset.Icc 1 N, f n ω * CircleMethod.stdExp ((n : ℝ) * θ)‖
      ≤ (1 / Real.sqrt (N : ℝ)) *
          (2 * D.sup' hD
            (fun θ' ↦ ‖∑ n ∈ Finset.Icc 1 N, f n ω * CircleMethod.stdExp ((n : ℝ) * θ')‖)) :=
        mul_le_mul_of_nonneg_left hdisc (by positivity)
    _ = 2 * ((1 / Real.sqrt (N : ℝ)) *
          D.sup' hD
            (fun θ' ↦ ‖∑ n ∈ Finset.Icc 1 N, f n ω * CircleMethod.stdExp ((n : ℝ) * θ')‖)) := by
        ring
    _ ≤ 2 * D.sup' hD (fun θ' ↦ ‖randomTrigPoly f N ω θ'‖) := by
        gcongr
        obtain ⟨θ', hθ'mem, hθ'eq⟩ := Finset.exists_mem_eq_sup' hD
          (fun θ' ↦ ‖∑ n ∈ Finset.Icc 1 N, f n ω * CircleMethod.stdExp ((n : ℝ) * θ')‖)
        rw [hθ'eq, ← norm_randomTrigPoly]
        exact Finset.le_sup' (fun θ' ↦ ‖randomTrigPoly f N ω θ'‖) hθ'mem

/-- Discretization of the uniform maximum of a normalized random trigonometric polynomial on
$[0, 1]$ to the Dirichlet grid $\mathcal{D}(N)$: for every $N \ge 1$,
$\max_{\theta \in [0, 1]} |P_N(\theta; \omega)| \le
2 \max_{\theta \in \mathcal{D}(N)} |P_N(\theta; \omega)|$. -/
theorem maxRandomTrigPoly_le_two_mul_sup'_dirichletGrid {Ω : Type*} (f : ℕ → Ω → ℂ) {N : ℕ}
    (hN : 1 ≤ N) (ω : Ω) :
    maxRandomTrigPoly f N ω ≤
      2 * (CircleMethod.dirichletGrid N).sup' (CircleMethod.dirichletGrid_nonempty hN)
        (fun θ ↦ ‖randomTrigPoly f N ω θ‖) :=
  maxRandomTrigPoly_le_two_mul_sup'_of_net f hN (CircleMethod.dirichletGrid_nonempty hN)
    (fun θ _ ↦ CircleMethod.exists_mem_dirichletGrid_distInt_le hN θ) ω

/-! ### Conditional variance upper bound over the Dirichlet discretization grid -/

/-- Asymptotic almost sure upper bound for the maximum conditional variance over the Dirichlet
discretization grid $\mathcal{D}(N)$: for any Steinhaus random multiplicative function $f$, there
exists an absolute constant $C > 0$ such that for every $\varepsilon > 0$,
$$\mathbb{P}\!\left(\max_{\theta \in \mathcal{D}(N)} \frac{1}{N} \sum_{N^{0.8} \le p \le N}
  \left|\sum_{1 \le m \le N/p} f(m) e(m p \theta)\right|^2 \le
  C (\log N)^{5/2 + \varepsilon}\right) \to 1$$
as $N \to \infty$. -/
theorem proposition_cond_var_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : ℕ → Ω → ℂ} (hf : IsSteinhausRMF f P) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε →
      Filter.Tendsto
        (fun N : ℕ ↦ P.real {ω |
          maxCondVarGrid f N ω ≤ C * (Real.log (N : ℝ)) ^ ((5 : ℝ) / 2 + ε)})
        Filter.atTop (nhds 1) := by
  obtain ⟨C₀, hC₀_pos, hev₀⟩ := eventually_maxCondVarGrid_le
  obtain ⟨C₁, hC₁_pos, hno_var⟩ := lemma_no_variation hf
  obtain ⟨C₂, hC₂_pos, hvar⟩ := lemma_variation hf
  refine ⟨C₀ * (C₁ + C₂) + 1, by positivity, fun ε hε ↦ ?_⟩
  set C : ℝ := C₀ * (C₁ + C₂) + 1
  have h1 := hno_var ε hε
  have h2 := hvar ε hε
  have hlo : Tendsto
      (fun N : ℕ ↦
        P.real {ω | maxNoVariation f N ω ≤ C₁ * (Real.log (N : ℝ)) ^ ((3 : ℝ) / 2 + ε)} +
          P.real {ω | maxVariation f N ω ≤ C₂ * (Real.log (N : ℝ)) ^ ((5 : ℝ) / 2 + ε)} - 1)
      atTop (nhds 1) := by
    have hsub := (h1.add h2).sub (tendsto_const_nhds (x := (1 : ℝ)))
    rwa [show (1 : ℝ) + 1 - 1 = 1 by norm_num] at hsub
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_
    (Filter.Eventually.of_forall fun _ ↦
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  have hlog_ge1 : ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)
  filter_upwards [eventually_ge_atTop 1, hlog_ge1, hev₀] with N hN1 hL1 hbt
  set L : ℝ := Real.log (N : ℝ)
  let E : Set Ω := {ω | maxCondVarGrid f N ω ≤ C * L ^ ((5 : ℝ) / 2 + ε)}
  let E₁ : Set Ω := {ω | maxNoVariation f N ω ≤ C₁ * L ^ ((3 : ℝ) / 2 + ε)}
  let E₂ : Set Ω := {ω | maxVariation f N ω ≤ C₂ * L ^ ((5 : ℝ) / 2 + ε)}
  let U : Set Ω := {ω | ∃ m ∈ Finset.Icc 1 N, 1 < ‖f m ω‖}
  have hE_null : NullMeasurableSet E P :=
    (aemeasurable_maxCondVarGrid hf.aemeasurable hN1).nullMeasurable measurableSet_Iic
  have hE₁_null : NullMeasurableSet E₁ P :=
    (aemeasurable_maxNoVariation hf.aemeasurable hN1).nullMeasurable measurableSet_Iic
  have hE₂_null : NullMeasurableSet E₂ P :=
    (aemeasurable_maxVariation hf.aemeasurable hN1).nullMeasurable measurableSet_Iic
  have hU_zero : P.real U = 0 := by
    have hae : ∀ᵐ ω ∂P, ∀ m ∈ Finset.Icc 1 N, ‖f m ω‖ ≤ 1 :=
      (ae_ball_iff (Finset.Icc 1 N).countable_toSet).mpr fun m _ ↦ hf.ae_norm_le_one m
    have hP0 : P U = 0 := by
      rw [ae_iff] at hae
      refine measure_mono_null (fun ω hω ↦ ?_) hae
      intro hall
      rcases hω with ⟨m, hm, hgt⟩
      exact hgt.not_ge (hall m hm)
    simp [Measure.real, hP0]
  have hsub : Eᶜ ⊆ U ∪ E₁ᶜ ∪ E₂ᶜ := by
    intro ω hω
    by_cases hunit : ∀ m ∈ Finset.Icc 1 N, ‖f m ω‖ ≤ 1
    · by_cases hω₁ : ω ∈ E₁
      · by_cases hω₂ : ω ∈ E₂
        · exfalso
          apply hω
          change maxCondVarGrid f N ω ≤ C * L ^ ((5 : ℝ) / 2 + ε)
          have h35 : L ^ ((3 : ℝ) / 2 + ε) ≤ L ^ ((5 : ℝ) / 2 + ε) :=
            Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
          have h15 : 1 ≤ L ^ ((5 : ℝ) / 2 + ε) :=
            Real.one_le_rpow hL1 (by linarith)
          have hd := hbt f ω hunit
          have hv₁ : maxNoVariation f N ω ≤ C₁ * L ^ ((3 : ℝ) / 2 + ε) := hω₁
          have hv₂ : maxVariation f N ω ≤ C₂ * L ^ ((5 : ℝ) / 2 + ε) := hω₂
          have hC_eq : C * L ^ ((5 : ℝ) / 2 + ε) =
              C₀ * (C₁ * L ^ ((5 : ℝ) / 2 + ε) + C₂ * L ^ ((5 : ℝ) / 2 + ε)) +
                L ^ ((5 : ℝ) / 2 + ε) := by dsimp [C]; ring
          have hmul₁ : C₁ * L ^ ((3 : ℝ) / 2 + ε) ≤ C₁ * L ^ ((5 : ℝ) / 2 + ε) :=
            mul_le_mul_of_nonneg_left h35 hC₁_pos.le
          have hcomb : C₀ * (maxNoVariation f N ω + maxVariation f N ω) ≤
              C₀ * (C₁ * L ^ ((5 : ℝ) / 2 + ε) + C₂ * L ^ ((5 : ℝ) / 2 + ε)) :=
            mul_le_mul_of_nonneg_left (add_le_add (hv₁.trans hmul₁) hv₂) hC₀_pos.le
          linarith
        · exact Or.inr hω₂
      · exact Or.inl (Or.inr hω₁)
    · push Not at hunit
      exact Or.inl (Or.inl hunit)
  have hcompl_le : P.real Eᶜ ≤ P.real E₁ᶜ + P.real E₂ᶜ := by
    calc P.real Eᶜ
        ≤ P.real (U ∪ E₁ᶜ ∪ E₂ᶜ) := measureReal_mono hsub
      _ ≤ P.real (U ∪ E₁ᶜ) + P.real E₂ᶜ := measureReal_union_le _ _
      _ ≤ (P.real U + P.real E₁ᶜ) + P.real E₂ᶜ :=
          add_le_add (measureReal_union_le _ _) le_rfl
      _ = P.real E₁ᶜ + P.real E₂ᶜ := by rw [hU_zero, zero_add]
  linarith [probReal_compl_eq_one_sub₀ hE_null, probReal_compl_eq_one_sub₀ hE₁_null,
    probReal_compl_eq_one_sub₀ hE₂_null]

/-! ### Asymptotic almost sure upper bound for rough trigonometric polynomials -/

/-- Asymptotic almost sure upper bound with unit leading constant for the $N^{0.8}$-rough
normalized random trigonometric polynomial of a Steinhaus random multiplicative function: for
every $\varepsilon > 0$,
$$\mathbb{P}\!\left(\max_{\theta \in [0, 1]} \frac{1}{\sqrt{N}}
  \left|\sum_{\substack{1 \le n \le N \\ P(n) \ge N^{0.8}}} f(n) e(n\theta)\right| \le
  (\log N)^{7/4 + \varepsilon}\right) \to 1$$
as $N \to \infty$, where $P(n)$ denotes the largest prime factor of $n$. -/
theorem theorem_upper_bound_unit_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : ℕ → Ω → ℂ} (hf : IsSteinhausRMF f P)
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun N : ℕ ↦ P.real {ω |
        maxRoughTrigPoly f N ω ≤ (Real.log (N : ℝ)) ^ ((7 : ℝ) / 4 + ε)})
      Filter.atTop (nhds 1) := by
  obtain ⟨C, hC_pos, hprop⟩ := proposition_cond_var_bound hf
  have hcv := hprop ε hε
  have hinv_N : Tendsto (fun N : ℕ ↦ (300 : ℝ) / (N : ℝ)) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using
      tendsto_const_nhds.mul (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
  have hlo : Tendsto
      (fun N : ℕ ↦
        P.real {ω | maxCondVarGrid f N ω ≤ C * (Real.log (N : ℝ)) ^ ((5 : ℝ) / 2 + ε)} -
          (300 : ℝ) / (N : ℝ))
      atTop (nhds 1) := by
    simpa using hcv.sub hinv_N
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_
    (Filter.Eventually.of_forall fun _ ↦
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  have hlog_ge1 : ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)
  have hrat_tendsto : Tendsto (fun N : ℕ ↦ (8 * C) / (Real.log (N : ℝ)) ^ ε) atTop (nhds 0) := by
    have hden : Tendsto (fun N : ℕ ↦ (Real.log (N : ℝ)) ^ ε) atTop atTop :=
      (tendsto_rpow_atTop hε).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul hden.inv_tendsto_atTop
  have hrat_small : ∀ᶠ N : ℕ in atTop, (8 * C) / (Real.log (N : ℝ)) ^ ε ≤ Real.exp (-2) :=
    (hrat_tendsto.eventually (gt_mem_nhds (Real.exp_pos (-2)))).mono fun _ h ↦ h.le
  filter_upwards [eventually_ge_atTop 32, hlog_ge1, hrat_small] with N hN32 hL1 hsmall
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  set L : ℝ := Real.log (N : ℝ)
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  set k : ℕ := ⌈L⌉₊
  have hk1 : 1 ≤ k := Nat.ceil_pos.mpr hL_pos
  have hk_ge : L ≤ (k : ℝ) := Nat.le_ceil L
  have hk_le : (k : ℝ) ≤ 2 * L := by
    have hlt : (k : ℝ) < L + 1 := Nat.ceil_lt_add_one hL_pos.le
    linarith
  set B : ℝ := C * L ^ ((5 : ℝ) / 2 + ε)
  set τ : ℝ := L ^ ((7 : ℝ) / 4 + ε)
  have hB_nn : 0 ≤ B := mul_nonneg hC_pos.le (Real.rpow_nonneg hL_pos.le _)
  have hτ_pos : 0 < τ := Real.rpow_pos_of_pos hL_pos _
  have hbase_le : (4 * (k : ℝ) * B) / τ ^ 2 ≤ Real.exp (-2) := by
    have hτ_sq : τ ^ 2 = (L * L ^ ((5 : ℝ) / 2 + ε)) * L ^ ε := by
      dsimp [τ]
      rw [← Real.rpow_natCast (L ^ _) 2, ← Real.rpow_mul hL_pos.le,
        show ((7 : ℝ) / 4 + ε) * ((2 : ℕ) : ℝ) = (1 + ((5 : ℝ) / 2 + ε)) + ε by push_cast; ring,
        Real.rpow_add hL_pos, Real.rpow_add hL_pos, Real.rpow_one]
    have hnum_le : 4 * (k : ℝ) * B ≤ (8 * C) * (L * L ^ ((5 : ℝ) / 2 + ε)) := by
      dsimp [B]
      have h1 : 4 * (k : ℝ) ≤ 8 * L := by linarith
      calc 4 * (k : ℝ) * (C * L ^ ((5 : ℝ) / 2 + ε))
          ≤ (8 * L) * (C * L ^ ((5 : ℝ) / 2 + ε)) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (8 * C) * (L * L ^ ((5 : ℝ) / 2 + ε)) := by ring
    have hfac_pos : 0 < L * L ^ ((5 : ℝ) / 2 + ε) :=
      mul_pos hL_pos (Real.rpow_pos_of_pos hL_pos _)
    have hdiv_eq :
        ((8 * C) * (L * L ^ ((5 : ℝ) / 2 + ε))) / ((L * L ^ ((5 : ℝ) / 2 + ε)) * L ^ ε) =
          (8 * C) / L ^ ε := by
      rw [mul_comm (L * L ^ ((5 : ℝ) / 2 + ε)) (L ^ ε)]
      exact mul_div_mul_right (8 * C) (L ^ ε) hfac_pos.ne'
    calc (4 * (k : ℝ) * B) / τ ^ 2
        ≤ ((8 * C) * (L * L ^ ((5 : ℝ) / 2 + ε))) / τ ^ 2 :=
          div_le_div_of_nonneg_right hnum_le (sq_nonneg τ)
      _ = (8 * C) / L ^ ε := by rw [hτ_sq, hdiv_eq]
      _ ≤ Real.exp (-2) := hsmall
  have hpow_le : ((4 * (k : ℝ) * B) / τ ^ 2) ^ k ≤ 1 / (N : ℝ) ^ 2 := by
    have hbase_nn : 0 ≤ (4 * (k : ℝ) * B) / τ ^ 2 := by positivity
    have hexp_log : Real.exp (-2 * L) = 1 / (N : ℝ) ^ 2 := by
      have hlog_inv : -2 * L = Real.log (1 / (N : ℝ) ^ 2) := by
        dsimp [L]
        rw [one_div, Real.log_inv, Real.log_pow]
        push_cast; ring
      rw [hlog_inv, Real.exp_log (by positivity)]
    calc ((4 * (k : ℝ) * B) / τ ^ 2) ^ k
        ≤ (Real.exp (-2)) ^ k := pow_le_pow_left₀ hbase_nn hbase_le k
      _ = Real.exp ((k : ℝ) * (-2)) := (Real.exp_nat_mul (-2) k).symm
      _ ≤ Real.exp (-2 * L) := Real.exp_le_exp.mpr (by linarith)
      _ = 1 / (N : ℝ) ^ 2 := hexp_log
  have hterm_le : 300 * (N : ℝ) * ((4 * (k : ℝ) * B) / τ ^ 2) ^ k ≤ (300 : ℝ) / (N : ℝ) := by
    calc 300 * (N : ℝ) * ((4 * (k : ℝ) * B) / τ ^ 2) ^ k
        ≤ 300 * (N : ℝ) * (1 / (N : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = (300 : ℝ) / (N : ℝ) := by field_simp [hN_pos.ne']
  have htail := probReal_maxRoughTrigPoly_gt_le hf hN32 hk1 hB_nn hτ_pos
  let Good : Set Ω := {ω | maxRoughTrigPoly f N ω ≤ τ}
  have hGood_null : NullMeasurableSet Good P :=
    (aemeasurable_maxRoughTrigPoly hf.aemeasurable N).nullMeasurable measurableSet_Iic
  have hcompl_eq : Goodᶜ = {ω | τ < maxRoughTrigPoly f N ω} := by
    ext ω; simp [Good]
  have hcompl_le : P.real Goodᶜ ≤
      (1 - P.real {ω | maxCondVarGrid f N ω ≤ B}) + (300 : ℝ) / (N : ℝ) := by
    rw [hcompl_eq]
    exact htail.trans (add_le_add le_rfl hterm_le)
  linarith [probReal_compl_eq_one_sub₀ hGood_null]

/-- Asymptotic almost sure upper bound for the $N^{0.8}$-rough normalized random trigonometric
polynomial of a Steinhaus random multiplicative function: there exists an absolute constant
$C > 0$ such that for every $\varepsilon > 0$,
$$\mathbb{P}\!\left(\max_{\theta \in [0, 1]} \frac{1}{\sqrt{N}}
  \left|\sum_{\substack{1 \le n \le N \\ P(n) \ge N^{0.8}}} f(n) e(n\theta)\right| \le
  C (\log N)^{7/4 + \varepsilon}\right) \to 1$$
as $N \to \infty$, where $P(n)$ denotes the largest prime factor of $n$. -/
theorem theorem_upper_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : ℕ → Ω → ℂ} (hf : IsSteinhausRMF f P) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε →
      Filter.Tendsto
        (fun N : ℕ ↦ P.real {ω |
          maxRoughTrigPoly f N ω ≤ C * (Real.log (N : ℝ)) ^ ((7 : ℝ) / 4 + ε)})
        Filter.atTop (nhds 1) := by
  refine ⟨1, one_pos, fun ε hε ↦ ?_⟩
  simpa only [one_mul] using theorem_upper_bound_unit_const hf hε

/-! ### Intended-domain joint non-vacuity witness -/

/-- Joint non-vacuity witness on the infinite product space `Nat.Primes → ℂ`: there exists a
probability measure $P$ and a Steinhaus random multiplicative function $f$ satisfying both the
asymptotic almost sure $O((\log N)^{5/2 + \varepsilon})$ conditional variance bound over
$\mathcal{D}(N)$ and the asymptotic almost sure $(\log N)^{7/4 + \varepsilon}$ upper bound for
the $N^{0.8}$-rough normalized trigonometric polynomial. -/
theorem exists_steinhaus_upper_bound_witness :
    ∃ (f : ℕ → (Nat.Primes → ℂ) → ℂ) (P : Measure (Nat.Primes → ℂ)),
      IsProbabilityMeasure P ∧ IsSteinhausRMF f P ∧
        (∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε →
          Filter.Tendsto
            (fun N : ℕ ↦ P.real {ω |
              maxCondVarGrid f N ω ≤ C * (Real.log (N : ℝ)) ^ ((5 : ℝ) / 2 + ε)})
            Filter.atTop (nhds 1)) ∧
        (∀ ε : ℝ, 0 < ε →
          Filter.Tendsto
            (fun N : ℕ ↦ P.real {ω |
              maxRoughTrigPoly f N ω ≤ (Real.log (N : ℝ)) ^ ((7 : ℝ) / 4 + ε)})
            Filter.atTop (nhds 1)) := by
  obtain ⟨f, P, hprob, hf⟩ := PaperLib.RandomMultiplicative.exists_isSteinhausRMF
  have : IsProbabilityMeasure P := hprob
  exact ⟨f, P, hprob, hf, proposition_cond_var_bound hf,
    fun _ hε ↦ theorem_upper_bound_unit_const hf hε⟩

end Papers.arxiv_2401_16256
