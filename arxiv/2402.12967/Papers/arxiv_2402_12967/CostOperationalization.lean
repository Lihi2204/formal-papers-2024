module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonhard Grosse, Sara Saeidian, Parastoo
   Sadeghi, Tobias J. Oechtering, Mikael Skoglund, "Quantifying Privacy via Information
   Density", arXiv:2402.12967 (v1), https://arxiv.org/abs/2402.12967v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_12967.GuessingOperationalization

/-!
# Cost-Function Operationalization and Pre-Processing Invariance

This module formalizes the cost-function threat model, its exact equivalence with the randomized
function guessing model, the cost-supremum representation of maximal guessing leakage, and
closedness under pre-processing along Markov chains $U - X - Y$ from Grosse, Saeidian, Sadeghi,
Oechtering, and Skoglund, *"Quantifying Privacy via Information Density"* (`arXiv:2402.12967v1`):

1. **Cost-function leakage**: prior and posterior minimum expected costs and `costLeakage`.
2. **Bidirectional equivalence with guessing leakage**: forward construction
   `exists_cost_guessingLeakage_eq`, converse construction `exists_kernel_costLeakage_eq`, and
   supremum representations `maxGuessingLeakage_eq_iSup_costLeakage` and
   `maxGuessingLeakage_eq_iSup_costLeakage_type`.
3. **Closedness under pre-processing**: forward channel `inducedChannel`, Markov kernel validity
   `isDiscreteMarkovKernel_inducedChannel`, marginal and posterior preservation, and the
   data-processing inequality `maxGuessingLeakage_preproc_le`.

## Main declarations

- `Papers.arxiv_2402_12967.costLeakage`: logarithmic ratio of minimum prior expected cost to
  minimum posterior expected cost.
- `Papers.arxiv_2402_12967.exists_cost_guessingLeakage_eq`,
  `Papers.arxiv_2402_12967.exists_kernel_costLeakage_eq`: bidirectional equivalence between
  single-attribute guessing leakage and cost-function leakage.
- `Papers.arxiv_2402_12967.maxGuessingLeakage_eq_iSup_costLeakage`,
  `Papers.arxiv_2402_12967.maxGuessingLeakage_eq_iSup_costLeakage_type`: cost-function supremum
  characterizations of `maxGuessingLeakage`.
- `Papers.arxiv_2402_12967.inducedChannel`,
  `Papers.arxiv_2402_12967.isDiscreteMarkovKernel_inducedChannel`,
  `Papers.arxiv_2402_12967.maxGuessingLeakage_preproc_le`: induced forward channel along
  $U - X - Y$ and closedness of `maxGuessingLeakage` under pre-processing.

## Source correspondence

From `sections/operationalization.tex` (`arXiv:2402.12967v1`):

- `\label{eq:cost_def}`: `costLeakage`, `costLeakage_def`.
- `\label{thm:equivalence}`: `exists_cost_guessingLeakage_eq`, `exists_kernel_costLeakage_eq`.
- `\label{eq:lambda_sup_c}`: `costLeakage_le_maxGuessingLeakage`,
  `maxGuessingLeakage_eq_iSup_costLeakage`, `maxGuessingLeakage_eq_iSup_costLeakage_type`.
- `\label{rem:pre_proc}`: `inducedChannel`, `isDiscreteMarkovKernel_inducedChannel`,
  `marginalY_inducedChannel`, `posterior_inducedChannel`, `maxGuessingLeakage_preproc_le`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal
open ProbabilityTheory InformationTheory

namespace Papers.arxiv_2402_12967

section CostFramework

variable {U W X Y : Type*}

private lemma inf'_one_sub [Fintype U] [Nonempty U] (f : U → ℝ) :
    (Finset.univ.inf' Finset.univ_nonempty fun u ↦ 1 - f u) =
      1 - Finset.univ.sup' Finset.univ_nonempty f := by
  apply le_antisymm
  · obtain ⟨u₀, _, hu₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
    exact hu₀ ▸ Finset.inf'_le (fun u ↦ 1 - f u) (Finset.mem_univ u₀)
  · exact Finset.le_inf' Finset.univ_nonempty _ fun u _ ↦
      sub_le_sub_left (Finset.le_sup' f (Finset.mem_univ u)) 1

/-- Cost-function leakage $\Lambda_c(X \to y) =
\log(\min_{w \in W} \mathbb{E}[c(X, w)] / \min_{w \in W} \mathbb{E}[c(X, w) \mid Y = y])$
for a cost function $c : X \to W \to \mathbb{R}$. -/
def costLeakage [Fintype X] [Fintype W] [Nonempty W]
    (P_X : X → ℝ) (P_YgX : X → Y → ℝ) (c : X → W → ℝ) (y : Y) : EReal :=
  ENNReal.log
    (ENNReal.ofReal (Finset.univ.inf' Finset.univ_nonempty fun w ↦ ∑ x : X, c x w * P_X x) /
      ENNReal.ofReal
        (Finset.univ.inf' Finset.univ_nonempty fun w ↦ ∑ x : X, c x w * posterior P_X P_YgX y x))

/-- Definitional unfolding of `costLeakage`. -/
lemma costLeakage_def [Fintype X] [Fintype W] [Nonempty W]
    (P_X : X → ℝ) (P_YgX : X → Y → ℝ) (c : X → W → ℝ) (y : Y) :
    costLeakage P_X P_YgX c y =
      ENNReal.log
        (ENNReal.ofReal (Finset.univ.inf' Finset.univ_nonempty fun w ↦ ∑ x : X, c x w * P_X x) /
          ENNReal.ofReal (Finset.univ.inf' Finset.univ_nonempty fun w ↦
            ∑ x : X, c x w * posterior P_X P_YgX y x)) := rfl

/-- Forward direction of the guessing-cost equivalence: every randomized attribute $U$ with Markov
kernel $P_{U|X}$ induces the nonnegative cost function $c(x, u) = 1 - P_{U|X}(x, u)$ with
identical leakage. -/
theorem exists_cost_guessingLeakage_eq [Fintype X] [Fintype U] [Nonempty U]
    {P_X : X → ℝ} {P_YgX : X → Y → ℝ}
    (hPX : IsProbDist P_X) (hPY : ∀ x y, 0 ≤ P_YgX x y)
    {y : Y} (hy : 0 < marginalY P_X P_YgX y)
    (P_UgX : X → U → ℝ) (hPU : IsDiscreteMarkovKernel P_UgX) :
    ∃ c : X → U → ℝ, (∀ x u, 0 ≤ c x u) ∧
      guessingLeakage P_X P_YgX P_UgX y = costLeakage P_X P_YgX c y := by
  refine ⟨fun x u ↦ 1 - P_UgX x u, fun x u ↦ sub_nonneg.mpr (hPU.le_one x u), ?_⟩
  have hprior : ∀ u : U, ∑ x : X, (1 - P_UgX x u) * P_X x = 1 - marginalU P_X P_UgX u := fun u ↦ by
    calc ∑ x : X, (1 - P_UgX x u) * P_X x
        = (∑ x : X, P_X x) - ∑ x : X, P_X x * P_UgX x u := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun x _ ↦ by ring
      _ = 1 - marginalU P_X P_UgX u := by rw [hPX.sum_eq_one, marginalU_apply]
  have hpost : ∀ u : U,
      ∑ x : X, (1 - P_UgX x u) * posterior P_X P_YgX y x =
        1 - posteriorU P_X P_UgX P_YgX y u := fun u ↦ by
    calc ∑ x : X, (1 - P_UgX x u) * posterior P_X P_YgX y x
        = (∑ x : X, posterior P_X P_YgX y x) -
            ∑ x : X, posterior P_X P_YgX y x * P_UgX x u := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun x _ ↦ by ring
      _ = 1 - posteriorU P_X P_UgX P_YgX y u := by
          rw [(isProbDist_posterior hPX.nonneg hPY hy).sum_eq_one, posteriorU_eq_sum_posterior_mul]
  rw [guessingLeakage_eq_log_one_sub_max, costLeakage_def]
  simp_rw [hprior, hpost, inf'_one_sub, pMax_def]

private lemma sum_mul_linear_comb [Fintype X] (g a b : X → ℝ) (δ M : ℝ) :
    (∑ x : X, g x * ((δ * a x + (1 - δ) * b x) / (2 * M))) =
      (δ * (∑ x : X, a x * g x) + (1 - δ) * (∑ x : X, b x * g x)) / (2 * M) := by
  calc ∑ x : X, g x * ((δ * a x + (1 - δ) * b x) / (2 * M))
      = (∑ x : X, (δ * (a x * g x) + (1 - δ) * (b x * g x))) / (2 * M) := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun x _ ↦ by ring
    _ = (δ * (∑ x : X, a x * g x) + (1 - δ) * (∑ x : X, b x * g x)) / (2 * M) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

private lemma costLeakage_converse_pos [Fintype X] [Nonempty X] [Fintype W] [Nonempty W]
    {P_X : X → ℝ} {P_YgX : X → Y → ℝ}
    (hPX : IsProbDist P_X) (hPY : ∀ x y, 0 ≤ P_YgX x y)
    {y : Y} (hy : 0 < marginalY P_X P_YgX y)
    (c : X → W → ℝ) (hc : ∀ x w, 0 ≤ c x w)
    (hpostMin_pos : 0 < Finset.univ.inf' Finset.univ_nonempty
      fun w ↦ ∑ x : X, c x w * posterior P_X P_YgX y x) :
    ∃ (n : ℕ) (_ : NeZero n) (P_UgX : X → Fin n → ℝ),
      IsDiscreteMarkovKernel P_UgX ∧
        costLeakage P_X P_YgX c y = guessingLeakage P_X P_YgX P_UgX y := by
  let priorExp : W → ℝ := fun w ↦ ∑ x : X, c x w * P_X x
  let postExp : W → ℝ := fun w ↦ ∑ x : X, c x w * posterior P_X P_YgX y x
  obtain ⟨w_S, _, hw_S⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty priorExp
  obtain ⟨w_T, _, hw_T⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty postExp
  set a_S := priorExp w_S
  set a_T := priorExp w_T
  set b_S := postExp w_S
  set b_T := postExp w_T
  have ha_le : a_S ≤ a_T := hw_S ▸ Finset.inf'_le priorExp (Finset.mem_univ w_T)
  have hb_le : b_T ≤ b_S := hw_T ▸ Finset.inf'_le postExp (Finset.mem_univ w_S)
  have hbT_pos : 0 < b_T := hw_T ▸ hpostMin_pos
  have hbS_pos : 0 < b_S := lt_of_lt_of_le hbT_pos hb_le
  have haS_pos : 0 < a_S := by
    obtain ⟨x₀, hx₀⟩ : ∃ x : X, 0 < c x w_S * posterior P_X P_YgX y x := by
      by_contra! hle
      exact hbS_pos.not_ge (Finset.sum_nonpos fun x _ ↦ hle x)
    have hc_pos : 0 < c x₀ w_S := pos_of_mul_pos_left hx₀ (posterior_nonneg hPX.nonneg hPY y x₀)
    have hpost_pos : 0 < posterior P_X P_YgX y x₀ := pos_of_mul_pos_right hx₀ (hc x₀ w_S)
    have hpx_pos : 0 < P_X x₀ := lt_of_le_of_ne (hPX.nonneg x₀) fun h0 ↦
      hpost_pos.ne' (posterior_eq_zero_of_prior_zero P_X P_YgX y h0.symm)
    exact lt_of_lt_of_le (mul_pos hc_pos hpx_pos)
      (Finset.single_le_sum (f := fun x ↦ c x w_S * P_X x)
        (fun x _ ↦ mul_nonneg (hc x w_S) (hPX.nonneg x)) (Finset.mem_univ x₀))
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun p : X × W ↦ c p.1 p.2
  have hM_pos : 0 < M := by
    obtain ⟨x₀, hx₀⟩ : ∃ x : X, 0 < c x w_T * posterior P_X P_YgX y x := by
      by_contra! hle
      exact hbT_pos.not_ge (Finset.sum_nonpos fun x _ ↦ hle x)
    exact lt_of_lt_of_le (pos_of_mul_pos_left hx₀ (posterior_nonneg hPX.nonneg hPY y x₀))
      (Finset.le_sup' (fun p : X × W ↦ c p.1 p.2) (Finset.mem_univ (x₀, w_T)))
  have hc_le_M : ∀ x w, c x w ≤ M := fun x w ↦
    Finset.le_sup' (fun p : X × W ↦ c p.1 p.2) (Finset.mem_univ (x, w))
  let D : ℝ := (a_T - a_S) * b_T + a_S * (b_S - b_T)
  have hD_nn : 0 ≤ D := add_nonneg (mul_nonneg (sub_nonneg.mpr ha_le) hbT_pos.le)
    (mul_nonneg haS_pos.le (sub_nonneg.mpr hb_le))
  let δ : ℝ := ((a_T - a_S) * b_T) / D
  have hδ0 : 0 ≤ δ := div_nonneg (mul_nonneg (sub_nonneg.mpr ha_le) hbT_pos.le) hD_nn
  have hδ1 : δ ≤ 1 := by
    rcases eq_or_lt_of_le hD_nn with hD0 | hD_pos
    · simp [δ, ← hD0]
    · rw [div_le_one hD_pos]
      linarith [mul_nonneg haS_pos.le (sub_nonneg.mpr hb_le)]
  have hratio : (δ * a_S + (1 - δ) * a_T) / (δ * b_S + (1 - δ) * b_T) = a_S / b_T := by
    rcases eq_or_lt_of_le hD_nn with hD0 | hD_pos
    · have h1 : (a_T - a_S) * b_T = 0 := by
        linarith [mul_nonneg (sub_nonneg.mpr ha_le) hbT_pos.le,
          mul_nonneg haS_pos.le (sub_nonneg.mpr hb_le)]
      have h2 : a_S * (b_S - b_T) = 0 := by linarith
      have ha_eq : a_T = a_S := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hbT_pos.ne')
      have hb_eq : b_S = b_T := sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left haS_pos.ne')
      simp [δ, ← hD0, ha_eq, hb_eq]
    · let K : ℝ := (a_T - a_S) * b_T + a_T * (b_S - b_T)
      have hK_pos : 0 < K := lt_of_lt_of_le hD_pos (by
        dsimp [D, K]
        linarith [mul_le_mul_of_nonneg_right ha_le (sub_nonneg.mpr hb_le)])
      have hnum : δ * a_S + (1 - δ) * a_T = a_S * K / D := by
        dsimp [δ, K]
        field_simp
        ring
      have hden : δ * b_S + (1 - δ) * b_T = b_T * K / D := by
        dsimp [δ, K]
        field_simp
        ring
      rw [hnum, hden]
      field_simp
  let f : X → ℝ := fun x ↦ (δ * c x w_S + (1 - δ) * c x w_T) / (2 * M)
  obtain ⟨P_UgX, hPU, hguess⟩ := guessingLeakage_fin_two_of_le_half hPX hPY hy f
    (fun x ↦ div_nonneg (add_nonneg (mul_nonneg hδ0 (hc x w_S))
      (mul_nonneg (sub_nonneg.mpr hδ1) (hc x w_T))) (by positivity))
    (fun x ↦ (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by
      linarith [mul_le_mul_of_nonneg_left (hc_le_M x w_S) hδ0,
        mul_le_mul_of_nonneg_left (hc_le_M x w_T) (sub_nonneg.mpr hδ1)]))
  have hden_pos : 0 < (δ * b_S + (1 - δ) * b_T) / (2 * M) :=
    div_pos (by nlinarith) (by positivity)
  refine ⟨2, inferInstance, P_UgX, hPU, ?_⟩
  rw [costLeakage_def, hw_S, hw_T, hguess,
    sum_mul_linear_comb P_X (fun x ↦ c x w_S) (fun x ↦ c x w_T) δ M,
    sum_mul_linear_comb (posterior P_X P_YgX y) (fun x ↦ c x w_S) (fun x ↦ c x w_T) δ M]
  congr 1
  rw [← ENNReal.ofReal_div_of_pos hbT_pos, ← ENNReal.ofReal_div_of_pos hden_pos]
  congr 1
  rw [← hratio]
  dsimp [a_S, a_T, b_S, b_T, priorExp, postExp]
  field_simp

/-- Converse direction of the guessing-cost equivalence: for every nonnegative cost function
$c : X \to W \to \mathbb{R}_+$ and outcome $y \in Y$ with $P_Y(y) > 0$, there exists a finite
alphabet `Fin n` and a discrete Markov kernel $P_{U|X}$ achieving the exact same leakage. -/
theorem exists_kernel_costLeakage_eq [Fintype X] [Fintype W] [Nonempty W]
    {P_X : X → ℝ} {P_YgX : X → Y → ℝ}
    (hPX : IsProbDist P_X) (hPY : ∀ x y, 0 ≤ P_YgX x y)
    {y : Y} (hy : 0 < marginalY P_X P_YgX y)
    (c : X → W → ℝ) (hc : ∀ x w, 0 ≤ c x w) :
    ∃ (n : ℕ) (_ : NeZero n) (P_UgX : X → Fin n → ℝ),
      IsDiscreteMarkovKernel P_UgX ∧
        costLeakage P_X P_YgX c y = guessingLeakage P_X P_YgX P_UgX y := by
  classical
  have _ : Nonempty X := hPX.nonempty
  let priorExp : W → ℝ := fun w ↦ ∑ x : X, c x w * P_X x
  let postExp : W → ℝ := fun w ↦ ∑ x : X, c x w * posterior P_X P_YgX y x
  let priorMin : ℝ := Finset.univ.inf' Finset.univ_nonempty priorExp
  let postMin : ℝ := Finset.univ.inf' Finset.univ_nonempty postExp
  obtain ⟨w_T, _, hw_T⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty postExp
  have hpriorMin_nn : 0 ≤ priorMin := Finset.le_inf' Finset.univ_nonempty _ fun w _ ↦
    Finset.sum_nonneg fun x _ ↦ mul_nonneg (hc x w) (hPX.nonneg x)
  have hpostMin_nn : 0 ≤ postMin := Finset.le_inf' Finset.univ_nonempty _ fun w _ ↦
    Finset.sum_nonneg fun x _ ↦ mul_nonneg (hc x w) (posterior_nonneg hPX.nonneg hPY y x)
  rcases eq_or_lt_of_le hpostMin_nn with hpost0 | hpost_pos
  · have hpostMin0 : postMin = 0 := hpost0.symm
    rcases eq_or_lt_of_le hpriorMin_nn with hprior0 | hprior_pos
    · have hpriorMin0 : priorMin = 0 := hprior0.symm
      let P_UgX : X → Fin 1 → ℝ := fun _ _ ↦ 1
      have hPU : IsDiscreteMarkovKernel P_UgX := by
        rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
        exact ⟨fun _ _ ↦ zero_le_one, fun _ ↦ by simp [P_UgX]⟩
      have hmarg1 : pMax (marginalU P_X P_UgX) = 1 :=
        le_antisymm (pMax_le_iff.mpr (isProbDist_marginalU hPX hPU).le_one)
          ((show marginalU P_X P_UgX 0 = 1 by
            simp [marginalU_apply, P_UgX, hPX.sum_eq_one]) ▸ le_pMax (marginalU P_X P_UgX) 0)
      have hpost1 : pMax (posteriorU P_X P_UgX P_YgX y) = 1 :=
        le_antisymm (pMax_le_iff.mpr (isProbDist_posteriorU hPX hPY hPU hy).le_one)
          ((show posteriorU P_X P_UgX P_YgX y 0 = 1 by
            rw [posteriorU_eq_sum_posterior_mul]
            simp [P_UgX, (isProbDist_posterior hPX.nonneg hPY hy).sum_eq_one]) ▸
            le_pMax (posteriorU P_X P_UgX P_YgX y) 0)
      refine ⟨1, inferInstance, P_UgX, hPU, ?_⟩
      rw [costLeakage_def, guessingLeakage_eq_log_one_sub_max]
      change ENNReal.log (ENNReal.ofReal priorMin / ENNReal.ofReal postMin) = _
      rw [hpriorMin0, hpostMin0, hmarg1, hpost1, sub_self, ENNReal.ofReal_zero, ENNReal.zero_div]
    · let E : Finset X := Finset.univ.filter fun x : X ↦ 0 < posterior P_X P_YgX y x
      have hPX_E_lt1 : ∑ x ∈ E, P_X x < 1 := by
        by_contra! hge1
        have hPX_E_eq1 : ∑ x ∈ E, P_X x = 1 := le_antisymm (hPX.sum_finset_le_one E) hge1
        have hPX_off0 : ∀ x ∉ E, P_X x = 0 := fun x hx ↦
          (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ hPX.nonneg z).mp
            (by linarith [Finset.sum_sdiff (Finset.subset_univ E) (f := P_X), hPX.sum_eq_one])
            x (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩)
        have hc_E0 : ∀ x ∈ E, c x w_T = 0 := fun x hx ↦
          ((mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦
            mul_nonneg (hc z w_T) (posterior_nonneg hPX.nonneg hPY y z)).mp
            (hw_T.symm.trans hpostMin0) x (Finset.mem_univ x))).resolve_right
            (Finset.mem_filter.mp hx).2.ne')
        have hprior_wT0 : priorExp w_T = 0 := Finset.sum_eq_zero fun x _ ↦ by
          by_cases hx : x ∈ E
          · rw [hc_E0 x hx, zero_mul]
          · rw [hPX_off0 x hx, mul_zero]
        linarith [Finset.inf'_le priorExp (Finset.mem_univ w_T)]
      let f : X → ℝ := fun x ↦ if x ∈ E then 0 else 1 / 2
      obtain ⟨P_UgX, hPU, hguess⟩ := guessingLeakage_fin_two_of_le_half hPX hPY hy f
        (fun x ↦ by
          dsimp [f]
          split_ifs
          · norm_num
          · norm_num)
        (fun x ↦ by
          dsimp [f]
          split_ifs
          · norm_num
          · norm_num)
      have hnum_pos : 0 < ∑ x : X, P_X x * f x := by
        have hsdiff : ∑ x ∈ Finset.univ \ E, P_X x = 1 - ∑ x ∈ E, P_X x := by
          linarith [Finset.sum_sdiff (Finset.subset_univ E) (f := P_X), hPX.sum_eq_one]
        have heq : (∑ x : X, P_X x * f x) = (1 - ∑ x ∈ E, P_X x) / 2 := by
          calc ∑ x : X, P_X x * f x
              = ∑ x : X, if x ∉ E then P_X x * (1 / 2) else 0 :=
                Finset.sum_congr rfl fun x _ ↦ by
                  by_cases hx : x ∈ E
                  · simp [f, hx]
                  · simp [f, hx]
            _ = (∑ x ∈ Finset.univ \ E, P_X x) * (1 / 2) := by
                rw [← Finset.sum_filter, ← Finset.sum_mul, Finset.sdiff_eq_filter]
            _ = (1 - ∑ x ∈ E, P_X x) / 2 := by
                rw [hsdiff]
                ring
        rw [heq]
        linarith
      have hden_zero : (∑ x : X, posterior P_X P_YgX y x * f x) = 0 := by
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        by_cases hx : x ∈ E
        · simp [f, hx]
        · simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx
          rw [le_antisymm hx (posterior_nonneg hPX.nonneg hPY y x), zero_mul]
      refine ⟨2, inferInstance, P_UgX, hPU, ?_⟩
      rw [costLeakage_def, hguess, hden_zero, ENNReal.ofReal_zero]
      change ENNReal.log (ENNReal.ofReal priorMin / ENNReal.ofReal postMin) = _
      rw [hpostMin0, ENNReal.ofReal_zero,
        ENNReal.div_zero (ENNReal.ofReal_pos.mpr hprior_pos).ne',
        ENNReal.div_zero (ENNReal.ofReal_pos.mpr hnum_pos).ne', ENNReal.log_top]
  · exact costLeakage_converse_pos hPX hPY hy c hc hpost_pos

/-- Every cost-function leakage `costLeakage P_X P_YgX c y` for a nonnegative cost function
$c : X \to W \to \mathbb{R}_+$ is bounded above by `maxGuessingLeakage P_X P_YgX y`. -/
lemma costLeakage_le_maxGuessingLeakage [Fintype X] [Fintype W] [Nonempty W]
    {P_X : X → ℝ} {P_YgX : X → Y → ℝ}
    (hPX : IsProbDist P_X) (hPY : ∀ x y, 0 ≤ P_YgX x y)
    {y : Y} (hy : 0 < marginalY P_X P_YgX y)
    (c : X → W → ℝ) (hc : ∀ x w, 0 ≤ c x w) :
    costLeakage P_X P_YgX c y ≤ maxGuessingLeakage P_X P_YgX y := by
  obtain ⟨n, _, P_UgX, hPU, heq⟩ := exists_kernel_costLeakage_eq hPX hPY hy c hc
  exact heq ▸ guessingLeakage_le_maxGuessingLeakage P_X P_YgX y P_UgX hPU

/-- Cost-function supremum representation of `maxGuessingLeakage` over finite action spaces
`Fin m`. -/
theorem maxGuessingLeakage_eq_iSup_costLeakage [Fintype X]
    {P_X : X → ℝ} {P_YgX : X → Y → ℝ}
    (hPX : IsProbDist P_X) (hPY : ∀ x y, 0 ≤ P_YgX x y)
    {y : Y} (hy : 0 < marginalY P_X P_YgX y) :
    maxGuessingLeakage P_X P_YgX y =
      ⨆ (m : ℕ) (_ : NeZero m) (c : {c : X → Fin m → ℝ // ∀ x w, 0 ≤ c x w}),
        costLeakage P_X P_YgX c.1 y := by
  apply le_antisymm
  · rw [maxGuessingLeakage_def]
    refine iSup_le fun n ↦ iSup_le fun hn ↦ iSup_le fun P_UgX ↦ ?_
    obtain ⟨c, hc, heq⟩ := exists_cost_guessingLeakage_eq hPX hPY hy P_UgX.1 P_UgX.2
    rw [heq]
    exact le_iSup_of_le n (le_iSup_of_le hn (le_iSup_of_le ⟨c, hc⟩ le_rfl))
  · exact iSup_le fun m ↦ iSup_le fun _ ↦ iSup_le fun c ↦
      costLeakage_le_maxGuessingLeakage hPX hPY hy c.1 c.2

/-- Cost-function supremum representation of `maxGuessingLeakage` over arbitrary finite nonempty
action types `W : Type`. -/
theorem maxGuessingLeakage_eq_iSup_costLeakage_type [Fintype X]
    {P_X : X → ℝ} {P_YgX : X → Y → ℝ}
    (hPX : IsProbDist P_X) (hPY : ∀ x y, 0 ≤ P_YgX x y)
    {y : Y} (hy : 0 < marginalY P_X P_YgX y) :
    maxGuessingLeakage P_X P_YgX y =
      ⨆ (W : Type) (_ : Fintype W) (_ : Nonempty W)
        (c : {c : X → W → ℝ // ∀ x w, 0 ≤ c x w}),
        costLeakage P_X P_YgX c.1 y := by
  apply le_antisymm
  · rw [maxGuessingLeakage_eq_iSup_costLeakage hPX hPY hy]
    exact iSup_le fun m ↦ iSup_le fun _ ↦ iSup_le fun c ↦
      le_iSup_of_le (Fin m) (le_iSup_of_le inferInstance
        (le_iSup_of_le inferInstance (le_iSup_of_le c le_rfl)))
  · exact iSup_le fun W ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun c ↦
      costLeakage_le_maxGuessingLeakage hPX hPY hy c.1 c.2

/-- Induced forward channel $P_{Y|U}(y \mid u) = (\sum_{x} P_X(x) P_{U|X}(u \mid x)
P_{Y|X}(y \mid x)) / P_U(u)$ along the Markov chain $U - X - Y$, falling back to a reference
input row when $P_U(u) = 0$. -/
def inducedChannel [Fintype X] [Nonempty X]
    (P_X : X → ℝ) (P_UgX : X → U → ℝ) (P_YgX : X → Y → ℝ) (u : U) (y : Y) : ℝ :=
  if marginalU P_X P_UgX u = 0 then P_YgX (Classical.arbitrary X) y
  else (∑ x : X, P_X x * P_UgX x u * P_YgX x y) / marginalU P_X P_UgX u

/-- Definitional unfolding of `inducedChannel`. -/
lemma inducedChannel_def [Fintype X] [Nonempty X]
    (P_X : X → ℝ) (P_UgX : X → U → ℝ) (P_YgX : X → Y → ℝ) :
    inducedChannel P_X P_UgX P_YgX = fun u y ↦
      if marginalU P_X P_UgX u = 0 then P_YgX (Classical.arbitrary X) y
      else (∑ x : X, P_X x * P_UgX x u * P_YgX x y) / marginalU P_X P_UgX u := rfl

/-- Joint identity $P_U(u) P_{Y|U}(y \mid u) = \sum_{x \in X} P_X(x) P_{U|X}(u \mid x)
P_{Y|X}(y \mid x)$. -/
lemma marginalU_mul_inducedChannel [Fintype X] [Nonempty X]
    {P_X : X → ℝ} {P_UgX : X → U → ℝ} (P_YgX : X → Y → ℝ)
    (hPX : ∀ x, 0 ≤ P_X x) (hPU : ∀ x u, 0 ≤ P_UgX x u) (u : U) (y : Y) :
    marginalU P_X P_UgX u * inducedChannel P_X P_UgX P_YgX u y =
      ∑ x : X, P_X x * P_UgX x u * P_YgX x y := by
  by_cases hu0 : marginalU P_X P_UgX u = 0
  · rw [hu0, zero_mul]
    rw [marginalU_apply] at hu0
    have hzero : ∀ x : X, P_X x * P_UgX x u = 0 := fun x ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ mul_nonneg (hPX z) (hPU z u)).mp
        hu0 x (Finset.mem_univ x)
    exact (Finset.sum_eq_zero fun x _ ↦ by rw [hzero x, zero_mul]).symm
  · simp only [inducedChannel_def, hu0, ↓reduceIte, mul_div_cancel₀ _ hu0]

/-- The induced forward channel `inducedChannel P_X P_UgX P_YgX` is a discrete Markov kernel. -/
lemma isDiscreteMarkovKernel_inducedChannel [Fintype X] [Nonempty X] [Fintype Y]
    {P_X : X → ℝ} {P_UgX : X → U → ℝ} {P_YgX : X → Y → ℝ}
    (hPX : ∀ x, 0 ≤ P_X x) (hPU : ∀ x u, 0 ≤ P_UgX x u)
    (hPY : IsDiscreteMarkovKernel P_YgX) :
    IsDiscreteMarkovKernel (inducedChannel P_X P_UgX P_YgX) := by
  rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
  refine ⟨fun u y ↦ ?_, fun u ↦ ?_⟩
  · by_cases hu0 : marginalU P_X P_UgX u = 0
    · simp only [inducedChannel_def, hu0, ↓reduceIte]
      exact hPY.nonneg _ y
    · simp only [inducedChannel_def, hu0, ↓reduceIte]
      have hu_pos : 0 < marginalU P_X P_UgX u :=
        lt_of_le_of_ne (marginalY_nonneg hPX hPU u) (Ne.symm hu0)
      exact div_nonneg (Finset.sum_nonneg fun x _ ↦
        mul_nonneg (mul_nonneg (hPX x) (hPU x u)) (hPY.nonneg x y)) hu_pos.le
  · by_cases hu0 : marginalU P_X P_UgX u = 0
    · simp only [inducedChannel_def, hu0, ↓reduceIte]
      exact hPY.sum_eq_one _
    · simp only [inducedChannel_def, hu0, ↓reduceIte, ← Finset.sum_div]
      rw [Finset.sum_comm]
      have hnum : (∑ x : X, ∑ y : Y, P_X x * P_UgX x u * P_YgX x y) = marginalU P_X P_UgX u := by
        rw [marginalU_apply]
        exact Finset.sum_congr rfl fun x _ ↦ by rw [← Finset.mul_sum, hPY.sum_eq_one x, mul_one]
      rw [hnum, div_self hu0]

/-- Output marginal preservation along $U - X - Y$:
`marginalY (marginalU P_X P_UgX) (inducedChannel P_X P_UgX P_YgX) y = marginalY P_X P_YgX y`. -/
lemma marginalY_inducedChannel [Fintype X] [Nonempty X] [Fintype U]
    {P_X : X → ℝ} {P_UgX : X → U → ℝ} (P_YgX : X → Y → ℝ)
    (hPX : ∀ x, 0 ≤ P_X x) (hPU : IsDiscreteMarkovKernel P_UgX) (y : Y) :
    marginalY (marginalU P_X P_UgX) (inducedChannel P_X P_UgX P_YgX) y =
      marginalY P_X P_YgX y := by
  rw [marginalY_apply, marginalY_apply]
  simp_rw [marginalU_mul_inducedChannel P_YgX hPX hPU.nonneg]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  calc ∑ u : U, P_X x * P_UgX x u * P_YgX x y
      = (P_X x * P_YgX x y) * ∑ u : U, P_UgX x u := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ ↦ by ring
    _ = P_X x * P_YgX x y := by rw [hPU.sum_eq_one x, mul_one]

/-- Posterior identification along $U - X - Y$:
`posterior (marginalU P_X P_UgX) (inducedChannel P_X P_UgX P_YgX) y u` equals
`posteriorU P_X P_UgX P_YgX y u`. -/
lemma posterior_inducedChannel [Fintype X] [Nonempty X] [Fintype U]
    {P_X : X → ℝ} {P_UgX : X → U → ℝ} (P_YgX : X → Y → ℝ)
    (hPX : ∀ x, 0 ≤ P_X x) (hPU : IsDiscreteMarkovKernel P_UgX) (y : Y) (u : U) :
    posterior (marginalU P_X P_UgX) (inducedChannel P_X P_UgX P_YgX) y u =
      posteriorU P_X P_UgX P_YgX y u := by
  rw [posterior_apply, posteriorU_apply, marginalU_mul_inducedChannel P_YgX hPX hPU.nonneg,
    marginalY_inducedChannel P_YgX hPX hPU y]

/-- Closedness under pre-processing: for any Markov chain $U - X - Y$ and any outcome $y \in Y$,
the maximal guessing leakage of $U$ given $Y = y$ does not exceed that of $X$ given $Y = y$. -/
theorem maxGuessingLeakage_preproc_le [Fintype X] [Nonempty X] [Fintype U]
    {P_X : X → ℝ} {P_UgX : X → U → ℝ} {P_YgX : X → Y → ℝ}
    (hPX : IsProbDist P_X) (hPU : IsDiscreteMarkovKernel P_UgX) (y : Y) :
    maxGuessingLeakage (marginalU P_X P_UgX) (inducedChannel P_X P_UgX P_YgX) y ≤
      maxGuessingLeakage P_X P_YgX y := by
  let P_U := marginalU P_X P_UgX
  let P_YgU := inducedChannel P_X P_UgX P_YgX
  rw [maxGuessingLeakage_def]
  refine iSup_le fun n ↦ iSup_le fun _ ↦ iSup_le fun P_VgU ↦ ?_
  let P_VgX : X → Fin n → ℝ := compKernel P_UgX P_VgU.1
  have hPV : IsDiscreteMarkovKernel P_VgX := hPU.compKernel P_VgU.2
  have hmarg : marginalU P_U P_VgU.1 = marginalU P_X P_VgX := by
    ext v
    rw [marginalU_apply, marginalU_apply]
    simp_rw [P_U, marginalU_apply, P_VgX, compKernel_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun u _ ↦ by ring
  have hpost : posteriorU P_U P_VgU.1 P_YgU y = posteriorU P_X P_VgX P_YgX y := by
    ext v
    rw [posteriorU_apply, posteriorU_apply, marginalY_inducedChannel P_YgX hPX.nonneg hPU y]
    congr 1
    have h1 : ∀ u : U, P_U u * P_VgU.1 u v * P_YgU u y =
        (∑ x : X, P_X x * P_UgX x u * P_YgX x y) * P_VgU.1 u v := fun u ↦ by
      rw [← marginalU_mul_inducedChannel P_YgX hPX.nonneg hPU.nonneg u y]
      ring
    simp_rw [h1, P_VgX, compKernel_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun u _ ↦ by ring
  have heq : guessingLeakage P_U P_YgU P_VgU.1 y = guessingLeakage P_X P_YgX P_VgX y := by
    rw [guessingLeakage_eq_log_one_sub_max, guessingLeakage_eq_log_one_sub_max, hmarg, hpost]
  exact heq ▸ guessingLeakage_le_maxGuessingLeakage P_X P_YgX y P_VgX hPV

end CostFramework

end Papers.arxiv_2402_12967
