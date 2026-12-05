module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Prasad, Ellen Vitercik,
   Maria-Florina Balcan, Tuomas Sandholm, "New Sequence-Independent Lifting Techniques for
   Cutting Planes and When They Induce Facets", arXiv:2401.13773,
   https://arxiv.org/abs/2401.13773. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GomoryCut.Disjunction
public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import PaperLib.Optimization.IntegerProgramming.KnapsackCover.BalasZemel
public import PaperLib.Optimization.IntegerProgramming.KnapsackCover.SequenceIndependent

/-!
# Definitions for Sequence-Independent Lifting Techniques and Cut Domination

Core paper-specific definitions and basic APIs for Prasad, Vitercik, Balcan, and Sandholm
(`arXiv:2401.13773`):
- **Symmetric linear lifting family** (`linearWeight`, `linearLiftingFn`, `pcLiftingFn`,
  `gnsPaperLiftingFn`, `slopedRightEndpoints`, `closedLinearWeight`, `closedLinearLiftingFn`,
  `tildeStepLiftingFn`): the symmetric linear interpolation $w_k(x) = k x + (1 - k \rho_1)/2$,
  lifting functions $g_k = g_{w_k}$, piecewise-constant (PC) lifting $g_0$, GNS lifting
  $g_{1/\rho_1}$, the right-endpoint closure $\bar{g}_k$, and the infinite-horizon $\tilde{g}$
  extension.
- **Cut halfspaces and domination** (`unitCubeHalfspace`, `CutDominates`,
  `CutStrictlyDominates`): `[0, 1]^ι`-domination and its coordinatewise equivalence for lifted
  cover inequalities.

## Source correspondence

- `arxiv.tex:53-59`: `linearWeight`, `linearLiftingFn`,
  `pcLiftingFn`, `gnsPaperLiftingFn`, `slopedRightEndpoints`, `closedLinearLiftingFn`.
- `appendix.tex:21`: `tildeStepLiftingFn`.
- `arxiv.tex:61-64, 97-111, 191-193`: `unitCubeHalfspace`, `CutDominates`,
  `CutStrictlyDominates`, `cutDominates_liftedCut_iff`, `cutStrictlyDominates_liftedCut_iff`.

## Formalization Notes

See `README.md#formalization-notes` (and `Superadditive.lean` / `Comparisons.lean` /
`Facets.lean`) for the verified statement discrepancies repaired alongside these definitions.
-/

public section

namespace Papers.arxiv_2401_13773

open Optimization.KnapsackCover

section LinearLiftingFamily

/-- Symmetric linear weight $w_k(x) = k x + (1 - k \rho_1)/2$ on $[0, \rho_1]$. -/
noncomputable def linearWeight (ρ₁ k x : ℝ) : ℝ := k * x + (1 - k * ρ₁) / 2

lemma linearWeight_def (ρ₁ k x : ℝ) :
    linearWeight ρ₁ k x = k * x + (1 - k * ρ₁) / 2 := by rfl

@[simp] lemma linearWeight_apply (ρ₁ k x : ℝ) :
    linearWeight ρ₁ k x = k * x + (1 - k * ρ₁) / 2 := by rfl

lemma linearWeight_zero (ρ₁ x : ℝ) : linearWeight ρ₁ 0 x = 1 / 2 := by
  rw [linearWeight_def]; ring

lemma linearWeight_symm (ρ₁ k x : ℝ) :
    linearWeight ρ₁ k x + linearWeight ρ₁ k (ρ₁ - x) = 1 := by
  rw [linearWeight_def, linearWeight_def]; ring

lemma linearWeight_mono {ρ₁ k : ℝ} (hk : 0 ≤ k) : Monotone (linearWeight ρ₁ k) := by
  intro x y hxy; rw [linearWeight_def, linearWeight_def]; nlinarith

lemma linearWeight_mem_Icc {ρ₁ k x : ℝ} (hρ : 0 < ρ₁) (hk : k ∈ Set.Icc 0 (1 / ρ₁))
    (hx : x ∈ Set.Icc 0 ρ₁) : linearWeight ρ₁ k x ∈ Set.Icc (0 : ℝ) 1 := by
  have hkρ : k * ρ₁ ≤ 1 := (le_div_iff₀ hρ).mp hk.2
  rw [linearWeight_def, Set.mem_Icc]
  exact ⟨by nlinarith [hk.1, hx.1], by nlinarith [hk.1, hx.2]⟩

lemma linearWeight_eq_div_of_inv (ρ₁ x : ℝ) (hρ : ρ₁ ≠ 0) :
    linearWeight ρ₁ (1 / ρ₁) x = x / ρ₁ := by
  rw [linearWeight_def]; field_simp [hρ]; ring

/-- Lifting function $g_k = g_{w_k}$ associated with `linearWeight (guRho a b C 1) k`. -/
noncomputable def linearLiftingFn {ι : Type*} (a : ι → ℕ) (b : ℕ) (C : Finset ι)
    (k z : ℝ) : ℝ :=
  gnsLiftingFn a b C (linearWeight (guRho a b C 1) k) z

lemma linearLiftingFn_def {ι : Type*} (a : ι → ℕ) (b : ℕ) (C : Finset ι) (k z : ℝ) :
    linearLiftingFn a b C k z = gnsLiftingFn a b C (linearWeight (guRho a b C 1) k) z := by rfl

@[simp] lemma linearLiftingFn_zero {ι : Type*} (a : ι → ℕ) (b : ℕ) (C : Finset ι) (k : ℝ) :
    linearLiftingFn a b C k 0 = 0 := by
  rw [linearLiftingFn_def, gnsLiftingFn_zero]

lemma linearLiftingFn_eq_zero_of_nonpos {ι : Type*} (a : ι → ℕ) (b : ℕ) (C : Finset ι)
    (k : ℝ) {z : ℝ} (hz : z ≤ 0) : linearLiftingFn a b C k z = 0 := by
  rw [linearLiftingFn_def, gnsLiftingFn_eq_zero_of_nonpos _ _ _ _ hz]

lemma linearLiftingFn_eq_of_mem_flatInterval {ι : Type*} [DecidableEq ι] {a : ι → ℕ} {b : ℕ}
    {C : Finset ι} (hC : IsMinimalCover a b C) (k : ℝ) {h : ℕ} (hh : h < C.card) {z : ℝ}
    (hz : z ∈ flatInterval a b C h) : linearLiftingFn a b C k z = (h : ℝ) := by
  rw [linearLiftingFn_def, gnsLiftingFn_eq_of_mem_flatInterval hC _ hh hz]

lemma linearLiftingFn_eq_of_mem_slopedInterval {ι : Type*} [DecidableEq ι] {a : ι → ℕ} {b : ℕ}
    {C : Finset ι} (hC : IsMinimalCover a b C) (k : ℝ) {h : ℕ} (h1 : 1 ≤ h) (hh : h < C.card)
    {z : ℝ} (hz : z ∈ slopedInterval a b C h) :
    linearLiftingFn a b C k z =
      (h : ℝ) - linearWeight (guRho a b C 1) k
        ((prefixSum a C h : ℝ) - coverExcess a b C + guRho a b C h - z) := by
  rw [linearLiftingFn_def, gnsLiftingFn_eq_of_mem_slopedInterval hC _ h1 hh hz]

lemma linearLiftingFn_le_liftingFn {ι : Type*} [DecidableEq ι] {a : ι → ℕ} {b : ℕ}
    {C : Finset ι} (hC : IsMinimalCover a b C) {k : ℝ} (hk0 : 0 ≤ k)
    (hk1 : k * guRho a b C 1 ≤ 1) {z : ℝ} (hz : 0 ≤ z) :
    linearLiftingFn a b C k z ≤ liftingFn a b C z := by
  rw [linearLiftingFn_def]
  exact gnsLiftingFn_le_liftingFn hC (fun x hx ↦ by
    rw [linearWeight_def]; nlinarith [hx.1]) hz

lemma linearLiftingFn_nonneg {ι : Type*} [DecidableEq ι] {a : ι → ℕ} {b : ℕ}
    {C : Finset ι} (hC : IsMinimalCover a b C) {k : ℝ} (hk0 : 0 ≤ k)
    (hk1 : k * guRho a b C 1 ≤ 1) {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ linearLiftingFn a b C k z := by
  rw [linearLiftingFn_def]
  exact gnsLiftingFn_nonneg hC (fun x hx ↦ by
    rw [linearWeight_def]; nlinarith [hx.2]) hz

lemma linearLiftingFn_mem_Icc {ι : Type*} [DecidableEq ι] {a : ι → ℕ} {b : ℕ}
    {C : Finset ι} (hC : IsMinimalCover a b C) {k : ℝ} (hk0 : 0 ≤ k)
    (hk1 : k * guRho a b C 1 ≤ 1) {z : ℝ} (hz : 0 ≤ z) :
    linearLiftingFn a b C k z ∈ Set.Icc (0 : ℝ) ((C.card : ℝ) - 1) :=
  ⟨linearLiftingFn_nonneg hC hk0 hk1 hz,
    (linearLiftingFn_le_liftingFn hC hk0 hk1 hz).trans (liftingFn_le_card_sub_one a b C z)⟩

/-- Piecewise-constant (PC) lifting function $g_0$. -/
noncomputable def pcLiftingFn {ι : Type*} (a : ι → ℕ) (b : ℕ) (C : Finset ι) (z : ℝ) : ℝ :=
  linearLiftingFn a b C 0 z

lemma pcLiftingFn_def {ι : Type*} (a : ι → ℕ) (b : ℕ) (C : Finset ι) (z : ℝ) :
    pcLiftingFn a b C z = linearLiftingFn a b C 0 z := by rfl

@[simp] lemma pcLiftingFn_zero {ι : Type*} (a : ι → ℕ) (b : ℕ) (C : Finset ι) :
    pcLiftingFn a b C 0 = 0 := by
  rw [pcLiftingFn_def, linearLiftingFn_zero]

lemma pcLiftingFn_eq_of_mem_flatInterval {ι : Type*} [DecidableEq ι] {a : ι → ℕ} {b : ℕ}
    {C : Finset ι} (hC : IsMinimalCover a b C) {h : ℕ} (hh : h < C.card) {z : ℝ}
    (hz : z ∈ flatInterval a b C h) : pcLiftingFn a b C z = (h : ℝ) := by
  rw [pcLiftingFn_def, linearLiftingFn_eq_of_mem_flatInterval hC 0 hh hz]

lemma pcLiftingFn_eq_of_mem_slopedInterval {ι : Type*} [DecidableEq ι] {a : ι → ℕ} {b : ℕ}
    {C : Finset ι} (hC : IsMinimalCover a b C) {h : ℕ} (h1 : 1 ≤ h) (hh : h < C.card)
    {z : ℝ} (hz : z ∈ slopedInterval a b C h) : pcLiftingFn a b C z = (h : ℝ) - 1 / 2 := by
  rw [pcLiftingFn_def, linearLiftingFn_eq_of_mem_slopedInterval hC 0 h1 hh hz, linearWeight_zero]

lemma pcLiftingFn_nonneg {ι : Type*} [DecidableEq ι] {a : ι → ℕ} {b : ℕ} {C : Finset ι}
    (hC : IsMinimalCover a b C) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ pcLiftingFn a b C z :=
  pcLiftingFn_def a b C z ▸ linearLiftingFn_nonneg hC le_rfl (by simp) hz

lemma pcLiftingFn_le_liftingFn {ι : Type*} [DecidableEq ι] {a : ι → ℕ} {b : ℕ} {C : Finset ι}
    (hC : IsMinimalCover a b C) {z : ℝ} (hz : 0 ≤ z) :
    pcLiftingFn a b C z ≤ liftingFn a b C z :=
  pcLiftingFn_def a b C z ▸ linearLiftingFn_le_liftingFn hC le_rfl (by simp) hz

lemma pcLiftingFn_mem_Icc {ι : Type*} [DecidableEq ι] {a : ι → ℕ} {b : ℕ} {C : Finset ι}
    (hC : IsMinimalCover a b C) {z : ℝ} (hz : 0 ≤ z) :
    pcLiftingFn a b C z ∈ Set.Icc (0 : ℝ) ((C.card : ℝ) - 1) :=
  pcLiftingFn_def a b C z ▸ linearLiftingFn_mem_Icc hC le_rfl (by simp) hz

/-- Gu--Nemhauser--Savelsbergh (GNS) lifting function $g_{w_{\mathrm{GNS}}}$. -/
noncomputable def gnsPaperLiftingFn {ι : Type*} (a : ι → ℕ) (b : ℕ) (C : Finset ι)
    (z : ℝ) : ℝ :=
  gnsLiftingFn a b C (gnsStandardWeight a b C) z

lemma gnsPaperLiftingFn_def {ι : Type*} (a : ι → ℕ) (b : ℕ) (C : Finset ι) (z : ℝ) :
    gnsPaperLiftingFn a b C z = gnsLiftingFn a b C (gnsStandardWeight a b C) z := by rfl

@[simp] lemma gnsPaperLiftingFn_zero {ι : Type*} (a : ι → ℕ) (b : ℕ) (C : Finset ι) :
    gnsPaperLiftingFn a b C 0 = 0 := by
  rw [gnsPaperLiftingFn_def, gnsLiftingFn_zero]

lemma gnsPaperLiftingFn_eq_linearLiftingFn {ι : Type*} {a : ι → ℕ} {b : ℕ} {C : Finset ι}
    (hρ : guRho a b C 1 ≠ 0) (z : ℝ) :
    gnsPaperLiftingFn a b C z = linearLiftingFn a b C (1 / guRho a b C 1) z := by
  have hw : gnsStandardWeight a b C = linearWeight (guRho a b C 1) (1 / guRho a b C 1) := by
    ext x; rw [gnsStandardWeight_def, linearWeight_eq_div_of_inv _ _ hρ]
  rw [gnsPaperLiftingFn_def, linearLiftingFn_def, hw]

lemma gnsPaperLiftingFn_eq_of_mem_flatInterval {ι : Type*} [DecidableEq ι] {a : ι → ℕ} {b : ℕ}
    {C : Finset ι} (hC : IsMinimalCover a b C) {h : ℕ} (hh : h < C.card) {z : ℝ}
    (hz : z ∈ flatInterval a b C h) : gnsPaperLiftingFn a b C z = (h : ℝ) := by
  rw [gnsPaperLiftingFn_def, gnsLiftingFn_eq_of_mem_flatInterval hC _ hh hz]

lemma gnsPaperLiftingFn_eq_of_mem_slopedInterval {ι : Type*} [DecidableEq ι] {a : ι → ℕ}
    {b : ℕ} {C : Finset ι} (hC : IsMinimalCover a b C) {h : ℕ} (h1 : 1 ≤ h) (hh : h < C.card)
    {z : ℝ} (hz : z ∈ slopedInterval a b C h) :
    gnsPaperLiftingFn a b C z =
      (h : ℝ) - ((prefixSum a C h : ℝ) - coverExcess a b C + guRho a b C h - z) /
        guRho a b C 1 := by
  rw [gnsPaperLiftingFn_def, gnsLiftingFn_eq_of_mem_slopedInterval hC _ h1 hh hz,
    gnsStandardWeight_def]

lemma gnsPaperLiftingFn_nonneg {ι : Type*} [DecidableEq ι] {a : ι → ℕ} {b : ℕ} {C : Finset ι}
    (hC : IsMinimalCover a b C) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ gnsPaperLiftingFn a b C z := by
  rw [gnsPaperLiftingFn_def]
  exact gnsLiftingFn_nonneg hC (fun _ hx ↦ by
    rw [gnsStandardWeight_def]; exact (div_le_one (lt_of_le_of_lt hx.1 hx.2)).mpr hx.2.le) hz

lemma gnsPaperLiftingFn_le_liftingFn {ι : Type*} [DecidableEq ι] {a : ι → ℕ} {b : ℕ}
    {C : Finset ι} (hC : IsMinimalCover a b C) {z : ℝ} (hz : 0 ≤ z) :
    gnsPaperLiftingFn a b C z ≤ liftingFn a b C z := by
  rw [gnsPaperLiftingFn_def]
  exact gnsLiftingFn_le_liftingFn hC (fun _ hx ↦ by
    rw [gnsStandardWeight_def]; exact div_nonneg hx.1 (guRho_nonneg a b C 1)) hz

lemma gnsPaperLiftingFn_mem_Icc {ι : Type*} [DecidableEq ι] {a : ι → ℕ} {b : ℕ} {C : Finset ι}
    (hC : IsMinimalCover a b C) {z : ℝ} (hz : 0 ≤ z) :
    gnsPaperLiftingFn a b C z ∈ Set.Icc (0 : ℝ) ((C.card : ℝ) - 1) :=
  ⟨gnsPaperLiftingFn_nonneg hC hz,
    (gnsPaperLiftingFn_le_liftingFn hC hz).trans (liftingFn_le_card_sub_one a b C z)⟩

private lemma gnsLiftingFn_eq_liftingFn_of_gt {ι : Type*} [DecidableEq ι] {a : ι → ℕ} {b : ℕ}
    {C : Finset ι} (hC : IsMinimalCover a b C) (w : ℝ → ℝ) {z : ℝ} (hz : (b : ℝ) < z) :
    gnsLiftingFn a b C w z = liftingFn a b C z := by
  classical
  have hzp : 0 < z := (Nat.cast_nonneg b).trans_lt hz
  rw [gnsLiftingFn_def, ite_eq_right_iff.mpr fun h ↦ absurd hzp (not_lt.mpr h),
    dite_eq_right fun ⟨_, hk, hzk⟩ ↦ not_lt_of_ge
      (flatInterval_subset_Ioc hC (Finset.mem_range.mp hk) hzk).2 hz,
    dite_eq_right fun ⟨_, hk, hzk⟩ ↦ not_lt_of_ge
      (slopedInterval_subset_Ioc hC (Finset.mem_Ico.mp hk).1
        (Finset.mem_Ico.mp hk).2 hzk).2 hz]

/-- Convex-combination identity $g_k(z) = k \rho_1 g_{1/\rho_1}(z) + (1 - k \rho_1) g_0(z)$. -/
theorem linearLiftingFn_eq_convex_comb {ι : Type*} [DecidableEq ι] {a : ι → ℕ} {b : ℕ}
    {C : Finset ι} (hC : IsMinimalCover a b C) (hρ : 0 < guRho a b C 1) (k z : ℝ) :
    linearLiftingFn a b C k z =
      (k * guRho a b C 1) * gnsPaperLiftingFn a b C z +
        (1 - k * guRho a b C 1) * pcLiftingFn a b C z := by
  by_cases hz0 : z ≤ 0
  · rw [linearLiftingFn_eq_zero_of_nonpos a b C k hz0, pcLiftingFn_def,
      linearLiftingFn_eq_zero_of_nonpos a b C 0 hz0, gnsPaperLiftingFn_def,
      gnsLiftingFn_eq_zero_of_nonpos a b C _ hz0]
    ring
  have hzp : 0 < z := not_le.mp hz0
  by_cases hzb : z ≤ (b : ℝ)
  · rcases exists_mem_flatInterval_or_slopedInterval_of_mem_Ioc hC ⟨hzp, hzb⟩ with
      ⟨h, hh, hzf⟩ | ⟨h, h1, hh, hzs⟩
    · rw [linearLiftingFn_eq_of_mem_flatInterval hC k hh hzf,
        gnsPaperLiftingFn_eq_of_mem_flatInterval hC hh hzf,
        pcLiftingFn_eq_of_mem_flatInterval hC hh hzf]
      ring
    · rw [linearLiftingFn_eq_of_mem_slopedInterval hC k h1 hh hzs,
        gnsPaperLiftingFn_eq_of_mem_slopedInterval hC h1 hh hzs,
        pcLiftingFn_eq_of_mem_slopedInterval hC h1 hh hzs, linearWeight_def]
      field_simp [hρ.ne']; ring
  · have hb : (b : ℝ) < z := not_le.mp hzb
    rw [linearLiftingFn_def, gnsPaperLiftingFn_def, pcLiftingFn_def, linearLiftingFn_def,
      gnsLiftingFn_eq_liftingFn_of_gt hC _ hb, gnsLiftingFn_eq_liftingFn_of_gt hC _ hb,
      gnsLiftingFn_eq_liftingFn_of_gt hC _ hb]
    ring

/-- Right endpoints $\mu_h - \lambda + \rho_h$ ($1 \le h < |C|$, $\rho_h > 0$) of nonempty
sloped intervals. -/
noncomputable def slopedRightEndpoints {ι : Type*} (a : ι → ℕ) (b : ℕ) (C : Finset ι) :
    Set ℝ :=
  {z | ∃ h, 1 ≤ h ∧ h < C.card ∧ 0 < guRho a b C h ∧
    z = (prefixSum a C h : ℝ) - coverExcess a b C + guRho a b C h}

lemma slopedRightEndpoints_def {ι : Type*} (a : ι → ℕ) (b : ℕ) (C : Finset ι) :
    slopedRightEndpoints a b C = {z | ∃ h, 1 ≤ h ∧ h < C.card ∧ 0 < guRho a b C h ∧
      z = (prefixSum a C h : ℝ) - coverExcess a b C + guRho a b C h} := by rfl

@[simp, grind =] lemma mem_slopedRightEndpoints_iff {ι : Type*} {a : ι → ℕ} {b : ℕ}
    {C : Finset ι} {z : ℝ} :
    z ∈ slopedRightEndpoints a b C ↔ ∃ h, 1 ≤ h ∧ h < C.card ∧ 0 < guRho a b C h ∧
      z = (prefixSum a C h : ℝ) - coverExcess a b C + guRho a b C h := by rfl

/-- Weight function setting $w(0) = 0$ so that sloped right endpoints match the flat value $h$. -/
noncomputable def closedLinearWeight (ρ₁ k x : ℝ) : ℝ :=
  if x = 0 then 0 else linearWeight ρ₁ k x

lemma closedLinearWeight_def (ρ₁ k x : ℝ) :
    closedLinearWeight ρ₁ k x = if x = 0 then 0 else linearWeight ρ₁ k x := by rfl

@[simp] lemma closedLinearWeight_zero (ρ₁ k : ℝ) : closedLinearWeight ρ₁ k 0 = 0 := by
  rw [closedLinearWeight_def, ite_eq_left_iff]; exact fun h ↦ absurd rfl h

lemma closedLinearWeight_of_ne_zero (ρ₁ k : ℝ) {x : ℝ} (hx : x ≠ 0) :
    closedLinearWeight ρ₁ k x = linearWeight ρ₁ k x := by
  rw [closedLinearWeight_def, ite_eq_right_iff]; exact fun h ↦ absurd h hx

lemma closedLinearWeight_eq_linearWeight_of_inv {ρ₁ : ℝ} (hρ : ρ₁ ≠ 0) (x : ℝ) :
    closedLinearWeight ρ₁ (1 / ρ₁) x = linearWeight ρ₁ (1 / ρ₁) x := by
  by_cases hx : x = 0
  · subst hx; rw [closedLinearWeight_zero, linearWeight_eq_div_of_inv _ _ hρ, zero_div]
  · exact closedLinearWeight_of_ne_zero ρ₁ (1 / ρ₁) hx

/-- Right-endpoint-closed linear lifting function $\bar{g}_k$ taking value $h$ at
$\mu_h - \lambda + \rho_h$ ($1 \le h < |C|$, $\rho_h > 0$). -/
noncomputable def closedLinearLiftingFn {ι : Type*} (a : ι → ℕ) (b : ℕ) (C : Finset ι)
    (k z : ℝ) : ℝ :=
  gnsLiftingFn a b C (closedLinearWeight (guRho a b C 1) k) z

lemma closedLinearLiftingFn_def {ι : Type*} (a : ι → ℕ) (b : ℕ) (C : Finset ι) (k z : ℝ) :
    closedLinearLiftingFn a b C k z =
      gnsLiftingFn a b C (closedLinearWeight (guRho a b C 1) k) z := by rfl

@[simp] lemma closedLinearLiftingFn_zero {ι : Type*} (a : ι → ℕ) (b : ℕ) (C : Finset ι)
    (k : ℝ) : closedLinearLiftingFn a b C k 0 = 0 := by
  rw [closedLinearLiftingFn_def, gnsLiftingFn_zero]

lemma closedLinearLiftingFn_eq_of_mem_flatInterval {ι : Type*} [DecidableEq ι] {a : ι → ℕ}
    {b : ℕ} {C : Finset ι} (hC : IsMinimalCover a b C) (k : ℝ) {h : ℕ} (hh : h < C.card)
    {z : ℝ} (hz : z ∈ flatInterval a b C h) : closedLinearLiftingFn a b C k z = (h : ℝ) := by
  rw [closedLinearLiftingFn_def, gnsLiftingFn_eq_of_mem_flatInterval hC _ hh hz]

lemma closedLinearLiftingFn_eq_of_right_endpoint {ι : Type*} [DecidableEq ι] {a : ι → ℕ}
    {b : ℕ} {C : Finset ι} (hC : IsMinimalCover a b C) (k : ℝ) {h : ℕ} (h1 : 1 ≤ h)
    (hh : h < C.card) (hr : 0 < guRho a b C h) :
    closedLinearLiftingFn a b C k
        ((prefixSum a C h : ℝ) - coverExcess a b C + guRho a b C h) = (h : ℝ) := by
  have hz : (prefixSum a C h : ℝ) - coverExcess a b C + guRho a b C h ∈
      slopedInterval a b C h :=
    mem_slopedInterval_iff.mpr ⟨by linarith, le_rfl⟩
  rw [closedLinearLiftingFn_def, gnsLiftingFn_eq_of_mem_slopedInterval hC _ h1 hh hz,
    sub_self, closedLinearWeight_zero, sub_zero]

lemma closedLinearLiftingFn_eq_of_mem_sloped_lt {ι : Type*} [DecidableEq ι] {a : ι → ℕ}
    {b : ℕ} {C : Finset ι} (hC : IsMinimalCover a b C) (k : ℝ) {h : ℕ} (h1 : 1 ≤ h)
    (hh : h < C.card) {z : ℝ} (hz : z ∈ slopedInterval a b C h)
    (hz_lt : z < (prefixSum a C h : ℝ) - coverExcess a b C + guRho a b C h) :
    closedLinearLiftingFn a b C k z = linearLiftingFn a b C k z := by
  rw [closedLinearLiftingFn_def, linearLiftingFn_def,
    gnsLiftingFn_eq_of_mem_slopedInterval hC _ h1 hh hz,
    gnsLiftingFn_eq_of_mem_slopedInterval hC _ h1 hh hz,
    closedLinearWeight_of_ne_zero _ _ (sub_ne_zero.mpr hz_lt.ne')]

lemma closedLinearLiftingFn_eq_linearLiftingFn_of_notMem {ι : Type*} [DecidableEq ι] {a : ι → ℕ}
    {b : ℕ} {C : Finset ι} (hC : IsMinimalCover a b C) (k : ℝ) {z : ℝ}
    (hz : z ∉ slopedRightEndpoints a b C) :
    closedLinearLiftingFn a b C k z = linearLiftingFn a b C k z := by
  by_cases hz0 : z ≤ 0
  · rw [closedLinearLiftingFn_def, linearLiftingFn_def,
      gnsLiftingFn_eq_zero_of_nonpos _ _ _ _ hz0,
      gnsLiftingFn_eq_zero_of_nonpos _ _ _ _ hz0]
  have hzp : 0 < z := not_le.mp hz0
  by_cases hzb : z ≤ (b : ℝ)
  · rcases exists_mem_flatInterval_or_slopedInterval_of_mem_Ioc hC ⟨hzp, hzb⟩ with
      ⟨h, hh, hzf⟩ | ⟨h, h1, hh, hzs⟩
    · rw [closedLinearLiftingFn_eq_of_mem_flatInterval hC k hh hzf,
        linearLiftingFn_eq_of_mem_flatInterval hC k hh hzf]
    · have hr : 0 < guRho a b C h := slopedInterval_nonempty_iff.mp ⟨z, hzs⟩
      have hlt : z < (prefixSum a C h : ℝ) - coverExcess a b C + guRho a b C h :=
        lt_of_le_of_ne (mem_slopedInterval_iff.mp hzs).2 fun heq ↦
          hz (mem_slopedRightEndpoints_iff.mpr ⟨h, h1, hh, hr, heq⟩)
      exact closedLinearLiftingFn_eq_of_mem_sloped_lt hC k h1 hh hzs hlt
  · have hb : (b : ℝ) < z := not_le.mp hzb
    rw [closedLinearLiftingFn_def, linearLiftingFn_def,
      gnsLiftingFn_eq_liftingFn_of_gt hC _ hb, gnsLiftingFn_eq_liftingFn_of_gt hC _ hb]

lemma linearLiftingFn_le_closedLinearLiftingFn {ι : Type*} [DecidableEq ι] {a : ι → ℕ}
    {b : ℕ} {C : Finset ι} (hC : IsMinimalCover a b C) {k : ℝ} (hk0 : 0 ≤ k)
    (hk1 : k * guRho a b C 1 ≤ 1) (z : ℝ) :
    linearLiftingFn a b C k z ≤ closedLinearLiftingFn a b C k z := by
  by_cases hz0 : z ≤ 0
  · rw [linearLiftingFn_def, closedLinearLiftingFn_def,
      gnsLiftingFn_eq_zero_of_nonpos _ _ _ _ hz0,
      gnsLiftingFn_eq_zero_of_nonpos _ _ _ _ hz0]
  have hzp : 0 < z := not_le.mp hz0
  by_cases hzb : z ≤ (b : ℝ)
  · rcases exists_mem_flatInterval_or_slopedInterval_of_mem_Ioc hC ⟨hzp, hzb⟩ with
      ⟨h, hh, hzf⟩ | ⟨h, h1, hh, hzs⟩
    · rw [linearLiftingFn_eq_of_mem_flatInterval hC k hh hzf,
        closedLinearLiftingFn_eq_of_mem_flatInterval hC k hh hzf]
    · rcases eq_or_lt_of_le (mem_slopedInterval_iff.mp hzs).2 with hzr | hzlt
      · have hr : 0 < guRho a b C h := slopedInterval_nonempty_iff.mp ⟨z, hzs⟩
        rw [hzr, closedLinearLiftingFn_eq_of_right_endpoint hC k h1 hh hr,
          ← hzr, linearLiftingFn_eq_of_mem_slopedInterval hC k h1 hh hzs]
        have hwnn : 0 ≤ linearWeight (guRho a b C 1) k
            ((prefixSum a C h : ℝ) - coverExcess a b C + guRho a b C h - z) := by
          rw [linearWeight_def]; nlinarith [(mem_slopedInterval_iff.mp hzs).2]
        linarith
      · rw [closedLinearLiftingFn_eq_of_mem_sloped_lt hC k h1 hh hzs hzlt]
  · have hb : (b : ℝ) < z := not_le.mp hzb
    rw [linearLiftingFn_def, closedLinearLiftingFn_def,
      gnsLiftingFn_eq_liftingFn_of_gt hC _ hb, gnsLiftingFn_eq_liftingFn_of_gt hC _ hb]

lemma closedLinearLiftingFn_le_liftingFn {ι : Type*} [DecidableEq ι] {a : ι → ℕ} {b : ℕ}
    {C : Finset ι} (hC : IsMinimalCover a b C) {k : ℝ} (hk0 : 0 ≤ k)
    (hk1 : k * guRho a b C 1 ≤ 1) {z : ℝ} (hz : 0 ≤ z) :
    closedLinearLiftingFn a b C k z ≤ liftingFn a b C z := by
  rw [closedLinearLiftingFn_def]
  refine gnsLiftingFn_le_liftingFn hC (fun x hx ↦ ?_) hz
  rw [closedLinearWeight_def]; split_ifs
  · exact le_rfl
  · rw [linearWeight_def]; nlinarith [hx.1]

/-- Infinite-horizon generalized step-sequence lifting function $\tilde{g}_w$. -/
noncomputable def tildeStepLiftingFn (u v : ℕ → ℝ) (w : ℝ → ℝ) (z : ℝ) : ℝ :=
  @ite ℝ (z ≤ 0) (Classical.propDecidable _) 0
    (@dite ℝ (∃ h : ℕ, z ∈ Set.Ioc (stepPrefixSum u v h) (stepPrefixSum u v h + u h))
      (Classical.propDecidable _) (fun hf ↦ (hf.choose : ℝ))
      fun _ ↦ @dite ℝ
        (∃ h : ℕ, z ∈ Set.Ioc (stepPrefixSum u v h + u h) (stepPrefixSum u v (h + 1)))
        (Classical.propDecidable _)
        (fun hs ↦ (hs.choose : ℝ) + 1 - w (stepPrefixSum u v (hs.choose + 1) - z))
        fun _ ↦ 0)

lemma tildeStepLiftingFn_def (u v : ℕ → ℝ) (w : ℝ → ℝ) (z : ℝ) :
    tildeStepLiftingFn u v w z = @ite ℝ (z ≤ 0) (Classical.propDecidable _) 0
      (@dite ℝ (∃ h : ℕ, z ∈ Set.Ioc (stepPrefixSum u v h) (stepPrefixSum u v h + u h))
        (Classical.propDecidable _) (fun hf ↦ (hf.choose : ℝ))
        fun _ ↦ @dite ℝ
          (∃ h : ℕ, z ∈ Set.Ioc (stepPrefixSum u v h + u h) (stepPrefixSum u v (h + 1)))
          (Classical.propDecidable _)
          (fun hs ↦ (hs.choose : ℝ) + 1 - w (stepPrefixSum u v (hs.choose + 1) - z))
          fun _ ↦ 0) := by rfl

@[simp] lemma tildeStepLiftingFn_zero (u v : ℕ → ℝ) (w : ℝ → ℝ) :
    tildeStepLiftingFn u v w 0 = 0 := by
  rw [tildeStepLiftingFn_def, ite_eq_left_iff]; exact fun h ↦ absurd le_rfl h

end LinearLiftingFamily

section CutDomination

/-- The `[0, 1]^ι` halfspace cut set `{x | Optimization.IsUnitIntervalVec x} ∩
Optimization.cutHalfspace γ β`. -/
def unitCubeHalfspace {ι : Type*} [Fintype ι] (γ : ι → ℝ) (β : ℝ) : Set (ι → ℝ) :=
  {x | Optimization.IsUnitIntervalVec x} ∩ Optimization.cutHalfspace γ β

lemma unitCubeHalfspace_def {ι : Type*} [Fintype ι] (γ : ι → ℝ) (β : ℝ) :
    unitCubeHalfspace γ β =
      {x | Optimization.IsUnitIntervalVec x} ∩ Optimization.cutHalfspace γ β := by
  rfl

@[simp, grind =] lemma mem_unitCubeHalfspace_iff {ι : Type*} [Fintype ι] {γ : ι → ℝ} {β : ℝ}
    {x : ι → ℝ} :
    x ∈ unitCubeHalfspace γ β ↔ (∀ j, x j ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ j, γ j * x j ≤ β := by rfl

/-- Cut `(γ₁, β₁)` dominates `(γ₂, β₂)` on `[0, 1]^ι` if every `[0, 1]^ι` point satisfying
`(γ₁, β₁)` also satisfies `(γ₂, β₂)`. -/
def CutDominates {ι : Type*} [Fintype ι] (γ₁ γ₂ : ι → ℝ) (β₁ β₂ : ℝ) : Prop :=
  unitCubeHalfspace γ₁ β₁ ⊆ unitCubeHalfspace γ₂ β₂

lemma cutDominates_def {ι : Type*} [Fintype ι] (γ₁ γ₂ : ι → ℝ) (β₁ β₂ : ℝ) :
    CutDominates γ₁ γ₂ β₁ β₂ = (unitCubeHalfspace γ₁ β₁ ⊆ unitCubeHalfspace γ₂ β₂) := by rfl

@[simp, grind =] lemma cutDominates_iff {ι : Type*} [Fintype ι] {γ₁ γ₂ : ι → ℝ} {β₁ β₂ : ℝ} :
    CutDominates γ₁ γ₂ β₁ β₂ ↔ unitCubeHalfspace γ₁ β₁ ⊆ unitCubeHalfspace γ₂ β₂ := by rfl

/-- Cut `(γ₁, β₁)` strictly dominates `(γ₂, β₂)` on `[0, 1]^ι` if its feasible set in `[0, 1]^ι`
is a proper subset of `(γ₂, β₂)`'s feasible set. -/
def CutStrictlyDominates {ι : Type*} [Fintype ι] (γ₁ γ₂ : ι → ℝ) (β₁ β₂ : ℝ) : Prop :=
  unitCubeHalfspace γ₁ β₁ ⊂ unitCubeHalfspace γ₂ β₂

lemma cutStrictlyDominates_def {ι : Type*} [Fintype ι] (γ₁ γ₂ : ι → ℝ) (β₁ β₂ : ℝ) :
    CutStrictlyDominates γ₁ γ₂ β₁ β₂ = (unitCubeHalfspace γ₁ β₁ ⊂ unitCubeHalfspace γ₂ β₂) := by
  rfl

@[simp, grind =] lemma cutStrictlyDominates_iff {ι : Type*} [Fintype ι]
    {γ₁ γ₂ : ι → ℝ} {β₁ β₂ : ℝ} :
    CutStrictlyDominates γ₁ γ₂ β₁ β₂ ↔ unitCubeHalfspace γ₁ β₁ ⊂ unitCubeHalfspace γ₂ β₂ := by
  rfl

private lemma witness_of_lt_liftedCut {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Finset ι} (hC : C.Nonempty) {α₁ α₂ : ι → ℝ} {k : ι} (hkC : k ∉ C)
    (hk1 : α₁ k ∈ Set.Icc (0 : ℝ) ((C.card : ℝ) - 1)) (hk_lt : α₁ k < α₂ k) :
    ∃ x ∈ unitCubeHalfspace (liftedCutCoeffs C α₁) ((C.card : ℝ) - 1),
      x ∉ unitCubeHalfspace (liftedCutCoeffs C α₂) ((C.card : ℝ) - 1) := by
  let c : ℝ := ((C.card : ℝ) - 1 - α₁ k) / (C.card : ℝ)
  have hCpos : (0 : ℝ) < C.card := Nat.cast_pos.mpr hC.card_pos
  have hc0 : 0 ≤ c := div_nonneg (sub_nonneg.mpr hk1.2) hCpos.le
  have hc1 : c ≤ 1 := (div_le_one hCpos).mpr (by linarith [hk1.1])
  let x : ι → ℝ := fun j ↦ if j ∈ C then c else if j = k then 1 else 0
  have hx01 : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦ by
    dsimp [x]; split_ifs <;> exact ⟨by linarith, by linarith⟩
  have hsumC : ∑ j ∈ C, x j = (C.card : ℝ) - 1 - α₁ k := by
    rw [Finset.sum_congr rfl fun j hj ↦ show x j = c by simp [x, hj], Finset.sum_const,
      nsmul_eq_mul, mul_div_cancel₀ _ hCpos.ne']
  have hsum_out (α : ι → ℝ) : ∑ j ∈ Finset.univ \ C, α j * x j = α k := by
    have hk_in : k ∈ Finset.univ \ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hkC⟩
    rw [← Finset.add_sum_erase _ _ hk_in,
      Finset.sum_eq_zero fun j hj ↦ by
        have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
        have hjC : j ∉ C := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hj).2).2
        simp [x, hjC, hjk],
      add_zero]
    simp [x, hkC]
  refine ⟨x, mem_unitCubeHalfspace_iff.mpr ⟨hx01, ?_⟩, fun hmem ↦ ?_⟩
  · rw [sum_liftedCutCoeffs_mul, hsumC, hsum_out]; linarith
  · have h2 := (mem_unitCubeHalfspace_iff.mp hmem).2
    rw [sum_liftedCutCoeffs_mul, hsumC, hsum_out] at h2; linarith

/-- Domination of lifted cover cuts on `[0, 1]^ι` is equivalent to coefficient-wise domination
on `ι \ C` whenever the dominating cut satisfies `0 ≤ α₁ j ≤ |C| - 1`. -/
theorem cutDominates_liftedCut_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Finset ι} (hC : C.Nonempty) {α₁ α₂ : ι → ℝ}
    (hα₁ : ∀ j ∉ C, α₁ j ∈ Set.Icc (0 : ℝ) ((C.card : ℝ) - 1)) :
    CutDominates (liftedCutCoeffs C α₁) (liftedCutCoeffs C α₂)
        ((C.card : ℝ) - 1) ((C.card : ℝ) - 1) ↔
      ∀ j ∉ C, α₂ j ≤ α₁ j := by
  refine ⟨fun hdom j hjC ↦ ?_, fun hle x hx ↦ ?_⟩
  · by_contra hlt
    obtain ⟨x, hx1, hx2⟩ := witness_of_lt_liftedCut hC hjC (hα₁ j hjC) (not_le.mp hlt)
    exact hx2 (hdom hx1)
  · rw [mem_unitCubeHalfspace_iff] at hx ⊢
    refine ⟨hx.1, ?_⟩
    have h1 := hx.2
    rw [sum_liftedCutCoeffs_mul] at h1 ⊢
    have hs : ∑ j ∈ Finset.univ \ C, α₂ j * x j ≤ ∑ j ∈ Finset.univ \ C, α₁ j * x j :=
      Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right
        (hle j (Finset.mem_sdiff.mp hj).2) (hx.1 j).1
    linarith

/-- Strict domination of lifted cover cuts on `[0, 1]^ι` is equivalent to weak domination on
`ι \ C` with at least one strictly larger coefficient, when `0 ≤ α₁ j, α₂ j ≤ |C| - 1`. -/
theorem cutStrictlyDominates_liftedCut_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Finset ι} (hC : C.Nonempty) {α₁ α₂ : ι → ℝ}
    (hα₁ : ∀ j ∉ C, α₁ j ∈ Set.Icc (0 : ℝ) ((C.card : ℝ) - 1))
    (hα₂ : ∀ j ∉ C, α₂ j ∈ Set.Icc (0 : ℝ) ((C.card : ℝ) - 1)) :
    CutStrictlyDominates (liftedCutCoeffs C α₁) (liftedCutCoeffs C α₂)
        ((C.card : ℝ) - 1) ((C.card : ℝ) - 1) ↔
      (∀ j ∉ C, α₂ j ≤ α₁ j) ∧ ∃ j ∉ C, α₂ j < α₁ j := by
  rw [cutStrictlyDominates_iff, Set.ssubset_iff_subset_ne, ← cutDominates_iff,
    cutDominates_liftedCut_iff hC hα₁]
  refine ⟨fun ⟨hle, hne⟩ ↦ ⟨hle, ?_⟩, fun ⟨hle, j, hjC, hlt⟩ ↦ ⟨hle, fun heq ↦ ?_⟩⟩
  · by_contra hno; push Not at hno
    apply hne; ext x
    have hsub1 : ∀ j ∉ C, α₁ j ≤ α₂ j := fun j hj ↦ hno j hj
    exact ⟨fun hx ↦ ((cutDominates_liftedCut_iff hC hα₁).mpr hle) hx,
      fun hx ↦ ((cutDominates_liftedCut_iff hC hα₂).mpr hsub1) hx⟩
  · obtain ⟨x, hx2, hx1⟩ := witness_of_lt_liftedCut hC hjC (hα₂ j hjC) hlt
    exact hx1 (heq ▸ hx2)

end CutDomination

end Papers.arxiv_2401_13773
