module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md Sayeed Anwar, Dibakar Ghosh, Kevin
   O'Keeffe, "On forced swarmalators that move in higher-dimensional spaces", arXiv:2411.17336
   (v1), https://arxiv.org/abs/2411.17336v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17336.Models
public import Papers.arxiv_2411_17336.OrderParameters
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Sync-Dots Equilibria and Existence Domains for Higher-Dimensional Forced Swarmalators

This module formalizes the equal-cluster sync-dots configuration, its exact equilibrium condition
in arbitrary spatial dimension $p \ge 1$, the one-axis spatial offset specialization, and the exact
existence interval $((p - 2)(-K)/\sqrt{2}, p(-K)/\sqrt{2})$ for $K < 0$ (Sections IV.A.3, IV.B.3,
and Table 2 of Anwar, Ghosh, and O'Keeffe, `arXiv:2411.17336v1`, `main-v2.tex`).

## Main declarations

- `Papers.arxiv_2411_17336.syncDotsPos`, `syncDotsPhase`, `syncDotsConfig`: equal-cluster
  sync-dots state with cluster 1 at `(C, -π / 4)` and cluster 2 at `(C + Δ, π / 4)`.
- `Papers.arxiv_2411_17336.isPeriodicEquilibrium_syncDots_iff`,
  `isPeriodicEquilibrium_syncDots_iff_of_ne_zero`: exact $p$-dimensional equilibrium condition
  $\sum_{d=1}^p \cos(\Delta_d) = -\sqrt{2} F / K$ and explicit 1D, 2D, and 3D specializations.
- `Papers.arxiv_2411_17336.oneAxisDelta`, `syncDotsOneAxisConfig`: one-axis separation
  specialization with $\Delta_0$ along axis `0` and `0` along all other axes.
- `Papers.arxiv_2411_17336.exists_syncDotsOneAxis_equilibrium`: exact existence interval in
  dimension $p \ge 1$ together with 1D, 2D, and 3D specializations.

## Source correspondence

- `main-v2.tex` Section IV.A.3 (2D sync dots, lines 428–438), Section IV.B.3 (3D sync dots,
  lines 533–543), and Table 2 (`table2`, line 570).

## Formalization Notes

None in this module; see `ErrataCounterexamples.lean` and `SyncDotsStability.lean` for the
$-1 < K < 0$ transverse stability boundary.
-/

public section

namespace Papers.arxiv_2411_17336

/-- Spatial positions of the equal-cluster sync-dots configuration with cluster 1 at `C` and
cluster 2 at `C + Δ`. -/
noncomputable def syncDotsPos (p m : ℕ) (C Δ : Fin p → ℝ) : Fin (m + m) → Fin p → ℝ :=
  fun k d ↦ Fin.addCases (fun _ : Fin m ↦ C d) (fun _ : Fin m ↦ C d + Δ d) k

theorem syncDotsPos_def (p m : ℕ) (C Δ : Fin p → ℝ) :
    syncDotsPos p m C Δ =
      fun k d ↦ Fin.addCases (fun _ : Fin m ↦ C d) (fun _ : Fin m ↦ C d + Δ d) k := by
  unfold syncDotsPos; rfl

@[simp]
theorem syncDotsPos_castAdd (p m : ℕ) (C Δ : Fin p → ℝ) (i : Fin m) (d : Fin p) :
    syncDotsPos p m C Δ (Fin.castAdd m i) d = C d := by
  simp only [syncDotsPos_def, Fin.addCases_left]

theorem syncDotsPos_natAdd (p m : ℕ) (C Δ : Fin p → ℝ) (i : Fin m) (d : Fin p) :
    syncDotsPos p m C Δ (Fin.natAdd m i) d = C d + Δ d := by
  simp only [syncDotsPos_def, Fin.addCases_right]

@[simp]
theorem syncDotsPos_addNat (p m : ℕ) (C Δ : Fin p → ℝ) (i : Fin m) (d : Fin p) :
    syncDotsPos p m C Δ (i.addNat m) d = C d + Δ d := by
  rw [← Fin.natAdd_eq_addNat]
  exact syncDotsPos_natAdd p m C Δ i d

/-- Phase coordinates of the equal-cluster sync-dots configuration: `-π / 4` on cluster 1 and
`π / 4` on cluster 2. -/
noncomputable def syncDotsPhase (m : ℕ) : Fin (m + m) → ℝ :=
  Fin.addCases (fun _ : Fin m ↦ -(Real.pi / 4)) (fun _ : Fin m ↦ Real.pi / 4)

theorem syncDotsPhase_def (m : ℕ) :
    syncDotsPhase m =
      Fin.addCases (fun _ : Fin m ↦ -(Real.pi / 4)) (fun _ : Fin m ↦ Real.pi / 4) := by
  unfold syncDotsPhase; rfl

@[simp]
theorem syncDotsPhase_castAdd (m : ℕ) (i : Fin m) :
    syncDotsPhase m (Fin.castAdd m i) = -(Real.pi / 4) := by
  simp only [syncDotsPhase_def, Fin.addCases_left]

theorem syncDotsPhase_natAdd (m : ℕ) (i : Fin m) :
    syncDotsPhase m (Fin.natAdd m i) = Real.pi / 4 := by
  simp only [syncDotsPhase_def, Fin.addCases_right]

@[simp]
theorem syncDotsPhase_addNat (m : ℕ) (i : Fin m) :
    syncDotsPhase m (i.addNat m) = Real.pi / 4 := by
  rw [← Fin.natAdd_eq_addNat]
  exact syncDotsPhase_natAdd m i

/-- Equal-cluster sync-dots state `(x, θ)` with cluster 1 at `(C, -π / 4)` and cluster 2 at
`(C + Δ, π / 4)`. -/
noncomputable def syncDotsConfig (p m : ℕ) (C Δ : Fin p → ℝ) :
    (Fin (m + m) → Fin p → ℝ) × (Fin (m + m) → ℝ) :=
  (syncDotsPos p m C Δ, syncDotsPhase m)

theorem syncDotsConfig_def (p m : ℕ) (C Δ : Fin p → ℝ) :
    syncDotsConfig p m C Δ = (syncDotsPos p m C Δ, syncDotsPhase m) := by
  unfold syncDotsConfig; rfl

@[simp]
theorem syncDotsConfig_fst (p m : ℕ) (C Δ : Fin p → ℝ) :
    (syncDotsConfig p m C Δ).1 = syncDotsPos p m C Δ := by
  unfold syncDotsConfig; rfl

@[simp]
theorem syncDotsConfig_snd (p m : ℕ) (C Δ : Fin p → ℝ) :
    (syncDotsConfig p m C Δ).2 = syncDotsPhase m := by
  unfold syncDotsConfig; rfl

/-- Phase coherence of the equal-cluster sync-dots configuration equals `1 / √2` for `m > 0`. -/
theorem syncDotsConfig_phaseOrderParam (p : ℕ) {m : ℕ} (hm : 0 < m) (C Δ : Fin p → ℝ) :
    phaseOrderParam (m + m) (syncDotsConfig p m C Δ).2 = 1 / Real.sqrt 2 := by
  simpa [syncDotsConfig_snd, syncDotsPhase_def] using syncDots_phaseOrderParam hm

private lemma cos_pi_div_two_sub : Real.cos (Real.pi / 4 - -(Real.pi / 4)) = 0 := by
  have h : Real.pi / 4 - -(Real.pi / 4) = Real.pi / 2 := by ring
  rw [h, Real.cos_pi_div_two]

private lemma cos_neg_pi_div_two_sub : Real.cos (-(Real.pi / 4) - Real.pi / 4) = 0 := by
  have h : -(Real.pi / 4) - Real.pi / 4 = -(Real.pi / 2) := by ring
  rw [h, Real.cos_neg, Real.cos_pi_div_two]

private lemma sin_pi_div_two_sub : Real.sin (Real.pi / 4 - -(Real.pi / 4)) = 1 := by
  have h : Real.pi / 4 - -(Real.pi / 4) = Real.pi / 2 := by ring
  rw [h, Real.sin_pi_div_two]

private lemma sin_neg_pi_div_two_sub : Real.sin (-(Real.pi / 4) - Real.pi / 4) = -1 := by
  have h : -(Real.pi / 4) - Real.pi / 4 = -(Real.pi / 2) := by ring
  rw [h, Real.sin_neg, Real.sin_pi_div_two]

private lemma sin_pi_div_four_eq : Real.sin (Real.pi / 4) = 1 / Real.sqrt 2 := by
  rw [Real.sin_pi_div_four]
  have hsqrt : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp [hsqrt]
  norm_num [Real.sq_sqrt]

/-- Spatial equilibrium holds identically at `syncDotsConfig` because `cos (±π / 2) = 0` across
distinct clusters and `sin 0 = 0` within each cluster. -/
theorem normPeriodicSpatialRHS_syncDots (p m : ℕ) (C Δ : Fin p → ℝ) (i : Fin (m + m))
    (d : Fin p) :
    normPeriodicSpatialRHS (syncDotsConfig p m C Δ).1 (syncDotsConfig p m C Δ).2 i d = 0 := by
  rw [normPeriodicSpatialRHS_def, syncDotsConfig_fst, syncDotsConfig_snd]
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective i
  have hsum :
      (∑ j : Fin (m + m),
        Real.sin (syncDotsPos p m C Δ j d - syncDotsPos p m C Δ (finSumFinEquiv x) d) *
          Real.cos (syncDotsPhase m j - syncDotsPhase m (finSumFinEquiv x))) = 0 := by
    rw [Fin.sum_univ_add]
    cases x with
    | inl i₀ =>
      simp only [finSumFinEquiv_apply_left, syncDotsPos_castAdd, syncDotsPos_natAdd,
        syncDotsPhase_castAdd, syncDotsPhase_natAdd, sub_self, Real.sin_zero, Real.cos_zero,
        mul_one, cos_pi_div_two_sub, mul_zero, Finset.sum_const_zero, add_zero]
    | inr i₀ =>
      simp only [finSumFinEquiv_apply_right, syncDotsPos_castAdd, syncDotsPos_natAdd,
        syncDotsPhase_castAdd, syncDotsPhase_natAdd, cos_neg_pi_div_two_sub, mul_zero,
        Finset.sum_const_zero, sub_self, Real.sin_zero, zero_mul, zero_add]
  rw [hsum, mul_zero]

/-- Exact phase velocity on cluster 1 (`inl`) at `syncDotsConfig`. -/
theorem normPeriodicPhaseRHS_syncDots_castAdd {p m : ℕ} (hm : 0 < m) (K F : ℝ)
    (C Δ : Fin p → ℝ) (i : Fin m) :
    normPeriodicPhaseRHS K F (syncDotsConfig p m C Δ).1 (syncDotsConfig p m C Δ).2
        (Fin.castAdd m i) =
      F / Real.sqrt 2 + (K / 2) * ∑ d : Fin p, Real.cos (Δ d) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [normPeriodicPhaseRHS_def, syncDotsConfig_fst, syncDotsConfig_snd, syncDotsPhase_castAdd,
    Real.sin_neg, sin_pi_div_four_eq, Fin.sum_univ_add]
  have hsum1 :
      (∑ j : Fin m,
        Real.sin (syncDotsPhase m (Fin.castAdd m j) - -(Real.pi / 4)) *
          ∑ d : Fin p,
            Real.cos (syncDotsPos p m C Δ (Fin.castAdd m j) d -
              syncDotsPos p m C Δ (Fin.castAdd m i) d)) = 0 := by
    simp only [syncDotsPhase_castAdd, sub_self, Real.sin_zero, zero_mul, Finset.sum_const_zero]
  have hsum2 :
      (∑ j : Fin m,
        Real.sin (syncDotsPhase m (Fin.natAdd m j) - -(Real.pi / 4)) *
          ∑ d : Fin p,
            Real.cos (syncDotsPos p m C Δ (Fin.natAdd m j) d -
              syncDotsPos p m C Δ (Fin.castAdd m i) d)) =
        (m : ℝ) * ∑ d : Fin p, Real.cos (Δ d) := by
    simp only [syncDotsPhase_natAdd, sin_pi_div_two_sub, one_mul, syncDotsPos_natAdd,
      syncDotsPos_castAdd, add_sub_cancel_left, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [hsum1, hsum2, zero_add]
  push_cast; field_simp [hm_ne]; ring

/-- Exact phase velocity on cluster 2 (`inr`) at `syncDotsConfig`. -/
theorem normPeriodicPhaseRHS_syncDots_natAdd {p m : ℕ} (hm : 0 < m) (K F : ℝ)
    (C Δ : Fin p → ℝ) (i : Fin m) :
    normPeriodicPhaseRHS K F (syncDotsConfig p m C Δ).1 (syncDotsConfig p m C Δ).2
        (Fin.natAdd m i) =
      -(F / Real.sqrt 2 + (K / 2) * ∑ d : Fin p, Real.cos (Δ d)) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [normPeriodicPhaseRHS_def, syncDotsConfig_fst, syncDotsConfig_snd, syncDotsPhase_natAdd,
    sin_pi_div_four_eq, Fin.sum_univ_add]
  have hsum1 :
      (∑ j : Fin m,
        Real.sin (syncDotsPhase m (Fin.castAdd m j) - Real.pi / 4) *
          ∑ d : Fin p,
            Real.cos (syncDotsPos p m C Δ (Fin.castAdd m j) d -
              syncDotsPos p m C Δ (Fin.natAdd m i) d)) =
        -((m : ℝ) * ∑ d : Fin p, Real.cos (Δ d)) := by
    simp only [syncDotsPhase_castAdd, sin_neg_pi_div_two_sub, syncDotsPos_castAdd,
      syncDotsPos_natAdd, sub_add_cancel_left, Real.cos_neg, neg_one_mul, Finset.sum_neg_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum2 :
      (∑ j : Fin m,
        Real.sin (syncDotsPhase m (Fin.natAdd m j) - Real.pi / 4) *
          ∑ d : Fin p,
            Real.cos (syncDotsPos p m C Δ (Fin.natAdd m j) d -
              syncDotsPos p m C Δ (Fin.natAdd m i) d)) = 0 := by
    simp only [syncDotsPhase_natAdd, sub_self, Real.sin_zero, zero_mul, Finset.sum_const_zero]
  rw [hsum1, hsum2, add_zero]
  push_cast; field_simp [hm_ne]; ring

/-- **General $p$-dimensional sync-dots equilibrium characterization**: for $m > 0$,
`syncDotsConfig p m C Δ` is an equilibrium of the normalized periodic-BC swarmalator model if and
only if $F / \sqrt{2} + (K / 2) \sum_{d=1}^p \cos(\Delta_d) = 0$. -/
theorem isPeriodicEquilibrium_syncDots_iff {p m : ℕ} (hm : 0 < m) (K F : ℝ)
    (C Δ : Fin p → ℝ) :
    IsPeriodicEquilibrium K F (syncDotsConfig p m C Δ).1 (syncDotsConfig p m C Δ).2 ↔
      F / Real.sqrt 2 + (K / 2) * ∑ d : Fin p, Real.cos (Δ d) = 0 := by
  rw [isPeriodicEquilibrium_iff]
  constructor
  · intro ⟨_, hphase⟩
    have h0 := hphase (Fin.castAdd m ⟨0, hm⟩)
    rwa [normPeriodicPhaseRHS_syncDots_castAdd hm] at h0
  · intro heq
    refine ⟨fun i d ↦ normPeriodicSpatialRHS_syncDots p m C Δ i d, fun i ↦ ?_⟩
    obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective i
    cases x with
    | inl i₀ => rw [finSumFinEquiv_apply_left, normPeriodicPhaseRHS_syncDots_castAdd hm, heq]
    | inr i₀ =>
      rw [finSumFinEquiv_apply_right, normPeriodicPhaseRHS_syncDots_natAdd hm, heq, neg_zero]

/-- Equivalent $p$-dimensional sync-dots equilibrium equation when $K \neq 0$:
$\sum_{d=1}^p \cos(\Delta_d) = -\sqrt{2} F / K$. -/
theorem isPeriodicEquilibrium_syncDots_iff_of_ne_zero {p m : ℕ} (hm : 0 < m)
    {K : ℝ} (hK : K ≠ 0) (F : ℝ) (C Δ : Fin p → ℝ) :
    IsPeriodicEquilibrium K F (syncDotsConfig p m C Δ).1 (syncDotsConfig p m C Δ).2 ↔
      ∑ d : Fin p, Real.cos (Δ d) = -(Real.sqrt 2 * F / K) := by
  rw [isPeriodicEquilibrium_syncDots_iff hm]
  have hsqrt : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  constructor <;> intro h
  · have h1 : 2 * F + Real.sqrt 2 * K * ∑ d : Fin p, Real.cos (Δ d) = 0 := by
      have h' := congrArg ((2 * Real.sqrt 2) * ·) h
      field_simp [hsqrt] at h'
      linarith
    have h2 : Real.sqrt 2 * (Real.sqrt 2 * F + K * ∑ d : Fin p, Real.cos (Δ d)) = 0 := by
      rw [mul_add, ← mul_assoc, ← sq, hsq]
      linarith
    have h3 := (mul_eq_zero.mp h2).resolve_left hsqrt
    field_simp [hK]
    linarith
  · rw [h]; field_simp [hK, hsqrt]; ring_nf; rw [hsq]; ring

/-- 1D sync-dots equilibrium condition (`p = 1`). -/
theorem isPeriodicEquilibrium_syncDots_1D_iff {m : ℕ} (hm : 0 < m)
    {K : ℝ} (hK : K ≠ 0) (F : ℝ) (C Δ : Fin 1 → ℝ) :
    IsPeriodicEquilibrium K F (syncDotsConfig 1 m C Δ).1 (syncDotsConfig 1 m C Δ).2 ↔
      Real.cos (Δ 0) = -(Real.sqrt 2 * F / K) := by
  simpa using isPeriodicEquilibrium_syncDots_iff_of_ne_zero hm hK F C Δ

/-- 2D sync-dots equilibrium condition (`p = 2`). -/
theorem isPeriodicEquilibrium_syncDots_2D_iff {m : ℕ} (hm : 0 < m)
    {K : ℝ} (hK : K ≠ 0) (F : ℝ) (C Δ : Fin 2 → ℝ) :
    IsPeriodicEquilibrium K F (syncDotsConfig 2 m C Δ).1 (syncDotsConfig 2 m C Δ).2 ↔
      Real.cos (Δ 0) + Real.cos (Δ 1) = -(Real.sqrt 2 * F / K) := by
  simpa [Fin.sum_univ_two] using isPeriodicEquilibrium_syncDots_iff_of_ne_zero hm hK F C Δ

/-- 3D sync-dots equilibrium condition (`p = 3`). -/
theorem isPeriodicEquilibrium_syncDots_3D_iff {m : ℕ} (hm : 0 < m)
    {K : ℝ} (hK : K ≠ 0) (F : ℝ) (C Δ : Fin 3 → ℝ) :
    IsPeriodicEquilibrium K F (syncDotsConfig 3 m C Δ).1 (syncDotsConfig 3 m C Δ).2 ↔
      Real.cos (Δ 0) + Real.cos (Δ 1) + Real.cos (Δ 2) = -(Real.sqrt 2 * F / K) := by
  simpa [Fin.sum_univ_three, add_assoc] using
    isPeriodicEquilibrium_syncDots_iff_of_ne_zero hm hK F C Δ

/-- One-axis spatial separation vector with `Δ₀` along coordinate `0` and `0` along all
remaining spatial coordinates. -/
def oneAxisDelta (p : ℕ) (Δ₀ : ℝ) : Fin p → ℝ :=
  fun d ↦ if (d : ℕ) = 0 then Δ₀ else 0

theorem oneAxisDelta_def (p : ℕ) (Δ₀ : ℝ) :
    oneAxisDelta p Δ₀ = fun d : Fin p ↦ if (d : ℕ) = 0 then Δ₀ else 0 := by
  unfold oneAxisDelta; rfl

@[simp]
theorem oneAxisDelta_apply (p : ℕ) (Δ₀ : ℝ) (d : Fin p) :
    oneAxisDelta p Δ₀ d = if (d : ℕ) = 0 then Δ₀ else 0 := by
  unfold oneAxisDelta; rfl

/-- One-axis sync-dots configuration where cluster 2 differs from cluster 1 only along the first
spatial axis by `Δ₀`. -/
noncomputable def syncDotsOneAxisConfig (p m : ℕ) (C : Fin p → ℝ) (Δ₀ : ℝ) :
    (Fin (m + m) → Fin p → ℝ) × (Fin (m + m) → ℝ) :=
  syncDotsConfig p m C (oneAxisDelta p Δ₀)

theorem syncDotsOneAxisConfig_def (p m : ℕ) (C : Fin p → ℝ) (Δ₀ : ℝ) :
    syncDotsOneAxisConfig p m C Δ₀ = syncDotsConfig p m C (oneAxisDelta p Δ₀) := by
  unfold syncDotsOneAxisConfig; rfl

@[simp]
theorem syncDotsOneAxisConfig_fst (p m : ℕ) (C : Fin p → ℝ) (Δ₀ : ℝ) :
    (syncDotsOneAxisConfig p m C Δ₀).1 = syncDotsPos p m C (oneAxisDelta p Δ₀) := by
  unfold syncDotsOneAxisConfig; rw [syncDotsConfig_fst]

@[simp]
theorem syncDotsOneAxisConfig_snd (p m : ℕ) (C : Fin p → ℝ) (Δ₀ : ℝ) :
    (syncDotsOneAxisConfig p m C Δ₀).2 = syncDotsPhase m := by
  unfold syncDotsOneAxisConfig; rw [syncDotsConfig_snd]

/-- Sum of cosines across spatial dimensions for the one-axis separation `oneAxisDelta p Δ₀`
(`p ≥ 1`). -/
theorem sum_cos_oneAxisDelta {p : ℕ} (hp : 0 < p) (Δ₀ : ℝ) :
    ∑ d : Fin p, Real.cos (oneAxisDelta p Δ₀ d) = Real.cos Δ₀ + ((p - 1 : ℕ) : ℝ) := by
  let d₀ : Fin p := ⟨0, hp⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ d₀)]
  have h0 : Real.cos (oneAxisDelta p Δ₀ d₀) = Real.cos Δ₀ := by simp [d₀]
  have hrest :
      (∑ d ∈ Finset.univ.erase d₀, Real.cos (oneAxisDelta p Δ₀ d)) =
        ((p - 1 : ℕ) : ℝ) := by
    have hconst : (∑ d ∈ Finset.univ.erase d₀, Real.cos (oneAxisDelta p Δ₀ d)) =
        ∑ _d ∈ Finset.univ.erase d₀, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hne : (d : ℕ) ≠ 0 := fun hval ↦ (Finset.mem_erase.mp hd).1 (Fin.ext hval)
      simp [hne]
    rw [hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ d₀),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [h0, hrest]

/-- Exact equilibrium equation for the one-axis sync-dots state (`p ≥ 1, m > 0, K ≠ 0`):
$\cos \Delta_0 = -(p - 1) - \sqrt{2} F / K$. -/
theorem isPeriodicEquilibrium_syncDotsOneAxis_iff {p m : ℕ} (hp : 0 < p) (hm : 0 < m)
    {K : ℝ} (hK : K ≠ 0) (F : ℝ) (C : Fin p → ℝ) (Δ₀ : ℝ) :
    IsPeriodicEquilibrium K F (syncDotsOneAxisConfig p m C Δ₀).1
        (syncDotsOneAxisConfig p m C Δ₀).2 ↔
      Real.cos Δ₀ = -((p - 1 : ℕ) : ℝ) - Real.sqrt 2 * F / K := by
  rw [syncDotsOneAxisConfig_def, isPeriodicEquilibrium_syncDots_iff_of_ne_zero hm hK,
    sum_cos_oneAxisDelta hp]
  constructor <;> intro h <;> linarith

/-- **One-axis sync-dots existence domain** (`p ≥ 1, m > 0, K < 0`): a real separation `Δ₀`
making `syncDotsOneAxisConfig p m C Δ₀` an equilibrium exists if and only if
$((p - 2)(-K)) / \sqrt{2} \le F \le (p(-K)) / \sqrt{2}$. -/
theorem exists_syncDotsOneAxis_equilibrium {p m : ℕ} (hp : 0 < p) (hm : 0 < m)
    {K : ℝ} (hK : K < 0) (F : ℝ) (C : Fin p → ℝ) :
    (∃ Δ₀ : ℝ, IsPeriodicEquilibrium K F (syncDotsOneAxisConfig p m C Δ₀).1
        (syncDotsOneAxisConfig p m C Δ₀).2) ↔
      ((p : ℝ) - 2) * (-K) / Real.sqrt 2 ≤ F ∧ F ≤ (p : ℝ) * (-K) / Real.sqrt 2 := by
  have hK_ne : K ≠ 0 := hK.ne
  have hnegK : 0 < -K := neg_pos.mpr hK
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp, Nat.cast_one]
  have hdiv_eq : -(Real.sqrt 2 * F / K) = Real.sqrt 2 * F / (-K) := by ring
  constructor
  · rintro ⟨Δ₀, heq⟩
    rw [isPeriodicEquilibrium_syncDotsOneAxis_iff hp hm hK_ne, hcast] at heq
    have hlo : (p : ℝ) - 2 ≤ Real.sqrt 2 * F / (-K) := by
      linarith [Real.neg_one_le_cos Δ₀, heq, hdiv_eq]
    have hhi : Real.sqrt 2 * F / (-K) ≤ (p : ℝ) := by
      linarith [Real.cos_le_one Δ₀, heq, hdiv_eq]
    exact ⟨(div_le_iff₀' hsqrt).mpr ((le_div_iff₀ hnegK).mp hlo),
      (le_div_iff₀' hsqrt).mpr ((div_le_iff₀ hnegK).mp hhi)⟩
  · rintro ⟨hF_lo, hF_hi⟩
    let c : ℝ := -((p : ℝ) - 1) - Real.sqrt 2 * F / K
    have hlo : (p : ℝ) - 2 ≤ Real.sqrt 2 * F / (-K) :=
      (le_div_iff₀ hnegK).mpr ((div_le_iff₀' hsqrt).mp hF_lo)
    have hhi : Real.sqrt 2 * F / (-K) ≤ (p : ℝ) :=
      (div_le_iff₀ hnegK).mpr ((le_div_iff₀' hsqrt).mp hF_hi)
    refine ⟨Real.arccos c, ?_⟩
    rw [isPeriodicEquilibrium_syncDotsOneAxis_iff hp hm hK_ne, hcast,
      Real.cos_arccos (by dsimp [c]; linarith [hdiv_eq]) (by dsimp [c]; linarith [hdiv_eq])]

/-- 1D one-axis sync-dots existence interval (`p = 1, K < 0`):
$K / \sqrt{2} \le F \le -K / \sqrt{2}$. -/
theorem exists_syncDotsOneAxis_1D_equilibrium {m : ℕ} (hm : 0 < m) {K : ℝ} (hK : K < 0)
    (F : ℝ) (C : Fin 1 → ℝ) :
    (∃ Δ₀ : ℝ, IsPeriodicEquilibrium K F (syncDotsOneAxisConfig 1 m C Δ₀).1
        (syncDotsOneAxisConfig 1 m C Δ₀).2) ↔
      K / Real.sqrt 2 ≤ F ∧ F ≤ -K / Real.sqrt 2 := by
  have h := exists_syncDotsOneAxis_equilibrium (p := 1) (by decide) hm hK F C
  norm_num at h
  simpa [neg_div] using h

/-- 2D one-axis sync-dots existence interval (`p = 2, K < 0`): $0 \le F \le -\sqrt{2} K$. -/
theorem exists_syncDotsOneAxis_2D_equilibrium {m : ℕ} (hm : 0 < m) {K : ℝ} (hK : K < 0)
    (F : ℝ) (C : Fin 2 → ℝ) :
    (∃ Δ₀ : ℝ, IsPeriodicEquilibrium K F (syncDotsOneAxisConfig 2 m C Δ₀).1
        (syncDotsOneAxisConfig 2 m C Δ₀).2) ↔
      0 ≤ F ∧ F ≤ -(Real.sqrt 2 * K) := by
  have h := exists_syncDotsOneAxis_equilibrium (p := 2) (by decide) hm hK F C
  have hsqrt : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hrhs : -(2 * K) / Real.sqrt 2 = -(Real.sqrt 2 * K) := by
    field_simp [hsqrt]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  simpa [hrhs] using h

/-- 3D one-axis sync-dots existence interval (`p = 3, K < 0`):
$-K / \sqrt{2} \le F \le -3 K / \sqrt{2}$. -/
theorem exists_syncDotsOneAxis_3D_equilibrium {m : ℕ} (hm : 0 < m) {K : ℝ} (hK : K < 0)
    (F : ℝ) (C : Fin 3 → ℝ) :
    (∃ Δ₀ : ℝ, IsPeriodicEquilibrium K F (syncDotsOneAxisConfig 3 m C Δ₀).1
        (syncDotsOneAxisConfig 3 m C Δ₀).2) ↔
      -K / Real.sqrt 2 ≤ F ∧ F ≤ -(3 * K) / Real.sqrt 2 := by
  have h := exists_syncDotsOneAxis_equilibrium (p := 3) (by decide) hm hK F C
  norm_num at h
  simpa [neg_div, mul_comm, div_eq_mul_inv] using h

end Papers.arxiv_2411_17336

end
