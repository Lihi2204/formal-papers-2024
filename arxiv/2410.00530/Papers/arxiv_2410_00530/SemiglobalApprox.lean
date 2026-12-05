module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Trí Minh Lê and Sebastián Tapia-García, "On (discounted) global Eikonal equations in metric
spaces", arXiv:2410.00530 (v1), https://arxiv.org/abs/2410.00530. Original paper copyright (c)
2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/


public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2410_00530.LocalApproximation

import PaperLib.Geometry.Metric.HopfRinow
import TauCeti.Topology.MetricSpace.Length.Lipschitz

/-!
# Semiglobal Slope Approximation Between Global and Local Eikonal Equations

This module formalizes the `R`-semiglobal slope `G_R` and discrete `R`-step approximation family
`v_R` in Section 6.1 of Lê and Tapia-García (`arXiv:2410.00530v1`) under standard Lean axioms:
interpolation limits of `G_R` toward the global and local slopes, `R`-chain connectivity of
connected metric spaces (Lemma 6.2), the semiglobal subsolution bound `G_R[v_R] ≤ ℓ`
(Proposition 6.3), the asymptotic limits `R → +∞` and `R → 0⁺` of `v_R` (Theorem 6.5), and the
Hausdorff-Pompeiu sublevel extension on non-compact length spaces (Remark 6.6).

## Main declarations

- `Papers.«arxiv-2410.00530».semiglobalSlope`,
  `Papers.«arxiv-2410.00530».tendsto_semiglobalSlope_atTop`,
  `Papers.«arxiv-2410.00530».tendsto_semiglobalSlope_nhdsGT_zero`: `R`-semiglobal slope `G_R` and
  its limits as `R → +∞` and `R → 0⁺`.
- `Papers.«arxiv-2410.00530».RStepChain`,
  `Papers.«arxiv-2410.00530».exists_rStepChain_of_connectedSpace`,
  `Papers.«arxiv-2410.00530».semiglobalApprox`,
  `Papers.«arxiv-2410.00530».semiglobalSlope_semiglobalApprox_le`: finite `R`-step chains, Lemma
  6.2, discrete `R`-step value function `v_R`, and Proposition 6.3.
- `Papers.«arxiv-2410.00530».tendsto_semiglobalApprox_atTop`,
  `Papers.«arxiv-2410.00530».semiglobalApprox_le_localEikonalValue`,
  `Papers.«arxiv-2410.00530».tendsto_semiglobalApprox_nhdsGT_zero_le`,
  `Papers.«arxiv-2410.00530».tendstoUniformly_semiglobalApprox_nhdsGT_zero`,
  `Papers.«arxiv-2410.00530».tendsto_semiglobalApprox_nhdsGT_zero_of_hausdorffEDist`: Theorem 6.5
  `(i)`–`(iii)` and Remark 6.6.

## Source correspondence

Formalizes `main.tex` (`arXiv:2410.00530v1`), Section 6.1
(`\label{subsec: local-global}`, lines 1584–1804): `R`-semiglobal slope `G_R` and limits
(lines 1588–1595), `v_R` (`\label{eqn: fn vR}`, line 1599), Lemma 6.2 (`\label{lem.connect_G_R}`,
line 1614), Proposition 6.3 (`\label{prop: solution semiglobal}`, line 1630), Theorem 6.5
(`\label{thm: local and global}`, line 1655), and Remark 6.6 (`\label{rem: above}`, line 1802;
Remark 6.4 at line 1644 poses an open prose question).
-/

public section

open Filter Set Topology intervalIntegral
open scoped ENNReal NNReal

namespace Papers.arxiv_2410_00530

section SemiglobalSlope
variable {X : Type*} [MetricSpace X]

/-- The `R`-semiglobal slope `sup_{y ∈ B_R(x) \ {x}} (u x - u y)⁺ / d(x, y)` (equal to `0` when
`B_R(x) \ {x}` is empty). -/
noncomputable def semiglobalSlope (R : ℝ) (u : X → ℝ) (x : X) : ℝ≥0∞ :=
  ⨆ (y : X) (_ : y ∈ Metric.ball x R ∧ y ≠ x), ENNReal.ofReal (u x - u y) / edist x y

theorem semiglobalSlope_def (R : ℝ) (u : X → ℝ) (x : X) : semiglobalSlope R u x =
    ⨆ (y : X) (_ : y ∈ Metric.ball x R ∧ y ≠ x), ENNReal.ofReal (u x - u y) / edist x y := by rfl

/-- When `B_R(x) \ {x} = ∅`, `semiglobalSlope R u x = 0`. -/
theorem semiglobalSlope_of_forall_eq {R : ℝ} {u : X → ℝ} {x : X}
    (h : ∀ y ∈ Metric.ball x R, y = x) : semiglobalSlope R u x = 0 := by
  rw [semiglobalSlope_def]
  exact nonpos_iff_eq_zero.1 (iSup₂_le fun y hy ↦ (hy.2 (h y hy.1)).elim)

/-- Monotonicity of `semiglobalSlope R u x` in the radius `R`. -/
theorem semiglobalSlope_mono {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) (u : X → ℝ) (x : X) :
    semiglobalSlope R₁ u x ≤ semiglobalSlope R₂ u x :=
  iSup₂_le fun y hy ↦ le_iSup₂_of_le y ⟨Metric.ball_subset_ball hR hy.1, hy.2⟩ le_rfl

/-- As `R → +∞`, `semiglobalSlope R u x` converges to `globalSlope (fun y ↦ (u y : EReal)) x`. -/
theorem tendsto_semiglobalSlope_atTop (u : X → ℝ) (x : X) :
    Tendsto (fun R : ℝ ↦ semiglobalSlope R u x) atTop
      (𝓝 (globalSlope (fun y ↦ (u y : EReal)) x)) := by
  have hmono : Monotone fun R : ℝ ↦ semiglobalSlope R u x :=
    fun _ _ hR ↦ semiglobalSlope_mono hR u x
  have hsup : (⨆ R : ℝ, semiglobalSlope R u x) = globalSlope (fun y ↦ (u y : EReal)) x := by
    rw [globalSlope_coe]
    refine le_antisymm (iSup_le fun R ↦ iSup₂_le fun y hy ↦ le_iSup₂_of_le y hy.2 le_rfl)
      (iSup₂_le fun y hy ↦ le_iSup_of_le (dist x y + 1) (le_iSup₂_of_le y
        ⟨Metric.mem_ball.2 (by rw [dist_comm]; exact lt_add_one _), hy⟩ le_rfl))
  exact hsup ▸ tendsto_atTop_iSup hmono

/-- As `R → 0⁺`, `semiglobalSlope R u x` converges to `TauCeti.descendingSlope`. -/
theorem tendsto_semiglobalSlope_nhdsGT_zero (u : X → ℝ) (x : X) :
    Tendsto (fun R : ℝ ↦ semiglobalSlope R u x) (𝓝[>] 0)
      (𝓝 (TauCeti.descendingSlope (fun y ↦ (u y : EReal)) x)) := by
  let S := ⨅ R : {R : ℝ // 0 < R}, semiglobalSlope R.1 u x
  have hlim : Tendsto (fun R : ℝ ↦ semiglobalSlope R u x) (𝓝[>] 0) (𝓝 S) := by
    refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with R hR
      exact ha.trans_le (iInf_le (fun R : {R : ℝ // 0 < R} ↦ semiglobalSlope R.1 u x) ⟨R, hR⟩)
    · obtain ⟨⟨R₀, hR₀⟩, hlt⟩ := iInf_lt_iff.1 hb
      filter_upwards [Ioo_mem_nhdsGT hR₀] with R hR
      exact (semiglobalSlope_mono hR.2.le u x).trans_lt hlt
  have heq : S = TauCeti.descendingSlope (fun y ↦ (u y : EReal)) x := by
    refine le_antisymm ?_ (le_iInf fun ⟨R, hR⟩ ↦ ?_)
    · set L := TauCeti.descendingSlope (fun y ↦ (u y : EReal)) x
      by_cases hL : L = ⊤
      · rw [hL]; exact le_top
      · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
        have hlt : limsup (fun y ↦ ENNReal.ofReal (u x - u y) / edist x y) (𝓝[≠] x) < L + ε := by
          rw [← TauCeti.descendingSlope_coe]
          exact ENNReal.lt_add_right hL (ENNReal.coe_pos.2 hε).ne'
        obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 (eventually_lt_of_limsup_lt hlt)
        refine (iInf_le (fun R : {R : ℝ // 0 < R} ↦ semiglobalSlope R.1 u x) ⟨δ, hδ⟩).trans ?_
        exact iSup₂_le fun y hy ↦ (hball ⟨hy.1, hy.2⟩).le
    · refine TauCeti.descendingSlope_le_of_eventually_le ?_
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds x hR), self_mem_nhdsWithin]
        with y hy hyx
      rw [← EReal.coe_sub, EReal.real_coe_toENNReal]
      have hd0 : edist x y ≠ 0 := (edist_pos.2 (Ne.symm hyx)).ne'
      calc ENNReal.ofReal (u x - u y)
          = (ENNReal.ofReal (u x - u y) / edist x y) * edist x y :=
            (ENNReal.div_mul_cancel hd0 (edist_ne_top x y)).symm
        _ ≤ semiglobalSlope R u x * edist x y :=
            mul_le_mul_of_nonneg_right (le_iSup₂_of_le y ⟨hy, hyx⟩ le_rfl) zero_le
  exact heq ▸ hlim
end SemiglobalSlope

section RStepChainsAndApprox
variable {X : Type*} [MetricSpace X]

/-- Finite `R`-step chain `(k, seq)` starting at `x` and landing in `Y` at index `k` with
consecutive step distances `< R`. -/
def RStepChain (R : ℝ) (Y : Set X) (x : X) (p : ℕ × (ℕ → X)) : Prop :=
  p.2 0 = x ∧ p.2 p.1 ∈ Y ∧ ∀ i < p.1, dist (p.2 i) (p.2 (i + 1)) < R

theorem rStepChain_def (R : ℝ) (Y : Set X) (x : X) (p : ℕ × (ℕ → X)) : RStepChain R Y x p =
    (p.2 0 = x ∧ p.2 p.1 ∈ Y ∧ ∀ i < p.1, dist (p.2 i) (p.2 (i + 1)) < R) := by rfl

@[simp, grind =] theorem rStepChain_iff {R : ℝ} {Y : Set X} {x : X} {p : ℕ × (ℕ → X)} :
    RStepChain R Y x p ↔
      p.2 0 = x ∧ p.2 p.1 ∈ Y ∧ ∀ i < p.1, dist (p.2 i) (p.2 (i + 1)) < R := Iff.rfl

private lemma rStepChain_cons {R : ℝ} {Y : Set X} {x y : X} {p : ℕ × (ℕ → X)}
    (hxy : dist x y < R) (hp : RStepChain R Y y p) :
    RStepChain R Y x (p.1 + 1, fun i ↦ match i with | 0 => x | j + 1 => p.2 j) := by
  refine ⟨rfl, hp.2.1, fun i hi ↦ ?_⟩
  cases i with
  | zero => dsimp; rwa [hp.1]
  | succ j => exact hp.2.2 j (Nat.lt_of_succ_lt_succ hi)

/-- On a connected metric space, for any `R > 0` and nonempty target `Y ⊆ X`, every point `x : X`
can be joined to `Y` by a finite `R`-step chain. -/
theorem exists_rStepChain_of_connectedSpace [ConnectedSpace X] {R : ℝ} (hR : 0 < R) {Y : Set X}
    (hY : Y.Nonempty) (x : X) : ∃ p, RStepChain R Y x p := by
  let A : Set X := {z | ∃ p, RStepChain R Y z p}
  have hA_open : IsOpen A := Metric.isOpen_iff.2 fun z ⟨p, hp⟩ ↦
    ⟨R, hR, fun w hw ↦ ⟨_, rStepChain_cons hw hp⟩⟩
  have hA_closed : IsClosed A := isOpen_compl_iff.1 <| Metric.isOpen_iff.2 fun z hz ↦
    ⟨R, hR, fun w hw ⟨p, hp⟩ ↦ hz ⟨_, rStepChain_cons (by rwa [dist_comm]) hp⟩⟩
  obtain ⟨y₀, hy₀⟩ := hY
  have hA_ne : A.Nonempty := ⟨y₀, (0, fun _ ↦ y₀), rfl, hy₀, fun _ h ↦ (Nat.not_lt_zero _ h).elim⟩
  exact eq_univ_iff_forall.1 (IsClopen.eq_univ ⟨hA_closed, hA_open⟩ hA_ne) x

/-- Discrete `R`-step approximation value function `inf ∑_{i < k} ℓ(x_i) d(x_i, x_{i + 1})` over
`R`-step chains from `x` to `{y | ℓ y = 0}`. -/
noncomputable def semiglobalApprox (R : ℝ) (ℓ : X → ℝ) (x : X) : ℝ :=
  sInf ((fun p : ℕ × (ℕ → X) ↦ ∑ i ∈ Finset.range p.1, ℓ (p.2 i) * dist (p.2 i) (p.2 (i + 1))) ''
    {p | RStepChain R {y | ℓ y = 0} x p})

theorem semiglobalApprox_def (R : ℝ) (ℓ : X → ℝ) (x : X) : semiglobalApprox R ℓ x =
    sInf ((fun p : ℕ × (ℕ → X) ↦ ∑ i ∈ Finset.range p.1, ℓ (p.2 i) * dist (p.2 i) (p.2 (i + 1))) ''
      {p | RStepChain R {y | ℓ y = 0} x p}) := by rfl

private lemma bddBelow_image_rStepChain (R : ℝ) {ℓ : X → ℝ} (hℓ : ∀ x, 0 ≤ ℓ x) (x : X) :
    BddBelow ((fun p : ℕ × (ℕ → X) ↦
      ∑ i ∈ Finset.range p.1, ℓ (p.2 i) * dist (p.2 i) (p.2 (i + 1))) ''
      {p | RStepChain R {y | ℓ y = 0} x p}) :=
  ⟨0, fun _ ⟨p, _, hval⟩ ↦ hval ▸ Finset.sum_nonneg fun i _ ↦ mul_nonneg (hℓ (p.2 i)) dist_nonneg⟩

private lemma rStepChain_nonempty [ConnectedSpace X] {R : ℝ} (hR : 0 < R) {ℓ : X → ℝ}
    (hzero : ∃ z, ℓ z = 0) (x : X) :
    ({p : ℕ × (ℕ → X) | RStepChain R {y | ℓ y = 0} x p}).Nonempty :=
  let ⟨z, hz⟩ := hzero; exists_rStepChain_of_connectedSpace hR ⟨z, hz⟩ x

/-- Any admissible `R`-step chain upper-bounds `semiglobalApprox R ℓ x`. -/
theorem semiglobalApprox_le_sum {R : ℝ} {ℓ : X → ℝ} (hℓ : ∀ x, 0 ≤ ℓ x) {x : X}
    {p : ℕ × (ℕ → X)} (hp : RStepChain R {y | ℓ y = 0} x p) :
    semiglobalApprox R ℓ x ≤ ∑ i ∈ Finset.range p.1, ℓ (p.2 i) * dist (p.2 i) (p.2 (i + 1)) :=
  csInf_le (bddBelow_image_rStepChain R hℓ x) ⟨p, hp, rfl⟩

/-- `semiglobalApprox R ℓ` is nonnegative on connected metric spaces when `0 < R` and `0 ≤ ℓ`. -/
theorem semiglobalApprox_nonneg [ConnectedSpace X] {R : ℝ} (hR : 0 < R) {ℓ : X → ℝ}
    (hℓ : ∀ x, 0 ≤ ℓ x) (hzero : ∃ z, ℓ z = 0) (x : X) : 0 ≤ semiglobalApprox R ℓ x :=
  le_csInf ((rStepChain_nonempty hR hzero x).image _)
    fun _ ⟨p, _, hval⟩ ↦ hval ▸ Finset.sum_nonneg fun i _ ↦ mul_nonneg (hℓ (p.2 i)) dist_nonneg

/-- `semiglobalApprox R ℓ` vanishes at every zero of `ℓ`. -/
theorem semiglobalApprox_eq_zero_of_eq_zero (R : ℝ) {ℓ : X → ℝ} (hℓ : ∀ x, 0 ≤ ℓ x) {x : X}
    (hx : ℓ x = 0) : semiglobalApprox R ℓ x = 0 := by
  have hp : RStepChain R {y | ℓ y = 0} x (0, fun _ ↦ x) :=
    ⟨rfl, hx, fun _ h ↦ (Nat.not_lt_zero _ h).elim⟩
  exact le_antisymm ((semiglobalApprox_le_sum hℓ hp).trans_eq (by simp))
    (le_csInf ⟨0, (0, fun _ ↦ x), hp, by simp⟩ fun _ ⟨p, _, hval⟩ ↦
      hval ▸ Finset.sum_nonneg fun i _ ↦ mul_nonneg (hℓ (p.2 i)) dist_nonneg)

/-- `semiglobalApprox R ℓ x` is antitone in `R > 0`. -/
theorem semiglobalApprox_anti [ConnectedSpace X] {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR : R₁ ≤ R₂)
    {ℓ : X → ℝ} (hℓ : ∀ x, 0 ≤ ℓ x) (hzero : ∃ z, ℓ z = 0) (x : X) :
    semiglobalApprox R₂ ℓ x ≤ semiglobalApprox R₁ ℓ x :=
  le_csInf ((rStepChain_nonempty hR₁ hzero x).image _) fun _ ⟨_, hp, hval⟩ ↦
    hval ▸ semiglobalApprox_le_sum hℓ ⟨hp.1, hp.2.1, fun i hi ↦ (hp.2.2 i hi).trans_le hR⟩

private lemma semiglobalApprox_le_add [ConnectedSpace X] {R : ℝ} (hR : 0 < R) {ℓ : X → ℝ}
    (hℓ : ∀ x, 0 ≤ ℓ x) (hzero : ∃ z, ℓ z = 0) {x y : X} (hxy : dist x y < R) :
    semiglobalApprox R ℓ x ≤ ℓ x * dist x y + semiglobalApprox R ℓ y := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨_, ⟨p, hp, rfl⟩, hp_lt⟩ := (csInf_lt_iff (bddBelow_image_rStepChain R hℓ y)
    ((rStepChain_nonempty hR hzero y).image _)).1
    (lt_add_of_pos_right (semiglobalApprox R ℓ y) hε)
  have hcons := rStepChain_cons hxy hp
  let q : ℕ → X := fun i ↦ match i with | 0 => x | j + 1 => p.2 j
  have hsum : (∑ i ∈ Finset.range (p.1 + 1), ℓ (q i) * dist (q i) (q (i + 1))) =
      ℓ x * dist x y + ∑ i ∈ Finset.range p.1, ℓ (p.2 i) * dist (p.2 i) (p.2 (i + 1)) := by
    rw [Finset.sum_range_succ', add_comm]; simp [q, hp.1]
  have hle := semiglobalApprox_le_sum hℓ hcons
  dsimp at hle hp_lt
  linarith

/-- On a connected metric space with `R > 0`, `0 ≤ ℓ`, and `{z | ℓ z = 0}` nonempty,
`semiglobalSlope R (semiglobalApprox R ℓ) x ≤ ENNReal.ofReal (ℓ x)` for all `x : X`. -/
theorem semiglobalSlope_semiglobalApprox_le [ConnectedSpace X] {R : ℝ} (hR : 0 < R) {ℓ : X → ℝ}
    (hℓ : ∀ x, 0 ≤ ℓ x) (hzero : ∃ z, ℓ z = 0) (x : X) :
    semiglobalSlope R (semiglobalApprox R ℓ) x ≤ ENNReal.ofReal (ℓ x) := by
  rw [semiglobalSlope_def]
  refine iSup₂_le fun y ⟨hy_ball, hyx⟩ ↦ ?_
  rw [Metric.mem_ball, dist_comm] at hy_ball
  have hsub : semiglobalApprox R ℓ x - semiglobalApprox R ℓ y ≤ ℓ x * dist x y := by
    linarith [semiglobalApprox_le_add hR hℓ hzero hy_ball]
  rw [edist_dist]
  exact ENNReal.div_le_of_le_mul (ENNReal.ofReal_mul (hℓ x) ▸ ENNReal.ofReal_le_ofReal hsub)
end RStepChainsAndApprox

section Asymptotics
variable {X : Type*} [MetricSpace X]

/-- On a connected metric space with `0 ≤ ℓ` and `{z | ℓ z = 0}` nonempty,
`semiglobalApprox R ℓ x` converges to `seriesSolution ℓ x` as `R → +∞`. -/
theorem tendsto_semiglobalApprox_atTop [ConnectedSpace X] {ℓ : X → ℝ}
    (hℓ : ∀ x, 0 ≤ ℓ x) (hzero : ∃ z, ℓ z = 0) (x : X) :
    Tendsto (fun R : ℝ ↦ semiglobalApprox R ℓ x) atTop (𝓝 (seriesSolution ℓ x)) := by
  let vInf : X → ℝ := fun w ↦ ⨅ R : {R : ℝ // 0 < R}, semiglobalApprox R.1 ℓ w
  have hbdd (w : X) : BddBelow (range fun R : {R : ℝ // 0 < R} ↦ semiglobalApprox R.1 ℓ w) :=
    ⟨0, by rintro _ ⟨R, rfl⟩; exact semiglobalApprox_nonneg R.2 hℓ hzero w⟩
  have hvInf_nonneg (w : X) : 0 ≤ vInf w :=
    le_ciInf fun R ↦ semiglobalApprox_nonneg R.2 hℓ hzero w
  have hlim (w : X) : Tendsto (fun R : ℝ ↦ semiglobalApprox R ℓ w) atTop (𝓝 (vInf w)) := by
    have : Nonempty {R : ℝ // 0 < R} := ⟨⟨1, one_pos⟩⟩
    refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with R hR
      exact ha.trans_le (ciInf_le (hbdd w) ⟨R, hR⟩)
    · obtain ⟨_, ⟨R₀, rfl⟩, hlt⟩ := (csInf_lt_iff (hbdd w) (range_nonempty _)).1 hb
      filter_upwards [Ici_mem_atTop R₀.1] with R hR
      exact (semiglobalApprox_anti R₀.2 hR hℓ hzero w).trans_lt hlt
  have hge_u0 (w : X) : seriesSolution ℓ w ≤ vInf w := by
    have : Nonempty {R : ℝ // 0 < R} := ⟨⟨1, one_pos⟩⟩
    refine le_ciInf fun R ↦ le_csInf ((rStepChain_nonempty R.2 hzero w).image _) ?_
    rintro _ ⟨p, hp, rfl⟩
    let γ : ℕ → X := fun n ↦ if n ≤ p.1 then p.2 n else p.2 p.1
    have hγ : γ ∈ decayPaths ℓ w := mem_decayPaths_iff.2 ⟨by simp [γ, hp.1],
      tendsto_atTop_of_eventually_const (i₀ := p.1) fun n hn ↦ by
        dsimp [γ]; split_ifs with hle
        · obtain rfl := le_antisymm hle hn; exact hp.2.1
        · exact hp.2.1⟩
    have hvanish (n : ℕ) (hn : n ∉ Finset.range p.1) :
        ℓ (γ n) * dist (γ n) (γ (n + 1)) = 0 := by
      have hge : p.1 ≤ n := Nat.le_of_not_lt (Finset.mem_range.not.1 hn)
      have h1 : γ n = p.2 p.1 := by
        dsimp [γ]; split_ifs with hle
        · rw [le_antisymm hle hge]
        · rfl
      have h2 : γ (n + 1) = p.2 p.1 := by simp [γ, show ¬ n + 1 ≤ p.1 by omega]
      rw [h1, h2, dist_self, mul_zero]
    have hsum_eq : ∑ i ∈ Finset.range p.1, ℓ (γ i) * dist (γ i) (γ (i + 1)) =
        ∑ i ∈ Finset.range p.1, ℓ (p.2 i) * dist (p.2 i) (p.2 (i + 1)) :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hlt := Finset.mem_range.1 hi
        simp [γ, hlt.le, Nat.succ_le_of_lt hlt]
    exact (seriesSolution_le_tsum hℓ hγ (summable_of_ne_finset_zero hvanish)).trans_eq
      ((tsum_eq_sum hvanish).trans hsum_eq)
  have hsub : IsRealSubsolution 0 ℓ vInf := by
    rw [isRealSubsolution_iff]
    refine ⟨⟨by rintro _ ⟨w, rfl⟩; exact hvInf_nonneg w, fun b hb ↦ ?_⟩, fun w ↦ ?_⟩
    · obtain ⟨z₀, hz₀⟩ := hzero
      have hz0 : vInf z₀ = 0 := le_antisymm
        ((ciInf_le (hbdd z₀) ⟨1, one_pos⟩).trans_eq (semiglobalApprox_eq_zero_of_eq_zero 1 hℓ hz₀))
        (hvInf_nonneg z₀)
      exact hz0 ▸ hb (mem_range_self z₀)
    · rw [zero_mul, ENNReal.ofReal_zero, zero_add, globalSlope_coe_le_iff (hℓ w)]
      intro y; refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      obtain ⟨R, hR_gt, hRy_lt⟩ := ((eventually_gt_atTop (max (dist w y) 1)).and
        ((hlim y).eventually (gt_mem_nhds (lt_add_of_pos_right (vInf y) hε)))).exists
      have hR_pos : 0 < R := (lt_of_lt_of_le zero_lt_one (le_max_right _ _)).trans hR_gt
      have hdist_lt : dist w y < R := (le_max_left _ _).trans_lt hR_gt
      have hv_le : vInf w ≤ semiglobalApprox R ℓ w := ciInf_le (hbdd w) ⟨R, hR_pos⟩
      linarith [semiglobalApprox_le_add hR_pos hℓ hzero hdist_lt]
  have heq : vInf x = seriesSolution ℓ x := le_antisymm
    (le_seriesSolution_of_isRealSubsolution hℓ
      (HasCriticalDecaySeq.of_exists_eq_zero hzero) hsub x)
    (hge_u0 x)
  exact heq ▸ hlim x

private lemma sum_integral_equipartition {f : ℝ → ℝ} {h : ℝ} (hh : 0 ≤ h) (k : ℕ)
    (hf : ContinuousOn f (Icc 0 ((k : ℝ) * h))) :
    (∑ i ∈ Finset.range k, ∫ u in ((i : ℝ) * h)..(((i + 1 : ℕ) : ℝ) * h), f u) =
      ∫ u in (0 : ℝ)..((k : ℝ) * h), f u := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hm0 : (0 : ℝ) ≤ (m : ℝ) * h := mul_nonneg (Nat.cast_nonneg m) hh
    have hm1 : (m : ℝ) * h ≤ ((m + 1 : ℕ) : ℝ) * h := by push_cast; nlinarith
    have h01 : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * h := hm0.trans hm1
    have hint : IntervalIntegrable f MeasureTheory.volume 0 (((m + 1 : ℕ) : ℝ) * h) :=
      hf.intervalIntegrable_of_Icc h01
    have hint₁ := hint.mono_set
      (by rw [uIcc_of_le hm0, uIcc_of_le h01]; exact Icc_subset_Icc_right hm1)
    have hint₂ := hint.mono_set
      (by rw [uIcc_of_le hm1, uIcc_of_le h01]; exact Icc_subset_Icc_left hm0)
    rw [Finset.sum_range_succ, ih (hf.mono (Icc_subset_Icc_right hm1)),
      integral_add_adjacent_intervals hint₁ hint₂]

/-- On any length space with continuous nonnegative `ℓ` and `{z | ℓ z = 0}` nonempty,
`semiglobalApprox R ℓ x ≤ localEikonalValue ℓ x` for every `R > 0`. -/
theorem semiglobalApprox_le_localEikonalValue [TauCeti.IsLengthSpace X] {R : ℝ} (hR : 0 < R)
    {ℓ : X → ℝ} (hℓ_cont : Continuous ℓ) (hℓ : ∀ x, 0 ≤ ℓ x) (hzero : ∃ z, ℓ z = 0) (x : X) :
    semiglobalApprox R ℓ x ≤ localEikonalValue ℓ x := by
  rw [localEikonalValue_def]
  refine le_csInf ((admissibleLipCurve_nonempty hzero x).image _) ?_
  rintro _ ⟨⟨T, γ⟩, hp, rfl⟩
  change AdmissibleLipCurve ℓ x (T, γ) at hp
  rw [admissibleLipCurve_iff] at hp
  dsimp at hp ⊢
  by_cases hT0 : T = 0
  · have hx0 : ℓ x = 0 := by rw [← hp.2.2.1]; exact hT0 ▸ hp.2.2.2
    rw [semiglobalApprox_eq_zero_of_eq_zero R hℓ hx0, hT0]; simp
  · have hT_pos : 0 < T := lt_of_le_of_ne hp.1 (Ne.symm hT0)
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    let f : ℝ → ℝ := fun t ↦ ℓ (γ t)
    have hf_cont : ContinuousOn f (Icc 0 T) := hℓ_cont.comp_continuousOn hp.2.1.continuousOn
    obtain ⟨δ, hδ_pos, huc⟩ := Metric.uniformContinuousOn_iff.1
      (isCompact_Icc.uniformContinuousOn_of_continuous hf_cont) (ε / (2 * T))
      (div_pos hε (by positivity))
    let rMin := min R δ
    have hrMin_pos : 0 < rMin := lt_min hR hδ_pos
    let k : ℕ := Nat.floor (T / rMin) + 1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hTrMin : T / rMin < (k : ℝ) := by
      dsimp [k]; exact_mod_cast Nat.lt_floor_add_one (T / rMin)
    let h : ℝ := T / (k : ℝ)
    have hh_pos : 0 < h := div_pos hT_pos hk_pos
    have hh_lt : h < rMin :=
      (div_lt_iff₀ hk_pos).2 ((div_lt_iff₀ hrMin_pos).1 hTrMin |>.trans_eq (mul_comm _ _))
    have hkh : (k : ℝ) * h = T := mul_div_cancel₀ T hk_pos.ne'
    let seq : ℕ → X := fun i ↦ γ ((i : ℝ) * h)
    have hchain : RStepChain R {y | ℓ y = 0} x (k, seq) := by
      refine ⟨by simp [seq, hp.2.2.1], by dsimp [seq]; rw [hkh]; exact hp.2.2.2, fun i hi ↦ ?_⟩
      have hi1 : ((i + 1 : ℕ) : ℝ) * h ≤ T := hkh ▸
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hi) hh_pos.le
      have hd := hp.2.1.dist_le_mul ((i : ℝ) * h)
        ⟨by positivity, (mul_le_mul_of_nonneg_right (by exact_mod_cast hi.le) hh_pos.le).trans
          (hkh.le)⟩ (((i + 1 : ℕ) : ℝ) * h) ⟨by positivity, hi1⟩
      have hdiff : |((i : ℝ) * h) - (((i + 1 : ℕ) : ℝ) * h)| = h := by
        rw [show (i : ℝ) * h - ((i + 1 : ℕ) : ℝ) * h = -h by push_cast; ring, abs_neg,
          abs_of_pos hh_pos]
      rw [NNReal.coe_one, one_mul, Real.dist_eq, hdiff] at hd
      exact hd.trans_lt (hh_lt.trans_le (min_le_left _ _))
    have hstep_le (i : ℕ) (hi : i ∈ Finset.range k) :
        ℓ (seq i) * dist (seq i) (seq (i + 1)) ≤
          (∫ u in ((i : ℝ) * h)..(((i + 1 : ℕ) : ℝ) * h), f u) + (ε / (2 * T)) * h := by
      have hi_lt : i < k := Finset.mem_range.1 hi
      have ha_le : (i : ℝ) * h ≤ ((i + 1 : ℕ) : ℝ) * h := by push_cast; nlinarith
      have hb_T : ((i + 1 : ℕ) : ℝ) * h ≤ T := hkh ▸
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hi_lt) hh_pos.le
      have hd : dist (seq i) (seq (i + 1)) ≤ h := by
        have hd' := hp.2.1.dist_le_mul ((i : ℝ) * h) ⟨by positivity, ha_le.trans hb_T⟩
          (((i + 1 : ℕ) : ℝ) * h) ⟨by positivity, hb_T⟩
        rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_of_nonpos (sub_nonpos.2 ha_le),
          show -((i : ℝ) * h - ((i + 1 : ℕ) : ℝ) * h) = h by push_cast; ring] at hd'
        exact hd'
      have hint_seg : IntervalIntegrable f MeasureTheory.volume ((i : ℝ) * h)
          (((i + 1 : ℕ) : ℝ) * h) := (hf_cont.mono (Icc_subset_Icc (by positivity)
            hb_T)).intervalIntegrable_of_Icc ha_le
      have hint_low : (f ((i : ℝ) * h) - ε / (2 * T)) * h ≤
          ∫ u in ((i : ℝ) * h)..(((i + 1 : ℕ) : ℝ) * h), f u := by
        refine (by rw [integral_const, show ((i + 1 : ℕ) : ℝ) * h - (i : ℝ) * h = h by
          push_cast; ring, smul_eq_mul, mul_comm] :
          (f ((i : ℝ) * h) - ε / (2 * T)) * h =
            ∫ _ in ((i : ℝ) * h)..(((i + 1 : ℕ) : ℝ) * h),
              (f ((i : ℝ) * h) - ε / (2 * T))).trans_le
          (integral_mono_on ha_le intervalIntegrable_const hint_seg fun u hu ↦ ?_)
        have hdist_u : dist ((i : ℝ) * h) u < δ := by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hu.1), neg_sub]
          have : u - (i : ℝ) * h ≤ h := by
            have := hu.2; push_cast at this; linarith
          exact this.trans_lt (hh_lt.trans_le (min_le_right _ _))
        have hfu := abs_lt.1 (huc ((i : ℝ) * h) ⟨by positivity, ha_le.trans hb_T⟩ u
          ⟨(by positivity : (0 : ℝ) ≤ (i : ℝ) * h).trans hu.1, hu.2.trans hb_T⟩ hdist_u)
        linarith
      have hmul_le : ℓ (seq i) * dist (seq i) (seq (i + 1)) ≤ f ((i : ℝ) * h) * h :=
        mul_le_mul_of_nonneg_left hd (hℓ (seq i))
      linarith
    have hsum_le := Finset.sum_le_sum hstep_le
    rw [Finset.sum_add_distrib, sum_integral_equipartition hh_pos.le k (hkh.symm ▸ hf_cont), hkh,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
      show (k : ℝ) * (ε / (2 * T)) * h = ε / 2 by
        dsimp [h]; field_simp [hk_pos.ne', hT_pos.ne']] at hsum_le
    linarith [semiglobalApprox_le_sum hℓ hchain]

/-- On a length space with continuous nonnegative `ℓ` and `{z | ℓ z = 0}` nonempty,
`semiglobalApprox R ℓ x` converges along `𝓝[>] 0` to
`⨆ R : {R : ℝ // 0 < R}, semiglobalApprox R.1 ℓ x ≤ localEikonalValue ℓ x`. -/
theorem tendsto_semiglobalApprox_nhdsGT_zero_le [TauCeti.IsLengthSpace X] {ℓ : X → ℝ}
    (hℓ_cont : Continuous ℓ) (hℓ : ∀ x, 0 ≤ ℓ x) (hzero : ∃ z, ℓ z = 0) (x : X) :
    Tendsto (fun R : ℝ ↦ semiglobalApprox R ℓ x) (𝓝[>] 0)
        (𝓝 (⨆ R : {R : ℝ // 0 < R}, semiglobalApprox R.1 ℓ x)) ∧
      (⨆ R : {R : ℝ // 0 < R}, semiglobalApprox R.1 ℓ x) ≤ localEikonalValue ℓ x := by
  have : Nonempty X := ⟨hzero.choose⟩
  have : PathConnectedSpace X := TauCeti.IsLengthSpace.pathConnectedSpace
  have : Nonempty {R : ℝ // 0 < R} := ⟨⟨1, one_pos⟩⟩
  have hbdd : BddAbove (range fun R : {R : ℝ // 0 < R} ↦ semiglobalApprox R.1 ℓ x) :=
    ⟨localEikonalValue ℓ x, by rintro _ ⟨R, rfl⟩; exact
      semiglobalApprox_le_localEikonalValue R.2 hℓ_cont hℓ hzero x⟩
  refine ⟨tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩,
    ciSup_le fun R ↦ semiglobalApprox_le_localEikonalValue R.2 hℓ_cont hℓ hzero x⟩
  · obtain ⟨_, ⟨R₀, rfl⟩, hgt⟩ := (lt_csSup_iff hbdd (range_nonempty _)).1 ha
    filter_upwards [Ioo_mem_nhdsGT R₀.2] with R hR
    exact hgt.trans_le (semiglobalApprox_anti hR.1 hR.2.le hℓ hzero x)
  · filter_upwards [self_mem_nhdsWithin] with R hR
    exact (le_ciSup hbdd ⟨R, hR⟩).trans_lt hb

/-- In a geodesic space, any `x, y : X` are joined by a `1`-Lipschitz curve on `[0, dist x y]`. -/
theorem exists_unitSpeed_geodesic [TauCeti.IsGeodesicSpace X] (x y : X) :
    ∃ γ₀ : ℝ → X, LipschitzOnWith 1 γ₀ (Icc 0 (dist x y)) ∧ γ₀ 0 = x ∧ γ₀ (dist x y) = y := by
  by_cases hxy : x = y
  · subst hxy
    exact ⟨fun _ ↦ x, LipschitzOnWith.of_dist_le_mul fun _ _ _ _ ↦ by simp, rfl, by simp⟩
  · have hd_pos : 0 < dist x y := dist_pos.2 hxy
    obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x y
    refine ⟨fun t ↦ γ (t / dist x y), LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_,
      by simpa using hγ.source, by simpa [div_self hd_pos.ne'] using hγ.target⟩
    rw [hγ.dist_eq _ ⟨div_nonneg hs.1 hd_pos.le, (div_le_one hd_pos).2 hs.2⟩
      _ ⟨div_nonneg ht.1 hd_pos.le, (div_le_one hd_pos).2 ht.2⟩, ← sub_div, abs_div,
      abs_of_pos hd_pos, div_mul_cancel₀ _ hd_pos.ne', NNReal.coe_one, one_mul, Real.dist_eq]

/-- Telescoping upper bound on `localEikonalValue ℓ` along a chain prefix in a geodesic space. -/
theorem localEikonalValue_le_chain_prefix [TauCeti.IsGeodesicSpace X] {ℓ : X → ℝ}
    (hℓ_cont : Continuous ℓ) (hℓ : ∀ x, 0 ≤ ℓ x) (hzero : ∃ z, ℓ z = 0) (seq : ℕ → X) {η : ℝ}
    (hη : 0 ≤ η) : ∀ a : ℕ,
      (∀ i < a, ∀ w, dist (seq i) w ≤ dist (seq i) (seq (i + 1)) → ℓ w ≤ ℓ (seq i) + η) →
      localEikonalValue ℓ (seq 0) ≤ localEikonalValue ℓ (seq a) +
        ∑ i ∈ Finset.range a, (ℓ (seq i) + η) * dist (seq i) (seq (i + 1))
  | 0, _ => by simp
  | a + 1, hmod => by
    have ih := localEikonalValue_le_chain_prefix hℓ_cont hℓ hzero seq hη a
      fun i hi ↦ hmod i (Nat.lt_succ_of_lt hi)
    set da := dist (seq a) (seq (a + 1))
    obtain ⟨γ₀, hLip, h0, h1⟩ := exists_unitSpeed_geodesic (seq a) (seq (a + 1))
    have hint_f : IntervalIntegrable (fun t ↦ ℓ (γ₀ t)) MeasureTheory.volume 0 da :=
      (hℓ_cont.comp_continuousOn hLip.continuousOn).intervalIntegrable_of_Icc dist_nonneg
    have hint_le : (∫ t in (0 : ℝ)..da, ℓ (γ₀ t)) ≤ (ℓ (seq a) + η) * da :=
      (integral_mono_on dist_nonneg hint_f intervalIntegrable_const fun t ht ↦ by
        have hd := hLip.dist_le_mul 0 ⟨le_rfl, dist_nonneg⟩ t ht
        rw [h0, NNReal.coe_one, one_mul, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg ht.1] at hd
        exact hmod a (Nat.lt_succ_self a) (γ₀ t) (hd.trans ht.2)).trans_eq
        (by rw [integral_const, sub_zero, smul_eq_mul, mul_comm])
    have hstep := localEikonalValue_le_integral_add hℓ_cont hℓ hzero dist_nonneg hLip h0 h1
    rw [Finset.sum_range_succ]; linarith

/-- On a compact length space with continuous nonnegative `ℓ` and `{z | ℓ z = 0}` nonempty,
`semiglobalApprox R ℓ` converges uniformly on `X` to `localEikonalValue ℓ` along `𝓝[>] 0`. -/
theorem tendstoUniformly_semiglobalApprox_nhdsGT_zero [CompactSpace X] [TauCeti.IsLengthSpace X]
    {ℓ : X → ℝ} (hℓ_cont : Continuous ℓ) (hℓ : ∀ x, 0 ≤ ℓ x) (hzero : ∃ z, ℓ z = 0) :
    TendstoUniformly (fun R : ℝ ↦ semiglobalApprox R ℓ) (localEikonalValue ℓ) (𝓝[>] 0) := by
  classical
  have : Nonempty X := ⟨hzero.choose⟩
  have : TauCeti.IsGeodesicSpace X := TauCeti.IsLengthSpace.hopf_rinow.2
  have : PathConnectedSpace X := TauCeti.IsLengthSpace.pathConnectedSpace
  set V := localEikonalValue ℓ
  have hV_cont : Continuous V := continuous_localEikonalValue hℓ_cont hℓ hzero
  obtain ⟨xM, _, hxM⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hℓ_cont.continuousOn
  let M : ℝ := ℓ xM + 1
  have hM_pos : 0 < M := add_pos_of_nonneg_of_pos (hℓ xM) one_pos
  have hℓ_le_M (w : X) : ℓ w ≤ M := (hxM (mem_univ w)).trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨xB, _, hxB⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hV_cont.continuousOn
  let BV : ℝ := V xB
  have hBV_nonneg : 0 ≤ BV := localEikonalValue_nonneg hℓ hzero xB
  have hV_le_BV (w : X) : V w ≤ BV := hxB (mem_univ w)
  refine Metric.tendstoUniformly_iff.2 fun ε hε ↦ ?_
  let ρ : ℝ := ε / (4 * M)
  have hρ_pos : 0 < ρ := div_pos hε (by positivity)
  have hMρ : M * ρ = ε / 4 := by dsimp [ρ]; field_simp [hM_pos.ne']
  let Z : Set X := {z | ℓ z = 0}
  let Ω : Set X := {w | ∃ z ∈ Z, dist w z < ρ}
  have hΩ_eq : Ω = ⋃ z ∈ Z, Metric.ball z ρ := by ext w; simp [Ω, Metric.mem_ball]
  have hΩ_open : IsOpen Ω := hΩ_eq ▸ isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  have hV_Ω {w : X} (hw : w ∈ Ω) : V w ≤ ε / 4 := by
    obtain ⟨z, hz, hwz⟩ := hw
    obtain ⟨γ₀, hLip, h0, h1⟩ := exists_unitSpeed_geodesic w z
    have hadm : AdmissibleLipCurve ℓ w (dist w z, γ₀) :=
      admissibleLipCurve_iff.2 ⟨dist_nonneg, hLip, h0, by dsimp; rw [h1]; exact hz⟩
    have hint : IntervalIntegrable (fun t ↦ ℓ (γ₀ t)) MeasureTheory.volume 0 (dist w z) :=
      (hℓ_cont.comp_continuousOn hLip.continuousOn).intervalIntegrable_of_Icc dist_nonneg
    have hle : (∫ t in (0 : ℝ)..(dist w z), ℓ (γ₀ t)) ≤ M * dist w z :=
      (integral_mono_on dist_nonneg hint intervalIntegrable_const fun t _ ↦ hℓ_le_M _).trans_eq
        (by rw [integral_const, sub_zero, smul_eq_mul, mul_comm])
    have := mul_le_mul_of_nonneg_left hwz.le hM_pos.le
    linarith [localEikonalValue_le_integral hℓ hadm]
  by_cases hK : Ωᶜ.Nonempty
  · obtain ⟨yMin, hyMin_mem, hyMin⟩ :=
      hΩ_open.isClosed_compl.isCompact.exists_isMinOn hK hℓ_cont.continuousOn
    let Lρ : ℝ := ℓ yMin
    have hLρ_pos : 0 < Lρ := lt_of_le_of_ne (hℓ yMin) fun h0 ↦
      hyMin_mem ⟨yMin, h0.symm, by simpa using hρ_pos⟩
    let η : ℝ := (ε / 4) * Lρ / (BV + 1)
    have hη_pos : 0 < η := div_pos (mul_pos (by positivity) hLρ_pos) (by positivity)
    obtain ⟨R₀, hR₀_pos, huc⟩ := Metric.uniformContinuous_iff.1
      (CompactSpace.uniformContinuous_of_continuous hℓ_cont) η hη_pos
    let δ : ℝ := min (ε / 4) 1
    have hδ_pos : 0 < δ := lt_min (by positivity) one_pos
    filter_upwards [Ioo_mem_nhdsGT (lt_min hR₀_pos hδ_pos)] with R hR x
    have hv_le_V := semiglobalApprox_le_localEikonalValue hR.1 hℓ_cont hℓ hzero x
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hv_le_V)]
    by_cases hxΩ : x ∈ Ω
    · linarith [hV_Ω hxΩ, semiglobalApprox_nonneg hR.1 hℓ hzero x]
    · obtain ⟨_, ⟨p, hp, rfl⟩, hp_lt⟩ := (csInf_lt_iff (bddBelow_image_rStepChain R hℓ x)
        ((rStepChain_nonempty hR.1 hzero x).image _)).1
        (lt_add_of_pos_right (semiglobalApprox R ℓ x) hδ_pos)
      have hex_Ω : ∃ m, p.2 m ∈ Ω := ⟨p.1, p.2 p.1, hp.2.1, by simpa using hρ_pos⟩
      let a := Nat.find hex_Ω
      have ha_le_k : a ≤ p.1 := Nat.find_min' hex_Ω ⟨p.2 p.1, hp.2.1, by simpa using hρ_pos⟩
      have ha_in : p.2 a ∈ Ω := Nat.find_spec hex_Ω
      have hprefix_sum_le : (∑ i ∈ Finset.range a, ℓ (p.2 i) * dist (p.2 i) (p.2 (i + 1))) ≤
          ∑ i ∈ Finset.range p.1, ℓ (p.2 i) * dist (p.2 i) (p.2 (i + 1)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ha_le_k)
          fun i _ _ ↦ mul_nonneg (hℓ (p.2 i)) dist_nonneg
      have hlen_bound : (∑ i ∈ Finset.range a, dist (p.2 i) (p.2 (i + 1))) ≤ (BV + 1) / Lρ := by
        rw [le_div_iff₀ hLρ_pos, mul_comm, Finset.mul_sum]
        have h1 : (∑ i ∈ Finset.range a, Lρ * dist (p.2 i) (p.2 (i + 1))) ≤
            ∑ i ∈ Finset.range a, ℓ (p.2 i) * dist (p.2 i) (p.2 (i + 1)) :=
          Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right
            (hyMin (Nat.find_min hex_Ω (Finset.mem_range.1 hi))) dist_nonneg
        have hδ1 : δ ≤ 1 := min_le_right _ _
        dsimp at hp_lt; linarith [hV_le_BV x]
      have hV_chain := localEikonalValue_le_chain_prefix hℓ_cont hℓ hzero p.2 hη_pos.le a
        fun i hi w hw ↦ by
          have hd_lt : dist (p.2 i) w < R₀ :=
            (hw.trans_lt (hp.2.2 i (hi.trans_le ha_le_k))).trans (hR.2.trans_le (min_le_left _ _))
          have hlt_η := (abs_lt.1 (by simpa [Real.dist_eq] using huc hd_lt)).1
          linarith
      have hsplit : (∑ i ∈ Finset.range a, (ℓ (p.2 i) + η) * dist (p.2 i) (p.2 (i + 1))) =
          (∑ i ∈ Finset.range a, ℓ (p.2 i) * dist (p.2 i) (p.2 (i + 1))) +
            η * ∑ i ∈ Finset.range a, dist (p.2 i) (p.2 (i + 1)) := by
        simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      have hη_sum : η * (∑ i ∈ Finset.range a, dist (p.2 i) (p.2 (i + 1))) ≤ ε / 4 :=
        (mul_le_mul_of_nonneg_left hlen_bound hη_pos.le).trans_eq
          (by dsimp [η]; field_simp [hLρ_pos.ne', (show (0 : ℝ) < BV + 1 by positivity).ne'])
      rw [hp.1, hsplit] at hV_chain
      have hδ_ε : δ ≤ ε / 4 := min_le_left _ _
      dsimp at hp_lt; linarith [hV_Ω ha_in]
  · rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hK
    filter_upwards [self_mem_nhdsWithin] with R hR x
    have hv_le_V := semiglobalApprox_le_localEikonalValue hR hℓ_cont hℓ hzero x
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hv_le_V)]
    linarith [hV_Ω (hK ▸ mem_univ x), semiglobalApprox_nonneg hR hℓ hzero x]

private lemma exists_unitSpeed_curve_of_dist_lt_aux [TauCeti.IsLengthSpace X] {x y : X} {r : ℝ}
    (hr : dist x y < r) :
    ∃ γ₀ : ℝ → X, 0 < r ∧ LipschitzOnWith 1 γ₀ (Icc 0 r) ∧ γ₀ 0 = x ∧ γ₀ r = y := by
  have hr_pos : 0 < r := dist_nonneg.trans_lt hr
  obtain ⟨f, hf0, hf1, hLip⟩ := TauCeti.IsLengthSpace.exists_lipschitz_path hr
  let γ₀ : ℝ → X := fun t ↦ f (projIcc 0 1 zero_le_one (t / r))
  refine ⟨γ₀, hr_pos, LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_, by simp [γ₀, hf0], ?_⟩
  · have hsI : s / r ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hs.1 hr_pos.le, (div_le_one hr_pos).2 hs.2⟩
    have htI : t / r ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 hr_pos.le, (div_le_one hr_pos).2 ht.2⟩
    have hd := hLip.dist_le_mul (projIcc 0 1 zero_le_one (s / r)) (projIcc 0 1 zero_le_one (t / r))
    rw [Real.coe_toNNReal r hr_pos.le] at hd
    have hdt : dist (projIcc 0 1 zero_le_one (s / r)) (projIcc 0 1 zero_le_one (t / r)) =
        |s - t| / r := by
      change |(projIcc 0 1 zero_le_one (s / r) : ℝ) - (projIcc 0 1 zero_le_one (t / r) : ℝ)| = _
      rw [projIcc_of_mem zero_le_one hsI, projIcc_of_mem zero_le_one htI, ← sub_div, abs_div,
        abs_of_pos hr_pos]
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    exact hd.trans_eq (by rw [hdt, mul_div_cancel₀ _ hr_pos.ne'])
  · simp [γ₀, hf1, show projIcc 0 1 zero_le_one (r / r) = (1 : Icc (0 : ℝ) 1) from
      Subtype.ext (by simp [div_self hr_pos.ne'])]

private lemma localEikonalValue_le_chain_prefix_length [TauCeti.IsLengthSpace X] {ℓ : X → ℝ}
    (hℓ_cont : Continuous ℓ) (hℓ : ∀ x, 0 ≤ ℓ x) (hzero : ∃ z, ℓ z = 0) (seq : ℕ → X)
    {η δ : ℝ} (hη : 0 ≤ η) (hδ : 0 < δ) : ∀ a : ℕ,
      (∀ i < a, ∀ w, dist (seq i) w ≤ dist (seq i) (seq (i + 1)) + δ → ℓ w ≤ ℓ (seq i) + η) →
      localEikonalValue ℓ (seq 0) ≤ localEikonalValue ℓ (seq a) +
        ∑ i ∈ Finset.range a, (ℓ (seq i) + η) * (dist (seq i) (seq (i + 1)) + δ)
  | 0, _ => by simp
  | a + 1, hmod => by
    have ih := localEikonalValue_le_chain_prefix_length hℓ_cont hℓ hzero seq hη hδ a
      (fun i hi ↦ hmod i (Nat.lt_succ_of_lt hi))
    set da := dist (seq a) (seq (a + 1))
    obtain ⟨γ₀, hr_pos, hLip, h0, h1⟩ :=
      exists_unitSpeed_curve_of_dist_lt_aux (X := X) (lt_add_of_pos_right da hδ)
    have hint_f : IntervalIntegrable (fun t ↦ ℓ (γ₀ t)) MeasureTheory.volume 0 (da + δ) :=
      (hℓ_cont.comp_continuousOn hLip.continuousOn).intervalIntegrable_of_Icc hr_pos.le
    have hint_le : (∫ t in (0 : ℝ)..(da + δ), ℓ (γ₀ t)) ≤ (ℓ (seq a) + η) * (da + δ) :=
      (integral_mono_on hr_pos.le hint_f intervalIntegrable_const fun t ht ↦ by
        have hd := hLip.dist_le_mul 0 ⟨le_rfl, hr_pos.le⟩ t ht
        rw [h0, NNReal.coe_one, one_mul, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg ht.1] at hd
        exact hmod a (Nat.lt_succ_self a) (γ₀ t) (hd.trans ht.2)).trans_eq
        (by rw [integral_const, sub_zero, smul_eq_mul, mul_comm])
    have hstep := localEikonalValue_le_integral_add hℓ_cont hℓ hzero hr_pos.le hLip h0 h1
    rw [Finset.sum_range_succ]; linarith

/-- On any length space, if `ℓ : X → ℝ` is nonnegative and uniformly continuous with
`{z | ℓ z = 0}` nonempty and `Metric.hausdorffEDist {z | ℓ z = 0} {z | ℓ z ≤ α} → 0` along
`𝓝[>] 0`, then `semiglobalApprox R ℓ x → localEikonalValue ℓ x` pointwise along `𝓝[>] 0`. -/
theorem tendsto_semiglobalApprox_nhdsGT_zero_of_hausdorffEDist [TauCeti.IsLengthSpace X]
    {ℓ : X → ℝ} (hℓ_uc : UniformContinuous ℓ) (hℓ : ∀ x, 0 ≤ ℓ x) (hzero : ∃ z, ℓ z = 0)
    (hhaus : Tendsto (fun α : ℝ ↦ Metric.hausdorffEDist {z | ℓ z = 0} {z | ℓ z ≤ α})
      (𝓝[>] 0) (𝓝 0)) (x : X) :
    Tendsto (fun R : ℝ ↦ semiglobalApprox R ℓ x) (𝓝[>] 0) (𝓝 (localEikonalValue ℓ x)) := by
  classical
  have : Nonempty X := ⟨hzero.choose⟩
  have : PathConnectedSpace X := TauCeti.IsLengthSpace.pathConnectedSpace
  have hℓ_cont : Continuous ℓ := hℓ_uc.continuous
  obtain ⟨hlim, hle_V⟩ := tendsto_semiglobalApprox_nhdsGT_zero_le hℓ_cont hℓ hzero x
  suffices hV_le : localEikonalValue ℓ x ≤ ⨆ R : {R : ℝ // 0 < R}, semiglobalApprox R.1 ℓ x by
    exact (le_antisymm hle_V hV_le) ▸ hlim
  set V := localEikonalValue ℓ
  set Z : Set X := {z | ℓ z = 0}
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨r₁, hr₁_pos, huc₁⟩ := Metric.uniformContinuous_iff.1 hℓ_uc 1 one_pos
  let ρ : ℝ := min (ε / 4) (r₁ / 2)
  have hρ_pos : 0 < ρ := lt_min (by positivity) (half_pos hr₁_pos)
  let Ω : Set X := {w | ∃ z ∈ Z, dist w z < ρ}
  have hV_Ω {w : X} (hw : w ∈ Ω) : V w ≤ ε / 4 := by
    obtain ⟨z, hz, hwz⟩ := hw
    have hz0 : ℓ z = 0 := hz
    obtain ⟨γ₀, hr_pos, hLip, h0, h1⟩ := exists_unitSpeed_curve_of_dist_lt_aux (X := X) hwz
    have hadm : AdmissibleLipCurve ℓ w (ρ, γ₀) :=
      admissibleLipCurve_iff.2 ⟨hr_pos.le, hLip, h0, by dsimp; rw [h1]; exact hz0⟩
    have hint : IntervalIntegrable (fun t ↦ ℓ (γ₀ t)) MeasureTheory.volume 0 ρ :=
      (hℓ_cont.comp_continuousOn hLip.continuousOn).intervalIntegrable_of_Icc hr_pos.le
    have hle_int : (∫ t in (0 : ℝ)..ρ, ℓ (γ₀ t)) ≤ (1 : ℝ) * ρ :=
      (integral_mono_on hr_pos.le hint intervalIntegrable_const fun t ht ↦ by
        have hd := hLip.dist_le_mul t ht ρ ⟨hr_pos.le, le_rfl⟩
        rw [h1, NNReal.coe_one, one_mul, Real.dist_eq, abs_of_nonpos (sub_nonpos.2 ht.2),
          neg_sub] at hd
        have hlt_r₁ : dist (γ₀ t) z < r₁ :=
          (hd.trans (sub_le_self ρ ht.1)).trans_lt
            ((min_le_right _ _).trans_lt (half_lt_self hr₁_pos))
        have hdiff := abs_lt.1 (by simpa [Real.dist_eq, hz0] using huc₁ hlt_r₁)
        exact le_of_lt hdiff.2).trans_eq
        (by rw [integral_const, sub_zero, smul_eq_mul, mul_comm])
    have hρ_ε : ρ ≤ ε / 4 := min_le_left _ _
    linarith [localEikonalValue_le_integral hℓ hadm]
  have : Nonempty {R : ℝ // 0 < R} := ⟨⟨1, one_pos⟩⟩
  have hbdd : BddAbove (range fun R : {R : ℝ // 0 < R} ↦ semiglobalApprox R.1 ℓ x) :=
    ⟨V x, by rintro _ ⟨R, rfl⟩; exact semiglobalApprox_le_localEikonalValue R.2 hℓ_cont hℓ hzero x⟩
  by_cases hxΩ : x ∈ Ω
  · have h0 : 0 ≤ semiglobalApprox 1 ℓ x := semiglobalApprox_nonneg one_pos hℓ hzero x
    have hle_sup : semiglobalApprox 1 ℓ x ≤ ⨆ R : {R : ℝ // 0 < R}, semiglobalApprox R.1 ℓ x :=
      le_ciSup hbdd ⟨1, one_pos⟩
    linarith [hV_Ω hxΩ]
  · obtain ⟨α, hhaus_lt, hα_pos⟩ := (hhaus.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hρ_pos))
      |>.and self_mem_nhdsWithin).exists
    have hnotΩ_ge {w : X} (hw : w ∉ Ω) : α < ℓ w := by
      by_contra! hle
      obtain ⟨z, hzZ, hwz⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt hle
        (Metric.hausdorffEDist_comm.trans_lt hhaus_lt)
      rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hρ_pos] at hwz
      exact hw ⟨z, hzZ, hwz⟩
    let η : ℝ := (ε / 4) * α / (V x + 1)
    have hVx0 : 0 ≤ V x := localEikonalValue_nonneg hℓ hzero x
    have hη_pos : 0 < η := div_pos (mul_pos (by positivity) hα_pos) (by positivity)
    obtain ⟨R₀, hR₀_pos, huc⟩ := Metric.uniformContinuous_iff.1 hℓ_uc η hη_pos
    let R : ℝ := R₀ / 2
    have hR_pos : 0 < R := half_pos hR₀_pos
    let δ₀ : ℝ := min (ε / 4) 1
    have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) one_pos
    obtain ⟨_, ⟨p, hp, rfl⟩, hp_lt⟩ := (csInf_lt_iff (bddBelow_image_rStepChain R hℓ x)
        ((rStepChain_nonempty hR_pos hzero x).image _)).1
        (lt_add_of_pos_right (semiglobalApprox R ℓ x) hδ₀_pos)
    have hex_Ω : ∃ m, p.2 m ∈ Ω := ⟨p.1, p.2 p.1, hp.2.1, by simpa using hρ_pos⟩
    let a := Nat.find hex_Ω
    have ha_le_k : a ≤ p.1 := Nat.find_min' hex_Ω ⟨p.2 p.1, hp.2.1, by simpa using hρ_pos⟩
    have ha_in : p.2 a ∈ Ω := Nat.find_spec hex_Ω
    have hprefix_sum_le : (∑ i ∈ Finset.range a, ℓ (p.2 i) * dist (p.2 i) (p.2 (i + 1))) ≤
        ∑ i ∈ Finset.range p.1, ℓ (p.2 i) * dist (p.2 i) (p.2 (i + 1)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ha_le_k)
        fun i _ _ ↦ mul_nonneg (hℓ (p.2 i)) dist_nonneg
    have hvR_le_V := semiglobalApprox_le_localEikonalValue hR_pos hℓ_cont hℓ hzero x
    have hlen_bound : (∑ i ∈ Finset.range a, dist (p.2 i) (p.2 (i + 1))) ≤ (V x + 1) / α := by
      rw [le_div_iff₀ hα_pos, mul_comm, Finset.mul_sum]
      have h1 : (∑ i ∈ Finset.range a, α * dist (p.2 i) (p.2 (i + 1))) ≤
          ∑ i ∈ Finset.range a, ℓ (p.2 i) * dist (p.2 i) (p.2 (i + 1)) :=
        Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right
          (hnotΩ_ge (Nat.find_min hex_Ω (Finset.mem_range.1 hi))).le dist_nonneg
      have hδ1 : δ₀ ≤ 1 := min_le_right _ _
      dsimp at hp_lt; linarith
    let Sℓ : ℝ := ∑ i ∈ Finset.range a, (ℓ (p.2 i) + η)
    have hSℓ_nn : 0 ≤ Sℓ := Finset.sum_nonneg fun i _ ↦ add_nonneg (hℓ _) hη_pos.le
    let δ : ℝ := min (R₀ / 2) ((ε / 4) / (Sℓ + 1))
    have hδ_pos : 0 < δ :=
      lt_min (half_pos hR₀_pos) (div_pos (by positivity) (by positivity))
    have hV_chain :=
      localEikonalValue_le_chain_prefix_length hℓ_cont hℓ hzero p.2 hη_pos.le hδ_pos a
        fun i hi w hw ↦ by
        have hd_lt : dist (p.2 i) w < R₀ := by
          have hstep : dist (p.2 i) (p.2 (i + 1)) < R₀ / 2 := hp.2.2 i (hi.trans_le ha_le_k)
          have hδ_le : δ ≤ R₀ / 2 := min_le_left _ _
          linarith
        have hlt_η := (abs_lt.1 (by simpa [Real.dist_eq] using huc hd_lt)).1
        linarith
    have hsplit : (∑ i ∈ Finset.range a, (ℓ (p.2 i) + η) * (dist (p.2 i) (p.2 (i + 1)) + δ)) =
        (∑ i ∈ Finset.range a, ℓ (p.2 i) * dist (p.2 i) (p.2 (i + 1))) +
          η * (∑ i ∈ Finset.range a, dist (p.2 i) (p.2 (i + 1))) + Sℓ * δ := by
      calc (∑ i ∈ Finset.range a, (ℓ (p.2 i) + η) * (dist (p.2 i) (p.2 (i + 1)) + δ))
          = ∑ i ∈ Finset.range a,
              ((ℓ (p.2 i) * dist (p.2 i) (p.2 (i + 1)) + η * dist (p.2 i) (p.2 (i + 1))) +
                (ℓ (p.2 i) + η) * δ) := Finset.sum_congr rfl fun i _ ↦ by ring
        _ = (∑ i ∈ Finset.range a, ℓ (p.2 i) * dist (p.2 i) (p.2 (i + 1))) +
              η * (∑ i ∈ Finset.range a, dist (p.2 i) (p.2 (i + 1))) + Sℓ * δ := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Sℓ]
    have hη_sum : η * (∑ i ∈ Finset.range a, dist (p.2 i) (p.2 (i + 1))) ≤ ε / 4 :=
      (mul_le_mul_of_nonneg_left hlen_bound hη_pos.le).trans_eq
        (by dsimp [η]; field_simp [hα_pos.ne', (show (0 : ℝ) < V x + 1 by positivity).ne'])
    have hSℓδ : Sℓ * δ ≤ ε / 4 := by
      have hδ_le : δ ≤ (ε / 4) / (Sℓ + 1) := min_le_right _ _
      calc Sℓ * δ ≤ Sℓ * ((ε / 4) / (Sℓ + 1)) := mul_le_mul_of_nonneg_left hδ_le hSℓ_nn
        _ ≤ (Sℓ + 1) * ((ε / 4) / (Sℓ + 1)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = ε / 4 := mul_div_cancel₀ _ (by positivity)
    have hδ₀_ε : δ₀ ≤ ε / 4 := min_le_left _ _
    have hle_sup : semiglobalApprox R ℓ x ≤ ⨆ r : {r : ℝ // 0 < r}, semiglobalApprox r.1 ℓ x :=
      le_ciSup hbdd ⟨R, hR_pos⟩
    rw [hp.1, hsplit] at hV_chain
    dsimp at hp_lt; linarith [hV_Ω ha_in]
end Asymptotics

end Papers.arxiv_2410_00530
