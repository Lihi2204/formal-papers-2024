module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ignacio del Amo, George Datseris, Mark
   Holland, "Limitations of the Generalized Pareto Distribution-based estimators for the local
   dimension", arXiv:2411.14297 (v1), https://arxiv.org/abs/2411.14297v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_14297.Basic
public import PaperLib.MeasureTheory.Constructions.BinaryExpansion
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.MeasureTheory.Constructions.Basic
import TauCeti.MeasureTheory.Covering.DensityTheorem

/-!
# Fat Cantor Set via Non-Autonomous Tent Maps and Regular Variation

Formalizes Section 3.2 (`Fat Cantor set`) of Ignacio del Amo, George Datseris, and Mark Holland,
*"Limitations of the Generalized Pareto Distribution-based estimators for the local dimension"*
(`arXiv:2411.14297v1`).

## Main declarations
- `fatCantorSlope`, `fatCantorTent`, `fatCantorEscapeInterval`: stage-$n$ slope
  $2(1 + 2^{-n-1})$, non-autonomous tent map $f_C^{(n)}$, and escape interval $I_n$ on which
  $f_C^{(n)}(x) > 1$, with $\mathrm{Leb}(I_n) = (2^{n+1} + 1)^{-1}$.
- `fatCantorOrbit`, `fatCantorIterPreimage`, `fatCantorPreSet`, `fatCantorSet`: finite-time
  non-escaping pre-sets and the surviving fat Cantor set $A_C$, together with the iterated
  preimage characterization
  $A_C = ([0, 1] \setminus I_1) \setminus \bigcup_{n=2}^\infty (f_C^{(1)})^{-1} \circ \dots
  \circ (f_C^{(n-1)})^{-1}(I_n)$.
- `fatCantorCylLen`, `fatCantorCylLeft`, `fatCantorCylinder`, `fatCantorCode`,
  `fatCantorHomeomorphNatToBool`: stage-$n$ cylinder decomposition of `fatCantorPreSet n`,
  compactness, empty interior, symbolic coding, and homeomorphism $A_C \simeq_t (\mathbb{N} \to
  \mathrm{Bool})$.
- `volume_real_fatCantorSet_eq`, `eleven_div_twenty_lt_volume_real_fatCantorSet`: exact
  Lebesgue measure series for $A_C$ and strict lower bound $\mathrm{Leb}(A_C) > 4/5 - 1/4 = 11/20$.
- `fatCantorBernoulliMeasure`, `fatCantorBernoulliMeasure_eq_inv_volume_smul_restrict`: pushforward
  $(1/2, 1/2)$ Bernoulli measure on $A_C$, proved equal to $\mathrm{Leb}(A_C)^{-1} \,
  \mathrm{Leb}|_{A_C}$.
- `ae_tendsto_volume_real_fatCantorSet_inter_ball_div`,
  `ae_isRegularlyVaryingMeasureAt_fatCantorBernoulliMeasure`,
  `ae_hasLocalDimensionAt_fatCantorBernoulliMeasure`: Lebesgue density convergence, regular
  variation with index $1$, and local dimension $1$ almost everywhere.

## Source correspondence
- `MAIN.tex` Section 3.2 (`Fat Cantor set`, lines 283–321), including the unlabelled display
  equations for $f_C^{(n)}$, $A_C$, and $\mathrm{Leb}(A_C)$ (lines 287–306), and the regularity
  properties of the $(1/2, 1/2)$ Bernoulli measure (lines 310–320, referencing Eq. `(10)`).

## Formalization Notes
- `MAIN.tex` line 285 describes $A_C$ as a "nowhere dense set of isolated points"; because $A_C$
  is homeomorphic to `ℕ → Bool`, it is a perfect set with no isolated points (see
  `erratum_fatCantor_no_isolated_points` in `Errata.lean` and `README.md#formalization-notes`).
-/

namespace Papers.arxiv_2411_14297

open Filter Function MeasureTheory Metric PiNat Set Topology
open scoped ENNReal Topology

public section

/-! ### Non-autonomous tent maps, escape intervals, and surviving fat Cantor set -/

section TentDynamics

/-- Stage-`n` slope $2(1 + 2^{-n-1})$ of the non-autonomous tent map $f_C^{(n)}$ (for 1-based
stage index $n \ge 1$). -/
@[expose]
noncomputable def fatCantorSlope (n : ℕ) : ℝ :=
  2 * (1 + (2 : ℝ) ^ (-(n + 1 : ℤ)))

/-- Definitional unfolding of `fatCantorSlope`. -/
lemma fatCantorSlope_def (n : ℕ) :
    fatCantorSlope n = 2 * (1 + (2 : ℝ) ^ (-(n + 1 : ℤ))) :=
  rfl

/-- `fatCantorSlope n` strictly exceeds `2`. -/
lemma two_lt_fatCantorSlope (n : ℕ) : 2 < fatCantorSlope n := by
  rw [fatCantorSlope_def]
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (-(n + 1 : ℤ)) := by positivity
  linarith

/-- `fatCantorSlope n` is strictly positive. -/
lemma fatCantorSlope_pos (n : ℕ) : 0 < fatCantorSlope n :=
  lt_trans zero_lt_two (two_lt_fatCantorSlope n)

/-- The contraction factor `(fatCantorSlope n)⁻¹` is strictly positive. -/
lemma inv_fatCantorSlope_pos (n : ℕ) : 0 < (fatCantorSlope n)⁻¹ :=
  inv_pos.mpr (fatCantorSlope_pos n)

/-- The contraction factor `(fatCantorSlope n)⁻¹` is strictly less than `1 / 2`. -/
lemma inv_fatCantorSlope_lt_half (n : ℕ) : (fatCantorSlope n)⁻¹ < 1 / 2 := by
  rw [one_div]
  exact inv_strictAnti₀ zero_lt_two (two_lt_fatCantorSlope n)

/-- Stage-`n` non-autonomous tent map $f_C^{(n)}$ on $\mathbb{R}$:
$f_C^{(n)}(x) = 2(1 + 2^{-n-1})x$ for $x \le 1/2$ and $2(1 + 2^{-n-1})(-x + 1)$ for $1/2 < x$. -/
@[expose]
noncomputable def fatCantorTent (n : ℕ) (x : ℝ) : ℝ :=
  if x ≤ 1 / 2 then fatCantorSlope n * x else fatCantorSlope n * (-x + 1)

/-- Definitional unfolding of `fatCantorTent`. -/
lemma fatCantorTent_def (n : ℕ) (x : ℝ) :
    fatCantorTent n x =
      if x ≤ 1 / 2 then fatCantorSlope n * x else fatCantorSlope n * (-x + 1) :=
  rfl

/-- Left branch of `fatCantorTent` for `x ≤ 1 / 2`. -/
lemma fatCantorTent_of_le_half {n : ℕ} {x : ℝ} (hx : x ≤ 1 / 2) :
    fatCantorTent n x = fatCantorSlope n * x :=
  ite_eq_left_iff.mpr fun h ↦ (h hx).elim

/-- Right branch of `fatCantorTent` for `1 / 2 < x`. -/
lemma fatCantorTent_of_half_lt {n : ℕ} {x : ℝ} (hx : 1 / 2 < x) :
    fatCantorTent n x = fatCantorSlope n * (-x + 1) :=
  ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hx h).elim

/-- `fatCantorTent n` maps `[0, 1]` into `[0, ∞)`. -/
lemma fatCantorTent_nonneg_of_mem_Icc {n : ℕ} {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 ≤ fatCantorTent n x := by
  have hsl := (fatCantorSlope_pos n).le
  by_cases h : x ≤ 1 / 2
  · rw [fatCantorTent_of_le_half h]
    exact mul_nonneg hsl hx.1
  · rw [fatCantorTent_of_half_lt (not_le.mp h)]
    exact mul_nonneg hsl (by linarith [hx.2])

/-- Stage-`n` open middle escape interval
$I_n = ((2(1 + 2^{-n-1}))^{-1}, 1 - (2(1 + 2^{-n-1}))^{-1})$. -/
@[expose]
noncomputable def fatCantorEscapeInterval (n : ℕ) : Set ℝ :=
  Ioo (fatCantorSlope n)⁻¹ (1 - (fatCantorSlope n)⁻¹)

/-- Definitional unfolding of `fatCantorEscapeInterval`. -/
lemma fatCantorEscapeInterval_def (n : ℕ) :
    fatCantorEscapeInterval n = Ioo (fatCantorSlope n)⁻¹ (1 - (fatCantorSlope n)⁻¹) :=
  rfl

/-- `fatCantorTent n x > 1` holds if and only if `x ∈ fatCantorEscapeInterval n`. -/
theorem fatCantorTent_gt_one_iff (n : ℕ) (x : ℝ) :
    1 < fatCantorTent n x ↔ x ∈ fatCantorEscapeInterval n := by
  have hsl : 0 < fatCantorSlope n := fatCantorSlope_pos n
  have hinv : (fatCantorSlope n)⁻¹ < 1 / 2 := inv_fatCantorSlope_lt_half n
  rw [fatCantorEscapeInterval_def, mem_Ioo]
  by_cases hx : x ≤ 1 / 2
  · rw [fatCantorTent_of_le_half hx, mul_comm]
    constructor
    · intro hlt
      exact ⟨(inv_lt_iff_one_lt_mul₀ hsl).mpr hlt, by linarith⟩
    · intro ⟨hlo, _⟩
      exact (inv_lt_iff_one_lt_mul₀ hsl).mp hlo
  · have hx' : 1 / 2 < x := not_le.mp hx
    rw [fatCantorTent_of_half_lt hx', mul_comm]
    constructor
    · intro hlt
      have h1 : (fatCantorSlope n)⁻¹ < -x + 1 := (inv_lt_iff_one_lt_mul₀ hsl).mpr hlt
      exact ⟨by linarith, by linarith⟩
    · intro ⟨_, hhi⟩
      have h1 : (fatCantorSlope n)⁻¹ < -x + 1 := by linarith
      exact (inv_lt_iff_one_lt_mul₀ hsl).mp h1

/-- Every escape interval `fatCantorEscapeInterval n` lies inside `(0, 1)`. -/
lemma fatCantorEscapeInterval_subset_Ioo (n : ℕ) :
    fatCantorEscapeInterval n ⊆ Ioo (0 : ℝ) 1 := by
  intro x hx
  rw [fatCantorEscapeInterval_def, mem_Ioo] at hx
  have hpos := inv_fatCantorSlope_pos n
  exact ⟨hpos.trans hx.1, hx.2.trans (by linarith)⟩

/-- Exact Lebesgue measure of the stage-`n` escape interval:
$\mathrm{Leb}(I_n) = (2^{n+1} + 1)^{-1}$. -/
theorem volume_real_fatCantorEscapeInterval (n : ℕ) :
    volume.real (fatCantorEscapeInterval n) = ((2 : ℝ) ^ (n + 1) + 1)⁻¹ := by
  have hinv := inv_fatCantorSlope_lt_half n
  have hle : (fatCantorSlope n)⁻¹ ≤ 1 - (fatCantorSlope n)⁻¹ := by linarith
  rw [fatCantorEscapeInterval_def, Real.volume_real_Ioo_of_le hle, fatCantorSlope_def]
  have hz : (2 : ℝ) ^ (-(n + 1 : ℤ)) = ((2 : ℝ) ^ (n + 1))⁻¹ := by
    have he : (-(n + 1 : ℤ)) = -((n + 1 : ℕ) : ℤ) := by push_cast; rfl
    rw [he, zpow_neg, zpow_natCast]
  rw [hz]
  have h2pow : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
  field_simp
  ring

/-- At `n = 1`, `volume.real (fatCantorEscapeInterval 1) = 1 / 5`. -/
lemma volume_real_fatCantorEscapeInterval_one :
    volume.real (fatCantorEscapeInterval 1) = 1 / 5 := by
  rw [volume_real_fatCantorEscapeInterval 1]
  norm_num

/-- Non-autonomous orbit $x_0 = x$, $x_{k+1} = f_C^{(k+1)}(x_k)$. -/
@[expose]
noncomputable def fatCantorOrbit (x : ℝ) : ℕ → ℝ
  | 0 => x
  | k + 1 => fatCantorTent (k + 1) (fatCantorOrbit x k)

@[simp]
lemma fatCantorOrbit_zero (x : ℝ) : fatCantorOrbit x 0 = x :=
  rfl

@[simp]
lemma fatCantorOrbit_succ (x : ℝ) (k : ℕ) :
    fatCantorOrbit x (k + 1) = fatCantorTent (k + 1) (fatCantorOrbit x k) :=
  rfl

/-- Iterated preimage $(f_C^{(1)})^{-1} \circ \dots \circ (f_C^{(n)})^{-1}(S)$ along the first
`n` tent maps. -/
noncomputable def fatCantorIterPreimage : ℕ → Set ℝ → Set ℝ
  | 0, S => S
  | n + 1, S => fatCantorIterPreimage n ((fatCantorTent (n + 1)) ⁻¹' S)

/-- Membership in `fatCantorIterPreimage n S` coincides with `fatCantorOrbit x n ∈ S`. -/
lemma mem_fatCantorIterPreimage_iff (n : ℕ) (S : Set ℝ) (x : ℝ) :
    x ∈ fatCantorIterPreimage n S ↔ fatCantorOrbit x n ∈ S := by
  induction n generalizing S with
  | zero => rfl
  | succ n ih => simp [fatCantorIterPreimage, ih]

/-- Stage-`n` surviving pre-set of points in `[0, 1]` whose orbits stay in `[0, 1]` for the
first `n` steps. -/
def fatCantorPreSet (n : ℕ) : Set ℝ :=
  {x ∈ Icc (0 : ℝ) 1 | ∀ k < n, fatCantorOrbit x (k + 1) ∈ Icc (0 : ℝ) 1}

/-- The surviving fat Cantor set $A_C = \bigcap_{n \in \mathbb{N}} \mathrm{fatCantorPreSet}(n)$. -/
def fatCantorSet : Set ℝ :=
  ⋂ n : ℕ, fatCantorPreSet n

@[simp]
lemma fatCantorPreSet_zero : fatCantorPreSet 0 = Icc (0 : ℝ) 1 := by
  ext x
  simp [fatCantorPreSet]

lemma fatCantorPreSet_antitone : Antitone fatCantorPreSet := by
  intro m n hmn x hx
  exact ⟨hx.1, fun k hk ↦ hx.2 k (lt_of_lt_of_le hk hmn)⟩

lemma fatCantorPreSet_subset_Icc (n : ℕ) : fatCantorPreSet n ⊆ Icc (0 : ℝ) 1 :=
  fun _ hx ↦ hx.1

lemma fatCantorSet_subset_Icc : fatCantorSet ⊆ Icc (0 : ℝ) 1 :=
  (iInter_subset _ 0).trans (fatCantorPreSet_subset_Icc 0)

lemma fatCantorOrbit_mem_Icc_of_mem_preSet {n : ℕ} {x : ℝ} (hx : x ∈ fatCantorPreSet n) :
    ∀ k ≤ n, fatCantorOrbit x k ∈ Icc (0 : ℝ) 1 := by
  intro k hk
  cases k with
  | zero => exact hx.1
  | succ j => exact hx.2 j hk

lemma fatCantorPreSet_succ (n : ℕ) :
    fatCantorPreSet (n + 1) =
      fatCantorPreSet n ∩ {x | fatCantorOrbit x n ∉ fatCantorEscapeInterval (n + 1)} := by
  ext x
  refine ⟨fun ⟨hx0, hfor⟩ ↦ ⟨⟨hx0, fun k hk ↦ hfor k (Nat.lt_succ_of_lt hk)⟩, ?_⟩, ?_⟩
  · have hmem := hfor n (Nat.lt_succ_self n)
    rw [mem_ofPred_eq, ← fatCantorTent_gt_one_iff]
    exact not_lt.mpr hmem.2
  · rintro ⟨⟨hx0, hfor⟩, hnot⟩
    have hprev := fatCantorOrbit_mem_Icc_of_mem_preSet ⟨hx0, hfor⟩ n le_rfl
    refine ⟨hx0, fun k hk ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact hfor k hlt
    · rw [mem_ofPred_eq, ← fatCantorTent_gt_one_iff, not_lt] at hnot
      exact ⟨fatCantorTent_nonneg_of_mem_Icc hprev, hnot⟩

/-- Iterated preimage characterization of `fatCantorSet`:
$A_C = ([0, 1] \setminus I_1) \setminus \bigcup_{n=2}^\infty (f_C^{(1)})^{-1} \circ \dots
\circ (f_C^{(n-1)})^{-1}(I_n)$. -/
theorem fatCantorSet_eq_diff_iUnion :
    fatCantorSet =
      (Icc (0 : ℝ) 1 \ fatCantorEscapeInterval 1) \
        ⋃ n : ℕ, fatCantorIterPreimage (n + 1) (fatCantorEscapeInterval (n + 2)) := by
  ext x
  simp only [fatCantorSet, mem_iInter, Set.mem_sdiff, mem_iUnion, mem_fatCantorIterPreimage_iff,
    not_exists]
  constructor
  · intro hx
    have h0 := hx 0
    rw [fatCantorPreSet_zero] at h0
    have h1 := hx 1
    simp only [fatCantorPreSet_succ, mem_inter_iff, mem_ofPred_eq, fatCantorOrbit_zero,
      zero_add] at h1
    refine ⟨⟨h0, h1.2⟩, fun n ↦ ?_⟩
    have hn := hx (n + 2)
    simp only [fatCantorPreSet_succ, mem_inter_iff, mem_ofPred_eq] at hn
    exact hn.2
  · rintro ⟨⟨hx0, hn1⟩, hall⟩ n
    induction n with
    | zero => simpa [fatCantorPreSet_zero] using hx0
    | succ k ih =>
      simp only [fatCantorPreSet_succ, mem_inter_iff, mem_ofPred_eq]
      refine ⟨ih, ?_⟩
      cases k with
      | zero => simpa [fatCantorOrbit_zero] using hn1
      | succ j => exact hall j

end TentDynamics

/-! ### Stage-n cylinder decomposition, symbolic coding, and topology -/

section CylindersAndTopology

/-- Length $L_n = \prod_{i=0}^{n-1} (2(1 + 2^{-(i+2)}))^{-1}$ of each stage-$n$ cylinder. -/
@[expose]
noncomputable def fatCantorCylLen (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range n, (fatCantorSlope (i + 1))⁻¹

@[simp]
lemma fatCantorCylLen_zero : fatCantorCylLen 0 = 1 := by
  simp [fatCantorCylLen]

@[simp]
lemma fatCantorCylLen_succ (n : ℕ) :
    fatCantorCylLen (n + 1) = fatCantorCylLen n * (fatCantorSlope (n + 1))⁻¹ :=
  Finset.prod_range_succ _ n

lemma fatCantorCylLen_eq_prod (n : ℕ) :
    fatCantorCylLen n = ∏ i ∈ Finset.range n, (2 * (1 + (2 : ℝ) ^ (-(i + 2 : ℤ))))⁻¹ := by
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [fatCantorSlope_def]
  have he : (-(↑(i + 1) + 1 : ℤ)) = (-(i + 2 : ℤ)) := by push_cast; ring
  rw [he]

lemma fatCantorCylLen_pos (n : ℕ) : 0 < fatCantorCylLen n :=
  Finset.prod_pos fun i _ ↦ inv_fatCantorSlope_pos (i + 1)

lemma fatCantorCylLen_le_inv_two_pow (n : ℕ) : fatCantorCylLen n ≤ (2⁻¹ : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [fatCantorCylLen_succ, pow_succ]
    have hlt := inv_fatCantorSlope_lt_half (n + 1)
    rw [one_div] at hlt
    exact mul_le_mul ih hlt.le (inv_fatCantorSlope_pos _).le (by positivity)

lemma two_mul_fatCantorCylLen_succ_lt (n : ℕ) :
    2 * fatCantorCylLen (n + 1) < fatCantorCylLen n := by
  rw [fatCantorCylLen_succ]
  have hlt := inv_fatCantorSlope_lt_half (n + 1)
  have hpos := fatCantorCylLen_pos n
  calc
    2 * (fatCantorCylLen n * (fatCantorSlope (n + 1))⁻¹)
        = fatCantorCylLen n * (2 * (fatCantorSlope (n + 1))⁻¹) := by ring
    _ < fatCantorCylLen n * 1 := by gcongr; linarith
    _ = fatCantorCylLen n := mul_one _

lemma fatCantorCylLen_succ_lt (n : ℕ) : fatCantorCylLen (n + 1) < fatCantorCylLen n := by
  have h := two_mul_fatCantorCylLen_succ_lt n
  linarith [fatCantorCylLen_pos (n + 1)]

lemma tendsto_fatCantorCylLen : Tendsto fatCantorCylLen atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    (fun n ↦ (fatCantorCylLen_pos n).le) fatCantorCylLen_le_inv_two_pow

/-- Left endpoint of the stage-`w.length` cylinder indexed by a binary word `w : List Bool`. -/
@[expose]
noncomputable def fatCantorCylLeft (w : List Bool) : ℝ :=
  ∑ i : Fin w.length, if w[i.1]'i.2 then fatCantorCylLen i.1 - fatCantorCylLen (i.1 + 1) else 0

@[simp]
lemma fatCantorCylLeft_nil : fatCantorCylLeft [] = 0 := by
  simp [fatCantorCylLeft]

@[simp]
lemma fatCantorCylLeft_append_singleton (w : List Bool) (b : Bool) :
    fatCantorCylLeft (w ++ [b]) =
      fatCantorCylLeft w +
        if b then fatCantorCylLen w.length - fatCantorCylLen (w.length + 1) else 0 := by
  have hlen : (w ++ [b]).length = w.length + 1 := by simp
  have heq : fatCantorCylLeft (w ++ [b]) =
      ∑ i : Fin (w.length + 1),
        if (w ++ [b])[i.1]'(Nat.lt_of_lt_of_eq i.2 hlen.symm) then
          fatCantorCylLen i.1 - fatCantorCylLen (i.1 + 1)
        else 0 :=
    Finset.sum_equiv (finCongr hlen) (by simp) fun _ _ ↦ rfl
  rw [heq, Fin.sum_univ_castSucc, fatCantorCylLeft]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [List.getElem_append_left i.2]
  · simp [List.getElem_append_right]

lemma fatCantorCylLeft_nonneg (w : List Bool) : 0 ≤ fatCantorCylLeft w := by
  refine Finset.sum_nonneg fun i _ ↦ ?_
  split_ifs
  · exact sub_nonneg.mpr (fatCantorCylLen_succ_lt i.1).le
  · exact le_rfl

lemma fatCantorCylLeft_add_len_le_one (w : List Bool) :
    fatCantorCylLeft w + fatCantorCylLen w.length ≤ 1 := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w b ih =>
    rw [fatCantorCylLeft_append_singleton, List.length_append, List.length_singleton]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      linarith [fatCantorCylLen_succ_lt w.length]
    · simp only [↓reduceIte]
      linarith

/-- Closed interval `[a_w, a_w + L_{|w|}]` forming the cylinder indexed by `w : List Bool`. -/
@[expose]
noncomputable def fatCantorCylinder (w : List Bool) : Set ℝ :=
  Icc (fatCantorCylLeft w) (fatCantorCylLeft w + fatCantorCylLen w.length)

lemma fatCantorCylinder_def (w : List Bool) :
    fatCantorCylinder w =
      Icc (fatCantorCylLeft w) (fatCantorCylLeft w + fatCantorCylLen w.length) :=
  rfl

@[simp]
lemma fatCantorCylinder_nil : fatCantorCylinder [] = Icc (0 : ℝ) 1 := by
  simp [fatCantorCylinder]

lemma fatCantorCylinder_append_false (w : List Bool) :
    fatCantorCylinder (w ++ [false]) =
      Icc (fatCantorCylLeft w) (fatCantorCylLeft w + fatCantorCylLen (w.length + 1)) := by
  simp [fatCantorCylinder]

lemma fatCantorCylinder_append_true (w : List Bool) :
    fatCantorCylinder (w ++ [true]) =
      Icc (fatCantorCylLeft w + fatCantorCylLen w.length - fatCantorCylLen (w.length + 1))
        (fatCantorCylLeft w + fatCantorCylLen w.length) := by
  rw [fatCantorCylinder_def, fatCantorCylLeft_append_singleton, List.length_append,
    List.length_singleton]
  simp only [↓reduceIte]
  congr 1 <;> ring

lemma fatCantorCylinder_append_subset (w : List Bool) (b : Bool) :
    fatCantorCylinder (w ++ [b]) ⊆ fatCantorCylinder w := by
  have hle := (fatCantorCylLen_succ_lt w.length).le
  cases b
  · rw [fatCantorCylinder_append_false, fatCantorCylinder_def]
    exact Icc_subset_Icc le_rfl (by linarith)
  · rw [fatCantorCylinder_append_true, fatCantorCylinder_def]
    exact Icc_subset_Icc (by linarith) le_rfl

private lemma fatCantorCylinder_subset_of_prefix {v w : List Bool} (h : v <+: w) :
    fatCantorCylinder w ⊆ fatCantorCylinder v := by
  obtain ⟨u, rfl⟩ := h
  induction u using List.reverseRecOn with
  | nil => simp
  | append_singleton u b ih =>
    rw [← List.append_assoc]
    exact (fatCantorCylinder_append_subset (v ++ u) b).trans ih

lemma fatCantorCylinder_subset_Icc (w : List Bool) : fatCantorCylinder w ⊆ Icc (0 : ℝ) 1 :=
  (fatCantorCylinder_subset_of_prefix (List.nil_prefix)).trans (by simp)

lemma fatCantorCylinder_nonempty (w : List Bool) : (fatCantorCylinder w).Nonempty :=
  ⟨fatCantorCylLeft w, left_mem_Icc.mpr (by linarith [fatCantorCylLen_pos w.length])⟩

lemma isClosed_fatCantorCylinder (w : List Bool) : IsClosed (fatCantorCylinder w) :=
  isClosed_Icc

lemma measurableSet_fatCantorCylinder (w : List Bool) : MeasurableSet (fatCantorCylinder w) :=
  measurableSet_Icc

lemma volume_fatCantorCylinder (w : List Bool) :
    volume (fatCantorCylinder w) = ENNReal.ofReal (fatCantorCylLen w.length) := by
  rw [fatCantorCylinder_def, Real.volume_Icc, add_sub_cancel_left]

lemma disjoint_fatCantorCylinder_append_false_true (u : List Bool) :
    Disjoint (fatCantorCylinder (u ++ [false])) (fatCantorCylinder (u ++ [true])) := by
  rw [fatCantorCylinder_append_false, fatCantorCylinder_append_true, disjoint_left]
  intro x hx0 hx1
  have hlt := two_mul_fatCantorCylLen_succ_lt u.length
  linarith [hx0.2, hx1.1]

/-- Two cylinders are disjoint if and only if neither word is a prefix of the other. -/
theorem disjoint_fatCantorCylinder_iff {v w : List Bool} :
    Disjoint (fatCantorCylinder v) (fatCantorCylinder w) ↔ ¬ (v <+: w ∨ w <+: v) := by
  refine ⟨fun hd h ↦ ?_, fun hnot ↦ ?_⟩
  · rcases h with h | h
    · exact (fatCantorCylinder_nonempty w).ne_empty
        (hd.eq_bot_of_ge (fatCantorCylinder_subset_of_prefix h))
    · exact (fatCantorCylinder_nonempty v).ne_empty
        (hd.eq_bot_of_le (fatCantorCylinder_subset_of_prefix h))
  · have hex : ∃ i < min v.length w.length, v[i]! ≠ w[i]! := by
      by_contra hcon
      push Not at hcon
      rcases le_total v.length w.length with hvw | hwv
      · refine hnot (.inl (List.prefix_iff_eq_take.mpr ?_))
        refine List.ext_getElem (by simp [hvw]) fun i hi _ ↦ ?_
        have hlt : i < min v.length w.length := lt_min hi (lt_of_lt_of_le hi hvw)
        simpa [hi, lt_of_lt_of_le hi hvw] using hcon i hlt
      · refine hnot (.inr (List.prefix_iff_eq_take.mpr ?_))
        refine List.ext_getElem (by simp [hwv]) fun i hi _ ↦ ?_
        have hlt : i < min v.length w.length := lt_min (lt_of_lt_of_le hi hwv) hi
        simpa [hi, lt_of_lt_of_le hi hwv] using (hcon i hlt).symm
    let n := Nat.find hex
    have hn_lt : n < min v.length w.length := (Nat.find_spec hex).1
    have hn_ne : v[n]! ≠ w[n]! := (Nat.find_spec hex).2
    have hmin (i : ℕ) (hi : i < n) : v[i]! = w[i]! := by
      by_contra hneq
      exact Nat.find_min hex hi ⟨lt_trans hi hn_lt, hneq⟩
    let u := v.take n
    have huv : u = w.take n := by
      refine List.ext_getElem (by simp [u, (lt_min_iff.mp hn_lt).1.le,
        (lt_min_iff.mp hn_lt).2.le]) fun i hi _ ↦ ?_
      simp only [u, List.length_take] at hi
      have hin : i < n := lt_of_lt_of_le hi (min_le_left _ _)
      have hiv : i < v.length := lt_trans hin (lt_min_iff.mp hn_lt).1
      have hiw : i < w.length := lt_trans hin (lt_min_iff.mp hn_lt).2
      simpa [u, hiv, hiw] using hmin i hin
    have hvp : u ++ [v[n]'(lt_min_iff.mp hn_lt).1] <+: v := by
      dsimp only [u]
      rw [List.take_append_getElem]
      exact List.take_prefix _ _
    have hwp : u ++ [w[n]'(lt_min_iff.mp hn_lt).2] <+: w := by
      rw [huv, List.take_append_getElem]
      exact List.take_prefix _ _
    have hvn : v[n]! = v[n]'(lt_min_iff.mp hn_lt).1 :=
      getElem!_pos v n (lt_min_iff.mp hn_lt).1
    have hwn : w[n]! = w[n]'(lt_min_iff.mp hn_lt).2 :=
      getElem!_pos w n (lt_min_iff.mp hn_lt).2
    have hd := disjoint_fatCantorCylinder_append_false_true u
    cases hv : v[n]'(lt_min_iff.mp hn_lt).1 <;> cases hw : w[n]'(lt_min_iff.mp hn_lt).2
    · exfalso; exact hn_ne (by rw [hvn, hwn, hv, hw])
    · rw [hv] at hvp; rw [hw] at hwp
      exact hd.mono (fatCantorCylinder_subset_of_prefix hvp)
        (fatCantorCylinder_subset_of_prefix hwp)
    · rw [hv] at hvp; rw [hw] at hwp
      exact hd.symm.mono (fatCantorCylinder_subset_of_prefix hvp)
        (fatCantorCylinder_subset_of_prefix hwp)
    · exfalso; exact hn_ne (by rw [hvn, hwn, hv, hw])

lemma disjoint_fatCantorCylinder_of_length_eq {v w : List Bool}
    (hlen : v.length = w.length) (hne : v ≠ w) :
    Disjoint (fatCantorCylinder v) (fatCantorCylinder w) := by
  rw [disjoint_fatCantorCylinder_iff]
  rintro (h | h)
  · exact hne (h.eq_of_length_le hlen.ge)
  · exact hne (h.eq_of_length_le hlen.le).symm

/-- On each cylinder `fatCantorCylinder w`, `fatCantorOrbit · w.length` is an affine bijection onto
`[0, 1]`, orientation-preserving when `w.getLast? ≠ some true` and orientation-reversing when
`w.getLast? = some true`. -/
private lemma fatCantorOrbit_eq_affine_on_cylinder (w : List Bool) {x : ℝ}
    (hx : x ∈ fatCantorCylinder w) :
    fatCantorOrbit x w.length =
      if w.getLast? = some true then
        1 - (x - fatCantorCylLeft w) / fatCantorCylLen w.length
      else
        (x - fatCantorCylLeft w) / fatCantorCylLen w.length := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w b ih =>
    have hx_sub : x ∈ fatCantorCylinder w := fatCantorCylinder_append_subset w b hx
    have ihx := ih hx_sub
    have hL_pos := fatCantorCylLen_pos w.length
    have hsl_pos := fatCantorSlope_pos (w.length + 1)
    have hlen_succ : fatCantorCylLen (w.length + 1) =
        fatCantorCylLen w.length * (fatCantorSlope (w.length + 1))⁻¹ :=
      fatCantorCylLen_succ w.length
    have hinv_lt : (fatCantorSlope (w.length + 1))⁻¹ < 1 / 2 :=
      inv_fatCantorSlope_lt_half (w.length + 1)
    rw [List.length_append, List.length_singleton, fatCantorOrbit_succ, ihx,
      List.getLast?_append_of_ne_nil _ (List.cons_ne_nil b [])]
    cases b
    · rw [fatCantorCylinder_append_false, mem_Icc] at hx
      have hratio_le : (x - fatCantorCylLeft w) / fatCantorCylLen w.length ≤
          (fatCantorSlope (w.length + 1))⁻¹ := by
        rw [div_le_iff₀ hL_pos]
        linarith [hx.2, hlen_succ]
      simp only [List.getLast?_singleton, Option.some.injEq, Bool.false_eq_true, ↓reduceIte,
        fatCantorCylLeft_append_singleton, add_zero]
      by_cases hlast : w.getLast? = some true
      · rw [ite_eq_left hlast]
        have hgt : 1 / 2 < 1 - (x - fatCantorCylLeft w) / fatCantorCylLen w.length := by linarith
        rw [fatCantorTent_of_half_lt hgt, hlen_succ]
        field_simp
        ring
      · rw [ite_eq_right hlast]
        have hle : (x - fatCantorCylLeft w) / fatCantorCylLen w.length ≤ 1 / 2 :=
          hratio_le.trans hinv_lt.le
        rw [fatCantorTent_of_le_half hle, hlen_succ]
        field_simp
    · rw [fatCantorCylinder_append_true, mem_Icc] at hx
      have hratio_ge : 1 - (fatCantorSlope (w.length + 1))⁻¹ ≤
          (x - fatCantorCylLeft w) / fatCantorCylLen w.length := by
        rw [le_div_iff₀ hL_pos]
        linarith [hx.1, hlen_succ]
      simp only [List.getLast?_singleton, ite_true, fatCantorCylLeft_append_singleton]
      by_cases hlast : w.getLast? = some true
      · rw [ite_eq_left hlast]
        have hle : 1 - (x - fatCantorCylLeft w) / fatCantorCylLen w.length ≤ 1 / 2 := by linarith
        rw [fatCantorTent_of_le_half hle, hlen_succ]
        field_simp
        ring
      · rw [ite_eq_right hlast]
        have hgt : 1 / 2 < (x - fatCantorCylLeft w) / fatCantorCylLen w.length := by linarith
        rw [fatCantorTent_of_half_lt hgt, hlen_succ]
        field_simp
        ring

private lemma mem_preSet_succ_on_cylinder (w : List Bool) {x : ℝ}
    (hx : x ∈ fatCantorCylinder w) :
    fatCantorOrbit x (w.length + 1) ∈ Icc (0 : ℝ) 1 ↔
      x ∈ fatCantorCylinder (w ++ [false]) ∪ fatCantorCylinder (w ++ [true]) := by
  have horb := fatCantorOrbit_eq_affine_on_cylinder w hx
  have hL_pos := fatCantorCylLen_pos w.length
  have hsl_pos := fatCantorSlope_pos (w.length + 1)
  have hlen_succ : fatCantorCylLen (w.length + 1) =
      fatCantorCylLen w.length * (fatCantorSlope (w.length + 1))⁻¹ :=
    fatCantorCylLen_succ w.length
  have hxt : x ∈ Icc (fatCantorCylLeft w) (fatCantorCylLeft w + fatCantorCylLen w.length) := hx
  have ht_Icc : (x - fatCantorCylLeft w) / fatCantorCylLen w.length ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hxt.1) hL_pos.le,
      (div_le_one hL_pos).mpr (sub_le_iff_le_add'.mpr hxt.2)⟩
  have h1t_Icc : 1 - (x - fatCantorCylLeft w) / fatCantorCylLen w.length ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr ht_Icc.2, by linarith [ht_Icc.1]⟩
  have hesc_iff : fatCantorOrbit x (w.length + 1) ∈ Icc (0 : ℝ) 1 ↔
      fatCantorOrbit x w.length ∉ fatCantorEscapeInterval (w.length + 1) := by
    rw [fatCantorOrbit_succ, ← fatCantorTent_gt_one_iff, not_lt]
    refine ⟨fun h ↦ h.2, fun h ↦ ⟨fatCantorTent_nonneg_of_mem_Icc ?_, h⟩⟩
    rw [horb]
    split_ifs <;> assumption
  rw [hesc_iff, horb, fatCantorEscapeInterval_def, mem_Ioo, not_and_or, not_lt, not_lt,
    mem_union, fatCantorCylinder_append_false, fatCantorCylinder_append_true, mem_Icc, mem_Icc]
  split_ifs
  · constructor
    · rintro (h | h)
      · right
        refine ⟨?_, hxt.2⟩
        have : (x - fatCantorCylLeft w) / fatCantorCylLen w.length ≥
            1 - (fatCantorSlope (w.length + 1))⁻¹ := by linarith
        rw [ge_iff_le, le_div_iff₀ hL_pos] at this
        linarith [hlen_succ]
      · left
        refine ⟨hxt.1, ?_⟩
        have : (x - fatCantorCylLeft w) / fatCantorCylLen w.length ≤
            (fatCantorSlope (w.length + 1))⁻¹ := by linarith
        rw [div_le_iff₀ hL_pos] at this
        linarith [hlen_succ]
    · rintro (⟨_, hhi⟩ | ⟨hlo, _⟩)
      · right
        have : (x - fatCantorCylLeft w) / fatCantorCylLen w.length ≤
            (fatCantorSlope (w.length + 1))⁻¹ := by
          rw [div_le_iff₀ hL_pos]
          linarith [hlen_succ]
        linarith
      · left
        have : 1 - (fatCantorSlope (w.length + 1))⁻¹ ≤
            (x - fatCantorCylLeft w) / fatCantorCylLen w.length := by
          rw [le_div_iff₀ hL_pos]
          linarith [hlen_succ]
        linarith
  · constructor
    · rintro (h | h)
      · left
        refine ⟨hxt.1, ?_⟩
        rw [div_le_iff₀ hL_pos] at h
        linarith [hlen_succ]
      · right
        refine ⟨?_, hxt.2⟩
        rw [le_div_iff₀ hL_pos] at h
        linarith [hlen_succ]
    · rintro (⟨_, hhi⟩ | ⟨hlo, _⟩)
      · left
        rw [div_le_iff₀ hL_pos]
        linarith [hlen_succ]
      · right
        rw [le_div_iff₀ hL_pos]
        linarith [hlen_succ]

/-- Stage-`n` surviving pre-set equals the union of the `2^n` cylinders of length `n`. -/
theorem fatCantorPreSet_eq_iUnion_cylinders (n : ℕ) :
    fatCantorPreSet n = ⋃ w ∈ {w : List Bool | w.length = n}, fatCantorCylinder w := by
  induction n with
  | zero =>
    ext x
    simp
  | succ n ih =>
    ext x
    constructor
    · intro hx
      have hprev : x ∈ fatCantorPreSet n := fatCantorPreSet_antitone (Nat.le_succ n) hx
      rw [ih, mem_iUnion₂] at hprev
      obtain ⟨w, hw_len, hxw⟩ := hprev
      have hw_eq : w.length = n := hw_len
      have horb : fatCantorOrbit x (w.length + 1) ∈ Icc (0 : ℝ) 1 := by
        rw [hw_eq]
        exact hx.2 n (Nat.lt_succ_self n)
      rw [mem_preSet_succ_on_cylinder w hxw, mem_union] at horb
      rw [mem_iUnion₂]
      rcases horb with h0 | h1
      · exact ⟨w ++ [false], by simp [hw_eq], h0⟩
      · exact ⟨w ++ [true], by simp [hw_eq], h1⟩
    · intro hx
      rw [mem_iUnion₂] at hx
      obtain ⟨u, hu_len, hxu⟩ := hx
      rcases List.eq_nil_or_concat u with rfl | ⟨w, b, rfl⟩
      · simp at hu_len
      · rw [List.concat_eq_append] at hu_len hxu
        have hw_len : w.length = n := by simpa using hu_len
        have hxw : x ∈ fatCantorCylinder w := fatCantorCylinder_append_subset w b hxu
        have hprev : x ∈ fatCantorPreSet n := by
          rw [ih, mem_iUnion₂]
          exact ⟨w, hw_len, hxw⟩
        have horb : fatCantorOrbit x (n + 1) ∈ Icc (0 : ℝ) 1 := by
          rw [← hw_len, mem_preSet_succ_on_cylinder w hxw]
          cases b <;> simp [hxu]
        exact ⟨hprev.1, fun k hk ↦ by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
          · exact hprev.2 k hlt
          · exact horb⟩

/-- Indexed form of `fatCantorPreSet_eq_iUnion_cylinders` over `Fin n → Bool`. -/
lemma fatCantorPreSet_eq_iUnion_fin (n : ℕ) :
    fatCantorPreSet n = ⋃ f : Fin n → Bool, fatCantorCylinder (List.ofFn f) := by
  rw [fatCantorPreSet_eq_iUnion_cylinders]
  ext x
  simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨w, rfl, hx⟩
    exact ⟨fun i ↦ w[i.1]'i.2, by simpa⟩
  · rintro ⟨f, hx⟩
    exact ⟨List.ofFn f, List.length_ofFn, hx⟩

private lemma fatCantorStep_nonneg (i : ℕ) :
    0 ≤ fatCantorCylLen i - fatCantorCylLen (i + 1) :=
  sub_nonneg.mpr (fatCantorCylLen_succ_lt i).le

private lemma hasSum_fatCantorStep_tail (n : ℕ) :
    HasSum (fun k : ℕ ↦ fatCantorCylLen (n + k) - fatCantorCylLen (n + k + 1))
      (fatCantorCylLen n) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ fatCantorStep_nonneg (n + k))]
  have hsum : ∀ m : ℕ, ∑ k ∈ Finset.range m,
      (fatCantorCylLen (n + k) - fatCantorCylLen (n + k + 1)) =
      fatCantorCylLen n - fatCantorCylLen (n + m) := by
    intro m
    have htele := Finset.sum_range_sub' (fun k ↦ fatCantorCylLen (n + k)) m
    simpa [Nat.add_assoc] using htele
  simp_rw [hsum]
  have hlim : Tendsto (fun m : ℕ ↦ fatCantorCylLen n - fatCantorCylLen (n + m))
      atTop (𝓝 (fatCantorCylLen n - 0)) :=
    tendsto_const_nhds.sub
      (tendsto_fatCantorCylLen.comp ((tendsto_add_atTop_nat n).congr fun m ↦ Nat.add_comm m n))
  simpa using hlim

private lemma summable_fatCantorStep :
    Summable (fun i : ℕ ↦ fatCantorCylLen i - fatCantorCylLen (i + 1)) := by
  simpa using (hasSum_fatCantorStep_tail 0).summable

/-- Symbolic coding map $\Phi : (\mathbb{N} \to \mathrm{Bool}) \to \mathbb{R}$ embedding Cantor
space onto `fatCantorSet`. -/
@[expose]
noncomputable def fatCantorCode (α : ℕ → Bool) : ℝ :=
  ∑' i : ℕ, if α i then fatCantorCylLen i - fatCantorCylLen (i + 1) else 0

lemma fatCantorCode_def (α : ℕ → Bool) :
    fatCantorCode α = ∑' i : ℕ, if α i then fatCantorCylLen i - fatCantorCylLen (i + 1) else 0 :=
  rfl

private lemma summable_fatCantorCode_term (α : ℕ → Bool) :
    Summable (fun i : ℕ ↦ if α i then fatCantorCylLen i - fatCantorCylLen (i + 1) else 0) :=
  Summable.of_nonneg_of_le
    (fun i ↦ by split_ifs <;> [exact fatCantorStep_nonneg i; exact le_rfl])
    (fun i ↦ by split_ifs <;> [exact le_rfl; exact fatCantorStep_nonneg i])
    summable_fatCantorStep

private lemma fatCantorCode_split_at (α : ℕ → Bool) (n : ℕ) :
    fatCantorCode α =
      fatCantorCylLeft (List.ofFn fun i : Fin n ↦ α i) +
        ∑' k : ℕ,
          if α (n + k) then fatCantorCylLen (n + k) - fatCantorCylLen (n + k + 1) else 0 := by
  rw [fatCantorCode_def, ← (summable_fatCantorCode_term α).sum_add_tsum_nat_add n]
  refine congrArg₂ (· + ·) ?_ (tsum_congr fun k ↦ by rw [Nat.add_comm k n])
  have hlen : (List.ofFn fun i : Fin n ↦ α i).length = n := List.length_ofFn
  have heq : fatCantorCylLeft (List.ofFn fun i : Fin n ↦ α i) =
      ∑ i : Fin n, if α i then fatCantorCylLen i - fatCantorCylLen (i + 1) else 0 := by
    rw [fatCantorCylLeft]
    refine Finset.sum_equiv (finCongr hlen) (by simp) fun i _ ↦ ?_
    simp [List.getElem_ofFn]
  rw [heq, ← Fin.sum_univ_eq_sum_range]

lemma fatCantorCode_mem_fatCantorCylinder_prefix (α : ℕ → Bool) (n : ℕ) :
    fatCantorCode α ∈ fatCantorCylinder (List.ofFn fun i : Fin n ↦ α i) := by
  rw [fatCantorCylinder_def, List.length_ofFn, mem_Icc, fatCantorCode_split_at α n]
  have hsumm_tail : Summable (fun k : ℕ ↦
      if α (n + k) then fatCantorCylLen (n + k) - fatCantorCylLen (n + k + 1) else 0) :=
    (summable_fatCantorCode_term α).comp_injective (add_right_injective n)
  have hge : 0 ≤ ∑' k : ℕ,
      if α (n + k) then fatCantorCylLen (n + k) - fatCantorCylLen (n + k + 1) else 0 :=
    tsum_nonneg fun k ↦ by split_ifs <;> [exact fatCantorStep_nonneg _; exact le_rfl]
  have hle : (∑' k : ℕ,
      if α (n + k) then fatCantorCylLen (n + k) - fatCantorCylLen (n + k + 1) else 0) ≤
      fatCantorCylLen n := by
    rw [← (hasSum_fatCantorStep_tail n).tsum_eq]
    exact Summable.tsum_le_tsum
      (fun k ↦ by split_ifs <;> [exact le_rfl; exact fatCantorStep_nonneg _])
      hsumm_tail (hasSum_fatCantorStep_tail n).summable
  exact ⟨by linarith, by linarith⟩

/-- A sequence `α` lies in `wordCylinder w` if and only if `fatCantorCode α` lies in
`fatCantorCylinder w`. -/
theorem fatCantorCode_mem_fatCantorCylinder_iff (α : ℕ → Bool) (w : List Bool) :
    fatCantorCode α ∈ fatCantorCylinder w ↔ α ∈ wordCylinder w := by
  let u : List Bool := List.ofFn fun i : Fin w.length ↦ α i
  have hu_mem : fatCantorCode α ∈ fatCantorCylinder u :=
    fatCantorCode_mem_fatCantorCylinder_prefix α w.length
  have hu_len : u.length = w.length := List.length_ofFn
  constructor
  · intro hw
    have hu_eq : u = w := by
      by_contra hne
      exact (disjoint_fatCantorCylinder_of_length_eq hu_len hne).notMem_of_mem_left hu_mem hw
    rw [mem_wordCylinder_iff]
    intro i hi
    have hget := congrArg (fun l : List Bool ↦ l[i]?) hu_eq
    simpa [u, hi] using hget
  · intro hα
    have hu_eq : u = w := List.ext_getElem hu_len fun i hi _ ↦ by
      simpa [u] using mem_wordCylinder_iff.mp hα i (hu_len ▸ hi)
    rwa [← hu_eq]

lemma preimage_fatCantorCode_fatCantorCylinder (w : List Bool) :
    fatCantorCode ⁻¹' fatCantorCylinder w = wordCylinder w := by
  ext α
  exact fatCantorCode_mem_fatCantorCylinder_iff α w

theorem continuous_fatCantorCode : Continuous fatCantorCode := by
  refine continuous_of_res_eq_of_dist_le
    (F := fun n α ↦ fatCantorCylLeft (res α n).reverse)
    (ε := fatCantorCylLen) ?_ ?_ tendsto_fatCantorCylLen
  · intro n x y hxy
    rw [hxy]
  · intro n α
    have hmem := fatCantorCode_mem_fatCantorCylinder_prefix α n
    rw [← reverse_res, fatCantorCylinder_def, List.length_reverse, res_length, mem_Icc] at hmem
    rw [Real.dist_eq, abs_of_nonpos (by linarith [hmem.1])]
    linarith [hmem.2]

theorem injective_fatCantorCode : Injective fatCantorCode := by
  intro α β hEq
  by_contra hne
  have hex : ∃ n, α n ≠ β n := by
    by_contra h
    push Not at h
    exact hne (funext h)
  let n := Nat.find hex
  have hmin : ∀ i < n, α i = β i := fun i hi ↦ by
    by_contra h
    exact Nat.find_min hex hi h
  have hdiff : α n ≠ β n := Nat.find_spec hex
  let w : List Bool := List.ofFn fun i : Fin n ↦ α i
  have hα_w : α ∈ wordCylinder (w ++ [α n]) := mem_wordCylinder_iff.mpr fun i hi ↦ by
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (by simpa [w] using hi)) with hlt | rfl
    · have hiw : i < w.length := by simpa [w] using hlt
      simp [w, List.getElem_append_left hiw]
    · simp [w]
  have hβ_w : β ∈ wordCylinder (w ++ [β n]) := mem_wordCylinder_iff.mpr fun i hi ↦ by
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (by simpa [w] using hi)) with hlt | rfl
    · have hiw : i < w.length := by simpa [w] using hlt
      simp [w, List.getElem_append_left hiw, hmin i hlt]
    · simp [w]
  have hα_c : fatCantorCode α ∈ fatCantorCylinder (w ++ [α n]) :=
    (fatCantorCode_mem_fatCantorCylinder_iff α _).mpr hα_w
  have hβ_c : fatCantorCode β ∈ fatCantorCylinder (w ++ [β n]) :=
    (fatCantorCode_mem_fatCantorCylinder_iff β _).mpr hβ_w
  rw [hEq] at hα_c
  exact (disjoint_fatCantorCylinder_of_length_eq (by simp)
    (by simp [hdiff])).notMem_of_mem_left hα_c hβ_c

/-- The image of `fatCantorCode` is `fatCantorSet`. -/
theorem range_fatCantorCode : range fatCantorCode = fatCantorSet := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨α, rfl⟩
    rw [fatCantorSet, mem_iInter]
    intro n
    rw [fatCantorPreSet_eq_iUnion_cylinders, mem_iUnion₂]
    exact ⟨List.ofFn fun i : Fin n ↦ α i, List.length_ofFn,
      fatCantorCode_mem_fatCantorCylinder_prefix α n⟩
  · intro x hx
    have hcyl : ∀ n : ℕ, ∃ w : List Bool, w.length = n ∧ x ∈ fatCantorCylinder w := by
      intro n
      have hmem := mem_iInter.mp hx n
      simp only [fatCantorPreSet_eq_iUnion_cylinders, mem_iUnion, mem_ofPred_eq,
        exists_prop] at hmem
      exact hmem
    choose w hw_len hxw using hcyl
    have hw_pref : ∀ n : ℕ, w n <+: w (n + 1) := by
      intro n
      let u := (w (n + 1)).take n
      have hu_len : u.length = n := by simp [u, hw_len (n + 1)]
      have hxu : x ∈ fatCantorCylinder u :=
        fatCantorCylinder_subset_of_prefix (List.take_prefix n (w (n + 1))) (hxw (n + 1))
      have heq : w n = u := by
        by_contra hne
        exact (disjoint_fatCantorCylinder_of_length_eq ((hw_len n).trans hu_len.symm)
          hne).notMem_of_mem_left (hxw n) hxu
      rw [heq]
      exact List.take_prefix n (w (n + 1))
    have hmono : ∀ {m n : ℕ}, m ≤ n → w m <+: w n := by
      intro m n hmn
      induction n, hmn using Nat.le_induction with
      | base => exact List.prefix_refl _
      | succ k _ ih => exact ih.trans (hw_pref k)
    let α : ℕ → Bool := fun n ↦ (w (n + 1))[n]'(by rw [hw_len]; exact Nat.lt_succ_self n)
    have hofFn : ∀ n : ℕ, (List.ofFn fun i : Fin n ↦ α i) = w n := by
      intro n
      refine List.ext_getElem (by simp [hw_len]) fun i hi _ ↦ ?_
      have hin : i < n := by simpa using hi
      have hpre := hmono (Nat.succ_le_of_lt hin)
      simpa [α] using hpre.getElem (by rw [hw_len]; exact Nat.lt_succ_self i)
    refine ⟨α, ?_⟩
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    obtain ⟨n, hn⟩ := (tendsto_fatCantorCylLen.eventually (gt_mem_nhds hε)).exists
    have h1 := fatCantorCode_mem_fatCantorCylinder_prefix α n
    rw [hofFn n, fatCantorCylinder_def, hw_len n, mem_Icc] at h1
    have h2 := hxw n
    rw [fatCantorCylinder_def, hw_len n, mem_Icc] at h2
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith [h1.1, h2.2, hn], by linarith [h1.2, h2.1, hn]⟩

theorem isCompact_fatCantorSet : IsCompact fatCantorSet := by
  rw [← range_fatCantorCode]
  exact isCompact_range continuous_fatCantorCode

theorem isClosed_fatCantorSet : IsClosed fatCantorSet :=
  isCompact_fatCantorSet.isClosed

lemma measurableSet_fatCantorSet : MeasurableSet fatCantorSet :=
  isClosed_fatCantorSet.measurableSet

/-- `fatCantorSet` has empty interior (nowhere dense in `ℝ`). -/
theorem interior_fatCantorSet_eq_empty : interior fatCantorSet = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro x hx
  have hx_mem : x ∈ fatCantorSet := interior_subset hx
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
  obtain ⟨r, hr_pos, hr_sub⟩ := hx
  obtain ⟨n, hn⟩ := (tendsto_fatCantorCylLen.eventually (gt_mem_nhds hr_pos)).exists
  have hmem := mem_iInter.mp hx_mem n
  rw [fatCantorPreSet_eq_iUnion_cylinders, mem_iUnion₂] at hmem
  obtain ⟨w, hw_len, hxw⟩ := hmem
  let m : ℝ := fatCantorCylLeft w + fatCantorCylLen n / 2
  have hm_eq : m = fatCantorCylLeft w + fatCantorCylLen n / 2 := rfl
  have hm_ball : m ∈ Metric.ball x r := by
    rw [fatCantorCylinder_def, hw_len, mem_Icc] at hxw
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hpos := fatCantorCylLen_pos n
    exact ⟨by linarith [hm_eq], by linarith [hm_eq]⟩
  have hm_not_0 : m ∉ fatCantorCylinder (w ++ [false]) := by
    rw [fatCantorCylinder_append_false, hw_len, mem_Icc]
    intro hm
    linarith [hm.2, two_mul_fatCantorCylLen_succ_lt n, hm_eq]
  have hm_not_1 : m ∉ fatCantorCylinder (w ++ [true]) := by
    rw [fatCantorCylinder_append_true, hw_len, mem_Icc]
    intro hm
    linarith [hm.1, two_mul_fatCantorCylLen_succ_lt n, hm_eq]
  have hm_pre : m ∈ fatCantorPreSet (n + 1) :=
    mem_iInter.mp (hr_sub hm_ball) (n + 1)
  rw [fatCantorPreSet_eq_iUnion_cylinders, mem_iUnion₂] at hm_pre
  obtain ⟨u, hu_len, hmu⟩ := hm_pre
  rcases List.eq_nil_or_concat u with rfl | ⟨v, b, rfl⟩
  · simp at hu_len
  · rw [List.concat_eq_append] at hu_len hmu
    have hv_len : v.length = n := by simpa using hu_len
    have hmv : m ∈ fatCantorCylinder v := fatCantorCylinder_append_subset v b hmu
    have hm_w : m ∈ fatCantorCylinder w := by
      rw [fatCantorCylinder_def, hw_len, mem_Icc]
      have hpos := fatCantorCylLen_pos n
      exact ⟨by linarith [hm_eq], by linarith [hm_eq]⟩
    have hvw : v = w := by
      by_contra hne
      exact (disjoint_fatCantorCylinder_of_length_eq (hv_len.trans hw_len.symm)
        hne).notMem_of_mem_left hmv hm_w
    subst hvw
    cases b
    · exact hm_not_0 hmu
    · exact hm_not_1 hmu

/-- Canonical homeomorphism `fatCantorSet ≃ₜ (ℕ → Bool)`. -/
noncomputable def fatCantorHomeomorphNatToBool : fatCantorSet ≃ₜ (ℕ → Bool) :=
  let f : (ℕ → Bool) → fatCantorSet :=
    fun α ↦ ⟨fatCantorCode α, range_fatCantorCode ▸ mem_range_self α⟩
  have hbij : Bijective f := by
    refine ⟨fun α β h ↦ injective_fatCantorCode (congrArg Subtype.val h), ?_⟩
    rintro ⟨x, hx⟩
    rw [← range_fatCantorCode, mem_range] at hx
    obtain ⟨α, rfl⟩ := hx
    exact ⟨α, rfl⟩
  let e : (ℕ → Bool) ≃ fatCantorSet := Equiv.ofBijective f hbij
  have hc : Continuous e := continuous_fatCantorCode.subtype_mk _
  (hc.homeoOfEquivCompactToT2).symm

end CylindersAndTopology

/-! ### Exact Lebesgue measure and strict lower bound `> 11 / 20` -/

section LebesgueMeasure

/-- Lebesgue measure of the stage-`n` surviving pre-set: $\mathrm{Leb}(A_n) = 2^n L_n$. -/
theorem volume_fatCantorPreSet (n : ℕ) :
    volume (fatCantorPreSet n) = (2 : ℝ≥0∞) ^ n * ENNReal.ofReal (fatCantorCylLen n) := by
  rw [fatCantorPreSet_eq_iUnion_fin]
  have hdisj : Pairwise (Disjoint on fun f : Fin n → Bool ↦ fatCantorCylinder (List.ofFn f)) := by
    intro f g hfg
    refine disjoint_fatCantorCylinder_of_length_eq (by simp) fun heq ↦ hfg ?_
    ext i
    simpa using congrArg (fun l : List Bool ↦ l[i.1]?) heq
  rw [measure_iUnion hdisj (fun f ↦ measurableSet_fatCantorCylinder _)]
  have hconst : ∀ f : Fin n → Bool,
      volume (fatCantorCylinder (List.ofFn f)) = ENNReal.ofReal (fatCantorCylLen n) := fun f ↦ by
    rw [volume_fatCantorCylinder, List.length_ofFn]
  simp_rw [hconst, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

lemma volume_real_fatCantorPreSet (n : ℕ) :
    volume.real (fatCantorPreSet n) = (2 : ℝ) ^ n * fatCantorCylLen n := by
  rw [Measure.real, volume_fatCantorPreSet, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat, ENNReal.toReal_ofReal (fatCantorCylLen_pos n).le]

private lemma two_pow_mul_cylLen_sub (k : ℕ) :
    (2 : ℝ) ^ k * fatCantorCylLen k - (2 : ℝ) ^ (k + 1) * fatCantorCylLen (k + 1) =
      (2 : ℝ) ^ k / ((2 : ℝ) ^ (k + 2) + 1) * fatCantorCylLen k := by
  rw [fatCantorCylLen_succ, fatCantorSlope_def]
  have hz : (2 : ℝ) ^ (-(↑(k + 1) + 1 : ℤ)) = ((2 : ℝ) ^ (k + 2))⁻¹ := by
    have he : (-(↑(k + 1) + 1 : ℤ)) = -((k + 2 : ℕ) : ℤ) := by push_cast; ring
    rw [he, zpow_neg, zpow_natCast]
  rw [hz]
  have h2pow : (0 : ℝ) < (2 : ℝ) ^ (k + 2) := by positivity
  rw [pow_succ]
  field_simp
  ring

theorem volume_real_fatCantorPreSet_eq_one_sub_sum (n : ℕ) :
    volume.real (fatCantorPreSet n) =
      1 - ∑ k ∈ Finset.range n, (2 : ℝ) ^ k / ((2 : ℝ) ^ (k + 2) + 1) * fatCantorCylLen k := by
  rw [volume_real_fatCantorPreSet]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hstep := two_pow_mul_cylLen_sub n
    linarith

lemma summable_fatCantorEscapeMeasure :
    Summable (fun k : ℕ ↦ (2 : ℝ) ^ k / ((2 : ℝ) ^ (k + 2) + 1) * fatCantorCylLen k) := by
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (by positivity) (fatCantorCylLen_pos k).le)
    (fun k ↦ ?_) ((summable_geometric_two).mul_left (1 / 4 : ℝ))
  have h1 : (2 : ℝ) ^ k / ((2 : ℝ) ^ (k + 2) + 1) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hpow : (2 : ℝ) ^ (k + 2) = 4 * (2 : ℝ) ^ k := by ring
    linarith
  have h2 : fatCantorCylLen k ≤ (2⁻¹ : ℝ) ^ k := fatCantorCylLen_le_inv_two_pow k
  simpa [one_div] using mul_le_mul h1 h2 (fatCantorCylLen_pos k).le (by norm_num)

/-- Exact Lebesgue measure series for the fat Cantor set:
$\mathrm{Leb}(A_C) = 1 - 1/5 - \sum_{k=0}^\infty \frac{2^{k+1}}{2^{k+3}+1} L_{k+1}$. -/
theorem volume_real_fatCantorSet_eq :
    volume.real fatCantorSet =
      1 - 1 / 5 -
        ∑' k : ℕ, (2 : ℝ) ^ (k + 1) / ((2 : ℝ) ^ (k + 3) + 1) * fatCantorCylLen (k + 1) := by
  have hpre_tendsto : Tendsto (fun n : ℕ ↦ volume (fatCantorPreSet n)) atTop
      (𝓝 (volume fatCantorSet)) := by
    refine tendsto_measure_iInter_atTop
      (fun n ↦ (isClosed_fatCantorPreSet n).nullMeasurableSet) fatCantorPreSet_antitone ?_
    refine ⟨0, ?_⟩
    rw [fatCantorPreSet_zero, Real.volume_Icc]
    simp
  have hreal_tendsto : Tendsto (fun n : ℕ ↦ volume.real (fatCantorPreSet n)) atTop
      (𝓝 (volume.real fatCantorSet)) := by
    have hfin : volume fatCantorSet ≠ ⊤ := by
      have hle : volume fatCantorSet ≤ volume (Icc (0 : ℝ) 1) :=
        measure_mono fatCantorSet_subset_Icc
      rw [Real.volume_Icc] at hle
      exact ne_top_of_le_ne_top (by simp) hle
    exact (ENNReal.continuousAt_toReal hfin).tendsto.comp hpre_tendsto
  have hsum_tendsto :
      Tendsto (fun n : ℕ ↦
        1 - ∑ k ∈ Finset.range n, (2 : ℝ) ^ k / ((2 : ℝ) ^ (k + 2) + 1) * fatCantorCylLen k)
        atTop
        (𝓝 (1 - ∑' k : ℕ, (2 : ℝ) ^ k / ((2 : ℝ) ^ (k + 2) + 1) * fatCantorCylLen k)) :=
    tendsto_const_nhds.sub summable_fatCantorEscapeMeasure.hasSum.tendsto_sum_nat
  have heq : volume.real fatCantorSet =
      1 - ∑' k : ℕ, (2 : ℝ) ^ k / ((2 : ℝ) ^ (k + 2) + 1) * fatCantorCylLen k := by
    have h1 : Tendsto (fun n : ℕ ↦ volume.real (fatCantorPreSet n)) atTop
        (𝓝 (1 - ∑' k : ℕ, (2 : ℝ) ^ k / ((2 : ℝ) ^ (k + 2) + 1) * fatCantorCylLen k)) :=
      hsum_tendsto.congr fun n ↦ (volume_real_fatCantorPreSet_eq_one_sub_sum n).symm
    exact tendsto_nhds_unique hreal_tendsto h1
  rw [heq, summable_fatCantorEscapeMeasure.tsum_eq_zero_add]
  have h0 : (2 : ℝ) ^ 0 / ((2 : ℝ) ^ (0 + 2) + 1) * fatCantorCylLen 0 = 1 / 5 := by
    norm_num
  rw [h0]
  ring
where
  isClosed_fatCantorPreSet (n : ℕ) : IsClosed (fatCantorPreSet n) := by
    rw [fatCantorPreSet_eq_iUnion_fin]
    exact isClosed_iUnion_of_finite fun f ↦ isClosed_fatCantorCylinder (List.ofFn f)

/-- Strict lower bound on the Lebesgue measure of `fatCantorSet`:
$\mathrm{Leb}(A_C) > 4/5 - 1/4 = 11/20$. -/
theorem eleven_div_twenty_lt_volume_real_fatCantorSet :
    (11 / 20 : ℝ) < volume.real fatCantorSet := by
  let a : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ (k + 1) / ((2 : ℝ) ^ (k + 3) + 1) * fatCantorCylLen (k + 1)
  let b : ℕ → ℝ := fun k ↦ (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ k
  have ha_summ : Summable a :=
    summable_fatCantorEscapeMeasure.comp_injective Nat.succ_injective
  have hb_summ : Summable b := (summable_geometric_two).mul_left (1 / 8 : ℝ)
  have hle : ∀ k : ℕ, a k ≤ b k := fun k ↦ by
    have h1 : (2 : ℝ) ^ (k + 1) / ((2 : ℝ) ^ (k + 3) + 1) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hpow : (2 : ℝ) ^ (k + 3) = 4 * (2 : ℝ) ^ (k + 1) := by ring
      linarith
    have h2 : fatCantorCylLen (k + 1) ≤ (1 / 2 : ℝ) ^ (k + 1) := by
      rw [one_div]
      exact fatCantorCylLen_le_inv_two_pow _
    have hmul := mul_le_mul h1 h2 (fatCantorCylLen_pos _).le (by norm_num)
    have hpow_b : (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (k + 1) = b k := by
      simp only [b, pow_succ]
      ring
    linarith
  have hlt0 : a 0 < b 0 := by
    have hcyl1 : fatCantorCylLen 1 = 2 / 5 := by
      rw [fatCantorCylLen_succ, fatCantorCylLen_zero, one_mul, fatCantorSlope_def]
      norm_num
    simp only [a, b, zero_add, pow_one, pow_zero, mul_one]
    rw [hcyl1]
    norm_num
  have htsum_lt : ∑' k : ℕ, a k < ∑' k : ℕ, b k :=
    ha_summ.tsum_lt_tsum hle hlt0 hb_summ
  have htsum_b : ∑' k : ℕ, b k = 1 / 4 := by
    rw [tsum_mul_left, tsum_geometric_two]
    norm_num
  rw [volume_real_fatCantorSet_eq]
  linarith

lemma volume_fatCantorSet_le_one : volume fatCantorSet ≤ 1 := by
  calc
    volume fatCantorSet ≤ volume (Icc (0 : ℝ) 1) := measure_mono fatCantorSet_subset_Icc
    _ = 1 := by rw [Real.volume_Icc]; simp

lemma volume_fatCantorSet_ne_top : volume fatCantorSet ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top volume_fatCantorSet_le_one

lemma volume_fatCantorSet_pos : 0 < volume fatCantorSet := by
  have h1 : (0 : ℝ) < (volume fatCantorSet).toReal := by
    rw [← Measure.real]
    linarith [eleven_div_twenty_lt_volume_real_fatCantorSet]
  rw [← ENNReal.ofReal_toReal volume_fatCantorSet_ne_top]
  exact ENNReal.ofReal_pos.mpr h1

lemma volume_fatCantorSet_ne_zero : volume fatCantorSet ≠ 0 :=
  volume_fatCantorSet_pos.ne'

end LebesgueMeasure

/-! ### `(1/2, 1/2)` Bernoulli measure, regular variation index `1`, and local dimension `1` -/

section BernoulliAndLocalDimension

/-- The `(1/2, 1/2)` Bernoulli measure on the fat Cantor set, defined as the pushforward of
`cantorUniformMeasure` along `fatCantorCode`. -/
@[expose]
noncomputable def fatCantorBernoulliMeasure : Measure ℝ :=
  cantorUniformMeasure.map fatCantorCode

lemma fatCantorBernoulliMeasure_def :
    fatCantorBernoulliMeasure = cantorUniformMeasure.map fatCantorCode :=
  rfl

instance instIsProbabilityMeasureFatCantorBernoulli :
    IsProbabilityMeasure fatCantorBernoulliMeasure :=
  (Measure.isProbabilityMeasure_map_iff continuous_fatCantorCode.aemeasurable).mpr inferInstance

@[simp]
theorem fatCantorBernoulliMeasure_fatCantorCylinder (w : List Bool) :
    fatCantorBernoulliMeasure (fatCantorCylinder w) = (2⁻¹ : ℝ≥0∞) ^ w.length := by
  rw [fatCantorBernoulliMeasure_def,
    Measure.map_apply continuous_fatCantorCode.measurable (measurableSet_fatCantorCylinder w),
    preimage_fatCantorCode_fatCantorCylinder, cantorUniformMeasure_wordCylinder]

private lemma fatCantorCode_prependWord (w : List Bool) (β : ℕ → Bool) :
    fatCantorCode (prependWord w β) =
      fatCantorCylLeft w +
        ∑' k : ℕ,
          if β k then
            fatCantorCylLen (w.length + k) - fatCantorCylLen (w.length + k + 1)
          else 0 := by
  have hsplit := fatCantorCode_split_at (prependWord w β) w.length
  have hword : (List.ofFn fun i : Fin w.length ↦ prependWord w β i) = w := by
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    simp only [List.length_ofFn] at hi
    simp [prependWord_apply_of_lt hi]
  rw [hword] at hsplit
  simpa [prependWord_apply_length_add] using hsplit

private lemma fatCantorSet_inter_cylinder_eq_image (w : List Bool) :
    fatCantorSet ∩ fatCantorCylinder w =
      (· + fatCantorCylLeft w) ''
        (fatCantorSet ∩ fatCantorCylinder (List.replicate w.length false)) := by
  ext x
  refine ⟨fun ⟨hxA, hxw⟩ ↦ ?_, ?_⟩
  · rw [← range_fatCantorCode, mem_range] at hxA
    obtain ⟨α, rfl⟩ := hxA
    have hα_w : α ∈ wordCylinder w := (fatCantorCode_mem_fatCantorCylinder_iff α w).mp hxw
    rw [← range_prependWord] at hα_w
    obtain ⟨β, rfl⟩ := hα_w
    let w₀ := List.replicate w.length false
    refine ⟨fatCantorCode (prependWord w₀ β), ⟨?_, ?_⟩, ?_⟩
    · rw [← range_fatCantorCode]
      exact mem_range_self _
    · rw [fatCantorCode_mem_fatCantorCylinder_iff]
      exact prependWord_mem_wordCylinder w₀ β
    · have hleft0 : fatCantorCylLeft w₀ = 0 := by
        simp [w₀, fatCantorCylLeft]
      have hcode0 := fatCantorCode_prependWord w₀ β
      have hcodew := fatCantorCode_prependWord w β
      simp only [w₀, List.length_replicate] at hcode0
      rw [hleft0, zero_add] at hcode0
      linarith
  · rintro ⟨y, ⟨hyA, hy0⟩, rfl⟩
    rw [← range_fatCantorCode, mem_range] at hyA
    obtain ⟨α, rfl⟩ := hyA
    let w₀ := List.replicate w.length false
    have hα_w₀ : α ∈ wordCylinder w₀ := (fatCantorCode_mem_fatCantorCylinder_iff α w₀).mp hy0
    rw [← range_prependWord] at hα_w₀
    obtain ⟨β, rfl⟩ := hα_w₀
    have hleft0 : fatCantorCylLeft w₀ = 0 := by
      simp [w₀, fatCantorCylLeft]
    have hcode0 := fatCantorCode_prependWord w₀ β
    have hcodew := fatCantorCode_prependWord w β
    simp only [w₀, List.length_replicate] at hcode0
    rw [hleft0, zero_add] at hcode0
    have heq : fatCantorCode (prependWord w₀ β) + fatCantorCylLeft w =
        fatCantorCode (prependWord w β) := by linarith
    dsimp only
    rw [heq]
    refine ⟨range_fatCantorCode ▸ mem_range_self _, ?_⟩
    rw [fatCantorCode_mem_fatCantorCylinder_iff]
    exact prependWord_mem_wordCylinder w β

private lemma volume_fatCantorSet_inter_cylinder_eq (v w : List Bool)
    (hlen : v.length = w.length) :
    volume (fatCantorSet ∩ fatCantorCylinder v) =
      volume (fatCantorSet ∩ fatCantorCylinder w) := by
  have h1 := fatCantorSet_inter_cylinder_eq_image v
  have h2 := fatCantorSet_inter_cylinder_eq_image w
  have himg (c : ℝ) (S : Set ℝ) : volume ((· + c) '' S) = volume S := by
    have heq : (· + c) '' S = (fun x ↦ x + (-c)) ⁻¹' S := by
      ext y
      constructor
      · rintro ⟨a, ha, rfl⟩
        simpa using ha
      · intro hy
        exact ⟨y + -c, hy, by ring⟩
    rw [heq, measure_preimage_add_right]
  rw [h1, himg, hlen, ← himg (fatCantorCylLeft w), ← h2]

theorem volume_fatCantorSet_inter_cylinder (w : List Bool) :
    volume (fatCantorSet ∩ fatCantorCylinder w) =
      (2⁻¹ : ℝ≥0∞) ^ w.length * volume fatCantorSet := by
  let n := w.length
  have hsplit : fatCantorSet =
      ⋃ f : Fin n → Bool, fatCantorSet ∩ fatCantorCylinder (List.ofFn f) := by
    rw [← inter_iUnion, ← fatCantorPreSet_eq_iUnion_fin]
    exact (inter_eq_left.mpr (iInter_subset _ n)).symm
  have hdisj : Pairwise
      (Disjoint on fun f : Fin n → Bool ↦ fatCantorSet ∩ fatCantorCylinder (List.ofFn f)) := by
    intro f g hfg
    refine Disjoint.mono inter_subset_right inter_subset_right ?_
    refine disjoint_fatCantorCylinder_of_length_eq (by simp) fun heq ↦ hfg ?_
    ext i
    simpa using congrArg (fun l : List Bool ↦ l[i.1]?) heq
  have hvol_eq : ∀ f : Fin n → Bool,
      volume (fatCantorSet ∩ fatCantorCylinder (List.ofFn f)) =
        volume (fatCantorSet ∩ fatCantorCylinder w) := fun f ↦
    volume_fatCantorSet_inter_cylinder_eq _ _ (by simp [n])
  have htot : volume fatCantorSet =
      (2 : ℝ≥0∞) ^ n * volume (fatCantorSet ∩ fatCantorCylinder w) := by
    conv_lhs => rw [hsplit]
    rw [measure_iUnion hdisj fun f ↦ measurableSet_fatCantorSet.inter
      (measurableSet_fatCantorCylinder _)]
    simp_rw [hvol_eq, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [htot, ← mul_assoc, ← ENNReal.inv_pow]
  change _ = ((2 : ℝ≥0∞) ^ w.length)⁻¹ * (2 : ℝ≥0∞) ^ w.length *
    volume (fatCantorSet ∩ fatCantorCylinder w)
  rw [ENNReal.inv_mul_cancel (by positivity) (by simp), one_mul]

/-- The `(1/2, 1/2)` Bernoulli measure on `fatCantorSet` coincides with normalized restricted
Lebesgue measure: $\mu_{\mathrm{fat}} = \mathrm{Leb}(A_C)^{-1} \, \mathrm{Leb}|_{A_C}$. -/
theorem fatCantorBernoulliMeasure_eq_inv_volume_smul_restrict :
    fatCantorBernoulliMeasure = (volume fatCantorSet)⁻¹ • volume.restrict fatCantorSet := by
  let ν : Measure ℝ := (volume fatCantorSet)⁻¹ • volume.restrict fatCantorSet
  have hν_univ : ν univ = 1 := by
    simp only [ν, smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel volume_fatCantorSet_ne_zero volume_fatCantorSet_ne_top
  have hν_prob : IsProbabilityMeasure ν := ⟨hν_univ⟩
  have hclosedEmb : IsClosedEmbedding fatCantorCode :=
    continuous_fatCantorCode.isClosedEmbedding injective_fatCantorCode
  have hmeasEmb : MeasurableEmbedding fatCantorCode := hclosedEmb.measurableEmbedding
  let μ₀ : Measure (ℕ → Bool) := ν.comap fatCantorCode
  have hμ₀_fin : IsFiniteMeasure μ₀ := by
    refine ⟨?_⟩
    rw [hmeasEmb.comap_apply]
    exact lt_of_le_of_lt (measure_mono (subset_univ _)) (measure_lt_top ν univ)
  have hμ₀_eq : μ₀ = cantorUniformMeasure := by
    refine measure_ext_of_wordCylinder fun w ↦ ?_
    rw [hmeasEmb.comap_apply, cantorUniformMeasure_wordCylinder]
    have himg' : fatCantorCode '' wordCylinder w = fatCantorSet ∩ fatCantorCylinder w := by
      ext x
      simp only [mem_image, mem_inter_iff]
      constructor
      · rintro ⟨α, hα, rfl⟩
        exact ⟨range_fatCantorCode ▸ mem_range_self α,
          (fatCantorCode_mem_fatCantorCylinder_iff α w).mpr hα⟩
      · rintro ⟨hxA, hxw⟩
        rw [← range_fatCantorCode, mem_range] at hxA
        obtain ⟨α, rfl⟩ := hxA
        exact ⟨α, (fatCantorCode_mem_fatCantorCylinder_iff α w).mp hxw, rfl⟩
    rw [himg']
    simp only [ν, smul_apply, smul_eq_mul,
      Measure.restrict_apply' measurableSet_fatCantorSet]
    have hinter : (fatCantorSet ∩ fatCantorCylinder w) ∩ fatCantorSet =
        fatCantorSet ∩ fatCantorCylinder w := by
      ext x; simp
    rw [hinter, volume_fatCantorSet_inter_cylinder w, mul_left_comm,
      ENNReal.inv_mul_cancel volume_fatCantorSet_ne_zero volume_fatCantorSet_ne_top, mul_one]
  rw [fatCantorBernoulliMeasure_def, ← hμ₀_eq, hmeasEmb.map_comap, range_fatCantorCode]
  ext s hs
  simp [ν, Measure.restrict_apply' measurableSet_fatCantorSet]

/-- `fatCantorBernoulliMeasure` is absolutely continuous with respect to Lebesgue measure. -/
theorem fatCantorBernoulliMeasure_absolutelyContinuous_volume :
    fatCantorBernoulliMeasure ≪ volume := by
  rw [fatCantorBernoulliMeasure_eq_inv_volume_smul_restrict]
  exact (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).smul_left
    (volume fatCantorSet)⁻¹

/-- Lebesgue density theorem on `fatCantorSet`: for `fatCantorBernoulliMeasure`-almost every `x`,
$\lim_{r \to 0^+} \frac{\mathrm{Leb}(A_C \cap B_r(x))}{2r} = 1$. -/
theorem ae_tendsto_volume_real_fatCantorSet_inter_ball_div :
    ∀ᵐ x ∂fatCantorBernoulliMeasure,
      Tendsto (fun r : ℝ ↦ volume.real (fatCantorSet ∩ Metric.ball x r) / (2 * r))
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  let f : ℝ → ℝ≥0∞ := Set.indicator fatCantorSet (fun _ ↦ 1)
  have hf_meas : Measurable f := measurable_const.indicator measurableSet_fatCantorSet
  have hf_fin : ∫⁻ x, f x ∂volume ≠ ∞ := by
    rw [lintegral_indicator measurableSet_fatCantorSet]
    simpa using volume_fatCantorSet_ne_top
  have hae_vol := Measure.ae_tendsto_setLAverage_ball volume hf_meas.aemeasurable hf_fin
  have hae_res : ∀ᵐ x ∂(volume.restrict fatCantorSet),
      x ∈ fatCantorSet ∧
        Tendsto (fun r : ℝ ↦ ⨍⁻ y in Metric.ball x r, f y ∂volume) (𝓝[>] (0 : ℝ)) (𝓝 (f x)) :=
    (ae_restrict_mem measurableSet_fatCantorSet).and (ae_restrict_of_ae hae_vol)
  rw [fatCantorBernoulliMeasure_eq_inv_volume_smul_restrict]
  refine Measure.ae_smul_measure ?_ _
  filter_upwards [hae_res] with x ⟨hxA, hx_lim⟩
  have hfx : f x = 1 := Set.indicator_of_mem hxA _
  rw [hfx] at hx_lim
  have hreal := (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp hx_lim
  rw [ENNReal.toReal_one] at hreal
  refine hreal.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  dsimp only [Function.comp_apply]
  rw [setLAverage_eq, setLIntegral_indicator measurableSet_fatCantorSet, lintegral_const,
    Measure.restrict_apply_univ, inter_comm]
  have hvol_ball : volume (Metric.ball x r) = ENNReal.ofReal (2 * r) := Real.volume_ball x r
  rw [ENNReal.toReal_div, one_mul, ← Measure.real, Measure.real, hvol_ball,
    ENNReal.toReal_ofReal (by linarith [mem_Ioi.mp hr])]

/-- For `fatCantorBernoulliMeasure`-almost every `x`, `fatCantorBernoulliMeasure` is regularly
varying at `x` with index `1`. -/
theorem ae_isRegularlyVaryingMeasureAt_fatCantorBernoulliMeasure :
    ∀ᵐ x ∂fatCantorBernoulliMeasure,
      IsRegularlyVaryingMeasureAt fatCantorBernoulliMeasure x 1 := by
  have hvol_pos : 0 < volume.real fatCantorSet := by
    linarith [eleven_div_twenty_lt_volume_real_fatCantorSet]
  have hball_eq : ∀ (x : ℝ) {r : ℝ}, 0 < r →
      fatCantorBernoulliMeasure.real (Metric.ball x r) =
        (volume.real fatCantorSet)⁻¹ * volume.real (fatCantorSet ∩ Metric.ball x r) := by
    intro x r _
    rw [fatCantorBernoulliMeasure_eq_inv_volume_smul_restrict, Measure.real,
      smul_apply, smul_eq_mul, Measure.restrict_apply' measurableSet_fatCantorSet,
      ENNReal.toReal_mul, ENNReal.toReal_inv, inter_comm]
    rfl
  filter_upwards [ae_tendsto_volume_real_fatCantorSet_inter_ball_div] with x hx
  have hnorm : Tendsto (fun r : ℝ ↦ fatCantorBernoulliMeasure.real (Metric.ball x r) / (2 * r))
      (𝓝[>] (0 : ℝ)) (𝓝 ((volume.real fatCantorSet)⁻¹)) := by
    have hmul := tendsto_const_nhds (x := (volume.real fatCantorSet)⁻¹).mul hx
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [hball_eq x hr]
    ring
  rw [isRegularlyVaryingMeasureAt_def]
  refine ⟨?_, fun b hb _ ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin,
      hnorm.eventually (lt_mem_nhds (inv_pos.mpr hvol_pos))] with r hr hpos_div
    have h2r : 0 < 2 * r := by linarith [mem_Ioi.mp hr]
    exact (div_pos_iff.mp hpos_div).elim (fun h ↦ h.1) (fun h ↦ absurd h.2 (not_lt.mpr h2r.le))
  · have hscale : Tendsto (fun r : ℝ ↦ b * r) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa using ((continuous_const_mul b).continuousAt (x := 0)).tendsto.mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr using mul_pos hb hr
    have hnum := hnorm.comp hscale
    have hdiv := (hnum.div hnorm (inv_ne_zero hvol_pos.ne')).const_mul b
    rw [div_self (inv_ne_zero hvol_pos.ne'), mul_one] at hdiv
    rw [Real.rpow_one]
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    dsimp only [Pi.div_apply, Function.comp_apply]
    have hr_ne : r ≠ 0 := hr.ne'
    have hb_ne : b ≠ 0 := hb.ne'
    field_simp [hr_ne, hb_ne]

/-- Almost-everywhere convergence of the dyadic ball-measure ratio
$R(r) = \mu_{\mathrm{fat}}(B_{r/2}(x)) / \mu_{\mathrm{fat}}(B_r(x)) \to 2^{-1}$. -/
theorem ae_tendsto_fatCantorBernoulliMeasure_ratio_half :
    ∀ᵐ x ∂fatCantorBernoulliMeasure,
      Tendsto (fun r : ℝ ↦
          fatCantorBernoulliMeasure.real (Metric.ball x (r / 2)) /
            fatCantorBernoulliMeasure.real (Metric.ball x r))
        (𝓝[>] (0 : ℝ)) (𝓝 (2⁻¹ : ℝ)) := by
  filter_upwards [ae_isRegularlyVaryingMeasureAt_fatCantorBernoulliMeasure] with x hx
  have h1 := hx.2 (1 / 2) (by norm_num) (by norm_num)
  simpa [div_eq_inv_mul] using h1

/-- For `fatCantorBernoulliMeasure`-almost every `x`, `fatCantorBernoulliMeasure` has local
dimension `1` at `x`. -/
theorem ae_hasLocalDimensionAt_fatCantorBernoulliMeasure :
    ∀ᵐ x ∂fatCantorBernoulliMeasure,
      HasLocalDimensionAt fatCantorBernoulliMeasure x 1 := by
  filter_upwards [ae_isRegularlyVaryingMeasureAt_fatCantorBernoulliMeasure] with x hx
  exact hasLocalDimensionAt_of_isRegularlyVaryingMeasureAt hx

/-- For `fatCantorBernoulliMeasure`-almost every `x`, the lower local dimension equals `1`. -/
theorem ae_lowerLocalDim_fatCantorBernoulliMeasure :
    ∀ᵐ x ∂fatCantorBernoulliMeasure,
      lowerLocalDim fatCantorBernoulliMeasure x = 1 := by
  filter_upwards [ae_hasLocalDimensionAt_fatCantorBernoulliMeasure] with x hdim
  exact lowerLocalDim_eq_of_hasLocalDimensionAt hdim

end BernoulliAndLocalDimension

end

end Papers.arxiv_2411_14297
