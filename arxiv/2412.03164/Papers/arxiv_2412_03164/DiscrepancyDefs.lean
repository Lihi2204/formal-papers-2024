module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josef Dick, Friedrich Pillichshammer,
   "Lebesgue constants for the Walsh system and the discrepancy of the van der Corput sequence",
   arXiv:2412.03164, https://arxiv.org/abs/2412.03164, DOI:
   https://doi.org/10.1007/s00013-024-02087-6. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Discrepancy.Basic
public import PaperLib.NumberTheory.Discrepancy.Sequence
public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.Digits

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Star Discrepancy, Weyl's Criterion, and the van der Corput Sequence

Defines the discrepancy function `seqDiscrepancyFun`, star discrepancy `seqStarDisc`,
non-normalized star discrepancy `nonnormStarDisc`, and the `0`-indexed van der Corput sequence
`vanDerCorput` on top of `NumberTheory.Discrepancy` (`linfStarDiscrepancy`, `seqStarDiscrepancy`,
`radicalInverse`) and `QMC.digit`/`QMC.realDigit`.

## Main declarations

- `Papers.«arxiv-2412.03164».seqDiscrepancyFun`,
  `Papers.«arxiv-2412.03164».nonnormStarDisc`, `Papers.«arxiv-2412.03164».seqStarDisc`.
- `Papers.«arxiv-2412.03164».isEquidistributedModOne_iff_tendsto_seqStarDisc`,
  `Papers.«arxiv-2412.03164».isUniformlyDistributed_Ico_iff_tendsto_seqStarDisc`: Weyl's criterion.
- `Papers.«arxiv-2412.03164».vanDerCorput`,
  `Papers.«arxiv-2412.03164».vanDerCorputStarDisc`,
  `Papers.«arxiv-2412.03164».vanDerCorputNonnormDisc`.
- `Papers.«arxiv-2412.03164».vanDerCorput_eq_sum_digits`,
  `Papers.«arxiv-2412.03164».realDigit_vanDerCorput`,
  `Papers.«arxiv-2412.03164».vanDerCorput_add_mul_pow`,
  `Papers.«arxiv-2412.03164».vanDerCorput_sum_two_pow`,
  `Papers.«arxiv-2412.03164».revBinary`.

## Source correspondence

- `main.tex` (`arXiv:2412.03164`), paragraphs
  "Star discrepancy" (L100-101) and "Star discrepancy of the van der Corput sequence" (L103-116).
-/

public section

namespace Papers.arxiv_2412_03164

open MeasureTheory Set Filter
open scoped BigOperators Topology

/-! ### 1. Discrepancy Function, Star Discrepancy, and Weyl's Criterion -/

/-- `0`-indexed `n`-point prefix `Fin n → Fin 1 → ℝ` associated to a real sequence `X : ℕ → ℝ`. -/
def seqPrefix0 (X : ℕ → ℝ) (n : ℕ) : Fin n → Fin 1 → ℝ :=
  fun k _ ↦ X k.val

/-- Definitional equality for `seqPrefix0`. -/
theorem seqPrefix0_def (X : ℕ → ℝ) (n : ℕ) : seqPrefix0 X n = fun k _ ↦ X k.val := by rfl

@[simp]
theorem seqPrefix0_apply (X : ℕ → ℝ) (n : ℕ) (k : Fin n) (i : Fin 1) :
    seqPrefix0 X n k i = X k.val := by rfl

/-- `1`-indexed lift of a `0`-indexed sequence `X : ℕ → ℝ` so that
`NumberTheory.Discrepancy.seqPrefix (seqPrefix1 X) n = seqPrefix0 X n`. -/
def seqPrefix1 (X : ℕ → ℝ) : ℕ → Fin 1 → ℝ :=
  fun j _ ↦ X (j - 1)

/-- Definitional equality for `seqPrefix1`. -/
theorem seqPrefix1_def (X : ℕ → ℝ) : seqPrefix1 X = fun j _ ↦ X (j - 1) := by rfl

@[simp]
theorem seqPrefix_seqPrefix1 (X : ℕ → ℝ) (n : ℕ) :
    NumberTheory.Discrepancy.seqPrefix (seqPrefix1 X) n = seqPrefix0 X n := by rfl

/-- The `n`-th discrepancy function `Δ_{X, n}(t)` of a sequence `X` on `[0, 1]`, normalized by
`1 / n` (and totalized to `0` at `n = 0`). -/
noncomputable def seqDiscrepancyFun (X : ℕ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  NumberTheory.Discrepancy.localDiscrepancy (seqPrefix0 X n)
    (NumberTheory.Discrepancy.axisBox 0 (fun _ : Fin 1 ↦ t)) / (n : ℝ)

/-- Definitional equality for `seqDiscrepancyFun`. -/
theorem seqDiscrepancyFun_def (X : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    seqDiscrepancyFun X n t =
      NumberTheory.Discrepancy.localDiscrepancy (seqPrefix0 X n)
        (NumberTheory.Discrepancy.axisBox 0 (fun _ : Fin 1 ↦ t)) / (n : ℝ) := by
  rfl

@[simp]
theorem seqDiscrepancyFun_zero (X : ℕ → ℝ) (t : ℝ) : seqDiscrepancyFun X 0 t = 0 := by
  simp [seqDiscrepancyFun_def]

theorem pointCount_seqPrefix0_axisBox_zero (X : ℕ → ℝ) (n : ℕ) (t : ℝ)
    [DecidablePred fun k : ℕ ↦ X k ∈ Set.Ico 0 t] :
    NumberTheory.Discrepancy.pointCount (seqPrefix0 X n)
        (NumberTheory.Discrepancy.axisBox 0 (fun _ : Fin 1 ↦ t)) =
      ((Finset.range n).filter fun k ↦ X k ∈ Set.Ico 0 t).card := by
  classical
  rw [NumberTheory.Discrepancy.pointCount_eq_card_filter]
  refine Finset.card_bij (fun (k : Fin n) _ ↦ k.val)
    (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h) (fun m hm ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      NumberTheory.Discrepancy.mem_axisBox, Pi.zero_apply, seqPrefix0_apply] at hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr k.isLt, hk 0⟩
  · rw [Finset.mem_filter, Finset.mem_range] at hm
    refine ⟨⟨m, hm.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      NumberTheory.Discrepancy.mem_axisBox.mpr fun _ ↦ hm.2⟩, rfl⟩

theorem seqDiscrepancyFun_eq (X : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 ≤ t)
    [DecidablePred fun k : ℕ ↦ X k ∈ Set.Ico 0 t] :
    seqDiscrepancyFun X n t =
      (((Finset.range n).filter fun k ↦ X k ∈ Set.Ico 0 t).card : ℝ) / (n : ℝ) - t := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [seqDiscrepancyFun_def, NumberTheory.Discrepancy.localDiscrepancy_def,
    pointCount_seqPrefix0_axisBox_zero,
    NumberTheory.Discrepancy.volume_real_axisBox_zero (fun _ ↦ ht),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one,
    sub_div, mul_div_cancel_left₀ _ hn0]

/-- Non-normalized star discrepancy `n * D_n^*(X)` of the initial `n` terms of `X`. -/
noncomputable def nonnormStarDisc (X : ℕ → ℝ) (n : ℕ) : ℝ :=
  NumberTheory.Discrepancy.linfStarDiscrepancy (seqPrefix0 X n)

/-- Definitional equality for `nonnormStarDisc`. -/
theorem nonnormStarDisc_def (X : ℕ → ℝ) (n : ℕ) :
    nonnormStarDisc X n = NumberTheory.Discrepancy.linfStarDiscrepancy (seqPrefix0 X n) := by
  rfl

/-- Normalized star discrepancy `D_n^*(X) = sup_{t ∈ [0, 1]} |Δ_{X, n}(t)|`. -/
noncomputable def seqStarDisc (X : ℕ → ℝ) (n : ℕ) : ℝ :=
  nonnormStarDisc X n / (n : ℝ)

/-- Definitional equality for `seqStarDisc`. -/
theorem seqStarDisc_def (X : ℕ → ℝ) (n : ℕ) :
    seqStarDisc X n = nonnormStarDisc X n / (n : ℝ) := by
  rfl

@[simp]
theorem nonnormStarDisc_zero (X : ℕ → ℝ) : nonnormStarDisc X 0 = 0 := by
  rw [nonnormStarDisc_def]
  refine le_antisymm ?_ (NumberTheory.Discrepancy.linfStarDiscrepancy_nonneg _)
  simpa using NumberTheory.Discrepancy.linfStarDiscrepancy_le_card (seqPrefix0 X 0)

@[simp]
theorem seqStarDisc_zero (X : ℕ → ℝ) : seqStarDisc X 0 = 0 := by
  simp [seqStarDisc_def]

theorem nonnormStarDisc_nonneg (X : ℕ → ℝ) (n : ℕ) : 0 ≤ nonnormStarDisc X n :=
  NumberTheory.Discrepancy.linfStarDiscrepancy_nonneg _

theorem seqStarDisc_nonneg (X : ℕ → ℝ) (n : ℕ) : 0 ≤ seqStarDisc X n :=
  div_nonneg (nonnormStarDisc_nonneg X n) (Nat.cast_nonneg n)

theorem seqStarDisc_eq_seqStarDiscrepancy (X : ℕ → ℝ) (n : ℕ) :
    seqStarDisc X n = NumberTheory.Discrepancy.seqStarDiscrepancy (seqPrefix1 X) n := by
  rw [seqStarDisc_def, nonnormStarDisc_def, NumberTheory.Discrepancy.seqStarDiscrepancy_def,
    seqPrefix_seqPrefix1]

theorem nonnormStarDisc_eq_mul_seqStarDisc (X : ℕ → ℝ) (n : ℕ) :
    nonnormStarDisc X n = (n : ℝ) * seqStarDisc X n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [seqStarDisc_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn)]

theorem nonnormStarDisc_eq_sSup (X : ℕ → ℝ) (n : ℕ)
    [∀ t, DecidablePred fun k : ℕ ↦ X k ∈ Set.Ico 0 t] :
    nonnormStarDisc X n =
      sSup ((fun t : ℝ ↦
        |(((Finset.range n).filter fun k ↦ X k ∈ Set.Ico 0 t).card : ℝ) - (n : ℝ) * t|) ''
          Set.Icc (0 : ℝ) 1) := by
  rw [nonnormStarDisc_def, NumberTheory.Discrepancy.linfStarDiscrepancy_def]
  congr 1
  ext r
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t 0, ⟨ht.1 0, ht.2 0⟩, ?_⟩
    dsimp only
    have ht_eq : t = fun _ : Fin 1 ↦ t 0 := funext fun i ↦ congrArg t (Subsingleton.elim i 0)
    conv_rhs => rw [ht_eq]
    rw [NumberTheory.Discrepancy.localDiscrepancy_def, pointCount_seqPrefix0_axisBox_zero,
      NumberTheory.Discrepancy.volume_real_axisBox_zero (fun _ ↦ ht.1 0)]
    simp
  · rintro ⟨t, ht, rfl⟩
    refine ⟨fun _ : Fin 1 ↦ t, ⟨fun _ ↦ ht.1, fun _ ↦ ht.2⟩, ?_⟩
    dsimp only
    rw [NumberTheory.Discrepancy.localDiscrepancy_def, pointCount_seqPrefix0_axisBox_zero,
      NumberTheory.Discrepancy.volume_real_axisBox_zero (fun _ ↦ ht.1)]
    simp

theorem seqStarDisc_eq_sSup (X : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    seqStarDisc X n =
      sSup ((fun t : ℝ ↦ |seqDiscrepancyFun X n t|) '' Set.Icc (0 : ℝ) 1) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have heq : (fun t : ℝ ↦ |seqDiscrepancyFun X n t|) '' Set.Icc (0 : ℝ) 1 =
      (fun r : ℝ ↦ r / (n : ℝ)) ''
        ((fun t : ℝ ↦
          |(((Finset.range n).filter fun k ↦ X k ∈ Set.Ico 0 t).card : ℝ) - (n : ℝ) * t|) ''
            Set.Icc (0 : ℝ) 1) := by
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨|(((Finset.range n).filter fun k ↦ X k ∈ Set.Ico 0 t).card : ℝ) - (n : ℝ) * t|,
        ⟨t, ht, rfl⟩, ?_⟩
      dsimp only
      have hsub : (((Finset.range n).filter fun k ↦ X k ∈ Set.Ico 0 t).card : ℝ) / (n : ℝ) - t =
          ((((Finset.range n).filter fun k ↦ X k ∈ Set.Ico 0 t).card : ℝ) - (n : ℝ) * t) /
            (n : ℝ) := by
        field_simp [hn_pos.ne']
      rw [seqDiscrepancyFun_eq X hn ht.1, hsub, abs_div, abs_of_pos hn_pos]
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      refine ⟨t, ht, ?_⟩
      dsimp only
      have hsub : (((Finset.range n).filter fun k ↦ X k ∈ Set.Ico 0 t).card : ℝ) / (n : ℝ) - t =
          ((((Finset.range n).filter fun k ↦ X k ∈ Set.Ico 0 t).card : ℝ) - (n : ℝ) * t) /
            (n : ℝ) := by
        field_simp [hn_pos.ne']
      rw [seqDiscrepancyFun_eq X hn ht.1, hsub, abs_div, abs_of_pos hn_pos]
  rw [seqStarDisc_def, nonnormStarDisc_eq_sSup, heq]
  have hne : ((fun t : ℝ ↦
      |(((Finset.range n).filter fun k ↦ X k ∈ Set.Ico 0 t).card : ℝ) - (n : ℝ) * t|) ''
        Set.Icc (0 : ℝ) 1).Nonempty :=
    ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩
  have hbdd : BddAbove ((fun t : ℝ ↦
      |(((Finset.range n).filter fun k ↦ X k ∈ Set.Ico 0 t).card : ℝ) - (n : ℝ) * t|) ''
        Set.Icc (0 : ℝ) 1) := by
    refine ⟨(n : ℝ), ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have h0 : (0 : ℝ) ≤ (((Finset.range n).filter fun k ↦ X k ∈ Set.Ico 0 t).card : ℝ) :=
      Nat.cast_nonneg _
    have h1 : (((Finset.range n).filter fun k ↦ X k ∈ Set.Ico 0 t).card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Finset.card_filter_le (Finset.range n) _).trans (by simp)
    rw [abs_le]
    constructor <;> nlinarith [ht.1, ht.2]
  have hmono : Monotone fun r : ℝ ↦ r / (n : ℝ) :=
    fun a b hab ↦ div_le_div_of_nonneg_right hab hn_pos.le
  have hcont : Continuous fun r : ℝ ↦ r / (n : ℝ) := by fun_prop
  exact Monotone.map_csSup_of_continuousAt (f := fun r : ℝ ↦ r / (n : ℝ))
    hcont.continuousAt hmono hne hbdd

/-- Weyl's criterion (`Real.IsEquidistributedModOne` form): a sequence `X : ℕ → ℝ` in `[0, 1)` is
equidistributed modulo `1` if and only if `D_n^*(X) → 0`. -/
theorem isEquidistributedModOne_iff_tendsto_seqStarDisc {X : ℕ → ℝ}
    (hX : ∀ k, X k ∈ Set.Ico (0 : ℝ) 1) :
    Real.IsEquidistributedModOne X ↔
      Filter.Tendsto (seqStarDisc X) Filter.atTop (nhds 0) := by
  have hfract : (fun j (_ : Fin 1) ↦ Int.fract (seqPrefix1 X j 0)) = seqPrefix1 X := by
    ext j i
    rw [seqPrefix1_def, Int.fract_eq_self.mpr (hX (j - 1))]
  have hshift : Real.IsEquidistributedModOne X ↔
      Real.IsEquidistributedModOne (fun j ↦ seqPrefix1 X j 0) := by
    have h1 : Real.IsEquidistributedModOne (fun j ↦ seqPrefix1 X (j + 1) 0) ↔
        Real.IsEquidistributedModOne (fun j ↦ seqPrefix1 X j 0) :=
      Real.isEquidistributedModOne_shift_iff (s := fun j ↦ seqPrefix1 X j 0) 1
    have h2 : (fun j ↦ seqPrefix1 X (j + 1) 0) = X := by
      ext j; simp [seqPrefix1_def]
    rwa [h2] at h1
  have hcube : Real.IsEquidistributedModOne (fun j ↦ seqPrefix1 X j 0) ↔
      NumberTheory.Discrepancy.IsUniformlyDistributedCube (seqPrefix1 X) := by
    have hc := NumberTheory.Discrepancy.isUniformlyDistributedCube_finOne_fract_iff
      (fun j ↦ seqPrefix1 X j 0)
    rw [hfract] at hc
    exact hc.symm
  have hseq : seqStarDisc X = NumberTheory.Discrepancy.seqStarDiscrepancy (seqPrefix1 X) :=
    funext fun n ↦ seqStarDisc_eq_seqStarDiscrepancy X n
  rw [hshift, hcube, hseq,
    NumberTheory.Discrepancy.isUniformlyDistributedCube_iff_tendsto_seqStarDiscrepancy]

/-- Weyl's criterion (`Finset.range` `[a, b)` form): for `X : ℕ → ℝ` in `[0, 1)`, the asymptotic
frequency of `{k < n : X k ∈ [a, b)}` equals `b - a` for all `0 ≤ a ≤ b ≤ 1` if and only if
`D_n^*(X) → 0`. -/
theorem isUniformlyDistributed_Ico_iff_tendsto_seqStarDisc {X : ℕ → ℝ}
    (hX : ∀ k, X k ∈ Set.Ico (0 : ℝ) 1)
    [∀ (a b : ℝ), DecidablePred fun k : ℕ ↦ X k ∈ Set.Ico a b] :
    (∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      Filter.Tendsto
        (fun n : ℕ ↦ (((Finset.range n).filter fun k ↦ X k ∈ Set.Ico a b).card : ℝ) / (n : ℝ))
        Filter.atTop (nhds (b - a))) ↔
      Filter.Tendsto (seqStarDisc X) Filter.atTop (nhds 0) := by
  have hshift : Real.IsEquidistributedModOne X ↔
      Real.IsEquidistributedModOne (fun j ↦ X (j - 1)) := by
    have h1 := Real.isEquidistributedModOne_shift_iff (s := fun j ↦ X (j - 1)) 1
    have h2 : (fun j ↦ X (j + 1 - 1)) = X := rfl
    rwa [h2] at h1
  have hfract : (fun j (_ : Fin 1) ↦ Int.fract (X (j - 1))) = seqPrefix1 X := by
    ext j _; exact Int.fract_eq_self.mpr (hX (j - 1))
  have hcube : Real.IsEquidistributedModOne (fun j ↦ X (j - 1)) ↔
      NumberTheory.Discrepancy.IsUniformlyDistributedCube (seqPrefix1 X) := by
    have hc := NumberTheory.Discrepancy.isUniformlyDistributedCube_finOne_fract_iff
      (fun j ↦ X (j - 1))
    rw [hfract] at hc
    exact hc.symm
  rw [← isEquidistributedModOne_iff_tendsto_seqStarDisc hX, hshift, hcube,
    NumberTheory.Discrepancy.isUniformlyDistributedCube_iff]
  constructor
  · intro h x hx y hy hxy
    have hx_eq : x = fun _ ↦ x 0 := funext fun i ↦ congrArg x (Subsingleton.elim i 0)
    have hy_eq : y = fun _ ↦ y 0 := funext fun i ↦ congrArg y (Subsingleton.elim i 0)
    rw [hx_eq, hy_eq, NumberTheory.Discrepancy.volume_real_axisBox (fun _ ↦ hxy 0),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one]
    have hcard : ∀ n : ℕ,
        (NumberTheory.Discrepancy.pointCount (NumberTheory.Discrepancy.seqPrefix (seqPrefix1 X) n)
          (NumberTheory.Discrepancy.axisBox (fun _ : Fin 1 ↦ x 0) (fun _ : Fin 1 ↦ y 0))) =
        ((Finset.range n).filter fun k ↦ X k ∈ Set.Ico (x 0) (y 0)).card := fun n ↦ by
      classical
      rw [seqPrefix_seqPrefix1, NumberTheory.Discrepancy.pointCount_eq_card_filter]
      refine Finset.card_bij (fun (k : Fin n) _ ↦ k.val)
        (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h) (fun m hm ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          NumberTheory.Discrepancy.mem_axisBox, seqPrefix0_apply] at hk
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr k.isLt, hk 0⟩
      · rw [Finset.mem_filter, Finset.mem_range] at hm
        refine ⟨⟨m, hm.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          NumberTheory.Discrepancy.mem_axisBox.mpr fun _ ↦ hm.2⟩, rfl⟩
    simp_rw [hcard]
    exact h (x 0) (y 0) (hx.1 0) (hxy 0) (hy.2 0)
  · intro h a b ha hab hb
    have hbox := h (fun _ ↦ a) ⟨fun _ ↦ ha, fun _ ↦ hab.trans hb⟩
      (fun _ ↦ b) ⟨fun _ ↦ ha.trans hab, fun _ ↦ hb⟩ (fun _ ↦ hab)
    rw [NumberTheory.Discrepancy.volume_real_axisBox (fun _ ↦ hab),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one] at hbox
    refine hbox.congr fun n ↦ ?_
    classical
    rw [seqPrefix_seqPrefix1, NumberTheory.Discrepancy.pointCount_eq_card_filter]
    congr 2
    refine Finset.card_bij (fun (k : Fin n) _ ↦ k.val)
      (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h) (fun m hm ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        NumberTheory.Discrepancy.mem_axisBox, seqPrefix0_apply] at hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr k.isLt, hk 0⟩
    · rw [Finset.mem_filter, Finset.mem_range] at hm
      refine ⟨⟨m, hm.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        NumberTheory.Discrepancy.mem_axisBox.mpr fun _ ↦ hm.2⟩, rfl⟩

/-! ### 2. The van der Corput Sequence and Binary Digit Formulas -/

/-- The `k`-th term `y_k` (`0`-indexed) of the van der Corput sequence, realized as
`NumberTheory.Discrepancy.radicalInverse 2 k`. -/
noncomputable def vanDerCorput (k : ℕ) : ℝ :=
  NumberTheory.Discrepancy.radicalInverse 2 k

/-- Definitional equality for `vanDerCorput`. -/
theorem vanDerCorput_def (k : ℕ) :
    vanDerCorput k = NumberTheory.Discrepancy.radicalInverse 2 k := by
  rfl

@[simp]
theorem vanDerCorput_zero : vanDerCorput 0 = 0 := by
  simp [vanDerCorput_def]

theorem vanDerCorput_mem_Ico (k : ℕ) : vanDerCorput k ∈ Set.Ico (0 : ℝ) 1 :=
  NumberTheory.Discrepancy.radicalInverse_mem_Ico 2 k

theorem vanDerCorput_nonneg (k : ℕ) : 0 ≤ vanDerCorput k :=
  (vanDerCorput_mem_Ico k).1

theorem vanDerCorput_lt_one (k : ℕ) : vanDerCorput k < 1 :=
  (vanDerCorput_mem_Ico k).2

theorem vanDerCorput_rec (k : ℕ) :
    vanDerCorput k = (((k % 2 : ℕ) : ℝ) + vanDerCorput (k / 2)) / 2 := by
  rw [vanDerCorput_def, vanDerCorput_def, NumberTheory.Discrepancy.radicalInverse_rec one_lt_two]
  norm_num

theorem vanDerCorput_two_mul (k : ℕ) : vanDerCorput (2 * k) = vanDerCorput k / 2 := by
  rw [vanDerCorput_rec, Nat.mul_mod_right, Nat.cast_zero, zero_add,
    Nat.mul_div_right k two_pos]

theorem vanDerCorput_two_mul_add_one (k : ℕ) :
    vanDerCorput (2 * k + 1) = (1 + vanDerCorput k) / 2 := by
  rw [vanDerCorput_rec, Nat.mul_add_mod, Nat.mod_eq_of_lt one_lt_two, Nat.cast_one,
    Nat.mul_add_div two_pos, show 1 / 2 = 0 by omega, add_zero]

/-- Exact finite binary-digit sum for `vanDerCorput k` whenever `k < 2 ^ M`. -/
theorem vanDerCorput_eq_sum_digits {k M : ℕ} (hk : k < 2 ^ M) :
    vanDerCorput k = ∑ j ∈ Finset.range M, (QMC.digit 2 k j : ℝ) / (2 : ℝ) ^ (j + 1) := by
  induction M generalizing k with
  | zero =>
    have hk0 : k = 0 := by simpa using hk
    subst hk0
    simp
  | succ M ih =>
    have hk2 : k / 2 < 2 ^ M := (Nat.div_lt_iff_lt_mul two_pos).mpr (by simpa [pow_succ] using hk)
    rw [Finset.sum_range_succ', vanDerCorput_rec, ih hk2, add_div]
    have h0 : (QMC.digit 2 k 0 : ℝ) / (2 : ℝ) ^ (0 + 1) = ((k % 2 : ℕ) : ℝ) / 2 := by
      simp [QMC.digit_def]
    rw [h0, Finset.sum_div]
    have hshift : ∀ j : ℕ, (QMC.digit 2 (k / 2) j : ℝ) / (2 : ℝ) ^ (j + 1) / 2 =
        (QMC.digit 2 k (j + 1) : ℝ) / (2 : ℝ) ^ (j + 1 + 1) := fun j ↦ by
      simp only [QMC.digit_def, pow_succ, Nat.div_div_eq_div_mul, div_div,
        Nat.mul_comm 2 (2 ^ j)]
    simp_rw [hshift]
    ring

/-- Every fractional binary digit of `vanDerCorput k` equals the corresponding binary digit of
`k`: `realDigit 2 (vanDerCorput k) a = digit 2 k a`. -/
theorem realDigit_vanDerCorput (k a : ℕ) :
    QMC.realDigit 2 (vanDerCorput k) a = QMC.digit 2 k a := by
  let M : ℕ := max (QMC.digitLen 2 k) (a + 1)
  have hk_lt : k < 2 ^ M :=
    (QMC.lt_pow_digitLen one_lt_two).trans_le (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))
  rw [vanDerCorput_eq_sum_digits hk_lt]
  exact QMC.realDigit_sum_b_adic one_lt_two (QMC.digit 2 k)
    (fun j _ ↦ QMC.digit_lt two_pos k j)
    (fun j hj ↦ QMC.digit_eq_zero_of_ge_digitLen one_lt_two ((le_max_left _ _).trans hj)) a

/-- Block-splitting identity for the van der Corput sequence: for `k < 2 ^ m`,
`y_{q * 2^m + k} = y_k + y_q / 2^m`. -/
theorem vanDerCorput_add_mul_pow {m k : ℕ} (hk : k < 2 ^ m) (q : ℕ) :
    vanDerCorput (q * 2 ^ m + k) = vanDerCorput k + vanDerCorput q / (2 : ℝ) ^ m := by
  let M : ℕ := m + QMC.digitLen 2 q + 1
  have hq_lt : q < 2 ^ (M - m) :=
    (QMC.lt_pow_digitLen one_lt_two).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hsum_lt : q * 2 ^ m + k < 2 ^ M := by
    calc q * 2 ^ m + k < (q + 1) * 2 ^ m := by nlinarith
      _ ≤ 2 ^ (M - m) * 2 ^ m := Nat.mul_le_mul_right _ hq_lt
      _ = 2 ^ M := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
  rw [vanDerCorput_eq_sum_digits hsum_lt,
    vanDerCorput_eq_sum_digits (M := M)
      (hk.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))),
    vanDerCorput_eq_sum_digits hq_lt]
  have hsplit : Finset.range M = Finset.range m ∪ Finset.Ico m M := by
    ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range m) (Finset.Ico m M) :=
    Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
      simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2; omega
  conv_lhs => rw [hsplit, Finset.sum_union hdisj]
  rw [Finset.sum_div]
  have hlo : ∑ j ∈ Finset.range m, (QMC.digit 2 (q * 2 ^ m + k) j : ℝ) / (2 : ℝ) ^ (j + 1) =
      ∑ j ∈ Finset.range M, (QMC.digit 2 k j : ℝ) / (2 : ℝ) ^ (j + 1) := by
    have hm_sub : ∑ j ∈ Finset.range M, (QMC.digit 2 k j : ℝ) / (2 : ℝ) ^ (j + 1) =
        ∑ j ∈ Finset.range m, (QMC.digit 2 k j : ℝ) / (2 : ℝ) ^ (j + 1) := by
      have hzero : ∑ j ∈ Finset.Ico m M, (QMC.digit 2 k j : ℝ) / (2 : ℝ) ^ (j + 1) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj_ge : m ≤ j := (Finset.mem_Ico.mp hj).1
        rw [QMC.digit_eq_zero_of_lt (hk.trans_le (Nat.pow_le_pow_right (by norm_num) hj_ge)),
          Nat.cast_zero, zero_div]
      rw [hsplit, Finset.sum_union hdisj, hzero, add_zero]
    rw [hm_sub]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [QMC.digit_mul_pow_add hk]
    split_ifs with h
    · rfl
    · exact absurd (Finset.mem_range.mp hj) h
  have hhi : ∑ j ∈ Finset.Ico m M, (QMC.digit 2 (q * 2 ^ m + k) j : ℝ) / (2 : ℝ) ^ (j + 1) =
      ∑ j ∈ Finset.range (M - m), (QMC.digit 2 q j : ℝ) / (2 : ℝ) ^ (j + 1) / (2 : ℝ) ^ m := by
    refine Finset.sum_nbij (fun j ↦ j - m) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega
    · intro j₁ hj₁ j₂ hj₂ h
      simp only [Finset.mem_coe, Finset.mem_Ico] at hj₁ hj₂
      dsimp at h; omega
    · intro r hr
      simp only [Finset.mem_coe, Finset.mem_range] at hr
      exact ⟨r + m, by simp only [Finset.mem_coe, Finset.mem_Ico]; omega, by dsimp; omega⟩
    · intro j hj
      rw [Finset.mem_Ico] at hj
      rw [QMC.digit_mul_pow_add hk]
      split_ifs with h
      · exact absurd h (not_lt.mpr hj.1)
      · have hpow : (2 : ℝ) ^ (j + 1) = (2 : ℝ) ^ (j - m + 1) * (2 : ℝ) ^ m := by
          rw [← pow_add]; congr 1; omega
        rw [hpow, div_div]
  rw [hlo, hhi]

/-- Exact binary-weight sum for `vanDerCorput` at a sum of distinct powers of two. -/
theorem vanDerCorput_sum_two_pow (s : Finset ℕ) :
    vanDerCorput (∑ a ∈ s, 2 ^ a) = ∑ a ∈ s, (1 : ℝ) / (2 : ℝ) ^ (a + 1) := by
  let M : ℕ := s.sup id + 1
  have hsum_lt : ∑ a ∈ s, 2 ^ a < 2 ^ M := by
    calc ∑ a ∈ s, 2 ^ a ≤ ∑ a ∈ Finset.range M, 2 ^ a := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ Nat.zero_le _)
          intro a ha
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) ha))
      _ = 2 ^ M - 1 := by
          have h := Nat.geomSum_eq (by norm_num : 2 ≤ 2) M
          simpa using h
      _ < 2 ^ M := Nat.sub_lt (by positivity) one_pos
  rw [vanDerCorput_eq_sum_digits hsum_lt]
  have hs_sub : s ⊆ Finset.range M := fun a ha ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) ha))
  have hdig : ∀ j ∈ Finset.range M, QMC.digit 2 (∑ a ∈ s, 2 ^ a) j = if j ∈ s then 1 else 0 := by
    intro j hj
    let g : ℕ → ℕ := fun a ↦ if a ∈ s then 1 else 0
    have hsum_eq : ∑ a ∈ s, 2 ^ a = ∑ a ∈ Finset.range M, g a * 2 ^ a := by
      rw [← Finset.sum_subset hs_sub]
      · refine Finset.sum_congr rfl fun a ha ↦ by simp [g, ha]
      · intro a _ han; simp [g, han]
    rw [hsum_eq, QMC.digit_sum_mul_pow two_pos (m := M)
      (fun a _ ↦ by dsimp [g]; split_ifs <;> norm_num) (Finset.mem_range.mp hj)]
  rw [← Finset.sum_subset hs_sub]
  · refine Finset.sum_congr rfl fun j hj ↦ by simp [hdig j (hs_sub hj), hj]
  · intro j hj hjn; simp [hdig j hj, hjn]

/-- `m`-bit digit reversal of a nonnegative integer `k`:
`revBinary m k = ∑ j < m, k_j * 2 ^ (m - 1 - j)`. -/
def revBinary (m k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range m, QMC.digit 2 k j * 2 ^ (m - 1 - j)

/-- Definitional equality for `revBinary`. -/
theorem revBinary_def (m k : ℕ) :
    revBinary m k = ∑ j ∈ Finset.range m, QMC.digit 2 k j * 2 ^ (m - 1 - j) := by
  rfl

theorem revBinary_lt (m k : ℕ) : revBinary m k < 2 ^ m := by
  let g : ℕ → ℕ := fun j ↦ QMC.digit 2 k (m - 1 - j)
  have hsum : revBinary m k = ∑ j ∈ Finset.range m, g j * 2 ^ j := by
    rw [revBinary_def]
    refine Finset.sum_nbij (fun j ↦ m - 1 - j) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
    · intro j₁ hj₁ j₂ hj₂ h
      simp only [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
      dsimp at h; omega
    · intro a ha
      simp only [Finset.mem_coe, Finset.mem_range] at ha
      exact ⟨m - 1 - a, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp; omega⟩
    · intro j hj
      simp only [Finset.mem_range] at hj
      dsimp [g]; rw [show m - 1 - (m - 1 - j) = j by omega]
  rw [hsum]
  exact QMC.sum_lt_pow_of_digits_lt two_pos fun j _ ↦ QMC.digit_lt two_pos k _

theorem digit_revBinary {m k a : ℕ} (ha : a < m) :
    QMC.digit 2 (revBinary m k) a = QMC.digit 2 k (m - 1 - a) := by
  let g : ℕ → ℕ := fun j ↦ QMC.digit 2 k (m - 1 - j)
  have hsum : revBinary m k = ∑ j ∈ Finset.range m, g j * 2 ^ j := by
    rw [revBinary_def]
    refine Finset.sum_nbij (fun j ↦ m - 1 - j) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
    · intro j₁ hj₁ j₂ hj₂ h
      simp only [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
      dsimp at h; omega
    · intro b hb
      simp only [Finset.mem_coe, Finset.mem_range] at hb
      exact ⟨m - 1 - b, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp; omega⟩
    · intro j hj
      simp only [Finset.mem_range] at hj
      dsimp [g]; rw [show m - 1 - (m - 1 - j) = j by omega]
  rw [hsum]
  exact QMC.digit_sum_mul_pow two_pos (fun j _ ↦ QMC.digit_lt two_pos k _) ha

theorem revBinary_revBinary {m k : ℕ} (hk : k < 2 ^ m) :
    revBinary m (revBinary m k) = k := by
  refine QMC.nat_eq_of_digit_eq (b := 2) one_lt_two fun j ↦ ?_
  by_cases hj : j < m
  · rw [digit_revBinary hj, digit_revBinary (by omega), show m - 1 - (m - 1 - j) = j by omega]
  · push Not at hj
    rw [QMC.digit_eq_zero_of_lt
        ((revBinary_lt m _).trans_le (Nat.pow_le_pow_right (by norm_num) hj)),
      QMC.digit_eq_zero_of_lt (hk.trans_le (Nat.pow_le_pow_right (by norm_num) hj))]

theorem bijOn_revBinary (m : ℕ) :
    Set.BijOn (revBinary m) (Finset.range (2 ^ m) : Set ℕ) (Finset.range (2 ^ m) : Set ℕ) := by
  refine ⟨fun k _ ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr (revBinary_lt m k)), ?_, ?_⟩
  · intro k₁ hk₁ k₂ hk₂ heq
    rw [← revBinary_revBinary (Finset.mem_range.mp hk₁),
      ← revBinary_revBinary (Finset.mem_range.mp hk₂), heq]
  · intro r hr
    refine ⟨revBinary m r, Finset.mem_coe.mpr (Finset.mem_range.mpr (revBinary_lt m r)),
      revBinary_revBinary (Finset.mem_range.mp hr)⟩

/-- For `k < 2 ^ m`, the van der Corput point `y_k` equals `(revBinary m k) / 2 ^ m`. -/
theorem vanDerCorput_lt_pow_eq_div_revBinary {m k : ℕ} (hk : k < 2 ^ m) :
    vanDerCorput k = (revBinary m k : ℝ) / (2 : ℝ) ^ m := by
  rw [vanDerCorput_eq_sum_digits hk, revBinary_def, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hpow : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - 1 - j) * (2 : ℝ) ^ (j + 1) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow]
  field_simp

/-- Non-normalized star discrepancy `d_n = n * D_n^*(Y^{vdC})` of the first `n` terms of the
van der Corput sequence. -/
noncomputable def vanDerCorputNonnormDisc (n : ℕ) : ℝ :=
  nonnormStarDisc vanDerCorput n

/-- Normalized star discrepancy `D_n^*(Y^{vdC})` of the first `n` terms of the van der Corput
sequence. -/
noncomputable def vanDerCorputStarDisc (n : ℕ) : ℝ :=
  seqStarDisc vanDerCorput n

/-- Definitional equality for `vanDerCorputNonnormDisc`. -/
theorem vanDerCorputNonnormDisc_def (n : ℕ) :
    vanDerCorputNonnormDisc n = nonnormStarDisc vanDerCorput n := by rfl

/-- Definitional equality for `vanDerCorputStarDisc`. -/
theorem vanDerCorputStarDisc_def (n : ℕ) :
    vanDerCorputStarDisc n = seqStarDisc vanDerCorput n := by rfl

@[simp]
theorem vanDerCorputNonnormDisc_zero : vanDerCorputNonnormDisc 0 = 0 := by
  simp [vanDerCorputNonnormDisc_def]

@[simp]
theorem vanDerCorputStarDisc_zero : vanDerCorputStarDisc 0 = 0 := by
  simp [vanDerCorputStarDisc_def]

theorem vanDerCorputNonnormDisc_eq_mul_starDisc (n : ℕ) :
    vanDerCorputNonnormDisc n = (n : ℝ) * vanDerCorputStarDisc n :=
  nonnormStarDisc_eq_mul_seqStarDisc vanDerCorput n

theorem vanDerCorput_isEquidistributed : Real.IsEquidistributedModOne vanDerCorput := by
  have hhalton : NumberTheory.Discrepancy.IsUniformlyDistributedCube
      (NumberTheory.Discrepancy.haltonSeq 1) :=
    NumberTheory.Discrepancy.isUniformlyDistributedCube_haltonSeq 1
  rw [NumberTheory.Discrepancy.isUniformlyDistributedCube_iff_tendsto_seqStarDiscrepancy] at hhalton
  have heq : NumberTheory.Discrepancy.seqStarDiscrepancy (NumberTheory.Discrepancy.haltonSeq 1) =
      seqStarDisc (fun k ↦ vanDerCorput (k + 1)) := by
    ext n
    rw [seqStarDisc_eq_seqStarDiscrepancy, NumberTheory.Discrepancy.seqStarDiscrepancy_def,
      NumberTheory.Discrepancy.seqStarDiscrepancy_def, seqPrefix_seqPrefix1]
    have hpre : NumberTheory.Discrepancy.seqPrefix (NumberTheory.Discrepancy.haltonSeq 1) n =
        seqPrefix0 (fun k ↦ vanDerCorput (k + 1)) n := by
      ext k i
      rw [Fin.eq_zero i, NumberTheory.Discrepancy.seqPrefix_apply,
        NumberTheory.Discrepancy.haltonSeq_apply, Fin.val_zero, Nat.nth_prime_zero_eq_two,
        seqPrefix0_apply, vanDerCorput_def]
    rw [hpre]
  have heq2 : seqStarDisc (fun k ↦ vanDerCorput (k + 1)) =
      NumberTheory.Discrepancy.seqStarDiscrepancy (seqPrefix1 (fun k ↦ vanDerCorput (k + 1))) :=
    funext fun n ↦ seqStarDisc_eq_seqStarDiscrepancy _ n
  have hud : NumberTheory.Discrepancy.IsUniformlyDistributedCube
      (seqPrefix1 (fun k ↦ vanDerCorput (k + 1))) := by
    rw [NumberTheory.Discrepancy.isUniformlyDistributedCube_iff_tendsto_seqStarDiscrepancy,
      ← heq2, ← heq]
    exact hhalton
  have h1 := hud
  have hfract :
      (fun j (_ : Fin 1) ↦ Int.fract (seqPrefix1 (fun k ↦ vanDerCorput (k + 1)) j 0)) =
        seqPrefix1 (fun k ↦ vanDerCorput (k + 1)) := by
    ext j _
    exact Int.fract_eq_self.mpr (vanDerCorput_mem_Ico _)
  rw [← hfract, NumberTheory.Discrepancy.isUniformlyDistributedCube_finOne_fract_iff] at h1
  have h2 : (fun j ↦ seqPrefix1 (fun k ↦ vanDerCorput (k + 1)) (j + 1) 0) =
      fun j ↦ vanDerCorput (j + 1) := by
    ext j; simp [seqPrefix1_def]
  have h3 : Real.IsEquidistributedModOne (fun j ↦ vanDerCorput (j + 1)) := by
    rwa [← Real.isEquidistributedModOne_shift_iff
      (s := fun j ↦ seqPrefix1 (fun k ↦ vanDerCorput (k + 1)) j 0) 1, h2] at h1
  exact (Real.isEquidistributedModOne_shift_iff (s := vanDerCorput) 1).mp h3

end Papers.arxiv_2412_03164
