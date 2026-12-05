module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maisha Islam Sejunti, Dane Taylor, Naoki
   Masuda, "A Parrondo paradox in susceptible-infectious-susceptible dynamics over periodic
   temporal networks", arXiv:2406.16787 (v3), https://arxiv.org/abs/2406.16787, DOI:
   https://doi.org/10.1016/j.mbs.2024.109336. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16787.SwitchingSIS

import PaperLib.LinearAlgebra.Matrix.Metzler
import PaperLib.LinearAlgebra.Matrix.MetzlerSpectral
import PaperLib.LinearAlgebra.Matrix.PerronReducible
import PaperLib.LinearAlgebra.Matrix.SmallGain
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
import Mathlib.Tactic.FinCases
import Papers.arxiv_2406_16787.FloquetPerturbation

/-!
# Switching SIS Threshold Monotonicity, Continuity, and Sharp Crossing

Formalization of strict monotonicity and continuity of `perronRoot (monodromySwitch A tau beta mu)`
and `largestFloquetExponent A tau beta mu` with respect to `beta ≥ 0`, the Collatz lower bound
`collatz_inf_le_perronRoot`, and the sharp switching threshold characterization
`switchingThreshold_spec` from Sections `\label{sec:SIS_temporal}`, and
`\label{sec:generality_paradox}` of `manuscript_final.tex`
(`arXiv:2406.16787v3`).

## Main declarations

* `monodromySwitch_entrywise_mono`, `exists_entrywise_lt_monodromySwitch`: entrywise monotonicity
  and strict entrywise increase under irreducible `timeAvgAdj`.
* `perronRoot_monodromySwitch_monotoneOn`, `perronRoot_monodromySwitch_strictMonoOn`,
  `largestFloquetExponent_strictMonoOn`: monotonicity and strict monotonicity of the dominant
  Floquet multiplier and exponent on `beta ∈ [0, ∞)`.
* `collatz_inf_le_perronRoot`: Collatz lower bound $\min_i ((P v)_i / v_i) \le \lambda_{\max}(P)$
  for nonnegative matrices and positive vectors.
* `continuousOn_perronRoot_monodromySwitch`, `continuousOn_largestFloquetExponent`: continuity of
  the Perron root and largest Floquet exponent on `[0, ∞)`.
* `largestFloquetExponent_sign_iff`, `exists_pos_largestFloquetExponent_pos`,
  `switchingThreshold_lt_iff`, `switchingThreshold_spec`: sign equivalences and exact zero-crossing
  specification of `switchingThreshold`.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators Matrix Matrix.Norms.Operator NNReal Topology

namespace Papers.arxiv_2406_16787

section MonotonicityContinuityThreshold

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem exists_pos_of_sum_pos {α : Type*} {s : Finset α} {f : α → ℝ}
    (hsum : 0 < ∑ a ∈ s, f a) :
    ∃ a ∈ s, 0 < f a := by
  by_contra hnone
  push Not at hnone
  exact absurd (Finset.sum_nonpos hnone) hsum.not_ge

private theorem isEntrywiseNonneg_listProd (L : List (Matrix ι ι ℝ))
    (hL : ∀ M ∈ L, M.IsEntrywiseNonneg) : L.prod.IsEntrywiseNonneg := by
  induction L with
  | nil => simpa using Matrix.isEntrywiseNonneg_one
  | cons M L ih =>
    rw [List.prod_cons]
    exact (hL M (by simp)).mul (ih fun N hN ↦ hL N (by simp [hN]))

private theorem listProd_diag_ge_one (L : List (Matrix ι ι ℝ))
    (hnn : ∀ M ∈ L, M.IsEntrywiseNonneg) (hdiag : ∀ M ∈ L, ∀ i, 1 ≤ M i i) (i : ι) :
    1 ≤ L.prod i i := by
  induction L with
  | nil => simp
  | cons M L ih =>
    have hLnn : L.prod.IsEntrywiseNonneg :=
      isEntrywiseNonneg_listProd L fun N hN ↦ hnn N (by simp [hN])
    have hLdiag : 1 ≤ L.prod i i := ih (fun N hN ↦ hnn N (by simp [hN]))
      (fun N hN ↦ hdiag N (by simp [hN]))
    rw [List.prod_cons, Matrix.mul_apply]
    have hterm : 1 ≤ M i i * L.prod i i :=
      one_le_mul_of_one_le_of_one_le (hdiag M (by simp) i) hLdiag
    exact hterm.trans (Finset.single_le_sum
      (f := fun r ↦ M i r * L.prod r i)
      (fun r _ ↦ mul_nonneg (hnn M (by simp) i r) (hLnn r i)) (Finset.mem_univ i))

private theorem listProd_entrywise_le {α : Type*} (L : List α) (F₁ F₂ : α → Matrix ι ι ℝ)
    (hnn₁ : ∀ a ∈ L, (F₁ a).IsEntrywiseNonneg) (hle : ∀ a ∈ L, ∀ i j, F₁ a i j ≤ F₂ a i j) :
    (L.map F₁).prod.IsEntrywiseNonneg ∧ ∀ i j, (L.map F₁).prod i j ≤ (L.map F₂).prod i j := by
  induction L with
  | nil => exact ⟨Matrix.isEntrywiseNonneg_one, fun _ _ ↦ le_rfl⟩
  | cons a L ih =>
    obtain ⟨hP1_nn, hP1_le⟩ := ih (fun b hb ↦ hnn₁ b (by simp [hb]))
      (fun b hb ↦ hle b (by simp [hb]))
    have ha1_nn := hnn₁ a (by simp)
    have ha_le := hle a (by simp)
    have ha2_nn : (F₂ a).IsEntrywiseNonneg := fun i j ↦ (ha1_nn i j).trans (ha_le i j)
    refine ⟨ha1_nn.mul hP1_nn, fun i j ↦ ?_⟩
    simp only [List.map_cons, List.prod_cons]
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_le_sum fun r _ ↦
      mul_le_mul (ha_le i r) (hP1_le r j) (hP1_nn r j) (ha2_nn i r)

private theorem listProd_entrywise_strict_of_mem {α : Type*} (L : List α)
    (F₁ F₂ : α → Matrix ι ι ℝ) (hnn₁ : ∀ a ∈ L, (F₁ a).IsEntrywiseNonneg)
    (hdiag₁ : ∀ a ∈ L, ∀ i, 1 ≤ F₁ a i i) (hle : ∀ a ∈ L, ∀ i j, F₁ a i j ≤ F₂ a i j)
    {a₀ : α} (ha₀ : a₀ ∈ L) {i₀ j₀ : ι} (hlt : F₁ a₀ i₀ j₀ < F₂ a₀ i₀ j₀) :
    (L.map F₁).prod i₀ j₀ < (L.map F₂).prod i₀ j₀ := by
  induction L generalizing i₀ j₀ with
  | nil => simp at ha₀
  | cons a L ih =>
    have ha1_nn := hnn₁ a (by simp)
    have hdiag_a := hdiag₁ a (by simp)
    have ha_le := hle a (by simp)
    have ha2_nn : (F₂ a).IsEntrywiseNonneg := fun i j ↦ (ha1_nn i j).trans (ha_le i j)
    obtain ⟨hP1_nn, hP1_le⟩ := listProd_entrywise_le L F₁ F₂
      (fun b hb ↦ hnn₁ b (by simp [hb])) (fun b hb ↦ hle b (by simp [hb]))
    have hP1_diag : ∀ i, 1 ≤ (L.map F₁).prod i i := by
      intro i
      refine listProd_diag_ge_one (L.map F₁) ?_ ?_ i
      · intro M hM; rcases List.mem_map.mp hM with ⟨b, hb, rfl⟩; exact hnn₁ b (by simp [hb])
      · intro M hM; rcases List.mem_map.mp hM with ⟨b, hb, rfl⟩; exact hdiag₁ b (by simp [hb])
    simp only [List.map_cons, List.prod_cons]
    rw [Matrix.mul_apply, Matrix.mul_apply]
    have hterm_le (r : ι) : F₁ a i₀ r * (L.map F₁).prod r j₀ ≤
        F₂ a i₀ r * (L.map F₂).prod r j₀ :=
      mul_le_mul (ha_le i₀ r) (hP1_le r j₀) (hP1_nn r j₀) (ha2_nn i₀ r)
    rcases List.mem_cons.mp ha₀ with heq | hmem
    · subst heq
      refine Finset.sum_lt_sum (fun r _ ↦ hterm_le r) ⟨j₀, Finset.mem_univ j₀, ?_⟩
      calc F₁ a₀ i₀ j₀ * (L.map F₁).prod j₀ j₀
        _ < F₂ a₀ i₀ j₀ * (L.map F₁).prod j₀ j₀ :=
            mul_lt_mul_of_pos_right hlt ((zero_lt_one).trans_le (hP1_diag j₀))
        _ ≤ F₂ a₀ i₀ j₀ * (L.map F₂).prod j₀ j₀ :=
            mul_le_mul_of_nonneg_left (hP1_le j₀ j₀) (ha2_nn i₀ j₀)
    · have hih := ih (fun b hb ↦ hnn₁ b (by simp [hb])) (fun b hb ↦ hdiag₁ b (by simp [hb]))
        (fun b hb ↦ hle b (by simp [hb])) hmem hlt
      refine Finset.sum_lt_sum (fun r _ ↦ hterm_le r) ⟨i₀, Finset.mem_univ i₀, ?_⟩
      calc F₁ a i₀ i₀ * (L.map F₁).prod i₀ j₀
        _ < F₁ a i₀ i₀ * (L.map F₂).prod i₀ j₀ :=
            mul_lt_mul_of_pos_left hih ((zero_lt_one).trans_le (hdiag_a i₀))
        _ ≤ F₂ a i₀ i₀ * (L.map F₂).prod i₀ j₀ :=
            mul_le_mul_of_nonneg_right (ha_le i₀ i₀) ((hP1_nn i₀ j₀).trans (hP1_le i₀ j₀))

/-- Entrywise monotonicity of `beta ↦ monodromySwitch A tau beta mu` on `beta ∈ [0, ∞)`. -/
theorem monodromySwitch_entrywise_mono {k : ℕ} {A : Fin k → Matrix ι ι ℝ}
    (hA : ∀ l, (A l).IsEntrywiseNonneg) {tau : Fin k → ℝ} (htau : ∀ l, 0 ≤ tau l)
    {beta₁ beta₂ : ℝ} (hb₁ : 0 ≤ beta₁) (hle : beta₁ ≤ beta₂) (mu : ℝ) (i j : ι) :
    monodromySwitch A tau beta₁ mu i j ≤ monodromySwitch A tau beta₂ mu i j := by
  rw [monodromySwitch_def, monodromySwitch_def, Matrix.smul_apply, Matrix.smul_apply,
    smul_eq_mul, smul_eq_mul, List.ofFn_eq_map, ← List.map_reverse, List.ofFn_eq_map,
    ← List.map_reverse]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  exact (listProd_entrywise_le (List.finRange k).reverse
    (fun l ↦ NormedSpace.exp ((beta₁ * tau l) • A l))
    (fun l ↦ NormedSpace.exp ((beta₂ * tau l) • A l))
    (fun l _ ↦ ((hA l).smul (mul_nonneg hb₁ (htau l))).exp)
    (fun l _ r s ↦ exp_smul_le_exp_smul_of_le (hA l) (mul_nonneg hb₁ (htau l))
      (mul_le_mul_of_nonneg_right hle (htau l)) r s)).2 i j

/-- Strict entrywise increase at some entry `(i₀, j₀)` when `timeAvgAdj A tau` is irreducible
and `0 ≤ beta₁ < beta₂`. -/
theorem exists_entrywise_lt_monodromySwitch [Nonempty ι] {k : ℕ}
    {A : Fin k → Matrix ι ι ℝ} (hA : ∀ l, (A l).IsEntrywiseNonneg) {tau : Fin k → ℝ}
    (htau : ∀ l, 0 ≤ tau l) (hT : 0 < switchingPeriod tau)
    (hIrr : (timeAvgAdj A tau).IsIrreducible) {beta₁ beta₂ : ℝ} (hb₁ : 0 ≤ beta₁)
    (hlt : beta₁ < beta₂) (mu : ℝ) :
    ∃ i₀ j₀ : ι, monodromySwitch A tau beta₁ mu i₀ j₀ < monodromySwitch A tau beta₂ mu i₀ j₀ := by
  have hbar_pos : ∃ i₀ j₀ : ι, 0 < timeAvgAdj A tau i₀ j₀ := by
    by_contra hall; push Not at hall
    have hzero : timeAvgAdj A tau = 0 :=
      Matrix.ext fun i j ↦ le_antisymm (hall i j) (timeAvgAdj_nonneg hA htau i j)
    have hρ := Matrix.perronRoot_pos_of_isIrreducible hIrr
    rw [hzero, show (0 : Matrix ι ι ℝ) = (0 : ℝ) • 1 by simp,
      perronRoot_smul_of_nonneg _ le_rfl, zero_mul] at hρ
    exact lt_irrefl 0 hρ
  obtain ⟨i₀, j₀, hij⟩ := hbar_pos
  rw [timeAvgAdj_apply] at hij
  have hsum_pos : 0 < ∑ l : Fin k, tau l * A l i₀ j₀ := by
    by_contra hle; exact absurd (mul_nonpos_of_nonneg_of_nonpos
      (inv_nonneg.mpr hT.le) (not_lt.mp hle)) hij.not_ge
  obtain ⟨l₀, _, hl₀⟩ := exists_pos_of_sum_pos hsum_pos
  have hlt_exp : NormedSpace.exp ((beta₁ * tau l₀) • A l₀) i₀ j₀ <
      NormedSpace.exp ((beta₂ * tau l₀) • A l₀) i₀ j₀ := by
    have hcomm : Commute ((beta₁ * tau l₀) • A l₀) (((beta₂ - beta₁) * tau l₀) • A l₀) :=
      ((Commute.refl (A l₀)).smul_left _).smul_right _
    have hsplit : (beta₂ * tau l₀) • A l₀ =
        (beta₁ * tau l₀) • A l₀ + ((beta₂ - beta₁) * tau l₀) • A l₀ := by
      rw [← add_smul]; congr 1; ring
    have hE1 := ((hA l₀).smul (mul_nonneg hb₁ (htau l₀))).exp
    have hDnn : (((beta₂ - beta₁) * tau l₀) • A l₀).IsEntrywiseNonneg :=
      (hA l₀).smul (mul_nonneg (sub_pos.mpr hlt).le (htau l₀))
    have hE2 := hDnn.exp
    rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm, Matrix.mul_apply]
    have h1_ii : 1 ≤ NormedSpace.exp ((beta₁ * tau l₀) • A l₀) i₀ i₀ :=
      one_le_exp_diag_of_isEntrywiseNonneg ((hA l₀).smul (mul_nonneg hb₁ (htau l₀))) i₀
    have h2_ij : (beta₂ - beta₁) * (tau l₀ * A l₀ i₀ j₀) ≤
        NormedSpace.exp (((beta₂ - beta₁) * tau l₀) • A l₀) i₀ j₀ := by
      simpa [smul_eq_mul, mul_assoc] using le_exp_of_isEntrywiseNonneg hDnn i₀ j₀
    have hpos_diff : 0 < NormedSpace.exp (((beta₂ - beta₁) * tau l₀) • A l₀) i₀ j₀ :=
      lt_of_lt_of_le (mul_pos (sub_pos.mpr hlt) hl₀) h2_ij
    have hstep : NormedSpace.exp ((beta₁ * tau l₀) • A l₀) i₀ j₀ <
        NormedSpace.exp ((beta₁ * tau l₀) • A l₀) i₀ j₀ *
          NormedSpace.exp (((beta₂ - beta₁) * tau l₀) • A l₀) j₀ j₀ +
        NormedSpace.exp ((beta₁ * tau l₀) • A l₀) i₀ i₀ *
          NormedSpace.exp (((beta₂ - beta₁) * tau l₀) • A l₀) i₀ j₀ := by
      have hjj := one_le_exp_diag_of_isEntrywiseNonneg hDnn j₀
      have hterm1 : NormedSpace.exp ((beta₁ * tau l₀) • A l₀) i₀ j₀ ≤
          NormedSpace.exp ((beta₁ * tau l₀) • A l₀) i₀ j₀ *
            NormedSpace.exp (((beta₂ - beta₁) * tau l₀) • A l₀) j₀ j₀ :=
        le_mul_of_one_le_right (hE1 i₀ j₀) hjj
      have hterm2 : 0 < NormedSpace.exp ((beta₁ * tau l₀) • A l₀) i₀ i₀ *
          NormedSpace.exp (((beta₂ - beta₁) * tau l₀) • A l₀) i₀ j₀ :=
        mul_pos (zero_lt_one.trans_le h1_ii) hpos_diff
      linarith
    rcases eq_or_ne i₀ j₀ with rfl | hij_ne
    · have h1_le := one_add_le_exp_of_isEntrywiseNonneg hDnn i₀ i₀
      have h1lt : 1 < NormedSpace.exp (((beta₂ - beta₁) * tau l₀) • A l₀) i₀ i₀ := by
        simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul] at h1_le
        linarith [mul_pos (sub_pos.mpr hlt) hl₀]
      calc NormedSpace.exp ((beta₁ * tau l₀) • A l₀) i₀ i₀
        _ < NormedSpace.exp ((beta₁ * tau l₀) • A l₀) i₀ i₀ *
              NormedSpace.exp (((beta₂ - beta₁) * tau l₀) • A l₀) i₀ i₀ :=
            lt_mul_of_one_lt_right (zero_lt_one.trans_le h1_ii) h1lt
        _ ≤ ∑ r : ι, NormedSpace.exp ((beta₁ * tau l₀) • A l₀) i₀ r *
              NormedSpace.exp (((beta₂ - beta₁) * tau l₀) • A l₀) r i₀ :=
            Finset.single_le_sum (f := fun r ↦ NormedSpace.exp ((beta₁ * tau l₀) • A l₀) i₀ r *
              NormedSpace.exp (((beta₂ - beta₁) * tau l₀) • A l₀) r i₀)
              (fun r _ ↦ mul_nonneg (hE1 i₀ r) (hE2 r i₀)) (Finset.mem_univ i₀)
    · have hsum2 : NormedSpace.exp ((beta₁ * tau l₀) • A l₀) i₀ j₀ *
            NormedSpace.exp (((beta₂ - beta₁) * tau l₀) • A l₀) j₀ j₀ +
          NormedSpace.exp ((beta₁ * tau l₀) • A l₀) i₀ i₀ *
            NormedSpace.exp (((beta₂ - beta₁) * tau l₀) • A l₀) i₀ j₀ ≤
          ∑ r : ι, NormedSpace.exp ((beta₁ * tau l₀) • A l₀) i₀ r *
            NormedSpace.exp (((beta₂ - beta₁) * tau l₀) • A l₀) r j₀ := by
        have hpair := Finset.add_le_sum (s := Finset.univ)
          (f := fun r ↦ NormedSpace.exp ((beta₁ * tau l₀) • A l₀) i₀ r *
            NormedSpace.exp (((beta₂ - beta₁) * tau l₀) • A l₀) r j₀)
          (fun r _ ↦ mul_nonneg (hE1 i₀ r) (hE2 r j₀))
          (Finset.mem_univ j₀) (Finset.mem_univ i₀) hij_ne.symm
        exact hpair
      exact hstep.trans_le hsum2
  refine ⟨i₀, j₀, ?_⟩
  rw [monodromySwitch_def, monodromySwitch_def, Matrix.smul_apply, Matrix.smul_apply,
    smul_eq_mul, smul_eq_mul, List.ofFn_eq_map, ← List.map_reverse, List.ofFn_eq_map,
    ← List.map_reverse]
  refine mul_lt_mul_of_pos_left ?_ (Real.exp_pos _)
  exact listProd_entrywise_strict_of_mem (List.finRange k).reverse
    (fun l ↦ NormedSpace.exp ((beta₁ * tau l) • A l))
    (fun l ↦ NormedSpace.exp ((beta₂ * tau l) • A l))
    (fun l _ ↦ ((hA l).smul (mul_nonneg hb₁ (htau l))).exp)
    (fun l _ r ↦ one_le_exp_diag_of_isEntrywiseNonneg ((hA l).smul (mul_nonneg hb₁ (htau l))) r)
    (fun l _ r s ↦ exp_smul_le_exp_smul_of_le (hA l) (mul_nonneg hb₁ (htau l))
      (mul_le_mul_of_nonneg_right hlt.le (htau l)) r s)
    (List.mem_reverse.mpr (List.mem_finRange l₀)) hlt_exp

/-- Monotonicity of `beta ↦ Matrix.perronRoot (monodromySwitch A tau beta mu)` on `[0, ∞)`. -/
theorem perronRoot_monodromySwitch_monotoneOn {k : ℕ} {A : Fin k → Matrix ι ι ℝ}
    (hA : ∀ l, (A l).IsEntrywiseNonneg) {tau : Fin k → ℝ} (htau : ∀ l, 0 ≤ tau l) (mu : ℝ) :
    MonotoneOn (fun beta : ℝ ↦ Matrix.perronRoot (monodromySwitch A tau beta mu)) (Set.Ici 0) :=
  fun _ hb₁ _ _hb₂ hle ↦ Matrix.perronRoot_le_of_entrywise_le
    (monodromySwitch_isEntrywiseNonneg hA htau hb₁ mu)
    (monodromySwitch_entrywise_mono hA htau hb₁ hle mu)

/-- Strict monotonicity of `beta ↦ Matrix.perronRoot (monodromySwitch A tau beta mu)` on `[0, ∞)`
when `timeAvgAdj A tau` is irreducible. -/
theorem perronRoot_monodromySwitch_strictMonoOn [Nonempty ι] {k : ℕ} [NeZero k]
    {A : Fin k → Matrix ι ι ℝ} (hA : ∀ l, (A l).IsEntrywiseNonneg) {tau : Fin k → ℝ}
    (htau : ∀ l, 0 ≤ tau l) (hT : 0 < switchingPeriod tau)
    (hIrr : (timeAvgAdj A tau).IsIrreducible) (mu : ℝ) :
    StrictMonoOn (fun beta : ℝ ↦ Matrix.perronRoot (monodromySwitch A tau beta mu))
      (Set.Ici 0) := by
  intro beta₁ hb₁ beta₂ hb₂ hlt
  obtain ⟨i₀, j₀, hne_ij⟩ := exists_entrywise_lt_monodromySwitch hA htau hT hIrr hb₁ hlt mu
  have hne : monodromySwitch A tau beta₁ mu ≠ monodromySwitch A tau beta₂ mu := fun heq ↦
    hne_ij.ne (congrFun (congrFun heq i₀) j₀)
  exact Matrix.perronRoot_lt_of_entrywise_le_of_isIrreducible
    (monodromySwitch_isEntrywiseNonneg hA htau hb₁ mu)
    (monodromySwitch_entrywise_mono hA htau hb₁ hlt.le mu) hne
    (isIrreducible_monodromySwitch_of_isIrreducible_timeAvgAdj hA htau hT hIrr
      (lt_of_le_of_lt hb₁ hlt) mu)

/-- Strict monotonicity of `beta ↦ largestFloquetExponent A tau beta mu` on `[0, ∞)` when
`timeAvgAdj A tau` is irreducible. -/
theorem largestFloquetExponent_strictMonoOn [Nonempty ι] {k : ℕ} [NeZero k]
    {A : Fin k → Matrix ι ι ℝ} (hA : ∀ l, (A l).IsEntrywiseNonneg) {tau : Fin k → ℝ}
    (htau : ∀ l, 0 ≤ tau l) (hT : 0 < switchingPeriod tau)
    (hIrr : (timeAvgAdj A tau).IsIrreducible) (mu : ℝ) :
    StrictMonoOn (fun beta : ℝ ↦ largestFloquetExponent A tau beta mu) (Set.Ici 0) := by
  intro beta₁ hb₁ beta₂ hb₂ hlt
  dsimp only
  rw [largestFloquetExponent_def, largestFloquetExponent_def]
  exact div_lt_div_of_pos_right (Real.log_lt_log
    (perronRoot_monodromySwitch_pos hA htau hb₁ mu).2
    (perronRoot_monodromySwitch_strictMonoOn hA htau hT hIrr mu hb₁ hb₂ hlt)) hT

omit [DecidableEq ι] in
/-- Collatz lower bound: for any nonnegative matrix `P` and strictly positive vector `v`,
`min_i ((P *ᵥ v) i / v i) ≤ Matrix.perronRoot P`. -/
theorem collatz_inf_le_perronRoot [Nonempty ι] {P : Matrix ι ι ℝ} (hP : P.IsEntrywiseNonneg)
    {v : ι → ℝ} (hv : ∀ i, 0 < v i) :
    Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (P *ᵥ v) i / v i) ≤ Matrix.perronRoot P := by
  classical
  set m : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (P *ᵥ v) i / v i)
  have hm_nn : 0 ≤ m := by
    obtain ⟨i₁, _, hi₁⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun i ↦ (P *ᵥ v) i / v i)
    have h1 : 0 ≤ (P *ᵥ v) i₁ / v i₁ :=
      div_nonneg (hP.mulVec_nonneg (fun j ↦ (hv j).le) i₁) (hv i₁).le
    simpa [m, hi₁] using h1
  by_contra hlt; push Not at hlt
  have hm_pos : 0 < m := (Matrix.perronRoot_nonneg P).trans_lt hlt
  obtain ⟨C, hC, ρ, hρ, hpow_le⟩ := Matrix.exists_norm_pow_le_of_perronRoot_lt hlt
  have hmulVec_ge : ∀ (k : ℕ) (i : ι), m ^ k * v i ≤ ((P ^ k) *ᵥ v) i := by
    intro k
    induction k with
    | zero => intro i; simp
    | succ k ih =>
      intro i
      rw [pow_succ P, ← Matrix.mulVec_mulVec]
      have h1 : ∀ j : ι, m * v j ≤ (P *ᵥ v) j := fun j ↦
        (le_div_iff₀ (hv j)).mp
          (Finset.inf'_le (f := fun r ↦ (P *ᵥ v) r / v r) (Finset.mem_univ j))
      calc m ^ (k + 1) * v i = m * (m ^ k * v i) := by ring
        _ ≤ m * ((P ^ k) *ᵥ v) i := mul_le_mul_of_nonneg_left (ih i) hm_nn
        _ = ((P ^ k) *ᵥ (m • v)) i := by simp [Matrix.mulVec_smul]
        _ ≤ ((P ^ k) *ᵥ (P *ᵥ v)) i := by
            simp only [Matrix.mulVec, dotProduct]
            exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (h1 j) (hP.pow k i j)
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hle_sum (k : ℕ) : m ^ k * v i₀ ≤ (C * ∑ j : ι, v j) * ρ ^ k := by
    calc m ^ k * v i₀ ≤ ((P ^ k) *ᵥ v) i₀ := hmulVec_ge k i₀
      _ = ∑ j : ι, (P ^ k) i₀ j * v j := rfl
      _ ≤ ∑ j : ι, (C * ρ ^ k) * v j := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hpow_le k i₀ j)) (hv j).le
      _ = (C * ∑ j : ι, v j) * ρ ^ k := by rw [← Finset.mul_sum]; ring
  have hdiv (k : ℕ) : v i₀ ≤ (C * ∑ j : ι, v j) * (ρ / m) ^ k := by
    rw [div_pow, mul_div_assoc', le_div_iff₀ (pow_pos hm_pos k)]
    simpa [mul_comm (v i₀)] using hle_sum k
  have htend : Tendsto (fun k : ℕ ↦ (C * ∑ j : ι, v j) * (ρ / m) ^ k) atTop (𝓝 0) := by
    simpa [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hρ.1.le hm_pos.le)
        ((div_lt_one hm_pos).mpr hρ.2)).const_mul (C * ∑ j : ι, v j)
  exact (hv i₀).not_ge (le_of_tendsto_of_tendsto' tendsto_const_nhds htend hdiv)

private theorem continuous_list_map_prod {α γ β : Type*} [TopologicalSpace γ] [Monoid β]
    [TopologicalSpace β] [ContinuousMul β] (L : List α) (f : α → γ → β)
    (hf : ∀ a ∈ L, Continuous (f a)) :
    Continuous (fun t ↦ (L.map (fun a ↦ f a t)).prod) := by
  induction L with
  | nil => simpa using continuous_const
  | cons a L ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (hf a (by simp)).mul (ih fun b hb ↦ hf b (by simp [hb]))

private theorem continuous_finset_sum {α γ : Type*} [TopologicalSpace γ] (s : Finset α)
    (f : α → γ → ℝ) (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun t ↦ ∑ a ∈ s, f a t) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private theorem eventually_ball_finset {α γ : Type*} {s : Finset α} {l : Filter γ}
    {P : α → γ → Prop} (h : ∀ a ∈ s, ∀ᶠ x in l, P a x) :
    ∀ᶠ x in l, ∀ a ∈ s, P a x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have ha' : ∀ᶠ x in l, P a x := h a (Finset.mem_insert_self a s)
    have hs' : ∀ᶠ x in l, ∀ b ∈ s, P b x := ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb)
    filter_upwards [ha', hs'] with x hx1 hx2 b hb
    rcases Finset.mem_insert.mp hb with rfl | hbs
    · exact hx1
    · exact hx2 b hbs

private theorem tendsto_finset_inf'_const {α : Type*} {s : Finset α} (hs : s.Nonempty)
    {f : α → ℝ → ℝ} {l : Filter ℝ} {r : ℝ} (hf : ∀ a ∈ s, Tendsto (f a) l (𝓝 r)) :
    Tendsto (fun x ↦ s.inf' hs (fun a ↦ f a x)) l (𝓝 r) := by
  simp_rw [Metric.tendsto_nhds] at hf ⊢
  intro ε hε
  have hall := eventually_ball_finset fun a ha ↦ hf a ha ε hε
  refine hall.mono fun x hx ↦ ?_
  obtain ⟨a, ha, ha_eq⟩ := Finset.exists_mem_eq_inf' hs (fun b ↦ f b x)
  rw [ha_eq]
  exact hx a ha

private theorem tendsto_finset_sup'_const {α : Type*} {s : Finset α} (hs : s.Nonempty)
    {f : α → ℝ → ℝ} {l : Filter ℝ} {r : ℝ} (hf : ∀ a ∈ s, Tendsto (f a) l (𝓝 r)) :
    Tendsto (fun x ↦ s.sup' hs (fun a ↦ f a x)) l (𝓝 r) := by
  simp_rw [Metric.tendsto_nhds] at hf ⊢
  intro ε hε
  have hall := eventually_ball_finset fun a ha ↦ hf a ha ε hε
  refine hall.mono fun x hx ↦ ?_
  obtain ⟨a, ha, ha_eq⟩ := Finset.exists_mem_eq_sup' hs (fun b ↦ f b x)
  rw [ha_eq]
  exact hx a ha

/-- Continuity of `beta ↦ Matrix.perronRoot (monodromySwitch A tau beta mu)` on `[0, ∞)` when
`timeAvgAdj A tau` is irreducible. -/
theorem continuousOn_perronRoot_monodromySwitch [Nonempty ι] {k : ℕ} [NeZero k]
    {A : Fin k → Matrix ι ι ℝ} (hA : ∀ l, (A l).IsEntrywiseNonneg) {tau : Fin k → ℝ}
    (htau : ∀ l, 0 ≤ tau l) (hT : 0 < switchingPeriod tau)
    (hIrr : (timeAvgAdj A tau).IsIrreducible) (mu : ℝ) :
    ContinuousOn (fun beta : ℝ ↦ Matrix.perronRoot (monodromySwitch A tau beta mu))
      (Set.Ici 0) := by
  intro beta₀ hb₀
  have hM_cont : Continuous (fun beta : ℝ ↦ monodromySwitch A tau beta mu) := by
    have hrev (beta : ℝ) :
        (List.ofFn fun l : Fin k ↦ NormedSpace.exp ((beta * tau l) • A l)).reverse =
          (List.finRange k).reverse.map fun l ↦ NormedSpace.exp ((beta * tau l) • A l) := by
      rw [List.ofFn_eq_map, List.map_reverse]
    have hprod : Continuous (fun beta : ℝ ↦
        (List.ofFn fun l : Fin k ↦ NormedSpace.exp ((beta * tau l) • A l)).reverse.prod) := by
      simp_rw [hrev]
      exact continuous_list_map_prod (List.finRange k).reverse
        (fun l beta ↦ NormedSpace.exp ((beta * tau l) • A l))
        fun l _ ↦ NormedSpace.exp_continuous.comp
          ((continuous_id.mul continuous_const).smul continuous_const)
    have hsmul : Continuous (fun beta : ℝ ↦
        Real.exp (-(mu * switchingPeriod tau)) •
          (List.ofFn fun l : Fin k ↦ NormedSpace.exp ((beta * tau l) • A l)).reverse.prod) :=
      hprod.const_smul (Real.exp (-(mu * switchingPeriod tau)))
    simpa only [monodromySwitch_def] using hsmul
  have hex_vec : ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧
      monodromySwitch A tau beta₀ mu *ᵥ v =
        Matrix.perronRoot (monodromySwitch A tau beta₀ mu) • v := by
    rcases eq_or_lt_of_le hb₀ with rfl | hb0_pos
    · refine ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, ?_⟩
      have h0 : monodromySwitch A tau 0 mu =
          Real.exp (-(mu * switchingPeriod tau)) • (1 : Matrix ι ι ℝ) := by
        rw [monodromySwitch_def]
        have hlist : (List.ofFn fun l : Fin k ↦
            NormedSpace.exp (((0 : ℝ) * tau l) • A l)).reverse.prod = 1 := by
          apply List.prod_eq_one
          intro M hM; rw [List.mem_reverse, List.mem_ofFn] at hM; obtain ⟨l, rfl⟩ := hM; simp
        rw [hlist]
      have hpr0 : Matrix.perronRoot (monodromySwitch A tau 0 mu) =
          Real.exp (-(mu * switchingPeriod tau)) := by
        rw [h0, perronRoot_smul_of_nonneg _ (Real.exp_pos _).le,
          ← (Matrix.spectralBound_eq_perronRoot_of_nonneg Matrix.isEntrywiseNonneg_one).1,
          show (1 : Matrix ι ι ℝ) = 0 + (1 : ℝ) • (1 : Matrix ι ι ℝ) by simp,
          Matrix.spectralBound_add_smul_one,
          (Matrix.spectralBound_eq_perronRoot_of_nonneg Matrix.isEntrywiseNonneg_zero).1,
          show Matrix.perronRoot (0 : Matrix ι ι ℝ) = 0 by
            simpa using perronRoot_smul_of_nonneg (1 : Matrix ι ι ℝ) le_rfl,
          zero_add, mul_one]
      rw [hpr0, h0, Matrix.smul_mulVec, Matrix.one_mulVec]
    · obtain ⟨_, _, _, v, hv, hMv⟩ :=
        (isIrreducible_monodromySwitch_of_isIrreducible_timeAvgAdj
          hA htau hT hIrr hb0_pos mu).perronFrobenius_real
      exact ⟨v, hv, hMv⟩
  obtain ⟨v, hv, hMv⟩ := hex_vec
  set r₀ : ℝ := Matrix.perronRoot (monodromySwitch A tau beta₀ mu)
  have hq_tend (i : ι) :
      Tendsto (fun beta : ℝ ↦ (monodromySwitch A tau beta mu *ᵥ v) i / v i)
        (𝓝[Set.Ici 0] beta₀) (𝓝 r₀) := by
    have hcont_i : Continuous (fun beta : ℝ ↦ (monodromySwitch A tau beta mu *ᵥ v) i / v i) := by
      refine Continuous.div_const ?_ (v i)
      change Continuous (fun beta ↦ ∑ j : ι, monodromySwitch A tau beta mu i j * v j)
      exact continuous_finset_sum Finset.univ
        (fun j beta ↦ monodromySwitch A tau beta mu i j * v j)
        fun j _ ↦ ((continuous_apply_apply i j).comp hM_cont).mul continuous_const
    have heval : (monodromySwitch A tau beta₀ mu *ᵥ v) i / v i = r₀ := by
      rw [hMv]; simp [Pi.smul_apply, smul_eq_mul, (hv i).ne']
    exact heval ▸ hcont_i.continuousWithinAt
  let lo : ℝ → ℝ := fun beta ↦
    Finset.univ.inf' Finset.univ_nonempty fun i ↦ (monodromySwitch A tau beta mu *ᵥ v) i / v i
  let hi : ℝ → ℝ := fun beta ↦ Matrix.collatzQuotient (monodromySwitch A tau beta mu) v
  have hlo_tend : Tendsto lo (𝓝[Set.Ici 0] beta₀) (𝓝 r₀) :=
    tendsto_finset_inf'_const Finset.univ_nonempty (fun i _ ↦ hq_tend i)
  have hhi_tend : Tendsto hi (𝓝[Set.Ici 0] beta₀) (𝓝 r₀) := by
    simpa only [hi, Matrix.collatzQuotient_def] using
      tendsto_finset_sup'_const Finset.univ_nonempty (fun i _ ↦ hq_tend i)
  have hle_lo : ∀ᶠ beta in 𝓝[Set.Ici 0] beta₀,
      lo beta ≤ Matrix.perronRoot (monodromySwitch A tau beta mu) := by
    filter_upwards [self_mem_nhdsWithin] with beta (hb : 0 ≤ beta)
    exact collatz_inf_le_perronRoot (monodromySwitch_isEntrywiseNonneg hA htau hb mu) hv
  have hle_hi : ∀ᶠ beta in 𝓝[Set.Ici 0] beta₀,
      Matrix.perronRoot (monodromySwitch A tau beta mu) ≤ hi beta := by
    filter_upwards [self_mem_nhdsWithin] with beta (hb : 0 ≤ beta)
    exact Matrix.perronRoot_le_collatzQuotient (monodromySwitch_isEntrywiseNonneg hA htau hb mu) hv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_tend hhi_tend hle_lo hle_hi

/-- Continuity of `beta ↦ largestFloquetExponent A tau beta mu` on `[0, ∞)` when
`timeAvgAdj A tau` is irreducible. -/
theorem continuousOn_largestFloquetExponent [Nonempty ι] {k : ℕ} [NeZero k]
    {A : Fin k → Matrix ι ι ℝ} (hA : ∀ l, (A l).IsEntrywiseNonneg) {tau : Fin k → ℝ}
    (htau : ∀ l, 0 ≤ tau l) (hT : 0 < switchingPeriod tau)
    (hIrr : (timeAvgAdj A tau).IsIrreducible) (mu : ℝ) :
    ContinuousOn (fun beta : ℝ ↦ largestFloquetExponent A tau beta mu) (Set.Ici 0) := by
  intro beta hb
  have hlog : ContinuousAt Real.log (Matrix.perronRoot (monodromySwitch A tau beta mu)) :=
    Real.continuousAt_log (perronRoot_monodromySwitch_pos hA htau hb mu).2.ne'
  have hcomp : ContinuousWithinAt
      (fun b ↦ Real.log (Matrix.perronRoot (monodromySwitch A tau b mu))) (Set.Ici 0) beta :=
    hlog.comp_continuousWithinAt
      (f := fun b ↦ Matrix.perronRoot (monodromySwitch A tau b mu))
      (continuousOn_perronRoot_monodromySwitch hA htau hT hIrr mu beta hb)
  exact hcomp.div_const (switchingPeriod tau)

/-- Sign equivalences between `largestFloquetExponent` and `perronRoot (monodromySwitch ...)`:
`λ_F < 0 ↔ λ_max(T) < 1`, `0 < λ_F ↔ 1 < λ_max(T)`, and `λ_F = 0 ↔ λ_max(T) = 1`. -/
theorem largestFloquetExponent_sign_iff [Nonempty ι] {k : ℕ} {A : Fin k → Matrix ι ι ℝ}
    (hA : ∀ l, (A l).IsEntrywiseNonneg) {tau : Fin k → ℝ} (htau : ∀ l, 0 ≤ tau l)
    (hT : 0 < switchingPeriod tau) {beta : ℝ} (hb : 0 ≤ beta) (mu : ℝ) :
    (largestFloquetExponent A tau beta mu < 0 ↔
      Matrix.perronRoot (monodromySwitch A tau beta mu) < 1) ∧
    (0 < largestFloquetExponent A tau beta mu ↔
      1 < Matrix.perronRoot (monodromySwitch A tau beta mu)) ∧
    (largestFloquetExponent A tau beta mu = 0 ↔
      Matrix.perronRoot (monodromySwitch A tau beta mu) = 1) := by
  have hpos := (perronRoot_monodromySwitch_pos hA htau hb mu).2
  rw [largestFloquetExponent_def]
  refine ⟨?_, ?_, ?_⟩
  · rw [div_neg_iff]
    refine ⟨fun h ↦ h.elim (fun h1 ↦ by linarith) fun h2 ↦ (Real.log_neg_iff hpos).mp h2.1,
      fun hlt ↦ Or.inr ⟨(Real.log_neg_iff hpos).mpr hlt, hT⟩⟩
  · rw [div_pos_iff]
    refine ⟨fun h ↦ h.elim (fun h1 ↦ (Real.log_pos_iff hpos.le).mp h1.1) fun h2 ↦ by linarith,
      fun hgt ↦ Or.inl ⟨(Real.log_pos_iff hpos.le).mpr hgt, hT⟩⟩
  · rw [div_eq_zero_iff, or_iff_left hT.ne', Real.log_eq_zero]
    exact ⟨fun h ↦ h.elim (fun h0 ↦ absurd h0 hpos.ne') fun h1 ↦ h1.elim id
      fun hneg ↦ by linarith, fun h1 ↦ Or.inr (Or.inl h1)⟩

/-- Large-`beta` growth bound: for sufficiently large `beta > 0`, `0 < largestFloquetExponent`. -/
theorem exists_pos_largestFloquetExponent_pos [Nonempty ι] {k : ℕ} [NeZero k]
    {A : Fin k → Matrix ι ι ℝ} (hA : ∀ l, (A l).IsEntrywiseNonneg) {tau : Fin k → ℝ}
    (htau : ∀ l, 0 ≤ tau l) (hT : 0 < switchingPeriod tau)
    (hIrr : (timeAvgAdj A tau).IsIrreducible) (mu : ℝ) :
    ∃ beta > (0 : ℝ), 0 < largestFloquetExponent A tau beta mu := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
  have hρ_pos : 0 < Matrix.perronRoot (timeAvgAdj A tau) :=
    Matrix.perronRoot_pos_of_isIrreducible hIrr
  let c : ℝ := switchingPeriod tau * Real.exp (-(mu * switchingPeriod tau)) *
      Matrix.perronRoot (timeAvgAdj A tau) / (k : ℝ)
  have hc_pos : 0 < c := by positivity
  refine ⟨2 / c, div_pos zero_lt_two hc_pos, ?_⟩
  have hb_pos : 0 < 2 / c := div_pos zero_lt_two hc_pos
  have hle_mat := timeAvgAdj_smul_le_monodromySwitch hA htau hT hb_pos.le mu
  have hcoeff_nn : 0 ≤ (2 / c) * switchingPeriod tau * Real.exp (-(mu * switchingPeriod tau)) /
      (k : ℝ) := by positivity
  have hperr := Matrix.perronRoot_le_of_entrywise_le
    ((timeAvgAdj_nonneg hA htau).smul hcoeff_nn)
    (fun i j ↦ by simpa [Matrix.smul_apply, smul_eq_mul] using hle_mat i j)
  rw [perronRoot_smul_of_nonneg _ hcoeff_nn] at hperr
  have heq : (2 / c) * switchingPeriod tau * Real.exp (-(mu * switchingPeriod tau)) / (k : ℝ) *
      Matrix.perronRoot (timeAvgAdj A tau) = 2 := by
    dsimp [c]; field_simp [hc_pos.ne', hk_pos.ne']
  rw [heq] at hperr
  exact (largestFloquetExponent_sign_iff hA htau hT hb_pos.le mu).2.1.mpr (by linarith)

/-- Exact threshold characterization without positivity assumption on `mu`: for every `beta > 0`,
`switchingThreshold A tau mu < beta ↔ 0 < largestFloquetExponent A tau beta mu`. -/
theorem switchingThreshold_lt_iff [Nonempty ι] {k : ℕ} [NeZero k] {A : Fin k → Matrix ι ι ℝ}
    (hA : ∀ l, (A l).IsEntrywiseNonneg) {tau : Fin k → ℝ} (htau : ∀ l, 0 ≤ tau l)
    (hT : 0 < switchingPeriod tau) (hIrr : (timeAvgAdj A tau).IsIrreducible) (mu : ℝ)
    {beta : ℝ} (hb : 0 < beta) :
    switchingThreshold A tau mu < beta ↔ 0 < largestFloquetExponent A tau beta mu := by
  let S : Set ℝ := {b : ℝ | 0 < b ∧ 0 < largestFloquetExponent A tau b mu}
  obtain ⟨b₁, hb₁, hlam₁⟩ := exists_pos_largestFloquetExponent_pos hA htau hT hIrr mu
  have hS_ne : S.Nonempty := ⟨b₁, hb₁, hlam₁⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ h ↦ h.1.le⟩
  rw [switchingThreshold_def]
  change sInf S < beta ↔ 0 < largestFloquetExponent A tau beta mu
  constructor
  · intro hlt
    obtain ⟨b₀, ⟨hb₀_pos, hb₀_lam⟩, hb₀_lt⟩ := (csInf_lt_iff hS_bdd hS_ne).mp hlt
    exact hb₀_lam.trans
      (largestFloquetExponent_strictMonoOn hA htau hT hIrr mu hb₀_pos.le hb.le hb₀_lt)
  · intro hlam
    have hcont : ContinuousWithinAt (fun b ↦ largestFloquetExponent A tau b mu) (Set.Ici 0) beta :=
      continuousOn_largestFloquetExponent hA htau hT hIrr mu beta hb.le
    have hcont_at : ContinuousAt (fun b ↦ largestFloquetExponent A tau b mu) beta :=
      hcont.continuousAt (Ici_mem_nhds hb)
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.tendsto_nhds_nhds.mp hcont_at (largestFloquetExponent A tau beta mu) hlam
    let b₀ : ℝ := max (beta / 2) (beta - δ / 2)
    have hb₀_pos : 0 < b₀ := lt_of_lt_of_le (half_pos hb) (le_max_left _ _)
    have hb₀_lt : b₀ < beta := max_lt (half_lt_self hb) (by linarith)
    have hb₀_dist : dist b₀ beta < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hb₀_lt)]
      have hge : beta - δ / 2 ≤ b₀ := le_max_right _ _
      linarith
    have hb₀_lam : 0 < largestFloquetExponent A tau b₀ mu := by
      have := hδ hb₀_dist
      rw [Real.dist_eq, abs_lt] at this; linarith
    exact lt_of_le_of_lt (csInf_le hS_bdd ⟨hb₀_pos, hb₀_lam⟩) hb₀_lt

/-- **Complete specification of `switchingThreshold` (Sec. 2.3 & Sec. 3.1):**
when `0 < mu` and `timeAvgAdj A tau` is irreducible, `0 < switchingThreshold A tau mu`,
`largestFloquetExponent` vanishes strictly at `switchingThreshold`, and `switchingThreshold`
sharply separates subcritical (`< 0`), critical (`= 0`), and supercritical (`> 0`) regimes
for all `beta ≥ 0`. -/
theorem switchingThreshold_spec [Nonempty ι] {k : ℕ} [NeZero k] {A : Fin k → Matrix ι ι ℝ}
    (hA : ∀ l, (A l).IsEntrywiseNonneg) {tau : Fin k → ℝ} (htau : ∀ l, 0 ≤ tau l)
    (hT : 0 < switchingPeriod tau) (hIrr : (timeAvgAdj A tau).IsIrreducible) {mu : ℝ}
    (hmu : 0 < mu) :
    let betaStar := switchingThreshold A tau mu
    0 < betaStar ∧
    largestFloquetExponent A tau betaStar mu = 0 ∧
    Matrix.perronRoot (monodromySwitch A tau betaStar mu) = 1 ∧
    (∀ {beta : ℝ}, 0 ≤ beta → (betaStar < beta ↔ 0 < largestFloquetExponent A tau beta mu)) ∧
    (∀ {beta : ℝ}, 0 ≤ beta → (beta < betaStar ↔ largestFloquetExponent A tau beta mu < 0)) ∧
    (∀ {beta : ℝ}, 0 ≤ beta → (beta = betaStar ↔ largestFloquetExponent A tau beta mu = 0)) := by
  intro betaStar
  have h0_lam : largestFloquetExponent A tau 0 mu = -mu := by
    have h0 : monodromySwitch A tau 0 mu =
        Real.exp (-(mu * switchingPeriod tau)) • (1 : Matrix ι ι ℝ) := by
      rw [monodromySwitch_def]
      have hlist : (List.ofFn fun l : Fin k ↦
          NormedSpace.exp (((0 : ℝ) * tau l) • A l)).reverse.prod = 1 := by
        apply List.prod_eq_one
        intro M hM; rw [List.mem_reverse, List.mem_ofFn] at hM; obtain ⟨l, rfl⟩ := hM; simp
      rw [hlist]
    have hpr0 : Matrix.perronRoot (monodromySwitch A tau 0 mu) =
        Real.exp (-(mu * switchingPeriod tau)) := by
      rw [h0, perronRoot_smul_of_nonneg _ (Real.exp_pos _).le,
        ← (Matrix.spectralBound_eq_perronRoot_of_nonneg Matrix.isEntrywiseNonneg_one).1,
        show (1 : Matrix ι ι ℝ) = 0 + (1 : ℝ) • (1 : Matrix ι ι ℝ) by simp,
        Matrix.spectralBound_add_smul_one,
        (Matrix.spectralBound_eq_perronRoot_of_nonneg Matrix.isEntrywiseNonneg_zero).1,
        show Matrix.perronRoot (0 : Matrix ι ι ℝ) = 0 by
          simpa using perronRoot_smul_of_nonneg (1 : Matrix ι ι ℝ) le_rfl,
        zero_add, mul_one]
    rw [largestFloquetExponent_def, hpr0, Real.log_exp, neg_div, mul_div_cancel_right₀ _ hT.ne']
  have h0_neg : largestFloquetExponent A tau 0 mu < 0 := by linarith
  have hcont0 : ContinuousWithinAt (fun b ↦ largestFloquetExponent A tau b mu) (Set.Ici 0) 0 :=
    continuousOn_largestFloquetExponent hA htau hT hIrr mu 0 le_rfl
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hcont0 mu hmu
  have hle_neg : ∀ b ∈ Set.Ioo (0 : ℝ) δ, largestFloquetExponent A tau b mu < 0 := by
    intro b hb
    have hdist : dist b 0 < δ := by rw [Real.dist_eq, sub_zero, abs_of_pos hb.1]; exact hb.2
    have h1 := hδ hb.1.le hdist
    dsimp only at h1
    rw [h0_lam, Real.dist_eq, abs_lt] at h1
    linarith
  let S : Set ℝ := {b : ℝ | 0 < b ∧ 0 < largestFloquetExponent A tau b mu}
  obtain ⟨b₁, hb₁, hlam₁⟩ := exists_pos_largestFloquetExponent_pos hA htau hT hIrr mu
  have hS_ne : S.Nonempty := ⟨b₁, hb₁, hlam₁⟩
  have hS_lb : ∀ b ∈ S, min δ b₁ ≤ b := by
    intro b ⟨hb_pos, hblam⟩
    by_contra hlt; push Not at hlt
    have hb_lt_δ : b < δ := lt_of_lt_of_le hlt (min_le_left _ _)
    exact absurd (hle_neg b ⟨hb_pos, hb_lt_δ⟩) hblam.not_gt
  have hstar_pos : 0 < betaStar :=
    (lt_min hδ_pos hb₁).trans_le (le_csInf hS_ne hS_lb)
  have hstar_zero : largestFloquetExponent A tau betaStar mu = 0 := by
    rcases lt_trichotomy (largestFloquetExponent A tau betaStar mu) 0 with hlt | heq | hgt
    · have hcont : ContinuousAt (fun b ↦ largestFloquetExponent A tau b mu) betaStar :=
        (continuousOn_largestFloquetExponent hA htau hT hIrr mu betaStar hstar_pos.le).continuousAt
          (Ici_mem_nhds hstar_pos)
      obtain ⟨η, hη_pos, hη⟩ := Metric.tendsto_nhds_nhds.mp hcont
        (-largestFloquetExponent A tau betaStar mu) (neg_pos.mpr hlt)
      have hS_not_mem : ∀ b ∈ S, betaStar + min (η / 2) 1 ≤ b := by
        intro b ⟨hb_pos, hblam⟩
        by_contra hltb; push Not at hltb
        by_cases hle : b ≤ betaStar
        · exact absurd (hle.eq_or_lt.elim (fun he ↦ by subst he; exact hlt)
            (fun hb_lt ↦ (largestFloquetExponent_strictMonoOn hA htau hT hIrr mu
              hb_pos.le hstar_pos.le hb_lt).trans hlt)) hblam.not_gt
        · have hdist : dist b betaStar < η := by
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (lt_of_not_ge hle))]
            linarith [min_le_left (η / 2) 1]
          have := hη hdist
          rw [Real.dist_eq, abs_lt] at this
          linarith
      have hle_c : betaStar + min (η / 2) 1 ≤ betaStar := le_csInf hS_ne hS_not_mem
      linarith [lt_min (half_pos hη_pos) zero_lt_one]
    · exact heq
    · have hlt := (switchingThreshold_lt_iff hA htau hT hIrr mu hstar_pos).mpr hgt
      exact absurd hlt (lt_irrefl _)
  have hperr_one : Matrix.perronRoot (monodromySwitch A tau betaStar mu) = 1 :=
    (largestFloquetExponent_sign_iff hA htau hT hstar_pos.le mu).2.2.mp hstar_zero
  have hgt_iff : ∀ {beta : ℝ}, 0 ≤ beta →
      (betaStar < beta ↔ 0 < largestFloquetExponent A tau beta mu) := by
    intro beta hb
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    · exact switchingThreshold_lt_iff hA htau hT hIrr mu hb_pos
  have hlt_iff : ∀ {beta : ℝ}, 0 ≤ beta →
      (beta < betaStar ↔ largestFloquetExponent A tau beta mu < 0) := by
    intro beta hb
    constructor
    · intro hlt
      simpa only [hstar_zero] using
        largestFloquetExponent_strictMonoOn hA htau hT hIrr mu hb hstar_pos.le hlt
    · intro hneg
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with rfl | hgt
      · linarith
      · linarith [(hgt_iff hb).mp hgt]
  have heq_iff : ∀ {beta : ℝ}, 0 ≤ beta →
      (beta = betaStar ↔ largestFloquetExponent A tau beta mu = 0) := by
    intro beta hb
    constructor
    · rintro rfl; exact hstar_zero
    · intro heq
      rcases lt_trichotomy beta betaStar with hlt | rfl | hgt
      · linarith [(hlt_iff hb).mp hlt]
      · rfl
      · linarith [(hgt_iff hb).mp hgt]
  exact ⟨hstar_pos, hstar_zero, hperr_one, hgt_iff, hlt_iff, heq_iff⟩

/-- **Threshold-interval characterization of Parrondo's paradox at rate `beta` (Sec. 3.3):**
when `0 < mu`, `0 < perronRoot (A l)` for every stage `l`, and `timeAvgAdj A tau` is irreducible,
`IsParrondoAt A tau beta mu` holds for `0 ≤ beta` if and only if
`max_l staticThreshold (A l) mu < beta < switchingThreshold A tau mu`. -/
theorem isParrondoAt_iff_between_thresholds [Nonempty ι] {k : ℕ} [NeZero k]
    {A : Fin k → Matrix ι ι ℝ} (hA : ∀ l, (A l).IsEntrywiseNonneg)
    (hApos : ∀ l, 0 < Matrix.perronRoot (A l)) {tau : Fin k → ℝ} (htau : ∀ l, 0 ≤ tau l)
    (hT : 0 < switchingPeriod tau) (hIrr : (timeAvgAdj A tau).IsIrreducible) {mu : ℝ}
    (hmu : 0 < mu) {beta : ℝ} (hb : 0 ≤ beta) :
    IsParrondoAt A tau beta mu ↔
      (∀ l : Fin k, staticThreshold (A l) mu < beta) ∧ beta < switchingThreshold A tau mu := by
  obtain ⟨_, _, _, _, hlt_iff, _⟩ := switchingThreshold_spec hA htau hT hIrr hmu
  rw [isParrondoAt_iff]
  constructor
  · rintro ⟨hsup, hsub⟩
    exact ⟨fun l ↦
      (zero_lt_spectralBound_staticLinMatrix_iff_gt_threshold (hA l) (hApos l) hb mu).mp (hsup l),
      (hlt_iff hb).mpr hsub⟩
  · rintro ⟨hgt, hlt⟩
    exact ⟨fun l ↦
      (zero_lt_spectralBound_staticLinMatrix_iff_gt_threshold (hA l) (hApos l) hb mu).mpr (hgt l),
      (hlt_iff hb).mp hlt⟩

/-- **Threshold-ordering characterization of Parrondo's paradox (Sec. 3.3, L551--553):**
a periodic switching network exhibits Parrondo's paradox for some `beta > 0` if and only if
`switchingThreshold A tau mu` strictly exceeds every static epidemic threshold
`staticThreshold (A l) mu`. -/
theorem isParrondoParadox_iff_staticThreshold_lt_switchingThreshold [Nonempty ι] {k : ℕ}
    [NeZero k] {A : Fin k → Matrix ι ι ℝ} (hA : ∀ l, (A l).IsEntrywiseNonneg)
    (hApos : ∀ l, 0 < Matrix.perronRoot (A l)) {tau : Fin k → ℝ} (htau : ∀ l, 0 ≤ tau l)
    (hT : 0 < switchingPeriod tau) (hIrr : (timeAvgAdj A tau).IsIrreducible) {mu : ℝ}
    (hmu : 0 < mu) :
    IsParrondoParadox A tau mu ↔
      ∀ l : Fin k, staticThreshold (A l) mu < switchingThreshold A tau mu := by
  rw [isParrondoParadox_iff]
  constructor
  · rintro ⟨beta, hb_pos, hpar⟩
    obtain ⟨hlt1, hlt2⟩ :=
      (isParrondoAt_iff_between_thresholds hA hApos htau hT hIrr hmu hb_pos.le).mp hpar
    exact fun l ↦ (hlt1 l).trans hlt2
  · intro hall
    let bMax : ℝ :=
      Finset.univ.sup' Finset.univ_nonempty (fun l : Fin k ↦ staticThreshold (A l) mu)
    let l₀ : Fin k := ⟨0, NeZero.pos k⟩
    have hbMax_pos : 0 < bMax := by
      have h0 : 0 < staticThreshold (A l₀) mu := by
        rw [staticThreshold_def]; exact div_pos hmu (hApos l₀)
      exact h0.trans_le (Finset.le_sup' (fun l : Fin k ↦ staticThreshold (A l) mu)
        (Finset.mem_univ l₀))
    have hbMax_lt : bMax < switchingThreshold A tau mu :=
      (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun l _ ↦ hall l
    refine ⟨(bMax + switchingThreshold A tau mu) / 2, by linarith, ?_⟩
    refine (isParrondoAt_iff_between_thresholds hA hApos htau hT hIrr hmu
      (by linarith)).mpr ⟨?_, ?_⟩
    · intro l
      have hle : staticThreshold (A l) mu ≤ bMax :=
        Finset.le_sup' (fun m : Fin k ↦ staticThreshold (A m) mu) (Finset.mem_univ l)
      linarith
    · linarith

/-- **Concrete two-node Parrondo paradox witness (Sec. 3.1 & Figs. 2--3):**
for the benchmark weekly-cycle two-node network with $\tau_1 = 5$, $\tau_2 = 2$,
$\mathbf{A}^{(1)} = \begin{pmatrix} 17 & 5 \\ 5 & 0 \end{pmatrix}$, and
$\mathbf{A}^{(2)} = \begin{pmatrix} 0 & 5 \\ 5 & 15 \end{pmatrix}$, there exists
$\mu_0 > 0$ such that Parrondo's paradox occurs for every recovery rate $\mu \in (0, \mu_0)$. -/
theorem exists_sec31_two_node_isParrondoParadox :
    let A₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![17, 5], ![5, 0]]
    let A₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 5], ![5, 15]]
    let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![A₁, A₂]
    let tau : Fin 2 → ℝ := ![5, 2]
    ∃ μ₀ > (0 : ℝ), ∀ μ ∈ Set.Ioo (0 : ℝ) μ₀, IsParrondoParadox A tau μ := by
  intro A₁ A₂ A tau
  have hA : ∀ l : Fin 2, (A l).IsEntrywiseNonneg := fun l i j ↦ by
    fin_cases l <;> fin_cases i <;> fin_cases j <;> norm_num [A, A₁, A₂]
  have htau : ∀ l : Fin 2, 0 ≤ tau l := fun l ↦ by fin_cases l <;> norm_num [tau]
  have hT : 0 < switchingPeriod tau := by
    rw [switchingPeriod_def, Fin.sum_univ_two]; norm_num [tau]
  have hbar_pos : ∀ i j : Fin 2, 0 < timeAvgAdj A tau i j := fun i j ↦ by
    rw [timeAvgAdj_apply, switchingPeriod_def, Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> norm_num [A, A₁, A₂, tau]
  have hIrr : (timeAvgAdj A tau).IsIrreducible :=
    (Matrix.isIrreducible_iff_exists_pow_pos (timeAvgAdj_nonneg hA htau)).mpr fun i j ↦
      ⟨1, Nat.zero_lt_one, by simpa using hbar_pos i j⟩
  have hbar_lt : Matrix.perronRoot (timeAvgAdj A tau) ≤ 205 / 14 := by
    let v : Fin 2 → ℝ := ![2, 1]
    have hv : ∀ i : Fin 2, 0 < v i := fun i ↦ by fin_cases i <;> norm_num [v]
    have hq := Matrix.perronRoot_le_collatzQuotient (timeAvgAdj_nonneg hA htau) hv
    have hq_le : Matrix.collatzQuotient (timeAvgAdj A tau) v ≤ 205 / 14 := by
      rw [Matrix.collatzQuotient_def, Finset.sup'_le_iff]
      intro i _
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, timeAvgAdj_apply,
        switchingPeriod_def]
      fin_cases i <;> norm_num [A, A₁, A₂, tau, v]
    exact hq.trans hq_le
  have hA1_gt : (16 : ℝ) ≤ Matrix.perronRoot A₁ := by
    let w₁ : Fin 2 → ℝ := ![16, 5]
    have hw₁ : ∀ i : Fin 2, 0 < w₁ i := fun i ↦ by fin_cases i <;> norm_num [w₁]
    have hinf := collatz_inf_le_perronRoot (hA 0) hw₁
    have hle : (16 : ℝ) ≤ Finset.univ.inf' Finset.univ_nonempty
        (fun i ↦ (A₁ *ᵥ w₁) i / w₁ i) := by
      rw [Finset.le_inf'_iff]
      intro i _
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      fin_cases i <;> norm_num [A₁, w₁]
    exact hle.trans hinf
  have hA2_gt : (16 : ℝ) ≤ Matrix.perronRoot A₂ := by
    let w₂ : Fin 2 → ℝ := ![5, 16]
    have hw₂ : ∀ i : Fin 2, 0 < w₂ i := fun i ↦ by fin_cases i <;> norm_num [w₂]
    have hinf := collatz_inf_le_perronRoot (hA 1) hw₂
    have hle : (16 : ℝ) ≤ Finset.univ.inf' Finset.univ_nonempty
        (fun i ↦ (A₂ *ᵥ w₂) i / w₂ i) := by
      rw [Finset.le_inf'_iff]
      intro i _
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      fin_cases i <;> norm_num [A₂, w₂]
    exact hle.trans hinf
  refine exists_isParrondoParadox_of_perronRoot_timeAvgAdj_lt hA htau hT hIrr fun l ↦ ?_
  fin_cases l
  · change Matrix.perronRoot (timeAvgAdj A tau) < Matrix.perronRoot A₁; linarith
  · change Matrix.perronRoot (timeAvgAdj A tau) < Matrix.perronRoot A₂; linarith

end MonotonicityContinuityThreshold

end Papers.arxiv_2406_16787
