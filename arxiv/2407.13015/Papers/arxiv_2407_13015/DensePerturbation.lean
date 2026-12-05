module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno De Paula Miranda, Jean Lelis, "On the
   Exceptional Sets of $p$-adic Transcendental Analytic Functions", arXiv:2407.13015v1,
   https://arxiv.org/abs/2407.13015v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_13015.Defs

import Mathlib.Algebra.AlgebraicCard
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Papers.arxiv_2407_13015.RationalCoeff

/-!
# Density Perturbation Construction for Exceptional Sets in `ℂ_[p]`

Formalization of Theorem 3 (`theo3`) and Theorem 2 (`theo2`) of De Paula Miranda and Lelis,
*On the Exceptional Sets of $p$-adic Transcendental Analytic Functions* (`arXiv:2407.13015`).

## Main declarations

* `Papers.«arxiv-2407.13015».theo3`: for any `ρ ∈ (0, ∞]`, dense `K ⊆ ℂ_[p]`, countable
  `X ⊆ B(0, ρ)`, and dense targets `E α ⊆ ℂ_[p]` (`α ∈ X`) with `0 ∈ X → (E 0 ∩ K).Nonempty`,
  there exist uncountably many analytic series `f ∈ K_ρ[[z]]` with `f(α) ∈ E α` for all `α ∈ X`.
* `Papers.«arxiv-2407.13015».theo2`: for any `ρ ∈ (0, ∞]` and any `S ⊆ ℚ̄ ∩ B(0, ρ)` with
  `0 ∈ S`, there exist uncountably many $p$-adic transcendental analytic functions
  `f ∈ ℚ̄_ρ[[z]]` with `exceptionalSet f = S`.

## Source correspondence

* `main.tex:468-470`: Theorem 3 (`\label{theo3}`).
* `main.tex:473-528`: Proof of Theorem 3 via base series `g` of radius `ρ` and entire
  perturbations `h` interpolated on `X`.
* `main.tex:229-231`: Theorem 2 (`\label{theo2}`).
* `main.tex:530-540`: Deduction of Theorem 2 from Theorem 3 and Corollary 1 (`\label{c1}`).
-/

public section

namespace Papers.arxiv_2407_13015

open scoped Topology ENNReal NNReal
open PowerSeries Filter

section DensePerturbation

variable {p : ℕ} [Fact p.Prime]

/-! ### Base series of exact radius `ρ` -/

private theorem exists_series_radius_eq {ρ : ℝ≥0∞} (hρ : 0 < ρ) :
    ∃ g : PowerSeries ℂ_[p], g.radius = ρ := by
  by_cases htop : ρ = ⊤
  · subst htop
    exact ⟨0, PowerSeries.radius_zero⟩
  let r₀ : ℝ≥0 := ρ.toNNReal
  have hr₀_eq : (r₀ : ℝ≥0∞) = ρ := ENNReal.coe_toNNReal htop
  have hr₀_pos_nn : 0 < r₀ := ENNReal.toNNReal_pos hρ.ne' htop
  have hr₀_pos : (0 : ℝ) < r₀ := hr₀_pos_nn
  have hp_gt : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans hp_gt
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt
  let a : ℕ → ℤ := fun m ↦ Int.floor ((m : ℝ) * Real.log (r₀ : ℝ) / Real.log (p : ℝ)) + 1
  let g : PowerSeries ℂ_[p] := PowerSeries.mk fun m ↦ (p : ℂ_[p]) ^ a m
  have hnorm (m : ℕ) :
      ‖g.coeff m‖ * (r₀ : ℝ) ^ m = (p : ℝ) ^ (-a m) * (r₀ : ℝ) ^ m := by
    rw [PowerSeries.coeff_mk, norm_zpow, PadicComplex.norm_p, inv_zpow, zpow_neg]
  have hlog (m : ℕ) :
      Real.log (‖g.coeff m‖ * (r₀ : ℝ) ^ m) =
        -(a m : ℝ) * Real.log (p : ℝ) + (m : ℝ) * Real.log (r₀ : ℝ) := by
    rw [hnorm m, Real.log_mul (zpow_pos hp_pos _).ne' (pow_pos hr₀_pos _).ne',
      Real.log_zpow, Real.log_pow]
    push_cast
    ring
  have hle_rad : ρ ≤ g.radius := by
    rw [← hr₀_eq]
    refine PowerSeries.le_radius_of_bound 1 fun m ↦ ?_
    have hlt_a : (m : ℝ) * Real.log (r₀ : ℝ) / Real.log (p : ℝ) < (a m : ℝ) := by
      dsimp only [a]
      push_cast
      exact Int.lt_floor_add_one _
    have hlt_mul : (m : ℝ) * Real.log (r₀ : ℝ) < (a m : ℝ) * Real.log (p : ℝ) :=
      (div_lt_iff₀ hlogp_pos).mp hlt_a
    have hlog_neg : Real.log (‖g.coeff m‖ * (r₀ : ℝ) ^ m) < 0 := by
      rw [hlog m]
      linarith
    have hprod_pos : 0 < ‖g.coeff m‖ * (r₀ : ℝ) ^ m := by
      rw [hnorm m]
      exact mul_pos (zpow_pos hp_pos _) (pow_pos hr₀_pos _)
    exact (Real.exp_zero ▸ (Real.log_lt_iff_lt_exp hprod_pos).mp hlog_neg).le
  have hrad_le : g.radius ≤ ρ := by
    by_contra hcon
    have hlt_rad : ρ < g.radius := lt_of_not_ge hcon
    rw [← hr₀_eq] at hlt_rad
    obtain ⟨r₁, hr₀₁, hr₁_rad⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt_rad
    have hr₀₁_coe : (r₀ : ℝ) ≤ (r₁ : ℝ) := by
      exact_mod_cast (ENNReal.coe_lt_coe.mp hr₀₁).le
    have henorm₁ : ‖(r₁ : ℝ)‖ₑ < g.radius := by
      simpa [Real.eNorm_eq_ofReal_abs, abs_of_nonneg r₁.coe_nonneg] using hr₁_rad
    have hres : g.IsRestricted (r₁ : ℝ) := PowerSeries.isRestricted_of_lt_radius henorm₁
    have htend : Tendsto (fun m ↦ ‖g.coeff m‖ * (r₁ : ℝ) ^ m) atTop (𝓝 0) :=
      (PowerSeries.isRestricted_iff' (r₁ : ℝ) g).mp hres
    have hlower : ∀ m : ℕ, (p : ℝ)⁻¹ ≤ ‖g.coeff m‖ * (r₁ : ℝ) ^ m := by
      intro m
      have hfl : (a m : ℝ) - 1 ≤ (m : ℝ) * Real.log (r₀ : ℝ) / Real.log (p : ℝ) := by
        dsimp only [a]
        push_cast
        simpa [sub_eq_add_neg] using Int.floor_le
          ((m : ℝ) * Real.log (r₀ : ℝ) / Real.log (p : ℝ))
      have hmul_le : (a m : ℝ) * Real.log (p : ℝ) - Real.log (p : ℝ) ≤
          (m : ℝ) * Real.log (r₀ : ℝ) := by
        have := (le_div_iff₀ hlogp_pos).mp hfl
        linarith
      have hlog_ge : Real.log ((p : ℝ)⁻¹) ≤ Real.log (‖g.coeff m‖ * (r₀ : ℝ) ^ m) := by
        rw [Real.log_inv, hlog m]
        linarith
      have hprod_pos : 0 < ‖g.coeff m‖ * (r₀ : ℝ) ^ m := by
        rw [hnorm m]
        exact mul_pos (zpow_pos hp_pos _) (pow_pos hr₀_pos _)
      have hbase : (p : ℝ)⁻¹ ≤ ‖g.coeff m‖ * (r₀ : ℝ) ^ m :=
        (Real.log_le_log_iff (inv_pos.mpr hp_pos) hprod_pos).mp hlog_ge
      calc (p : ℝ)⁻¹ ≤ ‖g.coeff m‖ * (r₀ : ℝ) ^ m := hbase
        _ ≤ ‖g.coeff m‖ * (r₁ : ℝ) ^ m := by gcongr
    have hzero_ge : (p : ℝ)⁻¹ ≤ 0 := ge_of_tendsto htend (Eventually.of_forall hlower)
    linarith [inv_pos.mpr hp_pos]
  exact ⟨g, le_antisymm hrad_le hle_rad⟩

/-! ### Enumerating `X ∪ {0}` inside `B(0, ρ)` -/

private theorem exists_inj_seq_ball {ρ : ℝ≥0∞} (hρ : 0 < ρ)
    {X : Set ℂ_[p]} (hXc : X.Countable) (hXρ : ∀ α ∈ X, ‖α‖ₑ < ρ) :
    ∃ α : ℕ → ℂ_[p], α 0 = 0 ∧ Function.Injective α ∧ (∀ n, ‖α n‖ₑ < ρ) ∧ X ⊆ Set.range α := by
  let B : Set ℂ_[p] := {z : ℂ_[p] | ‖z‖ₑ < ρ}
  let Y : Set ℂ_[p] := X ∪ {0}
  let Y' : Set ℂ_[p] := X \ {0}
  have hY_cnt : Y.Countable := hXc.union (Set.countable_singleton 0)
  have hBdiff_inf : (B \ Y).Infinite := by
    intro hfin
    have hB_cnt : B.Countable := by
      refine (hfin.countable.union hY_cnt).mono ?_
      intro z hz
      by_cases hzy : z ∈ Y
      · exact Or.inr hzy
      · exact Or.inl ⟨hz, hzy⟩
    exact uncountable_ball_enorm p hρ (Set.countable_coe_iff.mp hB_cnt)
  let ψ := hBdiff_inf.natEmbedding
  have hψ_inj : Function.Injective ψ := hBdiff_inf.natEmbedding.injective
  by_cases hfin : Y'.Finite
  · let L : List ℂ_[p] := hfin.toFinset.toList
    have hL_nodup : L.Nodup := Finset.nodup_toList _
    have hL_mem : ∀ z, z ∈ L ↔ z ∈ Y' := fun z ↦ by
      simp [L]
    let α : ℕ → ℂ_[p] := fun n ↦ match n with
      | 0 => 0
      | k + 1 => if hk : k < L.length then L[k] else (ψ (k - L.length) : ℂ_[p])
    refine ⟨α, rfl, ?_, ?_, ?_⟩
    · intro n₁ n₂ hn
      cases n₁ with
      | zero =>
        cases n₂ with
        | zero => rfl
        | succ k₂ =>
          exfalso
          by_cases hk₂ : k₂ < L.length
          · simp only [α, hk₂, ↓reduceDIte] at hn
            have hmem : L[k₂] ∈ Y' := (hL_mem _).mp (List.getElem_mem hk₂)
            exact hmem.2 hn.symm
          · simp only [α, hk₂, ↓reduceDIte] at hn
            have hmem : (ψ (k₂ - L.length) : ℂ_[p]) ∈ B \ Y := (ψ _).2
            exact hmem.2 (hn ▸ Or.inr rfl)
      | succ k₁ =>
        cases n₂ with
        | zero =>
          exfalso
          by_cases hk₁ : k₁ < L.length
          · simp only [α, hk₁, ↓reduceDIte] at hn
            have hmem : L[k₁] ∈ Y' := (hL_mem _).mp (List.getElem_mem hk₁)
            exact hmem.2 hn
          · simp only [α, hk₁, ↓reduceDIte] at hn
            have hmem : (ψ (k₁ - L.length) : ℂ_[p]) ∈ B \ Y := (ψ _).2
            exact hmem.2 (hn.symm ▸ Or.inr rfl)
        | succ k₂ =>
          by_cases hk₁ : k₁ < L.length <;> by_cases hk₂ : k₂ < L.length
          · simp only [α, hk₁, hk₂, ↓reduceDIte] at hn
            have heq := (List.Nodup.getElem_inj_iff hL_nodup).mp hn
            exact congrArg Nat.succ heq
          · exfalso
            simp only [α, hk₁, hk₂, ↓reduceDIte] at hn
            have hmem₁ : L[k₁] ∈ Y := Or.inl ((hL_mem _).mp (List.getElem_mem hk₁)).1
            have hmem₂ : (ψ (k₂ - L.length) : ℂ_[p]) ∈ B \ Y := (ψ _).2
            exact hmem₂.2 (hn ▸ hmem₁)
          · exfalso
            simp only [α, hk₁, hk₂, ↓reduceDIte] at hn
            have hmem₂ : L[k₂] ∈ Y := Or.inl ((hL_mem _).mp (List.getElem_mem hk₂)).1
            have hmem₁ : (ψ (k₁ - L.length) : ℂ_[p]) ∈ B \ Y := (ψ _).2
            exact hmem₁.2 (hn.symm ▸ hmem₂)
          · simp only [α, hk₁, hk₂, ↓reduceDIte] at hn
            have heq : k₁ - L.length = k₂ - L.length := hψ_inj (Subtype.ext hn)
            have hk_eq : k₁ = k₂ := by omega
            exact congrArg Nat.succ hk_eq
    · intro n
      cases n with
      | zero => simpa [α] using hρ
      | succ k =>
        by_cases hk : k < L.length
        · simp only [α, hk, ↓reduceDIte]
          have hmem : L[k] ∈ Y' := (hL_mem _).mp (List.getElem_mem hk)
          exact hXρ _ hmem.1
        · simp only [α, hk, ↓reduceDIte]
          exact (ψ (k - L.length)).2.1
    · intro x hx
      by_cases hx0 : x = 0
      · exact ⟨0, hx0.symm⟩
      · have hxL : x ∈ L := (hL_mem x).mpr ⟨hx, hx0⟩
        obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.mp hxL
        exact ⟨k + 1, by simp [α, hk, hkx]⟩
  · have hY'_cnt : Countable ↥Y' := (hXc.mono Set.sdiff_subset).to_subtype
    have hY'_inf : Infinite ↥Y' := Set.infinite_coe_iff.mpr hfin
    obtain ⟨_⟩ := nonempty_denumerable ↥Y'
    let e : ℕ ≃ ↥Y' := (Denumerable.eqv ↥Y').symm
    let α : ℕ → ℂ_[p] := fun n ↦ match n with
      | 0 => 0
      | k + 1 => (e k : ℂ_[p])
    refine ⟨α, rfl, ?_, ?_, ?_⟩
    · intro n₁ n₂ hn
      cases n₁ with
      | zero =>
        cases n₂ with
        | zero => rfl
        | succ k₂ => exact absurd hn.symm (e k₂).2.2
      | succ k₁ =>
        cases n₂ with
        | zero => exact absurd hn (e k₁).2.2
        | succ k₂ => exact congrArg Nat.succ (e.injective (Subtype.ext hn))
    · intro n
      cases n with
      | zero => simpa [α] using hρ
      | succ k => exact hXρ _ (e k).2.1
    · intro x hx
      by_cases hx0 : x = 0
      · exact ⟨0, hx0.symm⟩
      · refine ⟨e.symm ⟨x, hx, hx0⟩ + 1, ?_⟩
        simp [α]

/-! ### Density perturbation step -/

private theorem exists_perturb (D : Set ℂ_[p]) (hD : Dense D) (a : ℂ_[p]) {b : ℂ_[p]}
    (hb : b ≠ 0) (σ : ℤ) (choice : Bool) :
    ∃ d : ℂ_[p], d ≠ 0 ∧ ‖d‖ = (p : ℝ) ^ (if choice then σ - 1 else σ - 2) ∧ a + b * d ∈ D := by
  let k : ℤ := if choice then 1 - σ else 2 - σ
  let c : ℂ_[p] := a + b * (p : ℂ_[p]) ^ k
  let r : ℝ := ‖b‖ * (p : ℝ) ^ (-(k + 1))
  have hp_gt : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans hp_gt
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hr_pos : 0 < r := mul_pos hb_pos (zpow_pos hp_pos _)
  obtain ⟨y, hy_ball, hyD⟩ := Metric.dense_iff.mp hD c r hr_pos
  have hy_norm : ‖y - c‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hy_ball
  let d : ℂ_[p] := (y - a) / b
  have hsum : a + b * d = y := by
    dsimp only [d]
    rw [mul_div_cancel₀ _ hb, add_sub_cancel]
  have hd_split : d = (y - c) / b + (p : ℂ_[p]) ^ k := by
    dsimp only [d, c]
    field_simp [hb]
    ring
  have hpow_norm : ‖(p : ℂ_[p]) ^ k‖ = (p : ℝ) ^ (-k) := by
    rw [norm_zpow, PadicComplex.norm_p, inv_zpow, zpow_neg]
  have hsmall_norm : ‖(y - c) / b‖ < (p : ℝ) ^ (-(k + 1)) := by
    rw [norm_div, div_lt_iff₀ hb_pos]
    simpa [r, mul_comm] using hy_norm
  have hpow_lt : (p : ℝ) ^ (-(k + 1)) < (p : ℝ) ^ (-k) :=
    zpow_right_strictMono₀ hp_gt (by omega)
  have hne_norm : ‖(y - c) / b‖ ≠ ‖(p : ℂ_[p]) ^ k‖ := by
    rw [hpow_norm]
    exact (hsmall_norm.trans hpow_lt).ne
  have hd_norm : ‖d‖ = (p : ℝ) ^ (-k) := by
    rw [hd_split, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne_norm, hpow_norm,
      max_eq_right (hsmall_norm.trans hpow_lt).le]
  have hk_eq : -k = if choice then σ - 1 else σ - 2 := by
    cases choice <;> simp [k]
  have hd_ne : d ≠ 0 := by
    rw [← norm_pos_iff, hd_norm]
    exact zpow_pos hp_pos _
  exact ⟨d, hd_ne, hd_norm.trans (congrArg _ hk_eq), hsum ▸ hyD⟩

/-! ### Vanishing polynomials and inductive interpolation sequence -/

private noncomputable def vanishPoly (α : ℕ → ℂ_[p]) : ℕ → Polynomial ℂ_[p]
  | 0 => 1
  | m + 1 => vanishPoly α m * (Polynomial.X - Polynomial.C (α (m + 1)))

private theorem vanishPoly_monic (α : ℕ → ℂ_[p]) (m : ℕ) : (vanishPoly α m).Monic := by
  induction m with
  | zero => exact Polynomial.monic_one
  | succ m ih => exact ih.mul (Polynomial.monic_X_sub_C _)

private theorem vanishPoly_natDegree (α : ℕ → ℂ_[p]) (m : ℕ) :
    (vanishPoly α m).natDegree = m := by
  induction m with
  | zero => simp [vanishPoly]
  | succ m ih =>
    rw [vanishPoly, Polynomial.natDegree_mul (vanishPoly_monic α m).ne_zero
      (Polynomial.X_sub_C_ne_zero _), ih, Polynomial.natDegree_X_sub_C]

private theorem vanishPoly_eval_eq_zero (α : ℕ → ℂ_[p]) {j m : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    (vanishPoly α m).eval (α j) = 0 := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [vanishPoly, Polynomial.eval_mul]
    rcases eq_or_lt_of_le hjm with rfl | hlt
    · simp [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    · rw [ih (Nat.lt_succ_iff.mp hlt), zero_mul]

private theorem vanishPoly_eval_ne_zero {α : ℕ → ℂ_[p]} (hα : Function.Injective α) (m : ℕ) :
    (vanishPoly α m).eval (α (m + 1)) ≠ 0 := by
  have haux : ∀ k : ℕ, k ≤ m → (vanishPoly α k).eval (α (m + 1)) ≠ 0 := by
    intro k hk
    induction k with
    | zero => simp [vanishPoly]
    | succ k ih =>
      rw [vanishPoly, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C]
      refine mul_ne_zero (ih (Nat.le_of_succ_le hk)) ?_
      exact sub_ne_zero.mpr (hα.ne (by omega))
  exact haux m le_rfl

private theorem vanishPoly_coeff_zero_ne_zero {α : ℕ → ℂ_[p]} (hα0 : α 0 = 0)
    (hα : Function.Injective α) (m : ℕ) :
    (vanishPoly α m).coeff 0 ≠ 0 := by
  induction m with
  | zero => simp [vanishPoly]
  | succ m ih =>
    rw [vanishPoly, Polynomial.mul_coeff_zero, Polynomial.coeff_sub, Polynomial.coeff_X_zero,
      Polynomial.coeff_C_zero, zero_sub]
    refine mul_ne_zero ih (neg_ne_zero.mpr ?_)
    intro h
    exact Nat.succ_ne_zero m (hα (h.trans hα0.symm))

private noncomputable def polyNormBound (P : Polynomial ℂ_[p]) : ℝ :=
  1 + ∑ j ∈ Finset.range (P.natDegree + 1), ‖P.coeff j‖

private theorem one_le_polyNormBound (P : Polynomial ℂ_[p]) : 1 ≤ polyNormBound P := by
  dsimp only [polyNormBound]
  have hnn : 0 ≤ ∑ j ∈ Finset.range (P.natDegree + 1), ‖P.coeff j‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  linarith

private theorem norm_coeff_le_polyNormBound (P : Polynomial ℂ_[p]) (j : ℕ) :
    ‖P.coeff j‖ ≤ polyNormBound P := by
  by_cases hj : j < P.natDegree + 1
  · have hsingle : ‖P.coeff j‖ ≤ ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖ :=
      Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr hj)
    dsimp only [polyNormBound]
    linarith
  · have h0 : P.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [h0, norm_zero]
    exact zero_le_one.trans (one_le_polyNormBound P)

private noncomputable def chooseSigma (α : ℕ → ℂ_[p]) (m : ℕ) : ℤ :=
  let t : ℕ :=
    Classical.choose
      (pow_unbounded_of_one_lt (polyNormBound (vanishPoly α m))
        (Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt));
  -((m + 1 : ℤ) ^ 2) - (t : ℤ)

private theorem chooseSigma_bound (α : ℕ → ℂ_[p]) (m : ℕ) :
    (p : ℝ) ^ chooseSigma α m * polyNormBound (vanishPoly α m) ≤
      (p : ℝ) ^ (-((m + 1 : ℤ) ^ 2)) := by
  have hp_gt : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans hp_gt
  let t : ℕ :=
    Classical.choose (pow_unbounded_of_one_lt (polyNormBound (vanishPoly α m)) hp_gt)
  have ht : polyNormBound (vanishPoly α m) < (p : ℝ) ^ t :=
    Classical.choose_spec (pow_unbounded_of_one_lt (polyNormBound (vanishPoly α m)) hp_gt)
  have hmul : (p : ℝ) ^ (-(t : ℤ)) * polyNormBound (vanishPoly α m) ≤ 1 := by
    rw [zpow_neg, zpow_natCast, inv_mul_le_one₀ (pow_pos hp_pos t)]
    exact ht.le
  have hsplit : (p : ℝ) ^ chooseSigma α m =
      (p : ℝ) ^ (-((m + 1 : ℤ) ^ 2)) * (p : ℝ) ^ (-(t : ℤ)) := by
    dsimp only [chooseSigma]
    rw [sub_eq_add_neg, zpow_add₀ hp_pos.ne']
  rw [hsplit, mul_assoc]
  exact mul_le_of_le_one_right (zpow_nonneg hp_pos.le _) hmul

private noncomputable def deltaStep
    (g : PowerSeries ℂ_[p]) (α : ℕ → ℂ_[p]) (hα0 : α 0 = 0) (hα : Function.Injective α)
    (K : Set ℂ_[p]) (hK : Dense K) (m : ℕ) (P : Polynomial ℂ_[p]) (c : Bool) : ℂ_[p] :=
  Classical.choose
    (exists_perturb K hK ((g + (P : PowerSeries ℂ_[p])).coeff (m + 1))
      (vanishPoly_coeff_zero_ne_zero hα0 hα m) (chooseSigma α m) c)

private noncomputable def epsStep
    (g : PowerSeries ℂ_[p]) (α : ℕ → ℂ_[p]) (hα0 : α 0 = 0) (hα : Function.Injective α)
    (E' : ℂ_[p] → Set ℂ_[p]) (hE' : ∀ z, Dense (E' z))
    (m : ℕ) (P : Polynomial ℂ_[p]) (δ : ℂ_[p]) : ℂ_[p] :=
  let P' : Polynomial ℂ_[p] := P + Polynomial.C δ * Polynomial.X ^ (m + 1) * vanishPoly α m
  let hb_eval : (α (m + 1)) ^ (m + 2) * (vanishPoly α m).eval (α (m + 1)) ≠ 0 :=
    mul_ne_zero
      (pow_ne_zero _ fun h ↦ absurd (hα (h.trans hα0.symm)) (Nat.succ_ne_zero m))
      (vanishPoly_eval_ne_zero hα m)
  Classical.choose
    (exists_perturb (E' (α (m + 1))) (hE' (α (m + 1)))
      ((g + (P' : PowerSeries ℂ_[p])).evalAt (α (m + 1))) hb_eval (chooseSigma α m) true)

private noncomputable def polySeq
    (g : PowerSeries ℂ_[p]) (α : ℕ → ℂ_[p]) (hα0 : α 0 = 0) (hα : Function.Injective α)
    (K : Set ℂ_[p]) (hK : Dense K) (E' : ℂ_[p] → Set ℂ_[p]) (hE' : ∀ z, Dense (E' z))
    (δ₀ : ℂ_[p]) (b : ℕ → Bool) : ℕ → Polynomial ℂ_[p]
  | 0 => Polynomial.C δ₀
  | m + 1 =>
    let P := polySeq g α hα0 hα K hK E' hE' δ₀ b m
    let δ := deltaStep g α hα0 hα K hK m P (b m)
    let ε := epsStep g α hα0 hα E' hE' m P δ
    P + (Polynomial.C δ * Polynomial.X ^ (m + 1) +
      Polynomial.C ε * Polynomial.X ^ (m + 2)) * vanishPoly α m

private noncomputable def deltaSeq
    (g : PowerSeries ℂ_[p]) (α : ℕ → ℂ_[p]) (hα0 : α 0 = 0) (hα : Function.Injective α)
    (K : Set ℂ_[p]) (hK : Dense K) (E' : ℂ_[p] → Set ℂ_[p]) (hE' : ∀ z, Dense (E' z))
    (δ₀ : ℂ_[p]) (b : ℕ → Bool) (m : ℕ) : ℂ_[p] :=
  deltaStep g α hα0 hα K hK m (polySeq g α hα0 hα K hK E' hE' δ₀ b m) (b m)

private noncomputable def epsSeq
    (g : PowerSeries ℂ_[p]) (α : ℕ → ℂ_[p]) (hα0 : α 0 = 0) (hα : Function.Injective α)
    (K : Set ℂ_[p]) (hK : Dense K) (E' : ℂ_[p] → Set ℂ_[p]) (hE' : ∀ z, Dense (E' z))
    (δ₀ : ℂ_[p]) (b : ℕ → Bool) (m : ℕ) : ℂ_[p] :=
  epsStep g α hα0 hα E' hE' m (polySeq g α hα0 hα K hK E' hE' δ₀ b m)
    (deltaSeq g α hα0 hα K hK E' hE' δ₀ b m)

private noncomputable def termSeq
    (g : PowerSeries ℂ_[p]) (α : ℕ → ℂ_[p]) (hα0 : α 0 = 0) (hα : Function.Injective α)
    (K : Set ℂ_[p]) (hK : Dense K) (E' : ℂ_[p] → Set ℂ_[p]) (hE' : ∀ z, Dense (E' z))
    (δ₀ : ℂ_[p]) (b : ℕ → Bool) (m : ℕ) : Polynomial ℂ_[p] :=
  (Polynomial.C (deltaSeq g α hα0 hα K hK E' hE' δ₀ b m) * Polynomial.X ^ (m + 1) +
    Polynomial.C (epsSeq g α hα0 hα K hK E' hE' δ₀ b m) * Polynomial.X ^ (m + 2)) *
    vanishPoly α m

private theorem polySeq_succ
    (g : PowerSeries ℂ_[p]) (α : ℕ → ℂ_[p]) (hα0 : α 0 = 0) (hα : Function.Injective α)
    (K : Set ℂ_[p]) (hK : Dense K) (E' : ℂ_[p] → Set ℂ_[p]) (hE' : ∀ z, Dense (E' z))
    (δ₀ : ℂ_[p]) (b : ℕ → Bool) (m : ℕ) :
    polySeq g α hα0 hα K hK E' hE' δ₀ b (m + 1) =
      polySeq g α hα0 hα K hK E' hE' δ₀ b m +
        termSeq g α hα0 hα K hK E' hE' δ₀ b m := by
  rfl

private theorem polySeq_prefix_eq
    (g : PowerSeries ℂ_[p]) (α : ℕ → ℂ_[p]) (hα0 : α 0 = 0) (hα : Function.Injective α)
    (K : Set ℂ_[p]) (hK : Dense K) (E' : ℂ_[p] → Set ℂ_[p]) (hE' : ∀ z, Dense (E' z))
    (δ₀ : ℂ_[p]) {b₁ b₂ : ℕ → Bool} {n : ℕ} (hpre : ∀ j < n, b₁ j = b₂ j) :
    polySeq g α hα0 hα K hK E' hE' δ₀ b₁ n =
      polySeq g α hα0 hα K hK E' hE' δ₀ b₂ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hpre' : ∀ j < n, b₁ j = b₂ j := fun j hj ↦ hpre j (Nat.lt_succ_of_lt hj)
    have hbn : b₁ n = b₂ n := hpre n (Nat.lt_succ_self n)
    dsimp only [polySeq]
    rw [ih hpre', hbn]

private theorem termSeq_coeff_eq
    (g : PowerSeries ℂ_[p]) (α : ℕ → ℂ_[p]) (hα0 : α 0 = 0) (hα : Function.Injective α)
    (K : Set ℂ_[p]) (hK : Dense K) (E' : ℂ_[p] → Set ℂ_[p]) (hE' : ∀ z, Dense (E' z))
    (δ₀ : ℂ_[p]) (b : ℕ → Bool) (m k : ℕ) :
    (termSeq g α hα0 hα K hK E' hE' δ₀ b m).coeff k =
      (if m + 1 ≤ k then
        deltaSeq g α hα0 hα K hK E' hE' δ₀ b m * (vanishPoly α m).coeff (k - (m + 1))
      else 0) +
      (if m + 2 ≤ k then
        epsSeq g α hα0 hα K hK E' hE' δ₀ b m * (vanishPoly α m).coeff (k - (m + 2))
      else 0) := by
  dsimp only [termSeq]
  rw [add_mul, Polynomial.coeff_add, mul_assoc, mul_assoc, Polynomial.coeff_C_mul,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul']
  simp only [mul_ite, mul_zero]

private theorem termSeq_coeff_eq_zero_of_lt
    (g : PowerSeries ℂ_[p]) (α : ℕ → ℂ_[p]) (hα0 : α 0 = 0) (hα : Function.Injective α)
    (K : Set ℂ_[p]) (hK : Dense K) (E' : ℂ_[p] → Set ℂ_[p]) (hE' : ∀ z, Dense (E' z))
    (δ₀ : ℂ_[p]) (b : ℕ → Bool) {m k : ℕ} (hk : k < m + 1) :
    (termSeq g α hα0 hα K hK E' hE' δ₀ b m).coeff k = 0 := by
  rw [termSeq_coeff_eq]
  have hk1 : ¬(m + 1 ≤ k) := by omega
  have hk2 : ¬(m + 2 ≤ k) := by omega
  simp [hk1, hk2]

private theorem termSeq_coeff_eq_zero_of_gt
    (g : PowerSeries ℂ_[p]) (α : ℕ → ℂ_[p]) (hα0 : α 0 = 0) (hα : Function.Injective α)
    (K : Set ℂ_[p]) (hK : Dense K) (E' : ℂ_[p] → Set ℂ_[p]) (hE' : ∀ z, Dense (E' z))
    (δ₀ : ℂ_[p]) (b : ℕ → Bool) {m k : ℕ} (hk : 2 * m + 2 < k) :
    (termSeq g α hα0 hα K hK E' hE' δ₀ b m).coeff k = 0 := by
  rw [termSeq_coeff_eq]
  have hdeg : (vanishPoly α m).natDegree = m := vanishPoly_natDegree α m
  have h1 : (vanishPoly α m).coeff (k - (m + 1)) = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have h2 : (vanishPoly α m).coeff (k - (m + 2)) = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  simp [h1, h2]

private theorem termSeq_coeff_self
    (g : PowerSeries ℂ_[p]) (α : ℕ → ℂ_[p]) (hα0 : α 0 = 0) (hα : Function.Injective α)
    (K : Set ℂ_[p]) (hK : Dense K) (E' : ℂ_[p] → Set ℂ_[p]) (hE' : ∀ z, Dense (E' z))
    (δ₀ : ℂ_[p]) (b : ℕ → Bool) (m : ℕ) :
    (termSeq g α hα0 hα K hK E' hE' δ₀ b m).coeff (m + 1) =
      deltaSeq g α hα0 hα K hK E' hE' δ₀ b m * (vanishPoly α m).coeff 0 := by
  rw [termSeq_coeff_eq]
  have h2 : ¬(m + 2 ≤ m + 1) := by omega
  simp [h2]

private theorem deltaSeq_norm
    (g : PowerSeries ℂ_[p]) (α : ℕ → ℂ_[p]) (hα0 : α 0 = 0) (hα : Function.Injective α)
    (K : Set ℂ_[p]) (hK : Dense K) (E' : ℂ_[p] → Set ℂ_[p]) (hE' : ∀ z, Dense (E' z))
    (δ₀ : ℂ_[p]) (b : ℕ → Bool) (m : ℕ) :
    ‖deltaSeq g α hα0 hα K hK E' hE' δ₀ b m‖ =
      (p : ℝ) ^ (if b m then chooseSigma α m - 1 else chooseSigma α m - 2) := by
  have hspec := Classical.choose_spec
    (exists_perturb K hK
      ((g + (polySeq g α hα0 hα K hK E' hE' δ₀ b m : PowerSeries ℂ_[p])).coeff (m + 1))
      (vanishPoly_coeff_zero_ne_zero hα0 hα m) (chooseSigma α m) (b m))
  exact hspec.2.1

private theorem norm_termSeq_coeff_le
    (g : PowerSeries ℂ_[p]) (α : ℕ → ℂ_[p]) (hα0 : α 0 = 0) (hα : Function.Injective α)
    (K : Set ℂ_[p]) (hK : Dense K) (E' : ℂ_[p] → Set ℂ_[p]) (hE' : ∀ z, Dense (E' z))
    (δ₀ : ℂ_[p]) (b : ℕ → Bool) (m k : ℕ) :
    ‖(termSeq g α hα0 hα K hK E' hE' δ₀ b m).coeff k‖ ≤ (p : ℝ) ^ (-((m + 1 : ℤ) ^ 2)) := by
  have hp_gt : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
  have hp_ge : (1 : ℝ) ≤ (p : ℝ) := hp_gt.le
  have hp_pos : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans hp_gt
  have hδ_spec := Classical.choose_spec
    (exists_perturb K hK
      ((g + (polySeq g α hα0 hα K hK E' hE' δ₀ b m : PowerSeries ℂ_[p])).coeff (m + 1))
      (vanishPoly_coeff_zero_ne_zero hα0 hα m) (chooseSigma α m) (b m))
  let P' : Polynomial ℂ_[p] := polySeq g α hα0 hα K hK E' hE' δ₀ b m +
    Polynomial.C (deltaSeq g α hα0 hα K hK E' hE' δ₀ b m) *
      Polynomial.X ^ (m + 1) * vanishPoly α m
  have hb_eval : (α (m + 1)) ^ (m + 2) * (vanishPoly α m).eval (α (m + 1)) ≠ 0 :=
    mul_ne_zero
      (pow_ne_zero _ fun h ↦ absurd (hα (h.trans hα0.symm)) (Nat.succ_ne_zero m))
      (vanishPoly_eval_ne_zero hα m)
  have hε_spec := Classical.choose_spec
    (exists_perturb (E' (α (m + 1))) (hE' (α (m + 1)))
      ((g + (P' : PowerSeries ℂ_[p])).evalAt (α (m + 1))) hb_eval (chooseSigma α m) true)
  have hδ_le : ‖deltaSeq g α hα0 hα K hK E' hE' δ₀ b m‖ ≤ (p : ℝ) ^ chooseSigma α m := by
    rw [deltaSeq_norm]
    exact zpow_le_zpow_right₀ hp_ge (by cases b m <;> simp)
  have hε_le : ‖epsSeq g α hα0 hα K hK E' hE' δ₀ b m‖ ≤ (p : ℝ) ^ chooseSigma α m := by
    dsimp only [epsSeq, epsStep]
    rw [hε_spec.2.1]
    exact zpow_le_zpow_right₀ hp_ge (by simp)
  rw [termSeq_coeff_eq]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · split_ifs
    · rw [norm_mul]
      calc ‖deltaSeq g α hα0 hα K hK E' hE' δ₀ b m‖ * ‖(vanishPoly α m).coeff (k - (m + 1))‖
          ≤ (p : ℝ) ^ chooseSigma α m * polyNormBound (vanishPoly α m) := by
            gcongr
            exact norm_coeff_le_polyNormBound _ _
        _ ≤ (p : ℝ) ^ (-((m + 1 : ℤ) ^ 2)) := chooseSigma_bound α m
    · rw [norm_zero]
      exact zpow_nonneg hp_pos.le _
  · split_ifs
    · rw [norm_mul]
      calc ‖epsSeq g α hα0 hα K hK E' hE' δ₀ b m‖ * ‖(vanishPoly α m).coeff (k - (m + 2))‖
          ≤ (p : ℝ) ^ chooseSigma α m * polyNormBound (vanishPoly α m) := by
            gcongr
            exact norm_coeff_le_polyNormBound _ _
        _ ≤ (p : ℝ) ^ (-((m + 1 : ℤ) ^ 2)) := chooseSigma_bound α m
    · rw [norm_zero]
      exact zpow_nonneg hp_pos.le _

private theorem termSeq_eval_eq_zero
    (g : PowerSeries ℂ_[p]) (α : ℕ → ℂ_[p]) (hα0 : α 0 = 0) (hα : Function.Injective α)
    (K : Set ℂ_[p]) (hK : Dense K) (E' : ℂ_[p] → Set ℂ_[p]) (hE' : ∀ z, Dense (E' z))
    (δ₀ : ℂ_[p]) (b : ℕ → Bool) {j m : ℕ} (hjm : j ≤ m) :
    (termSeq g α hα0 hα K hK E' hE' δ₀ b m).eval (α j) = 0 := by
  dsimp only [termSeq]
  rw [Polynomial.eval_mul]
  rcases Nat.eq_zero_or_pos j with rfl | hj_pos
  · rw [hα0, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_pow, Polynomial.eval_X, zero_pow (Nat.succ_ne_zero m),
      zero_pow (Nat.succ_ne_zero (m + 1)), mul_zero, mul_zero, add_zero, zero_mul]
  · rw [vanishPoly_eval_eq_zero α hj_pos hjm, mul_zero]

private theorem polySeq_coeff_eq_of_le
    (g : PowerSeries ℂ_[p]) (α : ℕ → ℂ_[p]) (hα0 : α 0 = 0) (hα : Function.Injective α)
    (K : Set ℂ_[p]) (hK : Dense K) (E' : ℂ_[p] → Set ℂ_[p]) (hE' : ∀ z, Dense (E' z))
    (δ₀ : ℂ_[p]) (b : ℕ → Bool) {k N : ℕ} (hkN : k ≤ N) :
    (polySeq g α hα0 hα K hK E' hE' δ₀ b N).coeff k =
      (polySeq g α hα0 hα K hK E' hE' δ₀ b k).coeff k := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hkN
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [← add_assoc, polySeq_succ, Polynomial.coeff_add,
      termSeq_coeff_eq_zero_of_lt _ _ _ _ _ _ _ _ _ _ (by omega), add_zero]
    exact ih (by omega)

private theorem polySeq_sub_eq_sum
    (g : PowerSeries ℂ_[p]) (α : ℕ → ℂ_[p]) (hα0 : α 0 = 0) (hα : Function.Injective α)
    (K : Set ℂ_[p]) (hK : Dense K) (E' : ℂ_[p] → Set ℂ_[p]) (hE' : ∀ z, Dense (E' z))
    (δ₀ : ℂ_[p]) (b : ℕ → Bool) {N k : ℕ} (hNk : N ≤ k) :
    polySeq g α hα0 hα K hK E' hE' δ₀ b k - polySeq g α hα0 hα K hK E' hE' δ₀ b N =
      ∑ m ∈ Finset.Ico N k, termSeq g α hα0 hα K hK E' hE' δ₀ b m := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hNk
  induction t with
  | zero => simp
  | succ t ih =>
    calc polySeq g α hα0 hα K hK E' hE' δ₀ b (N + (t + 1)) -
          polySeq g α hα0 hα K hK E' hE' δ₀ b N
        = (polySeq g α hα0 hα K hK E' hE' δ₀ b (N + t) -
            polySeq g α hα0 hα K hK E' hE' δ₀ b N) +
          termSeq g α hα0 hα K hK E' hE' δ₀ b (N + t) := by
            rw [← add_assoc, polySeq_succ]
            ring
      _ = (∑ m ∈ Finset.Ico N (N + t), termSeq g α hα0 hα K hK E' hE' δ₀ b m) +
          termSeq g α hα0 hα K hK E' hE' δ₀ b (N + t) := by
            rw [ih (by omega)]
      _ = ∑ m ∈ Finset.Ico N (N + (t + 1)), termSeq g α hα0 hα K hK E' hE' δ₀ b m := by
            rw [← add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right N t)]

private theorem polySeq_coeff_mem_K
    (g : PowerSeries ℂ_[p]) (α : ℕ → ℂ_[p]) (hα0 : α 0 = 0) (hα : Function.Injective α)
    (K : Set ℂ_[p]) (hK : Dense K) (E' : ℂ_[p] → Set ℂ_[p]) (hE' : ∀ z, Dense (E' z))
    {δ₀ : ℂ_[p]} (hδ₀K : g.coeff 0 + δ₀ ∈ K) (b : ℕ → Bool) (m : ℕ) :
    ∀ k ≤ m, (g + (polySeq g α hα0 hα K hK E' hE' δ₀ b m : PowerSeries ℂ_[p])).coeff k ∈ K := by
  induction m with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := by omega
    simpa [polySeq] using hδ₀K
  | succ m ih =>
    intro k hk
    rcases eq_or_lt_of_le hk with rfl | hlt
    · have hspec := Classical.choose_spec
        (exists_perturb K hK
          ((g + (polySeq g α hα0 hα K hK E' hE' δ₀ b m : PowerSeries ℂ_[p])).coeff (m + 1))
          (vanishPoly_coeff_zero_ne_zero hα0 hα m) (chooseSigma α m) (b m))
      have hmem :
          (g + (polySeq g α hα0 hα K hK E' hE' δ₀ b m : PowerSeries ℂ_[p])).coeff (m + 1) +
            (vanishPoly α m).coeff 0 * deltaSeq g α hα0 hα K hK E' hE' δ₀ b m ∈ K :=
        hspec.2.2
      rw [polySeq_succ, Polynomial.coe_add, ← add_assoc, map_add, Polynomial.coeff_coe,
        termSeq_coeff_self, mul_comm _ ((vanishPoly α m).coeff 0)]
      exact hmem
    · have hle : k ≤ m := Nat.lt_succ_iff.mp hlt
      rw [polySeq_succ, Polynomial.coe_add, ← add_assoc, map_add, Polynomial.coeff_coe,
        termSeq_coeff_eq_zero_of_lt _ _ _ _ _ _ _ _ _ _ (by omega), add_zero]
      exact ih k hle

private theorem polySeq_evalAt_mem_E'
    (g : PowerSeries ℂ_[p]) (α : ℕ → ℂ_[p]) (hg : ∀ n, ‖α n‖ₑ < g.radius)
    (hα0 : α 0 = 0) (hα : Function.Injective α)
    (K : Set ℂ_[p]) (hK : Dense K) (E' : ℂ_[p] → Set ℂ_[p]) (hE' : ∀ z, Dense (E' z))
    {δ₀ : ℂ_[p]} (hδ₀E : g.coeff 0 + δ₀ ∈ E' 0) (b : ℕ → Bool) (m : ℕ) :
    ∀ j ≤ m,
      (g + (polySeq g α hα0 hα K hK E' hE' δ₀ b m : PowerSeries ℂ_[p])).evalAt (α j) ∈
        E' (α j) := by
  induction m with
  | zero =>
    intro j hj
    obtain rfl : j = 0 := by omega
    have hres_g : g.IsRestricted ‖α 0‖ := isRestricted_of_enorm_lt_radius (hg 0)
    have hres_P : ((polySeq g α hα0 hα K hK E' hE' δ₀ b 0 : Polynomial ℂ_[p]) :
        PowerSeries ℂ_[p]).IsRestricted ‖α 0‖ :=
      TauCeti.PowerSeries.isRestricted_polynomial _
    rw [hres_g.evalAt_add hres_P le_rfl, hα0, evalAt_at_zero, evalAt_coe]
    simpa [polySeq] using hδ₀E
  | succ m ih =>
    intro j hj
    have hres_g : g.IsRestricted ‖α j‖ := isRestricted_of_enorm_lt_radius (hg j)
    rcases eq_or_lt_of_le hj with rfl | hlt
    · let P' : Polynomial ℂ_[p] :=
        polySeq g α hα0 hα K hK E' hE' δ₀ b m +
          Polynomial.C (deltaSeq g α hα0 hα K hK E' hE' δ₀ b m) *
            Polynomial.X ^ (m + 1) * vanishPoly α m
      let Q' : Polynomial ℂ_[p] :=
        Polynomial.C (epsSeq g α hα0 hα K hK E' hE' δ₀ b m) *
          Polynomial.X ^ (m + 2) * vanishPoly α m
      have hP_eq : polySeq g α hα0 hα K hK E' hE' δ₀ b (m + 1) = P' + Q' := by
        rw [polySeq_succ]
        dsimp only [termSeq, P', Q']
        ring
      have hb_eval : (α (m + 1)) ^ (m + 2) * (vanishPoly α m).eval (α (m + 1)) ≠ 0 :=
        mul_ne_zero
          (pow_ne_zero _ fun h ↦ absurd (hα (h.trans hα0.symm)) (Nat.succ_ne_zero m))
          (vanishPoly_eval_ne_zero hα m)
      have hspec := Classical.choose_spec
        (exists_perturb (E' (α (m + 1))) (hE' (α (m + 1)))
          ((g + (P' : PowerSeries ℂ_[p])).evalAt (α (m + 1))) hb_eval (chooseSigma α m) true)
      have hmem :
          (g + (P' : PowerSeries ℂ_[p])).evalAt (α (m + 1)) +
            ((α (m + 1)) ^ (m + 2) * (vanishPoly α m).eval (α (m + 1))) *
              epsSeq g α hα0 hα K hK E' hE' δ₀ b m ∈ E' (α (m + 1)) := by
        dsimp only [epsSeq, epsStep]
        exact hspec.2.2
      have hres_P' : (P' : PowerSeries ℂ_[p]).IsRestricted ‖α (m + 1)‖ :=
        TauCeti.PowerSeries.isRestricted_polynomial _
      have hres_Q' : (Q' : PowerSeries ℂ_[p]).IsRestricted ‖α (m + 1)‖ :=
        TauCeti.PowerSeries.isRestricted_polynomial _
      have hres_gP' : (g + (P' : PowerSeries ℂ_[p])).IsRestricted ‖α (m + 1)‖ :=
        hres_g.add hres_P'
      rw [hP_eq, Polynomial.coe_add, ← add_assoc,
        hres_gP'.evalAt_add hres_Q' le_rfl, evalAt_coe]
      have hQ'_eval : Q'.eval (α (m + 1)) =
          ((α (m + 1)) ^ (m + 2) * (vanishPoly α m).eval (α (m + 1))) *
            epsSeq g α hα0 hα K hK E' hE' δ₀ b m := by
        dsimp only [Q']
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        ring
      rw [Polynomial.coe_aeval_eq_eval, hQ'_eval]
      exact hmem
    · have hle : j ≤ m := Nat.lt_succ_iff.mp hlt
      have hres_P : ((polySeq g α hα0 hα K hK E' hE' δ₀ b m : Polynomial ℂ_[p]) :
          PowerSeries ℂ_[p]).IsRestricted ‖α j‖ :=
        TauCeti.PowerSeries.isRestricted_polynomial _
      have hres_T : ((termSeq g α hα0 hα K hK E' hE' δ₀ b m : Polynomial ℂ_[p]) :
          PowerSeries ℂ_[p]).IsRestricted ‖α j‖ :=
        TauCeti.PowerSeries.isRestricted_polynomial _
      have hres_gP :
          (g + (polySeq g α hα0 hα K hK E' hE' δ₀ b m : PowerSeries ℂ_[p])).IsRestricted ‖α j‖ :=
        hres_g.add hres_P
      rw [polySeq_succ, Polynomial.coe_add, ← add_assoc,
        hres_gP.evalAt_add hres_T le_rfl, evalAt_coe,
        Polynomial.coe_aeval_eq_eval, termSeq_eval_eq_zero _ _ _ _ _ _ _ _ _ _ hle, add_zero]
      exact ih j hle

private theorem summable_superexp_bound (r : ℝ) (hr : 0 ≤ r) :
    Summable (fun k : ℕ ↦ (p : ℝ) ^ (-(((k / 2 : ℕ) : ℤ) ^ 2)) * r ^ k) := by
  have hp_gt : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans hp_gt
  let R : ℝ := max r 1
  have hR_ge : 1 ≤ R := le_max_right r 1
  have hR_pos : 0 < R := zero_lt_one.trans_le hR_ge
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (2 * R) hp_gt
  rw [← summable_nat_add_iff (8 * M + 4)]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).comp_injective
      (add_left_injective (8 * M + 4)))
  let k : ℕ := n + (8 * M + 4)
  let q : ℕ := k / 2
  have hk_ge : 8 * M + 4 ≤ k := Nat.le_add_left _ _
  have hq_ge : 4 * M + 2 ≤ q := by
    dsimp only [q]
    omega
  have hk_le : k ≤ 4 * q := by
    dsimp only [q]
    omega
  have hMk_le : M * k ≤ q ^ 2 := by
    nlinarith
  have hzpow_le : -(((k / 2 : ℕ) : ℤ) ^ 2) ≤ -((M * k : ℕ) : ℤ) := by
    have hsq : (M * k : ℤ) ≤ ((k / 2 : ℕ) : ℤ) ^ 2 := by
      have : (M * k : ℤ) ≤ ((q ^ 2 : ℕ) : ℤ) := by exact_mod_cast hMk_le
      simpa [q] using this
    exact neg_le_neg hsq
  have hstep1 : (p : ℝ) ^ (-(((k / 2 : ℕ) : ℤ) ^ 2)) * r ^ k ≤
      (p : ℝ) ^ (-((M * k : ℕ) : ℤ)) * R ^ k := by
    refine mul_le_mul ?_ (pow_le_pow_left₀ hr (le_max_left r 1) k) (pow_nonneg hr k)
      (zpow_nonneg hp_pos.le _)
    exact zpow_le_zpow_right₀ hp_gt.le hzpow_le
  have hstep2 : (p : ℝ) ^ (-((M * k : ℕ) : ℤ)) * R ^ k = (((p : ℝ) ^ M)⁻¹ * R) ^ k := by
    rw [zpow_neg, zpow_natCast, pow_mul, ← inv_pow, mul_pow]
  have hbase_le : ((p : ℝ) ^ M)⁻¹ * R ≤ 1 / 2 := by
    rw [inv_mul_le_iff₀ (pow_pos hp_pos M)]
    linarith
  have hstep3 : (((p : ℝ) ^ M)⁻¹ * R) ^ k ≤ (1 / 2 : ℝ) ^ k :=
    pow_le_pow_left₀ (by positivity) hbase_le k
  exact hstep1.trans (hstep2 ▸ hstep3)

private noncomputable def limitSeries
    (g : PowerSeries ℂ_[p]) (α : ℕ → ℂ_[p]) (hα0 : α 0 = 0) (hα : Function.Injective α)
    (K : Set ℂ_[p]) (hK : Dense K) (E' : ℂ_[p] → Set ℂ_[p]) (hE' : ∀ z, Dense (E' z))
    (δ₀ : ℂ_[p]) (b : ℕ → Bool) : PowerSeries ℂ_[p] :=
  PowerSeries.mk fun k ↦ (polySeq g α hα0 hα K hK E' hE' δ₀ b k).coeff k

private theorem norm_limitSeries_sub_polySeq_coeff_le
    (g : PowerSeries ℂ_[p]) (α : ℕ → ℂ_[p]) (hα0 : α 0 = 0) (hα : Function.Injective α)
    (K : Set ℂ_[p]) (hK : Dense K) (E' : ℂ_[p] → Set ℂ_[p]) (hE' : ∀ z, Dense (E' z))
    (δ₀ : ℂ_[p]) (b : ℕ → Bool) (N k : ℕ) :
    ‖(limitSeries g α hα0 hα K hK E' hE' δ₀ b -
        (polySeq g α hα0 hα K hK E' hE' δ₀ b N : PowerSeries ℂ_[p])).coeff k‖ ≤
      if k ≤ N then 0 else (p : ℝ) ^ (-(((k / 2 : ℕ) : ℤ) ^ 2)) := by
  have hp_gt : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans hp_gt
  rw [map_sub, limitSeries, PowerSeries.coeff_mk, Polynomial.coeff_coe]
  split_ifs with hkN
  · rw [polySeq_coeff_eq_of_le _ _ _ _ _ _ _ _ _ _ hkN, sub_self, norm_zero]
  · have hNk : N ≤ k := by omega
    rw [← Polynomial.coeff_sub,
      polySeq_sub_eq_sum _ _ _ _ _ _ _ _ _ _ hNk, Polynomial.finsetSum_coeff]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (zpow_nonneg hp_pos.le _) ?_
    intro m hm
    by_cases hgt : 2 * m + 2 < k
    · rw [termSeq_coeff_eq_zero_of_gt _ _ _ _ _ _ _ _ _ _ hgt, norm_zero]
      exact zpow_nonneg hp_pos.le _
    · have hhalf : k / 2 ≤ m + 1 := by omega
      have hsq_nat : (k / 2) ^ 2 ≤ (m + 1) ^ 2 := Nat.pow_le_pow_left hhalf 2
      have hsq : (((k / 2 : ℕ) : ℤ) ^ 2) ≤ ((m + 1 : ℤ) ^ 2) := by
        exact_mod_cast hsq_nat
      have hle_zpow :
          (p : ℝ) ^ (-((m + 1 : ℤ) ^ 2)) ≤ (p : ℝ) ^ (-(((k / 2 : ℕ) : ℤ) ^ 2)) :=
        zpow_le_zpow_right₀ hp_gt.le (neg_le_neg hsq)
      exact (norm_termSeq_coeff_le _ _ _ _ _ _ _ _ _ _ m k).trans hle_zpow

private theorem limitSeries_isEntire
    (g : PowerSeries ℂ_[p]) (α : ℕ → ℂ_[p]) (hα0 : α 0 = 0) (hα : Function.Injective α)
    (K : Set ℂ_[p]) (hK : Dense K) (E' : ℂ_[p] → Set ℂ_[p]) (hE' : ∀ z, Dense (E' z))
    (δ₀ : ℂ_[p]) (b : ℕ → Bool) :
    (limitSeries g α hα0 hα K hK E' hE' δ₀ b).IsEntire := by
  rw [PowerSeries.isEntire_iff]
  intro r
  rw [← PowerSeries.isRestricted_abs_iff, PowerSeries.isRestricted_iff']
  have htend :
      Tendsto (fun k : ℕ ↦ (p : ℝ) ^ (-(((k / 2 : ℕ) : ℤ) ^ 2)) * |r| ^ k) atTop (𝓝 0) :=
    (summable_superexp_bound (p := p) |r| (abs_nonneg r)).tendsto_atTop_zero
  refine squeeze_zero' (.of_forall fun _ ↦ by positivity) ?_ htend
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hbound := norm_limitSeries_sub_polySeq_coeff_le g α hα0 hα K hK E' hE' δ₀ b 0 k
  have hk0 : ¬(k ≤ 0) := by omega
  simp only [hk0, ↓reduceIte, map_sub, Polynomial.coeff_coe] at hbound
  have hP0 : (polySeq g α hα0 hα K hK E' hE' δ₀ b 0).coeff k = 0 := by
    change (Polynomial.C δ₀).coeff k = 0
    exact Polynomial.coeff_C_of_ne_zero (by omega)
  rw [hP0, sub_zero] at hbound
  exact mul_le_mul_of_nonneg_right hbound (pow_nonneg (abs_nonneg r) k)

private theorem limitSeries_evalAt_eq
    (g : PowerSeries ℂ_[p]) (α : ℕ → ℂ_[p]) (hα0 : α 0 = 0) (hα : Function.Injective α)
    (K : Set ℂ_[p]) (hK : Dense K) (E' : ℂ_[p] → Set ℂ_[p]) (hE' : ∀ z, Dense (E' z))
    (δ₀ : ℂ_[p]) (b : ℕ → Bool) (n : ℕ) :
    (limitSeries g α hα0 hα K hK E' hE' δ₀ b).evalAt (α n) =
      (polySeq g α hα0 hα K hK E' hE' δ₀ b n).eval (α n) := by
  let h := limitSeries g α hα0 hα K hK E' hE' δ₀ b
  have hh : h.IsEntire := limitSeries_isEntire g α hα0 hα K hK E' hE' δ₀ b
  let u : ℕ → ℝ := fun k ↦ (p : ℝ) ^ (-(((k / 2 : ℕ) : ℤ) ^ 2)) * ‖α n‖ ^ k
  have hu : Summable u := summable_superexp_bound (p := p) ‖α n‖ (norm_nonneg _)
  have htend_tail : Tendsto (fun N ↦ ∑' k, u (k + (N + 1))) atTop (𝓝 0) := by
    have heq : (fun N ↦ ∑' k, u (k + (N + 1))) =
        fun N ↦ (∑' k, u k) - ∑ k ∈ Finset.range (N + 1), u k := by
      funext N
      have hsplit := hu.sum_add_tsum_nat_add (N + 1)
      linarith
    rw [heq]
    have hsum : Tendsto (fun N ↦ ∑ k ∈ Finset.range (N + 1), u k) atTop (𝓝 (∑' k, u k)) :=
      hu.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    simpa only [sub_self] using (tendsto_const_nhds (x := ∑' k, u k)).sub hsum
  have htend_eval :
      Tendsto (fun N ↦ (polySeq g α hα0 hα K hK E' hE' δ₀ b N).eval (α n))
        atTop (𝓝 (h.evalAt (α n))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) htend_tail
    rw [norm_sub_rev]
    let f := h - (polySeq g α hα0 hα K hK E' hE' δ₀ b N : PowerSeries ℂ_[p])
    have hf : f.IsEntire := hh.sub (PowerSeries.isEntire_coe _)
    have heval : h.evalAt (α n) - (polySeq g α hα0 hα K hK E' hE' δ₀ b N).eval (α n) =
        f.evalAt (α n) := by
      rw [hh.evalAt_sub (PowerSeries.isEntire_coe _), evalAt_coe, Polynomial.coe_aeval_eq_eval]
    rw [heval]
    have hnorm_le := hf.norm_evalAt_le (α n)
    have hfsumm : Summable fun k ↦ ‖f.coeff k‖ * ‖α n‖ ^ k :=
      hf.summable_norm_coeff_mul_pow ‖α n‖
    have hsplit := hfsumm.sum_add_tsum_nat_add (N + 1)
    have hpre0 : ∑ k ∈ Finset.range (N + 1), ‖f.coeff k‖ * ‖α n‖ ^ k = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hb0 := norm_limitSeries_sub_polySeq_coeff_le g α hα0 hα K hK E' hE' δ₀ b N k
      simp only [hkN, ↓reduceIte] at hb0
      have h0 : ‖f.coeff k‖ = 0 := le_antisymm hb0 (norm_nonneg _)
      simp [h0]
    rw [hpre0, zero_add] at hsplit
    refine hnorm_le.trans (hsplit.symm.le.trans ?_)
    have hu_shift : Summable fun k ↦ u (k + (N + 1)) := (summable_nat_add_iff (N + 1)).mpr hu
    have hf_shift : Summable fun k ↦ ‖f.coeff (k + (N + 1))‖ * ‖α n‖ ^ (k + (N + 1)) :=
      (summable_nat_add_iff (N + 1)).mpr hfsumm
    refine hf_shift.tsum_le_tsum (fun k ↦ ?_) hu_shift
    have hb1 := norm_limitSeries_sub_polySeq_coeff_le g α hα0 hα K hK E' hE' δ₀ b N (k + (N + 1))
    have hnot : ¬(k + (N + 1) ≤ N) := by omega
    simp only [hnot, ↓reduceIte] at hb1
    exact mul_le_mul_of_nonneg_right hb1 (pow_nonneg (norm_nonneg _) _)
  have hev_const : ∀ᶠ N in atTop,
      (polySeq g α hα0 hα K hK E' hE' δ₀ b N).eval (α n) =
        (polySeq g α hα0 hα K hK E' hE' δ₀ b n).eval (α n) := by
    filter_upwards [eventually_ge_atTop n] with N hN
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hN
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [← add_assoc, polySeq_succ, Polynomial.eval_add,
        termSeq_eval_eq_zero _ _ _ _ _ _ _ _ _ _ (by omega), add_zero]
      exact ih (by omega)
  exact tendsto_nhds_unique htend_eval
    (tendsto_const_nhds.congr' (hev_const.mono fun _ h ↦ h.symm))

/-! ### Theorem 3 (`theo3`) and Theorem 2 (`theo2`) -/

/-- For any `ρ ∈ (0, ∞]`, dense `K ⊆ ℂ_[p]`, countable `X ⊆ B(0, ρ)`, and dense subsets
`E α ⊆ ℂ_[p]` (`α ∈ X`) with `0 ∈ X → (E 0 ∩ K).Nonempty`, there exist uncountably many
analytic series `f : PowerSeries ℂ_[p]` with coefficients in `K`, radius `ρ`, and
`f.evalAt α ∈ E α` for all `α ∈ X`. -/
theorem theo3 {ρ : ℝ≥0∞} (hρ : 0 < ρ)
    {K : Set ℂ_[p]} (hK : Dense K)
    {X : Set ℂ_[p]} (hXc : X.Countable) (hXρ : ∀ α ∈ X, ‖α‖ₑ < ρ)
    {E : ℂ_[p] → Set ℂ_[p]} (hE : ∀ α ∈ X, Dense (E α))
    (hE0 : (0 : ℂ_[p]) ∈ X → (E 0 ∩ K).Nonempty) :
    ¬Countable {f : PowerSeries ℂ_[p] |
      (∀ n, f.coeff n ∈ K) ∧ f.radius = ρ ∧ ∀ α ∈ X, f.evalAt α ∈ E α} := by
  classical
  obtain ⟨g, hg_rad⟩ := exists_series_radius_eq (p := p) hρ
  obtain ⟨α, hα0, hα_inj, hα_ball, hX_sub⟩ := exists_inj_seq_ball (p := p) hρ hXc hXρ
  let E' : ℂ_[p] → Set ℂ_[p] := fun z ↦ if z ∈ X then E z else Set.univ
  have hE'_dense : ∀ z, Dense (E' z) := fun z ↦ by
    dsimp only [E']
    split_ifs with hz
    · exact hE z hz
    · exact dense_univ
  have hE'0_nonempty : (E' 0 ∩ K).Nonempty := by
    dsimp only [E']
    split_ifs with h0
    · exact hE0 h0
    · rw [Set.univ_inter]
      exact hK.nonempty
  obtain ⟨y₀, hy₀E, hy₀K⟩ := hE'0_nonempty
  let δ₀ : ℂ_[p] := y₀ - g.coeff 0
  have hδ₀K : g.coeff 0 + δ₀ ∈ K := by simpa [δ₀] using hy₀K
  have hδ₀E : g.coeff 0 + δ₀ ∈ E' 0 := by simpa [δ₀] using hy₀E
  have hg_α : ∀ n, ‖α n‖ₑ < g.radius := fun n ↦ hg_rad ▸ hα_ball n
  let Φ : (ℕ → Bool) → {f : PowerSeries ℂ_[p] |
      (∀ n, f.coeff n ∈ K) ∧ f.radius = ρ ∧ ∀ α ∈ X, f.evalAt α ∈ E α} := fun b ↦
    ⟨g + limitSeries g α hα0 hα_inj K hK E' hE'_dense δ₀ b, by
      let h := limitSeries g α hα0 hα_inj K hK E' hE'_dense δ₀ b
      have hh : h.IsEntire := limitSeries_isEntire g α hα0 hα_inj K hK E' hE'_dense δ₀ b
      refine ⟨fun n ↦ ?_, ?_, fun x hx ↦ ?_⟩
      · have hc := polySeq_coeff_mem_K g α hα0 hα_inj K hK E' hE'_dense hδ₀K b n n le_rfl
        simpa [h, limitSeries, PowerSeries.coeff_mk] using hc
      · rw [radius_add_of_isEntire hh, hg_rad]
      · obtain ⟨n, rfl⟩ := hX_sub hx
        have hev :=
          polySeq_evalAt_mem_E' g α hg_α hα0 hα_inj K hK E' hE'_dense hδ₀E b n n le_rfl
        have hres_g : g.IsRestricted ‖α n‖ := isRestricted_of_enorm_lt_radius (hg_α n)
        have hres_h : h.IsRestricted ‖α n‖ := hh.isRestricted _
        have hres_P : ((polySeq g α hα0 hα_inj K hK E' hE'_dense δ₀ b n : Polynomial ℂ_[p]) :
            PowerSeries ℂ_[p]).IsRestricted ‖α n‖ :=
          TauCeti.PowerSeries.isRestricted_polynomial _
        have hheq : h.evalAt (α n) =
            (polySeq g α hα0 hα_inj K hK E' hE'_dense δ₀ b n).eval (α n) :=
          limitSeries_evalAt_eq g α hα0 hα_inj K hK E' hE'_dense δ₀ b n
        have hadd : (g + h).evalAt (α n) =
            (g + (polySeq g α hα0 hα_inj K hK E' hE'_dense δ₀ b n : PowerSeries ℂ_[p])).evalAt
              (α n) := by
          rw [hres_g.evalAt_add hres_h le_rfl, hres_g.evalAt_add hres_P le_rfl, evalAt_coe,
            Polynomial.coe_aeval_eq_eval, hheq]
        rw [hadd]
        simpa [E', hx] using hev⟩
  have hΦ_inj : Function.Injective Φ := by
    intro b₁ b₂ hΦ
    by_contra hne
    have hdiff : ∃ m : ℕ, b₁ m ≠ b₂ m := Function.ne_iff.mp hne
    let m₀ : ℕ := Nat.find hdiff
    have hm₀ : b₁ m₀ ≠ b₂ m₀ := Nat.find_spec hdiff
    have hpre : ∀ j < m₀, b₁ j = b₂ j := fun j hj ↦
      by_contra fun hcon ↦ Nat.lt_irrefl j (hj.trans_le (Nat.find_min' hdiff hcon))
    have hP_eq :
        polySeq g α hα0 hα_inj K hK E' hE'_dense δ₀ b₁ m₀ =
          polySeq g α hα0 hα_inj K hK E' hE'_dense δ₀ b₂ m₀ :=
      polySeq_prefix_eq g α hα0 hα_inj K hK E' hE'_dense δ₀ hpre
    have hseries_eq :
        g + limitSeries g α hα0 hα_inj K hK E' hE'_dense δ₀ b₁ =
          g + limitSeries g α hα0 hα_inj K hK E' hE'_dense δ₀ b₂ :=
      congrArg Subtype.val hΦ
    have hlim_eq :
        limitSeries g α hα0 hα_inj K hK E' hE'_dense δ₀ b₁ =
          limitSeries g α hα0 hα_inj K hK E' hE'_dense δ₀ b₂ :=
      add_left_cancel hseries_eq
    have hcoeff_eq := congrArg (PowerSeries.coeff (m₀ + 1)) hlim_eq
    simp only [limitSeries, PowerSeries.coeff_mk, polySeq_succ, Polynomial.coeff_add,
      termSeq_coeff_self, hP_eq] at hcoeff_eq
    have hδ_eq :
        deltaSeq g α hα0 hα_inj K hK E' hE'_dense δ₀ b₁ m₀ =
          deltaSeq g α hα0 hα_inj K hK E' hE'_dense δ₀ b₂ m₀ :=
      mul_right_cancel₀ (vanishPoly_coeff_zero_ne_zero hα0 hα_inj m₀)
        (add_left_cancel hcoeff_eq)
    have hnorm_eq := congrArg norm hδ_eq
    rw [deltaSeq_norm, deltaSeq_norm] at hnorm_eq
    have hp_gt : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
    cases hb1 : b₁ m₀ <;> cases hb2 : b₂ m₀
    · exact absurd (hb1.trans hb2.symm) hm₀
    · rw [hb1, hb2] at hnorm_eq
      simp only [Bool.false_eq_true, ↓reduceIte] at hnorm_eq
      exact (zpow_right_strictMono₀ hp_gt (by omega)).ne hnorm_eq
    · rw [hb1, hb2] at hnorm_eq
      simp only [Bool.false_eq_true, ↓reduceIte] at hnorm_eq
      exact (zpow_right_strictMono₀ hp_gt (by omega)).ne hnorm_eq.symm
    · exact absurd (hb1.trans hb2.symm) hm₀
  intro hc
  have hcb : Countable (ℕ → Bool) := hΦ_inj.countable
  obtain ⟨f, hf⟩ := @exists_surjective_nat (ℕ → Bool) ⟨fun _ ↦ false⟩ hcb
  obtain ⟨n, hn⟩ := hf (fun m ↦ !(f m m))
  have hcontra := congrFun hn n
  simp at hcontra

private theorem dense_setOf_not_isAlgebraic :
    Dense {x : ℂ_[p] | ¬IsAlgebraic ℚ x} := by
  rw [Metric.dense_iff]
  intro z r hr
  by_contra hnone
  have hall : ∀ w : ℂ_[p], ‖w‖ₑ < ‖r‖ₑ → IsAlgebraic ℚ (z + w) := by
    intro w hw
    have hw_norm : ‖w‖ < r := by
      rw [← eNorm_norm w, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (norm_nonneg w), abs_of_pos hr] at hw
      exact (ENNReal.ofReal_lt_ofReal_iff hr).mp hw
    by_contra hnot
    apply hnone
    refine ⟨z + w, ?_, hnot⟩
    simpa [Metric.mem_ball, dist_eq_norm] using hw_norm
  let φ : {w : ℂ_[p] | ‖w‖ₑ < ‖r‖ₑ} → {y : ℂ_[p] | IsAlgebraic ℚ y} :=
    fun w ↦ ⟨z + w.1, hall w.1 w.2⟩
  have hφ_inj : Function.Injective φ := fun w₁ w₂ h ↦
    Subtype.ext (add_left_cancel (congrArg Subtype.val h))
  have hρ₀ : (0 : ℝ≥0∞) < ‖r‖ₑ := eNorm_pos.mpr hr.ne'
  have : Countable {y : ℂ_[p] | IsAlgebraic ℚ y} := (Algebraic.countable ℚ ℂ_[p]).to_subtype
  exact uncountable_ball_enorm p hρ₀ hφ_inj.countable

/-- For any `ρ ∈ (0, ∞]` and any subset `S ⊆ ℚ̄ ∩ B(0, ρ)` containing `0`, there exist uncountably
many `p`-adic transcendental analytic functions `f ∈ ℚ̄_ρ[[z]]` with `exceptionalSet f = S`. -/
theorem theo2 {ρ : ℝ≥0∞} (hρ : 0 < ρ)
    {S : Set ℂ_[p]} (hS : S ⊆ {α : ℂ_[p] | IsAlgebraic ℚ α ∧ ‖α‖ₑ < ρ})
    (h0 : (0 : ℂ_[p]) ∈ S) :
    ¬Countable {f : PowerSeries ℂ_[p] |
      isTranscendentalAnalytic f ∧
      (∀ n, IsAlgebraic ℚ (f.coeff n)) ∧
      f.radius = ρ ∧
      exceptionalSet f = S} := by
  classical
  let K : Set ℂ_[p] := {x : ℂ_[p] | IsAlgebraic ℚ x}
  let X : Set ℂ_[p] := {α : ℂ_[p] | IsAlgebraic ℚ α ∧ ‖α‖ₑ < ρ}
  let E : ℂ_[p] → Set ℂ_[p] := fun α ↦ if α ∈ S then K else {x : ℂ_[p] | ¬IsAlgebraic ℚ x}
  have hK_dense : Dense K := PadicComplex.dense_setOf_isAlgebraic p
  have hX_cnt : X.Countable := (Algebraic.countable ℚ ℂ_[p]).mono fun _ h ↦ h.1
  have hX_ball : ∀ α ∈ X, ‖α‖ₑ < ρ := fun _ h ↦ h.2
  have hE_dense : ∀ α ∈ X, Dense (E α) := fun α _ ↦ by
    dsimp only [E]
    split_ifs
    · exact hK_dense
    · exact dense_setOf_not_isAlgebraic
  have hE0 : (0 : ℂ_[p]) ∈ X → (E 0 ∩ K).Nonempty := fun _ ↦ by
    dsimp only [E]
    simp only [h0, ↓reduceIte, Set.inter_self]
    exact ⟨0, isAlgebraic_zero⟩
  have hunc := theo3 hρ hK_dense hX_cnt hX_ball hE_dense hE0
  have hsub :
      {f : PowerSeries ℂ_[p] |
        (∀ n, f.coeff n ∈ K) ∧ f.radius = ρ ∧ ∀ α ∈ X, f.evalAt α ∈ E α} ⊆
      {f : PowerSeries ℂ_[p] |
        isTranscendentalAnalytic f ∧ (∀ n, IsAlgebraic ℚ (f.coeff n)) ∧
        f.radius = ρ ∧ exceptionalSet f = S} ∪
      {f : PowerSeries ℂ_[p] |
        (∀ n, f.coeff n ∈ algSubfield p) ∧ f.radius = ρ ∧ ¬isTranscendentalAnalytic f} := by
    intro f ⟨hfK, hfρ, hfE⟩
    by_cases htr : isTranscendentalAnalytic f
    · refine Or.inl ⟨htr, hfK, hfρ, Set.Subset.antisymm ?_ ?_⟩
      · intro α hα
        rw [mem_exceptionalSet, hfρ] at hα
        have hαX : α ∈ X := ⟨hα.2.1, hα.1⟩
        have hαE := hfE α hαX
        dsimp only [E] at hαE
        split_ifs at hαE with hαS
        · exact hαS
        · exact absurd hα.2.2 hαE
      · intro α hαS
        have hαX := hS hαS
        have hαE := hfE α hαX
        dsimp only [E] at hαE
        simp only [hαS, ↓reduceIte] at hαE
        rw [mem_exceptionalSet, hfρ]
        exact ⟨hαX.2, hαX.1, hαE⟩
    · refine Or.inr ⟨fun n ↦ mem_algSubfield.mpr (hfK n), hfρ, htr⟩
  intro hcnt
  have halg_cnt :
      {f : PowerSeries ℂ_[p] |
        (∀ n, f.coeff n ∈ algSubfield p) ∧ f.radius = ρ ∧ ¬isTranscendentalAnalytic f}.Countable :=
    corollary1_countable_algebraic (algSubfield p) (countable_algSubfield p) hρ
  have hunion_cnt :
      ({f : PowerSeries ℂ_[p] |
        isTranscendentalAnalytic f ∧ (∀ n, IsAlgebraic ℚ (f.coeff n)) ∧
        f.radius = ρ ∧ exceptionalSet f = S} ∪
      {f : PowerSeries ℂ_[p] |
        (∀ n, f.coeff n ∈ algSubfield p) ∧
        f.radius = ρ ∧ ¬isTranscendentalAnalytic f}).Countable :=
    Set.Countable.union (Set.countable_coe_iff.mpr hcnt) halg_cnt
  exact hunc (Set.countable_coe_iff.mp (hunion_cnt.mono hsub))

end DensePerturbation

end Papers.arxiv_2407_13015
