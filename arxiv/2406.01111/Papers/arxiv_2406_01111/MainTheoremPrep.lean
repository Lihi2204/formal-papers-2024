module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Hilgart, "On split families of Thue
   equations with linear recurrence sequences as factors", arXiv:2406.01111,
   https://arxiv.org/abs/2406.01111. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_01111.ExpLowerBoundBadType
public import PaperLib.NumberTheory.Height.PolyEval
public import TauCeti.NumberTheory.Height.Absolute

import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.RingTheory.PowerBasis
import TauCeti.NumberTheory.NumberField.Global.Places.Height

/-!
# Splitting-Field Height Bounds and Siegel's Identity (`main.tex:690–765`)

This module formalizes the first half of Section 3.2 of Tobias Hilgart, *"On split families of
Thue equations with linear recurrence sequences as factors"* (`arXiv:2406.01111v1`):

1. **Splitting-field roots & Weil height bounds**: lifting $\alpha^{(i)}(n)$ to roots
   $\alpha_L(i)$ in the splitting field $L(n)$ of $f_n(X, 1)$ over $\mathbb{Q}$ and bounding
   $h(\alpha_L(i)) = O(n)$ via the Mahler measure (`TauCeti.log_mahlerMeasure_eq_mul_absLogHeight₁`)
   and Lemma 3 (`lem:rootapprox`).
2. **Siegel's $S$-unit identity (`siegel_sUnit_equation`, Eq. 17) & linear form upper bound
   (`linearForm_upper_bound`, Eq. 18)**: rewriting Siegel's identity for a solution of type $j$
   and bounding $|\Lambda| = O(|y|^{-2} \gamma^{-2n}) > 0$.
3. **Section 3.2 Weil height discrepancy (`errata_unit_height_bound_counterexample`)**:
   explicit unit-power witness in `exampleSplitRecurrenceFamily.FieldK` showing that the bound
   $h(\beta^{(k)}) \le \sum h(b_c) h(\eta_c^{(k)})$ claimed from Equation (9) at `main.tex:746`
   fails (see `README.md`, `## Formalization Notes`).
-/

@[expose] public section

open Filter Module NumberField NumberField.InfinitePlace NumberField.Units
open Polynomial TauCeti TauCeti.GlobalNumberFields TauCeti.NumberField TauCeti.NumberField.Units
open scoped BigOperators NumberField

namespace Papers.arxiv_2406_01111

/-! ### Elementary Analytic and Field-Degree Helpers -/

/-- Elementary inequality $\log u \le 2\sqrt{u}$ for all $u > 0$. -/
theorem log_le_two_sqrt {u : ℝ} (hu : 0 < u) : Real.log u ≤ 2 * Real.sqrt u := by
  have hsqrt_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have hlog : Real.log (Real.sqrt u) ≤ Real.sqrt u - 1 := Real.log_le_sub_one_of_pos hsqrt_pos
  have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu.le
  calc Real.log u = Real.log (Real.sqrt u ^ 2) := by rw [hsq]
    _ = 2 * Real.log (Real.sqrt u) := by rw [Real.log_pow]; norm_num
    _ ≤ 2 * (Real.sqrt u - 1) := by linarith
    _ ≤ 2 * Real.sqrt u := by linarith

private theorem abs_log_one_add_le_two_mul {z : ℝ} (hz : |z| ≤ 1 / 2) :
    |Real.log (1 + z)| ≤ 2 * |z| := by
  obtain ⟨hz_lo, hz_hi⟩ := abs_le.mp hz
  have h1z_pos : 0 < 1 + z := by linarith
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have hinv_pos : 0 < (1 + z)⁻¹ := inv_pos.mpr h1z_pos
    have hlog_inv := Real.log_le_sub_one_of_pos hinv_pos
    rw [Real.log_inv] at hlog_inv
    have hsub : (1 + z)⁻¹ - 1 = (-z) / (1 + z) := by field_simp [h1z_pos.ne']; ring
    rw [hsub] at hlog_inv
    have hdiv_le : (-z) / (1 + z) ≤ 2 * |z| := by
      rw [div_le_iff₀ h1z_pos]
      have habs := neg_le_abs z
      nlinarith [abs_nonneg z]
    linarith
  · have hlog := Real.log_le_sub_one_of_pos h1z_pos
    have habs := le_abs_self z
    linarith [abs_nonneg z]

/-- Exponential growth dominates polynomial growth: for any $k \in \mathbb{N}$, $c > 0$, and
$b > 1$, $c n^k \le b^n$ for all sufficiently large $n \in \mathbb{N}$. -/
theorem exists_const_mul_pow_le_pow (k : ℕ) {c b : ℝ} (hc : 0 < c) (hb : 1 < b) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, c * (n : ℝ) ^ k ≤ b ^ n := by
  have hb_pos : 0 < b := zero_lt_one.trans hb
  let L : ℝ := Real.log b
  have hlog_pos : 0 < L := Real.log_pos hb
  let C0 : ℝ := c * ((k + 1).factorial : ℝ) / L ^ (k + 1)
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (max 1 (C0 + 1))
  refine ⟨n₀, fun n hn ↦ ?_⟩
  have hmax_lt : max 1 (C0 + 1) < (n : ℝ) := lt_of_lt_of_le hn₀ (by exact_mod_cast hn)
  have hn_gt : C0 + 1 < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hmax_lt
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hmax_lt.le)
  have hexp := Real.sum_le_exp_of_nonneg (show 0 ≤ (n : ℝ) * L by positivity) (k + 2)
  have hmem : k + 1 ∈ Finset.range (k + 2) := Finset.mem_range.mpr (by omega)
  have hterm : ((n : ℝ) * L) ^ (k + 1) / ((k + 1).factorial : ℝ) ≤
      Real.exp ((n : ℝ) * L) :=
    (Finset.single_le_sum (fun m _ ↦ by positivity) hmem).trans hexp
  have hexp_eq : Real.exp ((n : ℝ) * L) = b ^ n := by
    dsimp [L]
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hb_pos]
    ring_nf
  rw [hexp_eq, mul_pow, div_le_iff₀ (by positivity)] at hterm
  have hc_le : C0 ≤ (n : ℝ) := by linarith
  have hc_mul : c * ((k + 1).factorial : ℝ) ≤ (n : ℝ) * L ^ (k + 1) :=
    (div_le_iff₀ (by positivity)).mp hc_le
  have hfac_pos : (0 : ℝ) < ((k + 1).factorial : ℝ) := by positivity
  calc c * (n : ℝ) ^ k
      = (c * ((k + 1).factorial : ℝ)) * (n : ℝ) ^ k / ((k + 1).factorial : ℝ) := by
          field_simp [hfac_pos.ne']
    _ ≤ ((n : ℝ) * L ^ (k + 1)) * (n : ℝ) ^ k / ((k + 1).factorial : ℝ) := by gcongr
    _ = (n : ℝ) ^ (k + 1) * L ^ (k + 1) / ((k + 1).factorial : ℝ) := by
          rw [pow_succ']; ring
    _ ≤ b ^ n := by rw [div_le_iff₀ hfac_pos]; exact hterm

/-- Splitting field degree bound: $[K_f : K] \le (\deg f)!$ for any nonzero polynomial $f \in K[X]$
of degree $\le m$. -/
theorem finrank_splittingField_le_factorial {K : Type*} [Field K] :
    ∀ (m : ℕ) (f : K[X]), f ≠ 0 → f.natDegree ≤ m →
      Module.finrank K f.SplittingField ≤ m.factorial
  | 0, f, hf, hdeg => by
    have hdeg0 : f.natDegree = 0 := Nat.eq_zero_of_le_zero hdeg
    have hspl : (f.map (algebraMap K K)).Splits :=
      Polynomial.Splits.of_natDegree_le_one (by rw [natDegree_map, hdeg0]; omega)
    let φ : f.SplittingField →ₐ[K] K := Polynomial.SplittingField.lift f hspl
    have hle := LinearMap.finrank_le_finrank_of_injective (f := φ.toLinearMap) φ.injective
    simpa using hle
  | m + 1, f, hf, hdeg => by
    classical
    by_cases hu : IsUnit f
    · have hdeg0 : f.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      exact (finrank_splittingField_le_factorial 0 f hf (le_of_eq hdeg0)).trans
        (Nat.factorial_le (Nat.zero_le (m + 1)))
    · obtain ⟨p, hp_irr, hp_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hu hf
      have hp_ne : p ≠ 0 := hp_irr.ne_zero
      have hp_deg_le : p.natDegree ≤ m + 1 := (Polynomial.natDegree_le_of_dvd hp_dvd hf).trans hdeg
      let K' := AdjoinRoot p
      have : Fact (Irreducible p) := ⟨hp_irr⟩
      have hfin_K' : Module.finrank K K' = p.natDegree := (AdjoinRoot.powerBasis hp_ne).finrank
      have hp_spl : (p.map (algebraMap K f.SplittingField)).Splits :=
        (Polynomial.SplittingField.splits f).of_dvd (Polynomial.map_ne_zero hf)
          (Polynomial.map_dvd (algebraMap K f.SplittingField) hp_dvd)
      obtain ⟨α, hα_root⟩ := hp_spl.exists_eval_eq_zero
        (by rw [Polynomial.degree_map]
            exact (Polynomial.natDegree_pos_iff_degree_pos.mp hp_irr.natDegree_pos).ne')
      have hα_aeval : Polynomial.aeval α p = 0 := by
        rwa [Polynomial.aeval_def, ← Polynomial.eval_map]
      let ι : K' →ₐ[K] f.SplittingField :=
        AdjoinRoot.liftAlgHom p (Algebra.ofId K f.SplittingField) α hα_aeval
      let _ : Algebra K' f.SplittingField := RingHom.toAlgebra ι.toRingHom
      have _ : IsScalarTower K K' f.SplittingField :=
        IsScalarTower.of_algebraMap_eq' ι.comp_algebraMap.symm
      let f' : K'[X] := f.map (algebraMap K K')
      have hf'_ne : f' ≠ 0 := Polynomial.map_ne_zero hf
      have ha_root : f'.IsRoot (AdjoinRoot.root p) := by
        rw [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def]
        obtain ⟨q, hfq⟩ := hp_dvd
        rw [hfq, Polynomial.aeval_mul, AdjoinRoot.aeval_eq p, AdjoinRoot.mk_self, zero_mul]
      obtain ⟨h, hfh⟩ := Polynomial.dvd_iff_isRoot.mpr ha_root
      have hh_ne : h ≠ 0 := right_ne_zero_of_mul (hfh ▸ hf'_ne)
      have hh_deg : h.natDegree ≤ m := by
        have hsum := Polynomial.natDegree_mul (X_sub_C_ne_zero (AdjoinRoot.root p)) hh_ne
        rw [← hfh, natDegree_X_sub_C, natDegree_map] at hsum
        omega
      have heq1 : f.SplittingField ≃ₐ[K'] f'.SplittingField :=
        Polynomial.IsSplittingField.algEquiv f.SplittingField f'
      have : Polynomial.IsSplittingField K' h.SplittingField f' := by
        refine ⟨?_, ?_⟩
        · rw [hfh, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
          exact Polynomial.Splits.mul (Polynomial.Splits.X_sub_C _)
            (Polynomial.SplittingField.splits h)
        · have hsub : h.rootSet h.SplittingField ⊆ f'.rootSet h.SplittingField := by
            intro x hx
            rw [Polynomial.mem_rootSet] at hx ⊢
            refine ⟨hf'_ne, ?_⟩
            rw [hfh, Polynomial.aeval_mul, hx.2, mul_zero]
          rw [eq_top_iff, ← Polynomial.SplittingField.adjoin_rootSet h]
          exact Algebra.adjoin_mono hsub
      have heq2 : f'.SplittingField ≃ₐ[K'] h.SplittingField :=
        (Polynomial.IsSplittingField.algEquiv h.SplittingField f').symm
      have hfin_tower := Module.finrank_mul_finrank K K' f.SplittingField
      rw [hfin_K', heq1.toLinearEquiv.finrank_eq, heq2.toLinearEquiv.finrank_eq] at hfin_tower
      have hih := finrank_splittingField_le_factorial m h hh_ne hh_deg
      calc Module.finrank K f.SplittingField
          = p.natDegree * Module.finrank K' h.SplittingField := hfin_tower.symm
        _ ≤ (m + 1) * m.factorial := Nat.mul_le_mul hp_deg_le hih
        _ = (m + 1).factorial := (Nat.factorial_succ m).symm

namespace SplitRecurrenceFamily

variable {d : ℕ} (F : SplitRecurrenceFamily d)

/-! ### Splitting-Field Roots and Mahler-Measure Weil Height Bounds -/

private theorem approxRoot_zero_isBigO_one :
    IsBigOSeq (fun n ↦ F.approxRoot n ⟨0, by have := F.hd; omega⟩)
      (fun n ↦ (F.γ ⟨1, by have := F.hd; omega⟩) ^ n) := by
  have hd := F.hd
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have hγ1_ge1 : 1 ≤ F.γ i1 := F.one_le_γ_of_one_le (by dsimp [i1]; omega)
  obtain ⟨_, ⟨hγ0, _, n₀, hn₀⟩ | ⟨hγ0_pos, _⟩⟩ := F.dominant i0
  · refine ⟨1, zero_lt_one, max F.rootThreshold n₀, fun n hn ↦ ?_⟩
    dsimp only
    have hG0 : F.G i0 n = 0 := hn₀ n (le_of_max_le_right hn)
    have happ := F.abs_approxRoot_sub_G_le (le_of_max_le_left hn) i0
    rw [hG0, Int.cast_zero, sub_zero] at happ
    have hp : (1 : ℝ) ≤ (F.γ i1) ^ n := one_le_pow₀ hγ1_ge1
    nlinarith
  · obtain ⟨c, hc, n₀, hn₀⟩ := (F.cor_rootbounds_abs_isBigTheta hγ0_pos).1
    have hγ0_le : F.γ i0 ≤ F.γ i1 :=
      (F.γ_lt_of_lt_of_lt_sub_two (i := i0) (j := i1)
        (Fin.lt_def.mpr (by dsimp [i0, i1]; omega)) (by dsimp [i0]; omega)).le
    refine ⟨c, hc, n₀, fun n hn ↦ (hn₀ n hn).trans ?_⟩
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (F.γ_nonneg i0) hγ0_le n) hc.le

private theorem approxRoot_isBigO_topRoot (i : Fin d) :
    IsBigOSeq (fun n ↦ F.approxRoot n i) (fun n ↦ F.topRoot ^ n) := by
  have hd := F.hd
  by_cases hi0 : i.1 = 0
  · have hieq : i = ⟨0, by omega⟩ := Fin.ext hi0
    rw [hieq]
    obtain ⟨c, hc, n₀, hn₀⟩ := F.approxRoot_zero_isBigO_one
    have hγ1_le : F.γ ⟨1, by omega⟩ ≤ F.topRoot :=
      (F.γ_lt_of_lt_of_lt_sub_two (i := ⟨1, by omega⟩) (j := ⟨d - 1, by omega⟩)
        (Fin.lt_def.mpr (by simp; omega)) (by simp; omega)).le
    refine ⟨c, hc, n₀, fun n hn ↦ (hn₀ n hn).trans ?_⟩
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (F.γ_nonneg _) hγ1_le n) hc.le
  · have hγi_ge1 : 1 ≤ F.γ i := F.one_le_γ_of_one_le (by omega)
    obtain ⟨c, hc, n₀, hn₀⟩ := (F.cor_rootbounds_abs_isBigTheta (zero_lt_one.trans_le hγi_ge1)).1
    have hγi_le : F.γ i ≤ F.topRoot := by
      rcases eq_or_ne i.1 (d - 1) with hid | hid
      · have hieq : i = ⟨d - 1, by omega⟩ := Fin.ext hid; rw [hieq]; rfl
      · rcases eq_or_ne i.1 (d - 2) with hip | hip
        · have hieq : i = ⟨d - 2, by omega⟩ := Fin.ext hip
          rw [hieq, F.γ_penult_eq_last, topRoot_def]
        · exact (F.γ_lt_of_lt_of_lt_sub_two (i := i) (j := ⟨d - 1, by omega⟩)
            (Fin.lt_def.mpr (by dsimp; omega)) (by omega)).le
    refine ⟨c, hc, n₀, fun n hn ↦ (hn₀ n hn).trans ?_⟩
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (F.γ_nonneg i) hγi_le n) hc.le

private theorem approxRoot_penult_sub_last_isBigO :
    IsBigOSeq
      (fun n ↦ F.approxRoot n ⟨d - 2, by have := F.hd; omega⟩ -
        F.approxRoot n ⟨d - 1, by have := F.hd; omega⟩)
      (fun n ↦ |F.δLast| ^ n) := by
  have hd := F.hd
  have hγ_pos : 0 < F.topRoot := zero_lt_one.trans F.one_le_anteRoot_and_one_lt_topRoot.2
  have hδ_pos : 0 < |F.δLast| := F.abs_δLast_pos
  obtain ⟨epsL, hepsL, hlast⟩ := F.approxRoot_last_twoTerm
  obtain ⟨epsP, hepsP, hpen⟩ := F.approxRoot_penult_twoTerm
  obtain ⟨nL, hnL⟩ := hepsL 1 zero_lt_one
  obtain ⟨nP, hnP⟩ := hepsP 1 zero_lt_one
  refine ⟨|F.topCoeff| * 2 + |F.hLast| + 1, by positivity,
    max F.rootThreshold (max nL nP), fun n hn ↦ ?_⟩
  dsimp only
  have hn_rt : F.rootThreshold ≤ n := le_of_max_le_left hn
  have heL := hnL n (le_trans (le_max_left _ _) (le_of_max_le_right hn))
  have heP := hnP n (le_trans (le_max_right _ _) (le_of_max_le_right hn))
  dsimp only at heL heP
  rw [abs_of_nonneg (pow_nonneg (div_nonneg hδ_pos.le hγ_pos.le) n), one_mul] at heL heP
  rw [hpen n hn_rt, hlast n hn_rt]
  have hdiff :
      F.topCoeff * F.topRoot ^ n * (1 + epsP n) -
        F.topCoeff * F.topRoot ^ n *
          (1 + (F.hLast / F.topCoeff) * (F.δLast / F.topRoot) ^ n + epsL n) =
      F.topCoeff * F.topRoot ^ n * epsP n -
        F.hLast * F.δLast ^ n -
        F.topCoeff * F.topRoot ^ n * epsL n := by
    have hden : F.topCoeff * F.topRoot ^ n ≠ 0 :=
      mul_ne_zero F.topCoeff_ne_zero (pow_pos hγ_pos n).ne'
    rw [div_pow]
    field_simp [hden, F.topCoeff_ne_zero]
    ring
  rw [hdiff]
  have h1 : |F.topCoeff * F.topRoot ^ n * epsP n| ≤ |F.topCoeff| * |F.δLast| ^ n := by
    rw [abs_mul, abs_mul, abs_pow, abs_of_pos hγ_pos]
    calc |F.topCoeff| * F.topRoot ^ n * |epsP n|
        ≤ |F.topCoeff| * F.topRoot ^ n * (|F.δLast| / F.topRoot) ^ n := by gcongr
      _ = |F.topCoeff| * |F.δLast| ^ n := by
          rw [div_pow, mul_assoc, mul_div_cancel₀ _ (pow_pos hγ_pos n).ne']
  have h2 : |F.topCoeff * F.topRoot ^ n * epsL n| ≤ |F.topCoeff| * |F.δLast| ^ n := by
    rw [abs_mul, abs_mul, abs_pow, abs_of_pos hγ_pos]
    calc |F.topCoeff| * F.topRoot ^ n * |epsL n|
        ≤ |F.topCoeff| * F.topRoot ^ n * (|F.δLast| / F.topRoot) ^ n := by gcongr
      _ = |F.topCoeff| * |F.δLast| ^ n := by
          rw [div_pow, mul_assoc, mul_div_cancel₀ _ (pow_pos hγ_pos n).ne']
  have h3 : |F.hLast * F.δLast ^ n| = |F.hLast| * |F.δLast| ^ n := by
    rw [abs_mul, abs_pow]
  have htri1 := abs_sub (F.topCoeff * F.topRoot ^ n * epsP n - F.hLast * F.δLast ^ n)
    (F.topCoeff * F.topRoot ^ n * epsL n)
  have htri2 := abs_sub (F.topCoeff * F.topRoot ^ n * epsP n) (F.hLast * F.δLast ^ n)
  have hδ_pow_nn : 0 ≤ |F.δLast| ^ n := pow_nonneg hδ_pos.le n
  linarith

/-- Lifting the $d$ real roots $\alpha^{(i)}(n)$ into the splitting field $L(n)$ of `F.polyQ n`
along a real embedding $\sigma_L : L(n) \to+* \mathbb{R}$. -/
theorem exists_realEmbedding_splittingField_polyQ {n : ℕ} (hn : F.rootThreshold ≤ n) :
    ∃ (σL : (F.polyQ n).SplittingField →+* ℝ) (αL : Fin d → (F.polyQ n).SplittingField),
      (∀ i, Polynomial.aeval (αL i) (F.polyQ n) = 0) ∧
      (∀ i, σL (αL i) = F.approxRoot n i) := by
  have hd := F.hd
  have hpoly_R : (F.polyQ n).map (algebraMap ℚ ℝ) =
      ∏ i : Fin d, (X - C (F.approxRoot n i)) := by
    have h1 := F.thueSplitUnivar_map_eq_prod (RingHom.id ℝ) hn
    simp only [RingHom.id_comp, RingHom.id_apply] at h1
    have hcomp : (algebraMap ℚ ℝ).comp (Int.castRingHom ℚ) = Int.castRingHom ℝ :=
      RingHom.ext_int _ _
    rw [polyQ_def, Polynomial.map_map, hcomp, h1]
  have hsplits_R : ((F.polyQ n).map (algebraMap ℚ ℝ)).Splits := by
    rw [hpoly_R]
    exact Polynomial.Splits.prod fun i _ ↦ Polynomial.Splits.X_sub_C _
  let σL : (F.polyQ n).SplittingField →+* ℝ :=
    (Polynomial.SplittingField.lift (F.polyQ n) hsplits_R).toRingHom
  have hsplits_L : ((F.polyQ n).map (algebraMap ℚ (F.polyQ n).SplittingField)).Splits :=
    Polynomial.SplittingField.splits (F.polyQ n)
  have hmonic_L : ((F.polyQ n).map (algebraMap ℚ (F.polyQ n).SplittingField)).Monic :=
    ((thueSplitUnivar_monic (by omega) F.G n).map (Int.castRingHom ℚ)).map _
  have hprod_L : (F.polyQ n).map (algebraMap ℚ (F.polyQ n).SplittingField) =
      (((F.polyQ n).map (algebraMap ℚ (F.polyQ n).SplittingField)).roots.map
        fun r ↦ X - C r).prod :=
    hsplits_L.eq_prod_roots_of_monic hmonic_L
  have hmap_comp : σL.comp (algebraMap ℚ (F.polyQ n).SplittingField) = algebraMap ℚ ℝ := by
    ext q
    exact (Polynomial.SplittingField.lift (F.polyQ n) hsplits_R).commutes q
  have hprod_R : (∏ i : Fin d, (X - C (F.approxRoot n i))) =
      (((F.polyQ n).map (algebraMap ℚ (F.polyQ n).SplittingField)).roots.map
        fun r ↦ X - C (σL r)).prod := by
    conv_lhs =>
      rw [← hpoly_R, ← hmap_comp, ← Polynomial.map_map, hprod_L,
        Polynomial.map_multiset_prod, Multiset.map_map]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun r _ ↦ by simp)
  have hex : ∀ i : Fin d,
      ∃ r ∈ ((F.polyQ n).map (algebraMap ℚ (F.polyQ n).SplittingField)).roots,
        σL r = F.approxRoot n i := by
    intro i
    have hev := congrArg (fun p : ℝ[X] ↦ p.eval (F.approxRoot n i)) hprod_R
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C] at hev
    have hzero : ∏ j : Fin d, (F.approxRoot n i - F.approxRoot n j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [hzero, Polynomial.eval_multiset_prod, Multiset.map_map] at hev
    obtain ⟨m_zero, hm_mem, hm_eq⟩ :=
      Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hev.symm)
    dsimp only [Function.comp_apply] at hm_eq
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hm_eq
    exact ⟨m_zero, hm_mem, hm_eq.symm⟩
  choose αL hαL_mem hαL_eq using hex
  refine ⟨σL, αL, fun i ↦ ?_, hαL_eq⟩
  have hne_L : (F.polyQ n).map (algebraMap ℚ (F.polyQ n).SplittingField) ≠ 0 :=
    hmonic_L.ne_zero
  have hr := (Polynomial.mem_roots hne_L).mp (hαL_mem i)
  rwa [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def] at hr

/-- For every root $x$ of `F.polyQ n`, its logarithmic Weil height satisfies $h(x) = O(n)$
via the Mahler measure identity (`TauCeti.log_mahlerMeasure_eq_mul_absLogHeight₁`,
`main.tex:742`). -/
theorem absLogHeight₁_root_polyQ_isBigO :
    ∃ C > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ {K : Type*} [Field K] [CharZero K] (x : K),
        Polynomial.aeval x (F.polyQ n) = 0 →
        absLogHeight₁ x ≤ C * (n : ℝ) := by
  have hd := F.hd
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  choose cR hcR nR hnR using fun i : Fin d ↦ F.approxRoot_isBigO_topRoot i
  let Cα : ℝ := 1 + Finset.univ.sup' Finset.univ_nonempty cR
  have hCα_ge1 : 1 ≤ Cα := by
    obtain ⟨i, hi⟩ := Finset.univ_nonempty (α := Fin d)
    have := hcR i; have := Finset.le_sup' cR hi; dsimp [Cα]; linarith
  have hCα_pos : 0 < Cα := zero_lt_one.trans_le hCα_ge1
  have hγ_gt1 : 1 < F.topRoot := F.one_le_anteRoot_and_one_lt_topRoot.2
  have hγ_pos : 0 < F.topRoot := zero_lt_one.trans hγ_gt1
  let C : ℝ := Real.log Cα + Real.log F.topRoot
  have hC_pos : 0 < C := by
    have h1 : 0 < Real.log Cα := Real.log_pos (by
      obtain ⟨i, hi⟩ := Finset.univ_nonempty (α := Fin d)
      have := hcR i; have := Finset.le_sup' cR hi; dsimp [Cα]; linarith)
    have h2 : 0 < Real.log F.topRoot := Real.log_pos hγ_gt1
    positivity
  refine ⟨C, hC_pos, max (max F.rootThreshold (Finset.univ.sup nR)) 1, fun n hn K _ _ x hx ↦ ?_⟩
  have hn_rt : F.rootThreshold ≤ n := le_trans (le_max_left _ _) (le_of_max_le_left hn)
  have hn_R : Finset.univ.sup nR ≤ n := le_trans (le_max_right _ _) (le_of_max_le_left hn)
  have hn_1 : 1 ≤ n := le_of_max_le_right hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_1
  have hirr : Irreducible (F.polyQ n) := F.irreducible_polyQ hn_rt
  have hmonic : (F.polyQ n).Monic :=
    (thueSplitUnivar_monic (by omega) F.G n).map (Int.castRingHom ℚ)
  have hmin : minpoly ℚ x = F.polyQ n :=
    (minpoly.eq_of_irreducible_of_monic hirr hx hmonic).symm
  have hdeg : (minpoly ℚ x).natDegree = d := by
    rw [hmin, polyQ_def, (thueSplitUnivar_monic (by omega) F.G n).natDegree_map,
      natDegree_thueSplitUnivar]
  have hmm := TauCeti.log_mahlerMeasure_eq_mul_absLogHeight₁ x
  rw [hdeg] at hmm
  have hprim : primitiveMinpoly x = thueSplitUnivar d F.G n := by
    have hirr_Z : Irreducible (thueSplitUnivar d F.G n) :=
      (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
        (thueSplitUnivar_monic (by omega) F.G n).isPrimitive).mpr hirr
    have hlc : 0 < (thueSplitUnivar d F.G n).leadingCoeff := by
      rw [(thueSplitUnivar_monic (by omega) F.G n).leadingCoeff]; exact zero_lt_one
    have hPx : Polynomial.aeval x (thueSplitUnivar d F.G n) = 0 := by
      rw [← Polynomial.aeval_map_algebraMap ℚ, algebraMap_int_eq]; exact hx
    exact TauCeti.primitiveMinpoly_eq_of_irreducible hirr_Z hlc hPx
  have hpoly_C : (minpoly ℚ x).map (algebraMap ℚ ℂ) =
      ∏ i : Fin d, (X - Polynomial.C ((F.approxRoot n i : ℝ) : ℂ)) := by
    rw [hmin, polyQ_def]
    have hcomp1 : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ :=
      RingHom.ext_int _ _
    have hcomp2 : Complex.ofRealHom.comp (Int.castRingHom ℝ) = Int.castRingHom ℂ :=
      RingHom.ext_int _ _
    rw [Polynomial.map_map, hcomp1, ← hcomp2]
    exact F.thueSplitUnivar_map_eq_prod Complex.ofRealHom hn_rt
  have haroots : (minpoly ℚ x).aroots ℂ =
      Finset.univ.val.map (fun i : Fin d ↦ ((F.approxRoot n i : ℝ) : ℂ)) := by
    have hmap_eq :
        Multiset.map (fun i : Fin d ↦ X - Polynomial.C ((F.approxRoot n i : ℝ) : ℂ))
          Finset.univ.val =
        Multiset.map (fun r ↦ X - Polynomial.C r)
          (Multiset.map (fun i : Fin d ↦ ((F.approxRoot n i : ℝ) : ℂ)) Finset.univ.val) := by
      rw [Multiset.map_map]; rfl
    rw [Polynomial.aroots_def, hpoly_C, Finset.prod_eq_multiset_prod, hmap_eq,
      Polynomial.roots_multiset_prod_X_sub_C]
  have hmm_le : TauCeti.mahlerMeasure x ≤ (Cα * F.topRoot ^ n) ^ d := by
    rw [TauCeti.mahlerMeasure_eq_leadingCoeff_mul_prod, hprim,
      (thueSplitUnivar_monic (by omega) F.G n).leadingCoeff, Int.cast_one, one_mul,
      haroots, Multiset.map_map]
    change (∏ i : Fin d, max (1 : ℝ) ‖((F.approxRoot n i : ℝ) : ℂ)‖) ≤ _
    have hfac : ∀ i ∈ (Finset.univ : Finset (Fin d)),
        max (1 : ℝ) ‖((F.approxRoot n i : ℝ) : ℂ)‖ ≤ Cα * F.topRoot ^ n := by
      intro i _
      rw [Complex.norm_real, Real.norm_eq_abs]
      have h1 := hnR i n ((Finset.le_sup (Finset.mem_univ i)).trans hn_R)
      dsimp only at h1
      have hc_le : cR i ≤ Cα :=
        (Finset.le_sup' cR (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
      have hterm : |F.approxRoot n i| ≤ Cα * F.topRoot ^ n :=
        h1.trans (mul_le_mul_of_nonneg_right hc_le (pow_nonneg hγ_pos.le n))
      refine max_le ?_ hterm
      calc (1 : ℝ) ≤ Cα * 1 := by linarith
        _ ≤ Cα * F.topRoot ^ n :=
            mul_le_mul_of_nonneg_left (one_le_pow₀ hγ_gt1.le) hCα_pos.le
    calc ∏ i : Fin d, max (1 : ℝ) ‖((F.approxRoot n i : ℝ) : ℂ)‖
        ≤ ∏ _i : Fin d, (Cα * F.topRoot ^ n) :=
          Finset.prod_le_prod₀ (fun i _ ↦ zero_le_one.trans (le_max_left _ _)) hfac
      _ = (Cα * F.topRoot ^ n) ^ d := by simp
  have hmm_pos : 0 < TauCeti.mahlerMeasure x :=
    zero_lt_one.trans_le (TauCeti.one_le_mahlerMeasure x)
  have hlog_mm := Real.log_le_log hmm_pos hmm_le
  rw [Real.log_pow, Real.log_mul hCα_pos.ne' (pow_pos hγ_pos n).ne', Real.log_pow] at hlog_mm
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hmul_le : (d : ℝ) * absLogHeight₁ x ≤ (d : ℝ) * (C * (n : ℝ)) := by
    calc (d : ℝ) * absLogHeight₁ x = Real.log (TauCeti.mahlerMeasure x) := hmm.symm
      _ ≤ (d : ℝ) * (Real.log Cα + (n : ℝ) * Real.log F.topRoot) := hlog_mm
      _ ≤ (d : ℝ) * ((n : ℝ) * Real.log Cα + (n : ℝ) * Real.log F.topRoot) := by
          gcongr
          exact le_mul_of_one_le_left (Real.log_nonneg hCα_ge1) hn_ge1
      _ = (d : ℝ) * (C * (n : ℝ)) := by dsimp [C]; ring
  exact le_of_mul_le_mul_left hmul_le hd_pos

/-! ### Siegel's $S$-Unit Identity and Linear Form Upper Bound (Eqs. (17)–(18)) -/

/-- **Equation (17) (`eq:Siegel_S-unit`)**: for $j, k, l \in \mathrm{Fin}\ d$ with $j \ne l$
(applied with pairwise distinct $j, k, l$) and any solution $(x, y)$ with $|f_n(x, y)| = 1$
($n \ge \text{rootThreshold}$),
$\frac{\alpha^{(l)} - \alpha^{(k)}}{\alpha^{(j)} - \alpha^{(l)}} \frac{\beta^{(j)}}{\beta^{(k)}} + 1
= \frac{\alpha^{(j)} - \alpha^{(k)}}{\alpha^{(j)} - \alpha^{(l)}}
\frac{\beta^{(l)}}{\beta^{(k)}}$. -/
theorem siegel_sUnit_equation {n : ℕ} (hn : F.rootThreshold ≤ n)
    {x y : ℤ} (hsol : |thueSplitEval d F.G n x y| = 1)
    {j k l : Fin d} (hjl : j ≠ l) :
    ((F.approxRoot n l - F.approxRoot n k) / (F.approxRoot n j - F.approxRoot n l)) *
        (F.betaConj n x y j / F.betaConj n x y k) + 1 =
      ((F.approxRoot n j - F.approxRoot n k) / (F.approxRoot n j - F.approxRoot n l)) *
        (F.betaConj n x y l / F.betaConj n x y k) := by
  have hα_inj := F.injective_approxRoot hn
  have hα_jl : F.approxRoot n j - F.approxRoot n l ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hjl (hα_inj h)
  have hβ_k : F.betaConj n x y k ≠ 0 := F.betaConj_ne_zero hn hsol k
  simp only [betaConj_def] at hβ_k ⊢
  field_simp [hα_jl, hβ_k]
  ring

/-- Choosing $(k, l) = (0, 1)$ when $j \in \{d - 2, d - 1\}$ and $(k, l) = (d - 1, d - 2)$ when
$j < d - 2$ (`main.tex:692`), the linear form
$\Lambda = \log|\beta^{(l)} / \beta^{(k)}| + \log|(\alpha^{(j)} - \alpha^{(k)}) /
(\alpha^{(j)} - \alpha^{(l)})|$
satisfies $0 < |\Lambda| \le 1 / (|y|^2 \gamma^{2n})$ for large $n$ (`eq:linearform`). -/
theorem linearForm_upper_bound :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {x y : ℤ},
      |thueSplitEval d F.G n x y| = 1 → 2 ≤ |y| →
      ∀ {j : Fin d}, F.IsSolutionType n x y j →
        let k : Fin d := if j.1 < d - 2 then ⟨d - 1, by have := F.hd; omega⟩
          else ⟨0, by have := F.hd; omega⟩
        let l : Fin d := if j.1 < d - 2 then ⟨d - 2, by have := F.hd; omega⟩
          else ⟨1, by have := F.hd; omega⟩
        let Λ : ℝ :=
          Real.log |F.betaConj n x y l / F.betaConj n x y k| +
            Real.log |(F.approxRoot n j - F.approxRoot n k) /
              (F.approxRoot n j - F.approxRoot n l)|
        0 < |Λ| ∧ |Λ| ≤ 1 / (|(y : ℝ)| ^ 2 * (F.topRoot ^ 2) ^ n) := by
  have hd := F.hd
  obtain ⟨C₇, hC₇, n₇, hn₇⟩ := F.betaConj_type_upper
  have hpair_lo : ∀ p q : Fin d, p ≠ q → d - 2 ≤ p.1 → ({p.1, q.1} : Set ℕ) ≠ {d - 2, d - 1} →
      ∃ c > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, c * F.topRoot ^ n ≤ |F.approxRoot n p - F.approxRoot n q| := by
    intro p q hpq hp_top hset
    obtain ⟨c, hc, n₀, hn₀⟩ := F.cor_rootbounds_sub hpq
    refine ⟨c, hc, n₀, fun n hn ↦ ?_⟩
    have h1 := hn₀ n hn; dsimp only at h1
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hset] at h1
    have hγp : F.γ p = F.topRoot := by
      rcases eq_or_ne p.1 (d - 1) with hpd | hpd
      · have hpeq : p = ⟨d - 1, by omega⟩ := Fin.ext hpd; rw [hpeq]; rfl
      · have hp2 := p.2
        have hpeq : p = ⟨d - 2, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hpeq, F.γ_penult_eq_last, topRoot_def]
    have hle : F.topRoot ≤ max (F.γ p) (F.γ q) := hγp ▸ le_max_left _ _
    have hγ_pos : 0 < F.topRoot := zero_lt_one.trans F.one_le_anteRoot_and_one_lt_topRoot.2
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hγ_pos.le hle n) hc.le).trans h1
  have hA : ∀ j : Fin d, j.1 < d - 2 →
      ∃ C > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀,
        |F.approxRoot n ⟨d - 2, by omega⟩ - F.approxRoot n ⟨d - 1, by omega⟩| /
          (|F.approxRoot n j - F.approxRoot n ⟨d - 2, by omega⟩| *
            |F.approxRoot n j - F.approxRoot n ⟨d - 1, by omega⟩|) ≤
          C * (|F.δLast| / F.topRoot ^ 2) ^ n := by
    intro j hj
    have hne_l : (⟨d - 2, by omega⟩ : Fin d) ≠ j := Fin.ne_of_val_ne (by dsimp; omega)
    have hne_k : (⟨d - 1, by omega⟩ : Fin d) ≠ j := Fin.ne_of_val_ne (by dsimp; omega)
    have hset_l : ({d - 2, j.1} : Set ℕ) ≠ {d - 2, d - 1} := by
      intro h; have hm : j.1 ∈ ({d - 2, d - 1} : Set ℕ) := h ▸ Set.mem_insert_of_mem _ rfl
      simp at hm; omega
    have hset_k : ({d - 1, j.1} : Set ℕ) ≠ {d - 2, d - 1} := by
      intro h; have hm : j.1 ∈ ({d - 2, d - 1} : Set ℕ) := h ▸ Set.mem_insert_of_mem _ rfl
      simp at hm; omega
    obtain ⟨cl, hcl, nl, hnl⟩ := hpair_lo ⟨d - 2, by omega⟩ j hne_l (by dsimp; omega) hset_l
    obtain ⟨ck, hck, nk, hnk⟩ := hpair_lo ⟨d - 1, by omega⟩ j hne_k (by dsimp; omega) hset_k
    obtain ⟨cnum, hcnum, nnum, hnnum⟩ := F.approxRoot_penult_sub_last_isBigO
    refine ⟨cnum / (cl * ck), by positivity, max (max nl nk) nnum, fun n hn ↦ ?_⟩
    have h1 := hnl n (le_trans (le_max_left _ _) (le_of_max_le_left hn))
    have h2 := hnk n (le_trans (le_max_right _ _) (le_of_max_le_left hn))
    have h3 := hnnum n (le_of_max_le_right hn); dsimp only at h3
    rw [abs_sub_comm (F.approxRoot n j) (F.approxRoot n ⟨d - 2, by omega⟩),
      abs_sub_comm (F.approxRoot n j) (F.approxRoot n ⟨d - 1, by omega⟩)]
    have hγ_pos : 0 < F.topRoot := zero_lt_one.trans F.one_le_anteRoot_and_one_lt_topRoot.2
    have hden_pos : 0 < (cl * F.topRoot ^ n) * (ck * F.topRoot ^ n) := by positivity
    calc |F.approxRoot n ⟨d - 2, by omega⟩ - F.approxRoot n ⟨d - 1, by omega⟩| /
          (|F.approxRoot n ⟨d - 2, by omega⟩ - F.approxRoot n j| *
            |F.approxRoot n ⟨d - 1, by omega⟩ - F.approxRoot n j|)
        ≤ (cnum * |F.δLast| ^ n) / ((cl * F.topRoot ^ n) * (ck * F.topRoot ^ n)) :=
          div_le_div₀ (by positivity) h3 hden_pos
            (mul_le_mul h1 h2 (by positivity) (by positivity))
      _ = (cnum / (cl * ck)) * (|F.δLast| / F.topRoot ^ 2) ^ n := by
          rw [div_pow, ← pow_mul, two_mul, pow_add]
          field_simp [hcl.ne', hck.ne', (pow_pos hγ_pos n).ne']
  have hB : ∀ j : Fin d, d - 2 ≤ j.1 →
      ∃ C > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀,
        |F.approxRoot n ⟨1, by omega⟩ - F.approxRoot n ⟨0, by omega⟩| /
          (|F.approxRoot n j - F.approxRoot n ⟨1, by omega⟩| *
            |F.approxRoot n j - F.approxRoot n ⟨0, by omega⟩|) ≤
          C * (F.γ ⟨1, by omega⟩ / F.topRoot ^ 2) ^ n := by
    intro j hj
    have hne_l : j ≠ (⟨1, by omega⟩ : Fin d) := Fin.ne_of_val_ne (by dsimp; omega)
    have hne_k : j ≠ (⟨0, by omega⟩ : Fin d) := Fin.ne_of_val_ne (by dsimp; omega)
    have hset_l : ({j.1, 1} : Set ℕ) ≠ {d - 2, d - 1} := by
      intro h; have hm : (1 : ℕ) ∈ ({d - 2, d - 1} : Set ℕ) := h ▸ Set.mem_insert_of_mem _ rfl
      simp at hm; omega
    have hset_k : ({j.1, 0} : Set ℕ) ≠ {d - 2, d - 1} := by
      intro h; have hm : (0 : ℕ) ∈ ({d - 2, d - 1} : Set ℕ) := h ▸ Set.mem_insert_of_mem _ rfl
      simp at hm; omega
    obtain ⟨cl, hcl, nl, hnl⟩ := hpair_lo j ⟨1, by omega⟩ hne_l hj hset_l
    obtain ⟨ck, hck, nk, hnk⟩ := hpair_lo j ⟨0, by omega⟩ hne_k hj hset_k
    obtain ⟨c0, hc0, n0, hn0⟩ := F.approxRoot_zero_isBigO_one
    have hγ1_ge1 : 1 ≤ F.γ ⟨1, by omega⟩ := F.one_le_γ_of_one_le (by dsimp; omega)
    obtain ⟨c1, hc1, n1, hn1⟩ :=
      (F.cor_rootbounds_abs_isBigTheta (zero_lt_one.trans_le hγ1_ge1)).1
    refine ⟨(c1 + c0) / (cl * ck), by positivity,
      max (max nl nk) (max n0 n1), fun n hn ↦ ?_⟩
    have h1 := hnl n (le_trans (le_max_left _ _) (le_of_max_le_left hn))
    have h2 := hnk n (le_trans (le_max_right _ _) (le_of_max_le_left hn))
    have h3 := hn0 n (le_trans (le_max_left _ _) (le_of_max_le_right hn)); dsimp only at h3
    have h4 := hn1 n (le_trans (le_max_right _ _) (le_of_max_le_right hn)); dsimp only at h4
    have hnum_le : |F.approxRoot n ⟨1, by omega⟩ - F.approxRoot n ⟨0, by omega⟩| ≤
        (c1 + c0) * (F.γ ⟨1, by omega⟩) ^ n := by
      have htri := abs_sub (F.approxRoot n ⟨1, by omega⟩) (F.approxRoot n ⟨0, by omega⟩)
      calc |F.approxRoot n ⟨1, by omega⟩ - F.approxRoot n ⟨0, by omega⟩|
          ≤ |F.approxRoot n ⟨1, by omega⟩| + |F.approxRoot n ⟨0, by omega⟩| := htri
        _ ≤ c1 * (F.γ ⟨1, by omega⟩) ^ n + c0 * (F.γ ⟨1, by omega⟩) ^ n := add_le_add h4 h3
        _ = (c1 + c0) * (F.γ ⟨1, by omega⟩) ^ n := by ring
    have hγ_pos : 0 < F.topRoot := zero_lt_one.trans F.one_le_anteRoot_and_one_lt_topRoot.2
    have hden_pos : 0 < (cl * F.topRoot ^ n) * (ck * F.topRoot ^ n) := by positivity
    calc |F.approxRoot n ⟨1, by omega⟩ - F.approxRoot n ⟨0, by omega⟩| /
          (|F.approxRoot n j - F.approxRoot n ⟨1, by omega⟩| *
            |F.approxRoot n j - F.approxRoot n ⟨0, by omega⟩|)
        ≤ ((c1 + c0) * (F.γ ⟨1, by omega⟩) ^ n) / ((cl * F.topRoot ^ n) * (ck * F.topRoot ^ n)) :=
          div_le_div₀ (by positivity) hnum_le hden_pos
            (mul_le_mul h1 h2 (by positivity) (by positivity))
      _ = ((c1 + c0) / (cl * ck)) * (F.γ ⟨1, by omega⟩ / F.topRoot ^ 2) ^ n := by
          rw [div_pow, ← pow_mul, two_mul, pow_add]
          field_simp [hcl.ne', hck.ne', (pow_pos hγ_pos n).ne']
  have hex_j : ∀ j : Fin d, ∃ C > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      let k : Fin d := if j.1 < d - 2 then ⟨d - 1, by omega⟩ else ⟨0, by omega⟩
      let l : Fin d := if j.1 < d - 2 then ⟨d - 2, by omega⟩ else ⟨1, by omega⟩
      |F.approxRoot n l - F.approxRoot n k| /
        (|F.approxRoot n j - F.approxRoot n l| * |F.approxRoot n j - F.approxRoot n k|) *
        (F.topRoot ^ 2 / F.gammaEps j) ^ n ≤
        C * (1 / F.topRoot) ^ n := by
    intro j
    have hγ_gt1 : 1 < F.topRoot := F.one_le_anteRoot_and_one_lt_topRoot.2
    have hγ_pos : 0 < F.topRoot := zero_lt_one.trans hγ_gt1
    have hδ_pos : 0 < |F.δLast| := F.abs_δLast_pos
    have hγe_pos : 0 < F.gammaEps j := F.gammaEps_pos j
    by_cases hj : j.1 < d - 2
    · obtain ⟨C, hC, n₀, hn₀⟩ := hA j hj
      refine ⟨C, hC, n₀, fun n hn ↦ ?_⟩
      dsimp only; simp only [hj, ↓reduceIte]
      have h1 := hn₀ n hn
      have hbase : |F.δLast| / F.topRoot ^ 2 ≤ 1 / F.topRoot := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hγ_pos) hγ_pos]
        have hδ_lt : |F.δLast| < F.topRoot :=
          F.abs_δLast_lt_γAnte.trans (by
            change F.γ ⟨d - 3, by omega⟩ < F.γ ⟨d - 1, by omega⟩
            rw [← F.γ_penult_eq_last]
            exact F.γ_lt_of_lt_of_lt_sub_two (Fin.lt_def.mpr (by dsimp; omega)) (by dsimp; omega))
        nlinarith [abs_nonneg F.δLast]
      have hratio_le1 : (F.topRoot ^ 2 / F.gammaEps j) ^ n ≤ 1 := by
        refine pow_le_one₀ (by positivity) ?_
        rw [div_le_one hγe_pos]
        exact F.topRoot_sq_le_gammaEps_of_lt hj
      calc _ ≤ (C * (|F.δLast| / F.topRoot ^ 2) ^ n) * 1 :=
              mul_le_mul h1 hratio_le1 (by positivity) (by positivity)
        _ ≤ C * (1 / F.topRoot) ^ n := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (div_nonneg (abs_nonneg _) (sq_pos_of_pos hγ_pos).le) hbase n) hC.le
    · obtain ⟨C, hC, n₀, hn₀⟩ := hB j (by omega)
      refine ⟨C, hC, n₀, fun n hn ↦ ?_⟩
      dsimp only; simp only [hj, ↓reduceIte]
      have h1 := hn₀ n hn
      have hγe_ge : F.topRoot ^ 2 * |F.δLast| ≤ F.gammaEps j :=
        F.topRoot_sq_mul_abs_δLast_le_gammaEps (by omega)
      have hratio_le : F.topRoot ^ 2 / F.gammaEps j ≤ 1 / |F.δLast| := by
        rw [div_le_div_iff₀ hγe_pos hδ_pos]
        nlinarith
      have hbase : F.γ ⟨1, by omega⟩ / F.topRoot ^ 2 * (1 / |F.δLast|) ≤ 1 / F.topRoot := by
        have hlhs : F.γ ⟨1, by omega⟩ / F.topRoot ^ 2 * (1 / |F.δLast|) =
            F.γ ⟨1, by omega⟩ / (F.topRoot ^ 2 * |F.δLast|) := by ring
        rw [hlhs, div_le_div_iff₀ (by positivity) hγ_pos]
        have hγ1_lt : F.γ ⟨1, by omega⟩ ≤ F.anteRoot := by
          have h13 : 1 ≤ d - 3 := by omega
          exact F.γ_monotone h13
        have hante_le_sq : F.anteRoot ≤ F.anteRoot ^ 2 := by
          have ha := F.one_le_anteRoot_and_one_lt_topRoot.1
          nlinarith
        have hsq := F.sq_γAnte_lt_γ_mul_abs_δLast
        calc F.γ ⟨1, by omega⟩ * F.topRoot
            ≤ F.anteRoot ^ 2 * F.topRoot :=
              mul_le_mul_of_nonneg_right (hγ1_lt.trans hante_le_sq) hγ_pos.le
          _ ≤ (F.topRoot * |F.δLast|) * F.topRoot := mul_le_mul_of_nonneg_right hsq.le hγ_pos.le
          _ = 1 * (F.topRoot ^ 2 * |F.δLast|) := by ring
      have hγ1_nn : 0 ≤ F.γ ⟨1, by omega⟩ / F.topRoot ^ 2 :=
        div_nonneg (F.γ_nonneg _) (sq_nonneg _)
      calc _ ≤ (C * (F.γ ⟨1, by omega⟩ / F.topRoot ^ 2) ^ n) * (1 / |F.δLast|) ^ n :=
              mul_le_mul h1 (pow_le_pow_left₀ (by positivity) hratio_le n)
                (by positivity) (mul_nonneg hC.le (pow_nonneg hγ1_nn n))
        _ = C * (F.γ ⟨1, by omega⟩ / F.topRoot ^ 2 * (1 / |F.δLast|)) ^ n := by
              rw [mul_pow, mul_assoc]
        _ ≤ C * (1 / F.topRoot) ^ n :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (mul_nonneg hγ1_nn (by positivity)) hbase n) hC.le
  choose cJ hcJ nJ hnJ using hex_j
  have hfin_ne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let Cmax : ℝ := C₇ * Finset.univ.sup' hfin_ne cJ
  have hsup_pos : 0 < Finset.univ.sup' hfin_ne cJ := by
    obtain ⟨j, hj⟩ := hfin_ne
    exact lt_of_lt_of_le (hcJ j) (Finset.le_sup' cJ hj)
  have hCmax_pos : 0 < Cmax := by dsimp [Cmax]; positivity
  have hγ_gt1 : 1 < F.topRoot := F.one_le_anteRoot_and_one_lt_topRoot.2
  have hγ_pos : 0 < F.topRoot := zero_lt_one.trans hγ_gt1
  obtain ⟨nDec, hnDec⟩ := exists_pow_lt_of_lt_one
    (show (0 : ℝ) < (1 / 4 : ℝ) / Cmax by positivity) ((inv_lt_one₀ hγ_pos).mpr hγ_gt1)
  refine ⟨max (max F.rootThreshold n₇) (max (Finset.univ.sup nJ) nDec),
    fun n hn x y hsol hy2 j hj ↦ ?_⟩
  have hn_rt : F.rootThreshold ≤ n := le_trans (le_max_left _ _) (le_of_max_le_left hn)
  have hn_n₇ : n₇ ≤ n := le_trans (le_max_right _ _) (le_of_max_le_left hn)
  have hn_J : Finset.univ.sup nJ ≤ n := le_trans (le_max_left _ _) (le_of_max_le_right hn)
  have hn_Dec : nDec ≤ n := le_trans (le_max_right _ _) (le_of_max_le_right hn)
  have hy0 : y ≠ 0 := by intro h0; subst h0; simp at hy2
  have hy_ge2 : (2 : ℝ) ≤ |(y : ℝ)| := by exact_mod_cast hy2
  have hy_pos : (0 : ℝ) < |(y : ℝ)| := by linarith
  dsimp only
  set k : Fin d := if j.1 < d - 2 then ⟨d - 1, by omega⟩ else ⟨0, by omega⟩
  set l : Fin d := if j.1 < d - 2 then ⟨d - 2, by omega⟩ else ⟨1, by omega⟩
  have hjk : j ≠ k := by
    dsimp [k]; split_ifs with h <;> intro heq <;> have := congrArg Fin.val heq <;>
      dsimp at this <;> omega
  have hjl : j ≠ l := by
    dsimp [l]; split_ifs with h <;> intro heq <;> have := congrArg Fin.val heq <;>
      dsimp at this <;> omega
  have hkl : k ≠ l := by
    dsimp [k, l]; split_ifs with h <;> intro heq <;> have := congrArg Fin.val heq <;>
      dsimp at this <;> omega
  let z : ℝ := ((F.approxRoot n l - F.approxRoot n k) / (F.approxRoot n j - F.approxRoot n l)) *
    (F.betaConj n x y j / F.betaConj n x y k)
  have hα_inj := F.injective_approxRoot hn_rt
  have hα_lk_ne : F.approxRoot n l - F.approxRoot n k ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hkl (hα_inj h).symm
  have hα_jl_ne : F.approxRoot n j - F.approxRoot n l ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hjl (hα_inj h)
  have hα_jk_ne : F.approxRoot n j - F.approxRoot n k ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hjk (hα_inj h)
  have hz_ne : z ≠ 0 :=
    mul_ne_zero (div_ne_zero hα_lk_ne hα_jl_ne)
      (div_ne_zero (F.betaConj_ne_zero hn_rt hsol j) (F.betaConj_ne_zero hn_rt hsol k))
  have hβj_le := hn₇ n hn_n₇ hsol hy0 hj
  have hβk_ge := F.betaConj_lower_of_ne_type hj k
  have hβk_pos : 0 < |F.betaConj n x y k| := abs_pos.mpr (F.betaConj_ne_zero hn_rt hsol k)
  have hJ_le := hnJ j n ((Finset.le_sup (Finset.mem_univ j)).trans hn_J)
  dsimp only at hJ_le
  have hcJ_le : cJ j ≤ Finset.univ.sup' hfin_ne cJ := Finset.le_sup' cJ (Finset.mem_univ j)
  have hγe_pos : 0 < F.gammaEps j := F.gammaEps_pos j
  have hz_abs : |z| ≤ 1 / (2 * (|(y : ℝ)| ^ 2 * (F.topRoot ^ 2) ^ n)) := by
    have hβ_ratio : |F.betaConj n x y j| / |F.betaConj n x y k| ≤
        (2 * C₇) * (F.topRoot ^ 2 / F.gammaEps j) ^ n /
          (|(y : ℝ)| ^ 2 * (F.topRoot ^ 2) ^ n * |F.approxRoot n j - F.approxRoot n k|) := by
      have hden1 : 0 < |(y : ℝ)| * |F.approxRoot n j - F.approxRoot n k| :=
        mul_pos hy_pos (abs_pos.mpr hα_jk_ne)
      have h1 : |F.betaConj n x y j| / |F.betaConj n x y k| ≤
          (C₇ / (|(y : ℝ)| * (F.gammaEps j) ^ n)) /
            ((|(y : ℝ)| * |F.approxRoot n j - F.approxRoot n k|) / 2) :=
        div_le_div₀ (by positivity) hβj_le (half_pos hden1) (by linarith [hβk_ge])
      refine h1.trans_eq ?_
      rw [div_pow]
      field_simp [hy_pos.ne', hγe_pos.ne', hγ_pos.ne', abs_ne_zero.mpr hα_jk_ne]
    have hpow_dec : (1 / F.topRoot) ^ n ≤ (1 / 4 : ℝ) / Cmax := by
      rw [one_div]
      exact (pow_le_pow_of_le_one (inv_nonneg.mpr hγ_pos.le)
        ((inv_lt_one₀ hγ_pos).mpr hγ_gt1).le hn_Dec).trans hnDec.le
    calc |z| = (|F.approxRoot n l - F.approxRoot n k| / |F.approxRoot n j - F.approxRoot n l|) *
            (|F.betaConj n x y j| / |F.betaConj n x y k|) := by
          dsimp [z]; rw [abs_mul, abs_div, abs_div]
      _ ≤ (|F.approxRoot n l - F.approxRoot n k| / |F.approxRoot n j - F.approxRoot n l|) *
            ((2 * C₇) * (F.topRoot ^ 2 / F.gammaEps j) ^ n /
              (|(y : ℝ)| ^ 2 * (F.topRoot ^ 2) ^ n * |F.approxRoot n j - F.approxRoot n k|)) :=
          mul_le_mul_of_nonneg_left hβ_ratio (by positivity)
      _ = (2 * C₇) * (|F.approxRoot n l - F.approxRoot n k| /
            (|F.approxRoot n j - F.approxRoot n l| * |F.approxRoot n j - F.approxRoot n k|) *
            (F.topRoot ^ 2 / F.gammaEps j) ^ n) /
            (|(y : ℝ)| ^ 2 * (F.topRoot ^ 2) ^ n) := by
          field_simp [abs_ne_zero.mpr hα_jl_ne, abs_ne_zero.mpr hα_jk_ne]
      _ ≤ (2 * C₇) * (cJ j * (1 / F.topRoot) ^ n) / (|(y : ℝ)| ^ 2 * (F.topRoot ^ 2) ^ n) := by
          gcongr
      _ ≤ (2 * C₇) * (Finset.univ.sup' hfin_ne cJ * ((1 / 4 : ℝ) / Cmax)) /
            (|(y : ℝ)| ^ 2 * (F.topRoot ^ 2) ^ n) := by
          have hsup_nn := hsup_pos.le
          gcongr
      _ = 1 / (2 * (|(y : ℝ)| ^ 2 * (F.topRoot ^ 2) ^ n)) := by
          dsimp [Cmax]; field_simp [hCmax_pos.ne', hsup_pos.ne']; ring
  have hz_half : |z| ≤ 1 / 2 := by
    have hden_ge : 1 ≤ |(y : ℝ)| ^ 2 * (F.topRoot ^ 2) ^ n := by
      have hy_sq : (1 : ℝ) ≤ |(y : ℝ)| ^ 2 := by nlinarith
      have hγ_pow : (1 : ℝ) ≤ (F.topRoot ^ 2) ^ n := one_le_pow₀ (by nlinarith)
      nlinarith
    exact hz_abs.trans (by rw [div_le_div_iff₀ (by positivity) zero_lt_two]; linarith)
  have hsiegel := F.siegel_sUnit_equation (k := k) hn_rt hsol hjl
  change z + 1 = ((F.approxRoot n j - F.approxRoot n k) / (F.approxRoot n j - F.approxRoot n l)) *
    (F.betaConj n x y l / F.betaConj n x y k) at hsiegel
  have h1z_pos : 0 < 1 + z := by obtain ⟨hlo, _⟩ := abs_le.mp hz_half; linarith
  have hΛ_eq :
      Real.log |F.betaConj n x y l / F.betaConj n x y k| +
        Real.log |(F.approxRoot n j - F.approxRoot n k) /
          (F.approxRoot n j - F.approxRoot n l)| =
      Real.log (1 + z) := by
    rw [← Real.log_mul (abs_pos.mpr (div_ne_zero (F.betaConj_ne_zero hn_rt hsol l)
      (F.betaConj_ne_zero hn_rt hsol k))).ne'
      (abs_pos.mpr (div_ne_zero hα_jk_ne hα_jl_ne)).ne',
      mul_comm, ← abs_mul, ← hsiegel, add_comm, abs_of_pos h1z_pos]
  rw [hΛ_eq]
  refine ⟨?_, ?_⟩
  · rw [abs_pos]
    intro h0
    have hexp := congrArg Real.exp h0
    rw [Real.exp_log h1z_pos, Real.exp_zero] at hexp
    exact hz_ne (by linarith)
  · have hden_ne : |(y : ℝ)| ^ 2 * (F.topRoot ^ 2) ^ n ≠ 0 :=
      (mul_pos (sq_pos_of_pos hy_pos) (pow_pos (sq_pos_of_pos hγ_pos) n)).ne'
    calc |Real.log (1 + z)| ≤ 2 * |z| := abs_log_one_add_le_two_mul hz_half
      _ ≤ 2 * (1 / (2 * (|(y : ℝ)| ^ 2 * (F.topRoot ^ 2) ^ n))) :=
          mul_le_mul_of_nonneg_left hz_abs zero_le_two
      _ = 1 / (|(y : ℝ)| ^ 2 * (F.topRoot ^ 2) ^ n) := by field_simp [hden_ne]

end SplitRecurrenceFamily

/-- **Sharpness witness (`main.tex:746`)**: the logarithmic Weil height satisfies
$h(\eta^b) = |b|\,h(\eta)$ rather than $h(b)\,h(\eta)$, so the inequality
$h(\beta^{(k)}) \le \sum_{c=1}^{d-1} h(b_c)\,h(\eta_c^{(k)})$ asserted from Equation (9)
(`eq:betaibyetas`) fails on an explicit unit power $\beta = \eta_0^4$ in
`exampleSplitRecurrenceFamily.FieldK`. -/
theorem errata_unit_height_bound_counterexample :
    let F := exampleSplitRecurrenceFamily
    let n := F.rootThreshold
    have : Fact (Irreducible (F.polyQ n)) := ⟨F.irreducible_polyQ le_rfl⟩
    let η : Fin 3 → F.FieldK n := fun c ↦
      ((F.etaUnit le_rfl ⟨c.1, by omega⟩ : (𝓞 (F.FieldK n))ˣ) : F.FieldK n)
    let b : Fin 3 → ℤ := ![4, 0, 0]
    let β : F.FieldK n := η 0 ^ (4 : ℕ)
    β ^ (1 : ℕ) = (∏ c : Fin 3, η c ^ b c) ∧
      ∑ c : Fin 3, absLogHeight₁ ((b c : ℚ) : F.FieldK n) * absLogHeight₁ (η c) <
        absLogHeight₁ β := by
  let F := exampleSplitRecurrenceFamily
  let n := F.rootThreshold
  have : Fact (Irreducible (F.polyQ n)) := ⟨F.irreducible_polyQ le_rfl⟩
  let η : Fin 3 → F.FieldK n := fun c ↦
    ((F.etaUnit le_rfl ⟨c.1, by omega⟩ : (𝓞 (F.FieldK n))ˣ) : F.FieldK n)
  let b : Fin 3 → ℤ := ![4, 0, 0]
  let β : F.FieldK n := η 0 ^ (4 : ℕ)
  refine ⟨?_, ?_⟩
  · rw [pow_one, Fin.prod_univ_three]
    change η 0 ^ (4 : ℕ) = η 0 ^ ((4 : ℕ) : ℤ) * η 1 ^ (0 : ℤ) * η 2 ^ (0 : ℤ)
    simp only [zpow_natCast, zpow_zero, mul_one]
  · let i0 : Fin 4 := ⟨0, by decide⟩
    have hplace : (F.equivPlaceK le_rfl i0) (η 0) = |F.eta n i0 i0| :=
      F.equivPlaceK_apply_etaUnit le_rfl i0 i0
    have hG0 : F.G i0 n = 0 := rfl
    have hη_le : |F.eta n i0 i0| ≤ 1 / 4 := by
      rw [SplitRecurrenceFamily.eta_def, hG0, Int.cast_zero, sub_zero]
      have hsub := F.abs_approxRoot_sub_G_le le_rfl i0
      rwa [hG0, Int.cast_zero, sub_zero] at hsub
    have hη_pos : 0 < |F.eta n i0 i0| := abs_pos.mpr (F.eta_ne_zero le_rfl i0 i0)
    have hlog_le : Real.log |F.eta n i0 i0| ≤ -Real.log 4 := by
      rw [← Real.log_inv, show (4 : ℝ)⁻¹ = 1 / 4 by norm_num]
      exact Real.log_le_log hη_pos hη_le
    have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hlog4_le : Real.log 4 ≤ Height.logHeight₁ (η 0) := by
      have h1 : Real.log 4 ≤ |Real.log ((F.equivPlaceK le_rfl i0) (η 0))| := by
        rw [hplace]
        exact le_trans (by linarith) (neg_le_abs _)
      exact h1.trans (NumberField.InfinitePlace.abs_log_le_logHeight₁ _ _)
    have hfin_pos : (0 : ℝ) < (Module.finrank ℚ (F.FieldK n) : ℝ) := by
      exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ (F.FieldK n))
    have hη0_pos : 0 < absLogHeight₁ (η 0) := by
      rw [NumberField.absLogHeight₁_eq_div]
      exact div_pos (lt_of_lt_of_le hlog4_pos hlog4_le) hfin_pos
    have hsum :
        (∑ c : Fin 3, absLogHeight₁ ((b c : ℚ) : F.FieldK n) * absLogHeight₁ (η c)) =
          Real.log 4 * absLogHeight₁ (η 0) := by
      rw [Fin.sum_univ_three]
      have h0 : ((b 0 : ℚ) : F.FieldK n) = ((4 : ℕ) : F.FieldK n) := by
        change (((4 : ℤ) : ℚ) : F.FieldK n) = _
        norm_num
      have h1 : ((b 1 : ℚ) : F.FieldK n) = 0 := by
        change (((0 : ℤ) : ℚ) : F.FieldK n) = 0
        norm_num
      have h2 : ((b 2 : ℚ) : F.FieldK n) = 0 := by
        change (((0 : ℤ) : ℚ) : F.FieldK n) = 0
        norm_num
      rw [h0, h1, h2, NumberField.absLogHeight₁_natCast, NumberField.absLogHeight₁_zero,
        Nat.cast_ofNat, zero_mul, zero_mul, add_zero, add_zero]
    have hβ : absLogHeight₁ β = 4 * absLogHeight₁ (η 0) := by
      change absLogHeight₁ (η 0 ^ (4 : ℕ)) = _
      rw [NumberField.absLogHeight₁_pow]
      norm_num
    have hlog4_lt : Real.log 4 < 4 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
      linarith
    rw [hsum, hβ]
    exact mul_lt_mul_of_pos_right hlog4_lt hη0_pos

end Papers.arxiv_2406_01111
