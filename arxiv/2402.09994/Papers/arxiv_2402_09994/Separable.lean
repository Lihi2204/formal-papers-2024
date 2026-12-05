module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jugal Garg, Yixin Tao, László A. Végh,
   "Approximating Competitive Equilibrium by Nash Welfare", arXiv:2402.09994 (v3),
   https://arxiv.org/abs/2402.09994v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_09994.Utility
public import Papers.arxiv_2402_09994.GaleDemand

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Separable Utilities and $\Sigma$-Gale-Substitutes (`arxiv-2402.09994`, Section 6 & Appendix C)

Separable utilities, KKT supergradient characterization, Gale-substitutes and $\Sigma$-Gale
properties under sequential demand attainment, necessity counterexamples for attainment, and the
separable non-WGS example (`setting.tex` lines 220--225, 435--443; `SPLC_Gale_substitutes.tex`
lines 13--88).

## Main declarations

- **Separability and KKT**: `IsSeparableUtility`, `isSeparableUtility_def`,
  `isSeparableUtility_iff`, `isSeparableUtility_sum`, `isUtilityFun_of_separable`,
  `mem_galeDemandSet_iff_separable`.
- **$\Sigma$-Gale-substitutes theorem (`thm:sep-gale`)**: `separable_galePriceDec`,
  `separable_galeBudgetDec`, `separable_galeZeroPrice`,
  `isSigmaGaleSubstitutes_of_isSeparableUtility`.
- **Attainment counterexamples & non-WGS benchmark**:
  `exists_isSeparableUtility_not_isSigmaGaleSubstitutes_without_attainment`,
  `exists_isSeparableUtility_posAttainment_not_isGaleSubstitutes`,
  `sepNotWGSUtility`, `isSeparableUtility_sepNotWGSUtility`, `isUtilityFun_sepNotWGSUtility`,
  `hasSequentialDemandAttainment_sepNotWGSUtility`, `isSigmaGaleSubstitutes_sepNotWGSUtility`,
  `sepNotWGSUtility_isSigmaGaleSubstitutes_and_not_wgs`.

## Source correspondence

- `setting.tex`, Section 2.4 (lines 220--225, Example 2.16):
  `sepNotWGSUtility_isSigmaGaleSubstitutes_and_not_wgs`.
- `setting.tex`, Section 6 (`\label{sec:gale_substitute_utilities}`,
  lines 435--443): Lemma `\label{lem::kkt-separable}` (`mem_galeDemandSet_iff_separable`).
- `SPLC_Gale_substitutes.tex`, Appendix C (`\label{sec:separable}`,
  lines 13--88): Lemma `\label{lem::sep-def-1}` (`separable_galePriceDec`),
  Lemma `\label{lem::sep-def-2}` (`separable_galeBudgetDec`),
  Lemma `\label{lem::sep-def-3}` (`separable_galeZeroPrice`), and Theorem `\label{thm:sep-gale}`
  (`isSigmaGaleSubstitutes_of_isSeparableUtility`).

## Formalization notes

- `SPLC_Gale_substitutes.tex` (`arXiv:2402.09994v3`, Theorem `\label{thm:sep-gale}`):
  `u(x) = x₀ / (x₀ + 1)` on `Fin 1 → ℝ`
  (`exists_isSeparableUtility_posAttainment_not_isGaleSubstitutes`) is continuous on the
  nonnegative orthant and satisfies `IsUtilityFun`, `IsSeparableUtility`, and positive-budget
  Assumption 1 (`HasSequentialDemandAttainmentPos`), yet `0 ∈ galePriceDomain u`,
  `galeDemandSet u 0 1 = ∅`, and `¬ IsGaleSubstitutes u`. Extending Assumption 1 to $b \ge 0$
  (`HasSequentialDemandAttainment`) repairs `thm:sep-gale`
  (`isSigmaGaleSubstitutes_of_isSeparableUtility`).
-/

@[expose] public section

open Filter
open scoped Topology

namespace Papers.arxiv_2402_09994

/-- Utility `u` is separable if `u x = ∑ j, v j (x j)` on `nonnegOrthant M` for some `v`. -/
def IsSeparableUtility {M : Type*} [Fintype M] (u : (M → ℝ) → ℝ) : Prop :=
  ∃ v : M → ℝ → ℝ, ∀ x ∈ nonnegOrthant M, u x = ∑ j, v j (x j)
theorem isSeparableUtility_def {M : Type*} [Fintype M] (u : (M → ℝ) → ℝ) :
    IsSeparableUtility u = (∃ v : M → ℝ → ℝ, ∀ x ∈ nonnegOrthant M, u x = ∑ j, v j (x j)) := rfl
@[simp, grind =] theorem isSeparableUtility_iff {M : Type*} [Fintype M] {u : (M → ℝ) → ℝ} :
    IsSeparableUtility u ↔ ∃ v : M → ℝ → ℝ, ∀ x ∈ nonnegOrthant M, u x = ∑ j, v j (x j) := Iff.rfl
/-- Any function of the form `x ↦ ∑ j, v j (x j)` is a separable utility function. -/
theorem isSeparableUtility_sum {M : Type*} [Fintype M] (v : M → ℝ → ℝ) :
    IsSeparableUtility (fun x ↦ ∑ j, v j (x j)) := ⟨v, fun _ _ ↦ rfl⟩
/-- A sum `x ↦ ∑ j, v j (x j)` of univariate functions vanishing at `0`, concave, continuous, and
monotone on `[0, ∞)`, and strictly positive somewhere on `nonnegOrthant M` is a utility function. -/
theorem isUtilityFun_of_separable {M : Type*} [Fintype M] {v : M → ℝ → ℝ}
    (hv0 : ∀ j, v j 0 = 0) (hvc : ∀ j, ConcaveOn ℝ (Set.Ici 0) (v j))
    (hv_cont : ∀ j, ContinuousOn (v j) (Set.Ici 0))
    (hvm : ∀ j, MonotoneOn (v j) (Set.Ici 0))
    (hv_pos : ∃ x ∈ nonnegOrthant M, 0 < ∑ j, v j (x j)) :
    IsUtilityFun (fun x ↦ ∑ j, v j (x j)) where
  map_zero := by simp [hv0]
  concaveOn := ⟨convex_nonnegOrthant M, fun x hx y hy a b ha hb hab ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ ↦ by
      simpa only [smul_eq_mul] using (hvc j).2 (hx j) (hy j) ha hb hab⟩
  continuousOn := continuousOn_finsetSum Finset.univ fun j _ ↦
    (hv_cont j).comp (continuous_apply j).continuousOn fun _ hx ↦ mem_nonnegOrthant_iff.mp hx j
  monotoneOn := fun _ hx _ hy hxy ↦ Finset.sum_le_sum fun j _ ↦ hvm j (hx j) (hy j) (hxy j)
  exists_pos := hv_pos
private lemma update_mem_nonneg {M : Type*} [DecidableEq M] {y : M → ℝ}
    (hy : y ∈ nonnegOrthant M) {k : M} {t : ℝ} (ht : 0 ≤ t) :
    Function.update y k t ∈ nonnegOrthant M :=
  fun m ↦ by by_cases h : m = k <;> simp [h, ht, hy m]
private lemma update_sub_eq {M : Type*} [Fintype M] [DecidableEq M] {u : (M → ℝ) → ℝ}
    {w : M → ℝ → ℝ} (hw : ∀ x ∈ nonnegOrthant M, u x = ∑ m, w m (x m))
    {y : M → ℝ} (hy : y ∈ nonnegOrthant M) (k : M) {t : ℝ} (ht : 0 ≤ t) :
    u (Function.update y k t) - u y = w k t - w k (y k) := by
  rw [hw _ (update_mem_nonneg hy ht), hw y hy, ← Finset.sum_sub_distrib]
  refine (Finset.sum_eq_single k (fun m _ h ↦ ?_) (fun h ↦ absurd (Finset.mem_univ k) h)).trans ?_
  · rw [Function.update_of_ne h, sub_self]
  · rw [Function.update_self]
private lemma attain_single_coord {M : Type*} [Fintype M] {u : (M → ℝ) → ℝ}
    {w : M → ℝ → ℝ} (hw_eq : ∀ x ∈ nonnegOrthant M, u x = ∑ j, w j (x j))
    (hw0 : ∀ j, w j 0 = 0) (hatt : HasSequentialDemandAttainment u) (j : M) {p : M → ℝ}
    (hp : p ∈ nonnegOrthant M) (hp_one : ∀ m, m ≠ j → p m = 1) {t : ℕ → ℝ} (ht_nn : ∀ k, 0 ≤ t k)
    {val : ℝ} (hpt : Tendsto (fun k ↦ p j * t k) atTop (𝓝 0))
    (hu_lim : Tendsto (fun k ↦ w j (t k)) atTop (𝓝 val)) :
    ∃ xS ∈ nonnegOrthant M, u xS = val ∧ (∀ m, m ≠ j → xS m = 0) ∧ p j * xS j ≤ 0 := by
  classical
  let x : ℕ → M → ℝ := fun k ↦ Function.update (0 : M → ℝ) j (t k)
  have hx_nn : ∀ k, x k ∈ nonnegOrthant M :=
    fun k ↦ update_mem_nonneg (zero_mem_nonnegOrthant M) (ht_nn k)
  obtain ⟨xS, hxS_nn, hxS_u, hxS_p⟩ := hatt p hp 0 le_rfl x hx_nn val
    (by convert hpt using 1; ext k; simp only [dotProduct]
        exact (Finset.sum_eq_single j (fun m _ hm ↦ by simp [x, hm])
          (fun hj ↦ absurd (Finset.mem_univ j) hj)).trans (by simp [x]))
    (by convert hu_lim using 1; ext k; rw [hw_eq (x k) (hx_nn k)]
        exact (Finset.sum_eq_single j (fun m _ hm ↦ by simp [x, hm, hw0 m])
          (fun hj ↦ absurd (Finset.mem_univ j) hj)).trans (by simp [x]))
  have h1 : ∀ m, p m * xS m ≤ p ⬝ᵥ xS := fun m ↦
    Finset.single_le_sum (fun m' _ ↦ mul_nonneg (hp m') (hxS_nn m')) (Finset.mem_univ m)
  exact ⟨xS, hxS_nn, hxS_u, fun m hmj ↦ le_antisymm
    (by have := h1 m; rw [hp_one m hmj, one_mul] at this; exact le_trans this hxS_p)
    (hxS_nn m), le_trans (h1 j) hxS_p⟩
private lemma exists_canonical_separable {M : Type*} [Fintype M] {u : (M → ℝ) → ℝ}
    [hu : IsUtilityFun u] (hsep : IsSeparableUtility u) :
    ∃ w : M → ℝ → ℝ, (∀ x ∈ nonnegOrthant M, u x = ∑ j, w j (x j)) ∧
      (∀ j, w j 0 = 0) ∧ (∀ j, ConcaveOn ℝ (Set.Ici 0) (w j)) ∧
      (∀ j, MonotoneOn (w j) (Set.Ici 0)) ∧ ContinuousOn u (nonnegOrthant M) := by
  classical
  obtain ⟨v, hv⟩ := hsep; let e : M → ℝ → M → ℝ := fun j t ↦ Function.update (0 : M → ℝ) j t
  let w : M → ℝ → ℝ := fun j t ↦ u (e j t)
  have he_nn : ∀ j t, 0 ≤ t → e j t ∈ nonnegOrthant M :=
    fun j _ ht ↦ update_mem_nonneg (zero_mem_nonnegOrthant M) ht
  have hw0 : ∀ j, w j 0 = 0 := fun j ↦ by
    dsimp only [w]; rw [show e j 0 = 0 by ext m; by_cases h : m = j <;> simp [e, h], hu.map_zero]
  have hw_eq : ∀ x ∈ nonnegOrthant M, u x = ∑ j, w j (x j) := fun x hx ↦ by
    rw [hv x hx, ← sub_zero (∑ j, v j (x j)), ← hu.map_zero, hv 0 (zero_mem_nonnegOrthant M),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hd := update_sub_eq hv (zero_mem_nonnegOrthant M) j (hx j)
    rw [hu.map_zero, sub_zero, Pi.zero_apply] at hd; exact hd.symm
  have hw_conc : ∀ j, ConcaveOn ℝ (Set.Ici 0) (w j) := fun j ↦
    ⟨convex_Ici 0, fun s hs t ht a b ha hb hab ↦ by
      have hc : a • e j s + b • e j t = e j (a * s + b * t) := by
        ext m; by_cases h : m = j <;> simp [e, h]
      simpa only [w, hc, smul_eq_mul] using
        hu.concaveOn.2 (he_nn j s hs) (he_nn j t ht) ha hb hab⟩
  have hw_mono : ∀ j, MonotoneOn (w j) (Set.Ici 0) := fun j s hs t ht hst ↦
    hu.monotoneOn (he_nn j s hs) (he_nn j t ht) fun m ↦ by by_cases h : m = j <;> simp [e, h, hst]
  exact ⟨w, hw_eq, hw0, hw_conc, hw_mono, hu.continuousOn⟩
private lemma exists_compact_galeDemand_box {M : Type*} [Fintype M] {u : (M → ℝ) → ℝ}
    [hu : IsUtilityFun u] {w : M → ℝ → ℝ}
    (hw_eq : ∀ x ∈ nonnegOrthant M, u x = ∑ j, w j (x j)) (hw0 : ∀ j, w j 0 = 0)
    (hw_mono : ∀ j, MonotoneOn (w j) (Set.Ici 0)) (hcont : ContinuousOn u (nonnegOrthant M))
    (hatt : HasSequentialDemandAttainment u)
    {q' : M → ℝ} (hq' : q' ∈ galePriceDomain u) {b : ℝ} (hb : 0 < b) :
    ∃ U : M → ℝ, IsCompact {z ∈ galeDemandSet u q' b | ∀ j, z j ≤ U j} ∧
      {z ∈ galeDemandSet u q' b | ∀ j, z j ≤ U j}.Nonempty ∧ ∀ z ∈ galeDemandSet u q' b,
        ∃ zTilde ∈ galeDemandSet u q' b, (∀ j, zTilde j ≤ U j) ∧ zTilde ≤ z := by
  classical
  have hmax : ∀ j, q' j = 0 → ∃ R ≥ 0, ∀ t ≥ 0, w j t ≤ w j R := fun j hq'j ↦ by
    obtain ⟨C, hC⟩ := bddAbove_galeObj_of_mem_galePriceDomain hq' zero_lt_one
    obtain ⟨x₀, hx₀_nn, hx₀_pos⟩ := hu.exists_pos; let S : Set ℝ := (w j) '' Set.Ici (0 : ℝ)
    have hS_ne : S.Nonempty := ⟨w j 0, 0, le_rfl, rfl⟩
    have hS_bdd : BddAbove S := ⟨Real.exp (C + q' ⬝ᵥ x₀), by
      rintro _ ⟨t, ht, rfl⟩; have ht0 : 0 ≤ t := ht
      let y : M → ℝ := Function.update x₀ j (x₀ j + t)
      have hy_nn : y ∈ nonnegOrthant M := update_mem_nonneg hx₀_nn (by linarith [hx₀_nn j])
      have hy_pos : 0 < u y := lt_of_lt_of_le hx₀_pos (hu.monotoneOn hx₀_nn hy_nn fun m ↦ by
        by_cases h : m = j <;> simp [y, h, ht0])
      have hsub := update_sub_eq hw_eq (zero_mem_nonnegOrthant M) j ht0
      rw [hu.map_zero, Pi.zero_apply, hw0 j, sub_zero, sub_zero] at hsub
      have hw_le : w j t ≤ u y := hsub ▸ hu.monotoneOn
        (update_mem_nonneg (zero_mem_nonnegOrthant M) ht0) hy_nn
        fun m ↦ by by_cases h : m = j <;> simp [y, h, hx₀_nn m, hx₀_nn j]
      have hdot : q' ⬝ᵥ y = q' ⬝ᵥ x₀ :=
        Finset.sum_congr rfl fun m _ ↦ by by_cases h : m = j <;> simp [y, h, hq'j]
      have hobj := hC ⟨y, ⟨hy_nn, hy_pos⟩, rfl⟩
      rw [galeObj_def, one_mul, hdot] at hobj; rw [← Real.exp_log hy_pos] at hw_le
      exact le_trans hw_le (Real.exp_le_exp.mpr (by linarith))⟩
    obtain ⟨r, _, hr_lim, hr_mem⟩ := exists_seq_tendsto_sSup hS_ne hS_bdd
    choose t ht_nn ht_eq using hr_mem
    let p_test : M → ℝ := Function.update (fun _ ↦ (1 : ℝ)) j 0
    obtain ⟨xS, hxS_nn, hxS_u, hxS_other, _⟩ := attain_single_coord hw_eq hw0 hatt j (p := p_test)
      (fun m ↦ by by_cases h : m = j <;> simp [p_test, h])
      (fun m hmj ↦ by simp [p_test, hmj]) ht_nn (by simp [p_test]) (by simpa [ht_eq] using hr_lim)
    exact ⟨xS j, hxS_nn j, fun s hs ↦ by
      rw [← show u xS = w j (xS j) by
        rw [hw_eq xS hxS_nn]
        exact Finset.sum_eq_single j (fun m _ hm ↦ by rw [hxS_other m hm, hw0 m])
          (fun h ↦ absurd (Finset.mem_univ j) h), hxS_u]
      exact le_csSup hS_bdd ⟨s, hs, rfl⟩⟩
  let U : M → ℝ := fun j ↦ if hj : q' j = 0 then (hmax j hj).choose else b / q' j
  have htrunc : ∀ z ∈ galeDemandSet u q' b,
      ∃ zTilde ∈ galeDemandSet u q' b, (∀ j, zTilde j ≤ U j) ∧ zTilde ≤ z := fun z hz ↦ by
    let zTilde : M → ℝ := fun j ↦ min (z j) (U j)
    have hzT_nn : zTilde ∈ nonnegOrthant M := fun j ↦ le_min (hz.1 j) (by
      dsimp only [U]; split_ifs with hj
      · exact (hmax j hj).choose_spec.1
      · exact div_nonneg hb.le (hq'.1 j))
    have hu_eq_z : u zTilde = u z := by
      rw [hw_eq zTilde hzT_nn, hw_eq z hz.1]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [zTilde, U]; split_ifs with hj
      · rcases le_total (z j) (hmax j hj).choose with hle | hle
        · exact congrArg (w j) (min_eq_left hle)
        · rw [min_eq_right hle]; exact le_antisymm
            (hw_mono j (hmax j hj).choose_spec.1 (hz.1 j) hle)
            ((hmax j hj).choose_spec.2 (z j) (hz.1 j))
      · have hmul : q' j * z j ≤ b := le_trans (Finset.single_le_sum (fun m _ ↦
          mul_nonneg (hq'.1 m) (hz.1 m)) (Finset.mem_univ j))
          (dotProduct_le_of_mem_galeDemandSet hb hq'.1 hz)
        rw [min_eq_left ((le_div_iff₀' (lt_of_le_of_ne (hq'.1 j) (Ne.symm hj))).mpr hmul)]
    refine ⟨zTilde, mem_galeDemandSet_iff.mpr ⟨hzT_nn, hu_eq_z ▸ hz.2.1, fun y hy_nn hy_pos ↦ ?_⟩,
      fun j ↦ min_le_right _ _, fun j ↦ min_le_left _ _⟩
    have hdot_le : q' ⬝ᵥ zTilde ≤ q' ⬝ᵥ z :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (min_le_left _ _) (hq'.1 j)
    have h1 := hz.2.2 y hy_nn hy_pos; simp only [galeObj_def, hu_eq_z] at h1 ⊢; linarith
  obtain ⟨z₀, hz₀⟩ := nonempty_galeDemandSet hatt hq' hb
  obtain ⟨z₀T, hz₀T_dem, hz₀T_U, _⟩ := htrunc z₀ hz₀; set M_sup : ℝ := galeObj u q' b z₀
  let K₁ : Set (M → ℝ) := (Set.pi Set.univ fun j ↦ Set.Icc 0 (U j)) ∩
    u ⁻¹' Set.Ici (Real.exp (M_sup / b))
  have hK1_closed : IsClosed K₁ :=
    (hcont.mono fun _ hz j ↦ (hz j trivial).1).preimage_isClosed_of_isClosed
      (isCompact_univ_pi fun _ ↦ isCompact_Icc).isClosed isClosed_Ici
  have hlog_cont : ContinuousOn (fun z ↦ b * Real.log (u z) - q' ⬝ᵥ z) K₁ :=
    ((continuousOn_const.mul ((hcont.mono fun _ (hz : _ ∈ K₁) j ↦ (hz.1 j trivial).1).log
      fun z hz ↦ (lt_of_lt_of_le (Real.exp_pos _) (show _ ≤ u z from hz.2)).ne')).sub
      (show Continuous fun z : M → ℝ ↦ q' ⬝ᵥ z by simp only [dotProduct]; fun_prop).continuousOn)
  have hK_eq : {z ∈ galeDemandSet u q' b | ∀ j, z j ≤ U j} =
      K₁ ∩ (fun z ↦ b * Real.log (u z) - q' ⬝ᵥ z) ⁻¹' Set.Ici M_sup := by
    ext z; simp only [K₁, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, Set.mem_Icc,
      forall_true_left, Set.mem_preimage, Set.mem_Ici]
    change (z ∈ galeDemandSet u q' b ∧ ∀ j, z j ≤ U j) ↔ _
    refine ⟨fun ⟨hz_dem, hz_U⟩ ↦ ?_, fun ⟨⟨hz_box, hu_ge⟩, hobj_ge⟩ ↦ ?_⟩
    · have hobj_eq : b * Real.log (u z) - q' ⬝ᵥ z = M_sup := by
        simpa [M_sup, galeObj_def] using (galeObj_eq_of_mem_galeDemandSet hz_dem).trans
          (galeObj_eq_of_mem_galeDemandSet hz₀).symm
      have hdot_nn : 0 ≤ q' ⬝ᵥ z := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hq'.1 j) (hz_dem.1 j)
      exact ⟨⟨fun j ↦ ⟨hz_dem.1 j, hz_U j⟩, Real.exp_log hz_dem.2.1 ▸
        Real.exp_le_exp.mpr ((div_le_iff₀' hb).mpr (by linarith))⟩, hobj_eq.ge⟩
    · exact ⟨mem_galeDemandSet_iff.mpr ⟨fun j ↦ (hz_box j).1,
        lt_of_lt_of_le (Real.exp_pos _) hu_ge,
        fun y hy_nn hy_pos ↦ le_trans (hz₀.2.2 y hy_nn hy_pos) hobj_ge⟩, fun j ↦ (hz_box j).2⟩
  exact ⟨U, (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
    (hK_eq ▸ hlog_cont.preimage_isClosed_of_isClosed hK1_closed isClosed_Ici)
    fun z hz j _ ↦ ⟨hz.1.1 j, hz.2 j⟩, ⟨z₀T, hz₀T_dem, hz₀T_U⟩, htrunc⟩
/-- KKT supergradient characterization of `galeDemandSet u q b` for `u(x) = ∑ j, w j (x j)`. -/
theorem mem_galeDemandSet_iff_separable {M : Type*} [Fintype M]
    {u : (M → ℝ) → ℝ} [hu : IsUtilityFun u] {w : M → ℝ → ℝ}
    (hw : ∀ x ∈ nonnegOrthant M, u x = ∑ j, w j (x j)) {q y : M → ℝ} {b : ℝ}
    (hb : 0 < b) (hq : q ∈ galePriceDomain u) (hy : y ∈ nonnegOrthant M) :
    y ∈ galeDemandSet u q b ↔ 0 < u y ∧ ∃ g : M → ℝ,
      (∀ j, g j ∈ supergradOn (LinearMap.mul ℝ ℝ) (Set.Ici 0) (w j) (y j)) ∧
      (∀ j, 0 ≤ g j) ∧ (∀ j, g j ≤ q j * (u y / b)) ∧ (∀ j, 0 < y j → g j = q j * (u y / b)) := by
  classical
  rw [mem_galeDemandSet_iff_exists_orthantSupergrad hb hq hy]
  refine and_congr_right fun _ ↦ exists_congr fun g ↦ ?_
  have hiff : g ∈ orthantSupergrad u y ↔
      ∀ j, g j ∈ supergradOn (LinearMap.mul ℝ ℝ) (Set.Ici 0) (w j) (y j) :=
    ⟨fun hg j ↦ mem_supergradOn_Ici_iff.mpr ⟨hy j, fun t ht ↦ by
      have hd := update_sub_eq hw hy j ht
      have hdg : g ⬝ᵥ (Function.update y j t - y) = g j * (t - y j) :=
        (Finset.sum_eq_single j (fun m _ h ↦ by simp [h])
          (fun h ↦ absurd (Finset.mem_univ j) h)).trans (by simp)
      have huz := hg.2 (Function.update y j t) (update_mem_nonneg hy ht)
      change w j t ≤ w j (y j) + g j * (t - y j); linarith⟩,
    fun hg ↦ mem_orthantSupergrad_iff.mpr ⟨hy, fun z hz ↦ by
      rw [hw z hz, hw y hy]
      exact (Finset.sum_le_sum fun j _ ↦
        (mem_supergradOn_Ici_iff.mp (hg j)).2 (z j) (hz j)).trans_eq (Finset.sum_add_distrib ..)⟩⟩
  rw [hiff]
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, fun j ↦ ?_, h2, h3⟩, fun ⟨h1, _, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
  let z : M → ℝ := Function.update y j (y j + 1)
  have hz_nn : z ∈ nonnegOrthant M := update_mem_nonneg hy (by linarith [hy j])
  have humono := hu.monotoneOn hy hz_nn fun m ↦ by by_cases h : m = j <;> simp [z, h]
  linarith [(mem_supergradOn_Ici_iff.mp (h1 j)).2 (y j + 1) (by linarith [hy j]),
    update_sub_eq hw hy j (by linarith [hy j] : 0 ≤ y j + 1)]
/-- If `g` is a supergradient of a concave `f` on `[0, ∞)` at `a < c`, `f` holds affine slope. -/
theorem eq_add_mul_of_mem_supergradOn_Ici {f : ℝ → ℝ} {a c g : ℝ}
    (hf : ConcaveOn ℝ (Set.Ici (0 : ℝ)) f) (ha : 0 ≤ a) (hac : a < c)
    (hga : g ∈ supergradOn (LinearMap.mul ℝ ℝ) (Set.Ici (0 : ℝ)) f a)
    (hgc : g ∈ supergradOn (LinearMap.mul ℝ ℝ) (Set.Ici (0 : ℝ)) f c)
    {t : ℝ} (ht : t ∈ Set.Icc a c) : f t = f a + g * (t - a) := by
  have hca : 0 < c - a := sub_pos.mpr hac
  have hfc : f c = f a + g * (c - a) := by
    linarith [(mem_supergradOn_Ici_iff.mp hga).2 c (by linarith),
      (mem_supergradOn_Ici_iff.mp hgc).2 a ha]
  set α : ℝ := (c - t) / (c - a); set β : ℝ := (t - a) / (c - a)
  have hc := hf.2 ha (by linarith : (0 : ℝ) ≤ c) (div_nonneg (sub_nonneg.mpr ht.2) hca.le)
    (div_nonneg (sub_nonneg.mpr ht.1) hca.le)
    (by simp only [α, β]; field_simp [hca.ne']; ring : α + β = 1)
  change α * f a + β * f c ≤ f (α * a + β * c) at hc
  rw [show α * a + β * c = t by simp only [α, β]; field_simp [hca.ne']; ring,
    show α * f a + β * f c = f a + g * (t - a) by
      rw [hfc]; simp only [α, β]; field_simp [hca.ne']; ring] at hc
  linarith [(mem_supergradOn_Ici_iff.mp hga).2 t (le_trans ha ht.1)]

private lemma separable_le_of_ratio_lt {M : Type*} [Fintype M] {u : (M → ℝ) → ℝ} [IsUtilityFun u]
    {w : M → ℝ → ℝ} (hw_eq : ∀ x ∈ nonnegOrthant M, u x = ∑ j, w j (x j))
    (hw_mono : ∀ j, MonotoneOn (w j) (Set.Ici 0)) {q q' y y' : M → ℝ} {b b' : ℝ}
    (hb : 0 < b) (hb' : 0 < b') (hq : q ∈ galePriceDomain u) (hq' : q' ∈ galePriceDomain u)
    (hqq' : q' ≤ q) (hy : y ∈ galeDemandSet u q b) (hy' : y' ∈ galeDemandSet u q' b')
    (hratio : u y' / b' < u y / b) : u y ≤ u y' := by
  obtain ⟨_, g, hg_sup, _, _, hg_eq⟩ := (mem_galeDemandSet_iff_separable hw_eq hb hq hy.1).mp hy
  obtain ⟨huy', g', hg'_sup, hg'_nn, hg'_le, _⟩ :=
    (mem_galeDemandSet_iff_separable hw_eq hb' hq' hy'.1).mp hy'
  rw [hw_eq y hy.1, hw_eq y' hy'.1]; refine Finset.sum_le_sum fun m _ ↦ ?_
  rcases eq_or_lt_of_le (hy.1 m) with hym0 | hym_pos
  · exact hym0 ▸ hw_mono m le_rfl (hy'.1 m) (hy'.1 m)
  · have hgm := hg_eq m hym_pos; rcases eq_or_lt_of_le (hq.1 m) with hqm0 | hqm_pos
    · have hg'm0 : g' m = 0 :=
        le_antisymm (by simpa [le_antisymm (hqm0 ▸ hqq' m) (hq'.1 m)] using hg'_le m) (hg'_nn m)
      simpa [hg'm0] using (mem_supergradOn_Ici_iff.mp (hg'_sup m)).2 (y m) (hy.1 m)
    · refine hw_mono m (hy.1 m) (hy'.1 m) (le_of_supergradOn_lt (hg_sup m) (hg'_sup m) ?_)
      linarith [hg'_le m, mul_le_mul_of_nonneg_right (hqq' m) (div_pos huy' hb').le,
        mul_lt_mul_of_pos_left hratio hqm_pos]
private lemma separable_exists_min_excess_le {M : Type*} [Fintype M] {u : (M → ℝ) → ℝ}
    [IsUtilityFun u] {w : M → ℝ → ℝ} (hw_eq : ∀ x ∈ nonnegOrthant M, u x = ∑ j, w j (x j))
    (hw0 : ∀ j, w j 0 = 0) (hw_conc : ∀ j, ConcaveOn ℝ (Set.Ici 0) (w j))
    (hw_mono : ∀ j, MonotoneOn (w j) (Set.Ici 0)) (hcont : ContinuousOn u (nonnegOrthant M))
    (hatt : HasSequentialDemandAttainment u) {b b' : ℝ} (hb : 0 < b) (hb' : 0 < b')
    {q q' : M → ℝ} (hq : q ∈ galePriceDomain u) (hq' : q' ∈ galePriceDomain u)
    {y : M → ℝ} (hy : y ∈ galeDemandSet u q b) (J : Finset M) (hJq : ∀ m ∈ J, q' m = q m)
    (hratio : ∀ y' ∈ galeDemandSet u q' b', u y / b ≤ u y' / b')
    (hsum_eq : ∀ y' ∈ galeDemandSet u q' b', u y / b = u y' / b' →
      ∑ m ∈ J, w m (y' m) ≤ ∑ m ∈ J, w m (y m)) :
    ∃ y' ∈ galeDemandSet u q' b', ∀ j ∈ J, y' j ≤ y j := by
  classical
  obtain ⟨U, hK_compact, hK_ne, htrunc⟩ :=
    exists_compact_galeDemand_box hw_eq hw0 hw_mono hcont hatt hq' hb'
  let Ψ : (M → ℝ) → ℝ := fun z ↦ ∑ j ∈ J, max (z j - y j) 0
  obtain ⟨y', ⟨hy'_dem, _⟩, hy'_min⟩ := hK_compact.exists_isMinOn hK_ne
    (show Continuous Ψ by simp only [Ψ]; fun_prop).continuousOn
  refine ⟨y', hy'_dem, fun j hjJ ↦ ?_⟩; by_contra hlt; push Not at hlt
  have hΨ_pos : 0 < Ψ y' := lt_of_lt_of_le (lt_max_of_lt_left (sub_pos.mpr hlt))
    (Finset.single_le_sum (fun m _ ↦ le_max_right (y' m - y m) 0) hjJ)
  obtain ⟨_, g, hg_sup, hg_nn, hg_le, hg_eq⟩ :=
    (mem_galeDemandSet_iff_separable hw_eq hb hq hy.1).mp hy
  obtain ⟨_, g', hg'_sup, hg'_nn, hg'_le, hg'_eq⟩ :=
    (mem_galeDemandSet_iff_separable hw_eq hb' hq' hy'_dem.1).mp hy'_dem
  have h_min_lt : ∀ {y''}, y'' ∈ galeDemandSet u q' b' → Ψ y'' < Ψ y' → False :=
    fun hy''_dem hΨ_lt ↦ by
      obtain ⟨y''T, hy''T_dem, hy''T_U, hy''T_le⟩ := htrunc _ hy''_dem
      exact absurd (hy'_min ⟨hy''T_dem, hy''T_U⟩) (not_le_of_gt (lt_of_le_of_lt
        (Finset.sum_le_sum fun i _ ↦ max_le_max_right 0 (sub_le_sub_right (hy''T_le i) (y i)))
        hΨ_lt))
  have h_repl : ∀ {k}, k ∈ J → y k < y' k → w k (y k) = w k (y' k) →
      g' k ∈ supergradOn (LinearMap.mul ℝ ℝ) (Set.Ici 0) (w k) (y k) →
      (0 < y k → g' k = q' k * (u y' / b')) → False :=
    fun {k} hkJ hyk hwk_eq hgk_sup hgk_eq ↦ by
      let y'' : M → ℝ := Function.update y' k (y k)
      have hy''_nn : y'' ∈ nonnegOrthant M := update_mem_nonneg hy'_dem.1 (hy.1 k)
      have hu''_eq : u y'' = u y' := by
        linarith [update_sub_eq hw_eq hy'_dem.1 k (hy.1 k), hwk_eq]
      exact h_min_lt ((mem_galeDemandSet_iff_separable hw_eq hb' hq' hy''_nn).mpr
        ⟨hu''_eq ▸ hy'_dem.2.1, g',
          fun m ↦ by by_cases h : m = k <;> [rw [h]; skip] <;> simp [y'', h, hgk_sup, hg'_sup m],
          hg'_nn, fun m ↦ hu''_eq ▸ hg'_le m, fun m hm ↦ by
            rw [hu''_eq]; by_cases h : m = k
            · rw [h]; exact hgk_eq (by simpa [y'', h] using hm)
            · exact hg'_eq m (by simpa [y'', h] using hm)⟩)
        (Finset.sum_lt_sum (fun m _ ↦ by by_cases h : m = k <;> [rw [h]; skip] <;> simp [y'', h])
          ⟨k, hkJ, by simp [y'', max_eq_left (sub_nonneg.mpr hyk.le), hyk]⟩)
  rcases lt_or_eq_of_le (hratio y' hy'_dem) with hratio_lt | hratio_eq
  · have hy'_le_J : ∀ m ∈ J, y' m ≤ y m := fun m hmJ ↦ by
      rcases eq_or_lt_of_le (hy'_dem.1 m) with hm0 | hm_pos
      · exact hm0 ▸ hy.1 m
      · have hmq := hJq m hmJ; rcases eq_or_lt_of_le (hq'.1 m) with hq'm0 | hq'm_pos
        · have hg'm0 : g' m = 0 := by rw [hg'_eq m hm_pos, ← hq'm0, zero_mul]
          have hgm0 : g m = 0 := le_antisymm (by simpa [hmq ▸ hq'm0.symm] using hg_le m) (hg_nn m)
          by_contra hym_lt; push Not at hym_lt
          exact h_repl hmJ hym_lt (le_antisymm
            (by simpa [hg'm0] using (mem_supergradOn_Ici_iff.mp (hg'_sup m)).2 (y m) (hy.1 m))
            (by simpa [hgm0] using
              (mem_supergradOn_Ici_iff.mp (hg_sup m)).2 (y' m) (hy'_dem.1 m)))
            (by simpa [hg'm0, ← hgm0] using hg_sup m) (fun _ ↦ by rw [hg'm0, ← hq'm0, zero_mul])
        · exact le_of_lt_supergradOn (hg_sup m) (hg'_sup m) <| by
            have h1 : g m ≤ q' m * (u y / b) := hmq ▸ hg_le m
            exact (hg'_eq m hm_pos) ▸
              lt_of_le_of_lt h1 (mul_lt_mul_of_pos_left hratio_lt hq'm_pos)
    linarith [Finset.sum_nonpos fun m hmJ ↦ max_le (sub_nonpos.mpr (hy'_le_J m hmJ)) le_rfl]
  · have hsum_J := hsum_eq y' hy'_dem hratio_eq
    have hg'_eq_J : ∀ m ∈ J, 0 < y' m → g' m = g m := fun m hmJ hm_pos ↦ by
      have hge : g m ≤ g' m := by rw [hg'_eq m hm_pos, ← hratio_eq, hJq m hmJ]; exact hg_le m
      refine le_antisymm ?_ hge; rcases eq_or_lt_of_le (hy.1 m) with hm0 | hym_pos
      · exact supergradOn_antitone (hg_sup m) (hg'_sup m) (hm0 ▸ hm_pos)
      · rw [hg'_eq m hm_pos, hg_eq m hym_pos, hJq m hmJ, hratio_eq]
    obtain ⟨k, hkJ, hwk_max⟩ : ∃ k ∈ J, 0 < max (y' k - y k) 0 := by
      by_contra hnone; push Not at hnone; linarith [Finset.sum_nonpos hnone]
    have hyk : y k < y' k := sub_pos.mp ((lt_max_iff.mp hwk_max).resolve_right (lt_irrefl 0))
    have hgk_eq : g' k = g k := hg'_eq_J k hkJ (lt_of_le_of_lt (hy.1 k) hyk)
    have hwk_lt : w k (y k) < w k (y' k) :=
      lt_of_le_of_ne (hw_mono k (hy.1 k) (hy'_dem.1 k) hyk.le) fun hweq ↦
        h_repl hkJ hyk hweq (hgk_eq ▸ hg_sup k)
          fun hk_pos ↦ by rw [hgk_eq, hg_eq k hk_pos, hJq k hkJ, hratio_eq]
    obtain ⟨j₂, hj₂J, hwj₂⟩ : ∃ j₂ ∈ J, w j₂ (y' j₂) < w j₂ (y j₂) := by
      by_contra hnone; push Not at hnone; linarith [Finset.sum_lt_sum hnone ⟨k, hkJ, hwk_lt⟩]
    have hyj₂ : y' j₂ < y j₂ :=
      lt_of_not_ge fun hle ↦ absurd (hw_mono j₂ (hy.1 j₂) (hy'_dem.1 j₂) hle) (not_le_of_gt hwj₂)
    have hyj₂_pos : 0 < y j₂ := lt_of_le_of_lt (hy'_dem.1 j₂) hyj₂
    have hgj₂_eq : g' j₂ = q' j₂ * (u y' / b') := by
      have h2 : q' j₂ * (u y' / b') = g j₂ := by rw [hJq j₂ hj₂J, ← hratio_eq, hg_eq j₂ hyj₂_pos]
      linarith [hg'_le j₂, supergradOn_antitone (hg'_sup j₂) (hg_sup j₂) hyj₂]
    have hgj₂_sup : g' j₂ ∈ supergradOn (LinearMap.mul ℝ ℝ) (Set.Ici 0) (w j₂) (y j₂) :=
      (show g' j₂ = g j₂ by rw [hgj₂_eq, hJq j₂ hj₂J, ← hratio_eq, hg_eq j₂ hyj₂_pos]) ▸ hg_sup j₂
    have hgk_sup : g' k ∈ supergradOn (LinearMap.mul ℝ ℝ) (Set.Ici 0) (w k) (y k) :=
      hgk_eq ▸ hg_sup k
    have hkj : k ≠ j₂ := by rintro rfl; linarith
    have hwk_end := eq_add_mul_of_mem_supergradOn_Ici (hw_conc k) (hy.1 k) hyk hgk_sup
      (hg'_sup k) ⟨hyk.le, le_rfl⟩
    have hwj_end := eq_add_mul_of_mem_supergradOn_Ici (hw_conc j₂) (hy'_dem.1 j₂) hyj₂
      (hg'_sup j₂) hgj₂_sup ⟨hyj₂.le, le_rfl⟩
    have hgk_pos : 0 < g' k := pos_of_mul_pos_left (by linarith) (sub_pos.mpr hyk).le
    have hgj_pos : 0 < g' j₂ := pos_of_mul_pos_left (by linarith) (sub_pos.mpr hyj₂).le
    set δ : ℝ := min (g' k * (y' k - y k)) (g' j₂ * (y j₂ - y' j₂))
    have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
    set εk : ℝ := δ / g' k; set εj : ℝ := δ / g' j₂
    have ⟨hεk_pos, hεj_pos⟩ : 0 < εk ∧ 0 < εj := ⟨div_pos hδ_pos hgk_pos, div_pos hδ_pos hgj_pos⟩
    have hεk_le : εk ≤ y' k - y k :=
      (div_le_iff₀ hgk_pos).mpr (by rw [mul_comm]; exact min_le_left _ _)
    have hεj_le : εj ≤ y j₂ - y' j₂ :=
      (div_le_iff₀ hgj_pos).mpr (by rw [mul_comm]; exact min_le_right _ _)
    let z₁ : M → ℝ := Function.update y' k (y' k - εk)
    let y'' : M → ℝ := Function.update z₁ j₂ (y' j₂ + εj)
    have hz₁_nn : z₁ ∈ nonnegOrthant M := update_mem_nonneg hy'_dem.1 (by linarith [hy.1 k])
    have hy''_nn : y'' ∈ nonnegOrthant M := update_mem_nonneg hz₁_nn (by linarith [hy'_dem.1 j₂])
    have ⟨hy''k, hy''j⟩ : y'' k = y' k - εk ∧ y'' j₂ = y' j₂ + εj :=
      ⟨by simp [y'', z₁, hkj], by simp [y'']⟩
    have hy''_other : ∀ m, m ≠ k → m ≠ j₂ → y'' m = y' m :=
      fun m h1 h2 ↦ by simp [y'', z₁, h1, h2]
    have hwk_new : w k (y' k - εk) = w k (y' k) - δ := by
      have := eq_add_mul_of_mem_supergradOn_Ici (hw_conc k) (hy.1 k) hyk hgk_sup (hg'_sup k)
        (t := y' k - εk) ⟨by linarith, by linarith⟩
      linarith [mul_div_cancel₀ δ hgk_pos.ne']
    have hwj_new : w j₂ (y' j₂ + εj) = w j₂ (y' j₂) + δ := by
      have := eq_add_mul_of_mem_supergradOn_Ici (hw_conc j₂) (hy'_dem.1 j₂) hyj₂ (hg'_sup j₂)
        hgj₂_sup (t := y' j₂ + εj) ⟨by linarith, by linarith⟩
      linarith [mul_div_cancel₀ δ hgj_pos.ne']
    have hu_eq : u y'' = u y' := by
      have hd1 := update_sub_eq hw_eq hy'_dem.1 k (by linarith [hy.1 k] : 0 ≤ y' k - εk)
      have hd2 := update_sub_eq hw_eq hz₁_nn j₂ (by linarith [hy'_dem.1 j₂] : 0 ≤ y' j₂ + εj)
      change u z₁ - u y' = _ at hd1; change u y'' - u z₁ = _ at hd2
      rw [show z₁ j₂ = y' j₂ by simp [z₁, hkj.symm]] at hd2; linarith
    refine h_min_lt ((mem_galeDemandSet_iff_separable hw_eq hb' hq' hy''_nn).mpr
      ⟨hu_eq ▸ hy'_dem.2.1, g', fun m ↦ mem_supergradOn_Ici_iff.mpr ⟨hy''_nn m, fun t ht ↦ ?_⟩,
        hg'_nn, fun m ↦ hu_eq ▸ hg'_le m, fun m hm_pos ↦ ?_⟩)
      (Finset.sum_lt_sum (fun m _ ↦ ?_) ⟨k, hkJ, ?_⟩)
    · have hsup := (mem_supergradOn_Ici_iff.mp (hg'_sup m)).2 t ht
      by_cases hmk : m = k; · rw [hmk] at hsup ⊢; rw [hy''k, hwk_new]
                              linarith [mul_div_cancel₀ δ hgk_pos.ne']
      by_cases hmj : m = j₂; · rw [hmj] at hsup ⊢; rw [hy''j, hwj_new]
                               linarith [mul_div_cancel₀ δ hgj_pos.ne']
      rw [hy''_other m hmk hmj]; exact hsup
    · rw [hu_eq]; by_cases hmk : m = k; · exact hmk ▸ hg'_eq k (lt_of_le_of_lt (hy.1 k) hyk)
      by_cases hmj : m = j₂; · exact hmj ▸ hgj₂_eq
      exact hg'_eq m (hy''_other m hmk hmj ▸ hm_pos)
    · by_cases hmk : m = k; · rw [hmk, hy''k]; exact max_le_max_right 0 (by linarith)
      by_cases hmj : m = j₂; · rw [hmj, hy''j, max_eq_right (by linarith)]; exact le_max_right _ _
      rw [hy''_other m hmk hmj]
    · rw [hy''k, max_eq_left (by linarith), max_eq_left (by linarith)]; linarith
/-- Price-decrease Gale substitutes for separable utilities under sequential attainment. -/
theorem separable_galePriceDec {M : Type*} [Fintype M] {u : (M → ℝ) → ℝ} [IsUtilityFun u]
    (hsep : IsSeparableUtility u) (hatt : HasSequentialDemandAttainment u) {b : ℝ} (hb : 0 < b)
    {q q' y : M → ℝ} (hq : q ∈ galePriceDomain u) (hq' : q' ∈ galePriceDomain u) (hqq' : q' ≤ q)
    (hy : y ∈ galeDemandSet u q b) :
    ∃ y' ∈ galeDemandSet u q' b, ∀ j, q' j = q j → y' j ≤ y j := by
  classical
  obtain ⟨w, hw_eq, hw0, hw_conc, hw_mono, hcont⟩ := exists_canonical_separable hsep
  let J : Finset M := Finset.univ.filter fun j ↦ q' j = q j
  have hratio : ∀ y' ∈ galeDemandSet u q' b, u y / b ≤ u y' / b := fun y' hy' ↦ by
    refine (div_le_div_iff_of_pos_right hb).mpr ?_; by_contra hlt; push Not at hlt
    exact absurd (separable_le_of_ratio_lt hw_eq hw_mono hb hb hq hq' hqq' hy hy'
      ((div_lt_div_iff_of_pos_right hb).mpr hlt)) (not_le_of_gt hlt)
  have hsum_eq : ∀ y' ∈ galeDemandSet u q' b, u y / b = u y' / b →
      ∑ m ∈ J, w m (y' m) ≤ ∑ m ∈ J, w m (y m) := fun y' hy' hreq ↦ by
    have huy_eq : u y = u y' := (div_left_inj₀ hb.ne').mp hreq
    obtain ⟨_, g, hg_sup, _, _, hg_eq⟩ := (mem_galeDemandSet_iff_separable hw_eq hb hq hy.1).mp hy
    obtain ⟨huy', g', hg'_sup, _, hg'_le, _⟩ :=
      (mem_galeDemandSet_iff_separable hw_eq hb hq' hy'.1).mp hy'
    have hnotJ_le : ∀ m, ¬ q' m = q m → w m (y m) ≤ w m (y' m) := fun m hm ↦ by
      rcases eq_or_lt_of_le (hy.1 m) with hm0 | hm_pos
      · exact hm0 ▸ hw_mono m le_rfl (hy'.1 m) (hy'.1 m)
      · refine hw_mono m (hy.1 m) (hy'.1 m) (le_of_supergradOn_lt (hg_sup m) (hg'_sup m) ?_)
        have h2 := hg_eq m hm_pos; rw [huy_eq] at h2
        linarith [hg'_le m,
          mul_lt_mul_of_pos_right (lt_of_le_of_ne (hqq' m) hm) (div_pos huy' hb)]
    have h1 := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun m ↦ q' m = q m)
      (fun m ↦ w m (y' m))).trans (hw_eq y' hy'.1).symm
    have h2 := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun m ↦ q' m = q m)
      (fun m ↦ w m (y m))).trans (hw_eq y hy.1).symm
    change (∑ m ∈ J, w m (y' m)) + _ = u y' at h1; change (∑ m ∈ J, w m (y m)) + _ = u y at h2
    linarith [Finset.sum_le_sum (s := Finset.univ.filter fun m ↦ ¬ q' m = q m)
      fun m hm ↦ hnotJ_le m (Finset.mem_filter.mp hm).2]
  obtain ⟨y', hy'_dem, hy'_le⟩ := separable_exists_min_excess_le hw_eq hw0 hw_conc hw_mono hcont
    hatt hb hb hq hq' hy J (fun _ hm ↦ (Finset.mem_filter.mp hm).2) hratio hsum_eq
  exact ⟨y', hy'_dem, fun j hj ↦ hy'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)⟩
/-- Budget-decrease Gale substitutes for separable utilities under sequential attainment. -/
theorem separable_galeBudgetDec {M : Type*} [Fintype M] {u : (M → ℝ) → ℝ} [IsUtilityFun u]
    (hsep : IsSeparableUtility u) (hatt : HasSequentialDemandAttainment u)
    {b b' : ℝ} (hb' : 0 < b') (hbb' : b' ≤ b) {q y : M → ℝ}
    (hq : q ∈ galePriceDomain u) (hy : y ∈ galeDemandSet u q b) :
    ∃ y' ∈ galeDemandSet u q b', y' ≤ y := by
  classical
  rcases eq_or_lt_of_le hbb' with rfl | hb'_lt; · exact ⟨y, hy, le_rfl⟩
  have hb : 0 < b := lt_trans hb' hb'_lt
  obtain ⟨w, hw_eq, hw0, hw_conc, hw_mono, hcont⟩ := exists_canonical_separable hsep
  obtain ⟨y', hy'_dem, hy'_le⟩ := separable_exists_min_excess_le hw_eq hw0 hw_conc hw_mono hcont
    hatt hb hb' hq hq hy Finset.univ (fun _ _ ↦ rfl)
    (fun y' hy' ↦ by
      by_contra hlt; push Not at hlt
      have huy_le := separable_le_of_ratio_lt hw_eq hw_mono hb hb' hq hq le_rfl hy hy' hlt
      linarith [div_lt_div_of_pos_left hy.2.1 hb' hb'_lt,
        (div_le_div_iff_of_pos_right hb').mpr huy_le])
    (fun y' hy' hreq ↦ by
      rw [← hw_eq y' hy'.1, ← hw_eq y hy.1, ← mul_div_cancel₀ (u y') hb'.ne',
        ← mul_div_cancel₀ (u y) hb.ne', ← hreq]
      exact mul_le_mul_of_nonneg_right hb'_lt.le (div_pos hy.2.1 hb).le)
  exact ⟨y', hy'_dem, fun j ↦ hy'_le j (Finset.mem_univ j)⟩
/-- Satiated zero-price Gale substitutes for separable utilities under sequential attainment. -/
theorem separable_galeZeroPrice {M : Type*} [Fintype M] {u : (M → ℝ) → ℝ}
    [hu : IsUtilityFun u] (hsep : IsSeparableUtility u) (hatt : HasSequentialDemandAttainment u)
    (h0 : (0 : M → ℝ) ∈ galePriceDomain u) {b : ℝ} (hb : 0 < b)
    {q y : M → ℝ} (hq : q ∈ nonnegOrthant M) (hy : y ∈ galeDemandSet u 0 b) :
    ∃ y' ∈ galeDemandSet u q b, y' ≤ y := by
  classical
  have hq_dom : q ∈ galePriceDomain u := by
    obtain ⟨_, b₀, hb₀, C, hC⟩ := mem_galePriceDomain_iff.mp h0
    refine mem_galePriceDomain_iff.mpr ⟨hq, b₀, hb₀, C, fun _ ⟨z, ⟨hz_nn, hz_pos⟩, hr⟩ ↦ hr ▸ ?_⟩
    have hdot : 0 ≤ q ⬝ᵥ z := Finset.sum_nonneg fun m _ ↦ mul_nonneg (hq m) (hz_nn m)
    exact le_trans (by simp only [galeObj_def, zero_dotProduct, sub_zero]; linarith)
      (hC ⟨z, ⟨hz_nn, hz_pos⟩, rfl⟩)
  obtain ⟨w, hw_eq, hw0, _, hw_mono, hcont⟩ := exists_canonical_separable hsep
  obtain ⟨U, hK_compact, hK_ne, _⟩ :=
    exists_compact_galeDemand_box hw_eq hw0 hw_mono hcont hatt hq_dom hb
  obtain ⟨y', ⟨hy'_dem, hy'_U⟩, hy'_min⟩ := hK_compact.exists_isMinOn hK_ne
    (show Continuous fun z : M → ℝ ↦ ∑ j : M, z j by fun_prop).continuousOn
  refine ⟨y', hy'_dem, fun k ↦ ?_⟩; by_contra hlt; push Not at hlt
  have hwk_eq : w k (y' k) = w k (y k) := by
    let z : M → ℝ := Function.update y k (y' k)
    have hz_nn : z ∈ nonnegOrthant M := update_mem_nonneg hy.1 (hy'_dem.1 k)
    have hz_pos : 0 < u z := lt_of_lt_of_le hy.2.1
      (hu.monotoneOn hy.1 hz_nn fun m ↦ by by_cases h : m = k <;> simp [z, h, hlt.le])
    have hobj := hy.2.2 z hz_nn hz_pos; simp only [galeObj_def, zero_dotProduct, sub_zero] at hobj
    have huz_le := (Real.log_le_log_iff hz_pos hy.2.1).mp ((mul_le_mul_iff_right₀ hb).mp hobj)
    linarith [hw_mono k (hy.1 k) (hy'_dem.1 k) hlt.le, update_sub_eq hw_eq hy.1 k (hy'_dem.1 k)]
  let y'' : M → ℝ := Function.update y' k (y k)
  have hy''_nn : y'' ∈ nonnegOrthant M := update_mem_nonneg hy'_dem.1 (hy.1 k)
  have hu''_eq : u y'' = u y' := by linarith [update_sub_eq hw_eq hy'_dem.1 k (hy.1 k), hwk_eq]
  have hdot_le : q ⬝ᵥ y'' ≤ q ⬝ᵥ y' := Finset.sum_le_sum fun m _ ↦ by
    by_cases hmk : m = k <;> [rw [hmk]; skip] <;>
      simp [y'', hmk, mul_le_mul_of_nonneg_left hlt.le (hq k)]
  have hy''_dem : y'' ∈ galeDemandSet u q b := mem_galeDemandSet_iff.mpr
    ⟨hy''_nn, hu''_eq ▸ hy'_dem.2.1, fun z hz_nn hz_pos ↦ by
      have h1 := hy'_dem.2.2 z hz_nn hz_pos; simp only [galeObj_def, hu''_eq] at h1 ⊢; linarith⟩
  have hy''_U : ∀ m, y'' m ≤ U m := fun m ↦ by
    by_cases hmk : m = k <;> [rw [hmk]; skip] <;>
      simp [y'', hmk, le_trans hlt.le (hy'_U k), hy'_U m]
  exact absurd (hy'_min ⟨hy''_dem, hy''_U⟩) (not_le_of_gt (Finset.sum_lt_sum (fun m _ ↦ by
    by_cases hmk : m = k <;> [rw [hmk]; skip] <;> simp [y'', hmk, hlt.le])
    ⟨k, Finset.mem_univ k, by simp [y'', hlt]⟩))
/-- Every separable utility satisfying sequential demand attainment is `Σ`-Gale-substitutes. -/
theorem isSigmaGaleSubstitutes_of_isSeparableUtility {M : Type*} [Fintype M]
    {u : (M → ℝ) → ℝ} [IsUtilityFun u] (hsep : IsSeparableUtility u)
    (hatt : HasSequentialDemandAttainment u) : IsSigmaGaleSubstitutes u :=
  ⟨⟨fun _ hb _ hq _ hq' hqq' _ hy ↦ separable_galePriceDec hsep hatt hb hq hq' hqq' hy,
    fun _ _ hb' hbb' _ hq _ hy ↦ separable_galeBudgetDec hsep hatt hb' hbb' hq hy⟩,
   fun h0 _ hb _ hq _ hy ↦ separable_galeZeroPrice hsep hatt h0 hb hq hy⟩
/-- Without sequential demand attainment, `u(x) = x₀ + x₁ / (x₁ + 1)` on `Fin 2 → ℝ` is a
separable utility function that fails both `IsGaleSubstitutes` and `IsSigmaGaleSubstitutes`. -/
theorem exists_isSeparableUtility_not_isSigmaGaleSubstitutes_without_attainment :
    ∃ u : (Fin 2 → ℝ) → ℝ, IsUtilityFun u ∧ IsSeparableUtility u ∧
      ¬ IsGaleSubstitutes u ∧ ¬ IsSigmaGaleSubstitutes u := by
  let v : Fin 2 → ℝ → ℝ := fun j t ↦ if j = 0 then t else t / (t + 1)
  let u : (Fin 2 → ℝ) → ℝ := fun x ↦ ∑ j : Fin 2, v j (x j)
  have hu_eq : ∀ x, u x = x 0 + x 1 / (x 1 + 1) := fun x ↦ by simp [u, v, Fin.sum_univ_two]
  have hconc1 : ConcaveOn ℝ (Set.Ici (0 : ℝ)) fun t ↦ t / (t + 1) :=
    ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ by
      have ⟨hx0, hy0⟩ : 0 ≤ x ∧ 0 ≤ y := ⟨hx, hy⟩
      have ⟨hd1, hd2, hd3⟩ : 0 < x + 1 ∧ 0 < y + 1 ∧ 0 < a * x + b * y + 1 :=
        ⟨by linarith, by linarith, by nlinarith⟩
      simp only [smul_eq_mul]; rw [← sub_nonneg, show (a * x + b * y) / (a * x + b * y + 1) -
          (a * (x / (x + 1)) + b * (y / (y + 1))) =
          a * b * (x - y) ^ 2 / ((x + 1) * (y + 1) * (a * x + b * y + 1)) by
        field_simp
        have hpoly : (a + b) * (a * x + b * y) * (x + 1) * (y + 1) -
            (a * x + b * y + (a + b)) * (a * x * (y + 1) + b * y * (x + 1)) =
            a * b * (x - y) ^ 2 := by ring
        rwa [hab, one_mul] at hpoly]
      positivity⟩
  have hmono1 : MonotoneOn (fun t : ℝ ↦ t / (t + 1)) (Set.Ici 0) := fun x hx y hy hxy ↦ by
    have ⟨hx0, hy0⟩ : 0 ≤ x ∧ 0 ≤ y := ⟨hx, hy⟩
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hcont1 : ContinuousOn (fun t : ℝ ↦ t / (t + 1)) (Set.Ici 0) :=
    continuousOn_id.div (continuousOn_id.add continuousOn_const) fun t ht ↦ by
      linarith [Set.mem_Ici.mp ht]
  have hu_util : IsUtilityFun u := isUtilityFun_of_separable (v := v)
    (fun j ↦ by fin_cases j <;> norm_num [v])
    (fun j ↦ by fin_cases j <;> [exact ⟨convex_Ici 0, fun _ _ _ _ _ _ _ _ _ ↦ by simp [v]⟩;
      simpa [v] using hconc1])
    (fun j ↦ by fin_cases j <;> [exact continuousOn_id; simpa [v] using hcont1])
    (fun j ↦ by fin_cases j <;> [exact fun _ _ _ _ hxy ↦ hxy; simpa [v] using hmono1])
    ⟨fun j ↦ if j = 0 then (1 : ℝ) else 0,
      fun j ↦ by dsimp only; split_ifs <;> norm_num, by simp [v, Fin.sum_univ_two]⟩
  let q : Fin 2 → ℝ := fun _ ↦ 1; let q' : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else 0
  let y : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else 0
  have hq'_lt0 : ∀ x ∈ nonnegOrthant (Fin 2), 0 < u x → galeObj u q' 1 x < 0 := by
    intro x hx hux; have ⟨hx0, hx1⟩ : 0 ≤ x 0 ∧ 0 ≤ x 1 := ⟨hx 0, hx 1⟩
    have hfrac : x 1 / (x 1 + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    rw [galeObj_def, one_mul, show q' ⬝ᵥ x = x 0 by simp [q', dotProduct]]
    linarith [Real.log_lt_log hux (by rw [hu_eq]; linarith : u x < x 0 + 1),
      Real.log_le_sub_one_of_pos (by linarith : 0 < x 0 + 1)]
  have hy_dem : y ∈ galeDemandSet u q 1 := by
    refine mem_galeDemandSet_iff.mpr ⟨fun j ↦ by dsimp only [y]; split_ifs <;> norm_num,
      by simp [hu_eq, y], fun z hz huz ↦ ?_⟩
    have hfrac : z 1 / (z 1 + 1) ≤ z 1 := div_le_self (hz 1) (by linarith [hz 1])
    have hule : u z ≤ z 0 + z 1 := by rw [hu_eq]; linarith
    have hlog := Real.log_le_sub_one_of_pos huz
    rw [show galeObj u q 1 y = -1 by simp [galeObj_def, hu_eq y, q, y, dotProduct],
      galeObj_def, one_mul, show q ⬝ᵥ z = z 0 + z 1 by simp [q, dotProduct, Fin.sum_univ_two]]
    linarith
  have hnot_gs : ¬ IsGaleSubstitutes u := fun hgs ↦ by
    obtain ⟨y', hy'_dem, _⟩ := hgs.1 1 zero_lt_one q
      (pos_prices_mem_galePriceDomain (fun _ ↦ zero_le_one) (fun _ ↦ zero_lt_one)) q'
      (mem_galePriceDomain_iff.mpr ⟨fun j ↦ by dsimp only [q']; split_ifs <;> norm_num,
        1, zero_lt_one, 0, by rintro _ ⟨x, ⟨hx, hux⟩, rfl⟩; exact (hq'_lt0 x hx hux).le⟩)
      (fun j ↦ by dsimp only [q', q]; split_ifs <;> norm_num) y hy_dem
    let xSeq : ℕ → Fin 2 → ℝ := fun k j ↦ if j = 0 then 0 else (k : ℝ) + 1
    have hlog_lim : Tendsto (fun k : ℕ ↦ Real.log (((k : ℝ) + 1) / ((k : ℝ) + 2)))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) - 1 / (((k : ℝ) + 1) + 1)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1))
      simpa [Function.comp_def, Real.log_one] using
        (Real.continuousAt_log one_ne_zero).tendsto.comp (h1.congr fun k ↦ by field_simp; ring)
    obtain ⟨k, hk⟩ :=
      (hlog_lim.eventually (eventually_gt_nhds (hq'_lt0 y' hy'_dem.1 hy'_dem.2.1))).exists
    have hobj_k : galeObj u q' 1 (xSeq k) = Real.log (((k : ℝ) + 1) / ((k : ℝ) + 2)) := by
      simp only [galeObj_def, one_mul, hu_eq, xSeq, q', dotProduct, Fin.sum_univ_two,
        Fin.isValue, ↓reduceIte, Fin.reduceEq, zero_add, mul_zero]; ring_nf
    exact absurd (hy'_dem.2.2 (xSeq k) (fun j ↦ by dsimp only [xSeq]; split_ifs <;> positivity)
      (by simp only [hu_eq, xSeq, Fin.isValue, ↓reduceIte, Fin.reduceEq, zero_add]; positivity))
      (not_le_of_gt (hobj_k ▸ hk))
  exact ⟨u, hu_util, isSeparableUtility_sum v, hnot_gs, fun h ↦ hnot_gs h.1⟩

/-- Even under positive-budget sequential demand attainment (`HasSequentialDemandAttainmentPos`),
the 1-good separable non-satiable utility `u(x) = x₀ / (x₀ + 1)` satisfies
`0 ∈ galePriceDomain u`, `galeDemandSet u 0 1 = ∅`, and violates `IsGaleSubstitutes` and
`IsSigmaGaleSubstitutes`. -/
theorem exists_isSeparableUtility_posAttainment_not_isGaleSubstitutes :
    ∃ u : (Fin 1 → ℝ) → ℝ, IsUtilityFun u ∧ IsSeparableUtility u ∧ IsNonSatiable u ∧
      HasSequentialDemandAttainmentPos u ∧ (0 : Fin 1 → ℝ) ∈ galePriceDomain u ∧
      galeDemandSet u 0 1 = ∅ ∧ ¬ IsGaleSubstitutes u ∧ ¬ IsSigmaGaleSubstitutes u := by
  let v : Fin 1 → ℝ → ℝ := fun _ t ↦ t / (t + 1)
  let u : (Fin 1 → ℝ) → ℝ := fun x ↦ x 0 / (x 0 + 1)
  have hu_sum : ∀ x, u x = ∑ j : Fin 1, v j (x j) := fun x ↦ by simp [u, v]
  have hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) fun t ↦ t / (t + 1) :=
    ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ by
      have ⟨hx0, hy0⟩ : 0 ≤ x ∧ 0 ≤ y := ⟨hx, hy⟩
      have ⟨hd1, hd2, hd3⟩ : 0 < x + 1 ∧ 0 < y + 1 ∧ 0 < a * x + b * y + 1 :=
        ⟨by linarith, by linarith, by nlinarith⟩
      simp only [smul_eq_mul]; rw [← sub_nonneg, show (a * x + b * y) / (a * x + b * y + 1) -
          (a * (x / (x + 1)) + b * (y / (y + 1))) =
          a * b * (x - y) ^ 2 / ((x + 1) * (y + 1) * (a * x + b * y + 1)) by
        field_simp; have hp : (a + b) * (a * x + b * y) * (x + 1) * (y + 1) -
          (a * x + b * y + (a + b)) * (a * x * (y + 1) + b * y * (x + 1)) =
          a * b * (x - y) ^ 2 := by ring
        rwa [hab, one_mul] at hp]
      positivity⟩
  have hmono : MonotoneOn (fun t : ℝ ↦ t / (t + 1)) (Set.Ici 0) := fun x hx y hy hxy ↦ by
    have ⟨hx0, hy0⟩ : 0 ≤ x ∧ 0 ≤ y := ⟨hx, hy⟩
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hcont : ContinuousOn (fun t : ℝ ↦ t / (t + 1)) (Set.Ici 0) :=
    continuousOn_id.div (continuousOn_id.add continuousOn_const) fun t ht ↦ by
      linarith [Set.mem_Ici.mp ht]
  have hu_util : IsUtilityFun u := (funext hu_sum).symm ▸ isUtilityFun_of_separable (v := v)
    (fun _ ↦ by norm_num [v]) (fun _ ↦ hconc) (fun _ ↦ hcont) (fun _ ↦ hmono)
    ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, by simp [v]⟩
  have hu_ns : IsNonSatiable u := fun x hx ↦ ⟨fun _ ↦ x 0 + 1, fun _ ↦ by linarith [hx 0], by
    have hx0 : 0 ≤ x 0 := hx 0; simp only [u]
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith⟩
  have hu_att : HasSequentialDemandAttainmentPos u := fun p hp b hb x _ _ hp_lim hu_lim ↦ by
    rcases eq_or_lt_of_le (hp 0) with hp0 | hp_pos
    · have h0 : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 b) := by
        simpa [dotProduct, ← hp0] using hp_lim
      exact absurd (tendsto_nhds_unique h0 tendsto_const_nhds) hb.ne'
    · have hx_lim : Tendsto (fun k ↦ x k 0) atTop (𝓝 (b / p 0)) := by
        have hmul := (show Tendsto (fun k ↦ p 0 * x k 0) atTop (𝓝 b) from by
          simpa [dotProduct] using hp_lim).const_mul (p 0)⁻¹
        simpa [inv_mul_cancel_left₀ hp_pos.ne', div_eq_inv_mul] using hmul
      exact ⟨fun _ ↦ b / p 0, fun _ ↦ div_nonneg hb.le hp_pos.le, tendsto_nhds_unique
        (hx_lim.div (hx_lim.add tendsto_const_nhds)
          (by linarith [div_nonneg hb.le hp_pos.le])) hu_lim,
        by simp [dotProduct, mul_div_cancel₀ _ hp_pos.ne']⟩
  have h0_dom : (0 : Fin 1 → ℝ) ∈ galePriceDomain u :=
    ⟨zero_mem_nonnegOrthant _, 1, zero_lt_one, 0, by
      rintro _ ⟨y, ⟨hy, hyp⟩, rfl⟩
      have hlt1 : u y < 1 := by simp only [u]; rw [div_lt_one (by linarith [hy 0])]; linarith [hy 0]
      simpa [galeObj_def] using (Real.log_neg hyp hlt1).le⟩
  have hg0_empty : galeDemandSet u 0 1 = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ by
    obtain ⟨z, hz_nn, huz⟩ := hu_ns y hy.1
    have hlt := Real.log_lt_log hy.2.1 huz
    have hobj := hy.2.2 z hz_nn (lt_trans hy.2.1 huz)
    simp only [galeObj_def, one_mul, zero_dotProduct, sub_zero] at hobj; linarith
  have hnot_gs : ¬ IsGaleSubstitutes u := fun hgs ↦ by
    let q : Fin 1 → ℝ := fun _ ↦ 1 / 2
    have hq_dom : q ∈ galePriceDomain u :=
      @pos_prices_mem_galePriceDomain _ _ u hu_util q (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
    have hy1 : (fun _ : Fin 1 ↦ (1 : ℝ)) ∈ galeDemandSet u q 1 :=
      mem_galeDemandSet_iff.mpr ⟨fun _ ↦ zero_le_one, by norm_num [u], fun z hz huz ↦ by
        have hz0 : 0 ≤ z 0 := hz 0
        have hsec : u z ≤ 1 / 2 + (1 / 4 : ℝ) * (z 0 - 1) := by
          simp only [u]; rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg (z 0 - 1)]
        have hlog := Real.log_le_sub_one_of_pos (div_pos huz (by norm_num : (0 : ℝ) < 1 / 2))
        rw [Real.log_div huz.ne' (by norm_num)] at hlog
        simp only [galeObj_def, one_mul, q, dotProduct, Fin.sum_univ_one, u]
        norm_num at hlog hsec ⊢; linarith⟩
    obtain ⟨y', hy', _⟩ := hgs.1 1 zero_lt_one q hq_dom 0 h0_dom (fun _ ↦ by norm_num [q]) _ hy1
    rw [hg0_empty] at hy'; exact Set.notMem_empty _ hy'
  exact ⟨u, hu_util, ⟨v, fun x _ ↦ hu_sum x⟩, hu_ns, hu_att, h0_dom, hg0_empty, hnot_gs,
    fun h ↦ hnot_gs h.1⟩

/-- Separable utility `u(x) = min(x₀, 2/5) + x₁` on `Fin 2 → ℝ`, which is
`Σ`-Gale-substitutes yet violates weak gross substitutes. -/
noncomputable def sepNotWGSUtility (x : Fin 2 → ℝ) : ℝ := min (x 0) (2 / 5) + x 1
theorem sepNotWGSUtility_def :
    sepNotWGSUtility = fun x : Fin 2 → ℝ ↦ min (x 0) (2 / 5) + x 1 := rfl
@[simp, grind =] theorem sepNotWGSUtility_apply (x : Fin 2 → ℝ) :
    sepNotWGSUtility x = min (x 0) (2 / 5) + x 1 := rfl
/-- `sepNotWGSUtility` is a separable utility function. -/
theorem isSeparableUtility_sepNotWGSUtility : IsSeparableUtility sepNotWGSUtility :=
  ⟨fun j t ↦ if j = 0 then min t (2 / 5) else t, fun x _ ↦ by simp [Fin.sum_univ_two]⟩
/-- `sepNotWGSUtility` is a valid utility function. -/
theorem isUtilityFun_sepNotWGSUtility : IsUtilityFun sepNotWGSUtility := by
  have hconc0 : ConcaveOn ℝ (Set.Ici (0 : ℝ)) fun t ↦ min t (2 / 5) :=
    ⟨convex_Ici 0, fun x _ y _ a b ha hb hab ↦ by
      simp only [smul_eq_mul]
      refine le_min (add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
        (mul_le_mul_of_nonneg_left (min_le_left _ _) hb)) ?_
      linarith [mul_le_mul_of_nonneg_left (min_le_right x (2 / 5)) ha,
        mul_le_mul_of_nonneg_left (min_le_right y (2 / 5)) hb]⟩
  rw [show sepNotWGSUtility = fun x : Fin 2 → ℝ ↦
    ∑ j : Fin 2, (if j = 0 then min (x j) (2 / 5) else x j) by ext x; simp [Fin.sum_univ_two]]
  refine isUtilityFun_of_separable (v := fun j t ↦ if j = 0 then min t (2 / 5) else t)
    (fun j ↦ by fin_cases j <;> norm_num)
    (fun j ↦ by fin_cases j <;> [simpa using hconc0;
      exact ⟨convex_Ici 0, fun _ _ _ _ _ _ _ _ _ ↦ by simp⟩])
    (fun j ↦ by
      fin_cases j
      · exact (continuous_id.min continuous_const).continuousOn
      · exact continuousOn_id)
    (fun j _ _ _ _ hxy ↦ by fin_cases j <;> [exact min_le_min_right (2 / 5) hxy; exact hxy])
    ⟨fun j ↦ if j = 0 then (0 : ℝ) else 1,
      fun j ↦ by dsimp only; split_ifs <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩
/-- `sepNotWGSUtility` satisfies extended sequential demand attainment. -/
theorem hasSequentialDemandAttainment_sepNotWGSUtility :
    HasSequentialDemandAttainment sepNotWGSUtility := by
  intro p hp b _ x hx_nn val hp_lim hu_lim; obtain ⟨B, hB⟩ := hu_lim.bddAbove_range
  let xTilde : ℕ → Fin 2 → ℝ := fun k j ↦ if j = 0 then min (x k 0) (2 / 5) else x k 1
  have hxT_box : ∀ k, xTilde k ∈ Set.pi Set.univ
      (fun j : Fin 2 ↦ if j = 0 then Set.Icc 0 (2 / 5) else Set.Icc 0 B) := fun k j _ ↦ by
    fin_cases j
    · exact ⟨le_min (hx_nn k 0) (by norm_num), min_le_right _ _⟩
    · have h0 : 0 ≤ min (x k 0) (2 / 5) := le_min (hx_nn k 0) (by norm_num)
      have hle : x k 1 ≤ sepNotWGSUtility (x k) := by rw [sepNotWGSUtility_apply]; linarith
      exact ⟨hx_nn k 1, le_trans (by simpa [xTilde] using hle) (hB ⟨k, rfl⟩)⟩
  obtain ⟨xStar, hxStar_box, φ, hφ_mono, hxStar_lim⟩ :=
    (isCompact_univ_pi fun j ↦ by split_ifs <;> exact isCompact_Icc).tendsto_subseq hxT_box
  have hu_cont : Continuous sepNotWGSUtility :=
    ((continuous_apply 0).min continuous_const).add (continuous_apply 1)
  have hp_cont : Continuous fun z : Fin 2 → ℝ ↦ p ⬝ᵥ z := by simp only [dotProduct]; fun_prop
  exact ⟨xStar, fun j ↦ by have hj := hxStar_box j trivial; fin_cases j <;> simpa using hj.1,
    tendsto_nhds_unique ((hu_cont.tendsto xStar).comp hxStar_lim)
      ((hu_lim.comp hφ_mono.tendsto_atTop).congr fun k ↦ by
        simp [sepNotWGSUtility_apply, xTilde]),
    le_of_tendsto_of_tendsto ((hp_cont.tendsto xStar).comp hxStar_lim)
      (hp_lim.comp hφ_mono.tendsto_atTop) (Eventually.of_forall fun k ↦ by
        change p ⬝ᵥ xTilde (φ k) ≤ p ⬝ᵥ x (φ k)
        simp only [dotProduct, Fin.sum_univ_two, xTilde, Fin.isValue, ↓reduceIte, Fin.reduceEq]
        linarith [mul_le_mul_of_nonneg_left (min_le_left (x (φ k) 0) (2 / 5)) (hp 0)])⟩
/-- `sepNotWGSUtility` is `Σ`-Gale-substitutes. -/
theorem isSigmaGaleSubstitutes_sepNotWGSUtility : IsSigmaGaleSubstitutes sepNotWGSUtility :=
  @isSigmaGaleSubstitutes_of_isSeparableUtility _ _ _ isUtilityFun_sepNotWGSUtility
    isSeparableUtility_sepNotWGSUtility hasSequentialDemandAttainment_sepNotWGSUtility
private lemma demandSet_sepNotWGSUtility_aux {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    demandSet sepNotWGSUtility (fun j : Fin 2 ↦ if j = 0 then a else 1) 1 =
      {fun j : Fin 2 ↦ if j = 0 then 2 / 5 else 1 - (2 / 5) * a} := by
  let p : Fin 2 → ℝ := fun j ↦ if j = 0 then a else 1
  let x : Fin 2 → ℝ := fun j ↦ if j = 0 then 2 / 5 else 1 - (2 / 5) * a
  have hx_nn : x ∈ nonnegOrthant (Fin 2) := fun j ↦ by dsimp only [x]; split_ifs <;> nlinarith
  have hx_b : p ⬝ᵥ x ≤ 1 := by
    simp only [p, x, dotProduct, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.reduceEq]
    linarith
  have hopt : ∀ y ∈ nonnegOrthant (Fin 2), p ⬝ᵥ y ≤ 1 →
      sepNotWGSUtility y ≤ sepNotWGSUtility x := fun y _ hy_b ↦ by
    simp only [p, dotProduct, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.reduceEq,
      one_mul] at hy_b
    simp only [sepNotWGSUtility_apply, x, Fin.isValue, ↓reduceIte, Fin.reduceEq,
      min_eq_left le_rfl]
    linarith [mul_le_mul_of_nonneg_left (min_le_right (y 0) (2 / 5)) (by linarith : 0 ≤ 1 - a),
      mul_le_mul_of_nonneg_left (min_le_left (y 0) (2 / 5)) ha0.le]
  ext y; rw [mem_demandSet_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨_, hy_b, hy_max⟩ ↦ ?_, fun h ↦ h ▸ ⟨hx_nn, hx_b, hopt⟩⟩
  have hxy := hy_max x hx_nn hx_b
  simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.reduceEq, one_mul] at hy_b
  simp only [sepNotWGSUtility_apply, x, Fin.isValue, ↓reduceIte, Fin.reduceEq,
    min_eq_left le_rfl] at hxy
  have h1 := mul_le_mul_of_nonneg_left (min_le_right (y 0) (2 / 5)) (by linarith : 0 ≤ 1 - a)
  have h2 := mul_le_mul_of_nonneg_left (min_le_left (y 0) (2 / 5)) ha0.le
  have hy0 : y 0 = 2 / 5 :=
    (mul_left_cancel₀ ha0.ne' (by linarith : a * min (y 0) (2 / 5) = a * y 0)).symm.trans
      (mul_left_cancel₀ (by linarith : 1 - a ≠ 0)
        (by linarith : (1 - a) * min (y 0) (2 / 5) = (1 - a) * (2 / 5)))
  have hy1 : y 1 = 1 - (2 / 5) * a := by rw [hy0, min_self] at hxy; rw [hy0] at hy_b; linarith
  ext j; fin_cases j <;> simpa [x]
/-- Unique Marshallian demand bundle of `sepNotWGSUtility` at `p = (4/5, 1)` and unit budget. -/
theorem demandSet_sepNotWGSUtility_p :
    demandSet sepNotWGSUtility (fun j : Fin 2 ↦ if j = 0 then 4 / 5 else 1) 1 =
      {fun j : Fin 2 ↦ if j = 0 then 2 / 5 else 17 / 25} := by
  simpa only [show (1 : ℝ) - (2 / 5) * (4 / 5) = 17 / 25 by norm_num] using
    demandSet_sepNotWGSUtility_aux (a := 4 / 5) (by norm_num) (by norm_num)
/-- Unique Marshallian demand bundle of `sepNotWGSUtility` at `p' = (9/10, 1)` and unit budget. -/
theorem demandSet_sepNotWGSUtility_p' :
    demandSet sepNotWGSUtility (fun j : Fin 2 ↦ if j = 0 then 9 / 10 else 1) 1 =
      {fun j : Fin 2 ↦ if j = 0 then 2 / 5 else 16 / 25} := by
  simpa only [show (1 : ℝ) - (2 / 5) * (9 / 10) = 16 / 25 by norm_num] using
    demandSet_sepNotWGSUtility_aux (a := 9 / 10) (by norm_num) (by norm_num)
/-- `sepNotWGSUtility` is `Σ`-Gale-substitutes yet violates weak gross substitutes: increasing the
price of good `0` from `4/5` to `9/10` while keeping `p 1 = 1` fixed strictly lowers the unique
demand for good `1` from `17/25` to `16/25`. -/
theorem sepNotWGSUtility_isSigmaGaleSubstitutes_and_not_wgs :
    IsUtilityFun sepNotWGSUtility ∧ IsSigmaGaleSubstitutes sepNotWGSUtility ∧
    (let p : Fin 2 → ℝ := fun j ↦ if j = 0 then 4 / 5 else 1
     let p' : Fin 2 → ℝ := fun j ↦ if j = 0 then 9 / 10 else 1
     let x : Fin 2 → ℝ := fun j ↦ if j = 0 then 2 / 5 else 17 / 25
     let x' : Fin 2 → ℝ := fun j ↦ if j = 0 then 2 / 5 else 16 / 25
     p ≤ p' ∧ p 1 = p' 1 ∧ demandSet sepNotWGSUtility p 1 = {x} ∧
       demandSet sepNotWGSUtility p' 1 = {x'} ∧ x' 1 < x 1) :=
  ⟨isUtilityFun_sepNotWGSUtility, isSigmaGaleSubstitutes_sepNotWGSUtility,
    fun j ↦ by dsimp only; split_ifs <;> norm_num, rfl,
    demandSet_sepNotWGSUtility_p, demandSet_sepNotWGSUtility_p', by norm_num⟩

end Papers.arxiv_2402_09994
