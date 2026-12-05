module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Lazag, "The 2D Toda lattice
   hierarchy for multiplicative statistics of Schur measures", arXiv:2403.18141 (v3),
   https://arxiv.org/abs/2403.18141. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18141.SchurMeasures
public import Papers.arxiv_2403_18141.VertexCommutation

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Vertex--Fermion Intertwiners and Analytic Positive Vertex Operator $\Gamma_+$

This module formalizes the dressed fermionic creation/annihilation intertwiners
`psiMinusDressCLM`, `psiStarMinusDressCLM`, `psiPlusDressCLM`, and `psiStarPlusDressCLM`, proves
exponential energy decay preservation and the Hilbert-space vertex--fermion commutations
`psiCLM_gammaMinusVec` and `psiStarCLM_gammaMinusVec`, constructs the analytic positive vertex
operator `gammaPlusVec` on `WedgeHilbert` with its semigroup law and commutation
$\Gamma_+(t)\Gamma_-(t') = Z_{t,t'} \Gamma_-(t')\Gamma_+(t)$, and proves the Fock--dressed
occupation-projector intertwiner identities `fockPairing_occProjFin_gammaMinusFock` and
`fockPairing_occProjFin_gammaMinusVac` (`arXiv:2403.18141v3`, Sections 4.2--4.3).

## Main declarations

* `Papers.«arxiv-2403.18141».psiMinusDressCLM`,
  `Papers.«arxiv-2403.18141».psiStarMinusDressCLM`,
  `Papers.«arxiv-2403.18141».psiPlusDressCLM`,
  `Papers.«arxiv-2403.18141».psiStarPlusDressCLM`: norm-convergent dressed fermion operators and
  exponential energy decay preservation.
* `Papers.«arxiv-2403.18141».gammaPlusHomog_mul_psiStarEnd`,
  `Papers.«arxiv-2403.18141».gammaPlusHomog_mul_psiEnd`,
  `Papers.«arxiv-2403.18141».psiCLM_gammaMinusVec`,
  `Papers.«arxiv-2403.18141».psiStarCLM_gammaMinusVec`: homogeneous and Hilbert-space commutation
  relations with $\Gamma_+$ and $\Gamma_-$.
* `Papers.«arxiv-2403.18141».gammaPlusVec`,
  `Papers.«arxiv-2403.18141».hasExpEnergyDecay_gammaPlusVec`,
  `Papers.«arxiv-2403.18141».fockPairing_gammaMinusVec_right`,
  `Papers.«arxiv-2403.18141».gammaPlusVec_gammaMinusVec`,
  `Papers.«arxiv-2403.18141».gammaPlusVec_add`,
  `Papers.«arxiv-2403.18141».gammaPlusVec_psiCLM`,
  `Papers.«arxiv-2403.18141».gammaPlusVec_psiStarCLM`: analytic $\Gamma_+(t)$ on `WedgeHilbert`,
  adjointness against $\Gamma_-(t)$, and $\Gamma_\pm$ vertex commutation.
* `Papers.«arxiv-2403.18141».fockPairing_occProjFin_gammaMinusFock`,
  `Papers.«arxiv-2403.18141».fockPairing_occProjFin_gammaMinusVac`: occupation-projector
  expectation transfer from bare fermionic correlators to dressed Wick correlators.

## Source correspondence

* Section 4.2 (`2D_Toda_mult._schur._main_1_.tex` lines 500--504): vertex commutation
  `eq:commutevertex` and dressed fermion intertwiners.
* Section 4.3 (`2D_Toda_mult._schur._main_1_.tex` lines 518--522): occupation-projector dressing
  identity underlying Proposition 4.1 (`prop:schurpsi`).
-/

public section

namespace Papers.arxiv_2403_18141

open Complex Filter Finset MeasureTheory Topology
open scoped ENNReal NNReal InnerProductSpace Matrix lp

/-! ### 0. Internal helpers for Maya states, energy, and pairings -/

private lemma eqMaya (S : LaurentSeries.MayaState) : ∃ c μ, S = mayaOfShiftedYoung c μ :=
  ⟨_, _, by rw [← mayaStateEquivIntProdYoung_symm_apply, Equiv.symm_apply_apply]⟩

private lemma eSymm (p : ℤ × YoungDiagram) :
    mayaStateEquivIntProdYoung.symm p = mayaOfShiftedYoung p.1 p.2 :=
  mayaStateEquivIntProdYoung_symm_apply p

private lemma meM (c : ℤ) (μ : YoungDiagram) :
    mayaEnergy (mayaOfShiftedYoung c μ) = μ.card + (c : ℝ) ^ 2 / 2 :=
  mayaEnergy_mayaOfShiftedYoung c μ

private lemma site_energy_eq (m : ℤ) : (halfIntToSite.symm m).toReal = -(m : ℝ) - 1 / 2 := by
  rw [HalfInt.toReal_def, halfIntToSite_symm_apply]
  push_cast
  ring

private lemma eraseSite_neg_holes {S : LaurentSeries.MayaState} {x : ℤ} (hx : S.occ x = true) :
    (S.eraseSite x).neg = (if x < 0 then S.neg.erase x else S.neg) ∧
      (S.eraseSite x).holes = (if x < 0 then S.holes else insert x S.holes) := by
  refine ⟨Finset.ext fun m ↦ ?_, Finset.ext fun m ↦ ?_⟩
  · by_cases hm : m < 0
    · have hm_occ : m ∈ (S.eraseSite x).neg ↔ (S.eraseSite x).occ m = true := by
        rw [(S.eraseSite x).occ_of_lt_zero hm, decide_eq_true_eq]
      have hm_s : m ∈ S.neg ↔ S.occ m = true := by
        rw [S.occ_of_lt_zero hm, decide_eq_true_eq]
      rw [hm_occ, S.occ_eraseSite]
      split_ifs with hmx hx0
      · subst hmx; simp [Finset.mem_erase]
      · subst hmx; exact iff_of_false (by decide) fun h ↦ hx0 (S.neg_lt _ h)
      · rw [Finset.mem_erase, hm_s]; exact ⟨fun h ↦ ⟨hmx, h⟩, fun h ↦ h.2⟩
      · exact hm_s.symm
    · have h2 : m ∉ (if x < 0 then S.neg.erase x else S.neg) := by
        split_ifs
        · exact fun h ↦ hm (S.neg_lt m (Finset.mem_erase.mp h).2)
        · exact fun h ↦ hm (S.neg_lt m h)
      simp [h2]
  · by_cases hm : 0 ≤ m
    · have hm_occ : m ∈ (S.eraseSite x).holes ↔ (S.eraseSite x).occ m = false := by
        rw [(S.eraseSite x).occ_of_nonneg hm, decide_eq_false_iff_not, not_not]
      have hm_s : m ∈ S.holes ↔ S.occ m = false := by
        rw [S.occ_of_nonneg hm, decide_eq_false_iff_not, not_not]
      rw [hm_occ, S.occ_eraseSite]
      split_ifs with hmx hx0
      · subst hmx; omega
      · subst hmx; simp [Finset.mem_insert]
      · exact hm_s.symm
      · rw [Finset.mem_insert, hm_s]; exact ⟨Or.inr, fun h ↦ h.elim (fun he ↦ absurd he hmx) id⟩
    · have h2 : m ∉ (if x < 0 then S.holes else insert x S.holes) := by
        split_ifs with hx0
        · exact fun h ↦ hm (S.holes_nonneg m h)
        · rw [Finset.mem_insert]; rintro (rfl | h); · exact hm (not_lt.mp hx0)
          exact hm (S.holes_nonneg m h)
      simp [h2]

private lemma mayaEnergy_eraseSite {S : LaurentSeries.MayaState} {x : ℤ} (hx : S.occ x = true) :
    mayaEnergy (S.eraseSite x) = mayaEnergy S - (halfIntToSite.symm x).toReal := by
  obtain ⟨hneg, hholes⟩ := eraseSite_neg_holes hx
  rw [mayaEnergy_def, mayaEnergy_def, hneg, hholes]
  simp_rw [site_energy_eq]
  by_cases hx0 : x < 0
  · have hxneg : x ∈ S.neg := by simpa [S.occ_of_lt_zero hx0] using hx
    simp only [hx0, ↓reduceIte, ← Finset.add_sum_erase S.neg _ hxneg]
    ring
  · have hx0' : 0 ≤ x := not_lt.mp hx0
    have hxh : x ∉ S.holes := by simpa [S.occ_of_nonneg hx0'] using hx
    simp only [hx0, ↓reduceIte, Finset.sum_insert hxh]
    ring

private lemma mayaEnergy_insertSite {S : LaurentSeries.MayaState} {x : ℤ} (hx : S.occ x = false) :
    mayaEnergy (S.insertSite x) = mayaEnergy S + (halfIntToSite.symm x).toReal := by
  have h := mayaEnergy_eraseSite (S := S.insertSite x) (x := x) (S.occ_insertSite_self x)
  rw [S.eraseSite_insertSite_of_occ_eq_false hx] at h
  linarith

private lemma fp_add_l (u₁ u₂ v : WedgeHilbert) :
    fockPairing (u₁ + u₂) v = fockPairing u₁ v + fockPairing u₂ v := by
  have h (w : WedgeHilbert) : Summable fun S ↦ w S * v S :=
    .of_norm (summable_norm_mul_of_wedgeHilbert w v)
  rw [fockPairing_def, fockPairing_def, fockPairing_def, ← (h u₁).tsum_add (h u₂)]
  exact tsum_congr fun _ ↦ add_mul _ _ _

private lemma fp_smul_l (a : ℂ) (u v : WedgeHilbert) :
    fockPairing (a • u) v = a * fockPairing u v := by
  rw [fockPairing_def, fockPairing_def, ← tsum_mul_left]
  exact tsum_congr fun _ ↦ by simp [mul_assoc]

private lemma fp_add_r (u v₁ v₂ : WedgeHilbert) :
    fockPairing u (v₁ + v₂) = fockPairing u v₁ + fockPairing u v₂ := by
  rw [fockPairing_comm, fp_add_l, fockPairing_comm v₁, fockPairing_comm v₂]

private lemma fp_smul_r (a : ℂ) (u v : WedgeHilbert) :
    fockPairing u (a • v) = a * fockPairing u v := by
  rw [fockPairing_comm, fp_smul_l, fockPairing_comm v]

private lemma fp_sum_r {ι : Type*} (s : Finset ι) (u : WedgeHilbert) (f : ι → WedgeHilbert) :
    fockPairing u (∑ i ∈ s, f i) = ∑ i ∈ s, fockPairing u (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fockPairing_def]
  | insert i s hi ih => rw [Finset.sum_insert hi, fp_add_r, ih, Finset.sum_insert hi]

private lemma fockPairing_psiStarCLM_left (k : HalfInt) (u v : WedgeHilbert) :
    fockPairing (psiStarCLM k u) v = fockPairing u (psiCLM k v) := by
  rw [fockPairing_comm, ← fockPairing_psiCLM_left, fockPairing_comm]

private lemma tsum_smul_eval {α : Type*} {c : α → ℂ} {v : α → WedgeHilbert}
    (hs : Summable fun a ↦ c a • v a) (S : LaurentSeries.MayaState) :
    (∑' a, c a • v a) S = ∑' a, c a * v a S := by
  simpa only [innerSL_apply_apply, inner_wedgeBasis_left, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul] using (hs.hasSum.mapL (innerSL ℂ (wedgeBasis S))).tsum_eq.symm

private lemma tsum_fst {α : Type*} [AddCommMonoid α] [TopologicalSpace α] (c : ℤ)
    (g : YoungDiagram → α) : (∑' p : ℤ × YoungDiagram, if c = p.1 then g p.2 else 0) =
      ∑' lam : YoungDiagram, g lam := by
  rw [← (Prod.mk_right_injective c).tsum_eq (f := fun p : ℤ × YoungDiagram ↦ if c = p.1 then
    g p.2 else 0) fun p hp ↦ ⟨p.2, Prod.ext (by simp_all) rfl⟩]
  exact tsum_congr fun _ ↦ ite_eq_left rfl

private lemma summ_fst (c : ℤ) (g : YoungDiagram → ℝ) :
    Summable (fun p : ℤ × YoungDiagram ↦ if c = p.1 then g p.2 else 0) ↔ Summable g := by
  rw [← (Prod.mk_right_injective c).summable_iff (f := fun p : ℤ × YoungDiagram ↦
    if c = p.1 then g p.2 else 0) fun p hp ↦ ite_eq_right fun h ↦ hp ⟨p.2, Prod.ext h rfl⟩]
  simp [Function.comp_def]

private noncomputable def fockPairingRightCLM (u : WedgeHilbert) : WedgeHilbert →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ fockPairing u v
      map_add' := fp_add_r u
      map_smul' := fun c v ↦ fp_smul_r c u v }
    ‖u‖ fun v ↦ norm_fockPairing_le u v

private lemma fockPairingRightCLM_apply (u v : WedgeHilbert) :
    fockPairingRightCLM u v = fockPairing u v := rfl

private lemma fockPairing_tsum_right {α : Type*} (u : WedgeHilbert) {v : α → WedgeHilbert}
    (hv : Summable v) : fockPairing u (∑' a, v a) = ∑' a, fockPairing u (v a) := by
  simpa only [fockPairingRightCLM_apply] using (hv.hasSum.mapL (fockPairingRightCLM u)).tsum_eq.symm

private lemma fockPairing_tsum_left {α : Type*} {u : α → WedgeHilbert} (hu : Summable u)
    (v : WedgeHilbert) : fockPairing (∑' a, u a) v = ∑' a, fockPairing (u a) v := by
  rw [fockPairing_comm, fockPairing_tsum_right v hu]
  exact tsum_congr fun _ ↦ fockPairing_comm _ _

private lemma clm_ext_wedgeBasis {T₁ T₂ : WedgeHilbert →L[ℂ] WedgeHilbert}
    (h : ∀ S : LaurentSeries.MayaState, T₁ (wedgeBasis S) = T₂ (wedgeBasis S)) : T₁ = T₂ :=
  ContinuousLinearMap.ext fun u ↦ ((wedgeHilbertBasis.hasSum_repr u).mapL T₁).unique
    (((wedgeHilbertBasis.hasSum_repr u).mapL T₂).congr_fun fun S ↦ by simp [h S])

private lemma halfInt_addInt_toReal (k : HalfInt) (n : ℤ) :
    (k.addInt n).toReal = k.toReal + (n : ℝ) := by
  rw [HalfInt.toReal_def, HalfInt.toReal_def, HalfInt.addInt_toInt]
  push_cast
  ring

open scoped Papers.arxiv_2403_18141

/-! ### 1. Dressed Fermionic Intertwiners and Vertex--Fermion Commutation -/

private lemma summable_norm_gammaCoeff {t : ParamSeq} {R : ℝ} (ht : HasAnalyticRadius t R) :
    Summable fun s : ℕ ↦ ‖gammaCoeff s t‖ := by
  obtain ⟨ρ, hρ1, hρR⟩ := exists_between ht.1
  obtain ⟨C, _, hbd⟩ := norm_gammaCoeff_le ht hρ1 hρR
  refine ((summable_geometric_of_lt_one (inv_nonneg.mpr (by linarith))
    (inv_lt_one_of_one_lt₀ hρ1)).mul_left C).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun s ↦ ?_
  simpa [zpow_neg, zpow_natCast, inv_pow] using hbd s

private lemma summable_norm_gammaCoeff_mul_pow {t : ParamSeq} {R ρ' : ℝ}
    (ht : HasAnalyticRadius t R) (hρ'0 : 0 ≤ ρ') (hρ'R : ρ' < R) :
    Summable fun s : ℕ ↦ ‖gammaCoeff s t‖ * ρ' ^ s := by
  obtain ⟨r, hr_lt, hrR⟩ := exists_between (max_lt ht.1 hρ'R)
  have h1r : 1 < r := lt_of_le_of_lt (le_max_left _ _) hr_lt
  have hρ'r : ρ' < r := lt_of_le_of_lt (le_max_right _ _) hr_lt
  obtain ⟨C, _, hbd⟩ := norm_gammaCoeff_le ht h1r hrR
  have hq0 : 0 ≤ ρ' / r := div_nonneg hρ'0 (by linarith)
  have hq1 : ρ' / r < 1 := (div_lt_one (by linarith)).mpr hρ'r
  refine ((summable_geometric_of_lt_one hq0 hq1).mul_left C).of_nonneg_of_le
    (fun _ ↦ by positivity) fun s ↦ ?_
  calc ‖gammaCoeff s t‖ * ρ' ^ s ≤ (C * r ^ (-(s : ℤ))) * ρ' ^ s :=
        mul_le_mul_of_nonneg_right (hbd s) (pow_nonneg hρ'0 _)
    _ = C * (ρ' / r) ^ s := by rw [zpow_neg, zpow_natCast, div_pow]; ring

private lemma summable_smul_clm_of_norm_le {α : Type*} {c : α → ℂ}
    {A : α → WedgeHilbert →L[ℂ] WedgeHilbert} (hc : Summable fun a ↦ ‖c a‖)
    (hA : ∀ a, ‖A a‖ ≤ 1) : Summable fun a ↦ c a • A a :=
  .of_norm (hc.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun a ↦ by
    rw [norm_smul]; exact mul_le_of_le_one_right (norm_nonneg _) (hA a))

/-- Operator-norm summability of the series defining `psiMinusDressCLM t' a`. -/
theorem summable_psiMinusDressTerm {t' : ParamSeq} {R : ℝ} (ht' : HasAnalyticRadius t' R)
    (a : HalfInt) : Summable fun s : ℕ ↦ gammaCoeff s (-t') • psiCLM (a.addInt s) :=
  summable_smul_clm_of_norm_le (summable_norm_gammaCoeff (hasAnalyticRadius_neg ht'))
    fun _ ↦ norm_psiCLM_le _

/-- Operator-norm summability of the series defining `psiStarMinusDressCLM t' b`. -/
theorem summable_psiStarMinusDressTerm {t' : ParamSeq} {R : ℝ} (ht' : HasAnalyticRadius t' R)
    (b : HalfInt) : Summable fun s : ℕ ↦ gammaCoeff s t' • psiStarCLM (b.addInt (-s)) :=
  summable_smul_clm_of_norm_le (summable_norm_gammaCoeff ht') fun _ ↦ norm_psiStarCLM_le _

/-- Operator-norm summability of the series defining `psiPlusDressCLM t a`. -/
theorem summable_psiPlusDressTerm {t : ParamSeq} {R : ℝ} (ht : HasAnalyticRadius t R)
    (a : HalfInt) : Summable fun s : ℕ ↦ gammaCoeff s t • psiCLM (a.addInt (-s)) :=
  summable_smul_clm_of_norm_le (summable_norm_gammaCoeff ht) fun _ ↦ norm_psiCLM_le _

/-- Operator-norm summability of the series defining `psiStarPlusDressCLM t b`. -/
theorem summable_psiStarPlusDressTerm {t : ParamSeq} {R : ℝ} (ht : HasAnalyticRadius t R)
    (b : HalfInt) : Summable fun s : ℕ ↦ gammaCoeff s (-t) • psiStarCLM (b.addInt s) :=
  summable_smul_clm_of_norm_le (summable_norm_gammaCoeff (hasAnalyticRadius_neg ht))
    fun _ ↦ norm_psiStarCLM_le _

/-- Dressed creation operator $\sum_{s \ge 0} \gamma_s(-t') \psi_{a + s}$ intertwining
$\psi_a \Gamma_-(t') = \Gamma_-(t') \Psi^-_a(t')$. -/
noncomputable def psiMinusDressCLM (t' : ParamSeq) (a : HalfInt) :
    WedgeHilbert →L[ℂ] WedgeHilbert :=
  ∑' s : ℕ, gammaCoeff s (-t') • psiCLM (a.addInt s)

/-- Definitional expansion of `psiMinusDressCLM`. -/
theorem psiMinusDressCLM_def (t' : ParamSeq) (a : HalfInt) :
    psiMinusDressCLM t' a = ∑' s : ℕ, gammaCoeff s (-t') • psiCLM (a.addInt s) := by rfl

/-- Dressed annihilation operator $\sum_{s \ge 0} \gamma_s(t') \psi_{b - s}^*$ intertwining
$\psi_b^* \Gamma_-(t') = \Gamma_-(t') \Psi^{-*}_b(t')$. -/
noncomputable def psiStarMinusDressCLM (t' : ParamSeq) (b : HalfInt) :
    WedgeHilbert →L[ℂ] WedgeHilbert :=
  ∑' s : ℕ, gammaCoeff s t' • psiStarCLM (b.addInt (-s))

/-- Definitional expansion of `psiStarMinusDressCLM`. -/
theorem psiStarMinusDressCLM_def (t' : ParamSeq) (b : HalfInt) :
    psiStarMinusDressCLM t' b = ∑' s : ℕ, gammaCoeff s t' • psiStarCLM (b.addInt (-s)) := by rfl

/-- Dressed creation operator $\sum_{s \ge 0} \gamma_s(t) \psi_{a - s}$ intertwining
$\Gamma_+(t) \psi_a = \Psi^+_a(t) \Gamma_+(t)$. -/
noncomputable def psiPlusDressCLM (t : ParamSeq) (a : HalfInt) :
    WedgeHilbert →L[ℂ] WedgeHilbert :=
  ∑' s : ℕ, gammaCoeff s t • psiCLM (a.addInt (-s))

/-- Definitional expansion of `psiPlusDressCLM`. -/
theorem psiPlusDressCLM_def (t : ParamSeq) (a : HalfInt) :
    psiPlusDressCLM t a = ∑' s : ℕ, gammaCoeff s t • psiCLM (a.addInt (-s)) := by rfl

/-- Dressed annihilation operator $\sum_{s \ge 0} \gamma_s(-t) \psi_{b + s}^*$ intertwining
$\Gamma_+(t) \psi_b^* = \Psi^{+*}_b(t) \Gamma_+(t)$. -/
noncomputable def psiStarPlusDressCLM (t : ParamSeq) (b : HalfInt) :
    WedgeHilbert →L[ℂ] WedgeHilbert :=
  ∑' s : ℕ, gammaCoeff s (-t) • psiStarCLM (b.addInt s)

/-- Definitional expansion of `psiStarPlusDressCLM`. -/
theorem psiStarPlusDressCLM_def (t : ParamSeq) (b : HalfInt) :
    psiStarPlusDressCLM t b = ∑' s : ℕ, gammaCoeff s (-t) • psiStarCLM (b.addInt s) := by rfl

private lemma fockPairing_tsum_clm_left {α : Type*} {T₁ T₂ : WedgeHilbert →L[ℂ] WedgeHilbert}
    {c : α → ℂ} {A₁ A₂ : α → WedgeHilbert →L[ℂ] WedgeHilbert}
    (h1 : HasSum (fun s ↦ c s • A₁ s) T₁) (h2 : HasSum (fun s ↦ c s • A₂ s) T₂)
    (hadj : ∀ s u v, fockPairing (A₁ s u) v = fockPairing u (A₂ s v))
    (u v : WedgeHilbert) : fockPairing (T₁ u) v = fockPairing u (T₂ v) := by
  have hs1 : HasSum (fun s ↦ c s * fockPairing (A₁ s u) v) (fockPairing (T₁ u) v) := by
    simpa [fockPairingRightCLM_apply, fockPairing_comm, smul_eq_mul] using
      (h1.mapL (ContinuousLinearMap.apply ℂ WedgeHilbert u)).mapL (fockPairingRightCLM v)
  have hs2 : HasSum (fun s ↦ c s * fockPairing u (A₂ s v)) (fockPairing u (T₂ v)) := by
    simpa [fockPairingRightCLM_apply, smul_eq_mul] using
      (h2.mapL (ContinuousLinearMap.apply ℂ WedgeHilbert v)).mapL (fockPairingRightCLM u)
  exact hs1.unique (hs2.congr_fun fun s ↦ by rw [hadj s u v])

private lemma fockPairing_psiPlusDressCLM_left {t : ParamSeq} {R : ℝ} (ht : HasAnalyticRadius t R)
    (a : HalfInt) (u v : WedgeHilbert) :
    fockPairing (psiPlusDressCLM t a u) v = fockPairing u (psiStarMinusDressCLM t a v) :=
  fockPairing_tsum_clm_left
    (A₁ := fun s : ℕ ↦ psiCLM (a.addInt (-(s : ℤ))))
    (A₂ := fun s : ℕ ↦ psiStarCLM (a.addInt (-(s : ℤ))))
    (psiPlusDressCLM_def t a ▸ (summable_psiPlusDressTerm ht a).hasSum)
    (psiStarMinusDressCLM_def t a ▸ (summable_psiStarMinusDressTerm ht a).hasSum)
    (fun (s : ℕ) ↦ fockPairing_psiCLM_left (a.addInt (-(s : ℤ)))) u v

private lemma fockPairing_psiStarPlusDressCLM_left {t : ParamSeq} {R : ℝ}
    (ht : HasAnalyticRadius t R) (b : HalfInt) (u v : WedgeHilbert) :
    fockPairing (psiStarPlusDressCLM t b u) v = fockPairing u (psiMinusDressCLM t b v) :=
  fockPairing_tsum_clm_left
    (A₁ := fun s : ℕ ↦ psiStarCLM (b.addInt (s : ℤ)))
    (A₂ := fun s : ℕ ↦ psiCLM (b.addInt (s : ℤ)))
    (psiStarPlusDressCLM_def t b ▸ (summable_psiStarPlusDressTerm ht b).hasSum)
    (psiMinusDressCLM_def t b ▸ (summable_psiMinusDressTerm ht b).hasSum)
    (fun (s : ℕ) ↦ fockPairing_psiStarCLM_left (b.addInt (s : ℤ))) u v

private abbrev pn (j : ℕ) : ℕ+ := ⟨j + 1, Nat.succ_pos j⟩

private lemma sum_range_diag {M : Type*} [AddCommMonoid M] (d : ℕ) (f : ℕ → ℕ → M) :
    (∑ j ∈ range (d + 1), ∑ s ∈ range (d - j + 1), f j s) =
      ∑ m ∈ range (d + 1), ∑ s ∈ range (m + 1), f (m - s) s := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij (fun p _ ↦ ⟨p.1 + p.2, p.2⟩) (fun ⟨j, s⟩ h ↦ by simp at h ⊢; omega)
    (fun ⟨j₁, s₁⟩ _ ⟨j₂, s₂⟩ _ h ↦ by
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      obtain ⟨h1, h2⟩ := h; subst h2
      exact Sigma.ext (by dsimp only; omega) HEq.rfl)
    (fun ⟨m, s⟩ h ↦ ⟨⟨m - s, s⟩, by simp at h ⊢; omega, by
      simp at h; exact Sigma.ext (Nat.sub_add_cancel (by omega)) (by simp)⟩)
    (fun ⟨j, s⟩ _ ↦ by dsimp; rw [Nat.add_sub_cancel])

private lemma sum_range_swap {M : Type*} [AddCommMonoid M] (d : ℕ) (f : ℕ → ℕ → M) :
    (∑ j ∈ range (d + 1), ∑ s ∈ range (d - j + 1), f j s) =
      ∑ s ∈ range (d + 1), ∑ j ∈ range (d - s + 1), f j s := by
  rw [sum_sigma', sum_sigma']
  exact sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) (fun ⟨j, s⟩ h ↦ by simp at h ⊢; omega)
    (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h; exact Sigma.ext h.2 (by simp [h.1]))
    (fun ⟨s, j⟩ h ↦ ⟨⟨j, s⟩, by simp at h ⊢; omega, rfl⟩) (fun _ _ ↦ rfl)

private lemma sum_range_tri_swap {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → ℕ → M) :
    (∑ k ∈ range (N + 1), ∑ s ∈ range (k + 1), f s (k - s)) =
      ∑ s ∈ range (N + 1), ∑ j ∈ range (N - s + 1), f s j := by
  rw [sum_sigma', sum_sigma']
  exact sum_bij (fun p _ ↦ ⟨p.2, p.1 - p.2⟩) (fun ⟨k, s⟩ h ↦ by simp at h ⊢; omega)
    (fun ⟨k₁, s₁⟩ h₁ ⟨k₂, s₂⟩ h₂ h ↦ by
      simp at h₁ h₂; simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      obtain ⟨h1, h2⟩ := h; subst h1
      exact Sigma.ext (by dsimp only; omega) HEq.rfl)
    (fun ⟨s, j⟩ h ↦ ⟨⟨j + s, s⟩, by simp at h ⊢; omega, by simp⟩) (fun _ _ ↦ rfl)

private lemma combine_homog_sums {E : Type*} [AddCommGroup E] [Module ℂ E] (d : ℕ)
    (c : ℕ → ℂ) (T : ℕ → E) :
    (∑ m ∈ range (d + 1), ((m + 1 : ℂ) * c (m + 1)) • T (m + 1)) +
      ∑ s ∈ range (d + 1), (((d + 1 - s : ℕ) : ℂ) * c s) • T s =
    ((d : ℂ) + 1) • ∑ m ∈ range (d + 2), c m • T m := by
  rw [sum_range_succ (fun m ↦ ((m + 1 : ℂ) * c (m + 1)) • T (m + 1)),
    sum_range_succ' (fun s ↦ (((d + 1 - s : ℕ) : ℂ) * c s) • T s), smul_sum,
    sum_range_succ' (fun m ↦ ((d : ℂ) + 1) • (c m • T m)),
    sum_range_succ (fun m ↦ ((d : ℂ) + 1) • (c (m + 1) • T (m + 1)))]
  simp only [Nat.sub_zero, Nat.cast_add, Nat.cast_one, smul_smul]
  have hmid : (∑ m ∈ range d, ((m + 1 : ℂ) * c (m + 1)) • T (m + 1)) +
      ∑ s ∈ range d, (((d + 1 - (s + 1) : ℕ) : ℂ) * c (s + 1)) • T (s + 1) =
      ∑ m ∈ range d, ((d + 1 : ℂ) * c (m + 1)) • T (m + 1) := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun m hm ↦ ?_
    have := mem_range.mp hm
    rw [show d + 1 - (m + 1) = d - m by omega, ← add_smul, Nat.cast_sub (by omega)]
    congr 1; ring
  rw [← hmid]; abel

private lemma gammaPlusHomog_mul_shiftOp (t c : ParamSeq)
    (P : ℕ → Module.End ℂ (LaurentSeries.FermionFock ℂ))
    (hlie : ∀ j s : ℕ, ((j + 1 : ℂ) * t (pn j)) • ⁅alphaEnd (j + 1 : ℤ), P s⁆ =
      ((j + 1 : ℂ) * c (pn j)) • P (j + s + 1)) (d : ℕ) :
    gammaPlusHomog t d * P 0 = ∑ s ∈ range (d + 1),
      gammaCoeff s c • (P s * gammaPlusHomog t (d - s)) := by
  let gp := gammaPlusHomog t
  induction d using Nat.strong_induction_on with | _ d ih => ?_
  rcases d with _ | d; · simp
  rw [gammaPlusHomog_succ, smul_mul_assoc, sum_mul]
  let f1 (j s : ℕ) := ((j + 1 : ℂ) * c (pn j) * gammaCoeff s c) • (P (j + s + 1) * gp (d - j - s))
  let f2 (j s : ℕ) := ((j + 1 : ℂ) * t (pn j) * gammaCoeff s c) •
    (P s * (alphaEnd (j + 1 : ℤ) * gp (d - j - s)))
  have hterm j (hj : j ∈ range (d + 1)) :
      ((j + 1 : ℂ) * t (pn j)) • (alphaEnd (j + 1 : ℤ) * gp (d - j)) * P 0 =
        ∑ s ∈ range (d - j + 1), (f1 j s + f2 j s) := by
    have := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [smul_mul_assoc, mul_assoc, ih (d - j) (by omega), mul_sum, smul_sum]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [mul_smul_comm, smul_smul, show alphaEnd (j + 1 : ℤ) * (P s * gp (d - j - s)) =
      ⁅alphaEnd (j + 1 : ℤ), P s⁆ * gp (d - j - s) + P s * (alphaEnd (j + 1 : ℤ) * gp (d - j - s))
      by simp only [Ring.lie_def, sub_mul, mul_assoc, sub_add_cancel], smul_add]
    refine congrArg₂ (· + ·) ?_ rfl
    rw [mul_comm _ (gammaCoeff s c), ← smul_smul, ← smul_mul_assoc, hlie j s, smul_mul_assoc,
      smul_smul, mul_comm (gammaCoeff s c)]
  have h1 : (∑ m ∈ range (d + 1), ∑ s ∈ range (m + 1), f1 (m - s) s) =
      ∑ m ∈ range (d + 1), ((m + 1 : ℂ) * gammaCoeff (m + 1) c) •
        (P (m + 1) * gp (d + 1 - (m + 1))) := by
    refine sum_congr rfl fun m hm ↦ ?_
    have hm_le := Nat.lt_succ_iff.mp (mem_range.mp hm)
    dsimp only [f1]
    rw [sum_congr rfl fun s hs ↦ by
      have := Nat.lt_succ_iff.mp (mem_range.mp hs)
      rw [show (m - s) + s + 1 = m + 1 by omega, show d - (m - s) - s = d + 1 - (m + 1) by omega],
      ← sum_smul]; congr 1
    rw [← sum_range_reflect (fun x ↦ (((m - x : ℕ) : ℂ) + 1) * c (pn (m - x)) * gammaCoeff x c)
      (m + 1), gammaCoeff_succ]
    push_cast; rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_add_one_ne_zero m), one_mul]
    exact sum_congr rfl fun j hj ↦ by
      simp only [Nat.sub_sub_self (Nat.lt_succ_iff.mp (mem_range.mp hj)), pn]
  have h2 : (∑ s ∈ range (d + 1), ∑ j ∈ range (d - s + 1), f2 j s) =
      ∑ s ∈ range (d + 1), (((d + 1 - s : ℕ) : ℂ) * gammaCoeff s c) •
        (P s * gp (d + 1 - s)) := by
    refine sum_congr rfl fun s hs ↦ ?_
    have hs_le := Nat.lt_succ_iff.mp (mem_range.mp hs)
    have hsub j : f2 j s = (gammaCoeff s c • P s) *
        (((j + 1 : ℂ) * t (pn j)) • (alphaEnd (j + 1 : ℤ) * gp ((d - s) - j))) := by
      dsimp only [f2]; rw [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm (gammaCoeff s c),
        Nat.sub_right_comm]
    rw [sum_congr rfl fun j _ ↦ hsub j, ← mul_sum]
    have hgp := congrArg ((((d - s : ℕ) : ℂ) + 1) • ·) (gammaPlusHomog_succ t (d - s))
    rw [smul_smul, mul_inv_cancel₀ (Nat.cast_add_one_ne_zero _), one_smul] at hgp
    rw [← hgp, mul_smul_comm, smul_mul_assoc, smul_smul]
    congr 1 <;> rw [show d + 1 - s = d - s + 1 by omega]; push_cast; ring
  rw [sum_congr rfl hterm]; simp_rw [sum_add_distrib]
  rw [sum_range_diag, sum_range_swap, h1, h2,
    combine_homog_sums d (fun m ↦ gammaCoeff m c) (fun m ↦ P m * gp (d + 1 - m)),
    smul_smul, inv_mul_cancel₀ (Nat.cast_add_one_ne_zero d), one_smul]

/-- Homogeneous commutation between $\Gamma_+^{(d)}(t')$ and $\psi_a^*$:
$\Gamma_+^{(d)}(t') \psi_a^* = \sum_{s=0}^d \gamma_s(-t') \psi_{a + s}^* \Gamma_+^{(d - s)}(t')$.
-/
theorem gammaPlusHomog_mul_psiStarEnd (t' : ParamSeq) (d : ℕ) (a : HalfInt) :
    gammaPlusHomog t' d * psiStarEnd a = ∑ s ∈ range (d + 1),
      gammaCoeff s (-t') • (psiStarEnd (a.addInt s) * gammaPlusHomog t' (d - s)) := by
  simpa [HalfInt.addInt_zero] using gammaPlusHomog_mul_shiftOp t' (-t')
    (fun s ↦ psiStarEnd (a.addInt s)) (fun j s ↦ by
      rw [lie_alphaEnd_psiStarEnd, HalfInt.addInt_add, smul_neg, ← neg_smul,
        show (s : ℤ) + (j + 1 : ℤ) = ((j + s + 1 : ℕ) : ℤ) by push_cast; ring]
      congr 1; change -((j + 1 : ℂ) * t' (pn j)) = (j + 1 : ℂ) * (-t' (pn j)); ring) d

/-- Homogeneous commutation between $\Gamma_+^{(d)}(t)$ and $\psi_b$:
$\Gamma_+^{(d)}(t) \psi_b = \sum_{s=0}^d \gamma_s(t) \psi_{b - s} \Gamma_+^{(d - s)}(t)$. -/
theorem gammaPlusHomog_mul_psiEnd (t : ParamSeq) (d : ℕ) (b : HalfInt) :
    gammaPlusHomog t d * psiEnd b = ∑ s ∈ range (d + 1),
      gammaCoeff s t • (psiEnd (b.addInt (-s)) * gammaPlusHomog t (d - s)) := by
  simpa [HalfInt.addInt_zero] using gammaPlusHomog_mul_shiftOp t t
    (fun s ↦ psiEnd (b.addInt (-s))) (fun j s ↦ by
      rw [lie_alphaEnd_psiEnd, HalfInt.addInt_add,
        show -(s : ℤ) + -(j + 1 : ℤ) = -((j + s + 1 : ℕ) : ℤ) by push_cast; ring]) d

private lemma mem_support_linearMap_loc {f : Module.End ℂ (LaurentSeries.FermionFock ℂ)}
    {x : LaurentSeries.FermionFock ℂ} {S' : LaurentSeries.MayaState}
    (hS' : S' ∈ (f x).support) : ∃ T ∈ x.support, S' ∈ (f (Finsupp.single T 1)).support := by
  classical
  have hx : x = ∑ T ∈ x.support, x T • Finsupp.single T 1 := by
    conv_lhs => rw [← Finsupp.sum_single x, Finsupp.sum]
    exact sum_congr rfl fun T _ ↦ by simp [Finsupp.smul_single]
  rw [hx, map_sum, Finsupp.mem_support_iff, Finsupp.coe_finsetSum, Finset.sum_apply] at hS'
  obtain ⟨T, hT, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS'
  rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_ne_zero_iff] at hne
  exact ⟨T, hT, Finsupp.mem_support_iff.mpr hne.2⟩

private lemma mayaEnergy_psiStarEnd_le {k : HalfInt} {S S' : LaurentSeries.MayaState}
    (hS' : S' ∈ (psiStarEnd k (Finsupp.single S 1)).support) :
    mayaEnergy S' = mayaEnergy S - k.toReal := by
  rw [psiStarEnd_single] at hS'
  by_cases hocc : mayaMem S k = true
  · rw [ite_eq_left hocc, Finsupp.mem_support_iff, Finsupp.coe_smul, Pi.smul_apply,
      Finsupp.single_apply, smul_eq_mul] at hS'
    have hS'_eq : S' = S.eraseSite (halfIntToSite k) :=
      by_contra fun hne ↦ hS' (by rw [ite_eq_right fun h ↦ hne h.symm, mul_zero])
    rw [mayaMem_def] at hocc
    rw [hS'_eq, mayaEnergy_eraseSite hocc, halfIntToSite.symm_apply_apply]
  · rw [ite_eq_right hocc, Finsupp.support_zero] at hS'; simp at hS'

private lemma mayaEnergy_psiEnd_le {k : HalfInt} {S S' : LaurentSeries.MayaState}
    (hS' : S' ∈ (psiEnd k (Finsupp.single S 1)).support) :
    mayaEnergy S' = mayaEnergy S + k.toReal := by
  rw [psiEnd_single] at hS'
  by_cases hocc : mayaMem S k = false
  · rw [ite_eq_left hocc, Finsupp.mem_support_iff, Finsupp.coe_smul, Pi.smul_apply,
      Finsupp.single_apply, smul_eq_mul] at hS'
    have hS'_eq : S' = S.insertSite (halfIntToSite k) :=
      by_contra fun hne ↦ hS' (by rw [ite_eq_right fun h ↦ hne h.symm, mul_zero])
    rw [mayaMem_def] at hocc
    rw [hS'_eq, mayaEnergy_insertSite hocc, halfIntToSite.symm_apply_apply]
  · rw [ite_eq_right hocc, Finsupp.support_zero] at hS'; simp at hS'

private lemma gammaPlusEnd_shiftOp_fermBasis (t c : ParamSeq)
    (P : ℕ → Module.End ℂ (LaurentSeries.FermionFock ℂ))
    (hmul : ∀ d, gammaPlusHomog t d * P 0 =
      ∑ s ∈ range (d + 1), gammaCoeff s c • (P s * gammaPlusHomog t (d - s)))
    (S : LaurentSeries.MayaState) (N : ℕ) (hN1 : ⌊mayaEnergy S⌋₊ ≤ N)
    (hN_psi : ∀ T ∈ (P 0 (Finsupp.single S 1)).support, ⌊mayaEnergy T⌋₊ ≤ N)
    (hvan : ∀ s k, N < k + s → P s (gammaPlusHomog t k (Finsupp.single S 1)) = 0) :
    gammaPlusEnd t (P 0 (LaurentSeries.fermBasis ℂ S)) =
      ∑ s ∈ range (N + 1), gammaCoeff s c • P s (gammaPlusEnd t (LaurentSeries.fermBasis ℂ S)) ∧
    ∀ s > N, P s (gammaPlusEnd t (LaurentSeries.fermBasis ℂ S)) = 0 := by
  have hgp : gammaPlusEnd t (Finsupp.single S 1) =
      ∑ k ∈ range (N + 1), gammaPlusHomog t k (Finsupp.single S 1) :=
    gammaPlusEnd_eq_sum_range t (Finsupp.single S 1) fun T hT ↦
      (mem_singleton.mp (Finsupp.support_single_subset hT)) ▸ hN1
  refine ⟨?_, fun s hs ↦ ?_⟩
  · rw [LaurentSeries.fermBasis_def, gammaPlusEnd_eq_sum_range t _ hN_psi]
    simp_rw [← mul_apply_eq_comp (gammaPlusHomog t _), hmul, LinearMap.sum_apply,
      LinearMap.smul_apply, mul_apply_eq_comp]
    rw [sum_range_tri_swap N fun s k ↦
      gammaCoeff s c • P s (gammaPlusHomog t k (Finsupp.single S 1))]
    refine sum_congr rfl fun s hs ↦ ?_; have := Nat.lt_succ_iff.mp (mem_range.mp hs)
    rw [← smul_sum, hgp, map_sum]; congr 1
    exact sum_subset (range_mono (by omega)) fun k hk hnk ↦
      hvan s k (by have := mem_range.mp hk; have := mem_range.not.mp hnk; omega)
  · rw [LaurentSeries.fermBasis_def, hgp, map_sum]
    exact sum_eq_zero fun k _ ↦ hvan s k (by omega)

private lemma gammaPlusEnd_shiftOp_energy (t c : ParamSeq) (σ : ℝ)
    (P : ℕ → Module.End ℂ (LaurentSeries.FermionFock ℂ))
    (hmul : ∀ d, gammaPlusHomog t d * P 0 =
      ∑ s ∈ range (d + 1), gammaCoeff s c • (P s * gammaPlusHomog t (d - s)))
    (hE : ∀ s U T, T ∈ (P s (Finsupp.single U 1)).support →
      mayaEnergy T = mayaEnergy U + σ - (s : ℝ))
    (S : LaurentSeries.MayaState) : ∃ N : ℕ,
    gammaPlusEnd t (P 0 (LaurentSeries.fermBasis ℂ S)) =
      ∑ s ∈ range (N + 1), gammaCoeff s c • P s (gammaPlusEnd t (LaurentSeries.fermBasis ℂ S)) ∧
    ∀ s > N, P s (gammaPlusEnd t (LaurentSeries.fermBasis ℂ S)) = 0 := by
  let N := max ⌊mayaEnergy S⌋₊ ⌊mayaEnergy S + σ⌋₊
  have hN2 : mayaEnergy S + σ < (N + 1 : ℝ) :=
    (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast Nat.succ_le_succ (le_max_right _ _))
  refine ⟨N, gammaPlusEnd_shiftOp_fermBasis t c P hmul S N (le_max_left _ _)
    (fun T hT ↦ Nat.lt_succ_iff.mp ((Nat.floor_lt' (Nat.succ_ne_zero N)).mpr (by
      have h2 := hE 0 S T hT; rw [Nat.cast_zero, sub_zero] at h2; push_cast; linarith)))
    fun s k hks ↦ by
      by_contra hne; obtain ⟨T, hT⟩ := Finsupp.support_nonempty_iff.mpr hne
      obtain ⟨U, hU, hUT⟩ := mem_support_linearMap_loc hT
      have h1 := mayaEnergy_of_mem_support_gammaPlusHomog t k hU
      have h2 := hE s U T hUT
      linarith [mayaEnergy_nonneg T, hN2.trans_le (by exact_mod_cast hks : (N + 1 : ℝ) ≤ k + s)]⟩

private lemma gammaPlusEnd_psiStarEnd_fermBasis (t' : ParamSeq) (a : HalfInt)
    (S : LaurentSeries.MayaState) : ∃ N : ℕ,
    gammaPlusEnd t' (psiStarEnd a (LaurentSeries.fermBasis ℂ S)) =
      ∑ s ∈ range (N + 1), gammaCoeff s (-t') •
        psiStarEnd (a.addInt s) (gammaPlusEnd t' (LaurentSeries.fermBasis ℂ S)) ∧
    ∀ s > N, psiStarEnd (a.addInt s) (gammaPlusEnd t' (LaurentSeries.fermBasis ℂ S)) = 0 := by
  simpa [HalfInt.addInt_zero] using gammaPlusEnd_shiftOp_energy t' (-t') (-a.toReal)
    (fun s ↦ psiStarEnd (a.addInt s))
    (fun d ↦ by simpa [HalfInt.addInt_zero] using gammaPlusHomog_mul_psiStarEnd t' d a)
    (fun s U T hT ↦ by
      have h := mayaEnergy_psiStarEnd_le hT
      rw [halfInt_addInt_toReal, Int.cast_natCast] at h; linarith) S

private lemma gammaPlusEnd_psiEnd_fermBasis (t : ParamSeq) (b : HalfInt)
    (S : LaurentSeries.MayaState) : ∃ N : ℕ,
    gammaPlusEnd t (psiEnd b (LaurentSeries.fermBasis ℂ S)) =
      ∑ s ∈ range (N + 1), gammaCoeff s t •
        psiEnd (b.addInt (-s)) (gammaPlusEnd t (LaurentSeries.fermBasis ℂ S)) ∧
    ∀ s > N, psiEnd (b.addInt (-s)) (gammaPlusEnd t (LaurentSeries.fermBasis ℂ S)) = 0 := by
  simpa [HalfInt.addInt_zero] using gammaPlusEnd_shiftOp_energy t t b.toReal
    (fun s ↦ psiEnd (b.addInt (-s)))
    (fun d ↦ by simpa [HalfInt.addInt_zero] using gammaPlusHomog_mul_psiEnd t d b)
    (fun s U T hT ↦ by
      have h := mayaEnergy_psiEnd_le hT
      rw [halfInt_addInt_toReal, Int.cast_neg, Int.cast_natCast] at h; linarith) S

private lemma sum_shiftStep_rpow_le {u : WedgeHilbert} {ρ : ℝ} (hu : HasExpEnergyDecay u ρ)
    (T : WedgeHilbert →L[ℂ] WedgeHilbert) (p : LaurentSeries.MayaState → Prop) [DecidablePred p]
    (g g_inv : LaurentSeries.MayaState → LaurentSeries.MayaState) (e : ℝ)
    (hinv : ∀ S', p S' → g_inv (g S') = S')
    (hnorm : ∀ S', ‖T u S'‖ = if p S' then ‖u (g S')‖ else 0)
    (hen : ∀ S', p S' → mayaEnergy S' = mayaEnergy (g S') + e)
    (s : Finset LaurentSeries.MayaState) :
    (∑ S' ∈ s, ‖T u S'‖ * ρ ^ mayaEnergy S') ≤
      ρ ^ e * ∑' T' : LaurentSeries.MayaState, ‖u T'‖ * ρ ^ mayaEnergy T' := by
  obtain ⟨hρ1, hus⟩ := (hasExpEnergyDecay_iff _ _).mp hu; have hρ0 : 0 < ρ := by linarith
  have heq : (∑ S' ∈ s, ‖T u S'‖ * ρ ^ mayaEnergy S') =
      ∑ S' ∈ s.filter p, ρ ^ e * (‖u (g S')‖ * ρ ^ mayaEnergy (g S')) := by
    rw [← sum_filter_add_sum_filter_not s p, add_comm, sum_eq_zero (fun S' hS' ↦ by
      rw [hnorm, ite_eq_right (mem_filter.mp hS').2, zero_mul]), zero_add]
    refine sum_congr rfl fun S' hS' ↦ ?_; have hp := (mem_filter.mp hS').2
    rw [hnorm, ite_eq_left hp, hen S' hp, add_comm (mayaEnergy _), Real.rpow_add hρ0]; ring
  have hinj : Set.InjOn g (s.filter p) := fun a ha b hb hab ↦ by
    have h1 := congrArg g_inv hab
    rwa [hinv a (mem_filter.mp ha).2, hinv b (mem_filter.mp hb).2] at h1
  rw [heq, ← mul_sum, ← sum_image (f := fun T' ↦ ‖u T'‖ * ρ ^ mayaEnergy T') hinj]
  exact mul_le_mul_of_nonneg_left (hus.sum_le_tsum _ fun _ _ ↦ by positivity)
    (Real.rpow_nonneg hρ0.le _)

private lemma sum_psiCLM_rpow_le {u : WedgeHilbert} {ρ : ℝ} (hu : HasExpEnergyDecay u ρ)
    (k : HalfInt) (s : Finset LaurentSeries.MayaState) :
    (∑ S' ∈ s, ‖psiCLM k u S'‖ * ρ ^ mayaEnergy S') ≤
      ρ ^ k.toReal * ∑' T : LaurentSeries.MayaState, ‖u T‖ * ρ ^ mayaEnergy T :=
  sum_shiftStep_rpow_le hu (psiCLM k) (fun S' ↦ S'.occ (halfIntToSite k) = true)
    (·.eraseSite (halfIntToSite k)) (·.insertSite (halfIntToSite k)) k.toReal
    (fun _ ↦ LaurentSeries.MayaState.insertSite_eraseSite_of_occ _)
    (fun S' ↦ by rw [psiCLM_apply_eval, mayaMem_def]; split_ifs <;> simp)
    (fun S' h ↦ by rw [mayaEnergy_eraseSite h, halfIntToSite.symm_apply_apply]; ring) s

private lemma sum_psiStarCLM_rpow_le {u : WedgeHilbert} {ρ : ℝ} (hu : HasExpEnergyDecay u ρ)
    (k : HalfInt) (s : Finset LaurentSeries.MayaState) :
    (∑ S' ∈ s, ‖psiStarCLM k u S'‖ * ρ ^ mayaEnergy S') ≤
      ρ ^ (-k.toReal) * ∑' T : LaurentSeries.MayaState, ‖u T‖ * ρ ^ mayaEnergy T :=
  sum_shiftStep_rpow_le hu (psiStarCLM k) (fun S' ↦ S'.occ (halfIntToSite k) = false)
    (·.insertSite (halfIntToSite k)) (·.eraseSite (halfIntToSite k)) (-k.toReal)
    (fun _ ↦ LaurentSeries.MayaState.eraseSite_insertSite_of_occ_eq_false _)
    (fun S' ↦ by rw [psiStarCLM_apply_eval, mayaMem_def]; split_ifs <;> simp)
    (fun S' h ↦ by rw [mayaEnergy_insertSite h, halfIntToSite.symm_apply_apply]; ring) s

/-- Exponential energy decay preservation for `psiCLM k`. -/
theorem hasExpEnergyDecay_psiCLM {u : WedgeHilbert} {ρ : ℝ} (hu : HasExpEnergyDecay u ρ)
    (k : HalfInt) : HasExpEnergyDecay (psiCLM k u) ρ :=
  have hρ1 := ((hasExpEnergyDecay_iff _ _).mp hu).1
  (hasExpEnergyDecay_iff _ _).mpr ⟨hρ1, summable_of_sum_le
    (fun _ ↦ mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (by linarith) _))
    (sum_psiCLM_rpow_le hu k)⟩

/-- Exponential energy decay preservation for `psiStarCLM k`. -/
theorem hasExpEnergyDecay_psiStarCLM {u : WedgeHilbert} {ρ : ℝ} (hu : HasExpEnergyDecay u ρ)
    (k : HalfInt) : HasExpEnergyDecay (psiStarCLM k u) ρ :=
  have hρ1 := ((hasExpEnergyDecay_iff _ _).mp hu).1
  (hasExpEnergyDecay_iff _ _).mpr ⟨hρ1, summable_of_sum_le
    (fun _ ↦ mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (by linarith) _))
    (sum_psiStarCLM_rpow_le hu k)⟩

private lemma hasExpEnergyDecay_tsum_ferm {α : Type*} {T : WedgeHilbert →L[ℂ] WedgeHilbert}
    {c : α → ℂ} {A : α → WedgeHilbert →L[ℂ] WedgeHilbert} {u : WedgeHilbert} {ρ ρ' : ℝ}
    (hu : HasExpEnergyDecay u ρ) (hρ'1 : 1 < ρ') (hρ'le : ρ' ≤ ρ)
    (hT : HasSum (fun a ↦ c a • A a) T) (hc : Summable fun a ↦ ‖c a‖) (hA : ∀ a, ‖A a‖ ≤ 1)
    {e : α → ℝ} (hF : ∀ (u' : WedgeHilbert), HasExpEnergyDecay u' ρ' → ∀ a F,
      (∑ S' ∈ F, ‖A a u' S'‖ * ρ' ^ mayaEnergy S') ≤
        ρ' ^ e a * ∑' T : LaurentSeries.MayaState, ‖u' T‖ * ρ' ^ mayaEnergy T)
    (M : ℝ) {b : α → ℝ} (hb : ∀ a, ρ' ^ e a ≤ M * b a)
    (hcb : Summable fun a ↦ ‖c a‖ * b a) : HasExpEnergyDecay (T u) ρ' := by
  have hρ'0 : 0 < ρ' := by linarith
  let U := ∑' T : LaurentSeries.MayaState, ‖u T‖ * ρ' ^ mayaEnergy T
  have hU : 0 ≤ U := tsum_nonneg fun _ ↦ by positivity
  have hcb' : Summable fun a ↦ ‖c a‖ * (ρ' ^ e a * U) :=
    (hcb.mul_right (M * U)).of_nonneg_of_le (fun _ ↦ by positivity) fun a ↦
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hb a) hU) (norm_nonneg _)).trans_eq
        (by ring)
  have hu' := hasExpEnergyDecay_mono hu hρ'1 hρ'le
  have hAu (a : α) (S' : LaurentSeries.MayaState) : ‖A a u S'‖ ≤ ‖u‖ :=
    (lp.norm_apply_le_norm (by norm_num) _ _).trans
      ((A a).le_opNorm u |>.trans (mul_le_of_le_one_left (norm_nonneg u) (hA a)))
  refine (hasExpEnergyDecay_iff _ _).mpr ⟨hρ'1,
    summable_of_sum_le (fun _ ↦ by positivity) (c := ∑' a, ‖c a‖ * (ρ' ^ e a * U)) fun F ↦ ?_⟩
  have hS'_le (S' : LaurentSeries.MayaState) : ‖T u S'‖ ≤ ∑' a, ‖c a‖ * ‖A a u S'‖ := by
    have hhs := (hT.mapL (ContinuousLinearMap.apply ℂ WedgeHilbert u)).mapL
      (innerSL ℂ (wedgeBasis S'))
    simp only [ContinuousLinearMap.apply_apply, innerSL_apply_apply, inner_wedgeBasis_left,
      smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hhs
    rw [← hhs.tsum_eq]
    refine (norm_tsum_le_tsum_norm ((hc.mul_right ‖u‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun a ↦ ?_)).trans_eq (tsum_congr fun _ ↦ norm_mul _ _)
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hAu a S') (norm_nonneg _)
  have hcol : ∀ S' ∈ F, Summable fun a ↦ ‖c a‖ * (‖A a u S'‖ * ρ' ^ mayaEnergy S') :=
    fun S' _ ↦ (hc.mul_right (‖u‖ * ρ' ^ mayaEnergy S')).of_nonneg_of_le (fun _ ↦ by positivity)
      fun a ↦ mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hAu a S') (by positivity))
        (norm_nonneg _)
  calc ∑ S' ∈ F, ‖T u S'‖ * ρ' ^ mayaEnergy S'
      ≤ ∑ S' ∈ F, (∑' a, ‖c a‖ * ‖A a u S'‖) * ρ' ^ mayaEnergy S' :=
        sum_le_sum fun S' _ ↦ mul_le_mul_of_nonneg_right (hS'_le S') (by positivity)
    _ = ∑ S' ∈ F, ∑' a, ‖c a‖ * (‖A a u S'‖ * ρ' ^ mayaEnergy S') :=
        sum_congr rfl fun S' _ ↦ by rw [← tsum_mul_right]; exact tsum_congr fun _ ↦ by ring
    _ = ∑' a, ∑ S' ∈ F, ‖c a‖ * (‖A a u S'‖ * ρ' ^ mayaEnergy S') :=
        (Summable.tsum_finsetSum hcol).symm
    _ ≤ ∑' a, ‖c a‖ * (ρ' ^ e a * U) := (summable_sum hcol).tsum_le_tsum
        (fun a ↦ by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hF u hu' a F) (norm_nonneg _))
        hcb'

/-- Exponential energy decay preservation for `psiMinusDressCLM t' a` at `1 < ρ' < min ρ R`. -/
theorem hasExpEnergyDecay_psiMinusDressCLM {t' : ParamSeq} {R ρ ρ' : ℝ}
    (ht' : HasAnalyticRadius t' R) {u : WedgeHilbert} (hu : HasExpEnergyDecay u ρ)
    (hρ'1 : 1 < ρ') (hρ'lt : ρ' < min ρ R) (a : HalfInt) :
    HasExpEnergyDecay (psiMinusDressCLM t' a u) ρ' :=
  hasExpEnergyDecay_tsum_ferm hu hρ'1 (lt_of_lt_of_le hρ'lt (min_le_left _ _)).le
    (psiMinusDressCLM_def t' a ▸ (summable_psiMinusDressTerm ht' a).hasSum)
    (summable_norm_gammaCoeff (hasAnalyticRadius_neg ht')) (fun _ ↦ norm_psiCLM_le _)
    (fun _ hu' s F ↦ sum_psiCLM_rpow_le hu' (a.addInt s) F) (ρ' ^ a.toReal) (fun s ↦ by
      rw [halfInt_addInt_toReal, Int.cast_natCast, Real.rpow_add (by linarith), Real.rpow_natCast])
    (summable_norm_gammaCoeff_mul_pow (hasAnalyticRadius_neg ht') (by linarith)
      (lt_of_lt_of_le hρ'lt (min_le_right _ _)))

/-- Exponential energy decay preservation for `psiStarMinusDressCLM t' b` at `1 < ρ' < min ρ R`.
-/
theorem hasExpEnergyDecay_psiStarMinusDressCLM {t' : ParamSeq} {R ρ ρ' : ℝ}
    (ht' : HasAnalyticRadius t' R) {u : WedgeHilbert} (hu : HasExpEnergyDecay u ρ)
    (hρ'1 : 1 < ρ') (hρ'lt : ρ' < min ρ R) (b : HalfInt) :
    HasExpEnergyDecay (psiStarMinusDressCLM t' b u) ρ' :=
  hasExpEnergyDecay_tsum_ferm hu hρ'1 (lt_of_lt_of_le hρ'lt (min_le_left _ _)).le
    (psiStarMinusDressCLM_def t' b ▸ (summable_psiStarMinusDressTerm ht' b).hasSum)
    (summable_norm_gammaCoeff ht') (fun _ ↦ norm_psiStarCLM_le _)
    (fun _ hu' s F ↦ sum_psiStarCLM_rpow_le hu' (b.addInt (-s)) F) (ρ' ^ (-b.toReal)) (fun s ↦ by
      rw [halfInt_addInt_toReal, show -(b.toReal + ((-(s : ℕ) : ℤ) : ℝ)) = -b.toReal + (s : ℝ) by
        push_cast; ring, Real.rpow_add (by linarith), Real.rpow_natCast])
    (summable_norm_gammaCoeff_mul_pow ht' (by linarith) (lt_of_lt_of_le hρ'lt (min_le_right _ _)))

private lemma ferm_gammaMinusVec_aux {t' : ParamSeq} {R ρ ρ' : ℝ} (ht' : HasAnalyticRadius t' R)
    {u : WedgeHilbert} (hu : HasExpEnergyDecay u ρ) (L L_adj : WedgeHilbert →L[ℂ] WedgeHilbert)
    (E_adj : Module.End ℂ (LaurentSeries.FermionFock ℂ)) (c : ℕ → ℂ)
    (P : ℕ → WedgeHilbert →L[ℂ] WedgeHilbert)
    (Q : ℕ → Module.End ℂ (LaurentSeries.FermionFock ℂ)) (T : WedgeHilbert →L[ℂ] WedgeHilbert)
    (hT_dec : HasExpEnergyDecay (T u) ρ')
    (hadjL : ∀ x y, fockPairing (L x) y = fockPairing x (L_adj y))
    (hadjP : ∀ s x y, fockPairing (P s x) (fockToHilbert y) = fockPairing x (fockToHilbert (Q s y)))
    (hE : ∀ S, L_adj (wedgeBasis S) = fockToHilbert (E_adj (LaurentSeries.fermBasis ℂ S)))
    (hT : HasSum (fun s : ℕ ↦ c s • P s) T)
    (hgp : ∀ S, ∃ N : ℕ, gammaPlusEnd t' (E_adj (LaurentSeries.fermBasis ℂ S)) =
      ∑ s ∈ range (N + 1), c s • Q s (gammaPlusEnd t' (LaurentSeries.fermBasis ℂ S)) ∧
      ∀ s > N, Q s (gammaPlusEnd t' (LaurentSeries.fermBasis ℂ S)) = 0) :
    L (gammaMinusVec t' u) = gammaMinusVec t' (T u) := by
  ext S; obtain ⟨N, heq, hvan⟩ := hgp S
  rw [← fockPairing_wedgeBasis_left S, ← fockPairing_wedgeBasis_left S,
    fockPairing_comm (wedgeBasis S), fockPairing_comm (wedgeBasis S), hadjL, hE S,
    fockPairing_gammaMinusVec_gammaPlusEnd ht' hu, heq, map_sum, fp_sum_r,
    ← fockToHilbert_fermBasis S, fockPairing_gammaMinusVec_gammaPlusEnd ht' hT_dec]
  have hhs := (hT.mapL (ContinuousLinearMap.apply ℂ WedgeHilbert u)).mapL
    (fockPairingRightCLM (fockToHilbert (gammaPlusEnd t' (LaurentSeries.fermBasis ℂ S))))
  simp only [ContinuousLinearMap.apply_apply, fockPairingRightCLM_apply, smul_apply,
    fp_smul_r] at hhs
  rw [fockPairing_comm (T u), ← hhs.tsum_eq, tsum_eq_sum (s := range (N + 1)) ?_]
  · exact sum_congr rfl fun s _ ↦ by
      rw [map_smul, fp_smul_r, fockPairing_comm (fockToHilbert _), hadjP]
  · intro s hs; rw [fockPairing_comm, hadjP, hvan s (by have := mem_range.not.mp hs; omega),
      map_zero, fockPairing_comm, show fockPairing 0 u = 0 by simp [fockPairing_def], mul_zero]

/-- Hilbert-space commutation $\psi_a \Gamma_-(t') u = \Gamma_-(t') \Psi^-_a(t') u$. -/
theorem psiCLM_gammaMinusVec {t' : ParamSeq} {R ρ : ℝ} (ht' : HasAnalyticRadius t' R)
    {u : WedgeHilbert} (hu : HasExpEnergyDecay u ρ) (a : HalfInt) :
    psiCLM a (gammaMinusVec t' u) = gammaMinusVec t' (psiMinusDressCLM t' a u) := by
  obtain ⟨ρ', hρ'1, hρ'lt⟩ := exists_between (lt_min ((hasExpEnergyDecay_iff _ _).mp hu).1 ht'.1)
  exact ferm_gammaMinusVec_aux ht' hu (psiCLM a) (psiStarCLM a) (psiStarEnd a)
    (fun s ↦ gammaCoeff s (-t')) (fun s ↦ psiCLM (a.addInt s))
    (fun s ↦ psiStarEnd (a.addInt s)) (psiMinusDressCLM t' a)
    (hasExpEnergyDecay_psiMinusDressCLM ht' hu hρ'1 hρ'lt a) (fockPairing_psiCLM_left a)
    (fun s x y ↦ by rw [fockPairing_psiCLM_left, fockToHilbert_psiStarEnd])
    (fun S ↦ by rw [← fockToHilbert_fermBasis, fockToHilbert_psiStarEnd])
    (psiMinusDressCLM_def t' a ▸ (summable_psiMinusDressTerm ht' a).hasSum)
    (gammaPlusEnd_psiStarEnd_fermBasis t' a)

/-- Hilbert-space commutation $\psi_b^* \Gamma_-(t') u = \Gamma_-(t') \Psi^{-*}_b(t') u$. -/
theorem psiStarCLM_gammaMinusVec {t' : ParamSeq} {R ρ : ℝ} (ht' : HasAnalyticRadius t' R)
    {u : WedgeHilbert} (hu : HasExpEnergyDecay u ρ) (b : HalfInt) :
    psiStarCLM b (gammaMinusVec t' u) = gammaMinusVec t' (psiStarMinusDressCLM t' b u) := by
  obtain ⟨ρ', hρ'1, hρ'lt⟩ := exists_between (lt_min ((hasExpEnergyDecay_iff _ _).mp hu).1 ht'.1)
  exact ferm_gammaMinusVec_aux ht' hu (psiStarCLM b) (psiCLM b) (psiEnd b)
    (fun s ↦ gammaCoeff s t') (fun s ↦ psiStarCLM (b.addInt (-s)))
    (fun s ↦ psiEnd (b.addInt (-s))) (psiStarMinusDressCLM t' b)
    (hasExpEnergyDecay_psiStarMinusDressCLM ht' hu hρ'1 hρ'lt b) (fockPairing_psiStarCLM_left b)
    (fun s x y ↦ by rw [fockPairing_psiStarCLM_left, fockToHilbert_psiEnd])
    (fun S ↦ by rw [← fockToHilbert_fermBasis, fockToHilbert_psiEnd])
    (psiStarMinusDressCLM_def t' b ▸ (summable_psiStarMinusDressTerm ht' b).hasSum)
    (gammaPlusEnd_psiEnd_fermBasis t' b)

private lemma hasAnalyticRadius_scaleParam_inv_of_gt_one {t : ParamSeq} {R ρ : ℝ}
    (ht : HasAnalyticRadius t R) (hρ1 : 1 < ρ) :
    HasAnalyticRadius (scaleParam (ρ⁻¹ : ℂ) t) R := by
  rw [hasAnalyticRadius_def] at ht ⊢; have hR0 : 0 ≤ R := by linarith [ht.1]
  refine ⟨ht.1, ht.2.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_⟩
  rw [scaleParam_apply, norm_mul, norm_pow, norm_inv, Complex.norm_of_nonneg (by linarith)]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ (inv_nonneg.mpr (by linarith)) ((inv_le_one₀ (by linarith)).mpr hρ1.le)))
    (pow_nonneg hR0 _)

private lemma exists_diagSkewSum_bound {u R : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    {s : ParamSeq} (hs : HasAnalyticRadius s R) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ μ : YoungDiagram, diagSkewSum u s μ ≤ D := by
  have hnn : ∀ μ, 0 ≤ diagSkewSum u s μ := fun μ ↦ by
    rw [diagSkewSum_def]; exact sum_nonneg fun _ _ ↦ by positivity
  exact ⟨∑' μ, diagSkewSum u s μ, tsum_nonneg hnn,
    fun μ ↦ (summable_diagSkewSum hu0 hu1 hs).le_tsum μ fun ν _ ↦ hnn ν⟩

private lemma norm_skewSchurSpec_eq_pow_mul_scale {κ μ : YoungDiagram} {t : ParamSeq} {ρ : ℝ}
    (hρ0 : 0 < ρ) :
    ‖skewSchurSpec κ μ t‖ = ρ ^ (μ.card - κ.card) *
      ‖skewSchurSpec κ μ (scaleParam (ρ⁻¹ : ℂ) t)‖ := by
  rw [skewSchurSpec_scaleParam, norm_mul, norm_pow, norm_inv, Complex.norm_of_nonneg hρ0.le,
    inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hρ0.ne'), one_mul]

private lemma exists_sum_subdiagrams_norm_skewSchurSpec_mul_pow_le {t : ParamSeq} {R ρ ρ' : ℝ}
    (ht : HasAnalyticRadius t R) (hρ1 : 1 < ρ) (hρ'1 : 1 ≤ ρ') (hρ'lt : ρ' < ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ μ : YoungDiagram,
      (∑ κ ∈ μ.subdiagrams, ‖skewSchurSpec κ μ t‖ * ρ' ^ κ.card) ≤ C * ρ ^ μ.card := by
  have hρ0 : 0 < ρ := by linarith
  let q := ρ' / ρ; have hq0 : 0 < q := div_pos (by linarith) hρ0
  have hq1 : q < 1 := (div_lt_one hρ0).mpr hρ'lt
  let ts := scaleParam (ρ⁻¹ : ℂ) t
  obtain ⟨D, _, hD⟩ := exists_diagSkewSum_bound hq0.le hq1
    (hasAnalyticRadius_scaleParam_inv_of_gt_one ht hρ1)
  have hgeom := summable_pow_card_youngDiagram hq0.le hq1
  let C := (D + ∑' lam : YoungDiagram, q ^ lam.card) / 2
  refine ⟨C, by have : 0 ≤ ∑' l : YoungDiagram, q ^ l.card :=
      tsum_nonneg fun _ ↦ pow_nonneg hq0.le _; dsimp [C]; linarith, fun μ ↦ ?_⟩
  have hterm κ (hκ : κ ∈ μ.subdiagrams) : 2 * (‖skewSchurSpec κ μ t‖ * ρ' ^ κ.card) ≤
      ρ ^ μ.card * (q ^ κ.card * ‖skewSchurSpec κ μ ts‖ ^ 2 + q ^ κ.card) := by
    have hκμ : κ.card ≤ μ.card := card_le_card (YoungDiagram.mem_subdiagrams.mp hκ)
    have hpow : ρ ^ (μ.card - κ.card) * ρ' ^ κ.card = ρ ^ μ.card * q ^ κ.card := by
      dsimp [q]; rw [div_pow]; field_simp [pow_ne_zero _ hρ0.ne']
      rw [← pow_add, Nat.sub_add_cancel hκμ]
    have h2 := two_mul_le_add_sq ((Real.sqrt q) ^ κ.card * ‖skewSchurSpec κ μ ts‖)
      ((Real.sqrt q) ^ κ.card)
    rw [mul_pow, ← pow_mul, mul_comm κ.card 2, pow_mul, Real.sq_sqrt hq0.le] at h2
    have hqle : 2 * (q ^ κ.card * ‖skewSchurSpec κ μ ts‖) ≤
        q ^ κ.card * ‖skewSchurSpec κ μ ts‖ ^ 2 + q ^ κ.card :=
      (le_of_eq (by rw [mul_assoc 2, mul_right_comm, ← mul_pow, Real.mul_self_sqrt hq0.le])).trans
        h2
    calc 2 * (‖skewSchurSpec κ μ t‖ * ρ' ^ κ.card) =
          ρ ^ μ.card * (2 * (q ^ κ.card * ‖skewSchurSpec κ μ ts‖)) := by
          rw [norm_skewSchurSpec_eq_pow_mul_scale hρ0, show scaleParam (ρ⁻¹ : ℂ) t = ts from rfl]
          linear_combination (2 * ‖skewSchurSpec κ μ ts‖) * hpow
      _ ≤ _ := mul_le_mul_of_nonneg_left hqle (pow_nonneg hρ0.le _)
  have hsum_le : (∑ κ ∈ μ.subdiagrams, q ^ κ.card) ≤ ∑' l : YoungDiagram, q ^ l.card :=
    hgeom.sum_le_tsum _ fun _ _ ↦ pow_nonneg hq0.le _
  have h2le : 2 * ∑ κ ∈ μ.subdiagrams, ‖skewSchurSpec κ μ t‖ * ρ' ^ κ.card ≤
      ρ ^ μ.card * (2 * C) :=
    calc _ = ∑ κ ∈ μ.subdiagrams, 2 * (‖skewSchurSpec κ μ t‖ * ρ' ^ κ.card) := mul_sum ..
      _ ≤ ∑ κ ∈ μ.subdiagrams, ρ ^ μ.card * (q ^ κ.card * ‖skewSchurSpec κ μ ts‖ ^ 2 +
            q ^ κ.card) := sum_le_sum hterm
      _ = ρ ^ μ.card * (diagSkewSum q ts μ + ∑ κ ∈ μ.subdiagrams, q ^ κ.card) := by
          rw [← mul_sum, sum_add_distrib, diagSkewSum_def]
      _ ≤ ρ ^ μ.card * (2 * C) :=
          mul_le_mul_of_nonneg_left (by dsimp [C]; linarith [hD μ]) (pow_nonneg hρ0.le _)
  linarith

/-- Analytic positive vertex operator $\Gamma_+(t) u = \sum_S u(S) \Gamma_+(t) v_S$ on
`WedgeHilbert` (convergent under `HasAnalyticRadius t R` and `HasExpEnergyDecay u ρ`). -/
noncomputable def gammaPlusVec (t : ParamSeq) (u : WedgeHilbert) : WedgeHilbert :=
  ∑' S : LaurentSeries.MayaState,
    u S • fockToHilbert (gammaPlusEnd t (LaurentSeries.fermBasis ℂ S))

/-- Definitional expansion of `gammaPlusVec`. -/
theorem gammaPlusVec_def (t : ParamSeq) (u : WedgeHilbert) :
    gammaPlusVec t u = ∑' S : LaurentSeries.MayaState,
      u S • fockToHilbert (gammaPlusEnd t (LaurentSeries.fermBasis ℂ S)) := by rfl

/-- Absolute norm summability of the series defining `gammaPlusVec t u`. -/
theorem summable_norm_smul_gammaPlusEnd {t : ParamSeq} {R ρ : ℝ} (ht : HasAnalyticRadius t R)
    {u : WedgeHilbert} (hu : HasExpEnergyDecay u ρ) :
    Summable fun S : LaurentSeries.MayaState ↦
      ‖u S • fockToHilbert (gammaPlusEnd t (LaurentSeries.fermBasis ℂ S))‖ := by
  obtain ⟨hρ1, hus⟩ := (hasExpEnergyDecay_iff _ _).mp hu; have hρ0 : 0 < ρ := by linarith
  let q := (ρ⁻¹) ^ 2; let ts := scaleParam (ρ⁻¹ : ℂ) t
  obtain ⟨D, hD0, hD⟩ := exists_diagSkewSum_bound (sq_nonneg _)
    (pow_lt_one₀ (inv_nonneg.mpr hρ0.le) (inv_lt_one_of_one_lt₀ hρ1) two_ne_zero)
    (hasAnalyticRadius_scaleParam_inv_of_gt_one ht hρ1)
  refine (hus.mul_left (Real.sqrt D)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun S ↦ ?_
  obtain ⟨c, μ, rfl⟩ := eqMaya S; rw [norm_smul]
  let v := fockToHilbert (gammaPlusEnd t (LaurentSeries.fermBasis ℂ (mayaOfShiftedYoung c μ)))
  have hv_eval S' : v S' = ∑ κ ∈ μ.subdiagrams,
      skewSchurSpec κ μ t * if mayaOfShiftedYoung c κ = S' then 1 else 0 := by
    dsimp [v]; rw [fockToHilbert_apply_eval, gammaPlusEnd_mayaOfShiftedYoung,
      Finsupp.coe_finsetSum, Finset.sum_apply]
    exact sum_congr rfl fun κ _ ↦ by
      rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, LaurentSeries.fermBasis_def,
        Finsupp.single_apply]
  have hnorm_sq : ‖v‖ ^ 2 = ∑ κ ∈ μ.subdiagrams, ‖skewSchurSpec κ μ t‖ ^ 2 := by
    have h2 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) v
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h2
    rw [h2, tsum_eq_sum (s := μ.subdiagrams.image (mayaOfShiftedYoung c)) (fun S' hS' ↦ by
      rw [hv_eval, sum_eq_zero (fun κ hκ ↦ by
        split_ifs with he <;> [exact absurd (he ▸ mem_image_of_mem _ hκ) hS'; exact mul_zero _]),
        norm_zero, zero_pow two_ne_zero]),
      sum_image fun _ _ _ _ h ↦ (mayaOfShiftedYoung_inj.mp h).2]
    refine sum_congr rfl fun κ hκ ↦ ?_
    rw [hv_eval, sum_eq_single κ (fun κ' _ hne ↦ by
      split_ifs with he <;> [exact absurd (mayaOfShiftedYoung_inj.mp he).2 hne; exact mul_zero _])
      (fun hnot ↦ absurd hκ hnot), ite_eq_left rfl, mul_one]
  have hnorm_le : ‖v‖ ≤ Real.sqrt D * ρ ^ μ.card := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg D)
      (pow_nonneg hρ0.le _)), hnorm_sq]; refine Real.sqrt_le_sqrt ?_
    have hdiag_eq : (∑ κ ∈ μ.subdiagrams, ‖skewSchurSpec κ μ t‖ ^ 2) =
        diagSkewSum q ts μ * ρ ^ (2 * μ.card) := by
      rw [diagSkewSum_def, sum_mul]; refine sum_congr rfl fun κ hκ ↦ ?_
      have hκμ : κ.card ≤ μ.card := card_le_card (YoungDiagram.mem_subdiagrams.mp hκ)
      rw [norm_skewSchurSpec_eq_pow_mul_scale hρ0, show scaleParam (ρ⁻¹ : ℂ) t = ts from rfl,
        mul_pow, show q ^ κ.card = (ρ ^ (2 * κ.card))⁻¹ by
          dsimp [q]; rw [← pow_mul, inv_pow, mul_comm 2],
        ← pow_mul, mul_comm _ 2, show 2 * (μ.card - κ.card) = 2 * μ.card - 2 * κ.card by omega]
      have hpa : ρ ^ (2 * μ.card - 2 * κ.card) * ρ ^ (2 * κ.card) = ρ ^ (2 * μ.card) := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      field_simp [pow_ne_zero _ hρ0.ne']; rw [mul_right_comm _ (‖_‖ ^ 2), hpa, mul_comm]
    rw [hdiag_eq, mul_pow, Real.sq_sqrt hD0, ← pow_mul, mul_comm μ.card 2, mul_comm D]
    exact (mul_le_mul_of_nonneg_right (hD μ) (pow_nonneg hρ0.le _)).trans_eq (mul_comm _ _)
  have hpow_le : ρ ^ μ.card ≤ ρ ^ mayaEnergy (mayaOfShiftedYoung c μ) := by
    rw [meM, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hρ1.le (by linarith [sq_nonneg (c : ℝ)])
  exact (mul_le_mul_of_nonneg_left (hnorm_le.trans (mul_le_mul_of_nonneg_left hpow_le
    (Real.sqrt_nonneg D))) (norm_nonneg _)).trans_eq (by ring)

/-- Basis evaluation of `gammaPlusVec`. -/
@[simp, grind =]
theorem gammaPlusVec_wedgeBasis (t : ParamSeq) (S : LaurentSeries.MayaState) :
    gammaPlusVec t (wedgeBasis S) =
      fockToHilbert (gammaPlusEnd t (LaurentSeries.fermBasis ℂ S)) := by
  rw [gammaPlusVec_def, tsum_eq_single S]; · simp
  · intro T hne; simp [wedgeBasis_apply, hne]

/-- Compatibility of `gammaPlusVec` with the finite-particle Fock operator `gammaPlusEnd`. -/
theorem gammaPlusVec_fockToHilbert (t : ParamSeq) (x : LaurentSeries.FermionFock ℂ) :
    gammaPlusVec t (fockToHilbert x) = fockToHilbert (gammaPlusEnd t x) := by
  rw [gammaPlusVec_def, tsum_eq_sum (s := x.support)]
  · conv_rhs => rw [← Finsupp.sum_single x, Finsupp.sum]
    rw [map_sum, map_sum]; refine sum_congr rfl fun S _ ↦ ?_
    rw [fockToHilbert_apply_eval, LaurentSeries.fermBasis_def,
      show Finsupp.single S (x S) = x S • Finsupp.single S 1 by simp [Finsupp.smul_single],
      map_smul, map_smul]
  · intro S hS; rw [fockToHilbert_apply_eval, Finsupp.notMem_support_iff.mp hS, zero_smul]

/-- Zero-parameter identity `gammaPlusVec 0 u = u`. -/
@[simp, grind =]
theorem gammaPlusVec_zero (u : WedgeHilbert) : gammaPlusVec 0 u = u := by
  rw [gammaPlusVec_def]; simp_rw [gammaPlusEnd_zero, one_apply_eq_self, fockToHilbert_fermBasis]
  exact ((wedgeHilbertBasis.hasSum_repr u).congr_fun fun S ↦ by
    simp [HilbertBasis.repr_apply_apply, inner_wedgeBasis_left]).tsum_eq

/-- Coordinate evaluation `(gammaPlusVec t u) S = fockPairing u (gammaMinusBasis t S)`. -/
theorem gammaPlusVec_apply_eval {t : ParamSeq} {R ρ : ℝ} (ht : HasAnalyticRadius t R)
    {u : WedgeHilbert} (hu : HasExpEnergyDecay u ρ) (S : LaurentSeries.MayaState) :
    gammaPlusVec t u S = fockPairing u (gammaMinusBasis t S) := by
  rw [gammaPlusVec_def, tsum_smul_eval (.of_norm (summable_norm_smul_gammaPlusEnd ht hu)),
    fockPairing_def]
  refine tsum_congr fun T ↦ congrArg (u T * ·) ?_
  rw [← fockPairing_wedgeBasis_right _ S, fockPairing_comm,
    ← fockPairing_gammaMinusVec_gammaPlusEnd ht
      (hasExpEnergyDecay_wedgeBasis (by norm_num : (1 : ℝ) < 2) S),
    gammaMinusVec_wedgeBasis, fockToHilbert_fermBasis, fockPairing_wedgeBasis_right]

/-- Exponential energy decay preservation for `gammaPlusVec t u` at `1 < ρ' < ρ`. -/
theorem hasExpEnergyDecay_gammaPlusVec {t : ParamSeq} {R ρ ρ' : ℝ} (ht : HasAnalyticRadius t R)
    {u : WedgeHilbert} (hu : HasExpEnergyDecay u ρ) (hρ'1 : 1 < ρ') (hρ'lt : ρ' < ρ) :
    HasExpEnergyDecay (gammaPlusVec t u) ρ' := by
  obtain ⟨hρ1, hu2⟩ := (hasExpEnergyDecay_iff _ _).mp hu
  refine (hasExpEnergyDecay_iff _ _).mpr ⟨hρ'1, mayaStateEquivIntProdYoung.symm.summable_iff.mp ?_⟩
  obtain ⟨C, _, hC⟩ := exists_sum_subdiagrams_norm_skewSchurSpec_mul_pow_le ht hρ1 hρ'1.le hρ'lt
  let M := mayaOfShiftedYoung
  let F : (ℤ × YoungDiagram) × YoungDiagram → ℝ := fun ⟨⟨c, μ⟩, κ⟩ ↦
    if κ ∈ μ.subdiagrams then ‖u (M c μ)‖ * ‖skewSchurSpec κ μ t‖ * ρ' ^ mayaEnergy (M c κ)
    else 0
  have hF0 q : 0 ≤ F q := by dsimp [F]; split_ifs <;> positivity
  have hu_p : Summable fun p : ℤ × YoungDiagram ↦ ‖u (M p.1 p.2)‖ * ρ ^ mayaEnergy (M p.1 p.2) :=
    (mayaStateEquivIntProdYoung.symm.summable_iff.mpr hu2).congr fun _ ↦ by simp [M]
  have hF_col : Summable fun p : ℤ × YoungDiagram ↦ ∑' κ : YoungDiagram, F (p, κ) := by
    refine (hu_p.mul_left C).of_nonneg_of_le (fun p ↦ tsum_nonneg fun κ ↦ hF0 (p, κ))
      fun ⟨c, μ⟩ ↦ ?_
    rw [tsum_eq_sum (s := μ.subdiagrams) fun κ hκ ↦ ite_eq_right hκ]
    have hsum_eq : (∑ κ ∈ μ.subdiagrams, F ((c, μ), κ)) = (‖u (M c μ)‖ * ρ' ^ ((c : ℝ) ^ 2 / 2)) *
        ∑ κ ∈ μ.subdiagrams, ‖skewSchurSpec κ μ t‖ * ρ' ^ κ.card := by
      rw [mul_sum]; refine sum_congr rfl fun κ hκ ↦ ?_
      dsimp [F]
      rw [ite_eq_left hκ, meM, add_comm, Real.rpow_add (by linarith), Real.rpow_natCast]; ring
    rw [hsum_eq]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) hρ'lt.le
        (by positivity)) (norm_nonneg _)) (hC μ) (sum_nonneg fun _ _ ↦ by positivity)
      (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (by linarith) _))).trans_eq ?_
    rw [meM, add_comm, Real.rpow_add (by linarith), Real.rpow_natCast]; ring
  let sw : (ℤ × YoungDiagram) × YoungDiagram ≃ (ℤ × YoungDiagram) × YoungDiagram :=
    ⟨fun ⟨⟨c, κ⟩, μ⟩ ↦ ⟨⟨c, μ⟩, κ⟩, fun ⟨⟨c, μ⟩, κ⟩ ↦ ⟨⟨c, κ⟩, μ⟩,
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩
  have hFs := (summable_prod_of_nonneg fun q ↦ hF0 (sw q)).mp (sw.summable_iff.mpr
    ((summable_prod_of_nonneg hF0).mpr ⟨fun p ↦ summable_of_ne_finset_zero (s := p.2.subdiagrams)
      fun κ hκ ↦ ite_eq_right hκ, hF_col⟩))
  refine hFs.2.of_nonneg_of_le (fun ⟨c, κ⟩ ↦ mul_nonneg (norm_nonneg _)
    (Real.rpow_nonneg (by linarith) _)) fun ⟨c, κ⟩ ↦ ?_
  simp only [Function.comp_apply, eSymm]
  rw [gammaPlusVec_apply_eval ht hu, fockPairing_def, ← mayaStateEquivIntProdYoung.symm.tsum_eq]
  simp_rw [eSymm]
  have hgm μ : F (sw ((c, κ), μ)) =
      ‖u (M c μ) * gammaMinusBasis t (M c κ) (M c μ)‖ * ρ' ^ mayaEnergy (M c κ) := by
    dsimp [F, sw]; rw [gammaMinusBasis_mayaOfShiftedYoung_eval ht, ite_eq_left rfl, norm_mul]
    by_cases hκμ : κ ∈ μ.subdiagrams; · rw [ite_eq_left hκμ]
    · rw [ite_eq_right hκμ, skewSchurSpec_eq_zero_of_not_le
        (fun h ↦ hκμ (YoungDiagram.mem_subdiagrams.mpr h)), norm_zero, mul_zero, zero_mul]
  have hsum_mu : Summable fun μ : YoungDiagram ↦ ‖u (M c μ) * gammaMinusBasis t (M c κ) (M c μ)‖ :=
    ((hFs.1 (c, κ)).div_const (ρ' ^ mayaEnergy (M c κ))).congr fun μ ↦ by
      rw [hgm, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos (by linarith) _).ne']
  have hpair_eq : (∑' p : ℤ × YoungDiagram,
      u (M p.1 p.2) * gammaMinusBasis t (M c κ) (M p.1 p.2)) =
      ∑' μ : YoungDiagram, u (M c μ) * gammaMinusBasis t (M c κ) (M c μ) := by
    rw [← tsum_fst c fun μ ↦ u (M c μ) * gammaMinusBasis t (M c κ) (M c μ)]
    exact tsum_congr fun p ↦ by
      change _ = if c = p.1 then u (M c p.2) * gammaMinusBasis t (M c κ) (M c p.2) else 0
      by_cases hcp : c = p.1
      · subst hcp; rw [ite_eq_left rfl]
      · rw [ite_eq_right hcp, gammaMinusBasis_mayaOfShiftedYoung_eval ht, ite_eq_right hcp,
          mul_zero]
  change ‖∑' p : ℤ × YoungDiagram, u (M p.1 p.2) * gammaMinusBasis t (M c κ) (M p.1 p.2)‖ *
    ρ' ^ mayaEnergy (M c κ) ≤ _
  rw [hpair_eq]
  refine (mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm hsum_mu)
    (Real.rpow_nonneg (by linarith) _)).trans_eq ?_
  rw [← tsum_mul_right]; exact tsum_congr fun μ ↦ (hgm μ).symm

/-- Adjointness of `gammaPlusVec` and `gammaMinusVec` under `fockPairing`. -/
theorem fockPairing_gammaMinusVec_right {t : ParamSeq} {R ρ₁ ρ₂ : ℝ} (ht : HasAnalyticRadius t R)
    {u v : WedgeHilbert} (hu : HasExpEnergyDecay u ρ₁) (hv : HasExpEnergyDecay v ρ₂) :
    fockPairing u (gammaMinusVec t v) = fockPairing (gammaPlusVec t u) v := by
  have hs := (.of_norm (summable_norm_smul_gammaMinusBasis ht hv) :
    Summable fun S ↦ v S • gammaMinusBasis t S)
  rw [gammaMinusVec_def, fockPairing_tsum_right u hs, fockPairing_def]
  exact tsum_congr fun S ↦ by rw [fp_smul_r, gammaPlusVec_apply_eval ht hu S, mul_comm]

/-- Vertex commutation $\Gamma_+(t) \Gamma_-(t') w = Z_{t,t'} \Gamma_-(t') \Gamma_+(t) w$. -/
theorem gammaPlusVec_gammaMinusVec {t t' : ParamSeq} {R₁ R₂ ρ : ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂)
    {w : WedgeHilbert} (hw : HasExpEnergyDecay w ρ) :
    gammaPlusVec t (gammaMinusVec t' w) = zPartFn t t' • gammaMinusVec t' (gammaPlusVec t w) := by
  have hρ1 := ((hasExpEnergyDecay_iff _ _).mp hw).1
  obtain ⟨r, hr1, hrlt⟩ := exists_between (lt_min ((Real.lt_sqrt (by norm_num)).mpr
    (by simpa using hρ1)) ht'.1)
  have hgm_dec := hasExpEnergyDecay_gammaMinusVec ht' hw hr1 hrlt
  obtain ⟨ρ', hρ'1, hρ'lt⟩ := exists_between hρ1
  have hgp_dec := hasExpEnergyDecay_gammaPlusVec ht hw hρ'1 hρ'lt
  ext S
  rw [gammaPlusVec_apply_eval ht hgm_dec S, gammaMinusVec_def t' w,
    fockPairing_tsum_left (.of_norm (summable_norm_smul_gammaMinusBasis ht' hw)),
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ← fockPairing_wedgeBasis_right _ S,
    ← fockToHilbert_fermBasis S, fockPairing_gammaMinusVec_gammaPlusEnd ht' hgp_dec,
    gammaPlusVec_def, fockPairing_tsum_left (.of_norm (summable_norm_smul_gammaPlusEnd ht hw)),
    ← tsum_mul_left]
  refine tsum_congr fun T ↦ ?_
  rw [fp_smul_l, fp_smul_l, fockPairing_comm (gammaMinusBasis t' T),
    ← gammaMinusFock_fermBasis t' T,
    ← gammaPlusCoord_def t (gammaMinusFock t' (LaurentSeries.fermBasis ℂ T)) S,
    gammaPlusCoord_gammaMinusFock ht ht', ← gammaMinusVec_fockToHilbert,
    ← fockPairing_wedgeBasis_right _ S, ← fockToHilbert_fermBasis S,
    fockPairing_gammaMinusVec_gammaPlusEnd ht'
      (hasExpEnergyDecay_fockToHilbert (by norm_num : (1 : ℝ) < 2) _)]
  ring

/-- Semigroup law $\Gamma_+(t_1) (\Gamma_+(t_2) u) = \Gamma_+(t_1 + t_2) u$. -/
theorem gammaPlusVec_add {t₁ t₂ : ParamSeq} {R₁ R₂ ρ : ℝ}
    (ht₁ : HasAnalyticRadius t₁ R₁) (ht₂ : HasAnalyticRadius t₂ R₂)
    {u : WedgeHilbert} (hu : HasExpEnergyDecay u ρ) :
    gammaPlusVec t₁ (gammaPlusVec t₂ u) = gammaPlusVec (t₁ + t₂) u := by
  obtain ⟨ρ', hρ'1, hρ'lt⟩ := exists_between ((hasExpEnergyDecay_iff _ _).mp hu).1
  have hu2 := hasExpEnergyDecay_gammaPlusVec ht₂ hu hρ'1 hρ'lt
  have ht12 : HasAnalyticRadius (t₁ + t₂) (min R₁ R₂) :=
    hasAnalyticRadius_add (hasAnalyticRadius_mono ht₁ (lt_min ht₁.1 ht₂.1) (min_le_left _ _))
      (hasAnalyticRadius_mono ht₂ (lt_min ht₁.1 ht₂.1) (min_le_right _ _))
  ext S
  rw [gammaPlusVec_apply_eval ht₁ hu2 S, gammaPlusVec_apply_eval ht12 hu S,
    ← fockPairing_gammaMinusVec_right ht₂ hu
      (hasExpEnergyDecay_gammaMinusBasis ht₁ (exists_between ht₁.1).choose_spec.1
        (exists_between ht₁.1).choose_spec.2 S),
    ← gammaMinusVec_wedgeBasis t₁ S, ← gammaMinusVec_wedgeBasis (t₁ + t₂) S,
    gammaMinusVec_add ht₂ ht₁ (hasExpEnergyDecay_wedgeBasis (by norm_num : (1 : ℝ) < 2) S),
    add_comm t₂ t₁]

/-- Hilbert-space commutation $\Gamma_+(t) \psi_a u = \Psi^+_a(t) \Gamma_+(t) u$. -/
theorem gammaPlusVec_psiCLM {t : ParamSeq} {R ρ : ℝ} (ht : HasAnalyticRadius t R)
    {u : WedgeHilbert} (hu : HasExpEnergyDecay u ρ) (a : HalfInt) :
    gammaPlusVec t (psiCLM a u) = psiPlusDressCLM t a (gammaPlusVec t u) := by
  obtain ⟨q, hq1, hqlt⟩ := exists_between (lt_min (by norm_num : (1 : ℝ) < 2) ht.1)
  ext S
  rw [gammaPlusVec_apply_eval ht (hasExpEnergyDecay_psiCLM hu a) S, fockPairing_psiCLM_left,
    ← gammaMinusVec_wedgeBasis t S, psiStarCLM_gammaMinusVec ht
      (hasExpEnergyDecay_wedgeBasis (by norm_num : (1 : ℝ) < 2) S) a,
    fockPairing_gammaMinusVec_right ht hu (hasExpEnergyDecay_psiStarMinusDressCLM ht
      (hasExpEnergyDecay_wedgeBasis (by norm_num : (1 : ℝ) < 2) S) hq1 hqlt a),
    ← fockPairing_psiPlusDressCLM_left ht a, fockPairing_wedgeBasis_right]

/-- Hilbert-space commutation $\Gamma_+(t) \psi_b^* u = \Psi^{+*}_b(t) \Gamma_+(t) u$. -/
theorem gammaPlusVec_psiStarCLM {t : ParamSeq} {R ρ : ℝ} (ht : HasAnalyticRadius t R)
    {u : WedgeHilbert} (hu : HasExpEnergyDecay u ρ) (b : HalfInt) :
    gammaPlusVec t (psiStarCLM b u) = psiStarPlusDressCLM t b (gammaPlusVec t u) := by
  obtain ⟨q, hq1, hqlt⟩ := exists_between (lt_min (by norm_num : (1 : ℝ) < 2) ht.1)
  ext S
  rw [gammaPlusVec_apply_eval ht (hasExpEnergyDecay_psiStarCLM hu b) S, fockPairing_psiStarCLM_left,
    ← gammaMinusVec_wedgeBasis t S, psiCLM_gammaMinusVec ht
      (hasExpEnergyDecay_wedgeBasis (by norm_num : (1 : ℝ) < 2) S) b,
    fockPairing_gammaMinusVec_right ht hu (hasExpEnergyDecay_psiMinusDressCLM ht
      (hasExpEnergyDecay_wedgeBasis (by norm_num : (1 : ℝ) < 2) S) hq1 hqlt b),
    ← fockPairing_psiStarPlusDressCLM_left ht b, fockPairing_wedgeBasis_right]

private lemma hasExpEnergyDecay_psiPlusDressCLM {t : ParamSeq} {R ρ ρ' : ℝ}
    (ht : HasAnalyticRadius t R) {u : WedgeHilbert} (hu : HasExpEnergyDecay u ρ)
    (hρ'1 : 1 < ρ') (hρ'le : ρ' ≤ ρ) (a : HalfInt) :
    HasExpEnergyDecay (psiPlusDressCLM t a u) ρ' :=
  hasExpEnergyDecay_tsum_ferm hu hρ'1 hρ'le
    (psiPlusDressCLM_def t a ▸ (summable_psiPlusDressTerm ht a).hasSum)
    (summable_norm_gammaCoeff ht) (fun _ ↦ norm_psiCLM_le _)
    (fun _ hu' s F ↦ sum_psiCLM_rpow_le hu' (a.addInt (-s)) F) (ρ' ^ a.toReal) (b := fun _ ↦ 1)
    (fun s ↦ (Real.rpow_le_rpow_of_exponent_le hρ'1.le (by
      rw [halfInt_addInt_toReal, Int.cast_neg, Int.cast_natCast]; linarith)).trans_eq
      (mul_one _).symm)
    ((summable_norm_gammaCoeff ht).mul_right 1)

private lemma hasExpEnergyDecay_psiStarPlusDressCLM {t : ParamSeq} {R ρ ρ' : ℝ}
    (ht : HasAnalyticRadius t R) {u : WedgeHilbert} (hu : HasExpEnergyDecay u ρ)
    (hρ'1 : 1 < ρ') (hρ'le : ρ' ≤ ρ) (b : HalfInt) :
    HasExpEnergyDecay (psiStarPlusDressCLM t b u) ρ' :=
  hasExpEnergyDecay_tsum_ferm hu hρ'1 hρ'le
    (psiStarPlusDressCLM_def t b ▸ (summable_psiStarPlusDressTerm ht b).hasSum)
    (summable_norm_gammaCoeff (hasAnalyticRadius_neg ht)) (fun _ ↦ norm_psiStarCLM_le _)
    (fun _ hu' s F ↦ sum_psiStarCLM_rpow_le hu' (b.addInt s) F) (ρ' ^ (-b.toReal)) (b := fun _ ↦ 1)
    (fun s ↦ (Real.rpow_le_rpow_of_exponent_le hρ'1.le (by
      rw [halfInt_addInt_toReal, Int.cast_natCast]; linarith)).trans_eq
      (mul_one _).symm)
    ((summable_norm_gammaCoeff (hasAnalyticRadius_neg ht)).mul_right 1)

private lemma summable_norm_jCoeff_mul_pow {t t' : ParamSeq} {R₁ R₂ a : ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂) (ha0 : 0 ≤ a)
    (ha_lt : a < Real.sqrt (min R₁ R₂)) : Summable fun m : ℤ ↦ ‖jCoeff m t t'‖ * a ^ m.natAbs := by
  have hmin : 1 < min R₁ R₂ := lt_min ht.1 ht'.1
  have ha2 : a ^ 2 < min R₁ R₂ := by nlinarith [Real.sq_sqrt (by linarith : 0 ≤ min R₁ R₂), ha_lt]
  obtain ⟨r, hr_gt, hr_lt⟩ := exists_between (max_lt hmin ha2)
  have hr1 : 1 < r := lt_of_le_of_lt (le_max_left _ _) hr_gt
  obtain ⟨C, _, hbd⟩ := norm_jCoeff_le ht ht' hr1
    (lt_of_lt_of_le hr_lt (min_le_left _ _)) (lt_of_lt_of_le hr_lt (min_le_right _ _))
  have ha_r : a < Real.sqrt r := (Real.lt_sqrt ha0).mpr (lt_of_le_of_lt (le_max_right _ _) hr_gt)
  have hgeom : Summable fun n : ℕ ↦ C * (a / Real.sqrt r) ^ n :=
    (summable_geometric_of_lt_one (div_nonneg ha0 (Real.sqrt_nonneg _))
      ((div_lt_one (Real.sqrt_pos.mpr (by linarith))).mpr ha_r)).mul_left C
  have hterm (m : ℤ) : ‖jCoeff m t t'‖ * a ^ m.natAbs ≤ C * (a / Real.sqrt r) ^ m.natAbs :=
    (mul_le_mul_of_nonneg_right (hbd m) (pow_nonneg ha0 _)).trans_eq (by
      rw [← Int.natCast_natAbs m, zpow_neg, zpow_natCast, div_pow, inv_eq_one_div]; ring)
  exact summable_int_iff_summable_nat_and_neg.mpr
    ⟨hgeom.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ by simpa using hterm n,
      hgeom.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ by simpa using hterm (-n)⟩

private lemma hasExpEnergyDecay_dressed_aux {s₁ s₂ : ParamSeq} {R₁ R₂ ρ ρ' : ℝ}
    (hs₁ : HasAnalyticRadius s₁ R₁) (hs₂ : HasAnalyticRadius s₂ R₂) {u : WedgeHilbert}
    (hu : HasExpEnergyDecay u ρ) (hρ'1 : 1 < ρ') (hρ'le : ρ' ≤ ρ)
    (hρ'lt : ρ' < Real.sqrt (min R₁ R₂)) (T : WedgeHilbert →L[ℂ] WedgeHilbert)
    (A : HalfInt → WedgeHilbert →L[ℂ] WedgeHilbert) (idx : HalfInt → ℤ)
    (hinj : Function.Injective idx) (hA : ∀ k, ‖A k‖ ≤ 1)
    (hT : HasSum (fun k : HalfInt ↦ jCoeff (idx k) s₁ s₂ • A k) T)
    {e : HalfInt → ℝ} (hF : ∀ (u' : WedgeHilbert), HasExpEnergyDecay u' ρ' → ∀ k F,
      (∑ S' ∈ F, ‖A k u' S'‖ * ρ' ^ mayaEnergy S') ≤
        ρ' ^ e k * ∑' T' : LaurentSeries.MayaState, ‖u' T'‖ * ρ' ^ mayaEnergy T')
    (M : ℝ) (he : ∀ k, e k ≤ M + ((idx k).natAbs : ℝ)) : HasExpEnergyDecay (T u) ρ' :=
  have hsc : Summable fun k : HalfInt ↦ ‖jCoeff (idx k) s₁ s₂‖ :=
    ((summable_norm_jCoeff_mul_pow hs₁ hs₂ zero_le_one ((Real.lt_sqrt zero_le_one).mpr
      (by rw [one_pow]; exact lt_min hs₁.1 hs₂.1))).comp_injective hinj).congr fun _ ↦ by simp
  hasExpEnergyDecay_tsum_ferm hu hρ'1 hρ'le hT hsc hA hF (ρ' ^ M) (fun k ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_add (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hρ'1.le (he k))
    ((summable_norm_jCoeff_mul_pow hs₁ hs₂ (by linarith) hρ'lt).comp_injective hinj)

private lemma hasExpEnergyDecay_dressedPsiCLM {t t' : ParamSeq} {R₁ R₂ ρ ρ' : ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂) {u : WedgeHilbert}
    (hu : HasExpEnergyDecay u ρ) (hρ'1 : 1 < ρ') (hρ'le : ρ' ≤ ρ)
    (hρ'lt : ρ' < Real.sqrt (min R₁ R₂)) (x : HalfInt) :
    HasExpEnergyDecay (dressedPsiCLM t t' x u) ρ' :=
  hasExpEnergyDecay_dressed_aux ht ht' hu hρ'1 hρ'le hρ'lt (dressedPsiCLM t t' x)
    (fun k ↦ psiCLM (-k)) (fun k ↦ x.addToInt k)
    (fun _ _ h ↦ HalfInt.ext (by change x.toInt + _ + 1 = x.toInt + _ + 1 at h; omega))
    (fun _ ↦ norm_psiCLM_le _) (hasSum_dressedPsiCLM ht ht' x)
    (fun _ hu' k F ↦ sum_psiCLM_rpow_le hu' (-k) F) ((x.toInt : ℝ) + 1 / 2) fun k ↦ by
      have hneg : -(x.addToInt k : ℝ) ≤ ((x.addToInt k).natAbs : ℝ) :=
        (neg_le_abs _).trans (by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast])
      rw [HalfInt.neg_toReal, HalfInt.toReal_def]
      linarith [show (x.addToInt k : ℝ) = x.toInt + k.toInt + 1 by
        exact_mod_cast (rfl : x.addToInt k = x.toInt + k.toInt + 1)]

private lemma hasExpEnergyDecay_dressedPsiStarCLM {t t' : ParamSeq} {R₁ R₂ ρ ρ' : ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂) {u : WedgeHilbert}
    (hu : HasExpEnergyDecay u ρ) (hρ'1 : 1 < ρ') (hρ'le : ρ' ≤ ρ)
    (hρ'lt : ρ' < Real.sqrt (min R₁ R₂)) (y : HalfInt) :
    HasExpEnergyDecay (dressedPsiStarCLM t t' y u) ρ' :=
  hasExpEnergyDecay_dressed_aux (hasAnalyticRadius_neg ht) (hasAnalyticRadius_neg ht')
    hu hρ'1 hρ'le hρ'lt (dressedPsiStarCLM t t' y)
    (fun l ↦ psiStarCLM (-l)) (fun l ↦ -y.addToInt l)
    (fun _ _ h ↦ HalfInt.ext (by change -(y.toInt + _ + 1) = -(y.toInt + _ + 1) at h; omega))
    (fun _ ↦ norm_psiStarCLM_le _) (hasSum_dressedPsiStarCLM ht ht' y)
    (fun _ hu' l F ↦ sum_psiStarCLM_rpow_le hu' (-l) F) (-(y.toInt : ℝ) - 1 / 2) fun l ↦ by
      have hpos : (y.addToInt l : ℝ) ≤ ((-y.addToInt l).natAbs : ℝ) :=
        (le_abs_self _).trans (by
          rw [← abs_neg, ← Int.cast_neg, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast])
      rw [HalfInt.neg_toReal, neg_neg, HalfInt.toReal_def]
      linarith [show (y.addToInt l : ℝ) = y.toInt + l.toInt + 1 by
        exact_mod_cast (rfl : y.addToInt l = y.toInt + l.toInt + 1)]

private lemma psiCLM_gammaPlusVec_neg {t : ParamSeq} {R ρ : ℝ} (ht : HasAnalyticRadius t R)
    {u : WedgeHilbert} (hu : HasExpEnergyDecay u ρ) (a : HalfInt) :
    psiCLM a (gammaPlusVec (-t) u) = gammaPlusVec (-t) (psiPlusDressCLM t a u) := by
  obtain ⟨ρ', hρ'1, hρ'lt⟩ := exists_between ((hasExpEnergyDecay_iff _ _).mp hu).1
  have hgv := hasExpEnergyDecay_gammaPlusVec (hasAnalyticRadius_neg ht) hu hρ'1 hρ'lt
  have h := congrArg (gammaPlusVec (-t)) (gammaPlusVec_psiCLM ht hgv a)
  rwa [gammaPlusVec_add ht (hasAnalyticRadius_neg ht) hu, add_neg_cancel, gammaPlusVec_zero,
    gammaPlusVec_add (hasAnalyticRadius_neg ht) ht (hasExpEnergyDecay_psiCLM hgv a),
    neg_add_cancel, gammaPlusVec_zero] at h

private lemma psiStarCLM_gammaPlusVec_neg {t : ParamSeq} {R ρ : ℝ} (ht : HasAnalyticRadius t R)
    {u : WedgeHilbert} (hu : HasExpEnergyDecay u ρ) (b : HalfInt) :
    psiStarCLM b (gammaPlusVec (-t) u) = gammaPlusVec (-t) (psiStarPlusDressCLM t b u) := by
  obtain ⟨ρ', hρ'1, hρ'lt⟩ := exists_between ((hasExpEnergyDecay_iff _ _).mp hu).1
  have hgv := hasExpEnergyDecay_gammaPlusVec (hasAnalyticRadius_neg ht) hu hρ'1 hρ'lt
  have h := congrArg (gammaPlusVec (-t)) (gammaPlusVec_psiStarCLM ht hgv b)
  rwa [gammaPlusVec_add ht (hasAnalyticRadius_neg ht) hu, add_neg_cancel, gammaPlusVec_zero,
    gammaPlusVec_add (hasAnalyticRadius_neg ht) ht (hasExpEnergyDecay_psiStarCLM hgv b),
    neg_add_cancel, gammaPlusVec_zero] at h

private lemma tsum_gammaCoeff_mul_eq_jCoeff {t₁ t₂ : ParamSeq} {R₁ R₂ : ℝ}
    (ht₁ : HasAnalyticRadius t₁ R₁) (ht₂ : HasAnalyticRadius t₂ R₂)
    (g : ℤ → ℂ) (hg : ∃ C : ℝ, ∀ m : ℤ, ‖g m‖ ≤ C) :
    (∑' s : ℕ, gammaCoeff s (-t₂) * ∑' r : ℕ, gammaCoeff r t₁ * g ((r : ℤ) - (s : ℤ))) =
      ∑' m : ℤ, jCoeff m t₁ t₂ * g m := by
  obtain ⟨C, hC⟩ := hg
  have hs1 := summable_norm_gammaCoeff ht₁
  have hs2 := summable_norm_gammaCoeff (hasAnalyticRadius_neg ht₂)
  have hprod : Summable fun p : ℕ × ℕ ↦
      gammaCoeff p.1 (-t₂) * (gammaCoeff p.2 t₁ * g ((p.2 : ℤ) - (p.1 : ℤ))) :=
    .of_norm (((hs2.mul_of_nonneg hs1 (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).mul_right
      (max C 0)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ by
        rw [norm_mul, norm_mul]
        calc ‖gammaCoeff p.1 (-t₂)‖ * (‖gammaCoeff p.2 t₁‖ * ‖g ((p.2 : ℤ) - (p.1 : ℤ))‖)
            ≤ ‖gammaCoeff p.1 (-t₂)‖ * (‖gammaCoeff p.2 t₁‖ * max C 0) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                ((hC _).trans (le_max_left _ _)) (norm_nonneg _)) (norm_nonneg _)
          _ = _ := by ring)
  let F : ℤ × ℕ → ℂ := fun q ↦
    if 0 ≤ q.1 + (q.2 : ℤ) then gammaCoeff (q.1 + (q.2 : ℤ)).toNat t₁ * gammaCoeff q.2 (-t₂) * g q.1
    else 0
  let i : ℕ × ℕ → ℤ × ℕ := fun p ↦ ((p.2 : ℤ) - (p.1 : ℤ), p.1)
  have hi : Function.Injective i := fun _ _ h ↦ by
    simp only [i, Prod.mk.injEq] at h; exact Prod.ext h.2 (by omega)
  have hnot (q : ℤ × ℕ) (hq : q ∉ Set.range i) : F q = 0 := by
    dsimp [F]; split_ifs with h
    · exact False.elim (hq ⟨(q.2, (q.1 + q.2).toNat), Prod.ext (by simp [i]; omega) rfl⟩)
    · rfl
  have hF_eq (p : ℕ × ℕ) :
      gammaCoeff p.1 (-t₂) * (gammaCoeff p.2 t₁ * g ((p.2 : ℤ) - (p.1 : ℤ))) = F (i p) := by
    dsimp [i, F]; rw [ite_eq_left (by omega), show ((p.2 : ℤ) - p.1 + p.1).toNat = p.2 by omega]
    ring
  have hFsum : Summable F := (hi.summable_iff hnot).mp (hprod.congr hF_eq)
  have hL : (∑' s : ℕ, gammaCoeff s (-t₂) * ∑' r : ℕ, gammaCoeff r t₁ * g ((r : ℤ) - (s : ℤ))) =
      ∑' s : ℕ, ∑' r : ℕ, gammaCoeff s (-t₂) * (gammaCoeff r t₁ * g ((r : ℤ) - (s : ℤ))) :=
    tsum_congr fun s ↦ tsum_mul_left.symm
  rw [hL, ← hprod.tsum_prod, tsum_congr hF_eq,
    hi.tsum_eq (fun q hq ↦ by_contra fun hnq ↦ hq (hnot q hnq)), hFsum.tsum_prod]
  refine tsum_congr fun m ↦ ?_; rw [jCoeff_def, ← tsum_mul_right]
  refine tsum_congr fun s ↦ ?_; dsimp [F]; split_ifs <;> simp

private lemma dress_gammaPlusVec_neg_aux {t t₁ t₂ : ParamSeq} {R R₁ R₂ ρ₁ : ℝ}
    (ht : HasAnalyticRadius (-t) R) (ht₁ : HasAnalyticRadius t₁ R₁) (ht₂ : HasAnalyticRadius t₂ R₂)
    {u : WedgeHilbert} (M D : WedgeHilbert →L[ℂ] WedgeHilbert)
    (P : ℤ → WedgeHilbert →L[ℂ] WedgeHilbert) (idx : HalfInt ≃ ℤ)
    (hD_dec : HasExpEnergyDecay (D u) ρ₁)
    (hM : HasSum (fun s : ℕ ↦ gammaCoeff s (-t₂) • P (-(s : ℤ))) M)
    (hD : HasSum (fun k : HalfInt ↦ jCoeff (idx k) t₁ t₂ • P (idx k)) D)
    (hP_norm : ∀ m : ℤ, ‖P m‖ ≤ 1)
    (hstep : ∀ (S : LaurentSeries.MayaState) (s : ℕ), (P (-(s : ℤ)) (gammaPlusVec (-t) u)) S =
      ∑' r : ℕ, gammaCoeff r t₁ * fockPairing (gammaMinusBasis (-t) S) (P ((r : ℤ) - (s : ℤ)) u)) :
    M (gammaPlusVec (-t) u) = gammaPlusVec (-t) (D u) := by
  ext S; change M (gammaPlusVec (-t) u) S = gammaPlusVec (-t) (D u) S
  have hL := (hM.mapL (ContinuousLinearMap.apply ℂ WedgeHilbert (gammaPlusVec (-t) u))).mapL
    (innerSL ℂ (wedgeBasis S))
  have hR := (hD.mapL (ContinuousLinearMap.apply ℂ WedgeHilbert u)).mapL
    (fockPairingRightCLM (gammaMinusBasis (-t) S))
  simp only [ContinuousLinearMap.apply_apply, innerSL_apply_apply, inner_wedgeBasis_left,
    fockPairingRightCLM_apply, smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    fp_smul_r] at hL hR
  rw [← hL.tsum_eq, gammaPlusVec_apply_eval ht hD_dec S, fockPairing_comm, ← hR.tsum_eq]
  simp_rw [hstep S]
  rw [tsum_gammaCoeff_mul_eq_jCoeff ht₁ ht₂
    (fun m ↦ fockPairing (gammaMinusBasis (-t) S) (P m u))
    ⟨‖gammaMinusBasis (-t) S‖ * ‖u‖, fun m ↦ (norm_fockPairing_le _ _).trans
      (mul_le_mul_of_nonneg_left ((P m).le_opNorm u |>.trans
        (mul_le_of_le_one_left (norm_nonneg u) (hP_norm m))) (norm_nonneg _))⟩,
    ← idx.tsum_eq]

private lemma psiMinusDressCLM_gammaPlusVec_neg {t t' : ParamSeq} {R₁ R₂ ρ : ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂) {u : WedgeHilbert}
    (hu : HasExpEnergyDecay u ρ) (a : HalfInt) :
    psiMinusDressCLM t' a (gammaPlusVec (-t) u) = gammaPlusVec (-t) (dressedPsiCLM t t' a u) := by
  obtain ⟨ρ₁, hρ₁1, hρ₁lt⟩ := exists_between (lt_min ((hasExpEnergyDecay_iff _ _).mp hu).1
    ((Real.lt_sqrt zero_le_one).mpr (by rw [one_pow]; exact lt_min ht.1 ht'.1)))
  let P : ℤ → WedgeHilbert →L[ℂ] WedgeHilbert := fun m ↦ psiCLM (a.addInt (-m))
  let idx : HalfInt ≃ ℤ := ⟨fun k ↦ a.addToInt k, fun m ↦ ⟨m - a.toInt - 1⟩,
    fun k ↦ HalfInt.ext (by change a.toInt + k.toInt + 1 - a.toInt - 1 = k.toInt; omega),
    fun m ↦ by change a.toInt + (m - a.toInt - 1) + 1 = m; omega⟩
  refine dress_gammaPlusVec_neg_aux (hasAnalyticRadius_neg ht) ht ht'
    (psiMinusDressCLM t' a) (dressedPsiCLM t t' a) P idx
    (hasExpEnergyDecay_dressedPsiCLM ht ht' hu hρ₁1
      (lt_of_lt_of_le hρ₁lt (min_le_left _ _)).le (lt_of_lt_of_le hρ₁lt (min_le_right _ _)) a)
    (by simpa [P, psiMinusDressCLM_def] using (summable_psiMinusDressTerm ht' a).hasSum)
    ((hasSum_dressedPsiCLM ht ht' a).congr_fun fun k ↦ by
      congr 1; exact congrArg psiCLM (HalfInt.ext (by
        change a.toInt + -(a.toInt + k.toInt + 1) = -k.toInt - 1; ring)))
    (fun _ ↦ norm_psiCLM_le _) fun S s ↦ ?_
  dsimp [P]; rw [neg_neg, psiCLM_gammaPlusVec_neg ht hu, gammaPlusVec_apply_eval
    (hasAnalyticRadius_neg ht) (hasExpEnergyDecay_psiPlusDressCLM ht hu hρ₁1
      (lt_of_lt_of_le hρ₁lt (min_le_left _ _)).le _), fockPairing_comm]
  have hp := ((summable_psiPlusDressTerm ht (a.addInt s)).hasSum.mapL
    (ContinuousLinearMap.apply ℂ WedgeHilbert u)).mapL
      (fockPairingRightCLM (gammaMinusBasis (-t) S))
  simp only [ContinuousLinearMap.apply_apply, fockPairingRightCLM_apply, smul_apply, fp_smul_r,
    ← psiPlusDressCLM_def] at hp
  rw [← hp.tsum_eq]; exact tsum_congr fun r ↦ by rw [HalfInt.addInt_add, neg_sub, sub_eq_add_neg]

private lemma psiStarMinusDressCLM_gammaPlusVec_neg {t t' : ParamSeq} {R₁ R₂ ρ : ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂) {u : WedgeHilbert}
    (hu : HasExpEnergyDecay u ρ) (b : HalfInt) :
    psiStarMinusDressCLM t' b (gammaPlusVec (-t) u) =
      gammaPlusVec (-t) (dressedPsiStarCLM t t' b u) := by
  obtain ⟨ρ₁, hρ₁1, hρ₁lt⟩ := exists_between (lt_min ((hasExpEnergyDecay_iff _ _).mp hu).1
    ((Real.lt_sqrt zero_le_one).mpr (by rw [one_pow]; exact lt_min ht.1 ht'.1)))
  let P : ℤ → WedgeHilbert →L[ℂ] WedgeHilbert := fun m ↦ psiStarCLM (b.addInt m)
  let idx : HalfInt ≃ ℤ := ⟨fun l ↦ -b.addToInt l, fun m ↦ ⟨-m - b.toInt - 1⟩,
    fun l ↦ HalfInt.ext (by change -(-(b.toInt + l.toInt + 1)) - b.toInt - 1 = l.toInt; omega),
    fun m ↦ by change -(b.toInt + (-m - b.toInt - 1) + 1) = m; omega⟩
  refine dress_gammaPlusVec_neg_aux (hasAnalyticRadius_neg ht) (hasAnalyticRadius_neg ht)
    (hasAnalyticRadius_neg ht') (psiStarMinusDressCLM t' b) (dressedPsiStarCLM t t' b) P idx
    (hasExpEnergyDecay_dressedPsiStarCLM ht ht' hu hρ₁1
      (lt_of_lt_of_le hρ₁lt (min_le_left _ _)).le (lt_of_lt_of_le hρ₁lt (min_le_right _ _)) b)
    (by simpa [P, psiStarMinusDressCLM_def] using (summable_psiStarMinusDressTerm ht' b).hasSum)
    ((hasSum_dressedPsiStarCLM ht ht' b).congr_fun fun l ↦ by
      congr 1; exact congrArg psiStarCLM (HalfInt.ext (by
        change b.toInt + -(b.toInt + l.toInt + 1) = -l.toInt - 1; ring)))
    (fun _ ↦ norm_psiStarCLM_le _) fun S s ↦ ?_
  dsimp [P]; rw [psiStarCLM_gammaPlusVec_neg ht hu, gammaPlusVec_apply_eval
    (hasAnalyticRadius_neg ht) (hasExpEnergyDecay_psiStarPlusDressCLM ht hu hρ₁1
      (lt_of_lt_of_le hρ₁lt (min_le_left _ _)).le _), fockPairing_comm]
  have hp := ((summable_psiStarPlusDressTerm ht (b.addInt (-s))).hasSum.mapL
    (ContinuousLinearMap.apply ℂ WedgeHilbert u)).mapL
      (fockPairingRightCLM (gammaMinusBasis (-t) S))
  simp only [ContinuousLinearMap.apply_apply, fockPairingRightCLM_apply, smul_apply, fp_smul_r,
    ← psiStarPlusDressCLM_def] at hp
  rw [← hp.tsum_eq]; exact tsum_congr fun r ↦ by rw [HalfInt.addInt_add, neg_add_eq_sub]

private noncomputable def rawFerm : HalfInt ⊕ HalfInt → WedgeHilbert →L[ℂ] WedgeHilbert :=
  Sum.elim psiCLM psiStarCLM

private noncomputable def dressedFerm (t t' : ParamSeq) :
    HalfInt ⊕ HalfInt → WedgeHilbert →L[ℂ] WedgeHilbert :=
  Sum.elim (dressedPsiCLM t t') (dressedPsiStarCLM t t')

private lemma occProjFin_eq_rawFerm (m : ℕ) (x : Fin m → HalfInt) :
    occProjFin m x =
      (((List.ofFn x).flatMap fun y ↦ [Sum.inl y, Sum.inr y]).map rawFerm).prod := by
  rw [occProjFin_def, occProjList_def]
  induction (List.ofFn x) with
  | nil => simp
  | cons y ys ih => simp [rawFerm, ih, occProjCLM_def, mul_assoc]

private lemma dressedOccFin_eq_dressedFerm (t t' : ParamSeq) (m : ℕ) (x : Fin m → HalfInt) :
    dressedOccFin t t' m x =
      (((List.ofFn x).flatMap fun y ↦ [Sum.inl y, Sum.inr y]).map (dressedFerm t t')).prod := by
  rw [dressedOccFin_def, dressedOccList_def]
  induction (List.ofFn x) with
  | nil => simp
  | cons y ys ih => simp [dressedFerm, ih, mul_assoc]

private lemma rawFermProd_intertwine {t t' : ParamSeq} {R₁ R₂ ρ₁ : ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂) (hρ₁1 : 1 < ρ₁)
    (hρ₁lt : ρ₁ < Real.sqrt (min R₁ R₂)) (L : List (HalfInt ⊕ HalfInt)) {u : WedgeHilbert}
    (hu : HasExpEnergyDecay u ρ₁) :
    (L.map rawFerm).prod (gammaMinusVec t' (gammaPlusVec (-t) u)) =
      gammaMinusVec t' (gammaPlusVec (-t) ((L.map (dressedFerm t t')).prod u)) ∧
    HasExpEnergyDecay ((L.map (dressedFerm t t')).prod u) ρ₁ := by
  induction L with
  | nil => exact ⟨rfl, hu⟩
  | cons op tl ih =>
    obtain ⟨hprod, hdec⟩ := ih
    rw [List.map_cons, List.prod_cons, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      hprod, List.map_cons, List.prod_cons, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply]
    obtain ⟨ρ₂, hρ₂1, hρ₂lt⟩ := exists_between hρ₁1
    have hgv := hasExpEnergyDecay_gammaPlusVec (hasAnalyticRadius_neg ht) hdec hρ₂1 hρ₂lt
    rcases op with a | b
    · exact ⟨by rw [rawFerm, Sum.elim_inl, psiCLM_gammaMinusVec ht' hgv a,
          psiMinusDressCLM_gammaPlusVec_neg ht ht' hdec a]; rfl,
        hasExpEnergyDecay_dressedPsiCLM ht ht' hdec hρ₁1 le_rfl hρ₁lt a⟩
    · exact ⟨by rw [rawFerm, Sum.elim_inr, psiStarCLM_gammaMinusVec ht' hgv b,
          psiStarMinusDressCLM_gammaPlusVec_neg ht ht' hdec b]; rfl,
        hasExpEnergyDecay_dressedPsiStarCLM ht ht' hdec hρ₁1 le_rfl hρ₁lt b⟩

private lemma fockPairing_occProjFin_gammaMinus_vec {t t' : ParamSeq} {R₁ R₂ ρ : ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂) {u v : WedgeHilbert}
    (hu : HasExpEnergyDecay u ρ) (hv : HasExpEnergyDecay v ρ) (m : ℕ) (x : Fin m → HalfInt) :
    fockPairing (occProjFin m x (gammaMinusVec t' (gammaPlusVec (-t) u)))
        (gammaMinusVec t (gammaPlusVec (-t') v)) =
      zPartFn t t' * fockPairing (dressedOccFin t t' m x u) v := by
  obtain ⟨ρ₁, hρ₁1, hρ₁lt⟩ := exists_between (lt_min ((hasExpEnergyDecay_iff _ _).mp hu).1
    ((Real.lt_sqrt zero_le_one).mpr (by rw [one_pow]; exact lt_min ht.1 ht'.1)))
  have hu₁ := hasExpEnergyDecay_mono hu hρ₁1 (lt_of_lt_of_le hρ₁lt (min_le_left _ _)).le
  obtain ⟨hinter, hdec⟩ := rawFermProd_intertwine ht ht' hρ₁1
    (lt_of_lt_of_le hρ₁lt (min_le_right _ _)) _ hu₁
  rw [occProjFin_eq_rawFerm, dressedOccFin_eq_dressedFerm, hinter]
  set w := (((List.ofFn x).flatMap fun y ↦ [Sum.inl y, Sum.inr y]).map (dressedFerm t t')).prod u
  obtain ⟨ρ₂, hρ₂1, hρ₂lt⟩ := exists_between hρ₁1
  have hw_gp := hasExpEnergyDecay_gammaPlusVec (hasAnalyticRadius_neg ht) hdec hρ₂1 hρ₂lt
  obtain ⟨ρ₃, hρ₃1, hρ₃lt⟩ := exists_between ((hasExpEnergyDecay_iff _ _).mp hv).1
  have hv_gp := hasExpEnergyDecay_gammaPlusVec (hasAnalyticRadius_neg ht') hv hρ₃1 hρ₃lt
  obtain ⟨r, hr1, hrlt⟩ := exists_between (lt_min ((Real.lt_sqrt (by norm_num)).mpr
    (by simpa using hρ₂1)) ht'.1)
  have hgm_dec := hasExpEnergyDecay_gammaMinusVec ht' hw_gp hr1 hrlt
  rw [fockPairing_gammaMinusVec_right ht hgm_dec hv_gp,
    gammaPlusVec_gammaMinusVec ht ht' hw_gp, fp_smul_l,
    gammaPlusVec_add ht (hasAnalyticRadius_neg ht) hdec, add_neg_cancel, gammaPlusVec_zero,
    fockPairing_comm (gammaMinusVec t' w), fockPairing_gammaMinusVec_right ht' hv_gp hdec,
    gammaPlusVec_add ht' (hasAnalyticRadius_neg ht') hv, add_neg_cancel, gammaPlusVec_zero,
    fockPairing_comm]

/-- General Fock--dressed intertwiner identity for occupation projectors against
$\Gamma_-(t') \Gamma_+(-t) a$ and $\Gamma_-(t) \Gamma_+(-t') b$. -/
theorem fockPairing_occProjFin_gammaMinusFock {t t' : ParamSeq} {R₁ R₂ : ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂)
    (a b : LaurentSeries.FermionFock ℂ) (m : ℕ) (x : Fin m → HalfInt) :
    fockPairing (occProjFin m x (gammaMinusVec t' (fockToHilbert (gammaPlusEnd (-t) a))))
        (gammaMinusVec t (fockToHilbert (gammaPlusEnd (-t') b))) =
      zPartFn t t' * fockPairing (dressedOccFin t t' m x (fockToHilbert a)) (fockToHilbert b) := by
  rw [← gammaPlusVec_fockToHilbert (-t) a, ← gammaPlusVec_fockToHilbert (-t') b]
  exact fockPairing_occProjFin_gammaMinus_vec ht ht'
    (hasExpEnergyDecay_fockToHilbert (by norm_num : (1 : ℝ) < 2) a)
    (hasExpEnergyDecay_fockToHilbert (by norm_num : (1 : ℝ) < 2) b) m x

/-- Charge-zero vacuum specialization of `fockPairing_occProjFin_gammaMinusFock`. -/
theorem fockPairing_occProjFin_gammaMinusVac {t t' : ParamSeq} {R₁ R₂ : ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂)
    (m : ℕ) (x : Fin m → HalfInt) :
    fockPairing (occProjFin m x (gammaMinusVac t' 0)) (gammaMinusVac t 0) =
      zPartFn t t' * vacuumExpectCLM (dressedOccFin t t' m x) := by
  have h := fockPairing_occProjFin_gammaMinusFock ht ht'
    (LaurentSeries.fermBasis ℂ (chargeVacuum 0))
    (LaurentSeries.fermBasis ℂ (chargeVacuum 0)) m x
  simp only [gammaPlusEnd_chargeVacuum, fockToHilbert_fermBasis, gammaMinusVec_wedgeBasis] at h
  rwa [← gammaMinusVac_def, ← gammaMinusVac_def, ← vacuumVec_def, ← vacuumExpectCLM_apply] at h

end Papers.arxiv_2403_18141
