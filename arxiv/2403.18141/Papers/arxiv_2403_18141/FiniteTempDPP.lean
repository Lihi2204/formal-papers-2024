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

public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2403_18141.FiniteTempSchur

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Normed.Ring.InfiniteSum

/-!
# Okounkov's Theorem and Borodin's Finite-Temperature Schur Determinantal Point Process

This module proves Proposition 4.1 (`prop:schurpsi`, `2D_Toda_mult._schur._main_1_.tex:518--522`),
Theorem 2.1 (`thm:okounkov`, `2D_Toda_mult._schur._main_1_.tex:265--273`), Theorem 2.2
(`thm:borodin`, `2D_Toda_mult._schur._main_1_.tex:275--295`), and the exact Euler-product
normalizing constant factorization for Definition 2.2 (`2D_Toda_mult._schur._main_1_.tex:253--262`)
of Pierre Lazag's *The 2D Toda lattice hierarchy for multiplicative statistics of Schur measures*
(`arXiv:2403.18141v3`), establishing that both $\mathbb{P}_{t,t'}$ and
$\mathbb{P}_{u,\tilde{t},\tilde{t}'} \otimes P_u$ are determinantal point processes on
$\mathbb{Z}' = \mathbb{Z} + 1/2$.
-/

public section

namespace Papers.arxiv_2403_18141

open Complex Filter Finset MeasureTheory Topology
open scoped ENNReal NNReal InnerProductSpace Matrix lp Papers.arxiv_2403_18141

/-- Decidability of `Set.range x ⊆ shiftedSchurConfig c μ`. -/
scoped instance instDecidableSubsetRangeShiftedSchurConfig {m : ℕ} (x : Fin m → HalfInt)
    (c : ℤ) (μ : YoungDiagram) : Decidable (Set.range x ⊆ shiftedSchurConfig c μ) :=
  decidable_of_iff (∀ i : Fin m, mayaMem (mayaOfShiftedYoung c μ) (x i) = true)
    (by simp_rw [mayaMem_mayaOfShiftedYoung_iff, Set.range_subset_iff])

/-! ### 0. Internal helpers -/

private lemma eqMaya (S : LaurentSeries.MayaState) : ∃ c μ, S = mayaOfShiftedYoung c μ :=
  ⟨_, _, by rw [← mayaStateEquivIntProdYoung_symm_apply, Equiv.symm_apply_apply]⟩
private lemma eSymm (p : ℤ × YoungDiagram) : mayaStateEquivIntProdYoung.symm p =
    mayaOfShiftedYoung p.1 p.2 := mayaStateEquivIntProdYoung_symm_apply p
private lemma meM (c : ℤ) (μ : YoungDiagram) : mayaEnergy (mayaOfShiftedYoung c μ) =
    μ.card + (c : ℝ) ^ 2 / 2 := mayaEnergy_mayaOfShiftedYoung c μ
private lemma skew_zero_of_nmem {κ μ : YoungDiagram} (h : κ ∉ μ.subdiagrams) (t : ParamSeq) :
    skewSchurSpec κ μ t = 0 :=
  skewSchurSpec_eq_zero_of_not_le (fun hle ↦ h (YoungDiagram.mem_subdiagrams.mpr hle)) t
private lemma finset_equivFin_range_eq (X : Finset HalfInt) :
    Set.range (fun i : Fin X.card ↦ (X.equivFin.symm i).1) = (X : Set HalfInt) := by
  ext y; simp only [Set.mem_range, Finset.mem_coe]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (X.equivFin.symm i).2, fun hy ↦ ⟨X.equivFin ⟨y, hy⟩, by simp⟩⟩
private lemma finset_equivFin_inj (X : Finset HalfInt) :
    Function.Injective fun i : Fin X.card ↦ (X.equivFin.symm i).1 :=
  fun _ _ hij ↦ X.equivFin.symm.injective (Subtype.ext hij)
private lemma det_reindex_finset (X : Finset HalfInt) (K : HalfInt → HalfInt → ℂ) :
    (Matrix.of fun i j : Fin X.card ↦ K (X.equivFin.symm i).1 (X.equivFin.symm j).1).det =
      (Matrix.of fun a b : X ↦ K a.1 b.1).det :=
  Matrix.det_reindex_self X.equivFin (Matrix.of fun a b : X ↦ K a.1 b.1)
private lemma mayaEnergy_insertSite {S : LaurentSeries.MayaState} {x : ℤ} (hx : S.occ x = false) :
    mayaEnergy (S.insertSite x) = mayaEnergy S + (halfIntToSite.symm x).toReal := by
  rw [mayaEnergy_def, mayaEnergy_def, S.insertSite_def]; by_cases hx0 : x < 0
  · have hxn : x ∉ S.neg := by simpa [S.occ_of_lt_zero hx0] using hx
    simp only [hx0, ↓reduceIte, Finset.sum_insert hxn]; ring
  · have hxh : x ∈ S.holes := by simpa [S.occ_of_nonneg (not_lt.mp hx0)] using hx
    simp only [hx0, ↓reduceIte, ← Finset.add_sum_erase S.holes _ hxh]; linarith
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
private lemma fp_smul_r (a : ℂ) (u v : WedgeHilbert) :
    fockPairing u (a • v) = a * fockPairing u v := by
  rw [fockPairing_comm, fp_smul_l, fockPairing_comm v]
private lemma fp_sum_l {ι : Type*} (s : Finset ι) (f : ι → WedgeHilbert) (v : WedgeHilbert) :
    fockPairing (∑ i ∈ s, f i) v = ∑ i ∈ s, fockPairing (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fockPairing_def]
  | insert i s hi ih => rw [Finset.sum_insert hi, fp_add_l, ih, Finset.sum_insert hi]
private lemma fp_sum_r {ι : Type*} (s : Finset ι) (u : WedgeHilbert) (f : ι → WedgeHilbert) :
    fockPairing u (∑ i ∈ s, f i) = ∑ i ∈ s, fockPairing u (f i) := by
  rw [fockPairing_comm, fp_sum_l]; exact Finset.sum_congr rfl fun _ _ ↦ fockPairing_comm _ _
private lemma tsum_fst {α : Type*} [AddCommMonoid α] [TopologicalSpace α] (c : ℤ)
    (g : YoungDiagram → α) :
    (∑' p : ℤ × YoungDiagram, if c = p.1 then g p.2 else 0) = ∑' lam : YoungDiagram, g lam := by
  rw [← (Prod.mk_right_injective c).tsum_eq (f := fun p : ℤ × YoungDiagram ↦ if c = p.1 then
    g p.2 else 0) fun p hp ↦ ⟨p.2, Prod.ext (by simp_all) rfl⟩]
  exact tsum_congr fun _ ↦ ite_eq_left rfl
private lemma tsum_subtype_of_compl_zero {α : Type*} (s : Set α) (f : α → ℂ)
    (hz : ∀ a ∉ s, f a = 0) : (∑' a : α, f a) = ∑' a : s, f a.1 :=
  (tsum_subtype_eq_of_support_subset fun a ha ↦ by by_contra hna; exact ha (hz a hna)).symm
private lemma eq_ofReal_re {z : ℂ} (h : z.im = 0) : z = (z.re : ℂ) :=
  Complex.ext (Complex.ofReal_re _).symm (h.trans (Complex.ofReal_im _).symm)

/-! ### 1. Occupation projectors on `WedgeHilbert`, `prop:schurpsi`, and `thm:okounkov` -/

private lemma occProjCLM_mul_occProjList (x : HalfInt) (xs : List HalfInt) :
    occProjCLM x * occProjList xs = occProjList xs * occProjCLM x := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
    rw [occProjList_cons, ← mul_assoc, occProjCLM_mul_comm x a, mul_assoc, ih, ← mul_assoc]

/-- Symmetry of `occProjList xs` under the $\mathbb{C}$-bilinear pairing `fockPairing`. -/
theorem fockPairing_occProjList_left (xs : List HalfInt) (u v : WedgeHilbert) :
    fockPairing (occProjList xs u) v = fockPairing u (occProjList xs v) := by
  induction xs generalizing u v with
  | nil => simp
  | cons a tl ih =>
    rw [occProjList_cons]; change fockPairing (occProjCLM a (occProjList tl u)) v = _
    rw [fockPairing_occProjCLM_left, ih]
    change fockPairing u ((occProjList tl * occProjCLM a) v) = _
    rw [← occProjCLM_mul_occProjList, ← occProjList_cons]

/-- Symmetry of `occProjFin m x` under the $\mathbb{C}$-bilinear pairing `fockPairing`. -/
theorem fockPairing_occProjFin_left (m : ℕ) (x : Fin m → HalfInt) (u v : WedgeHilbert) :
    fockPairing (occProjFin m x u) v = fockPairing u (occProjFin m x v) := by
  rw [occProjFin_def]; exact fockPairing_occProjList_left (List.ofFn x) u v

/-- Coordinate evaluation of `occProjFin m x u` at a Maya state `S`. -/
theorem occProjFin_apply_eval (m : ℕ) (x : Fin m → HalfInt) (u : WedgeHilbert)
    (S : LaurentSeries.MayaState) :
    occProjFin m x u S = if (∀ i, mayaMem S (x i) = true) then u S else 0 := by
  rw [← fockPairing_wedgeBasis_right _ S, fockPairing_occProjFin_left, occProjFin_wedgeBasis]
  split_ifs; exacts [fockPairing_wedgeBasis_right u S, by simp [fockPairing_def]]

/-- Coordinate evaluation of `occProjFin m x (gammaMinusVac t' 0)` at `mayaOfShiftedYoung c μ`. -/
theorem occProjFin_gammaMinusVac_eval {t' : ParamSeq} {R : ℝ} (ht' : HasAnalyticRadius t' R)
    (m : ℕ) (x : Fin m → HalfInt) (c : ℤ) (μ : YoungDiagram) :
    occProjFin m x (gammaMinusVac t' 0) (mayaOfShiftedYoung c μ) =
      if c = 0 ∧ Set.range x ⊆ shiftedSchurConfig 0 μ then schurSpec μ t' else 0 := by
  rw [occProjFin_apply_eval, gammaMinusVac_apply ht']
  have hiff : (∀ i, mayaMem (mayaOfShiftedYoung 0 μ) (x i) = true) ↔
      Set.range x ⊆ shiftedSchurConfig 0 μ := by
    simp_rw [mayaMem_mayaOfShiftedYoung_iff]; exact Set.range_subset_iff.symm
  by_cases hc : c = 0
  · subst hc; by_cases hx : Set.range x ⊆ shiftedSchurConfig 0 μ
    · rw [ite_eq_left (hiff.mpr hx), ite_eq_left rfl, ite_eq_left ⟨rfl, hx⟩]
    · rw [ite_eq_right (mt hiff.mp hx), ite_eq_right (fun h ↦ hx h.2)]
  · rw [ite_eq_right hc, ite_eq_right (fun h : c = 0 ∧ _ ↦ hc h.1), ite_self]

/-- Fock expectation of `occProjFin m x` against `gammaMinusVac` (`prop:schurpsi`). -/
theorem fockPairing_occProjFin_gammaMinusVac_eq_tsum {t t' : ParamSeq} {R₁ R₂ : ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂) {m : ℕ} (x : Fin m → HalfInt) :
    (zPartFn t t')⁻¹ * fockPairing (occProjFin m x (gammaMinusVac t' 0)) (gammaMinusVac t 0) =
      ∑' μ : YoungDiagram,
        if Set.range x ⊆ shiftedSchurConfig 0 μ then schurWeight t t' μ else 0 := by
  rw [fockPairing_def, ← mayaStateEquivIntProdYoung.symm.tsum_eq, ← tsum_mul_left]
  refine (tsum_congr fun ⟨c, μ⟩ ↦ ?_).trans (tsum_fst (0 : ℤ) _)
  rw [eSymm, occProjFin_gammaMinusVac_eval ht', gammaMinusVac_apply ht]
  by_cases hp : (0 : ℤ) = c
  · subst hp; rw [ite_eq_left rfl, ite_eq_left rfl]
    by_cases hx : Set.range x ⊆ shiftedSchurConfig 0 μ
    · rw [ite_eq_left ⟨rfl, hx⟩, ite_eq_left hx, schurWeight_def]; ring
    · rw [ite_eq_right (fun h ↦ hx h.2), ite_eq_right hx, zero_mul, mul_zero]
  · rw [ite_eq_right hp, ite_eq_right (Ne.symm hp), mul_zero, mul_zero]

/-- **Proposition 4.1 (`prop:schurpsi`, `2D_Toda_mult._schur._main_1_.tex:518--522`).** Cylinder
probability under `schurMeasure h` as a Fock expectation. -/
theorem schurMeasure_subset_shiftedSchurConfig_eq_fock {t t' : ParamSeq}
    (h : IsNonnegSchurParams t t') {m : ℕ} (x : Fin m → HalfInt) :
    ((schurMeasure h {μ : YoungDiagram | Set.range x ⊆ shiftedSchurConfig 0 μ}).toReal : ℂ) =
      (zPartFn t t')⁻¹ * fockPairing (occProjFin m x (gammaMinusVac t' 0)) (gammaMinusVac t 0) := by
  obtain ⟨⟨R₁, R₂, ht, ht'⟩, hnn⟩ := (isNonnegSchurParams_def t t').mp h
  let w : YoungDiagram → ℝ := fun μ ↦
    if Set.range x ⊆ shiftedSchurConfig 0 μ then (schurWeight t t' μ).re else 0
  have hw0 μ : 0 ≤ w μ := by dsimp [w]; split_ifs; exacts [(hnn μ).1, le_rfl]
  have hw_sum : Summable w := (Complex.reCLM.summable
    (hasSum_schurWeight ht ht').summable).of_nonneg_of_le hw0 fun μ ↦ by
      dsimp [w]; split_ifs; exacts [le_rfl, (hnn μ).1]
  have hmeas : schurMeasure h {μ : YoungDiagram | Set.range x ⊆ shiftedSchurConfig 0 μ} =
      ENNReal.ofReal (∑' μ, w μ) := by
    rw [schurMeasure_def, PMF.toMeasure_apply_eq_tsum, ENNReal.ofReal_tsum_of_nonneg hw0 hw_sum]
    refine tsum_congr fun μ ↦ ?_; rw [Set.indicator_apply, schurPMF_apply]
    by_cases hμ : Set.range x ⊆ shiftedSchurConfig 0 μ <;> simp [w, hμ]
  rw [hmeas, ENNReal.toReal_ofReal (tsum_nonneg hw0), Complex.ofReal_tsum,
    fockPairing_occProjFin_gammaMinusVac_eq_tsum ht ht' x]
  refine tsum_congr fun μ ↦ ?_; dsimp only [w]
  by_cases hμ : Set.range x ⊆ shiftedSchurConfig 0 μ <;> simp [hμ, ← eq_ofReal_re (hnn μ).2]

/-- `Finset HalfInt` variant of `schurMeasure_subset_shiftedSchurConfig_eq_fock`. -/
theorem schurMeasure_finset_subset_shiftedSchurConfig_eq_fock {t t' : ParamSeq}
    (h : IsNonnegSchurParams t t') (X : Finset HalfInt) :
    ((schurMeasure h {μ : YoungDiagram | (X : Set HalfInt) ⊆ shiftedSchurConfig 0 μ}).toReal :
        ℂ) = (zPartFn t t')⁻¹ *
      fockPairing (occProjFin X.card (fun i ↦ (X.equivFin.symm i).1) (gammaMinusVac t' 0))
        (gammaMinusVac t 0) := by
  simpa only [← finset_equivFin_range_eq X] using
    schurMeasure_subset_shiftedSchurConfig_eq_fock h (fun i ↦ (X.equivFin.symm i).1)

/-- `HasSum` form of Okounkov's theorem. -/
theorem hasSum_schurWeight_subset_shiftedSchurConfig {t t' : ParamSeq} {R₁ R₂ : ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂)
    {m : ℕ} {x : Fin m → HalfInt} (hx : Function.Injective x) :
    HasSum (fun μ : YoungDiagram ↦
        if Set.range x ⊆ shiftedSchurConfig 0 μ then schurWeight t t' μ else 0)
      (Matrix.of fun i j : Fin m ↦
        kernelCoeff t t' (fun k ↦ (HalfInt.posIndicator k : ℂ)) (x i) (x j)).det := by
  have hsumm : Summable fun μ : YoungDiagram ↦
      if Set.range x ⊆ shiftedSchurConfig 0 μ then schurWeight t t' μ else 0 :=
    .of_norm (((summable_norm_schurSpec_mul ht ht').mul_left ‖(zPartFn t t')⁻¹‖).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun μ ↦ by
        split_ifs
        · rw [schurWeight_def, norm_mul, norm_mul, mul_assoc]
        · rw [norm_zero]; positivity)
  convert hsumm.hasSum using 1
  rw [← fockPairing_occProjFin_gammaMinusVac_eq_tsum ht ht' x,
    fockPairing_occProjFin_gammaMinusVac ht ht' m x, ← mul_assoc,
    inv_mul_cancel₀ (zPartFn_ne_zero t t'), one_mul, vacuumExpect_dressedOccFin ht ht' hx]

/-- **Theorem 2.1 (`thm:okounkov`).** Determinantal correlation kernel for `schurMeasure h`. -/
theorem schurMeasure_subset_shiftedSchurConfig_eq_det {t t' : ParamSeq}
    (h : IsNonnegSchurParams t t') {m : ℕ} {x : Fin m → HalfInt} (hx : Function.Injective x) :
    ((schurMeasure h {μ : YoungDiagram | Set.range x ⊆ shiftedSchurConfig 0 μ}).toReal : ℂ) =
      (Matrix.of fun i j : Fin m ↦
        kernelCoeff t t' (fun k ↦ (HalfInt.posIndicator k : ℂ)) (x i) (x j)).det := by
  obtain ⟨⟨R₁, R₂, ht, ht'⟩, _⟩ := (isNonnegSchurParams_def t t').mp h
  rw [schurMeasure_subset_shiftedSchurConfig_eq_fock h x,
    fockPairing_occProjFin_gammaMinusVac ht ht' m x, ← mul_assoc,
    inv_mul_cancel₀ (zPartFn_ne_zero t t'), one_mul, vacuumExpect_dressedOccFin ht ht' hx]

/-- Real-valued form of `schurMeasure_subset_shiftedSchurConfig_eq_det`. -/
theorem schurMeasure_subset_shiftedSchurConfig_real_eq_det {t t' : ParamSeq}
    (h : IsNonnegSchurParams t t') {m : ℕ} {x : Fin m → HalfInt} (hx : Function.Injective x) :
    (schurMeasure h {μ : YoungDiagram | Set.range x ⊆ shiftedSchurConfig 0 μ}).toReal =
      (Matrix.of fun i j : Fin m ↦
        kernelCoeff t t' (fun k ↦ (HalfInt.posIndicator k : ℂ)) (x i) (x j)).det.re := by
  simpa only [Complex.ofReal_re] using
    congrArg Complex.re (schurMeasure_subset_shiftedSchurConfig_eq_det h hx)

/-- `Finset HalfInt` variant of `schurMeasure_subset_shiftedSchurConfig_eq_det`. -/
theorem schurMeasure_finset_subset_shiftedSchurConfig_eq_det {t t' : ParamSeq}
    (h : IsNonnegSchurParams t t') (X : Finset HalfInt) :
    ((schurMeasure h {μ : YoungDiagram | (X : Set HalfInt) ⊆ shiftedSchurConfig 0 μ}).toReal :
        ℂ) = (Matrix.of fun a b : X ↦
      kernelCoeff t t' (fun k ↦ (HalfInt.posIndicator k : ℂ)) a.1 b.1).det := by
  rw [← finset_equivFin_range_eq X,
    schurMeasure_subset_shiftedSchurConfig_eq_det h (finset_equivFin_inj X), det_reindex_finset]

/-! ### 2. Theta series, Gaussian shift measure, Fermi--Dirac weight, and Borodin scaling -/

/-- Jacobi theta constant $\theta_3(1, u) := \sum_{n \in \mathbb{Z}} u^{n^2 / 2}$. -/
noncomputable def theta3 (u : ℝ) : ℝ := ∑' n : ℤ, u ^ ((n : ℝ) ^ 2 / 2)

/-- Definitional expansion of `theta3`. -/
theorem theta3_def (u : ℝ) : theta3 u = ∑' n : ℤ, u ^ ((n : ℝ) ^ 2 / 2) := by rfl

/-- Summability of $\sum_{n \in \mathbb{Z}} u^{n^2 / 2}$ for $u \in [0, 1)$. -/
theorem summable_theta3 {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    Summable fun n : ℤ ↦ u ^ ((n : ℝ) ^ 2 / 2) := by
  have hs := summable_geometric_of_lt_one (Real.sqrt_nonneg u)
    (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hu.1 hu.2)
  have hgeom : Summable fun n : ℤ ↦ (Real.sqrt u) ^ n.natAbs :=
    summable_int_iff_summable_nat_and_neg.mpr ⟨hs.congr fun _ ↦ by simp, hs.congr fun _ ↦ by simp⟩
  refine hgeom.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg hu.1 _) fun n ↦ ?_
  rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
  · by_cases hn : n = 0
    · subst hn; simp
    · simp [Real.zero_rpow (by positivity : (n : ℝ) ^ 2 / 2 ≠ 0),
        zero_pow (Int.natAbs_ne_zero.mpr hn)]
  · have hn_eq : (n : ℝ) ^ 2 = (n.natAbs : ℝ) ^ 2 := by
      rw [← sq_abs (n : ℝ), ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have h1 : (n.natAbs : ℝ) ≤ (n.natAbs : ℝ) ^ 2 := by
      exact_mod_cast (by simpa [sq] using Nat.le_mul_self n.natAbs)
    have hexp : (n.natAbs : ℝ) / 2 ≤ (n : ℝ) ^ 2 / 2 := by linarith [h1.trans_eq hn_eq.symm]
    refine (Real.rpow_le_rpow_of_exponent_ge hu_pos hu.2.le hexp).trans_eq ?_
    rw [div_eq_mul_inv, ← one_div, mul_comm, Real.rpow_mul hu.1, ← Real.sqrt_eq_rpow,
      Real.rpow_natCast]

/-- For $u \in [0, 1)$, $1 \le \theta_3(1, u)$ from the $n = 0$ term. -/
theorem one_le_theta3 {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) : 1 ≤ theta3 u := by
  rw [theta3_def, show (1 : ℝ) = u ^ (((0 : ℤ) : ℝ) ^ 2 / 2) from by simp]
  exact (summable_theta3 hu).le_tsum (0 : ℤ) fun _ _ ↦ Real.rpow_nonneg hu.1 _

/-- Strict positivity $\theta_3(1, u) > 0$ for $u \in [0, 1)$. -/
theorem theta3_pos {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) : 0 < theta3 u :=
  lt_of_lt_of_le zero_lt_one (one_le_theta3 hu)

/-- Evaluation at $u = 0$: $\theta_3(1, 0) = 1$. -/
@[simp, grind =] theorem theta3_zero : theta3 0 = 1 := by
  rw [theta3_def, tsum_eq_single (0 : ℤ)]
  · simp
  · intro n hn; simp [Real.zero_rpow (by positivity : (n : ℝ) ^ 2 / 2 ≠ 0)]

/-- Probability mass function $P_u(c = n) = u^{n^2/2} / \theta_3(1, u)$ on $\mathbb{Z}$. -/
noncomputable def gaussianShiftPMF {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) : PMF ℤ :=
  ⟨fun n ↦ ENNReal.ofReal (u ^ ((n : ℝ) ^ 2 / 2) / theta3 u),
    ENNReal.hasSum_coe.mpr (NNReal.hasSum_coe.mp (by
      simpa only [NNReal.coe_one, Real.coe_toNNReal _
        (div_nonneg (Real.rpow_nonneg hu.1 _) (theta3_pos hu).le)] using
        (by simpa [← theta3_def, div_self (theta3_pos hu).ne'] using
          (summable_theta3 hu).hasSum.div_const (theta3 u) :
          HasSum (fun n : ℤ ↦ u ^ ((n : ℝ) ^ 2 / 2) / theta3 u) 1)))⟩

/-- Pointwise evaluation of `gaussianShiftPMF`. -/
@[simp, grind =] theorem gaussianShiftPMF_apply {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) (n : ℤ) :
    gaussianShiftPMF hu n = ENNReal.ofReal (u ^ ((n : ℝ) ^ 2 / 2) / theta3 u) := by rfl

/-- Discrete Gaussian shift probability measure $P_u$ on $\mathbb{Z}$ for $u \in [0, 1)$. -/
noncomputable def gaussianShiftMeasure {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) : Measure ℤ :=
  (gaussianShiftPMF hu).toMeasure

/-- Definitional expansion of `gaussianShiftMeasure`. -/
theorem gaussianShiftMeasure_def {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    gaussianShiftMeasure hu = (gaussianShiftPMF hu).toMeasure := by rfl

/-- `gaussianShiftMeasure hu` is a probability measure on $\mathbb{Z}$. -/
instance instIsProbabilityMeasureGaussianShiftMeasure {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    IsProbabilityMeasure (gaussianShiftMeasure hu) := by
  rw [gaussianShiftMeasure_def]; infer_instance

/-- Singleton probability under `gaussianShiftMeasure`. -/
@[simp, grind =]
theorem gaussianShiftMeasure_singleton {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) (n : ℤ) :
    gaussianShiftMeasure hu {n} = ENNReal.ofReal (u ^ ((n : ℝ) ^ 2 / 2) / theta3 u) := by
  rw [gaussianShiftMeasure_def, PMF.toMeasure_apply_singleton _ n (MeasurableSet.singleton n),
    gaussianShiftPMF_apply]

/-- At $u = 0$, `gaussianShiftMeasure` collapses to `Measure.dirac 0`. -/
theorem gaussianShiftMeasure_zero (hu : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1) :
    gaussianShiftMeasure hu = Measure.dirac 0 := by
  ext s hs; rw [gaussianShiftMeasure_def, PMF.toMeasure_apply_eq_tsum, Measure.dirac_apply' _ hs,
    tsum_eq_single (0 : ℤ)]
  · by_cases h0 : (0 : ℤ) ∈ s <;> simp [h0]
  · intro n hn; simp [Real.zero_rpow (by positivity : (n : ℝ) ^ 2 / 2 ≠ 0)]

/-- Fermi--Dirac weight $\sigma_u(k) = (1 + u^k)^{-1}$ for $u \ne 0$, guarded at $u = 0$ by
`HalfInt.posIndicator k` so $(0 : \mathbb{R})^{-1/2} = 0$ does not produce $1$ on $k < 0$. -/
noncomputable def fermiDiracWeight (u : ℝ) (k : HalfInt) : ℝ :=
  if u = 0 then HalfInt.posIndicator k else (1 + u ^ k.toReal)⁻¹

/-- Definitional expansion of `fermiDiracWeight`. -/
theorem fermiDiracWeight_def (u : ℝ) (k : HalfInt) :
    fermiDiracWeight u k = if u = 0 then HalfInt.posIndicator k else (1 + u ^ k.toReal)⁻¹ := by rfl

/-- At $u = 0$, `fermiDiracWeight 0` equals `HalfInt.posIndicator`. -/
@[simp, grind =] theorem fermiDiracWeight_zero (k : HalfInt) :
    fermiDiracWeight 0 k = HalfInt.posIndicator k := by rw [fermiDiracWeight_def, ite_eq_left rfl]

/-- For $u \ne 0$, `fermiDiracWeight u k = (1 + u ^ k.toReal)⁻¹`. -/
theorem fermiDiracWeight_of_ne_zero {u : ℝ} (hu : u ≠ 0) (k : HalfInt) :
    fermiDiracWeight u k = (1 + u ^ k.toReal)⁻¹ := by rw [fermiDiracWeight_def, ite_eq_right hu]

/-- Strict positivity of `fermiDiracWeight u k` whenever $0 < u$. -/
theorem fermiDiracWeight_pos {u : ℝ} (hu : 0 < u) (k : HalfInt) : 0 < fermiDiracWeight u k := by
  rw [fermiDiracWeight_of_ne_zero hu.ne']
  exact inv_pos.mpr (by linarith [Real.rpow_pos_of_pos hu k.toReal])

/-- Bounds `fermiDiracWeight u k ∈ [0, 1]` whenever $0 \le u$. -/
theorem fermiDiracWeight_mem_Icc {u : ℝ} (hu : 0 ≤ u) (k : HalfInt) :
    fermiDiracWeight u k ∈ Set.Icc (0 : ℝ) 1 := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · rw [fermiDiracWeight_zero]; exact HalfInt.posIndicator_mem_Icc k
  · rw [fermiDiracWeight_of_ne_zero hu_pos.ne']
    exact ⟨by positivity,
      inv_le_one_of_one_le₀ (by linarith [Real.rpow_pos_of_pos hu_pos k.toReal])⟩

/-- For $u \in [0, 1)$, `fermiDiracWeight u` satisfies `IsSummableNegWeight`. -/
theorem isSummableNegWeight_fermiDiracWeight {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    IsSummableNegWeight (fermiDiracWeight u) := by
  rw [isSummableNegWeight_iff]; refine ⟨fun k ↦ fermiDiracWeight_mem_Icc hu.1 k, ?_⟩
  rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
  · simp_rw [fermiDiracWeight_zero]; exact isSummableNegWeight_posIndicator.summable_neg
  · refine ((summable_geometric_of_lt_one hu.1 hu.2).mul_left (Real.sqrt u)).of_nonneg_of_le
      (fun m ↦ (fermiDiracWeight_pos hu_pos _).le) fun m ↦ ?_
    rw [fermiDiracWeight_of_ne_zero hu_pos.ne', show (⟨-(m : ℤ) - 1⟩ : HalfInt).toReal =
        -((m : ℝ) + 1 / 2) from by rw [HalfInt.toReal_def]; push_cast; ring,
      Real.rpow_neg hu_pos.le]
    have hpos : 0 < u ^ ((m : ℝ) + 1 / 2) := Real.rpow_pos_of_pos hu_pos _
    refine (inv_le_comm₀ (by positivity) hpos |>.mpr (by linarith)).trans_eq ?_
    rw [add_comm (m : ℝ) (1 / 2 : ℝ), Real.rpow_add hu_pos, ← Real.sqrt_eq_rpow, Real.rpow_natCast]

/-- Mode-by-mode Borodin scaling $t_k = (1 - u^k)^{-1} \tilde{t}_k$ of $\tilde{t}$. -/
noncomputable def borodinScaledParam (u : ℝ) (t_tilde : ParamSeq) : ParamSeq :=
  fun k : ℕ+ ↦ (1 - (u : ℂ) ^ (k : ℕ))⁻¹ * t_tilde k

/-- Definitional expansion of `borodinScaledParam`. -/
theorem borodinScaledParam_def (u : ℝ) (t_tilde : ParamSeq) :
    borodinScaledParam u t_tilde = fun k : ℕ+ ↦ (1 - (u : ℂ) ^ (k : ℕ))⁻¹ * t_tilde k := by rfl

/-- Pointwise evaluation of `borodinScaledParam`. -/
@[simp, grind =] theorem borodinScaledParam_apply (u : ℝ) (t_tilde : ParamSeq) (k : ℕ+) :
    borodinScaledParam u t_tilde k = (1 - (u : ℂ) ^ (k : ℕ))⁻¹ * t_tilde k := by rfl

/-- At $u = 0$, `borodinScaledParam 0 t_tilde` recovers `t_tilde`. -/
@[simp, grind =] theorem borodinScaledParam_zero (t_tilde : ParamSeq) :
    borodinScaledParam 0 t_tilde = t_tilde := by
  ext k; simp [borodinScaledParam_apply, k.ne_zero]

/-- Mode-by-mode scaling preserves analyticity at the same radius $R > 1$ for $u \in [0, 1)$. -/
theorem hasAnalyticRadius_borodinScaledParam {u R : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1)
    {t_tilde : ParamSeq} (ht : HasAnalyticRadius t_tilde R) :
    HasAnalyticRadius (borodinScaledParam u t_tilde) R := by
  rw [hasAnalyticRadius_def] at ht ⊢
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2; have hR0 : 0 ≤ R := by linarith [ht.1]
  refine ⟨ht.1, (ht.2.mul_left (1 - u)⁻¹).of_nonneg_of_le
    (fun k ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hR0 _)) fun k ↦ ?_⟩
  have hnorm_inv : ‖(1 - (u : ℂ) ^ (k : ℕ))⁻¹‖ ≤ (1 - u)⁻¹ := by
    rw [norm_inv, show (1 - (u : ℂ) ^ (k : ℕ)) = ((1 - u ^ (k : ℕ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_of_nonneg (by linarith [pow_le_of_le_one hu.1 hu.2.le k.ne_zero])]
    exact inv_anti₀ h1u (by linarith [pow_le_of_le_one hu.1 hu.2.le k.ne_zero])
  rw [borodinScaledParam_apply, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_right hnorm_inv (by positivity)

/-- Mode identity `scaleParam u (borodinScaledParam u t_tilde) + t_tilde = ...` on $[0, 1)$. -/
theorem scaleParam_borodinScaledParam_add {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1)
    (t_tilde : ParamSeq) :
    scaleParam (u : ℂ) (borodinScaledParam u t_tilde) + t_tilde = borodinScaledParam u t_tilde := by
  ext k; rw [Pi.add_apply, scaleParam_apply, borodinScaledParam_apply]
  have hne : 1 - (u : ℂ) ^ (k : ℕ) ≠ 0 := by
    rw [show (1 - (u : ℂ) ^ (k : ℕ)) = ((1 - u ^ (k : ℕ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_ne_zero]; linarith [(pow_le_of_le_one hu.1 hu.2.le k.ne_zero).trans_lt hu.2]
  field_simp [hne]; ring

private lemma hasAnalyticRadius_scaleParam_of_Ico {u R : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1)
    {t : ParamSeq} (ht : HasAnalyticRadius t R) : HasAnalyticRadius (scaleParam (u : ℂ) t) R := by
  rw [hasAnalyticRadius_def] at ht ⊢; have hR0 : 0 ≤ R := by linarith [ht.1]
  refine ⟨ht.1, ht.2.of_nonneg_of_le (fun k ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hR0 _))
    fun k ↦ ?_⟩
  rw [scaleParam_apply, norm_mul, norm_pow, Complex.norm_of_nonneg hu.1]
  simpa using mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ hu.1 hu.2.le)) (pow_nonneg hR0 _)

/-! ### 3. Grand-canonical Fock trace state and KMS property -/

/-- Grand-canonical Fock partition function $Z_{\mathrm{GC}}(u) := \sum_S u^{H_0(S)}$. -/
noncomputable def grandCanonZ (u : ℝ) : ℂ :=
  ∑' S : LaurentSeries.MayaState, (u : ℂ) ^ (mayaEnergy S : ℂ)

/-- Definitional expansion of `grandCanonZ`. -/
theorem grandCanonZ_def (u : ℝ) :
    grandCanonZ u = ∑' S : LaurentSeries.MayaState, (u : ℂ) ^ (mayaEnergy S : ℂ) := by rfl

private lemma rpow_mayaEnergy_mayaOfShiftedYoung {u : ℝ} (hu : 0 ≤ u) (c : ℤ)
    (μ : YoungDiagram) :
    u ^ mayaEnergy (mayaOfShiftedYoung c μ) = u ^ ((c : ℝ) ^ 2 / 2) * u ^ μ.card := by
  rw [meM]; rcases eq_or_lt_of_le hu with rfl | hu_pos
  · by_cases hc : c = 0
    · subst hc; by_cases hcard : μ.card = 0 <;> simp [hcard]
    · simp [Real.zero_rpow (by positivity : (c : ℝ) ^ 2 / 2 ≠ 0),
        Real.zero_rpow (by positivity : (μ.card : ℝ) + (c : ℝ) ^ 2 / 2 ≠ 0)]
  · rw [Real.rpow_add hu_pos, Real.rpow_natCast, mul_comm]

/-- Real summability $\sum_{S \in \Lambda(\mathbb{Z}')} u^{H_0(S)} < \infty$ for $u \in [0, 1)$. -/
theorem summable_rpow_mayaEnergy {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    Summable fun S : LaurentSeries.MayaState ↦ u ^ (mayaEnergy S) :=
  mayaStateEquivIntProdYoung.symm.summable_iff.mp <|
    ((summable_theta3 hu).mul_of_nonneg (summable_pow_card_youngDiagram hu.1 hu.2)
      (fun _ ↦ Real.rpow_nonneg hu.1 _) (fun _ ↦ pow_nonneg hu.1 _)).congr fun p ↦ by
        simp only [Function.comp_apply, eSymm]
        exact (rpow_mayaEnergy_mayaOfShiftedYoung hu.1 p.1 p.2).symm

/-- Complex summability $\sum_S (u : \mathbb{C})^{H_0(S)} < \infty$ for $u \in [0, 1)$. -/
theorem summable_cpow_mayaEnergy {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    Summable fun S : LaurentSeries.MayaState ↦ (u : ℂ) ^ (mayaEnergy S : ℂ) :=
  (Complex.ofRealCLM.summable (summable_rpow_mayaEnergy hu)).congr fun S ↦
    Complex.ofReal_cpow hu.1 (mayaEnergy S)

/-- Factorization $Z_{\mathrm{GC}}(u) = \theta_3(1, u) \sum_{\mu} u^{|\mu|}$ for $u \in [0, 1)$. -/
theorem grandCanonZ_eq_theta3_mul_partition {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    grandCanonZ u = (theta3 u : ℂ) * ∑' μ : YoungDiagram, (u : ℂ) ^ μ.card := by
  rw [grandCanonZ_def, ← mayaStateEquivIntProdYoung.symm.tsum_eq, theta3_def, Complex.ofReal_tsum,
    tsum_mul_tsum_of_summable_norm
      ((Complex.ofRealCLM.summable (summable_theta3 hu)).congr fun _ ↦ by simp).norm
      ((Complex.ofRealCLM.summable (summable_pow_card_youngDiagram hu.1 hu.2)).congr
        fun μ ↦ by simp [Complex.ofReal_pow]).norm]
  exact tsum_congr fun p ↦ by
    simp only [eSymm, ← Complex.ofReal_cpow hu.1, rpow_mayaEnergy_mayaOfShiftedYoung hu.1 p.1 p.2,
      Complex.ofReal_mul, Complex.ofReal_pow]

/-- At $u = 0$, `grandCanonZ 0 = 1`. -/
@[simp, grind =] theorem grandCanonZ_zero : grandCanonZ 0 = 1 := by
  rw [grandCanonZ_eq_theta3_mul_partition ⟨le_rfl, zero_lt_one⟩, theta3_zero, Complex.ofReal_one,
    one_mul, tsum_eq_single (⊥ : YoungDiagram)]
  · rw [show (⊥ : YoungDiagram).card = 0 from rfl, pow_zero]
  · intro μ hμ; simp [zero_pow (fun h ↦
      hμ (YoungDiagram.ext (by simpa using Finset.card_eq_zero.mp h)))]

private lemma grandCanonZ_eq_ofReal_tsum {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    grandCanonZ u = ((∑' S : LaurentSeries.MayaState, u ^ (mayaEnergy S) : ℝ) : ℂ) := by
  rw [grandCanonZ_def, Complex.ofReal_tsum]
  exact tsum_congr fun S ↦ (Complex.ofReal_cpow hu.1 (mayaEnergy S)).symm
private lemma one_le_tsum_rpow_mayaEnergy {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    1 ≤ ∑' S : LaurentSeries.MayaState, u ^ (mayaEnergy S) :=
  (by rw [mayaEnergy_chargeVacuum]; simp : (1 : ℝ) = u ^ mayaEnergy (chargeVacuum 0)) ▸
    (summable_rpow_mayaEnergy hu).le_tsum (chargeVacuum 0) fun _ _ ↦ Real.rpow_nonneg hu.1 _

/-- Non-vanishing of `grandCanonZ u` for all $u \in [0, 1)$. -/
theorem grandCanonZ_ne_zero {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) : grandCanonZ u ≠ 0 := by
  rw [grandCanonZ_eq_ofReal_tsum hu, ne_eq, Complex.ofReal_eq_zero]
  linarith [one_le_tsum_rpow_mayaEnergy hu]

private lemma norm_fockPairing_basis_le (T : WedgeHilbert →L[ℂ] WedgeHilbert)
    (S : LaurentSeries.MayaState) : ‖fockPairing (T (wedgeBasis S)) (wedgeBasis S)‖ ≤ ‖T‖ := by
  have hv : ‖wedgeBasis S‖ = 1 := by
    rw [← wedgeHilbertBasis_apply]; exact wedgeHilbertBasis.orthonormal.1 S
  exact (norm_fockPairing_le (T (wedgeBasis S)) (wedgeBasis S)).trans <| by
    simpa [hv] using mul_le_mul_of_nonneg_right (T.le_opNorm (wedgeBasis S))
      (norm_nonneg (wedgeBasis S))
private lemma summable_grandCanonTerm {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1)
    (T : WedgeHilbert →L[ℂ] WedgeHilbert) :
    Summable fun S : LaurentSeries.MayaState ↦
      (u : ℂ) ^ (mayaEnergy S : ℂ) * fockPairing (T (wedgeBasis S)) (wedgeBasis S) := by
  refine .of_norm (((summable_rpow_mayaEnergy hu).mul_right ‖T‖).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun S ↦ ?_)
  rw [norm_mul, ← Complex.ofReal_cpow hu.1, Complex.norm_of_nonneg (Real.rpow_nonneg hu.1 _)]
  exact mul_le_mul_of_nonneg_left (norm_fockPairing_basis_le T S) (Real.rpow_nonneg hu.1 _)

/-- Grand-canonical Fock trace state $\omega_u(T)$ on bounded operators of `WedgeHilbert`. -/
noncomputable def grandCanonExpectCLM {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    (WedgeHilbert →L[ℂ] WedgeHilbert) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun T ↦ (grandCanonZ u)⁻¹ * ∑' S : LaurentSeries.MayaState,
        (u : ℂ) ^ (mayaEnergy S : ℂ) * fockPairing (T (wedgeBasis S)) (wedgeBasis S)
      map_add' := fun T₁ T₂ ↦ by simp only [add_apply, fp_add_l, mul_add]; rw [
        (summable_grandCanonTerm hu T₁).tsum_add (summable_grandCanonTerm hu T₂), mul_add]
      map_smul' := fun c T ↦ by
        simp only [smul_apply, fp_smul_l, RingHom.id_apply, smul_eq_mul]
        rw [tsum_congr fun _ ↦ mul_left_comm _ c _, tsum_mul_left, mul_left_comm] }
    1 fun T ↦ by
      rw [one_mul]; set Zr : ℝ := ∑' S : LaurentSeries.MayaState, u ^ (mayaEnergy S)
      have hZr_pos : 0 < Zr := lt_of_lt_of_le zero_lt_one (one_le_tsum_rpow_mayaEnergy hu)
      have hs := (summable_grandCanonTerm hu T).norm
      have hsum_le : ‖∑' S : LaurentSeries.MayaState, (u : ℂ) ^ (mayaEnergy S : ℂ) *
          fockPairing (T (wedgeBasis S)) (wedgeBasis S)‖ ≤ Zr * ‖T‖ := by
        refine (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum (fun S ↦ ?_)
          ((summable_rpow_mayaEnergy hu).mul_right ‖T‖)).trans_eq tsum_mul_right)
        rw [norm_mul, ← Complex.ofReal_cpow hu.1, Complex.norm_of_nonneg (Real.rpow_nonneg hu.1 _)]
        exact mul_le_mul_of_nonneg_left (norm_fockPairing_basis_le T S) (Real.rpow_nonneg hu.1 _)
      change ‖(grandCanonZ u)⁻¹ * _‖ ≤ ‖T‖
      rw [norm_mul, norm_inv, grandCanonZ_eq_ofReal_tsum hu, Complex.norm_of_nonneg hZr_pos.le]
      exact (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hZr_pos.le)).trans_eq
        (by rw [← mul_assoc, inv_mul_cancel₀ hZr_pos.ne', one_mul])

/-- Evaluation formula for `grandCanonExpectCLM`. -/
theorem grandCanonExpectCLM_apply {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1)
    (T : WedgeHilbert →L[ℂ] WedgeHilbert) :
    grandCanonExpectCLM hu T = (grandCanonZ u)⁻¹ * ∑' S : LaurentSeries.MayaState,
      (u : ℂ) ^ (mayaEnergy S : ℂ) * fockPairing (T (wedgeBasis S)) (wedgeBasis S) := by rfl

/-- Operator-norm bound `‖grandCanonExpectCLM hu‖ ≤ 1`. -/
theorem norm_grandCanonExpectCLM_le {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    ‖grandCanonExpectCLM hu‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- At $u = 0$, `grandCanonExpectCLM` equals `vacuumExpectCLM`. -/
theorem grandCanonExpectCLM_zero (hu : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1) :
    grandCanonExpectCLM hu = vacuumExpectCLM := by
  ext T; rw [grandCanonExpectCLM_apply, grandCanonZ_zero, inv_one, one_mul,
    tsum_eq_single (chargeVacuum 0)]
  · rw [mayaEnergy_chargeVacuum]; simp [vacuumExpectCLM_apply, vacuumVec_def]
  · intro S hS; obtain ⟨c, μ, rfl⟩ := eqMaya S
    have hE_pos : 0 < mayaEnergy (mayaOfShiftedYoung c μ) := by
      rw [meM]; by_cases hc : c = 0
      · subst hc; have hμ : μ ≠ ⊥ := fun h ↦ hS (by subst h; simp)
        have : 0 < μ.card := Nat.pos_of_ne_zero fun h ↦
          hμ (YoungDiagram.ext (by simpa using Finset.card_eq_zero.mp h))
        positivity
      · positivity
    rw [Complex.ofReal_zero, Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hE_pos.ne'), zero_mul]

/-- The grand-canonical state `grandCanonExpectCLM hu` is a quasi-free KMS state with
Fermi--Dirac weight `fermiDiracWeight u`. -/
theorem isQuasiFreeKMS_grandCanonExpectCLM {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    IsQuasiFreeKMS (grandCanonExpectCLM hu) (fun k ↦ (fermiDiracWeight u k : ℂ)) := by
  rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
  · rw [grandCanonExpectCLM_zero hu]
    simpa only [fermiDiracWeight_zero] using isQuasiFreeKMS_vacuumExpectCLM
  · rw [isQuasiFreeKMS_iff]; refine ⟨?_, ⟨1, fun k ↦ ?_⟩, fun k Y ↦ ?_⟩
    · rw [grandCanonExpectCLM_apply, tsum_congr fun S ↦ by
          rw [one_apply_eq_self, fockPairing_wedgeBasis_right, wedgeBasis_apply, ite_eq_left rfl,
            mul_one], ← grandCanonZ_def, inv_mul_cancel₀ (grandCanonZ_ne_zero hu)]
    · have hm := fermiDiracWeight_mem_Icc hu.1 k; simpa [Real.norm_of_nonneg hm.1] using hm.2
    · rw [map_add]; simp_rw [grandCanonExpectCLM_apply]
      let m := halfIntToSite (-k)
      let f : LaurentSeries.MayaState → ℂ := fun S ↦ (u : ℂ) ^ (mayaEnergy S : ℂ) *
        fockPairing ((Y * psiCLM (-k)) (wedgeBasis S)) (wedgeBasis S)
      let g : LaurentSeries.MayaState → ℂ := fun S' ↦ (u : ℂ) ^ (mayaEnergy S' : ℂ) *
        fockPairing ((psiCLM (-k) * Y) (wedgeBasis S')) (wedgeBasis S')
      let s : Set LaurentSeries.MayaState := {S | S.occ m = false}
      let t : Set LaurentSeries.MayaState := {S' | S'.occ m = true}
      have hf0 S (h : S ∉ s) : f S = 0 := by
        dsimp only [f]; change (u : ℂ) ^ _ * fockPairing (Y (psiCLM (-k) (wedgeBasis S))) _ = 0
        rw [psiCLM_wedgeBasis, ite_eq_right (by rwa [mayaMem_def]), map_zero, fockPairing_def]; simp
      have hg0 S' (h : S' ∉ t) : g S' = 0 := by
        dsimp only [g]; change (u : ℂ) ^ _ * fockPairing (psiCLM (-k) (Y (wedgeBasis S'))) _ = 0
        rw [fockPairing_psiCLM_left, psiStarCLM_wedgeBasis, ite_eq_right (by rwa [mayaMem_def]),
          fockPairing_def]; simp
      let e : s ≃ t := ⟨fun S ↦ ⟨S.1.insertSite m, S.1.occ_insertSite_self m⟩,
        fun S' ↦ ⟨S'.1.eraseSite m, S'.1.occ_eraseSite_self m⟩,
        fun S ↦ Subtype.ext (S.1.eraseSite_insertSite_of_occ_eq_false S.2),
        fun S' ↦ Subtype.ext (S'.1.insertSite_eraseSite_of_occ S'.2)⟩
      have hratio : (∑' S, f S) = (u : ℂ) ^ (k.toReal : ℂ) * ∑' S', g S' := by
        rw [tsum_subtype_of_compl_zero s f hf0, tsum_subtype_of_compl_zero t g hg0, ← tsum_mul_left,
          ← e.tsum_eq (fun S' ↦ (u : ℂ) ^ (k.toReal : ℂ) * g S'.1)]
        refine tsum_congr fun S ↦ ?_; change f S.1 = (u : ℂ) ^ (k.toReal : ℂ) * g (S.1.insertSite m)
        have hE : mayaEnergy S.1 = mayaEnergy (S.1.insertSite m) + k.toReal := by
          have hi := mayaEnergy_insertSite S.2; dsimp only [m] at hi
          rw [halfIntToSite.symm_apply_apply, HalfInt.neg_toReal] at hi; linarith
        have hpow : (u : ℂ) ^ (mayaEnergy S.1 : ℂ) =
            (u : ℂ) ^ (k.toReal : ℂ) * (u : ℂ) ^ (mayaEnergy (S.1.insertSite m) : ℂ) := by
          rw [← Complex.ofReal_cpow hu.1, ← Complex.ofReal_cpow hu.1, ← Complex.ofReal_cpow hu.1,
            hE, add_comm (mayaEnergy _), Real.rpow_add hu_pos, Complex.ofReal_mul]
        have hfp : fockPairing ((Y * psiCLM (-k)) (wedgeBasis S.1)) (wedgeBasis S.1) =
            fockPairing ((psiCLM (-k) * Y) (wedgeBasis (S.1.insertSite m)))
              (wedgeBasis (S.1.insertSite m)) := by
          change fockPairing (Y (psiCLM (-k) (wedgeBasis S.1))) (wedgeBasis S.1) =
            fockPairing (psiCLM (-k) (Y (wedgeBasis (S.1.insertSite m)))) _
          rw [psiCLM_wedgeBasis, ite_eq_left (by rw [mayaMem_def]; exact S.2), map_smul, fp_smul_l,
            fockPairing_psiCLM_left, psiStarCLM_wedgeBasis, mayaMem_def,
            S.1.occ_insertSite_self m, ite_eq_left rfl, fp_smul_r,
            S.1.eraseSite_insertSite_of_occ_eq_false S.2, S.1.countLt_insertSite_of_le le_rfl]
        dsimp only [f, g]; rw [hpow, hfp]; ring
      change (grandCanonZ u)⁻¹ * ∑' S', g S' = (fermiDiracWeight u k : ℂ) *
        ((grandCanonZ u)⁻¹ * ∑' S', g S' + (grandCanonZ u)⁻¹ * ∑' S, f S)
      have hdenom : 1 + (u : ℂ) ^ (k.toReal : ℂ) ≠ 0 := by
        rw [← Complex.ofReal_cpow hu.1, ← Complex.ofReal_one, ← Complex.ofReal_add, ne_eq,
          Complex.ofReal_eq_zero]; linarith [Real.rpow_pos_of_pos hu_pos k.toReal]
      rw [← mul_add, hratio, ← one_add_mul, fermiDiracWeight_of_ne_zero hu_pos.ne',
        show ((((1 + u ^ k.toReal)⁻¹ : ℝ) : ℂ)) = (1 + (u : ℂ) ^ (k.toReal : ℂ))⁻¹ from by
          simp [Complex.ofReal_cpow hu.1]]
      field_simp [hdenom]

/-! ### 4. Cyclic trace / skew-Cauchy reduction and Borodin's theorem (`thm:borodin`) -/

private lemma exists_sum_subdiagrams_norm_skewSchurSpec_mul_pow_le {t : ParamSeq} {R ρ ρ' : ℝ}
    (ht : HasAnalyticRadius t R) (hρ1 : 1 < ρ) (hρ'1 : 1 ≤ ρ') (hρ'lt : ρ' < ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ μ : YoungDiagram,
      (∑ κ ∈ μ.subdiagrams, ‖skewSchurSpec κ μ t‖ * ρ' ^ κ.card) ≤ C * ρ ^ μ.card := by
  have hρ0 : 0 < ρ := by linarith
  let q := ρ' / ρ; have hq0 : 0 ≤ q := div_nonneg (by linarith) hρ0.le
  have hq1 : q < 1 := (div_lt_one hρ0).mpr hρ'lt
  let ts := scaleParam (ρ⁻¹ : ℂ) t
  have hts_rad : HasAnalyticRadius ts (R * ρ) := by
    rw [hasAnalyticRadius_def] at ht ⊢; refine ⟨by nlinarith [ht.1, hρ1], ht.2.congr fun n ↦ ?_⟩
    dsimp only [ts]; rw [scaleParam_apply, norm_mul, norm_pow, norm_inv,
      Complex.norm_of_nonneg hρ0.le, mul_pow, inv_pow]; field_simp [pow_ne_zero _ hρ0.ne']
  have hdn ν : 0 ≤ diagSkewSum q ts ν := by
    rw [diagSkewSum_def]; exact sum_nonneg fun _ _ ↦ by positivity
  let D := ∑' ν : YoungDiagram, diagSkewSum q ts ν
  let C := (D + ∑' lam : YoungDiagram, q ^ lam.card) / 2
  have hD μ : diagSkewSum q ts μ ≤ D :=
    (summable_diagSkewSum hq0 hq1 hts_rad).le_tsum μ fun ν _ ↦ hdn ν
  refine ⟨C, by have : 0 ≤ D := tsum_nonneg hdn; have : 0 ≤ ∑' l : YoungDiagram, q ^ l.card :=
      tsum_nonneg fun _ ↦ pow_nonneg hq0 _; dsimp [C]; linarith, fun μ ↦ ?_⟩
  have hterm κ (hκ : κ ∈ μ.subdiagrams) : 2 * (‖skewSchurSpec κ μ t‖ * ρ' ^ κ.card) ≤
      ρ ^ μ.card * (q ^ κ.card * ‖skewSchurSpec κ μ ts‖ ^ 2 + q ^ κ.card) := by
    have hpow : ρ ^ (μ.card - κ.card) * ρ' ^ κ.card = ρ ^ μ.card * q ^ κ.card := by
      dsimp [q]; rw [div_pow]; field_simp [pow_ne_zero _ hρ0.ne']
      rw [← pow_add, Nat.sub_add_cancel (card_le_card (YoungDiagram.mem_subdiagrams.mp hκ))]
    have hscale : ‖skewSchurSpec κ μ t‖ = ρ ^ (μ.card - κ.card) * ‖skewSchurSpec κ μ ts‖ := by
      rw [skewSchurSpec_scaleParam, norm_mul, norm_pow, norm_inv, Complex.norm_of_nonneg hρ0.le,
        inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hρ0.ne'), one_mul]
    have h2 := two_mul_le_add_sq ((Real.sqrt q) ^ κ.card * ‖skewSchurSpec κ μ ts‖)
      ((Real.sqrt q) ^ κ.card)
    rw [mul_pow, ← pow_mul, mul_comm κ.card 2, pow_mul, Real.sq_sqrt hq0] at h2
    have hqle : 2 * (q ^ κ.card * ‖skewSchurSpec κ μ ts‖) ≤
        q ^ κ.card * ‖skewSchurSpec κ μ ts‖ ^ 2 + q ^ κ.card :=
      (le_of_eq (by rw [mul_assoc 2, mul_right_comm, ← mul_pow, Real.mul_self_sqrt hq0])).trans h2
    calc 2 * (‖skewSchurSpec κ μ t‖ * ρ' ^ κ.card)
        = ρ ^ μ.card * (2 * (q ^ κ.card * ‖skewSchurSpec κ μ ts‖)) := by
          rw [hscale]; linear_combination (2 * ‖skewSchurSpec κ μ ts‖) * hpow
      _ ≤ _ := mul_le_mul_of_nonneg_left hqle (pow_nonneg hρ0.le _)
  have hsum_le := (summable_pow_card_youngDiagram hq0 hq1).sum_le_tsum μ.subdiagrams
    fun _ _ ↦ pow_nonneg hq0 _
  have h2le : 2 * ∑ κ ∈ μ.subdiagrams, ‖skewSchurSpec κ μ t‖ * ρ' ^ κ.card ≤ ρ ^ μ.card * (2 * C) :=
    calc _ = ∑ κ ∈ μ.subdiagrams, 2 * (‖skewSchurSpec κ μ t‖ * ρ' ^ κ.card) := mul_sum ..
      _ ≤ ∑ κ ∈ μ.subdiagrams, ρ ^ μ.card * (q ^ κ.card * ‖skewSchurSpec κ μ ts‖ ^ 2 +
            q ^ κ.card) := sum_le_sum hterm
      _ = ρ ^ μ.card * (diagSkewSum q ts μ + ∑ κ ∈ μ.subdiagrams, q ^ κ.card) := by
          rw [← mul_sum, sum_add_distrib, diagSkewSum_def]
      _ ≤ ρ ^ μ.card * (2 * C) :=
          mul_le_mul_of_nonneg_left (by dsimp [C]; linarith [hD μ]) (pow_nonneg hρ0.le _)
  linarith

private lemma pow_mul_skewSchurSpec_neg (r : ℂ) (κ μ : YoungDiagram) (t : ParamSeq) :
    r ^ μ.card * skewSchurSpec κ μ (-t) = r ^ κ.card * skewSchurSpec κ μ (-scaleParam r t) := by
  by_cases hle : κ ≤ μ
  · rw [← show scaleParam r (-t) = -scaleParam r t from by ext k; simp [scaleParam_apply],
      skewSchurSpec_scaleParam, ← mul_assoc, ← pow_add,
      Nat.add_sub_cancel' (card_le_card (YoungDiagram.cells_subset_iff.mpr hle))]
  · simp [skewSchurSpec_eq_zero_of_not_le hle]

private lemma fockPairing_occProjFin_gammaMinusBasis_eval {t t' : ParamSeq} {R₁ R₂ : ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂)
    (c : ℤ) (κ ν : YoungDiagram) (m : ℕ) (x : Fin m → HalfInt) :
    fockPairing (occProjFin m x (gammaMinusBasis t' (mayaOfShiftedYoung c κ)))
        (gammaMinusBasis t (mayaOfShiftedYoung c ν)) =
      ∑' lam : YoungDiagram, if Set.range x ⊆ shiftedSchurConfig c lam then
        skewSchurSpec κ lam t' * skewSchurSpec ν lam t else 0 := by
  rw [fockPairing_def, ← mayaStateEquivIntProdYoung.symm.tsum_eq]
  refine (tsum_congr fun ⟨c', lam⟩ ↦ ?_).trans (tsum_fst c _)
  rw [eSymm, occProjFin_apply_eval, gammaMinusBasis_mayaOfShiftedYoung_eval ht',
    gammaMinusBasis_mayaOfShiftedYoung_eval ht]
  by_cases hc : c = c'
  · subst hc; dsimp only; rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl]
    have hiff : (∀ i, mayaMem (mayaOfShiftedYoung c lam) (x i) = true) ↔
        Set.range x ⊆ shiftedSchurConfig c lam := by
      simp_rw [mayaMem_mayaOfShiftedYoung_iff]; exact Set.range_subset_iff.symm
    by_cases hx : Set.range x ⊆ shiftedSchurConfig c lam
    · rw [ite_eq_left hx, ite_eq_left (hiff.mpr hx)]
    · rw [ite_eq_right hx, ite_eq_right (mt hiff.mp hx), zero_mul]
  · simp [hc]

private abbrev BorodinFourTuple := YoungDiagram × (YoungDiagram × YoungDiagram) × YoungDiagram

private lemma summable_borodin_fourFold_norm {u R₁ R₂ : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1)
    {t t' : ParamSeq} (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂) :
    Summable fun q : BorodinFourTuple ↦
      u ^ q.1.card * ‖skewSchurSpec q.2.1.1 q.1 (-t)‖ * ‖skewSchurSpec q.2.1.2 q.1 (-t')‖ *
        ‖skewSchurSpec q.2.1.1 q.2.2 t'‖ * ‖skewSchurSpec q.2.1.2 q.2.2 t‖ := by
  let G : BorodinFourTuple → ℝ := fun q ↦ u ^ q.1.card * ‖skewSchurSpec q.2.1.1 q.1 (-t)‖ *
    ‖skewSchurSpec q.2.1.2 q.1 (-t')‖ * ‖skewSchurSpec q.2.1.1 q.2.2 t'‖ *
    ‖skewSchurSpec q.2.1.2 q.2.2 t‖
  have hu0 : 0 ≤ u := hu.1; have hG0 : ∀ q, 0 ≤ G q := fun q ↦ by dsimp [G]; positivity
  let ρ₁ : ℝ := if u = 0 then 2 else Real.sqrt ((1 + u⁻¹) / 2)
  have hρ₁_gt : 1 < ρ₁ := by
    by_cases hu0' : u = 0
    · simp [ρ₁, hu0']
    · have := (one_lt_inv₀ (lt_of_le_of_ne hu0 (Ne.symm hu0'))).mpr hu.2
      dsimp [ρ₁]; rw [ite_eq_right hu0']; exact (Real.lt_sqrt zero_le_one).mpr (by linarith)
  have hurho : u * ρ₁ ^ 2 < 1 := by
    by_cases hu0' : u = 0
    · simp [hu0']
    · have hu_pos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu0')
      dsimp [ρ₁]; rw [ite_eq_right hu0', Real.sq_sqrt (by positivity),
        show u * ((1 + u⁻¹) / 2) = (u + 1) / 2 by field_simp [hu_pos.ne']]; linarith [hu.2]
  let ρ₀ : ℝ := (1 + min ρ₁ (min R₁ R₂)) / 2
  have hρ₀_gt : 1 < ρ₀ := by dsimp [ρ₀]; linarith [lt_min hρ₁_gt (lt_min ht.1 ht'.1)]
  have hρ₀_lt_ρ₁ : ρ₀ < ρ₁ :=
    lt_of_lt_of_le (by dsimp [ρ₀]; linarith [lt_min hρ₁_gt (lt_min ht.1 ht'.1)])
      (min_le_left ρ₁ (min R₁ R₂))
  obtain ⟨M₁, hM₁0, hM₁⟩ := exists_tsum_norm_skewSchurSpec_mul_pow_le ht' hρ₀_gt le_rfl
    (lt_min ((Real.lt_sqrt zero_le_one).mpr (by simpa using hρ₀_gt)) ht'.1)
  obtain ⟨M₂, hM₂0, hM₂⟩ := exists_tsum_norm_skewSchurSpec_mul_pow_le ht hρ₀_gt le_rfl
    (lt_min ((Real.lt_sqrt zero_le_one).mpr (by simpa using hρ₀_gt)) ht.1)
  obtain ⟨C₁, _, hC₁⟩ := exists_sum_subdiagrams_norm_skewSchurSpec_mul_pow_le
    (hasAnalyticRadius_neg ht) hρ₁_gt hρ₀_gt.le hρ₀_lt_ρ₁
  obtain ⟨C₂, _, hC₂⟩ := exists_sum_subdiagrams_norm_skewSchurSpec_mul_pow_le
    (hasAnalyticRadius_neg ht') hρ₁_gt hρ₀_gt.le hρ₀_lt_ρ₁
  have hG_off (μ κ ν : YoungDiagram) (h : (κ, ν) ∉ μ.subdiagrams ×ˢ μ.subdiagrams) (lam) :
      G (μ, ((κ, ν), lam)) = 0 := by
    rw [Finset.mem_product, not_and_or] at h; dsimp [G]
    rcases h with hκ | hν <;> simp [skew_zero_of_nmem (by assumption)]
  have hfib_sum (μ : YoungDiagram) :
      Summable fun r : (YoungDiagram × YoungDiagram) × YoungDiagram ↦ G (μ, r) :=
    (summable_prod_of_nonneg fun _ ↦ hG0 _).mpr ⟨fun ⟨κ, ν⟩ ↦
      ((summable_norm_skewSchurSpec_mul ht' ht κ ν).mul_left
        (u ^ μ.card * ‖skewSchurSpec κ μ (-t)‖ * ‖skewSchurSpec ν μ (-t')‖)).congr
        fun _ ↦ by dsimp [G]; ring,
      summable_of_ne_finset_zero (s := μ.subdiagrams ×ˢ μ.subdiagrams)
        fun ⟨κ, ν⟩ h ↦ by simp [hG_off μ κ ν h]⟩
  have hcol_le (μ : YoungDiagram) :
      (∑' r : (YoungDiagram × YoungDiagram) × YoungDiagram, G (μ, r)) ≤
        (M₁ * M₂ * C₁ * C₂) * (u * ρ₁ ^ 2) ^ μ.card := by
    rw [(hfib_sum μ).tsum_prod, tsum_eq_sum (s := μ.subdiagrams ×ˢ μ.subdiagrams)
      fun ⟨κ, ν⟩ h ↦ by simp [hG_off μ κ ν h]]
    have hterm_le (κ ν : YoungDiagram) : (∑' lam : YoungDiagram, G (μ, ((κ, ν), lam))) ≤
        u ^ μ.card * (M₁ * ‖skewSchurSpec κ μ (-t)‖ * ρ₀ ^ κ.card) *
          (M₂ * ‖skewSchurSpec ν μ (-t')‖ * ρ₀ ^ ν.card) := by
      have hs1 : Summable fun lam ↦ ‖skewSchurSpec κ lam t'‖ := by
        simpa using summable_norm_skewSchurSpec_mul_pow ht' le_rfl ht'.1 κ
      have hs2 : Summable fun lam ↦ ‖skewSchurSpec ν lam t‖ := by
        simpa using summable_norm_skewSchurSpec_mul_pow ht le_rfl ht.1 ν
      have hlam_le : (∑' lam, ‖skewSchurSpec κ lam t'‖ * ‖skewSchurSpec ν lam t‖) ≤
          (∑' lam, ‖skewSchurSpec κ lam t'‖) * (∑' lam, ‖skewSchurSpec ν lam t‖) := by
        rw [← tsum_mul_left]
        exact (summable_norm_skewSchurSpec_mul ht' ht κ ν).tsum_le_tsum (fun lam ↦
          mul_le_mul_of_nonneg_right (hs1.le_tsum lam fun _ _ ↦ norm_nonneg _) (norm_nonneg _))
          (hs2.mul_left _)
      have hM12 := hlam_le.trans (mul_le_mul (by simpa using hM₁ κ) (by simpa using hM₂ ν)
        (tsum_nonneg fun _ ↦ norm_nonneg _) (mul_nonneg hM₁0 (pow_nonneg (by linarith) _)))
      rw [show (∑' lam, G (μ, ((κ, ν), lam))) = u ^ μ.card * ‖skewSchurSpec κ μ (-t)‖ *
          ‖skewSchurSpec ν μ (-t')‖ * ∑' lam, ‖skewSchurSpec κ lam t'‖ * ‖skewSchurSpec ν lam t‖
          from by rw [← tsum_mul_left]; exact tsum_congr fun lam ↦ by dsimp [G]; ring]
      exact (mul_le_mul_of_nonneg_left hM12 (by positivity)).trans_eq (by ring)
    calc ∑ p ∈ μ.subdiagrams ×ˢ μ.subdiagrams, ∑' lam, G (μ, ((p.1, p.2), lam))
        ≤ ∑ p ∈ μ.subdiagrams ×ˢ μ.subdiagrams, u ^ μ.card * (M₁ * ‖skewSchurSpec p.1 μ (-t)‖ *
            ρ₀ ^ p.1.card) * (M₂ * ‖skewSchurSpec p.2 μ (-t')‖ * ρ₀ ^ p.2.card) :=
          Finset.sum_le_sum fun p _ ↦ hterm_le p.1 p.2
      _ = u ^ μ.card * ((M₁ * ∑ κ ∈ μ.subdiagrams, ‖skewSchurSpec κ μ (-t)‖ * ρ₀ ^ κ.card) *
            (M₂ * ∑ ν ∈ μ.subdiagrams, ‖skewSchurSpec ν μ (-t')‖ * ρ₀ ^ ν.card)) := by
          rw [Finset.sum_product]; simp only [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun κ _ ↦ Finset.sum_congr rfl fun ν _ ↦ by ring
      _ ≤ u ^ μ.card * ((M₁ * (C₁ * ρ₁ ^ μ.card)) * (M₂ * (C₂ * ρ₁ ^ μ.card))) := by
          gcongr; exacts [hC₁ μ, hC₂ μ]
      _ = (M₁ * M₂ * C₁ * C₂) * (u * ρ₁ ^ 2) ^ μ.card := by
          rw [mul_pow, ← pow_mul, two_mul, pow_add]; ring
  exact (summable_prod_of_nonneg hG0).mpr ⟨hfib_sum,
    ((summable_pow_card_youngDiagram (mul_nonneg hu0 (sq_nonneg ρ₁)) hurho).mul_left
      (M₁ * M₂ * C₁ * C₂)).of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ hG0 _) hcol_le⟩

private lemma fixedCharge_cyclic_trace {u R₁ R₂ : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1)
    {t_tilde t_tilde' : ParamSeq} (ht : HasAnalyticRadius t_tilde R₁)
    (ht' : HasAnalyticRadius t_tilde' R₂) (c : ℤ) (m : ℕ) (x : Fin m → HalfInt) :
    zPartFn (borodinScaledParam u t_tilde) (borodinScaledParam u t_tilde') *
        ∑' μ : YoungDiagram, (u : ℂ) ^ μ.card *
          fockPairing (dressedOccFin (borodinScaledParam u t_tilde)
            (borodinScaledParam u t_tilde') m x (wedgeBasis (mayaOfShiftedYoung c μ)))
            (wedgeBasis (mayaOfShiftedYoung c μ)) =
      zPartFn (scaleParam (u : ℂ) (borodinScaledParam u t_tilde)) (borodinScaledParam u t_tilde') *
        ∑' lam : YoungDiagram, if Set.range x ⊆ shiftedSchurConfig c lam then
          finiteTempUnnormWeight u t_tilde t_tilde' lam else 0 := by
  let t := borodinScaledParam u t_tilde; let t' := borodinScaledParam u t_tilde'
  have hu0 : 0 ≤ u := hu.1; have ht_sc := hasAnalyticRadius_borodinScaledParam hu ht
  have ht'_sc := hasAnalyticRadius_borodinScaledParam hu ht'
  have hsu := hasAnalyticRadius_scaleParam_of_Ico hu ht_sc
  let F : BorodinFourTuple → ℂ := fun q ↦ if Set.range x ⊆ shiftedSchurConfig c q.2.2 then
    (u : ℂ) ^ q.1.card * skewSchurSpec q.2.1.1 q.1 (-t) * skewSchurSpec q.2.1.2 q.1 (-t') *
      skewSchurSpec q.2.1.1 q.2.2 t' * skewSchurSpec q.2.1.2 q.2.2 t else 0
  have hF_summ : Summable F := .of_norm <|
    (summable_borodin_fourFold_norm hu ht_sc ht'_sc).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun q ↦ by
        dsimp only [F]; split_ifs
        · simp only [norm_mul, norm_pow, Complex.norm_of_nonneg hu0]; exact le_rfl
        · simp only [norm_zero]; positivity
  have hLHS : (∑' q, F q) = zPartFn t t' * ∑' μ : YoungDiagram, (u : ℂ) ^ μ.card *
      fockPairing (dressedOccFin t t' m x (wedgeBasis (mayaOfShiftedYoung c μ)))
        (wedgeBasis (mayaOfShiftedYoung c μ)) := by
    rw [hF_summ.tsum_prod, ← tsum_mul_left]; refine tsum_congr fun μ ↦ ?_
    have hμ_summ : Summable fun r : (YoungDiagram × YoungDiagram) × YoungDiagram ↦ F (μ, r) :=
      hF_summ.comp_injective (Prod.mk_right_injective μ)
    rw [hμ_summ.tsum_prod, tsum_eq_sum (s := μ.subdiagrams ×ˢ μ.subdiagrams) fun ⟨κ, ν⟩ h ↦ by
      rw [Finset.mem_product, not_and_or] at h
      simp [show ∀ lam, F (μ, ((κ, ν), lam)) = 0 from fun _ ↦ by
        dsimp [F]; rcases h with hκ | hν <;> simp [skew_zero_of_nmem (by assumption)]]]
    have hlam_eq (κ ν : YoungDiagram) : (∑' lam, F (μ, ((κ, ν), lam))) =
        (u : ℂ) ^ μ.card * skewSchurSpec κ μ (-t) * skewSchurSpec ν μ (-t') * fockPairing
          (occProjFin m x (gammaMinusBasis t' (mayaOfShiftedYoung c κ)))
          (gammaMinusBasis t (mayaOfShiftedYoung c ν)) := by
      rw [fockPairing_occProjFin_gammaMinusBasis_eval ht_sc ht'_sc, ← tsum_mul_left]
      exact tsum_congr fun lam ↦ by dsimp [F]; split_ifs <;> ring
    simp_rw [hlam_eq, Finset.sum_product]
    have hfk := fockPairing_occProjFin_gammaMinusFock ht_sc ht'_sc
      (LaurentSeries.fermBasis ℂ (mayaOfShiftedYoung c μ))
      (LaurentSeries.fermBasis ℂ (mayaOfShiftedYoung c μ)) m x
    rw [gammaMinusVec_fockToHilbert, gammaMinusVec_fockToHilbert] at hfk
    simp only [gammaPlusEnd_mayaOfShiftedYoung, map_sum, map_smul, gammaMinusFock_fermBasis,
      fockToHilbert_fermBasis, fp_sum_l, fp_sum_r, fp_smul_l, fp_smul_r, Finset.mul_sum] at hfk
    rw [Finset.sum_comm] at hfk; rw [mul_left_comm, ← hfk, Finset.mul_sum]
    exact Finset.sum_congr rfl fun κ _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ν _ ↦ by ring
  have hRHS : (∑' q, F q) = zPartFn (scaleParam (u : ℂ) t) t' * ∑' lam : YoungDiagram,
      if Set.range x ⊆ shiftedSchurConfig c lam then
        finiteTempUnnormWeight u t_tilde t_tilde' lam else 0 := by
    let swapOuter : BorodinFourTuple ≃ BorodinFourTuple :=
      ⟨fun q ↦ (q.2.2, q.2.1, q.1), fun q ↦ (q.2.2, q.2.1, q.1), fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hF_sw : Summable fun p : BorodinFourTuple ↦ F (swapOuter p) :=
      (swapOuter.summable_iff (f := F)).mpr hF_summ
    rw [← swapOuter.tsum_eq, hF_sw.tsum_prod, ← tsum_mul_left]; refine tsum_congr fun lam ↦ ?_
    have hlam_summ : Summable fun r : (YoungDiagram × YoungDiagram) × YoungDiagram ↦
        F (swapOuter (lam, r)) := hF_sw.comp_injective (Prod.mk_right_injective lam)
    rw [hlam_summ.tsum_prod]
    by_cases hx : Set.range x ⊆ shiftedSchurConfig c lam
    · rw [ite_eq_left hx, tsum_eq_sum (s := lam.subdiagrams ×ˢ lam.subdiagrams) fun ⟨κ, ν⟩ h ↦ by
        rw [Finset.mem_product, not_and_or] at h
        simp [show ∀ μ, F (swapOuter (lam, ((κ, ν), μ))) = 0 from fun _ ↦ by
          dsimp [F, swapOuter]; rw [ite_eq_left hx]
          rcases h with hκ | hν <;> simp [skew_zero_of_nmem (by assumption)]]]
      have hμ_sum (κ ν : YoungDiagram) (hκ : κ ∈ lam.subdiagrams) :
          (∑' μ, F (swapOuter (lam, ((κ, ν), μ)))) = zPartFn (scaleParam (u : ℂ) t) t' *
            ∑ η ∈ lam.subdiagrams, (u : ℂ) ^ κ.card * skewSchurSpec η κ (-t') *
              skewSchurSpec κ lam t' *
              (skewSchurSpec η ν (-scaleParam (u : ℂ) t) * skewSchurSpec ν lam t) := by
        rw [show (fun μ ↦ F (swapOuter (lam, ((κ, ν), μ)))) = fun μ ↦
            ((u : ℂ) ^ κ.card * skewSchurSpec κ lam t' * skewSchurSpec ν lam t) *
              (skewSchurSpec κ μ (-scaleParam (u : ℂ) t) * skewSchurSpec ν μ (-t')) from
            funext fun μ ↦ by
              dsimp [F, swapOuter]; rw [ite_eq_left hx]
              linear_combination (skewSchurSpec ν μ (-t') * skewSchurSpec κ lam t' *
                skewSchurSpec ν lam t) * pow_mul_skewSchurSpec_neg (u : ℂ) κ μ t,
          tsum_mul_left, (hasSum_skewSchurSpec_mul (hasAnalyticRadius_neg hsu)
            (hasAnalyticRadius_neg ht'_sc) κ ν).tsum_eq, zPartFn_neg_neg,
          Finset.sum_subset (fun η hη ↦ YoungDiagram.mem_subdiagrams.mpr <|
            (YoungDiagram.mem_subdiagrams.mp (Finset.mem_inter.mp hη).1).trans
              (YoungDiagram.mem_subdiagrams.mp hκ)) fun η _ hη ↦ by
            rw [Finset.mem_inter, not_and_or] at hη
            rcases hη with hηκ | hην <;> simp [skew_zero_of_nmem (by assumption)]]
        simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun η _ ↦ by ring
      rw [Finset.sum_product, Finset.sum_congr rfl fun κ hκ ↦ Finset.sum_congr rfl fun ν _ ↦
        hμ_sum κ ν hκ]; simp_rw [← Finset.mul_sum]; congr 1
      have hsub s : -scaleParam (u : ℂ) (borodinScaledParam u s) + borodinScaledParam u s = s := by
        nth_rw 2 [← scaleParam_borodinScaledParam_add hu s]; exact neg_add_cancel_left _ _
      rw [finiteTempUnnormWeight_def]; conv_lhs => arg 2; ext κ; rw [Finset.sum_comm]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun η _ ↦ ?_
      rw [show (∑ κ ∈ lam.subdiagrams, ∑ ν ∈ lam.subdiagrams, (u : ℂ) ^ κ.card *
          skewSchurSpec η κ (-t') * skewSchurSpec κ lam t' *
          (skewSchurSpec η ν (-scaleParam (u : ℂ) t) * skewSchurSpec ν lam t)) =
          (u : ℂ) ^ η.card * ((∑ κ ∈ lam.subdiagrams,
            skewSchurSpec η κ (-scaleParam (u : ℂ) t') * skewSchurSpec κ lam t') *
          (∑ ν ∈ lam.subdiagrams,
            skewSchurSpec η ν (-scaleParam (u : ℂ) t) * skewSchurSpec ν lam t)) from by
        rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun κ _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun ν _ ↦ ?_
        linear_combination (skewSchurSpec κ lam t' *
          (skewSchurSpec η ν (-scaleParam (u : ℂ) t) * skewSchurSpec ν lam t)) *
          pow_mul_skewSchurSpec_neg (u : ℂ) η κ t',
        ← skewSchurSpec_add, hsub t_tilde', ← skewSchurSpec_add, hsub t_tilde]; ring
    · rw [ite_eq_right hx, mul_zero]; simp [show ∀ p μ, F (swapOuter (lam, (p, μ))) = 0 from
        fun _ _ ↦ by dsimp [F, swapOuter]; rw [ite_eq_right hx]]
  exact hLHS.symm.trans hRHS

private lemma tsum_shift_finiteTemp_eq {u R₁ R₂ : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1)
    {t_tilde t_tilde' : ParamSeq} (ht : HasAnalyticRadius t_tilde R₁)
    (ht' : HasAnalyticRadius t_tilde' R₂) {m : ℕ} (x : Fin m → HalfInt) :
    (∑' c : ℤ, ((u ^ ((c : ℝ) ^ 2 / 2) : ℝ) : ℂ) * ∑' lam : YoungDiagram,
        if Set.range x ⊆ shiftedSchurConfig c lam then
          finiteTempUnnormWeight u t_tilde t_tilde' lam else 0) =
      (theta3 u : ℂ) * ∑' p : YoungDiagram × ℤ,
        if Set.range x ⊆ shiftedSchurConfig p.2 p.1 then
          finiteTempUnnormWeight u t_tilde t_tilde' p.1 *
            ((u ^ ((p.2 : ℝ) ^ 2 / 2) / theta3 u : ℝ) : ℂ) else 0 := by
  let g : ℤ × YoungDiagram → ℂ := fun p ↦ ((u ^ ((p.1 : ℝ) ^ 2 / 2) : ℝ) : ℂ) *
    if Set.range x ⊆ shiftedSchurConfig p.1 p.2 then
      finiteTempUnnormWeight u t_tilde t_tilde' p.2 else 0
  have hg_sum : Summable g := .of_norm
    (((summable_theta3 hu).mul_of_nonneg (summable_norm_finiteTempUnnormWeight hu ht ht')
      (fun _ ↦ Real.rpow_nonneg hu.1 _) (fun _ ↦ norm_nonneg _)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun p ↦ by
        dsimp only [g]; rw [norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg hu.1 _)]
        exact mul_le_mul_of_nonneg_left (by split_ifs <;> simp) (Real.rpow_nonneg hu.1 _))
  rw [show (∑' c : ℤ, ((u ^ ((c : ℝ) ^ 2 / 2) : ℝ) : ℂ) * ∑' lam : YoungDiagram,
        if Set.range x ⊆ shiftedSchurConfig c lam then
          finiteTempUnnormWeight u t_tilde t_tilde' lam else 0) =
      ∑' p : ℤ × YoungDiagram, g p from by
    rw [hg_sum.tsum_prod]; exact tsum_congr fun c ↦ tsum_mul_left.symm,
    ← (Equiv.prodComm YoungDiagram ℤ).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun ⟨lam, c⟩ ↦ ?_
  dsimp only [Function.comp_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, g]
  split_ifs
  · rw [Complex.ofReal_div]; field_simp [Complex.ofReal_ne_zero.mpr (theta3_pos hu).ne']
  · simp

/-- Direct Fock--Maya trace evaluation of `occProjFin m x` against `gammaMinusBasis t_tilde'` and
`gammaMinusBasis t_tilde`. -/
theorem grandCanon_occProjFin_gammaMinusBasis_eq_tsum {u R₁ R₂ : ℝ}
    (hu : u ∈ Set.Ico (0 : ℝ) 1) {t_tilde t_tilde' : ParamSeq}
    (ht : HasAnalyticRadius t_tilde R₁) (ht' : HasAnalyticRadius t_tilde' R₂)
    (m : ℕ) (x : Fin m → HalfInt) :
    (∑' S : LaurentSeries.MayaState, (u : ℂ) ^ (mayaEnergy S : ℂ) *
        fockPairing (occProjFin m x (gammaMinusBasis t_tilde' S)) (gammaMinusBasis t_tilde S)) =
      (theta3 u : ℂ) * ∑' p : YoungDiagram × ℤ,
        if Set.range x ⊆ shiftedSchurConfig p.2 p.1 then
          finiteTempUnnormWeight u t_tilde t_tilde' p.1 *
            ((u ^ ((p.2 : ℝ) ^ 2 / 2) / theta3 u : ℝ) : ℂ) else 0 := by
  have hu0 : 0 ≤ u := hu.1
  let H : (ℤ × YoungDiagram) × YoungDiagram → ℂ := fun q ↦
    ((u ^ ((q.1.1 : ℝ) ^ 2 / 2) : ℝ) : ℂ) * if Set.range x ⊆ shiftedSchurConfig q.1.1 q.2 then
      (u : ℂ) ^ q.1.2.card * skewSchurSpec q.1.2 q.2 t_tilde' *
        skewSchurSpec q.1.2 q.2 t_tilde else 0
  let N : YoungDiagram × YoungDiagram → ℝ := fun p ↦ (1 / 2 : ℝ) *
    (u ^ p.2.card * ‖skewSchurSpec p.2 p.1 t_tilde'‖ ^ 2 +
      u ^ p.2.card * ‖skewSchurSpec p.2 p.1 t_tilde‖ ^ 2)
  have hN0 : ∀ p, 0 ≤ N p := fun p ↦ by dsimp [N]; positivity
  have hN_off (lam η : YoungDiagram) (hη : η ∉ lam.subdiagrams) : N (lam, η) = 0 := by
    dsimp [N]; simp [skew_zero_of_nmem hη]
  have hN_summ : Summable N := (summable_prod_of_nonneg hN0).mpr
    ⟨fun lam ↦ summable_of_ne_finset_zero (s := lam.subdiagrams) (hN_off lam),
      (((summable_diagSkewSum hu0 hu.2 ht').add (summable_diagSkewSum hu0 hu.2 ht)).mul_left
        (1 / 2 : ℝ)).congr fun lam ↦ by
          rw [tsum_eq_sum (s := lam.subdiagrams) (hN_off lam)]
          simp only [N, ← Finset.mul_sum, Finset.sum_add_distrib, diagSkewSum_def]⟩
  let e₃ : (ℤ × YoungDiagram) × YoungDiagram ≃ ℤ × (YoungDiagram × YoungDiagram) :=
    ⟨fun q ↦ (q.1.1, (q.2, q.1.2)), fun p ↦ ((p.1, p.2.2), p.2.1), fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hM_summ := ((summable_theta3 hu).mul_of_nonneg hN_summ
    (fun _ ↦ Real.rpow_nonneg hu0 _) hN0).comp_injective e₃.injective
  have hH_summ : Summable H := .of_norm (hM_summ.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun q ↦ by
    dsimp only [Function.comp_apply, e₃, Equiv.coe_fn_mk, H, N]
    rw [norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg hu0 _)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hu0 _)
    split_ifs
    · rw [norm_mul, norm_mul, norm_pow, Complex.norm_of_nonneg hu0]
      linarith [mul_le_mul_of_nonneg_left (two_mul_le_add_sq ‖skewSchurSpec q.1.2 q.2 t_tilde'‖
        ‖skewSchurSpec q.1.2 q.2 t_tilde‖) (pow_nonneg hu0 q.1.2.card)]
    · simp only [norm_zero]; positivity)
  have hLHS : (∑' q, H q) = ∑' S : LaurentSeries.MayaState, (u : ℂ) ^ (mayaEnergy S : ℂ) *
      fockPairing (occProjFin m x (gammaMinusBasis t_tilde' S)) (gammaMinusBasis t_tilde S) := by
    rw [hH_summ.tsum_prod, ← mayaStateEquivIntProdYoung.symm.tsum_eq]
    refine tsum_congr fun ⟨c, η⟩ ↦ ?_; change (∑' lam : YoungDiagram, H ((c, η), lam)) = _
    rw [eSymm, fockPairing_occProjFin_gammaMinusBasis_eval ht ht', ← Complex.ofReal_cpow hu0,
      rpow_mayaEnergy_mayaOfShiftedYoung hu0 c η, Complex.ofReal_mul, Complex.ofReal_pow,
      ← tsum_mul_left]
    exact tsum_congr fun lam ↦ by dsimp only [H]; split_ifs <;> ring
  have hRHS : (∑' q, H q) = ∑' c : ℤ, ((u ^ ((c : ℝ) ^ 2 / 2) : ℝ) : ℂ) * ∑' lam : YoungDiagram,
      if Set.range x ⊆ shiftedSchurConfig c lam then
        finiteTempUnnormWeight u t_tilde t_tilde' lam else 0 := by
    have hHe : Summable fun p ↦ H (e₃.symm p) := hH_summ.comp_injective e₃.symm.injective
    rw [← e₃.symm.tsum_eq, hHe.tsum_prod]; refine tsum_congr fun c ↦ ?_
    have hHe_c : Summable fun q ↦ H (e₃.symm (c, q)) :=
      hHe.comp_injective (Prod.mk_right_injective c)
    rw [hHe_c.tsum_prod, ← tsum_mul_left]
    refine tsum_congr fun lam ↦ ?_; by_cases hx : Set.range x ⊆ shiftedSchurConfig c lam
    · rw [ite_eq_left hx, finiteTempUnnormWeight_def, tsum_eq_sum (s := lam.subdiagrams) fun η hη ↦
        by dsimp [H, e₃, Equiv.coe_fn_symm_mk]; simp [hx, skew_zero_of_nmem hη], Finset.mul_sum]
      exact Finset.sum_congr rfl fun η _ ↦ by
        dsimp [H, e₃, Equiv.coe_fn_symm_mk]; rw [ite_eq_left hx]; ring
    · simp [H, e₃, hx]
  rw [← hLHS, hRHS, tsum_shift_finiteTemp_eq hu ht ht' x]

/-- Cyclic trace reduction for the grand-canonical expectation of `dressedOccFin`. -/
theorem zPartFn_mul_grandCanon_dressedOccFin_eq {u R₁ R₂ : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1)
    {t_tilde t_tilde' : ParamSeq} (ht : HasAnalyticRadius t_tilde R₁)
    (ht' : HasAnalyticRadius t_tilde' R₂) (m : ℕ) (x : Fin m → HalfInt) :
    zPartFn (borodinScaledParam u t_tilde) (borodinScaledParam u t_tilde') *
        (grandCanonZ u * grandCanonExpectCLM hu (dressedOccFin (borodinScaledParam u t_tilde)
          (borodinScaledParam u t_tilde') m x)) =
      zPartFn (scaleParam (u : ℂ) (borodinScaledParam u t_tilde)) (borodinScaledParam u t_tilde') *
        ((theta3 u : ℂ) * ∑' p : YoungDiagram × ℤ,
          if Set.range x ⊆ shiftedSchurConfig p.2 p.1 then
            finiteTempUnnormWeight u t_tilde t_tilde' p.1 *
              ((u ^ ((p.2 : ℝ) ^ 2 / 2) / theta3 u : ℝ) : ℂ) else 0) := by
  let t := borodinScaledParam u t_tilde; let t' := borodinScaledParam u t_tilde'
  have hf_sum : Summable fun p : ℤ × YoungDiagram ↦ (u : ℂ) ^ (mayaEnergy
      (mayaOfShiftedYoung p.1 p.2) : ℂ) * fockPairing (dressedOccFin t t' m x
      (wedgeBasis (mayaOfShiftedYoung p.1 p.2))) (wedgeBasis (mayaOfShiftedYoung p.1 p.2)) :=
    (mayaStateEquivIntProdYoung.symm.summable_iff.mpr
      (summable_grandCanonTerm hu (dressedOccFin t t' m x))).congr fun p ↦ by simp
  rw [grandCanonExpectCLM_apply, mul_inv_cancel_left₀ (grandCanonZ_ne_zero hu),
    ← mayaStateEquivIntProdYoung.symm.tsum_eq]
  simp_rw [eSymm]
  rw [hf_sum.tsum_prod, ← tsum_mul_left, show (∑' c : ℤ, zPartFn t t' * ∑' μ : YoungDiagram,
      (u : ℂ) ^ (mayaEnergy (mayaOfShiftedYoung c μ) : ℂ) *
        fockPairing (dressedOccFin t t' m x (wedgeBasis (mayaOfShiftedYoung c μ)))
          (wedgeBasis (mayaOfShiftedYoung c μ))) =
      zPartFn (scaleParam (u : ℂ) t) t' * ∑' c : ℤ, ((u ^ ((c : ℝ) ^ 2 / 2) : ℝ) : ℂ) *
        ∑' lam : YoungDiagram, if Set.range x ⊆ shiftedSchurConfig c lam then
          finiteTempUnnormWeight u t_tilde t_tilde' lam else 0 from by
    rw [← tsum_mul_left]; refine tsum_congr fun c ↦ ?_
    rw [mul_left_comm (zPartFn (scaleParam (u : ℂ) t) t'),
      ← fixedCharge_cyclic_trace hu ht ht' c m x, ← mul_assoc,
      mul_comm ((u ^ ((c : ℝ) ^ 2 / 2) : ℝ) : ℂ), mul_assoc]
    congr 1; rw [← tsum_mul_left]; exact tsum_congr fun μ ↦ by
      rw [← Complex.ofReal_cpow hu.1, rpow_mayaEnergy_mayaOfShiftedYoung hu.1 c μ,
        Complex.ofReal_mul, Complex.ofReal_pow, mul_assoc],
    tsum_shift_finiteTemp_eq hu ht ht' x]

/-- Specializing `zPartFn_mul_grandCanon_dressedOccFin_eq` at `m = 0` relates `finiteTempZ` and
`grandCanonZ`. -/
theorem finiteTempZ_eq_zPartFn_div_mul {u R₁ R₂ : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1)
    {t_tilde t_tilde' : ParamSeq} (ht : HasAnalyticRadius t_tilde R₁)
    (ht' : HasAnalyticRadius t_tilde' R₂) :
    (theta3 u : ℂ) * finiteTempZ u t_tilde t_tilde' *
        zPartFn (scaleParam (u : ℂ) (borodinScaledParam u t_tilde))
          (borodinScaledParam u t_tilde') =
      zPartFn (borodinScaledParam u t_tilde) (borodinScaledParam u t_tilde') * grandCanonZ u := by
  have h0 := zPartFn_mul_grandCanon_dressedOccFin_eq hu ht ht' 0 Fin.elim0
  rw [show dressedOccFin (borodinScaledParam u t_tilde) (borodinScaledParam u t_tilde')
      0 Fin.elim0 = 1 from by
      rw [dressedOccFin_def, List.ofFn_zero, dressedOccList_def, List.map_nil, List.prod_nil],
    ((isQuasiFreeKMS_iff _ _).mp (isQuasiFreeKMS_grandCanonExpectCLM hu)).1, mul_one] at h0
  have hnorm2 : Summable fun c : ℤ ↦ ‖((u ^ ((c : ℝ) ^ 2 / 2) / theta3 u : ℝ) : ℂ)‖ :=
    (Complex.ofRealCLM.summable ((summable_theta3 hu).div_const (theta3 u))).norm
  have hprod : (∑' p : YoungDiagram × ℤ,
      if Set.range (Fin.elim0 : Fin 0 → HalfInt) ⊆ shiftedSchurConfig p.2 p.1 then
        finiteTempUnnormWeight u t_tilde t_tilde' p.1 *
          ((u ^ ((p.2 : ℝ) ^ 2 / 2) / theta3 u : ℝ) : ℂ) else 0) =
      finiteTempZ u t_tilde t_tilde' := by
    simp only [Set.range_eq_empty, Set.empty_subset, ↓reduceIte]
    rw [← tsum_mul_tsum_of_summable_norm (summable_norm_finiteTempUnnormWeight hu ht ht') hnorm2,
      ← Complex.ofReal_tsum, tsum_div_const, ← theta3_def, div_self (theta3_pos hu).ne',
      Complex.ofReal_one, mul_one, finiteTempZ_def]
  rw [hprod] at h0; linear_combination -h0

/-- Exact partition-function identity
$\theta_3(1, u) Z_{u, \tilde{t}, \tilde{t}'} = Z_{\tilde{t}, t'} Z_{\mathrm{GC}}(u)$. -/
theorem finiteTempZ_eq_grandCanonZ_mul {u R₁ R₂ : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1)
    {t_tilde t_tilde' : ParamSeq} (ht : HasAnalyticRadius t_tilde R₁)
    (ht' : HasAnalyticRadius t_tilde' R₂) :
    (theta3 u : ℂ) * finiteTempZ u t_tilde t_tilde' =
      zPartFn t_tilde (borodinScaledParam u t_tilde') * grandCanonZ u := by
  let t := borodinScaledParam u t_tilde; let t' := borodinScaledParam u t_tilde'
  have hz_add : zPartFn t t' = zPartFn (scaleParam (u : ℂ) t) t' * zPartFn t_tilde t' := by
    have hz := zPartFn_add_left (summable_mul_of_hasAnalyticRadius
        (hasAnalyticRadius_scaleParam_of_Ico hu (hasAnalyticRadius_borodinScaledParam hu ht))
        (hasAnalyticRadius_borodinScaledParam hu ht'))
      (summable_mul_of_hasAnalyticRadius ht (hasAnalyticRadius_borodinScaledParam hu ht'))
    rwa [scaleParam_borodinScaledParam_add hu t_tilde] at hz
  apply mul_right_cancel₀ (zPartFn_ne_zero (scaleParam (u : ℂ) t) t')
  calc (theta3 u : ℂ) * finiteTempZ u t_tilde t_tilde' * zPartFn (scaleParam (u : ℂ) t) t'
      = zPartFn t t' * grandCanonZ u := finiteTempZ_eq_zPartFn_div_mul hu ht ht'
    _ = (zPartFn t_tilde t' * grandCanonZ u) * zPartFn (scaleParam (u : ℂ) t) t' := by
      rw [hz_add]; ring

/-- Non-vanishing of $Z_{u, \tilde{t}, \tilde{t}'}$ for $u \in [0, 1)$ and analytic
$\tilde{t}, \tilde{t}'$. -/
theorem finiteTempZ_ne_zero {u R₁ R₂ : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1)
    {t_tilde t_tilde' : ParamSeq} (ht : HasAnalyticRadius t_tilde R₁)
    (ht' : HasAnalyticRadius t_tilde' R₂) : finiteTempZ u t_tilde t_tilde' ≠ 0 := by
  intro hZ; have h := finiteTempZ_eq_grandCanonZ_mul hu ht ht'; rw [hZ, mul_zero] at h
  exact mul_ne_zero (zPartFn_ne_zero _ _) (grandCanonZ_ne_zero hu) h.symm

/-- **Theorem 2.2 (`thm:borodin`, unnormalized weight form).** Normalized product correlation sum
equals $\det(K_{t, t', \sigma_u}(x_i, x_j))_{i,j=0}^{m-1}$. -/
theorem finiteTempUnnormWeight_prod_subset_shiftedSchurConfig_eq_det {u R₁ R₂ : ℝ}
    (hu : u ∈ Set.Ico (0 : ℝ) 1) {t_tilde t_tilde' : ParamSeq}
    (ht : HasAnalyticRadius t_tilde R₁) (ht' : HasAnalyticRadius t_tilde' R₂)
    {m : ℕ} {x : Fin m → HalfInt} (hx : Function.Injective x) :
    (finiteTempZ u t_tilde t_tilde')⁻¹ *
      (∑' p : YoungDiagram × ℤ,
        if Set.range x ⊆ shiftedSchurConfig p.2 p.1 then
          finiteTempUnnormWeight u t_tilde t_tilde' p.1 *
            ((u ^ ((p.2 : ℝ) ^ 2 / 2) / theta3 u : ℝ) : ℂ) else 0) =
      (Matrix.of fun i j : Fin m ↦
        kernelCoeff (borodinScaledParam u t_tilde) (borodinScaledParam u t_tilde')
          (fun k ↦ (fermiDiracWeight u k : ℂ)) (x i) (x j)).det := by
  have hcyc := zPartFn_mul_grandCanon_dressedOccFin_eq hu ht ht' m x
  rw [← mul_assoc, ← finiteTempZ_eq_zPartFn_div_mul hu ht ht'] at hcyc
  have hmul : finiteTempZ u t_tilde t_tilde' * grandCanonExpectCLM hu (dressedOccFin
      (borodinScaledParam u t_tilde) (borodinScaledParam u t_tilde') m x) =
      ∑' p : YoungDiagram × ℤ, if Set.range x ⊆ shiftedSchurConfig p.2 p.1 then
        finiteTempUnnormWeight u t_tilde t_tilde' p.1 *
          ((u ^ ((p.2 : ℝ) ^ 2 / 2) / theta3 u : ℝ) : ℂ) else 0 := by
    apply mul_left_cancel₀ (zPartFn_ne_zero
      (scaleParam (u : ℂ) (borodinScaledParam u t_tilde)) (borodinScaledParam u t_tilde'))
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (theta3_pos hu).ne')
    linear_combination hcyc
  rw [← hmul, ← mul_assoc, inv_mul_cancel₀ (finiteTempZ_ne_zero hu ht ht'), one_mul]
  exact wick_det_dressed_occ (hasAnalyticRadius_borodinScaledParam hu ht)
    (hasAnalyticRadius_borodinScaledParam hu ht') (isQuasiFreeKMS_grandCanonExpectCLM hu) hx

/-- **Theorem 2.2 (`thm:borodin`, probability measure form).** Product measure
$\mathbb{P}_{u,\tilde{t},\tilde{t}'} \otimes P_u$ cylinder probability equals
$\det(K_{t, t', \sigma_u}(x_i, x_j))_{i,j=0}^{m-1}$. -/
theorem finiteTempMeasure_prod_subset_shiftedSchurConfig_eq_det {u : ℝ}
    {t_tilde t_tilde' : ParamSeq} (h : IsNonnegFiniteTempParams u t_tilde t_tilde')
    {m : ℕ} {x : Fin m → HalfInt} (hx : Function.Injective x) :
    (((Measure.prod (finiteTempMeasure h)
        (gaussianShiftMeasure ((isNonnegFiniteTempParams_def u t_tilde t_tilde').mp h).1))
        {p : YoungDiagram × ℤ | Set.range x ⊆ shiftedSchurConfig p.2 p.1}).toReal : ℂ) =
      (Matrix.of fun i j : Fin m ↦
        kernelCoeff (borodinScaledParam u t_tilde) (borodinScaledParam u t_tilde')
          (fun k ↦ (fermiDiracWeight u k : ℂ)) (x i) (x j)).det := by
  obtain ⟨hu, ⟨R₁, R₂, ht, ht'⟩, _, hnn⟩ := (isNonnegFiniteTempParams_def u t_tilde t_tilde').mp h
  let g : ℤ → ℝ := fun c ↦ u ^ ((c : ℝ) ^ 2 / 2) / theta3 u
  let w : YoungDiagram × ℤ → ℝ := fun p ↦ if Set.range x ⊆ shiftedSchurConfig p.2 p.1 then
    (finiteTempWeight u t_tilde t_tilde' p.1).re * g p.2 else 0
  have hg0 c : 0 ≤ g c := div_nonneg (Real.rpow_nonneg hu.1 _) (theta3_pos hu).le
  have hw0 p : 0 ≤ w p := by dsimp [w]; split_ifs; exacts [mul_nonneg (hnn p.1).1 (hg0 p.2), le_rfl]
  have hw_sum : Summable w :=
    ((Complex.reCLM.summable (((summable_finiteTempUnnormWeight hu ht ht').mul_left
      (finiteTempZ u t_tilde t_tilde')⁻¹).congr fun lam ↦ (finiteTempWeight_def _ _ _ lam).symm)
      ).mul_of_nonneg ((summable_theta3 hu).div_const (theta3 u)) (fun lam ↦ (hnn lam).1)
      hg0).of_nonneg_of_le hw0 fun p ↦ by
        dsimp [w]; split_ifs; exacts [le_rfl, mul_nonneg (hnn p.1).1 (hg0 p.2)]
  have hmeas : Measure.prod (finiteTempMeasure h) (gaussianShiftMeasure hu)
      {p : YoungDiagram × ℤ | Set.range x ⊆ shiftedSchurConfig p.2 p.1} =
      ENNReal.ofReal (∑' p, w p) := by
    rw [← Measure.tsum_indicator_apply_singleton _ _ (Set.to_countable _).measurableSet,
      ENNReal.ofReal_tsum_of_nonneg hw0 hw_sum]
    refine tsum_congr fun p ↦ ?_; rw [Set.indicator_apply]; dsimp only [w]
    by_cases hp : Set.range x ⊆ shiftedSchurConfig p.2 p.1
    · rw [ite_eq_left (by simpa using hp), ite_eq_left hp, ← Set.singleton_prod_singleton,
        Measure.prod_prod, finiteTempMeasure_singleton, gaussianShiftMeasure_singleton,
        ← ENNReal.ofReal_mul (hnn p.1).1]
    · simp [hp]
  rw [hmeas, ENNReal.toReal_ofReal (tsum_nonneg hw0), Complex.ofReal_tsum,
    ← finiteTempUnnormWeight_prod_subset_shiftedSchurConfig_eq_det hu ht ht' hx, ← tsum_mul_left]
  refine tsum_congr fun p ↦ ?_; dsimp only [w, g]
  by_cases hp : Set.range x ⊆ shiftedSchurConfig p.2 p.1
  · rw [ite_eq_left hp, ite_eq_left hp, Complex.ofReal_mul, ← eq_ofReal_re (hnn p.1).2,
      finiteTempWeight_def, mul_assoc]
  · simp [hp]

/-- Real-valued form of `finiteTempMeasure_prod_subset_shiftedSchurConfig_eq_det`. -/
theorem finiteTempMeasure_prod_subset_shiftedSchurConfig_real_eq_det {u : ℝ}
    {t_tilde t_tilde' : ParamSeq} (h : IsNonnegFiniteTempParams u t_tilde t_tilde')
    {m : ℕ} {x : Fin m → HalfInt} (hx : Function.Injective x) :
    (Measure.prod (finiteTempMeasure h)
        (gaussianShiftMeasure ((isNonnegFiniteTempParams_def u t_tilde t_tilde').mp h).1)
        {p : YoungDiagram × ℤ | Set.range x ⊆ shiftedSchurConfig p.2 p.1}).toReal =
      (Matrix.of fun i j : Fin m ↦
        kernelCoeff (borodinScaledParam u t_tilde) (borodinScaledParam u t_tilde')
          (fun k ↦ (fermiDiracWeight u k : ℂ)) (x i) (x j)).det.re := by
  simpa only [Complex.ofReal_re] using
    congrArg Complex.re (finiteTempMeasure_prod_subset_shiftedSchurConfig_eq_det h hx)

/-- `Finset HalfInt` variant of `finiteTempMeasure_prod_subset_shiftedSchurConfig_eq_det`. -/
theorem finiteTempMeasure_prod_finset_subset_shiftedSchurConfig_eq_det {u : ℝ}
    {t_tilde t_tilde' : ParamSeq} (h : IsNonnegFiniteTempParams u t_tilde t_tilde')
    (X : Finset HalfInt) :
    (((Measure.prod (finiteTempMeasure h)
        (gaussianShiftMeasure ((isNonnegFiniteTempParams_def u t_tilde t_tilde').mp h).1))
        {p : YoungDiagram × ℤ | (X : Set HalfInt) ⊆ shiftedSchurConfig p.2 p.1}).toReal : ℂ) =
      (Matrix.of fun a b : X ↦
        kernelCoeff (borodinScaledParam u t_tilde) (borodinScaledParam u t_tilde')
          (fun k ↦ (fermiDiracWeight u k : ℂ)) a.1 b.1).det := by
  rw [← finset_equivFin_range_eq X,
    finiteTempMeasure_prod_subset_shiftedSchurConfig_eq_det h (finset_equivFin_inj X),
    det_reindex_finset]

/-! ### 5. Euler-product normalizing constant for Definition 2.2 (`L253--262`) -/

private lemma multiset_sum_replicate_pos (S : Finset ℕ+) (m : S → ℕ) :
    ∀ r ∈ (∑ k : S, Multiset.replicate (m k) (k.1 : ℕ)).sort (· ≥ ·), 0 < r := by
  intro r hr
  rw [Multiset.mem_sort] at hr
  obtain ⟨k, _, hk⟩ := Multiset.mem_sum.mp hr
  rw [(Multiset.mem_replicate.mp hk).2]
  exact k.1.pos

private lemma count_sum_replicate_of_mem {S : Finset ℕ+} (m : S → ℕ) (k : S) :
    (∑ k' : S, Multiset.replicate (m k') (k'.1 : ℕ)).count (k.1 : ℕ) = m k := by
  rw [Multiset.count_sum', Finset.sum_eq_single k]
  · simp
  · intro k' _ hk'ne
    rw [Multiset.count_replicate, ite_eq_right]
    exact fun heq ↦ hk'ne (Subtype.ext (PNat.coe_injective heq))
  · intro hkn; exact absurd (Finset.mem_univ k) hkn

private def youngDiagramPartsInEquiv (S : Finset ℕ+) :
    {μ : YoungDiagram // ∀ r : ℕ, r ∈ μ.rowLens → ∃ k ∈ S, (k : ℕ) = r} ≃ (S → ℕ) where
  toFun μ k := (μ.1.rowLens : Multiset ℕ).count (k.1 : ℕ)
  invFun m :=
    let M : Multiset ℕ := ∑ k : S, Multiset.replicate (m k) (k.1 : ℕ)
    let hw : (M.sort (· ≥ ·)).SortedGE := (Multiset.pairwise_sort M (· ≥ ·)).sortedGE
    ⟨YoungDiagram.ofRowLens (M.sort (· ≥ ·)) hw, fun r hr ↦ by
      rw [YoungDiagram.rowLens_ofRowLens_eq_self (multiset_sum_replicate_pos S m),
        Multiset.mem_sort] at hr
      obtain ⟨k, _, hk⟩ := Multiset.mem_sum.mp hr
      exact ⟨k.1, k.2, (Multiset.mem_replicate.mp hk).2.symm⟩⟩
  left_inv μ := by
    refine Subtype.ext (YoungDiagram.equivListRowLens.injective (Subtype.ext ?_))
    simp only [YoungDiagram.equivListRowLens_apply_coe]
    let m : S → ℕ := fun k ↦ (μ.1.rowLens : Multiset ℕ).count (k.1 : ℕ)
    rw [YoungDiagram.rowLens_ofRowLens_eq_self (multiset_sum_replicate_pos S m)]
    have hM : (∑ k : S, Multiset.replicate (m k) (k.1 : ℕ)) = (μ.1.rowLens : Multiset ℕ) := by
      ext r
      by_cases hr : ∃ k : S, (k.1 : ℕ) = r
      · obtain ⟨k, rfl⟩ := hr
        exact count_sum_replicate_of_mem m k
      · push Not at hr
        have hzero : (μ.1.rowLens : Multiset ℕ).count r = 0 :=
          Multiset.count_eq_zero_of_notMem fun hmem ↦ by
            obtain ⟨k, hkS, rfl⟩ := μ.2 r (Multiset.mem_coe.mp hmem)
            exact hr ⟨k, hkS⟩ rfl
        rw [hzero, Multiset.count_sum', Finset.sum_eq_zero]
        intro k _
        rw [Multiset.count_replicate, ite_eq_right]
        exact fun heq ↦ hr k heq
    rw [hM, YoungDiagram.sort_coe_rowLens]
  right_inv m := by
    ext k
    dsimp only
    rw [YoungDiagram.rowLens_ofRowLens_eq_self (multiset_sum_replicate_pos S m), Multiset.sort_eq]
    exact count_sum_replicate_of_mem m k

private lemma card_youngDiagramPartsInEquiv_symm (S : Finset ℕ+) (m : S → ℕ) :
    ((youngDiagramPartsInEquiv S).symm m).1.card = ∑ k : S, (k.1 : ℕ) * m k := by
  rw [← YoungDiagram.sum_rowLens_eq_card]
  dsimp only [youngDiagramPartsInEquiv, Equiv.coe_fn_symm_mk]
  rw [YoungDiagram.rowLens_ofRowLens_eq_self (multiset_sum_replicate_pos S m),
    ← Multiset.sum_coe, Multiset.sort_eq, Multiset.sum_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [Multiset.sum_replicate, smul_eq_mul, mul_comm]

private lemma prod_one_sub_pow_inv_eq_tsum_subtype {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1)
    (S : Finset ℕ+) :
    ∏ k ∈ S, (1 - (u : ℂ) ^ (k : ℕ))⁻¹ =
      ∑' μ : {μ : YoungDiagram // ∀ r : ℕ, r ∈ μ.rowLens → ∃ k ∈ S, (k : ℕ) = r},
        (u : ℂ) ^ μ.1.card := by
  have hnorm (k : S) : ‖(u : ℂ) ^ (k.1 : ℕ)‖ < 1 := by
    rw [norm_pow, Complex.norm_of_nonneg hu.1]
    exact (pow_le_of_le_one hu.1 hu.2.le k.1.ne_zero).trans_lt hu.2
  rw [← Finset.prod_coe_sort S]
  simp_rw [← tsum_geometric_of_norm_lt_one (hnorm _)]
  rw [TauCeti.prod_tsum_of_summable_norm fun k ↦
    (summable_geometric_of_lt_one (norm_nonneg _) (hnorm k)).congr fun n ↦ (norm_pow _ n).symm,
    ← (youngDiagramPartsInEquiv S).symm.tsum_eq]
  refine tsum_congr fun m ↦ ?_
  calc ∏ k : S, ((u : ℂ) ^ (k.1 : ℕ)) ^ m k
      = ∏ k : S, (u : ℂ) ^ ((k.1 : ℕ) * m k) :=
        Finset.prod_congr rfl fun k _ ↦ (pow_mul _ _ _).symm
    _ = (u : ℂ) ^ ∑ k : S, (k.1 : ℕ) * m k := by rw [Finset.prod_pow_eq_pow_sum]
    _ = (u : ℂ) ^ ((youngDiagramPartsInEquiv S).symm m).1.card := by
        rw [card_youngDiagramPartsInEquiv_symm]

/-- Euler partition product identity
$\prod_{k \ge 1} (1 - u^k)^{-1} = \sum_{\mu \in \mathbb{Y}} u^{|\mu|}$ for $u \in [0, 1)$
(v3 Definition 2.2, `2D_Toda_mult._schur._main_1_.tex:253--262`). -/
theorem hasProd_eulerPartition {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    HasProd (fun k : ℕ+ ↦ (1 - (u : ℂ) ^ (k : ℕ))⁻¹)
      (∑' μ : YoungDiagram, (u : ℂ) ^ μ.card) := by
  change Tendsto (fun S : Finset ℕ+ ↦ ∏ k ∈ S, (1 - (u : ℂ) ^ (k : ℕ))⁻¹) atTop
    (𝓝 (∑' μ : YoungDiagram, (u : ℂ) ^ μ.card))
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hr : Summable fun μ : YoungDiagram ↦ u ^ μ.card :=
    summable_pow_card_youngDiagram hu.1 hu.2
  have hc : Summable fun μ : YoungDiagram ↦ (u : ℂ) ^ μ.card :=
    (Complex.ofRealCLM.summable hr).congr fun μ ↦ Complex.ofReal_pow u μ.card
  obtain ⟨F, hF⟩ := Metric.tendsto_atTop.mp hr.hasSum ε hε
  let K : ℕ := F.sup fun μ ↦ μ.rowLen 0
  let S₀ : Finset ℕ+ := (Finset.range K).map
    ⟨fun i ↦ ⟨i + 1, Nat.succ_pos i⟩, fun _ _ h ↦ Nat.succ.inj (congrArg PNat.val h)⟩
  refine ⟨S₀, fun S hS ↦ ?_⟩
  rw [prod_one_sub_pow_inv_eq_tsum_subtype hu S, dist_eq_norm]
  let P : Set YoungDiagram := {μ : YoungDiagram | ∀ r : ℕ, r ∈ μ.rowLens → ∃ k ∈ S, (k : ℕ) = r}
  have hFP : (F : Set YoungDiagram) ⊆ P := fun μ hμ r hr_mem ↦ by
    have hr_pos : 0 < r := μ.pos_of_mem_rowLens r hr_mem
    have hr_le : r ≤ K := by
      rw [YoungDiagram.rowLens, List.mem_map] at hr_mem
      obtain ⟨j, _, rfl⟩ := hr_mem
      exact (μ.rowLen_anti 0 j j.zero_le).trans
        (Finset.le_sup (f := fun ν : YoungDiagram ↦ ν.rowLen 0) hμ)
    refine ⟨⟨r, hr_pos⟩, hS (Finset.mem_map.mpr ⟨r - 1, Finset.mem_range.mpr (by omega), ?_⟩),
      rfl⟩
    exact Subtype.ext (Nat.sub_add_cancel hr_pos)
  have hsplit : (∑' μ : P, (u : ℂ) ^ μ.1.card) + (∑' μ : ↑Pᶜ, (u : ℂ) ^ μ.1.card) =
      ∑' μ : YoungDiagram, (u : ℂ) ^ μ.card :=
    ((hc.subtype (· ∈ P)).hasSum.add_compl (hc.subtype (· ∈ Pᶜ)).hasSum).tsum_eq.symm
  have hdiff : (∑' μ : P, (u : ℂ) ^ μ.1.card) - (∑' μ : YoungDiagram, (u : ℂ) ^ μ.card) =
      -(∑' μ : ↑Pᶜ, (u : ℂ) ^ μ.1.card) := by linear_combination hsplit
  change ‖(∑' μ : P, (u : ℂ) ^ μ.1.card) - (∑' μ : YoungDiagram, (u : ℂ) ^ μ.card)‖ < ε
  rw [hdiff, norm_neg]
  have hnorm_le : ‖∑' μ : ↑Pᶜ, (u : ℂ) ^ μ.1.card‖ ≤ ∑' μ : ↑Pᶜ, u ^ μ.1.card :=
    (norm_tsum_le_tsum_norm ((hr.subtype (· ∈ Pᶜ)).congr fun μ ↦ by
      simp [abs_of_nonneg hu.1])).trans_eq (tsum_congr fun μ ↦ by
        rw [norm_pow, Complex.norm_of_nonneg hu.1])
  have hcompl_sub : Pᶜ ⊆ (F : Set YoungDiagram)ᶜ := Set.compl_subset_compl.mpr hFP
  have hsub_le : ∑' μ : ↑Pᶜ, u ^ μ.1.card ≤ ∑' μ : ↑(F : Set YoungDiagram)ᶜ, u ^ μ.1.card :=
    tsum_comp_le_tsum_of_inj (hr.subtype _) (fun _ ↦ pow_nonneg hu.1 _)
      (Set.inclusion_injective hcompl_sub)
  have hF_split : (∑ μ ∈ F, u ^ μ.card) + ∑' μ : ↑(F : Set YoungDiagram)ᶜ, u ^ μ.1.card =
      ∑' μ : YoungDiagram, u ^ μ.card := hr.sum_add_tsum_compl
  have hF_dist : ∑' μ : ↑(F : Set YoungDiagram)ᶜ, u ^ μ.1.card < ε := by
    have hlt := hF F le_rfl
    rw [Real.dist_eq,
      abs_of_nonpos (by linarith [hr.sum_le_tsum F fun _ _ ↦ pow_nonneg hu.1 _])] at hlt
    linarith
  exact hnorm_le.trans_lt (hsub_le.trans_lt hF_dist)

/-- Exact normalizing-constant factorization for v3 Definition 2.2
(`2D_Toda_mult._schur._main_1_.tex:253--262`, line 259):
$Z_{u, t, t'} = \left(\prod_{k \ge 1} (1 - u^k)^{-1}\right) Z_{t, \tilde{t}'}$ where
$\tilde{t}'_k = (1 - u^k)^{-1} t'_k$. -/
theorem finiteTempZ_eq_tprod_mul_zPartFn {u R₁ R₂ : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1)
    {t t' : ParamSeq} (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂) :
    finiteTempZ u t t' =
      (∏' k : ℕ+, (1 - (u : ℂ) ^ (k : ℕ))⁻¹) * zPartFn t (borodinScaledParam u t') := by
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (theta3_pos hu).ne')
  rw [finiteTempZ_eq_grandCanonZ_mul hu ht ht', grandCanonZ_eq_theta3_mul_partition hu,
    (hasProd_eulerPartition hu).tprod_eq]
  ring

end Papers.arxiv_2403_18141
