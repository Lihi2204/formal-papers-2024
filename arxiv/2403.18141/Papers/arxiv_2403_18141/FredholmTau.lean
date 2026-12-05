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

public import PaperLib.Analysis.FredholmDeterminant.Basic
public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
public import Papers.arxiv_2403_18141.LaurentKernel

import PaperLib.Analysis.FredholmDeterminant.Perturbation
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Trace-Class Restriction, Fredholm $\tau$-Functions, and Principal-Minor Expansion

This module formalizes $\ell^2\{n + 1/2, n + 3/2, \dots\}$, the negative-tail weight condition on
$\sigma : \mathbb{Z}' \to [0, 1]$, the Hilbert–Schmidt Hankel factorization and trace-class
property of $K_{t,t',\sigma}$, the Fredholm $\tau$-function $\tau_n(t, t'; \sigma)$, and the dual
Hankel swap and finite-window principal-minor expansion from Pierre Lazag's *The 2D Toda lattice
hierarchy for multiplicative statistics of Schur measures* (`arXiv:2403.18141v3`, Sections 1.1, 3,
and 5).

## Main declarations

* `Papers.«arxiv-2403.18141».IsSummableNegWeight`,
  `Papers.«arxiv-2403.18141».isSummableNegWeight_posIndicator`,
  `Papers.«arxiv-2403.18141».IsSummableNegWeight.shift`: negative-tail weight condition, indicator
  instance, and integer-shift invariance.
* `Papers.«arxiv-2403.18141».HalfLineSpace`, `Papers.«arxiv-2403.18141».FullLatticeSpace`,
  `Papers.«arxiv-2403.18141».basisHalfLine`, `Papers.«arxiv-2403.18141».basisFull`: canonical
  complex $\ell^2$ spaces on $\{n + 1/2, \dots\}$ and $\mathbb{Z}'$ with standard Hilbert bases.
* `Papers.«arxiv-2403.18141».hankelLeftCLM`, `Papers.«arxiv-2403.18141».hankelRightCLM`,
  `Papers.«arxiv-2403.18141».isHilbertSchmidt_hankelLeftCLM`,
  `Papers.«arxiv-2403.18141».isHilbertSchmidt_hankelRightCLM`,
  `Papers.«arxiv-2403.18141».kernelRestrictCLM`,
  `Papers.«arxiv-2403.18141».inner_kernelRestrictCLM_basis`: Hilbert–Schmidt Hankel factors and
  restricted correlation operator $K_{t,t',\sigma}|_{\ell^2\{n+1/2, \dots\}}$.
* `Papers.«arxiv-2403.18141».kernelRestrictCLM_mem_traceClass`,
  `Papers.«arxiv-2403.18141».kernelRestrictCLM_nuclearENorm_lt_top`,
  `Papers.«arxiv-2403.18141».tauFn`: trace-class membership and Fredholm $\tau$-function
  $\tau_n(t, t'; \sigma) = Z_{t,t'} \det(I - K_{t,t',\sigma})_{\ell^2\{n+1/2, \dots\}}$.
* `Papers.«arxiv-2403.18141».hankelDualCLM`,
  `Papers.«arxiv-2403.18141».fredholmDet_neg_kernelRestrictCLM_eq_dual`,
  `Papers.«arxiv-2403.18141».inner_hankelDualCLM_basis`,
  `Papers.«arxiv-2403.18141».tendsto_minor_sum_fredholmDet_kernelRestrictCLM`,
  `Papers.«arxiv-2403.18141».tendsto_minor_sum_tauFn`: Sylvester swap to $\ell^2(\mathbb{Z}')$ and
  finite-window principal-minor expansions of $\det(I - K_{t,t',\sigma})$ and $\tau_n$.

## Source correspondence

* Condition `cond:l1` (`2D_Toda_mult._schur._main_1_.tex:132--135`): `IsSummableNegWeight`,
  `isSummableNegWeight_posIndicator`, `IsSummableNegWeight.shift`.
* Section 1.1 Proposition 1.1 (`prop:prop1`, `2D_Toda_mult._schur._main_1_.tex:145--147`) and
  Section 3 Proposition 3.1 (`prop:hilbertschmidt`,
  `2D_Toda_mult._schur._main_1_.tex:308--343`): `isHilbertSchmidt_hankelLeftCLM`,
  `isHilbertSchmidt_hankelRightCLM`, `kernelRestrictCLM_nuclearENorm_lt_top`,
  `kernelRestrictCLM_mem_traceClass`.
* Definition `def:tau-sigma` (`2D_Toda_mult._schur._main_1_.tex:149--155`): `tauFn`, `tauFn_def`.
* Section 3 proof of Proposition 1.2 (`prop:prop2`,
  `2D_Toda_mult._schur._main_1_.tex:344--385`) and Section 5 `eq:fredholmsigma`
  (`2D_Toda_mult._schur._main_1_.tex:637--649`): `hankelDualCLM`,
  `fredholmDet_neg_kernelRestrictCLM_eq_dual`, `inner_hankelDualCLM_basis`,
  `tendsto_minor_sum_fredholmDet_kernelRestrictCLM`, `tendsto_minor_sum_tauFn`.
-/

public section

namespace Papers.arxiv_2403_18141

open Complex Filter Finset Topology InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace Matrix lp

/-! ### Summable negative-half-line weight condition -/

/-- A weight function $\sigma : \mathbb{Z}' \to \mathbb{R}$ takes values in $[0, 1]$ and is
summable on the negative half-lattice $\mathbb{Z}' \cap (-\infty, 0) = \{-1/2, -3/2, \dots\}$. -/
def IsSummableNegWeight (σ : HalfInt → ℝ) : Prop :=
  (∀ k, σ k ∈ Set.Icc (0 : ℝ) 1) ∧ Summable (fun m : ℕ ↦ σ ⟨-(m : ℤ) - 1⟩)

/-- Definitional equality for `IsSummableNegWeight`. -/
theorem isSummableNegWeight_def (σ : HalfInt → ℝ) :
    IsSummableNegWeight σ =
      ((∀ k, σ k ∈ Set.Icc (0 : ℝ) 1) ∧ Summable (fun m : ℕ ↦ σ ⟨-(m : ℤ) - 1⟩)) := (rfl)

/-- Characterization of `IsSummableNegWeight` by `[0, 1]` bounds and negative-tail summability. -/
@[grind =]
theorem isSummableNegWeight_iff (σ : HalfInt → ℝ) :
    IsSummableNegWeight σ ↔
      (∀ k, σ k ∈ Set.Icc (0 : ℝ) 1) ∧ Summable (fun m : ℕ ↦ σ ⟨-(m : ℤ) - 1⟩) :=
  by rw [isSummableNegWeight_def]

/-- Every value of a weight satisfying `IsSummableNegWeight` is nonnegative. -/
theorem IsSummableNegWeight.nonneg {σ : HalfInt → ℝ} (hσ : IsSummableNegWeight σ) (k : HalfInt) :
    0 ≤ σ k := ((isSummableNegWeight_iff σ |>.mp hσ).1 k).1

/-- Every value of a weight satisfying `IsSummableNegWeight` is at most `1`. -/
theorem IsSummableNegWeight.le_one {σ : HalfInt → ℝ} (hσ : IsSummableNegWeight σ) (k : HalfInt) :
    σ k ≤ 1 := ((isSummableNegWeight_iff σ |>.mp hσ).1 k).2

/-- A weight satisfying `IsSummableNegWeight` is summable along `m ↦ -m - 1/2`. -/
theorem IsSummableNegWeight.summable_neg {σ : HalfInt → ℝ} (hσ : IsSummableNegWeight σ) :
    Summable (fun m : ℕ ↦ σ ⟨-(m : ℤ) - 1⟩) := (isSummableNegWeight_iff σ |>.mp hσ).2

/-- The indicator function `HalfInt.posIndicator` of $\mathbb{Z}'_{>0}$ satisfies
`IsSummableNegWeight` since it vanishes on all negative half-integers. -/
theorem isSummableNegWeight_posIndicator : IsSummableNegWeight HalfInt.posIndicator := by
  refine ⟨HalfInt.posIndicator_mem_Icc, ?_⟩
  have hzero : (fun m : ℕ ↦ HalfInt.posIndicator ⟨-(m : ℤ) - 1⟩) = 0 := by
    ext m; rw [Pi.zero_apply, HalfInt.posIndicator_apply, ite_eq_right_iff]; dsimp only; omega
  rw [hzero]; exact summable_zero

/-- Integer translation $k \mapsto \sigma(k + n)$ preserves `IsSummableNegWeight` because shifting
changes the negative half-line sum by only finitely many bounded terms. -/
theorem IsSummableNegWeight.shift {σ : HalfInt → ℝ} (hσ : IsSummableNegWeight σ) (n : ℤ) :
    IsSummableNegWeight (fun k ↦ σ (k.addInt n)) := by
  refine ⟨fun k ↦ ⟨hσ.nonneg _, hσ.le_one _⟩, ?_⟩
  rcases le_or_gt 0 n with hn | hn
  · refine (summable_nat_add_iff n.toNat).mp (hσ.summable_neg.congr fun m ↦ ?_)
    congr 1; ext; simp only [HalfInt.addInt_toInt]; omega
  · refine ((summable_nat_add_iff (-n).toNat).mpr hσ.summable_neg).congr fun m ↦ ?_
    congr 1; ext; simp only [HalfInt.addInt_toInt]; omega

/-! ### Canonical half-line and full-lattice Hilbert spaces -/

/-- The half-line Hilbert space $\ell^2(\{n + 1/2, n + 3/2, \dots\}, \mathbb{C})$, indexed by the
subtype `{x : HalfInt // n ≤ x.toInt}`. -/
abbrev HalfLineSpace (n : ℤ) : Type := lp (fun _ : {x : HalfInt // n ≤ x.toInt} ↦ ℂ) 2

/-- The full half-integer lattice Hilbert space $\ell^2(\mathbb{Z}', \mathbb{C})$. -/
abbrev FullLatticeSpace : Type := lp (fun _ : HalfInt ↦ ℂ) 2

/-- Canonical orthonormal Hilbert basis of `HalfLineSpace n` given by standard unit vectors. -/
noncomputable def basisHalfLine (n : ℤ) :
    HilbertBasis {x : HalfInt // n ≤ x.toInt} ℂ (HalfLineSpace n) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ (HalfLineSpace n))

/-- The `x`-th basis vector of `basisHalfLine n` is `lp.single 2 x 1`. -/
theorem basisHalfLine_apply (n : ℤ) (x : {x : HalfInt // n ≤ x.toInt}) :
    basisHalfLine n x = lp.single 2 x (1 : ℂ) := by
  rw [← (basisHalfLine n).repr_symm_single x]; rfl

/-- Inner product with `basisHalfLine n x` extracts the `x`-th coordinate in `HalfLineSpace n`. -/
@[simp]
theorem inner_basisHalfLine_left (n : ℤ) (x : {x : HalfInt // n ≤ x.toInt})
    (v : HalfLineSpace n) : ⟪basisHalfLine n x, v⟫_ℂ = v x := by
  rw [← (basisHalfLine n).repr_apply_apply v x]; rfl

/-- Canonical orthonormal Hilbert basis of `FullLatticeSpace` given by standard unit vectors. -/
noncomputable def basisFull : HilbertBasis HalfInt ℂ FullLatticeSpace :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ FullLatticeSpace)

/-- The `k`-th basis vector of `basisFull` is `lp.single 2 k 1`. -/
theorem basisFull_apply (k : HalfInt) : basisFull k = lp.single 2 k (1 : ℂ) := by
  rw [← basisFull.repr_symm_single k]; rfl

/-- Inner product with `basisFull k` extracts the `k`-th coordinate in `FullLatticeSpace`. -/
@[simp]
theorem inner_basisFull_left (k : HalfInt) (u : FullLatticeSpace) :
    ⟪basisFull k, u⟫_ℂ = u k := by
  rw [← basisFull.repr_apply_apply u k]; rfl

/-! ### Private Hilbert–Schmidt construction and geometric decay helpers -/

private lemma ext_of_inner_hilbertBasis {ι₁ ι₂ H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (b₁ : HilbertBasis ι₁ ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₂) {T₁ T₂ : H₁ →L[ℂ] H₂}
    (h : ∀ (j : ι₂) (i : ι₁), ⟪b₂ j, T₁ (b₁ i)⟫_ℂ = ⟪b₂ j, T₂ (b₁ i)⟫_ℂ) : T₁ = T₂ := by
  have hcol (i : ι₁) : T₁ (b₁ i) = T₂ (b₁ i) :=
    b₂.repr.injective (lp.ext <| funext fun j ↦ by
      rw [b₂.repr_apply_apply, b₂.repr_apply_apply, h j i])
  ext u
  exact ((b₁.hasSum_repr u).mapL T₁).unique
    (((b₁.hasSum_repr u).mapL T₂).congr_fun fun i ↦ by simp [hcol i])

private lemma exists_clm_isHilbertSchmidt_of_tsum_lt_top {ι₁ ι₂ : Type}
    (b₁ : HilbertBasis ι₁ ℂ (lp (fun _ : ι₁ ↦ ℂ) 2))
    (b₂ : HilbertBasis ι₂ ℂ (lp (fun _ : ι₂ ↦ ℂ) 2))
    (hb₂ : ∀ (j : ι₂) (v : lp (fun _ : ι₂ ↦ ℂ) 2), ⟪b₂ j, v⟫_ℂ = v j) (a : ι₂ → ι₁ → ℂ)
    (hsum : (∑' i : ι₁, ∑' j : ι₂, ENNReal.ofReal (‖a j i‖ ^ 2)) < ∞) :
    ∃ S : lp (fun _ : ι₁ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι₂ ↦ ℂ) 2,
      S.IsHilbertSchmidt ∧ ∀ (j : ι₂) (i : ι₁), ⟪b₂ j, S (b₁ i)⟫_ℂ = a j i := by
  have hrow_ne_top (i : ι₁) : (∑' j : ι₂, ENNReal.ofReal (‖a j i‖ ^ 2)) ≠ ∞ :=
    ((le_tsum (fun i' : ι₁ ↦ ∑' j : ι₂, ENNReal.ofReal (‖a j i'‖ ^ 2)) i).trans_lt hsum).ne
  have hrow_sum (i : ι₁) : Summable (fun j : ι₂ ↦ ‖a j i‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.summable_toReal (hrow_ne_top i)
  let col : ι₁ → lp (fun _ : ι₂ ↦ ℂ) 2 := fun i ↦
    ⟨fun j ↦ a j i, (memℓp_gen_iff (by norm_num)).mpr (by simpa using hrow_sum i)⟩
  have hcol_sq (i : ι₁) : ‖col i‖ ^ 2 = ∑' j : ι₂, ‖a j i‖ ^ 2 := by
    simpa using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (col i)
  have hcol_ne_top : (∑' i : ι₁, ENNReal.ofReal (‖col i‖ ^ 2)) ≠ ∞ := by
    have heq : (fun i : ι₁ ↦ ENNReal.ofReal (‖col i‖ ^ 2)) =
        fun i : ι₁ ↦ ∑' j : ι₂, ENNReal.ofReal (‖a j i‖ ^ 2) :=
      funext fun i ↦ by
        rw [hcol_sq i, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) (hrow_sum i)]
    rw [heq]; exact hsum.ne
  have hcol_sum : Summable (fun i : ι₁ ↦ ‖col i‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.summable_toReal hcol_ne_top
  let fcol : ℓ²(ι₁, lp (fun _ : ι₂ ↦ ℂ) 2) :=
    ⟨col, (memℓp_gen_iff (by norm_num)).mpr (by simpa using hcol_sum)⟩
  refine ⟨b₁.columnOperator fcol, ?_, fun j i ↦ ?_⟩
  · rw [(b₁.columnOperator fcol).isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top b₁]; simp
  · rw [hb₂, b₁.columnOperator_apply_self fcol i]

private lemma halfInt_addToInt_eq (x y : HalfInt) : x.addToInt y = x.toInt + y.toInt + 1 := by
  have h := HalfInt.addToInt_neg_left (-x) y
  rw [HalfInt.neg_neg, HalfInt.neg_toInt] at h; linarith

private lemma exists_jCoeff_geom_bound {t t' : ParamSeq} {R₁ R₂ : ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂) :
    ∃ C q : ℝ, 0 ≤ C ∧ 0 ≤ q ∧ q < 1 ∧ ∀ m : ℤ, ‖jCoeff m t t'‖ ≤ C * q ^ m.natAbs := by
  obtain ⟨ρ, hρ1, hρmin⟩ := exists_between
    (lt_min (hasAnalyticRadius_def t R₁ ▸ ht).1 (hasAnalyticRadius_def t' R₂ ▸ ht').1)
  obtain ⟨C, hC0, hbd⟩ := norm_jCoeff_le ht ht' hρ1
    (lt_of_lt_of_le hρmin (min_le_left _ _)) (lt_of_lt_of_le hρmin (min_le_right _ _))
  have hr1 : 1 < Real.sqrt ρ := (Real.lt_sqrt (by norm_num)).mpr (by simpa using hρ1)
  refine ⟨C, (Real.sqrt ρ)⁻¹, hC0, inv_nonneg.mpr (by linarith), inv_lt_one_of_one_lt₀ hr1,
    fun m ↦ ?_⟩
  rw [show ((Real.sqrt ρ)⁻¹) ^ m.natAbs = (Real.sqrt ρ) ^ (-|m|) by
    rw [← Int.natCast_natAbs m, zpow_neg, zpow_natCast, inv_pow]]
  exact hbd m

private lemma tsum_comp_le_tsum_of_nonneg_inj {α β : Type*} {f : β → ℝ}
    (hf0 : ∀ b, 0 ≤ f b) (hf : Summable f) {g : α → β} (hg : Function.Injective g) :
    (∑' a : α, f (g a)) ≤ ∑' b : β, f b := by
  classical
  refine (hf.comp_injective hg).tsum_le_of_sum_le fun s ↦
    (Finset.sum_map s ⟨g, hg⟩ f).symm.trans_le (hf.sum_le_tsum _ fun b _ ↦ hf0 b)

private lemma summable_norm_jCoeff_sq {t t' : ParamSeq} {R₁ R₂ : ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂) :
    Summable (fun m : ℤ ↦ ‖jCoeff m t t'‖ ^ 2) := by
  obtain ⟨C, q, _, _, hq1, hbd⟩ := exists_jCoeff_geom_bound ht ht'
  have hgeom : Summable (fun k : ℕ ↦ C ^ 2 * (q ^ 2) ^ k) :=
    (summable_geometric_of_lt_one (sq_nonneg q) (by nlinarith)).mul_left (C ^ 2)
  have hterm (m : ℤ) : ‖jCoeff m t t'‖ ^ 2 ≤ C ^ 2 * (q ^ 2) ^ m.natAbs :=
    (pow_le_pow_left₀ (norm_nonneg _) (hbd m) 2).trans_eq (by ring)
  exact summable_int_iff_summable_nat_and_neg.mpr
    ⟨hgeom.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun k ↦ by simpa using hterm (k : ℤ),
      hgeom.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun k ↦ by simpa using hterm (-(k : ℤ))⟩

private lemma tsum_tsum_hankelEntry_lt_top {t t' : ParamSeq} {R₁ R₂ : ℝ} {σ : HalfInt → ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂)
    (hσ : IsSummableNegWeight σ) (n : ℤ) :
    (∑' k : HalfInt, ∑' x : {x : HalfInt // n ≤ x.toInt},
      ENNReal.ofReal (‖(Real.sqrt (σ k) : ℂ) * jCoeff (x.1.addToInt k) t t'‖ ^ 2)) < ∞ := by
  obtain ⟨C, q, _, _, hq1, hbd⟩ := exists_jCoeff_geom_bound ht ht'
  have hq2_0 : 0 ≤ q ^ 2 := sq_nonneg q
  have hq2_1 : q ^ 2 < 1 := by nlinarith
  have hj_sum : Summable (fun m : ℤ ↦ ‖jCoeff m t t'‖ ^ 2) := summable_norm_jCoeff_sq ht ht'
  let g : HalfInt → {x : HalfInt // n ≤ x.toInt} → ℝ :=
    fun k x ↦ ‖(Real.sqrt (σ k) : ℂ) * jCoeff (x.1.addToInt k) t t'‖ ^ 2
  have hg_eq (k : HalfInt) (x : {x : HalfInt // n ≤ x.toInt}) :
      g k x = σ k * ‖jCoeff (x.1.addToInt k) t t'‖ ^ 2 := by
    dsimp only [g]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (hσ.nonneg k)]
  have hinj_x (k : HalfInt) :
      Function.Injective (fun x : {x : HalfInt // n ≤ x.toInt} ↦ x.1.addToInt k) := by
    intro x₁ x₂ hx; dsimp only at hx
    rw [halfInt_addToInt_eq, halfInt_addToInt_eq] at hx
    exact Subtype.ext (HalfInt.ext (by omega))
  have hrow_sum (k : HalfInt) : Summable (g k) := by
    rw [funext (hg_eq k)]; exact (hj_sum.comp_injective (hinj_x k)).mul_left (σ k)
  have hrow_le_tot (k : HalfInt) :
      (∑' x, g k x) ≤ σ k * ∑' m : ℤ, ‖jCoeff m t t'‖ ^ 2 := by
    simp_rw [hg_eq k]; rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left
      (tsum_comp_le_tsum_of_nonneg_inj (fun _ ↦ sq_nonneg _) hj_sum (hinj_x k)) (hσ.nonneg k)
  have hsum_neg : Summable (fun m : ℕ ↦ ∑' x, g ⟨-(m : ℤ) - 1⟩ x) :=
    (hσ.summable_neg.mul_right (∑' z : ℤ, ‖jCoeff z t t'‖ ^ 2)).of_nonneg_of_le
      (fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _) fun m ↦ hrow_le_tot ⟨-(m : ℤ) - 1⟩
  have hsum_pos : Summable (fun m : ℕ ↦ ∑' x, g ⟨(m : ℤ)⟩ x) := by
    let N₀ : ℕ := (-n).toNat
    refine (summable_nat_add_iff N₀).mp ?_
    have hgeom_j : Summable (fun j : ℕ ↦ (q ^ 2) ^ j) := summable_geometric_of_lt_one hq2_0 hq2_1
    let S_q : ℝ := ∑' j : ℕ, (q ^ 2) ^ j
    refine ((summable_geometric_of_lt_one hq2_0 hq2_1).mul_left (C ^ 2 * S_q)).of_nonneg_of_le
      (fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _) fun m ↦ ?_
    let idx : {x : HalfInt // n ≤ x.toInt} → ℕ := fun x ↦ (x.1.toInt - n).toNat
    have hidx_inj : Function.Injective idx := fun x₁ x₂ hx ↦ by
      have h1 := x₁.2; have h2 := x₂.2; dsimp only [idx] at hx
      exact Subtype.ext (HalfInt.ext (by omega))
    have hpt (x : {x : HalfInt // n ≤ x.toInt}) :
        g ⟨((m + N₀ : ℕ) : ℤ)⟩ x ≤ (C ^ 2 * (q ^ 2) ^ m) * (q ^ 2) ^ (idx x) := by
      rw [hg_eq]
      have hx_le : m + idx x ≤ (x.1.addToInt ⟨((m + N₀ : ℕ) : ℤ)⟩).natAbs := by
        have hx2 := x.2; rw [halfInt_addToInt_eq]; dsimp only [idx, N₀]; omega
      have hj_le : ‖jCoeff (x.1.addToInt ⟨((m + N₀ : ℕ) : ℤ)⟩) t t'‖ ^ 2 ≤
          C ^ 2 * (q ^ 2) ^ (m + idx x) :=
        ((pow_le_pow_left₀ (norm_nonneg _) (hbd _) 2).trans_eq (by ring)).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq2_0 hq2_1.le hx_le) (sq_nonneg C))
      calc σ ⟨((m + N₀ : ℕ) : ℤ)⟩ * ‖jCoeff (x.1.addToInt ⟨((m + N₀ : ℕ) : ℤ)⟩) t t'‖ ^ 2
          ≤ 1 * (C ^ 2 * (q ^ 2) ^ (m + idx x)) :=
            mul_le_mul (hσ.le_one _) hj_le (sq_nonneg _) zero_le_one
        _ = (C ^ 2 * (q ^ 2) ^ m) * (q ^ 2) ^ (idx x) := by rw [pow_add]; ring
    calc (∑' x, g ⟨((m + N₀ : ℕ) : ℤ)⟩ x)
        ≤ ∑' x, (C ^ 2 * (q ^ 2) ^ m) * (q ^ 2) ^ (idx x) :=
          (hrow_sum _).tsum_le_tsum hpt ((hgeom_j.comp_injective hidx_inj).mul_left _)
      _ = (C ^ 2 * (q ^ 2) ^ m) * ∑' x, (q ^ 2) ^ (idx x) := tsum_mul_left
      _ ≤ (C ^ 2 * (q ^ 2) ^ m) * S_q := mul_le_mul_of_nonneg_left
          (tsum_comp_le_tsum_of_nonneg_inj (fun _ ↦ by positivity) hgeom_j hidx_inj) (by positivity)
      _ = (C ^ 2 * S_q) * (q ^ 2) ^ m := by ring
  have hsum_all : Summable (fun k : HalfInt ↦ ∑' x, g k x) :=
    (HalfInt.summable_iff_nat _).mpr ⟨hsum_pos, hsum_neg⟩
  have h1 (k : HalfInt) : (∑' x, ENNReal.ofReal (g k x)) = ENNReal.ofReal (∑' x, g k x) :=
    (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) (hrow_sum k)).symm
  rw [tsum_congr h1, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _)
    hsum_all]
  exact ENNReal.ofReal_lt_top

/-! ### Hilbert–Schmidt Hankel operators and restricted correlation kernel -/

/-- Left weighted Hankel operator
$\mathbf{1}_{\{n+1/2, \dots\}} H_{t,t'} \sqrt{\sigma} : \ell^2(\mathbb{Z}') \to
\ell^2\{n + 1/2, \dots\}$ with matrix coefficients $\sqrt{\sigma(k)}\, J_{x+k}(t, t')$, totalized
to `0` when no bounded operator realizes those coefficients. -/
noncomputable def hankelLeftCLM (t t' : ParamSeq) (σ : HalfInt → ℝ) (n : ℤ) :
    FullLatticeSpace →L[ℂ] HalfLineSpace n := by
  classical
  exact if h : ∃ T : FullLatticeSpace →L[ℂ] HalfLineSpace n,
      ∀ (x : {x : HalfInt // n ≤ x.toInt}) (k : HalfInt),
        ⟪basisHalfLine n x, T (basisFull k)⟫_ℂ =
          (Real.sqrt (σ k) : ℂ) * jCoeff (x.1.addToInt k) t t' then
    h.choose
  else 0

private lemma hankelLeftCLM_eq_of_inner {t t' : ParamSeq} {σ : HalfInt → ℝ} {n : ℤ}
    {T : FullLatticeSpace →L[ℂ] HalfLineSpace n}
    (hT : ∀ (x : {x : HalfInt // n ≤ x.toInt}) (k : HalfInt),
      ⟪basisHalfLine n x, T (basisFull k)⟫_ℂ =
        (Real.sqrt (σ k) : ℂ) * jCoeff (x.1.addToInt k) t t') :
    hankelLeftCLM t t' σ n = T := by
  classical
  have hex : ∃ S : FullLatticeSpace →L[ℂ] HalfLineSpace n,
      ∀ (x : {x : HalfInt // n ≤ x.toInt}) (k : HalfInt),
        ⟪basisHalfLine n x, S (basisFull k)⟫_ℂ =
          (Real.sqrt (σ k) : ℂ) * jCoeff (x.1.addToInt k) t t' := ⟨T, hT⟩
  rw [hankelLeftCLM, dite_eq_left hex]
  exact ext_of_inner_hilbertBasis basisFull (basisHalfLine n) fun x k ↦ by
    rw [hex.choose_spec x k, hT x k]

/-- Right weighted Hankel operator
$\sqrt{\sigma} \check{H}_{t,t'} \mathbf{1}_{\{n+1/2, \dots\}} :
\ell^2\{n + 1/2, \dots\} \to \ell^2(\mathbb{Z}')$ with matrix coefficients
$\sqrt{\sigma(k)}\, J_{-y-k}(-t, -t')$, totalized to `0` when no bounded operator realizes those
coefficients. -/
noncomputable def hankelRightCLM (t t' : ParamSeq) (σ : HalfInt → ℝ) (n : ℤ) :
    HalfLineSpace n →L[ℂ] FullLatticeSpace := by
  classical
  exact if h : ∃ T : HalfLineSpace n →L[ℂ] FullLatticeSpace,
      ∀ (k : HalfInt) (y : {y : HalfInt // n ≤ y.toInt}),
        ⟪basisFull k, T (basisHalfLine n y)⟫_ℂ =
          (Real.sqrt (σ k) : ℂ) * jCoeff (-y.1.addToInt k) (-t) (-t') then
    h.choose
  else 0

private lemma hankelRightCLM_eq_of_inner {t t' : ParamSeq} {σ : HalfInt → ℝ} {n : ℤ}
    {T : HalfLineSpace n →L[ℂ] FullLatticeSpace}
    (hT : ∀ (k : HalfInt) (y : {y : HalfInt // n ≤ y.toInt}),
      ⟪basisFull k, T (basisHalfLine n y)⟫_ℂ =
        (Real.sqrt (σ k) : ℂ) * jCoeff (-y.1.addToInt k) (-t) (-t')) :
    hankelRightCLM t t' σ n = T := by
  classical
  have hex : ∃ S : HalfLineSpace n →L[ℂ] FullLatticeSpace,
      ∀ (k : HalfInt) (y : {y : HalfInt // n ≤ y.toInt}),
        ⟪basisFull k, S (basisHalfLine n y)⟫_ℂ =
          (Real.sqrt (σ k) : ℂ) * jCoeff (-y.1.addToInt k) (-t) (-t') := ⟨T, hT⟩
  rw [hankelRightCLM, dite_eq_left hex]
  exact ext_of_inner_hilbertBasis (basisHalfLine n) basisFull fun k y ↦ by
    rw [hex.choose_spec k y, hT k y]

private lemma exists_hankelLeft_hs {t t' : ParamSeq} {R₁ R₂ : ℝ} {σ : HalfInt → ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂)
    (hσ : IsSummableNegWeight σ) (n : ℤ) :
    ∃ S : FullLatticeSpace →L[ℂ] HalfLineSpace n, S.IsHilbertSchmidt ∧
      ∀ (x : {x : HalfInt // n ≤ x.toInt}) (k : HalfInt),
        ⟪basisHalfLine n x, S (basisFull k)⟫_ℂ =
          (Real.sqrt (σ k) : ℂ) * jCoeff (x.1.addToInt k) t t' :=
  exists_clm_isHilbertSchmidt_of_tsum_lt_top basisFull (basisHalfLine n)
    (inner_basisHalfLine_left n)
    (fun x k ↦ (Real.sqrt (σ k) : ℂ) * jCoeff (x.1.addToInt k) t t')
    (tsum_tsum_hankelEntry_lt_top ht ht' hσ n)

private lemma exists_hankelRight_hs {t t' : ParamSeq} {R₁ R₂ : ℝ} {σ : HalfInt → ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂)
    (hσ : IsSummableNegWeight σ) (n : ℤ) :
    ∃ S : HalfLineSpace n →L[ℂ] FullLatticeSpace, S.IsHilbertSchmidt ∧
      ∀ (k : HalfInt) (y : {y : HalfInt // n ≤ y.toInt}),
        ⟪basisFull k, S (basisHalfLine n y)⟫_ℂ =
          (Real.sqrt (σ k) : ℂ) * jCoeff (-y.1.addToInt k) (-t) (-t') := by
  refine exists_clm_isHilbertSchmidt_of_tsum_lt_top (basisHalfLine n) basisFull
    inner_basisFull_left
    (fun k y ↦ (Real.sqrt (σ k) : ℂ) * jCoeff (-y.1.addToInt k) (-t) (-t')) ?_
  rw [tsum_comm]
  simpa only [jCoeff_neg_neg_neg] using tsum_tsum_hankelEntry_lt_top ht' ht hσ n

/-- Under analyticity of $t, t'$ and `IsSummableNegWeight σ`, the left Hankel factor
`hankelLeftCLM t t' σ n` is a Hilbert–Schmidt operator. -/
theorem isHilbertSchmidt_hankelLeftCLM {t t' : ParamSeq} {R₁ R₂ : ℝ} {σ : HalfInt → ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂)
    (hσ : IsSummableNegWeight σ) (n : ℤ) : (hankelLeftCLM t t' σ n).IsHilbertSchmidt := by
  obtain ⟨S, hS_hs, hS_in⟩ := exists_hankelLeft_hs ht ht' hσ n
  rwa [hankelLeftCLM_eq_of_inner hS_in]

/-- Matrix entries of `hankelLeftCLM` in the canonical Hilbert bases under analyticity and
summable negative-tail weight hypotheses. -/
theorem inner_hankelLeftCLM_basis {t t' : ParamSeq} {R₁ R₂ : ℝ} {σ : HalfInt → ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂)
    (hσ : IsSummableNegWeight σ) (n : ℤ) (x : {x : HalfInt // n ≤ x.toInt}) (k : HalfInt) :
    ⟪basisHalfLine n x, hankelLeftCLM t t' σ n (basisFull k)⟫_ℂ =
      (Real.sqrt (σ k) : ℂ) * jCoeff (x.1.addToInt k) t t' := by
  obtain ⟨S, _, hS_in⟩ := exists_hankelLeft_hs ht ht' hσ n
  rw [hankelLeftCLM_eq_of_inner hS_in, hS_in]

/-- Under analyticity of $t, t'$ and `IsSummableNegWeight σ`, the right Hankel factor
`hankelRightCLM t t' σ n` is a Hilbert–Schmidt operator. -/
theorem isHilbertSchmidt_hankelRightCLM {t t' : ParamSeq} {R₁ R₂ : ℝ} {σ : HalfInt → ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂)
    (hσ : IsSummableNegWeight σ) (n : ℤ) : (hankelRightCLM t t' σ n).IsHilbertSchmidt := by
  obtain ⟨S, hS_hs, hS_in⟩ := exists_hankelRight_hs ht ht' hσ n
  rwa [hankelRightCLM_eq_of_inner hS_in]

/-- Matrix entries of `hankelRightCLM` in the canonical Hilbert bases under analyticity and
summable negative-tail weight hypotheses. -/
theorem inner_hankelRightCLM_basis {t t' : ParamSeq} {R₁ R₂ : ℝ} {σ : HalfInt → ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂)
    (hσ : IsSummableNegWeight σ) (n : ℤ) (k : HalfInt) (y : {y : HalfInt // n ≤ y.toInt}) :
    ⟪basisFull k, hankelRightCLM t t' σ n (basisHalfLine n y)⟫_ℂ =
      (Real.sqrt (σ k) : ℂ) * jCoeff (-y.1.addToInt k) (-t) (-t') := by
  obtain ⟨S, _, hS_in⟩ := exists_hankelRight_hs ht ht' hσ n
  rw [hankelRightCLM_eq_of_inner hS_in, hS_in]

/-- Restriction of the correlation kernel $K_{t,t',\sigma}$ to the half-line Hilbert space
$\ell^2\{n + 1/2, n + 3/2, \dots\}$, defined as the composition of the weighted Hankel operators
`hankelLeftCLM` and `hankelRightCLM`. -/
noncomputable def kernelRestrictCLM (t t' : ParamSeq) (σ : HalfInt → ℝ) (n : ℤ) :
    HalfLineSpace n →L[ℂ] HalfLineSpace n :=
  hankelLeftCLM t t' σ n ∘L hankelRightCLM t t' σ n

/-- Definitional factorization of `kernelRestrictCLM`. -/
theorem kernelRestrictCLM_def (t t' : ParamSeq) (σ : HalfInt → ℝ) (n : ℤ) :
    kernelRestrictCLM t t' σ n = hankelLeftCLM t t' σ n ∘L hankelRightCLM t t' σ n := (rfl)

/-- The `(x, y)` matrix entry of `kernelRestrictCLM t t' σ n` on `HalfLineSpace n` equals the
correlation kernel `kernelCoeff t t' (fun k ↦ (σ k : ℂ)) x.1 y.1`. -/
theorem inner_kernelRestrictCLM_basis {t t' : ParamSeq} {R₁ R₂ : ℝ} {σ : HalfInt → ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂)
    (hσ : IsSummableNegWeight σ) (n : ℤ) (x y : {z : HalfInt // n ≤ z.toInt}) :
    ⟪basisHalfLine n x, kernelRestrictCLM t t' σ n (basisHalfLine n y)⟫_ℂ =
      kernelCoeff t t' (fun k ↦ (σ k : ℂ)) x.1 y.1 := by
  rw [kernelRestrictCLM_def, ContinuousLinearMap.comp_apply, kernelCoeff_def]
  have hu : HasSum (fun k : HalfInt ↦
      ⟪basisFull k, hankelRightCLM t t' σ n (basisHalfLine n y)⟫_ℂ • basisFull k)
      (hankelRightCLM t t' σ n (basisHalfLine n y)) := by
    simpa only [basisFull.repr_apply_apply] using
      basisFull.hasSum_repr (hankelRightCLM t t' σ n (basisHalfLine n y))
  have hsum := (hu.mapL (hankelLeftCLM t t' σ n)).mapL (innerSL ℂ (basisHalfLine n x))
  refine hsum.tsum_eq.symm.trans (tsum_congr fun k ↦ ?_)
  rw [map_smul, innerSL_apply_apply, inner_smul_right,
    inner_hankelRightCLM_basis ht ht' hσ n k y, inner_hankelLeftCLM_basis ht ht' hσ n x k]
  have hsq : (Real.sqrt (σ k) : ℂ) * (Real.sqrt (σ k) : ℂ) = (σ k : ℂ) := by
    norm_cast; exact Real.mul_self_sqrt (hσ.nonneg k)
  linear_combination jCoeff (x.1.addToInt k) t t' * jCoeff (-y.1.addToInt k) (-t) (-t') * hsq

/-! ### Trace-class property and the Fredholm $\tau$-function -/

/-- For analytic parameter sequences $t, t'$ and any summable negative-tail weight $\sigma$, the
half-line restriction `kernelRestrictCLM t t' σ n` has finite singular-value nuclear gauge. -/
theorem kernelRestrictCLM_nuclearENorm_lt_top {t t' : ParamSeq} {R₁ R₂ : ℝ} {σ : HalfInt → ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂)
    (hσ : IsSummableNegWeight σ) (n : ℤ) :
    (kernelRestrictCLM t t' σ n).nuclearENorm < ∞ := by
  rw [kernelRestrictCLM_def]
  exact (isHilbertSchmidt_hankelLeftCLM ht ht' hσ n).nuclearENorm_comp_lt_top
    (isHilbertSchmidt_hankelRightCLM ht ht' hσ n)

/-- For analytic parameter sequences $t, t'$ and any summable negative-tail weight $\sigma$, the
restriction of $K_{t,t',\sigma}$ to $\ell^2\{n + 1/2, n + 3/2, \dots\}$ belongs to the trace-class
operator ideal for every $n \in \mathbb{Z}$. -/
theorem kernelRestrictCLM_mem_traceClass {t t' : ParamSeq} {R₁ R₂ : ℝ} {σ : HalfInt → ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂)
    (hσ : IsSummableNegWeight σ) (n : ℤ) :
    kernelRestrictCLM t t' σ n ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (HalfLineSpace n) (HalfLineSpace n)).finiteSubmodule := by
  rw [kernelRestrictCLM_def]
  exact (isHilbertSchmidt_hankelLeftCLM ht ht' hσ n).comp_mem_traceClass
    (isHilbertSchmidt_hankelRightCLM ht ht' hσ n)

/-- Fredholm determinant $\tau$-function
$\tau_n(t, t'; \sigma) := Z_{t,t'} \det(I - K_{t,t',\sigma})_{\ell^2\{n + 1/2, n + 3/2, \dots\}}$.
-/
noncomputable def tauFn (n : ℤ) (t t' : ParamSeq) (σ : HalfInt → ℝ) : ℂ :=
  zPartFn t t' * (-kernelRestrictCLM t t' σ n).fredholmDet

/-- Definitional formula for `tauFn`. -/
theorem tauFn_def (n : ℤ) (t t' : ParamSeq) (σ : HalfInt → ℝ) :
    tauFn n t t' σ = zPartFn t t' * (-kernelRestrictCLM t t' σ n).fredholmDet := (rfl)

/-- For the identically zero weight, the restricted correlation operator vanishes. -/
@[simp]
theorem kernelRestrictCLM_zero_weight (t t' : ParamSeq) (n : ℤ) : kernelRestrictCLM t t' 0 n = 0 :=
  by rw [kernelRestrictCLM_def, hankelLeftCLM_eq_of_inner (T := 0) fun x k ↦ by simp,
    ContinuousLinearMap.zero_comp]

/-- For the zero weight, `tauFn n t t' 0` reduces to the partition function `zPartFn t t'`. -/
@[simp]
theorem tauFn_zero_weight (n : ℤ) (t t' : ParamSeq) : tauFn n t t' 0 = zPartFn t t' := by
  rw [tauFn_def, kernelRestrictCLM_zero_weight, neg_zero, ContinuousLinearMap.fredholmDet_zero,
    mul_one]

/-! ### Dual Hankel operator and finite-window principal-minor expansion -/

/-- Dual Hankel product $\sqrt{\sigma} \check{H}_{t,t'} \mathbf{1}_{\{n+1/2, \dots\}} H_{t,t'}
\sqrt{\sigma}$ acting on the full lattice Hilbert space $\ell^2(\mathbb{Z}', \mathbb{C})$. -/
noncomputable def hankelDualCLM (t t' : ParamSeq) (σ : HalfInt → ℝ) (n : ℤ) :
    FullLatticeSpace →L[ℂ] FullLatticeSpace :=
  hankelRightCLM t t' σ n ∘L hankelLeftCLM t t' σ n

/-- Definitional factorization of `hankelDualCLM`. -/
theorem hankelDualCLM_def (t t' : ParamSeq) (σ : HalfInt → ℝ) (n : ℤ) :
    hankelDualCLM t t' σ n = hankelRightCLM t t' σ n ∘L hankelLeftCLM t t' σ n := (rfl)

/-- Under analyticity of $t, t'$ and `IsSummableNegWeight σ`, the dual Hankel operator
`hankelDualCLM t t' σ n` has finite singular-value nuclear gauge on `FullLatticeSpace`. -/
theorem hankelDualCLM_nuclearENorm_lt_top {t t' : ParamSeq} {R₁ R₂ : ℝ} {σ : HalfInt → ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂)
    (hσ : IsSummableNegWeight σ) (n : ℤ) : (hankelDualCLM t t' σ n).nuclearENorm < ∞ := by
  rw [hankelDualCLM_def]
  exact (isHilbertSchmidt_hankelRightCLM ht ht' hσ n).nuclearENorm_comp_lt_top
    (isHilbertSchmidt_hankelLeftCLM ht ht' hσ n)

/-- Sylvester swap identity for the half-line correlation operator:
$\det(I - K_{t,t',\sigma})_{\ell^2\{n+1/2, \dots\}} =
\det(I - \sqrt{\sigma} \check{H}_{t,t'} \mathbf{1}_{\{n+1/2, \dots\}} H_{t,t'}
\sqrt{\sigma})_{\ell^2(\mathbb{Z}')}$. -/
theorem fredholmDet_neg_kernelRestrictCLM_eq_dual {t t' : ParamSeq} {R₁ R₂ : ℝ} {σ : HalfInt → ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂)
    (hσ : IsSummableNegWeight σ) (n : ℤ) :
    (-kernelRestrictCLM t t' σ n).fredholmDet = (-hankelDualCLM t t' σ n).fredholmDet := by
  rw [kernelRestrictCLM_def, hankelDualCLM_def, ← ContinuousLinearMap.neg_comp,
    ← ContinuousLinearMap.comp_neg]
  exact ContinuousLinearMap.fredholmDet_comp_comm_of_isHilbertSchmidt
    (isHilbertSchmidt_hankelLeftCLM ht ht' hσ n).neg
    (isHilbertSchmidt_hankelRightCLM ht ht' hσ n)

private def shiftHalfIntEquiv (n : ℤ) : HalfInt ≃ HalfInt where
  toFun x := x.addInt n
  invFun y := y.addInt (-n)
  left_inv x := by dsimp only; rw [HalfInt.addInt_add, add_neg_cancel, HalfInt.addInt_zero]
  right_inv y := by dsimp only; rw [HalfInt.addInt_add, neg_add_cancel, HalfInt.addInt_zero]

/-- Matrix entries of `hankelDualCLM t t' σ n` on `FullLatticeSpace`: the `(k, l)` coefficient
equals $\sqrt{\sigma(k)} \sqrt{\sigma(l)}\, K_{t,t',\mathbf{1}_{\mathbb{Z}'_{>0}}}(l + n, k + n)$.
-/
theorem inner_hankelDualCLM_basis {t t' : ParamSeq} {R₁ R₂ : ℝ} {σ : HalfInt → ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂)
    (hσ : IsSummableNegWeight σ) (n : ℤ) (k l : HalfInt) :
    ⟪basisFull k, hankelDualCLM t t' σ n (basisFull l)⟫_ℂ =
      (Real.sqrt (σ k) : ℂ) * (Real.sqrt (σ l) : ℂ) *
        kernelCoeff t t' (fun w ↦ (HalfInt.posIndicator w : ℂ)) (l.addInt n) (k.addInt n) := by
  rw [hankelDualCLM_def, ContinuousLinearMap.comp_apply, kernelCoeff_def]
  have hv : HasSum (fun y : {y : HalfInt // n ≤ y.toInt} ↦
      ⟪basisHalfLine n y, hankelLeftCLM t t' σ n (basisFull l)⟫_ℂ • basisHalfLine n y)
      (hankelLeftCLM t t' σ n (basisFull l)) := by
    simpa only [(basisHalfLine n).repr_apply_apply] using
      (basisHalfLine n).hasSum_repr (hankelLeftCLM t t' σ n (basisFull l))
  have hsum := (hv.mapL (hankelRightCLM t t' σ n)).mapL (innerSL ℂ (basisFull k))
  have htsum_lhs : ⟪basisFull k, hankelRightCLM t t' σ n (hankelLeftCLM t t' σ n (basisFull l))⟫_ℂ =
      (Real.sqrt (σ k) : ℂ) * (Real.sqrt (σ l) : ℂ) *
        ∑' y : {y : HalfInt // n ≤ y.toInt},
          jCoeff (y.1.addToInt l) t t' * jCoeff (-y.1.addToInt k) (-t) (-t') := by
    rw [← tsum_mul_left]
    refine hsum.tsum_eq.symm.trans (tsum_congr fun y ↦ ?_)
    rw [map_smul, innerSL_apply_apply, inner_smul_right,
      inner_hankelLeftCLM_basis ht ht' hσ n y l, inner_hankelRightCLM_basis ht ht' hσ n k y]
    ring
  rw [htsum_lhs]; congr 1
  change (∑' y : ↑{y : HalfInt | n ≤ y.toInt},
      jCoeff (y.1.addToInt l) t t' * jCoeff (-y.1.addToInt k) (-t) (-t')) = _
  rw [tsum_subtype {y : HalfInt | n ≤ y.toInt}
    (fun y ↦ jCoeff (y.addToInt l) t t' * jCoeff (-y.addToInt k) (-t) (-t')),
    ← (shiftHalfIntEquiv n).tsum_eq]
  refine tsum_congr fun w ↦ ?_
  have he : shiftHalfIntEquiv n w = w.addInt n := rfl
  rw [he, Set.indicator_apply, HalfInt.posIndicator_apply,
    HalfInt.addToInt_addInt_left, HalfInt.addToInt_addInt_left,
    HalfInt.addToInt_addInt_left, HalfInt.addToInt_addInt_left,
    HalfInt.addToInt_comm w l, HalfInt.addToInt_comm w k]
  by_cases hw : 0 ≤ w.toInt
  · have hm : w.addInt n ∈ {y : HalfInt | n ≤ y.toInt} := by
      change n ≤ (w.addInt n).toInt; rw [HalfInt.addInt_toInt]; omega
    rw [ite_eq_left hm, ite_eq_left hw, Complex.ofReal_one, one_mul]
  · have hm : w.addInt n ∉ {y : HalfInt | n ≤ y.toInt} := by
      change ¬ n ≤ (w.addInt n).toInt; rw [HalfInt.addInt_toInt]; omega
    rw [ite_eq_right hm, ite_eq_right hw, Complex.ofReal_zero, zero_mul, zero_mul]

/-! ### Private matrix principal-minor expansion helpers -/

private lemma det_one_sub_eq_sum_submatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) :
    ((1 : Matrix ι ι ℂ) - M).det =
      ∑ U : Finset ι, (-1 : ℂ) ^ U.card *
        (M.submatrix Subtype.val Subtype.val : Matrix U U ℂ).det := by
  let D := (Matrix.detRowAlternating : (ι → ℂ) [⋀^ι]→ₗ[ℂ] ℂ)
  rw [show ((1 : Matrix ι ι ℂ) - M).det = D (fun i ↦ (-M) i + (1 : Matrix ι ι ℂ) i) by
    rw [sub_eq_add_neg, add_comm]; rfl]
  conv_lhs =>
    rw [show (fun i ↦ (-M) i + (1 : Matrix ι ι ℂ) i) =
      (fun i ↦ (-M) i) + (fun i ↦ (1 : Matrix ι ι ℂ) i) from rfl]
  rw [D.map_add_univ]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  have hp : D (U.piecewise (fun i ↦ (-M) i) (fun i ↦ (1 : Matrix ι ι ℂ) i)) =
      ((-M).submatrix (↑) (↑) : Matrix U U ℂ).det :=
    Matrix.det_piecewise_one_eq_submatrix_det (-M) U
  rw [hp, show ((-M).submatrix (↑) (↑) : Matrix U U ℂ) = -(M.submatrix (↑) (↑)) from rfl,
    Matrix.det_neg, Fintype.card_coe]

private lemma det_one_sub_finset_eq_sum_powerset {α : Type*} [DecidableEq α]
    (S : Finset α) (f : α → α → ℂ) :
    ((1 : Matrix S S ℂ) - Matrix.of fun i j : S ↦ f i.1 j.1).det =
      ∑ X ∈ S.powerset, (-1 : ℂ) ^ X.card * (Matrix.of fun x y : X ↦ f x.1 y.1).det := by
  rw [det_one_sub_eq_sum_submatrix]
  refine Finset.sum_bij (fun (U : Finset S) _ ↦ U.map (Function.Embedding.subtype (· ∈ S)))
    (fun U _ ↦ Finset.mem_powerset.mpr fun a ha ↦ by
      obtain ⟨u, _, hu⟩ := Finset.mem_map.mp ha
      exact (Function.Embedding.coe_subtype (· ∈ S) ▸ hu) ▸ u.2)
    (fun _ _ _ _ h ↦ Finset.map_injective _ h)
    (fun X hX ↦ ⟨S.attach.filter (fun x ↦ x.1 ∈ X), Finset.mem_univ _, by
      ext a; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
        Function.Embedding.coe_subtype, Subtype.exists]
      exact ⟨fun ⟨_, _, haX, rfl⟩ ↦ haX, fun haX ↦ ⟨a, Finset.mem_powerset.mp hX haX, haX, rfl⟩⟩⟩)
    (fun U _ ↦ ?_)
  rw [Finset.card_map]; congr 1
  let X : Finset α := U.map (Function.Embedding.subtype (· ∈ S))
  let e : U ≃ X :=
    { toFun u := ⟨u.1.1, Finset.mem_map.mpr ⟨u.1, u.2, rfl⟩⟩
      invFun x := ⟨⟨x.1, by obtain ⟨u, _, hu⟩ := Finset.mem_map.mp x.2; exact
          (Function.Embedding.coe_subtype (· ∈ S) ▸ hu) ▸ u.2⟩, by
        obtain ⟨u, huU, hu⟩ := Finset.mem_map.mp x.2
        simp only [Function.Embedding.coe_subtype] at hu
        rwa [show (⟨x.1, hu ▸ u.2⟩ : S) = u from Subtype.ext hu.symm]⟩
      left_inv _ := rfl, right_inv _ := rfl }
  rw [← Matrix.det_submatrix_equiv_self e (Matrix.of fun x y : X ↦ f x.1 y.1)]; rfl

private lemma det_sqrt_conj_transpose {α : Type*} [DecidableEq α] (X : Finset α)
    (w : α → ℝ) (hw : ∀ x ∈ X, 0 ≤ w x) (K : α → α → ℂ) :
    (Matrix.of fun x y : X ↦ (Real.sqrt (w x.1) : ℂ) * (Real.sqrt (w y.1) : ℂ) * K y.1 x.1).det =
      (∏ x ∈ X, (w x : ℂ)) * (Matrix.of fun x y : X ↦ K x.1 y.1).det := by
  let d : X → ℂ := fun x ↦ (Real.sqrt (w x.1) : ℂ)
  let M : Matrix X X ℂ := Matrix.of fun x y : X ↦ K x.1 y.1
  have hmat : (Matrix.of fun x y : X ↦ d x * d y * K y.1 x.1) =
      Matrix.diagonal d * Mᵀ * Matrix.diagonal d := by
    ext x y; simp only [M, Matrix.of_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.transpose_apply, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
  change (Matrix.of fun x y : X ↦ d x * d y * K y.1 x.1).det = _
  rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose]
  have hsq : (∏ x : X, d x * d x) = ∏ x : X, (w x.1 : ℂ) := Finset.prod_congr rfl fun x _ ↦ by
    dsimp only [d]; norm_cast; exact Real.mul_self_sqrt (hw _ x.2)
  have hprod : (∏ x : X, d x) * (∏ x : X, d x) = ∏ x ∈ X, (w x : ℂ) := by
    rw [← Finset.prod_mul_distrib, hsq]; exact Finset.prod_coe_sort X (fun x ↦ (w x : ℂ))
  linear_combination M.det * hprod

private def finsetMapOrderIso {α β : Type*} (e : α ≃ β) : Finset α ≃o Finset β where
  toFun S := S.map e.toEmbedding
  invFun T := T.map e.symm.toEmbedding
  left_inv S := by ext x; simp
  right_inv T := by ext y; simp
  map_rel_iff' := Finset.map_subset_map

/-- **Finite-window principal-minor expansion of the half-line Fredholm determinant.** Under
analyticity of $t, t'$ and `IsSummableNegWeight σ`, the finite principal-minor sums over
$X \subseteq S$ converge along `Filter.atTop` on `Finset HalfInt` to
`(-kernelRestrictCLM t t' σ n).fredholmDet`. -/
theorem tendsto_minor_sum_fredholmDet_kernelRestrictCLM {t t' : ParamSeq} {R₁ R₂ : ℝ}
    {σ : HalfInt → ℝ} (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂)
    (hσ : IsSummableNegWeight σ) (n : ℤ) :
    Tendsto (fun S : Finset HalfInt ↦
        ∑ X ∈ S.powerset,
          (-1 : ℂ) ^ X.card * (∏ x ∈ X, (σ (x.addInt (-n)) : ℂ)) *
            (Matrix.of fun x y : X ↦
              kernelCoeff t t' (fun w ↦ (HalfInt.posIndicator w : ℂ)) x.1 y.1).det)
      atTop (𝓝 ((-kernelRestrictCLM t t' σ n).fredholmDet)) := by
  rw [fredholmDet_neg_kernelRestrictCLM_eq_dual ht ht' hσ n]
  have hneg_lt : (-hankelDualCLM t t' σ n).nuclearENorm < ∞ := by
    rw [ContinuousLinearMap.nuclearENorm_neg]; exact hankelDualCLM_nuclearENorm_lt_top ht ht' hσ n
  let e : HalfInt ≃ HalfInt := shiftHalfIntEquiv (-n)
  refine ((ContinuousLinearMap.tendsto_det_one_add_matrix_hilbertBasis basisFull hneg_lt).comp
    (finsetMapOrderIso e).tendsto_atTop).congr fun S ↦ ?_
  dsimp only [Function.comp_apply]
  rw [show finsetMapOrderIso e S = S.map e.toEmbedding from rfl]
  let T : Finset HalfInt := S.map e.toEmbedding
  let eqv : S ≃ T :=
    { toFun x := ⟨e x.1, Finset.mem_map_of_mem e.toEmbedding x.2⟩
      invFun y := ⟨e.symm y.1, by obtain ⟨a, haS, ha⟩ := Finset.mem_map.mp y.2; simp only
          [Equiv.coe_toEmbedding] at ha; rwa [← ha, e.symm_apply_apply]⟩
      left_inv x := Subtype.ext (e.symm_apply_apply x.1)
      right_inv y := Subtype.ext (e.apply_symm_apply y.1) }
  let A_T : Matrix T T ℂ := (1 : Matrix T T ℂ) +
    Matrix.of fun i j : T ↦ ⟪basisFull i.1, (-hankelDualCLM t t' σ n) (basisFull j.1)⟫_ℂ
  change A_T.det = _
  rw [← Matrix.det_submatrix_equiv_self eqv A_T]
  let f : HalfInt → HalfInt → ℂ := fun a b ↦
    (Real.sqrt (σ (a.addInt (-n))) : ℂ) * (Real.sqrt (σ (b.addInt (-n))) : ℂ) *
      kernelCoeff t t' (fun w ↦ (HalfInt.posIndicator w : ℂ)) b a
  have hsub : A_T.submatrix eqv eqv = (1 : Matrix S S ℂ) - Matrix.of fun a b : S ↦ f a.1 b.1 := by
    ext a b
    simp only [A_T, Matrix.submatrix_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
      eqv.injective.eq_iff, Matrix.of_apply, neg_apply, inner_neg_right, sub_eq_add_neg]
    congr 2
    rw [show (eqv a).1 = a.1.addInt (-n) from rfl, show (eqv b).1 = b.1.addInt (-n) from rfl,
      inner_hankelDualCLM_basis ht ht' hσ n, HalfInt.addInt_add, HalfInt.addInt_add,
      neg_add_cancel, HalfInt.addInt_zero, HalfInt.addInt_zero]
  rw [hsub, det_one_sub_finset_eq_sum_powerset S f]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  rw [det_sqrt_conj_transpose X (fun x ↦ σ (x.addInt (-n))) (fun x _ ↦ hσ.nonneg _)
    (fun x y ↦ kernelCoeff t t' (fun w ↦ (HalfInt.posIndicator w : ℂ)) x y), mul_assoc]

/-- **Finite-window principal-minor expansion of the Fredholm $\tau$-function.** Under analyticity
of $t, t'$ and `IsSummableNegWeight σ`, multiplying the finite-window principal-minor sum by
$Z_{t,t'}$ converges along `Filter.atTop` on `Finset HalfInt` to `tauFn n t t' σ`. -/
theorem tendsto_minor_sum_tauFn {t t' : ParamSeq} {R₁ R₂ : ℝ} {σ : HalfInt → ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂)
    (hσ : IsSummableNegWeight σ) (n : ℤ) :
    Tendsto (fun S : Finset HalfInt ↦
        zPartFn t t' * ∑ X ∈ S.powerset,
          (-1 : ℂ) ^ X.card * (∏ x ∈ X, (σ (x.addInt (-n)) : ℂ)) *
            (Matrix.of fun x y : X ↦
              kernelCoeff t t' (fun w ↦ (HalfInt.posIndicator w : ℂ)) x.1 y.1).det)
      atTop (𝓝 (tauFn n t t' σ)) := by
  rw [tauFn_def]
  exact (tendsto_minor_sum_fredholmDet_kernelRestrictCLM ht ht' hσ n).const_mul (zPartFn t t')

end Papers.arxiv_2403_18141
