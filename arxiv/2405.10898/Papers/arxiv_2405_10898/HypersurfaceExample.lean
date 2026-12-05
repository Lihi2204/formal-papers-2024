module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: András Némethi, Willem Veys, "Filtrations
   associated with singularities", arXiv:2405.10898, https://arxiv.org/abs/2405.10898. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2405_10898.HypersurfaceNormalForm

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

/-!
# Three-Dimensional Quadric Hypersurface: Blowup Charts and Graded Basis (Example 4.2)

This module formalizes the iterated embedded blowup charts $X_m \to \dots \to X_0 \to \mathbb{C}^3$,
the divisorial $E_m$-valuation $\mathrm{val}_{E_m}(f) = \mathrm{ord}_{u_m}(\varphi_m(f))$, the
basis of the graded quotients $\mathcal{F}_{I, m}(\ell) / \mathcal{F}_{I, m}(\ell + 1)$, and
the first proof of the Poincaré series formula
$$(1 - t)^3 (1 - t^{m+2}) P_{\mathcal{F}_{I, m}}(t) = 1 - t^2$$
in Section 4, Example 4.2 (`\label{ex:2}`) of Némethi and Veys (`arXiv:2405.10898`).

## Main declarations

* `Papers.«arxiv-2405.10898».blowupChartHom`, `Papers.«arxiv-2405.10898».blowupChartHom_quadric`,
  `Papers.«arxiv-2405.10898».blowupChartHom_normalBasis`,
  `Papers.«arxiv-2405.10898».normalBasis_val`,
  `Papers.«arxiv-2405.10898».mem_filtration_iff_normalCoeff_eq_zero`: pullback homomorphism
  $\varphi_m$ on the $m$-th blowup chart and characterization of $\mathcal{F}_{I, m}(\ell)$.
* `Papers.«arxiv-2405.10898».quadricQuotientBasis`,
  `Papers.«arxiv-2405.10898».finrank_quadricGradedPiece`,
  `Papers.«arxiv-2405.10898».quadricGradedPieceEquivWeightedQuotient`: basis of
  $\mathcal{F}_{I, m}(\ell) / \mathcal{F}_{I, m}(\ell + 1)$ and isomorphism with the
  weighted quotient algebra $\mathbb{C}[x, y, z, w] / (z^2)$.
* `Papers.«arxiv-2405.10898».poincareSeriesQuadric`,
  `Papers.«arxiv-2405.10898».poincareSeriesQuadricLimit`,
  `Papers.«arxiv-2405.10898».poincareSeriesQuadricLimit_formula`,
  `Papers.«arxiv-2405.10898».poincareSeriesQuadric_formula_via_weightedQuotient`: first proof of
  the Poincaré series formula (`eq:NEW`).

## Source correspondence

* `main.tex` (`arXiv:2405.10898`, Section `\label{s:ex}`,
  Example `\label{ex:2}`, lines 902–948):
  * Iterated blowup chart & $E_m$-valuation: `blowupChartHom`, `blowupChartHom_quadric`,
    `blowupChartHom_normalBasis`, `normalBasis_val`, `quadricFiltrationF`,
    `mem_filtration_iff_normalCoeff_eq_zero`.
  * Basis of graded pieces & first proof: `quadricQuotientBasis`, `finrank_quadricGradedPiece`,
    `quadricGradedPieceEquivWeightedQuotient`, `poincareSeriesQuadricLimit_formula`,
    `poincareSeriesQuadric_formula_via_weightedQuotient`.
-/

@[expose] public section

open scoped MvPowerSeries.WithPiTopology BigOperators

namespace Papers.arxiv_2405_10898

/-! ### 4.2.3 Iterated Blowup Coordinate Chart and $E_m$-Valuation (`lines 910–943`) -/

/-- Chart coordinate $u_m$ cutting out the exceptional divisor $E_m$ on $X_m$. -/
noncomputable def chartU : MvPowerSeries (Fin 3) ℂ := MvPowerSeries.X 0

/-- Chart coordinate $\tilde{v}_m$ on $X_m$ (so $C = \{u_m = \tilde{v}_m = 0\}$). -/
noncomputable def chartV : MvPowerSeries (Fin 3) ℂ := MvPowerSeries.X 1

/-- Chart coordinate $w_m$ along the exceptional curve $C$ on $X_m$. -/
noncomputable def chartW : MvPowerSeries (Fin 3) ℂ := MvPowerSeries.X 2

/-- Target coordinates $(u_m,\; u_m(u_m^m \tilde{v}_m + w_m^2),\; u_m w_m)$ of the $m$-th blowup
chart (`arXiv:2405.10898`, lines 918–919). -/
noncomputable def blowupChartVars (m : ℕ) : Fin 3 → MvPowerSeries (Fin 3) ℂ :=
  ![chartU, chartU * (chartU ^ m * chartV + chartW ^ 2), chartU * chartW]

lemma hasSubst_blowupChartVars (m : ℕ) : MvPowerSeries.HasSubst (blowupChartVars m) := by
  refine MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ ?_
  fin_cases i <;> simp [blowupChartVars, chartU, chartV, chartW]

/-- Pullback $\mathbb{C}$-algebra homomorphism on the relevant chart of $X_m$. -/
noncomputable def blowupChartAlgHom (m : ℕ) :
    MvPowerSeries (Fin 3) ℂ →ₐ[ℂ] MvPowerSeries (Fin 3) ℂ :=
  MvPowerSeries.substAlgHom (hasSubst_blowupChartVars m)

/-- Pullback ring homomorphism $\varphi_m : \mathbb{C}\llbracket x, y, z \rrbracket \to
\mathbb{C}\llbracket u_m, \tilde{v}_m, w_m \rrbracket$ on the relevant chart of the $m$-th
iterated blowup $X_m$, sending $x \mapsto u_m$, $y \mapsto u_m (u_m^m \tilde{v}_m + w_m^2)$,
$z \mapsto u_m w_m$ (`arXiv:2405.10898`, lines 910–924). -/
noncomputable def blowupChartHom (m : ℕ) :
    MvPowerSeries (Fin 3) ℂ →+* MvPowerSeries (Fin 3) ℂ :=
  (blowupChartAlgHom m).toRingHom

@[simp] lemma blowupChartHom_smul (m : ℕ) (c : ℂ) (x : MvPowerSeries (Fin 3) ℂ) :
    blowupChartHom m (c • x) = c • blowupChartHom m x :=
  map_smul (blowupChartAlgHom m) c x

@[simp] lemma blowupChartHom_varX (m : ℕ) : blowupChartHom m varX = chartU := by
  change (blowupChartAlgHom m) (MvPowerSeries.X 0) = chartU
  rw [blowupChartAlgHom, MvPowerSeries.substAlgHom_apply,
    MvPowerSeries.subst_X (hasSubst_blowupChartVars m)]; rfl

@[simp] lemma blowupChartHom_varY (m : ℕ) :
    blowupChartHom m varY = chartU * (chartU ^ m * chartV + chartW ^ 2) := by
  change (blowupChartAlgHom m) (MvPowerSeries.X 1) = _
  rw [blowupChartAlgHom, MvPowerSeries.substAlgHom_apply,
    MvPowerSeries.subst_X (hasSubst_blowupChartVars m)]; rfl

@[simp] lemma blowupChartHom_varZ (m : ℕ) : blowupChartHom m varZ = chartU * chartW := by
  change (blowupChartAlgHom m) (MvPowerSeries.X 2) = _
  rw [blowupChartAlgHom, MvPowerSeries.substAlgHom_apply,
    MvPowerSeries.subst_X (hasSubst_blowupChartVars m)]; rfl

/-- Pullback of the quadric equation $xy - z^2$ along the $m$-th blowup chart
(`arXiv:2405.10898`, line 919): $\varphi_m(xy - z^2) = u_m^{m+2} \tilde{v}_m$. -/
theorem blowupChartHom_quadric (m : ℕ) :
    blowupChartHom m quadricEq = chartU ^ (m + 2) * chartV := by
  rw [quadricEq_def, map_sub, map_mul, map_pow, blowupChartHom_varX, blowupChartHom_varY,
    blowupChartHom_varZ]; ring

/-- Pullback of the normal form basis element $x^i y^j z^k (xy - z^2)^l$ along the $m$-th blowup
chart (`arXiv:2405.10898`, lines 920–922):
$$\varphi_m(x^i y^j z^k (xy - z^2)^l) =
  u_m^{i + j + k + (m + 2)l} (u_m^m \tilde{v}_m + w_m^2)^j w_m^k \tilde{v}_m^l.$$ -/
theorem blowupChartHom_normalBasis (m i j l : ℕ) (k : Fin 2) :
    blowupChartHom m (normalBasisElem (i, j, k, l)) =
      chartU ^ (i + j + (k : ℕ) + (m + 2) * l) *
        (chartU ^ m * chartV + chartW ^ 2) ^ j * chartW ^ (k : ℕ) * chartV ^ l := by
  rw [normalBasisElem_def, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
    blowupChartHom_varX, blowupChartHom_varY, blowupChartHom_varZ, blowupChartHom_quadric]
  have h1 : chartU ^ i * (chartU * (chartU ^ m * chartV + chartW ^ 2)) ^ j *
      (chartU * chartW) ^ (k : ℕ) * (chartU ^ (m + 2) * chartV) ^ l =
      (chartU ^ i * chartU ^ j * chartU ^ (k : ℕ) * (chartU ^ (m + 2)) ^ l) *
        (chartU ^ m * chartV + chartW ^ 2) ^ j * chartW ^ (k : ℕ) * chartV ^ l := by
    rw [mul_pow, mul_pow, mul_pow]; ring
  rw [h1, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]

lemma coeff_chartU_pow_mul (s l c : ℕ) (Q : MvPowerSeries (Fin 3) ℂ) :
    MvPowerSeries.coeff (exp3 s l c) (chartU ^ s * Q) =
      MvPowerSeries.coeff (exp3 0 l c) Q := by
  have hU : (chartU ^ s : MvPowerSeries (Fin 3) ℂ) =
      MvPowerSeries.monomial (Finsupp.single 0 s) 1 := by simp [chartU, MvPowerSeries.X_pow_eq]
  have hadd : exp3 0 l c + Finsupp.single 0 s = exp3 s l c := by
    simp only [exp3_def, Finsupp.single_zero, zero_add]; abel
  rw [hU, mul_comm, ← hadd, MvPowerSeries.coeff_mul_monomial,
    ite_eq_left_iff.mpr (fun h ↦ absurd le_add_self h), add_tsub_cancel_right, mul_one]

lemma chart_factor_eq_sum (m j l : ℕ) (k : Fin 2) :
    (chartU ^ m * chartV + chartW ^ 2) ^ j * chartW ^ (k : ℕ) * chartV ^ l =
      ∑ r ∈ Finset.range (j + 1),
        (Nat.choose j r : ℂ) •
          MvPowerSeries.monomial (exp3 (m * r) (r + l) (2 * (j - r) + (k : ℕ))) 1 := by
  rw [add_pow, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [mul_pow, ← pow_mul, ← pow_mul, Algebra.smul_def, map_natCast]
  have hmon : chartU ^ (m * r) * chartV ^ (r + l) * chartW ^ (2 * (j - r) + (k : ℕ)) =
      MvPowerSeries.monomial (exp3 (m * r) (r + l) (2 * (j - r) + (k : ℕ))) 1 :=
    varX_pow_mul_varY_pow_mul_varZ_pow _ _ _
  rw [← hmon, pow_add, pow_add]; ring

/-- Helper: at exponent $(0, l, 2j + k)$, the coefficient of
$(u_m^m \tilde{v}_m + w_m^2)^j w_m^k \tilde{v}_m^l$ equals $1$ for every $m \in \mathbb{N}$. -/
lemma coeff_chart_factor_diag (m j l : ℕ) (k : Fin 2) :
    MvPowerSeries.coeff (exp3 0 l (2 * j + (k : ℕ)))
      ((chartU ^ m * chartV + chartW ^ 2) ^ j * chartW ^ (k : ℕ) * chartV ^ l) = 1 := by
  rw [chart_factor_eq_sum, map_sum, Finset.sum_eq_single 0]
  · simp
  · intro r _ hr0
    rw [MvPowerSeries.coeff_smul, MvPowerSeries.coeff_monomial, mul_ite, mul_one, mul_zero,
      ite_eq_right_iff]
    intro heq
    have h1 := DFunLike.congr_fun heq 1
    simp only [exp3_apply_one] at h1; omega
  · intro hmem; simp at hmem

/-- **Divisorial $E_m$-valuation of normal form basis elements** (`arXiv:2405.10898`, line 923):
the $u_m$-vanishing order of $\varphi_m(x^i y^j z^k (xy - z^2)^l)$ is $i + j + k + (m + 2)l$. -/
theorem normalBasis_val (m i j l : ℕ) (k : Fin 2) :
    MvPowerSeries.weightedOrder ![1, 0, 0]
        (blowupChartHom m (normalBasisElem (i, j, k, l))) =
      ((i + j + (k : ℕ) + (m + 2) * l : ℕ) : ℕ∞) := by
  rw [blowupChartHom_normalBasis, MvPowerSeries.weightedOrder_eq_nat]
  set N := i + j + (k : ℕ) + (m + 2) * l
  set P := (chartU ^ m * chartV + chartW ^ 2) ^ j * chartW ^ (k : ℕ) * chartV ^ l
  have hmul_assoc : chartU ^ N * (chartU ^ m * chartV + chartW ^ 2) ^ j *
      chartW ^ (k : ℕ) * chartV ^ l = chartU ^ N * P := by dsimp [P]; ring
  rw [hmul_assoc]
  refine ⟨⟨exp3 N l (2 * j + (k : ℕ)), ?_, ?_⟩, ?_⟩
  · rw [coeff_chartU_pow_mul, coeff_chart_factor_diag]; exact one_ne_zero
  · simp
  · intro e he
    simp only [weight_u_apply] at he
    have hU : (chartU ^ N : MvPowerSeries (Fin 3) ℂ) =
        MvPowerSeries.monomial (Finsupp.single 0 N) 1 := by simp [chartU, MvPowerSeries.X_pow_eq]
    rw [hU, mul_comm, MvPowerSeries.coeff_mul_monomial, ite_eq_right_iff]
    intro hle; have h0 := hle 0; simp only [Finsupp.single_eq_same] at h0; omega

/-- The filtration ideal $\mathcal{F}_{I, m}(\ell) \subset \mathbb{C}\llbracket x, y, z \rrbracket$
defined by $u_m$-vanishing order $\ge \ell$ along $E_m$. -/
noncomputable def quadricFiltrationF (m ℓ : ℕ) : Ideal (MvPowerSeries (Fin 3) ℂ) where
  carrier := { f | (ℓ : ℕ∞) ≤ MvPowerSeries.weightedOrder ![1, 0, 0] (blowupChartHom m f) }
  add_mem' ha hb := by
    rw [Set.mem_ofPred_eq, map_add]
    exact le_trans (le_min ha hb) (MvPowerSeries.min_weightedOrder_le_add ![1, 0, 0])
  zero_mem' := by simp
  smul_mem' c {f} hf := by
    rw [Set.mem_ofPred_eq, smul_eq_mul, map_mul]
    exact le_trans (le_add_self.trans (add_le_add_right hf _))
      (MvPowerSeries.le_weightedOrder_mul ![1, 0, 0])

/-- $\mathbb{C}$-submodule view of $\mathcal{F}_{I, m}(\ell)$. -/
noncomputable def quadricFiltrationSubmodule (m ℓ : ℕ) :
    Submodule ℂ (MvPowerSeries (Fin 3) ℂ) :=
  (quadricFiltrationF m ℓ).restrictScalars ℂ

/-- $\mathbb{Z}$-indexed extension $\mathcal{F}_{I, m}(\ell) := \mathcal{F}_{I, m}(\max(0, \ell))$
(`arXiv:2405.10898`, Section 3 & line 953). -/
noncomputable def quadricFiltrationFZ (m : ℕ) (ℓ : ℤ) : Ideal (MvPowerSeries (Fin 3) ℂ) :=
  quadricFiltrationF m ℓ.toNat

/-- $\mathbb{C}$-submodule view of $\mathcal{F}_{I, m}(\ell)$ for $\ell \in \mathbb{Z}$. -/
noncomputable def quadricFiltrationSubmoduleZ (m : ℕ) (ℓ : ℤ) :
    Submodule ℂ (MvPowerSeries (Fin 3) ℂ) :=
  (quadricFiltrationFZ m ℓ).restrictScalars ℂ

lemma coeff_blowupChartHom_eq_zero_of_lt_order (m D : ℕ) {g : MvPowerSeries (Fin 3) ℂ}
    (hg : ∀ e : Fin 3 →₀ ℕ, e.degree < D → MvPowerSeries.coeff e g = 0)
    {e : Fin 3 →₀ ℕ} (he : e.degree < D) :
    MvPowerSeries.coeff e (blowupChartHom m g) = 0 := by
  have htrunc : g.truncTotal D = 0 := by
    ext d; by_cases hd : d.degree < D
    · rw [MvPowerSeries.coeff_truncTotal _ hd, hg d hd]; rfl
    · rw [MvPowerSeries.coeff_truncTotal_eq_zero _ (not_lt.mp hd)]; rfl
  have hsub := MvPowerSeries.truncTotal_subst_eq_truncTotal_truncTotal_subst (k := D)
    (a := blowupChartVars m) (f := g) (fun i ↦ by
      fin_cases i <;> simp [blowupChartVars, chartU, chartV, chartW])
  have hsub0 : MvPowerSeries.subst (blowupChartVars m) (0 : MvPowerSeries (Fin 3) ℂ) = 0 := by
    rw [← MvPowerSeries.substAlgHom_apply (hasSubst_blowupChartVars m), map_zero]
  rw [htrunc, MvPolynomial.coe_zero, hsub0] at hsub
  have hc := congr_arg (fun p : MvPolynomial (Fin 3) ℂ ↦ p.coeff e) hsub
  rw [MvPowerSeries.coeff_truncTotal _ he, MvPowerSeries.coeff_truncTotal _ he, map_zero] at hc
  simpa [blowupChartHom, blowupChartAlgHom] using hc

/-- Helper: splitting $f$ at total degree $D$ into a finite sum over `normalBasisDeg idx < D` and
a remainder of total order $\ge D$. -/
lemma sub_partialSum_normalForm_lt_order (f : MvPowerSeries (Fin 3) ℂ) (D : ℕ) :
    let S : Finset (ℕ × ℕ × Fin 2 × ℕ) :=
      (Finset.range D).biUnion fun d ↦
        (Finset.univ : Finset (NormalIndexDeg d)).image Subtype.val
    ∀ e : Fin 3 →₀ ℕ, e.degree < D →
      MvPowerSeries.coeff e (f - ∑ idx ∈ S, normalCoeff f idx • normalBasisElem idx) = 0 := by
  intro S e hed
  rw [map_sub, sub_eq_zero, map_sum]
  have he_sum := (MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff.mp (hasSum_normalCoeff f)) e
  have hsupp : ∀ idx ∉ S,
      MvPowerSeries.coeff e (normalCoeff f idx • normalBasisElem idx) = 0 := by
    intro idx hmem; rw [MvPowerSeries.coeff_smul]
    suffices MvPowerSeries.coeff e (normalBasisElem idx) = 0 by rw [this, mul_zero]
    by_contra hnz; apply hmem
    have hdeg := (coeff_normalBasisElem_ne_zero_imp idx e hnz).1
    rw [Finset.mem_biUnion]
    refine ⟨e.degree, Finset.mem_range.mpr hed, Finset.mem_image.mpr ?_⟩
    exact ⟨⟨idx, hdeg.symm⟩, Finset.mem_univ _, rfl⟩
  have he' := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional _) (f := fun idx ↦
    MvPowerSeries.coeff e (normalCoeff f idx • normalBasisElem idx)) hsupp
  exact he_sum.unique he'

/-- **Filtration membership criterion** (`arXiv:2405.10898`, lines 928–943):
$f \in \mathcal{F}_{I, m}(\ell)$ (i.e. $\mathrm{ord}_{u_m}(\varphi_m(f)) \ge \ell$) if and only if
every normal form coefficient $a(i, j, k, l)$ with $i + j + k + (m + 2)l < \ell$ vanishes. -/
theorem mem_filtration_iff_normalCoeff_eq_zero (m ℓ : ℕ) (f : MvPowerSeries (Fin 3) ℂ) :
    f ∈ quadricFiltrationF m ℓ ↔
      ∀ (i j l : ℕ) (k : Fin 2), i + j + (k : ℕ) + (m + 2) * l < ℓ →
        normalCoeff f (i, j, k, l) = 0 := by
  constructor
  · intro hf
    suffices hind : ∀ (s : ℕ), s < ℓ → ∀ (l i j : ℕ) (k : Fin 2),
        i + j + (k : ℕ) + (m + 2) * l = s → normalCoeff f (i, j, k, l) = 0 from
      fun i j l k hlt ↦ hind _ hlt l i j k rfl
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ih_s =>
      intro hsℓ l
      induction l using Nat.strong_induction_on with
      | ind l ih_l =>
        intro i j k hw
        set D := 3 * s + 1
        let S : Finset (ℕ × ℕ × Fin 2 × ℕ) :=
          (Finset.range D).biUnion fun d ↦
            (Finset.univ : Finset (NormalIndexDeg d)).image Subtype.val
        set f_lt := ∑ idx ∈ S, normalCoeff f idx • normalBasisElem idx
        have hml : l ≤ (m + 2) * l := Nat.le_mul_of_pos_left l (by omega)
        have hrem : MvPowerSeries.coeff (exp3 s l (2 * j + (k : ℕ)))
            (blowupChartHom m (f - f_lt)) = 0 := by
          refine coeff_blowupChartHom_eq_zero_of_lt_order m D
            (sub_partialSum_normalForm_lt_order f D) ?_
          rw [degree_exp3]; omega
        have hf_coeff :
            MvPowerSeries.coeff (exp3 s l (2 * j + (k : ℕ))) (blowupChartHom m f) = 0 := by
          refine MvPowerSeries.coeff_eq_zero_of_lt_weightedOrder ![1, 0, 0] ?_
          refine lt_of_lt_of_le ?_ hf; simp [hsℓ]
        rw [map_sub, map_sub, sub_eq_zero, hf_coeff, map_sum, map_sum] at hrem
        have hidx_mem : (i, j, k, l) ∈ S := by
          rw [Finset.mem_biUnion]
          refine ⟨normalBasisDeg (i, j, k, l), Finset.mem_range.mpr ?_, Finset.mem_image.mpr ?_⟩
          · simp only [normalBasisDeg_def]; omega
          · exact ⟨⟨(i, j, k, l), rfl⟩, Finset.mem_univ _, rfl⟩
        rw [Finset.sum_eq_single (i, j, k, l)] at hrem
        · rw [blowupChartHom_smul, MvPowerSeries.coeff_smul, blowupChartHom_normalBasis, hw,
            show chartU ^ s * (chartU ^ m * chartV + chartW ^ 2) ^ j * chartW ^ (k : ℕ) *
              chartV ^ l = chartU ^ s * ((chartU ^ m * chartV + chartW ^ 2) ^ j *
              chartW ^ (k : ℕ) * chartV ^ l) by ring,
            coeff_chartU_pow_mul, coeff_chart_factor_diag, mul_one] at hrem
          exact hrem.symm
        · intro idx' _ hne
          rcases idx' with ⟨i', j', k', l'⟩
          rw [blowupChartHom_smul, MvPowerSeries.coeff_smul]
          set w' := i' + j' + (k' : ℕ) + (m + 2) * l'
          by_cases hw_lt : w' < s
          · rw [ih_s w' hw_lt (lt_trans hw_lt hsℓ) l' i' j' k' rfl, zero_mul]
          by_cases hw_gt : s < w'
          · suffices MvPowerSeries.coeff (exp3 s l (2 * j + (k : ℕ)))
                (blowupChartHom m (normalBasisElem (i', j', k', l'))) = 0 by rw [this, mul_zero]
            refine MvPowerSeries.coeff_eq_zero_of_lt_weightedOrder ![1, 0, 0] ?_
            rw [normalBasis_val]; simp only [weight_u_apply, exp3_apply_zero, Nat.cast_lt]
            exact hw_gt
          · have hws : w' = s := by omega
            by_cases hl_lt : l' < l
            · rw [ih_l l' hl_lt i' j' k' hws, zero_mul]
            · suffices MvPowerSeries.coeff (exp3 s l (2 * j + (k : ℕ)))
                  (blowupChartHom m (normalBasisElem (i', j', k', l'))) = 0 by rw [this, mul_zero]
              rw [blowupChartHom_normalBasis]
              change MvPowerSeries.coeff (exp3 s l (2 * j + (k : ℕ)))
                (chartU ^ w' * (chartU ^ m * chartV + chartW ^ 2) ^ j' * chartW ^ (k' : ℕ) *
                  chartV ^ l') = 0
              rw [hws, show chartU ^ s * (chartU ^ m * chartV + chartW ^ 2) ^ j' *
                  chartW ^ (k' : ℕ) * chartV ^ l' =
                  chartU ^ s * ((chartU ^ m * chartV + chartW ^ 2) ^ j' *
                  chartW ^ (k' : ℕ) * chartV ^ l') by ring,
                coeff_chartU_pow_mul, chart_factor_eq_sum, map_sum]
              refine Finset.sum_eq_zero fun r _ ↦ ?_
              rw [MvPowerSeries.coeff_smul, MvPowerSeries.coeff_monomial, mul_ite, mul_one,
                mul_zero, ite_eq_right_iff]
              intro heq
              have h1 := DFunLike.congr_fun heq 1
              have h2 := DFunLike.congr_fun heq 2
              simp only [exp3_apply_one, exp3_apply_two] at h1 h2
              have hr0 : r = 0 := by omega
              subst hr0
              have hl'_eq : l' = l := by omega
              subst hl'_eq
              have hweq : i' + j' + k'.val + (m + 2) * l' = i + j + k.val + (m + 2) * l' := by
                have h1' : w' = i + j + (k : ℕ) + (m + 2) * l' := hws.trans hw.symm
                dsimp [w'] at h1'; exact h1'
              have hsum : i' + j' + k'.val = i + j + k.val := Nat.add_right_cancel hweq
              have hk'2 := k'.isLt; have hk2 := k.isLt
              have hk_eq : k' = k := Fin.ext (by omega)
              subst hk_eq
              have hj_eq : j' = j := by omega
              subst hj_eq
              have hi_eq : i' = i := by omega
              subst hi_eq; exact absurd rfl hne
        · intro hnot; exact absurd hidx_mem hnot
  · intro hall
    change (ℓ : ℕ∞) ≤ MvPowerSeries.weightedOrder ![1, 0, 0] (blowupChartHom m f)
    refine MvPowerSeries.nat_le_weightedOrder ![1, 0, 0] fun e he ↦ ?_
    simp only [weight_u_apply] at he
    set D := e.degree + 1
    let S : Finset (ℕ × ℕ × Fin 2 × ℕ) :=
      (Finset.range D).biUnion fun d ↦
        (Finset.univ : Finset (NormalIndexDeg d)).image Subtype.val
    set f_lt := ∑ idx ∈ S, normalCoeff f idx • normalBasisElem idx
    have hrem : MvPowerSeries.coeff e (blowupChartHom m (f - f_lt)) = 0 :=
      coeff_blowupChartHom_eq_zero_of_lt_order m D (sub_partialSum_normalForm_lt_order f D)
        (Nat.lt_succ_self _)
    have hsplit : MvPowerSeries.coeff e (blowupChartHom m f) =
        MvPowerSeries.coeff e (blowupChartHom m f_lt) := by
      rw [← sub_eq_zero, ← map_sub, ← map_sub]; exact hrem
    rw [hsplit, map_sum, map_sum]
    refine Finset.sum_eq_zero fun idx _ ↦ ?_
    rcases idx with ⟨i, j, k, l⟩
    rw [blowupChartHom_smul, MvPowerSeries.coeff_smul]
    by_cases hw : i + j + (k : ℕ) + (m + 2) * l < ℓ
    · rw [hall i j l k hw, zero_mul]
    · suffices MvPowerSeries.coeff e (blowupChartHom m (normalBasisElem (i, j, k, l))) = 0 by
        rw [this, mul_zero]
      refine MvPowerSeries.coeff_eq_zero_of_lt_weightedOrder ![1, 0, 0] ?_
      rw [normalBasis_val]; simp only [weight_u_apply, Nat.cast_lt]; omega

/-! ### 4.2.4 Graded Quotients $\mathcal{F}_{I, m}(\ell) / \mathcal{F}_{I, m}(\ell + 1)$
and First Proof -/

/-- Index type for the $\mathbb{C}$-basis $\{x^i y^j z^k (xy - z^2)^l\}$ of
$\mathcal{F}_{I, m}(\ell) / \mathcal{F}_{I, m}(\ell + 1)$ (`arXiv:2405.10898`, lines 925–926). -/
abbrev QuadricBasisIndex (m ℓ : ℕ) : Type :=
  { idx : ℕ × ℕ × Fin 2 × ℕ // idx.1 + idx.2.1 + (idx.2.2.1 : ℕ) + (m + 2) * idx.2.2.2 = ℓ }

noncomputable instance instFintypeQuadricBasisIndex (m ℓ : ℕ) :
    Fintype (QuadricBasisIndex m ℓ) :=
  @Fintype.ofFinite _ <| Finite.of_injective
    (fun idx : QuadricBasisIndex m ℓ ↦
      ((⟨idx.1.1, Nat.lt_succ_of_le (by have h := idx.2; omega)⟩,
        ⟨idx.1.2.1, Nat.lt_succ_of_le (by have h := idx.2; omega)⟩, idx.1.2.2.1,
        ⟨idx.1.2.2.2, Nat.lt_succ_of_le (by have h := idx.2; nlinarith)⟩) :
          Fin (ℓ + 1) × Fin (ℓ + 1) × Fin 2 × Fin (ℓ + 1)))
    (fun a b h ↦ by
      rcases a with ⟨⟨_, _, _, _⟩, _⟩; rcases b with ⟨⟨_, _, _, _⟩, _⟩
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl)

/-- The graded quotient vector space $\mathcal{F}_{I, m}(\ell) / \mathcal{F}_{I, m}(\ell + 1)$
for $\ell \in \mathbb{N}$. -/
abbrev QuadricGradedPiece (m ℓ : ℕ) : Type :=
  (quadricFiltrationSubmodule m ℓ) ⧸
    ((quadricFiltrationSubmodule m (ℓ + 1)).comap (quadricFiltrationSubmodule m ℓ).subtype)

/-- $\mathbb{Z}$-indexed graded quotient vector space
$\mathcal{F}_{I, m}(\ell) / \mathcal{F}_{I, m}(\ell + 1)$ for $\ell \in \mathbb{Z}$. -/
abbrev QuadricGradedPieceZ (m : ℕ) (ℓ : ℤ) : Type :=
  (quadricFiltrationSubmoduleZ m ℓ) ⧸
    ((quadricFiltrationSubmoduleZ m (ℓ + 1)).comap (quadricFiltrationSubmoduleZ m ℓ).subtype)

lemma normalBasisElem_mem_quadricFiltrationSubmodule {m ℓ : ℕ} (idx : QuadricBasisIndex m ℓ) :
    normalBasisElem idx.1 ∈ quadricFiltrationSubmodule m ℓ := by
  change (ℓ : ℕ∞) ≤
    MvPowerSeries.weightedOrder ![1, 0, 0] (blowupChartHom m (normalBasisElem idx.1))
  rw [normalBasis_val, idx.2]

/-- Residue class of $x^i y^j z^k (xy - z^2)^l$ in
$\mathcal{F}_{I, m}(\ell) / \mathcal{F}_{I, m}(\ell + 1)$. -/
noncomputable def quadricQuotientBasisVec (m ℓ : ℕ) (idx : QuadricBasisIndex m ℓ) :
    QuadricGradedPiece m ℓ :=
  Submodule.Quotient.mk ⟨normalBasisElem idx.1, normalBasisElem_mem_quadricFiltrationSubmodule idx⟩

lemma normalCoeff_sum_quadricBasis {m ℓ : ℕ} (c : QuadricBasisIndex m ℓ → ℂ)
    (idx₀ : QuadricBasisIndex m ℓ) :
    normalCoeff (∑ idx : QuadricBasisIndex m ℓ, c idx • normalBasisElem idx.1) idx₀.1 = c idx₀ := by
  classical
  have h0 : ∀ s : Finset (QuadricBasisIndex m ℓ),
      normalCoeff (∑ idx ∈ s, c idx • normalBasisElem idx.1) idx₀.1 =
        if idx₀ ∈ s then c idx₀ else 0 := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, normalCoeff_add, normalCoeff_smul, normalCoeff_normalBasisElem, ih]
      by_cases hia : idx₀ = a
      · subst hia; simp [ha]
      · have hne : idx₀.1 ≠ a.1 := fun h ↦ hia (Subtype.ext h)
        simp [hia, hne]
  simpa using h0 Finset.univ

lemma normalCoeff_sum_quadricBasis_of_ne {m ℓ : ℕ} (c : QuadricBasisIndex m ℓ → ℂ)
    {idx₀ : ℕ × ℕ × Fin 2 × ℕ}
    (hw : idx₀.1 + idx₀.2.1 + (idx₀.2.2.1 : ℕ) + (m + 2) * idx₀.2.2.2 ≠ ℓ) :
    normalCoeff (∑ idx : QuadricBasisIndex m ℓ, c idx • normalBasisElem idx.1) idx₀ = 0 := by
  classical
  have h0 : ∀ s : Finset (QuadricBasisIndex m ℓ),
      normalCoeff (∑ idx ∈ s, c idx • normalBasisElem idx.1) idx₀ = 0 := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih =>
      rw [Finset.sum_cons, normalCoeff_add, normalCoeff_smul, normalCoeff_normalBasisElem, ih]
      split_ifs with heq
      · exfalso
        exact hw ((congr_arg
          (fun t : ℕ × ℕ × Fin 2 × ℕ ↦ t.1 + t.2.1 + (t.2.2.1 : ℕ) + (m + 2) * t.2.2.2)
          heq).trans a.2)
      · ring
  exact h0 Finset.univ

/-- **Basis of $\mathcal{F}_{I, m}(\ell) / \mathcal{F}_{I, m}(\ell + 1)$** (`arXiv:2405.10898`,
lines 925–943). -/
noncomputable def quadricQuotientBasis (m ℓ : ℕ) :
    Module.Basis (QuadricBasisIndex m ℓ) ℂ (QuadricGradedPiece m ℓ) :=
  Module.Basis.mk
    (v := quadricQuotientBasisVec m ℓ)
    (by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have hmem_sub : (∑ idx : QuadricBasisIndex m ℓ, c idx • normalBasisElem idx.1) ∈
          quadricFiltrationSubmodule m ℓ :=
        Submodule.sum_mem _ fun idx _ ↦
          Submodule.smul_mem _ _ (normalBasisElem_mem_quadricFiltrationSubmodule idx)
      have hsub_eq : (⟨∑ idx : QuadricBasisIndex m ℓ, c idx • normalBasisElem idx.1, hmem_sub⟩ :
          quadricFiltrationSubmodule m ℓ) = ∑ idx : QuadricBasisIndex m ℓ,
          c idx • ⟨normalBasisElem idx.1, normalBasisElem_mem_quadricFiltrationSubmodule idx⟩ := by
        ext; simp
      have hq : Submodule.mkQ ((quadricFiltrationSubmodule m (ℓ + 1)).comap
          (quadricFiltrationSubmodule m ℓ).subtype)
          ⟨∑ idx : QuadricBasisIndex m ℓ, c idx • normalBasisElem idx.1, hmem_sub⟩ = 0 := by
        rw [hsub_eq, map_sum]; simp_rw [map_smul]; exact hc
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
        Submodule.coe_subtype] at hq
      have hmem : (∑ idx : QuadricBasisIndex m ℓ, c idx • normalBasisElem idx.1) ∈
          quadricFiltrationF m (ℓ + 1) := hq
      rw [mem_filtration_iff_normalCoeff_eq_zero] at hmem
      intro idx
      have h0 := hmem idx.1.1 idx.1.2.1 idx.1.2.2.2 idx.1.2.2.1 (by omega)
      rwa [normalCoeff_sum_quadricBasis] at h0)
    (by
      rintro x -
      induction x using Submodule.Quotient.induction_on with
      | H f =>
        set s_part := ∑ idx : QuadricBasisIndex m ℓ, normalCoeff f.1 idx.1 • normalBasisElem idx.1
        have hg_mem : f.1 - s_part ∈ quadricFiltrationF m (ℓ + 1) := by
          rw [mem_filtration_iff_normalCoeff_eq_zero]
          intro i j l k hlt; rw [normalCoeff_sub, sub_eq_zero]
          by_cases hw : i + j + (k : ℕ) + (m + 2) * l = ℓ
          · exact (normalCoeff_sum_quadricBasis (fun idx ↦ normalCoeff f.1 idx.1)
              ⟨(i, j, k, l), hw⟩).symm
          · rw [(mem_filtration_iff_normalCoeff_eq_zero m ℓ f.1).mp f.2 i j l k (by omega)]
            exact (normalCoeff_sum_quadricBasis_of_ne _ (by dsimp; omega)).symm
        have hsum_mem : s_part ∈ quadricFiltrationSubmodule m ℓ :=
          Submodule.sum_mem _ fun idx _ ↦
            Submodule.smul_mem _ _ (normalBasisElem_mem_quadricFiltrationSubmodule idx)
        have hsub_eq : (⟨s_part, hsum_mem⟩ : quadricFiltrationSubmodule m ℓ) =
            ∑ idx : QuadricBasisIndex m ℓ, normalCoeff f.1 idx.1 •
              ⟨normalBasisElem idx.1, normalBasisElem_mem_quadricFiltrationSubmodule idx⟩ := by
          ext; simp [s_part]
        have hsum_mk : (∑ idx : QuadricBasisIndex m ℓ,
            normalCoeff f.1 idx.1 • quadricQuotientBasisVec m ℓ idx) =
            Submodule.mkQ _ ⟨s_part, hsum_mem⟩ := by
          rw [hsub_eq, map_sum]; simp_rw [map_smul]; rfl
        have heq : Submodule.Quotient.mk f =
            ∑ idx : QuadricBasisIndex m ℓ,
              normalCoeff f.1 idx.1 • quadricQuotientBasisVec m ℓ idx := by
          rw [hsum_mk, Submodule.mkQ_apply, ← sub_eq_zero, ← Submodule.Quotient.mk_sub,
            Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype]
          exact hg_mem
        rw [heq]
        exact Submodule.sum_mem _ fun idx _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨idx, rfl⟩))

/-- Dimension of $\mathcal{F}_{I, m}(\ell) / \mathcal{F}_{I, m}(\ell + 1)$ over $\mathbb{C}$. -/
theorem finrank_quadricGradedPiece (m ℓ : ℕ) :
    Module.finrank ℂ (QuadricGradedPiece m ℓ) = Fintype.card (QuadricBasisIndex m ℓ) := by
  rw [(quadricQuotientBasis m ℓ).repr.finrank_eq, Module.finrank_finsupp_self]

/-- Index type for the $\mathbb{C}$-basis $\{x^i y^j z^k \mid i, j \ge 0,\; k \in \{0, 1\},\;
i + j + k = \ell\}$ of the limit graded piece. -/
abbrev LimitBasisIndex (ℓ : ℕ) : Type :=
  { idx : ℕ × ℕ × Fin 2 // idx.1 + idx.2.1 + (idx.2.2 : ℕ) = ℓ }

noncomputable instance instFintypeLimitBasisIndex (ℓ : ℕ) : Fintype (LimitBasisIndex ℓ) :=
  @Fintype.ofFinite _ <| Finite.of_injective
    (fun idx : LimitBasisIndex ℓ ↦
      ((⟨idx.1.1, Nat.lt_succ_of_le (by have h := idx.2; omega)⟩,
        ⟨idx.1.2.1, Nat.lt_succ_of_le (by have h := idx.2; omega)⟩, idx.1.2.2) :
          Fin (ℓ + 1) × Fin (ℓ + 1) × Fin 2))
    (fun a b h ↦ by
      rcases a with ⟨⟨_, _, _⟩, _⟩; rcases b with ⟨⟨_, _, _⟩, _⟩
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl)

/-- Cardinality of `LimitBasisIndex ℓ` is $2\ell + 1$ for every $\ell \in \mathbb{N}$. -/
lemma card_limitBasisIndex (ℓ : ℕ) : Fintype.card (LimitBasisIndex ℓ) = 2 * ℓ + 1 := by
  let e : LimitBasisIndex ℓ ≃ Fin (ℓ + 1) ⊕ Fin ℓ :=
    { toFun := fun ⟨⟨i, j, ⟨k, hk⟩⟩, hd⟩ ↦
        if hk0 : k = 0 then Sum.inl ⟨i, by dsimp only at hd; omega⟩
        else Sum.inr ⟨i, by dsimp only at hd; omega⟩
      invFun := fun s ↦ match s with
        | Sum.inl ⟨i, hi⟩ => ⟨(i, ℓ - i, ⟨0, by decide⟩), by simp; omega⟩
        | Sum.inr ⟨i, hi⟩ => ⟨(i, ℓ - 1 - i, ⟨1, by decide⟩), by simp; omega⟩
      left_inv := fun ⟨⟨i, j, ⟨k, hk⟩⟩, hd⟩ ↦ by
        dsimp only at hd
        by_cases hk0 : k = 0
        · subst hk0
          simp only [↓reduceDIte]
          ext
          · rfl
          · dsimp only; omega
          · rfl
        · have hk1 : k = 1 := by omega
          subst hk1
          simp only [one_ne_zero, ↓reduceDIte]
          ext
          · rfl
          · dsimp only; omega
          · rfl
      right_inv := fun s ↦ by rcases s with i | i <;> simp }
  rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega

/-- Recurrence relating `Fintype.card (QuadricBasisIndex m ℓ)` and
`Fintype.card (LimitBasisIndex ℓ)` via $l = 0$ vs $l = l' + 1$. -/
lemma card_quadricBasisIndex_eq (m ℓ : ℕ) :
    Fintype.card (QuadricBasisIndex m ℓ) =
      (if m + 2 ≤ ℓ then Fintype.card (QuadricBasisIndex m (ℓ - (m + 2))) else 0) +
        Fintype.card (LimitBasisIndex ℓ) := by
  by_cases hmℓ : m + 2 ≤ ℓ
  · simp only [hmℓ, ↓reduceIte]
    let e : QuadricBasisIndex m ℓ ≃
        QuadricBasisIndex m (ℓ - (m + 2)) ⊕ LimitBasisIndex ℓ :=
      { toFun := fun idx ↦
          if hl : idx.1.2.2.2 = 0 then
            Sum.inr ⟨(idx.1.1, idx.1.2.1, idx.1.2.2.1), by have h := idx.2; simp [hl] at h; omega⟩
          else
            Sum.inl ⟨(idx.1.1, idx.1.2.1, idx.1.2.2.1, idx.1.2.2.2 - 1), by
              have h := idx.2
              have hmul : (m + 2) * (idx.1.2.2.2 - 1) + (m + 2) = (m + 2) * idx.1.2.2.2 := by
                rw [← Nat.mul_succ]; congr 1; exact Nat.sub_add_cancel (Nat.pos_of_ne_zero hl)
              dsimp; omega⟩
        invFun := fun s ↦ match s with
          | Sum.inl idx => ⟨(idx.1.1, idx.1.2.1, idx.1.2.2.1, idx.1.2.2.2 + 1), by
              have h := idx.2; dsimp; simp [Nat.mul_succ]; omega⟩
          | Sum.inr idx => ⟨(idx.1.1, idx.1.2.1, idx.1.2.2, 0), by simpa using idx.2⟩
        left_inv := fun ⟨⟨i, j, k, l⟩, hd⟩ ↦ by
          dsimp; split_ifs with hl0
          · subst hl0; rfl
          · apply Subtype.ext; dsimp only; ext <;> dsimp only; omega
        right_inv := fun s ↦ by
          rcases s with idx | idx
          · dsimp only
            rw [dite_eq_right (fun h ↦ absurd h (Nat.succ_ne_zero _))]
            congr 1
          · rfl }
    rw [Fintype.card_congr e, Fintype.card_sum]
  · simp only [hmℓ, ↓reduceIte, zero_add]
    let e : QuadricBasisIndex m ℓ ≃ LimitBasisIndex ℓ :=
      { toFun := fun idx ↦ ⟨(idx.1.1, idx.1.2.1, idx.1.2.2.1), by
          have h := idx.2; have hl0 : idx.1.2.2.2 = 0 := by nlinarith
          simp only [hl0, mul_zero, add_zero] at h; exact h⟩
        invFun := fun idx ↦ ⟨(idx.1.1, idx.1.2.1, idx.1.2.2, 0), by simpa using idx.2⟩
        left_inv := fun ⟨⟨i, j, k, l⟩, hd⟩ ↦ by
          dsimp at hd; have hl0 : l = 0 := by nlinarith
          subst hl0; rfl
        right_inv := fun ⟨⟨i, j, k⟩, hd⟩ ↦ rfl }
    exact Fintype.card_congr e

/-- Weighted quotient polynomial algebra $\mathbb{C}[x, y, z, w] / (z^2)$ (`arXiv:2405.10898`,
lines 944–946). -/
abbrev WeightedQuotientAlgebra : Type :=
  MvPolynomial (Fin 4) ℂ ⧸ Ideal.span {(MvPolynomial.X 2 : MvPolynomial (Fin 4) ℂ) ^ 2}

/-- The $\ell$-th weighted homogeneous subspace of $\mathbb{C}[x, y, z, w] / (z^2)$ with variable
weights $(1, 1, 1, m + 2)$, spanned by the images of $x^i y^j z^k w^l$ with $k \in \{0, 1\}$ and
$i + j + k + (m + 2)l = \ell$. -/
noncomputable def weightedQuotientGradedSubmodule (m ℓ : ℕ) :
    Submodule ℂ WeightedQuotientAlgebra :=
  Submodule.span ℂ (Set.range fun idx : QuadricBasisIndex m ℓ ↦
    Ideal.Quotient.mk _ (MvPolynomial.X 0 ^ idx.1.1 * MvPolynomial.X 1 ^ idx.1.2.1 *
      MvPolynomial.X 2 ^ (idx.1.2.2.1 : ℕ) * MvPolynomial.X 3 ^ idx.1.2.2.2))

/-- Basis of `weightedQuotientGradedSubmodule m ℓ` indexed by `QuadricBasisIndex m ℓ`. -/
noncomputable def weightedQuotientBasis (m ℓ : ℕ) :
    Module.Basis (QuadricBasisIndex m ℓ) ℂ (weightedQuotientGradedSubmodule m ℓ) :=
  let v : QuadricBasisIndex m ℓ → weightedQuotientGradedSubmodule m ℓ := fun idx ↦
    ⟨Ideal.Quotient.mk _ (MvPolynomial.X 0 ^ idx.1.1 * MvPolynomial.X 1 ^ idx.1.2.1 *
      MvPolynomial.X 2 ^ (idx.1.2.2.1 : ℕ) * MvPolynomial.X 3 ^ idx.1.2.2.2),
     Submodule.subset_span ⟨idx, rfl⟩⟩
  let exp4 (idx : QuadricBasisIndex m ℓ) : Fin 4 →₀ ℕ :=
    Finsupp.single 0 idx.1.1 + Finsupp.single 1 idx.1.2.1 +
      Finsupp.single 2 (idx.1.2.2.1 : ℕ) + Finsupp.single 3 idx.1.2.2.2
  have hmon4 : ∀ idx : QuadricBasisIndex m ℓ,
      (MvPolynomial.X 0 ^ idx.1.1 * MvPolynomial.X 1 ^ idx.1.2.1 *
        MvPolynomial.X 2 ^ (idx.1.2.2.1 : ℕ) * MvPolynomial.X 3 ^ idx.1.2.2.2 :
        MvPolynomial (Fin 4) ℂ) = MvPolynomial.monomial (exp4 idx) 1 := fun idx ↦ by
    simp only [exp4, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
  Module.Basis.mk (v := v)
    (by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have hc' : (∑ idx : QuadricBasisIndex m ℓ, c idx • (v idx).1) = 0 := by
        simpa [Submodule.coe_sum, Submodule.coe_smul] using congr_arg Subtype.val hc
      have hmk : Ideal.Quotient.mk
          (Ideal.span {(MvPolynomial.X 2 : MvPolynomial (Fin 4) ℂ) ^ 2})
          (∑ idx : QuadricBasisIndex m ℓ,
            c idx • (MvPolynomial.X 0 ^ idx.1.1 * MvPolynomial.X 1 ^ idx.1.2.1 *
              MvPolynomial.X 2 ^ (idx.1.2.2.1 : ℕ) * MvPolynomial.X 3 ^ idx.1.2.2.2)) = 0 := by
        rw [← Ideal.Quotient.mkₐ_eq_mk ℂ, map_sum]; simp_rw [map_smul, Ideal.Quotient.mkₐ_eq_mk]
        exact hc'
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp ((Ideal.Quotient.eq_zero_iff_mem).mp hmk)
      intro idx
      have hcoeff := congr_arg (fun p : MvPolynomial (Fin 4) ℂ ↦ p.coeff (exp4 idx)) hq
      simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, hmon4] at hcoeff
      rw [Finset.sum_eq_single idx] at hcoeff
      · rw [MvPolynomial.coeff_monomial,
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), smul_eq_mul, mul_one,
          MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul',
          ite_eq_right_iff.mpr] at hcoeff
        · exact hcoeff
        · intro hle; have h2 := hle 2; have hk2 := idx.1.2.2.1.isLt
          simp only [exp4, Finsupp.add_apply, Finsupp.single_apply] at h2
          simp at h2; omega
      · intro idx' _ hne
        rw [MvPolynomial.coeff_monomial, ite_eq_right_iff.mpr, smul_zero]
        intro heq; exfalso; apply hne
        have h0 := DFunLike.congr_fun heq 0; have h1 := DFunLike.congr_fun heq 1
        have h2 := DFunLike.congr_fun heq 2; have h3 := DFunLike.congr_fun heq 3
        simp only [exp4, Finsupp.add_apply, Finsupp.single_apply] at h0 h1 h2 h3
        ext <;> simp at h0 h1 h2 h3 ⊢ <;> omega
      · intro hmem; exact absurd (Finset.mem_univ _) hmem)
    (by
      rintro ⟨w, hw⟩ -
      induction hw using Submodule.span_induction with
      | mem _ hz => obtain ⟨idx, rfl⟩ := hz; exact Submodule.subset_span ⟨idx, rfl⟩
      | zero => exact Submodule.zero_mem _
      | add _ _ _ _ ih₁ ih₂ => exact Submodule.add_mem _ ih₁ ih₂
      | smul c _ _ ih => exact Submodule.smul_mem _ c ih)

/-- Canonical $\mathbb{C}$-linear isomorphism between
$\mathcal{F}_{I, m}(\ell) / \mathcal{F}_{I, m}(\ell + 1)$ and the $\ell$-th weighted graded
piece of $\mathbb{C}[x, y, z, w]/(z^2)$ (`arXiv:2405.10898`, lines 944–946). -/
noncomputable def quadricGradedPieceEquivWeightedQuotient (m ℓ : ℕ) :
    QuadricGradedPiece m ℓ ≃ₗ[ℂ] weightedQuotientGradedSubmodule m ℓ :=
  (quadricQuotientBasis m ℓ).equiv (weightedQuotientBasis m ℓ) (Equiv.refl _)

/-- **Poincaré series $P_{\mathcal{F}_{I, m}}(t)$** of the filtration $\mathcal{F}_{I, m}$
(`arXiv:2405.10898`, Example 4.2, eq. `eq:NEW`). -/
noncomputable def poincareSeriesQuadric (m : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun ℓ ↦ (Module.finrank ℂ (QuadricGradedPiece m ℓ) : ℚ)

@[simp] theorem coeff_poincareSeriesQuadric (m ℓ : ℕ) :
    PowerSeries.coeff ℓ (poincareSeriesQuadric m) =
      (Module.finrank ℂ (QuadricGradedPiece m ℓ) : ℚ) :=
  PowerSeries.coeff_mk ℓ _

/-- **Limit Poincaré series $P_{\overline{\mathcal{G}_I}}(t)$** of the quadric hypersurface
$(S, o) \subset (\mathbb{C}^3, o)$ (`arXiv:2405.10898`, lines 902–903, 963–964). -/
noncomputable def poincareSeriesQuadricLimit : PowerSeries ℚ :=
  PowerSeries.mk fun ℓ ↦ (Fintype.card (LimitBasisIndex ℓ) : ℚ)

@[simp] theorem coeff_poincareSeriesQuadricLimit (ℓ : ℕ) :
    PowerSeries.coeff ℓ poincareSeriesQuadricLimit =
      (Fintype.card (LimitBasisIndex ℓ) : ℚ) :=
  PowerSeries.coeff_mk ℓ _

lemma coeff_X_pow_mul_powerSeries (k ℓ : ℕ) (f : PowerSeries ℚ) :
    PowerSeries.coeff ℓ (PowerSeries.X ^ k * f) =
      if k ≤ ℓ then PowerSeries.coeff (ℓ - k) f else 0 := by
  by_cases hkℓ : k ≤ ℓ
  · simp only [hkℓ, ↓reduceIte]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkℓ
    rw [add_comm k d, PowerSeries.coeff_X_pow_mul, Nat.add_sub_cancel]
  · simp only [hkℓ, ↓reduceIte, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ⟨a, b⟩ hab ↦ ?_
    rw [Finset.mem_antidiagonal] at hab
    rw [PowerSeries.coeff_X_pow, ite_eq_right_iff.mpr (by omega), zero_mul]

/-- Rational generating identity for the limit Poincaré series
(`arXiv:2405.10898`, lines 903, 964): $(1 - t)^3 P_{\overline{\mathcal{G}_I}}(t) = 1 - t^2$. -/
theorem poincareSeriesQuadricLimit_formula :
    (1 - PowerSeries.X) ^ 3 * poincareSeriesQuadricLimit = 1 - PowerSeries.X ^ 2 := by
  have hpoly : ((1 - PowerSeries.X : PowerSeries ℚ) ^ 3) =
      1 - 3 * PowerSeries.X + 3 * PowerSeries.X ^ 2 - PowerSeries.X ^ 3 := by ring
  rw [hpoly]; ext ℓ
  simp only [sub_mul, add_mul, one_mul, map_sub, map_add, PowerSeries.coeff_one,
    PowerSeries.coeff_X_pow]
  have h3X : PowerSeries.coeff ℓ (3 * PowerSeries.X * poincareSeriesQuadricLimit) =
      3 * PowerSeries.coeff ℓ (PowerSeries.X ^ 1 * poincareSeriesQuadricLimit) := by
    rw [mul_assoc, pow_one, PowerSeries.coeff_ofNat_mul]
  have h3X2 : PowerSeries.coeff ℓ (3 * PowerSeries.X ^ 2 * poincareSeriesQuadricLimit) =
      3 * PowerSeries.coeff ℓ (PowerSeries.X ^ 2 * poincareSeriesQuadricLimit) := by
    rw [mul_assoc, PowerSeries.coeff_ofNat_mul]
  rw [h3X, h3X2, coeff_X_pow_mul_powerSeries 1 ℓ, coeff_X_pow_mul_powerSeries 2 ℓ,
    coeff_X_pow_mul_powerSeries 3 ℓ]
  simp only [poincareSeriesQuadricLimit, PowerSeries.coeff_mk]
  rcases ℓ with _ | _ | _ | ℓ
  · simp [card_limitBasisIndex]
  · simp [card_limitBasisIndex]
  · simp [card_limitBasisIndex]; norm_num
  · simp only [Nat.le_add_left, ↓reduceIte, show ℓ + 3 ≠ 0 by omega, show ℓ + 3 ≠ 2 by omega,
      card_limitBasisIndex, show ℓ + 3 - 1 = ℓ + 2 by omega,
      show ℓ + 3 - 2 = ℓ + 1 by omega, show ℓ + 3 - 3 = ℓ by omega]
    push_cast; ring

/-- **First proof of the Poincaré series formula** (`arXiv:2405.10898`, lines 944–948):
via the weighted quotient algebra $\mathbb{C}[x, y, z, w]/(z^2)$ with weights $(1, 1, 1, m + 2)$,
$(1 - t)^3 (1 - t^{m+2}) P_{\mathcal{F}_{I, m}}(t) = 1 - t^2$. -/
theorem poincareSeriesQuadric_formula_via_weightedQuotient (m : ℕ) :
    (1 - PowerSeries.X) ^ 3 * (1 - PowerSeries.X ^ (m + 2)) * poincareSeriesQuadric m =
      1 - PowerSeries.X ^ 2 := by
  have hstep : (1 - PowerSeries.X ^ (m + 2)) * poincareSeriesQuadric m =
      poincareSeriesQuadricLimit := by
    ext ℓ; rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul_powerSeries (m + 2) ℓ]
    simp only [poincareSeriesQuadric, poincareSeriesQuadricLimit, PowerSeries.coeff_mk,
      finrank_quadricGradedPiece, card_quadricBasisIndex_eq m ℓ]
    split_ifs <;> simp
  rw [mul_assoc, hstep, poincareSeriesQuadricLimit_formula]

end Papers.arxiv_2405_10898
