module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Esme Bajo, Matthias Beck, Andrés R.
   Vindas-Meléndez, "$q$-Chromatic polynomials", arXiv:2403.19573,
   https://arxiv.org/abs/2403.19573. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Derangements.ShareshianWachsEulerian
public import PaperLib.Combinatorics.Enumerative.QExponential
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Papers.arxiv_2403_19573.Defs
public import Papers.arxiv_2403_19573.LeadingCoeff
public import Papers.arxiv_2403_19573.TreeExamples

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Ring

/-!
# Path $P_k$ Leading Coefficients, Lambert Series, and $q$-Eulerian Identities

This module formalizes the Section 4 path $P_k$ results from
`qchromatic.tex` (`arXiv:2403.19573v3`, lines 937–1017), including
the Lambert-series and $q$-exponential identities, the Shareshian--Wachs $(q, t)$-Eulerian
generating functions (`qchromatic.tex:968–998`), and the path major-index identity
$\sum_{(\rho, \sigma)} q^{\mathrm{maj}(\sigma)} =
\sum_{\sigma \in S_k} q^{\mathrm{maj}(\sigma) - \mathrm{exc}(\sigma)}$:

1. Subset expansion $c_{P_k}^{\mathbf{1}}(q) = q^k \sum_{S \subseteq E(P_k)} \prod_{C \in P(S)}
   \frac{(1 - q)^{|C|}}{1 - q^{|C|}}$ and composition-series expansion of `pathLeadGenSeries`.
2. Classical Lambert series `lambertSeriesQ` ($L(q, x) = \sum_{n \ge 1} \frac{x^n}{1 - q^n}$) and
   its identification with `pathLeadBlockSeries` and `pathLeadGenSeries`
   (`\eqref{eq:c1aslambert}`).
3. Algebraic proof of $L(q, (1 - q) x) = x \frac{\exp_q'(x)}{\exp_q(x)}$ (`\eqref{eq:qexpclaim}`)
   over any field $K$ with $q^m \ne 1$ ($m \ge 1$) and over $\mathbb{Q}(q)$.
4. Analytic proof of `\eqref{eq:qexpclaim}` for $\lVert q \rVert < 1$ over any complete normed
   field $K$, following the infinite-product logarithmic derivative argument via
   `QAnalogue.qExp_eq_tprod_ringInverse` and `PowerSeries.WithPiTopology` double sums.
5. Disproof (`not_rescale_inv_pathLeadGenSeries_eq_qExp_div`) and sharp repair
   (`one_add_rescale_inv_pathLeadGenSeries_eq_qExp_div`) of the literal printed identity
   $\sum_{k \ge 1} c_{P_k}^{\mathbf{1}}(q) (t / q)^k =
   \frac{\exp_q(t)}{\exp_q(t) - t \exp_q'(t)}$,
   together with the `leadCoeffPoly` Eulerian generating-series bridge for $P_k$.
6. Rational-inverse forms of the Shareshian--Wachs $q$-Eulerian EGF for general $t \ne 1$ and for
   $t = 1$ over any field $K$ with $q^m \ne 1$ ($m \ge 1$) and over $\mathbb{Q}(q)$, yielding the
   polynomial equality `leadCoeffPoly (SimpleGraph.pathGraph k) =
   Equiv.Perm.qEulerianPoly Polynomial.X 1 k` and the major-index identity over arbitrary
   commutative semirings and natural labelings.

## Main declarations

- `qChromaticLeadCoeff_pathGraph_one_eq_mul_pow_sum_subsets`,
  `qChromaticLeadCoeff_pathGraph_one_eq_sum_subsets`,
  `pathLeadGenSeries_eq_sum_composition_div`: path subset and composition expansions.
- `lambertSeriesQ`, `pathLeadBlockSeries_eq_rescale_lambertSeriesQ`,
  `pathLeadGenSeries_eq_inv_rescale_lambertSeriesQ_sub_one'`: Lambert series and
  `\eqref{eq:c1aslambert}`.
- `rescale_lambertSeriesQ_mul_qExp`,
  `rescale_lambertSeriesQ_eq_X_mul_derivative_qExp_mul_inv`,
  `rescale_lambertSeriesQ_eq_X_mul_derivative_qExp_mul_invOfUnit_of_norm_lt_one`:
  algebraic and analytic proofs of `\eqref{eq:qexpclaim}`.
- `one_add_rescale_inv_pathLeadGenSeries_eq_qExp_div`,
  `not_rescale_inv_pathLeadGenSeries_eq_qExp_div`,
  `qEgf_leadCoeffPoly_pathGraph_eq_qExp_div`: Case-1 disproof, sharp repair, and Eulerian
  generating-series bridge for $P_k$.
- `qEgf_qEulerianPoly_eq_mul_inv`, `qEgf_qEulerianPoly_eq_mul_invOfUnit`,
  `qEgf_qEulerianPoly_ratFuncQ_eq_mul_inv`, `qEgf_qEulerianPoly_one_eq_neg_mul_inv`,
  `qEgf_qEulerianPoly_one_eq_mul_inv`, `qEgf_qEulerianPoly_one_eq_inv_one_sub`,
  `qEgf_qEulerianPoly_one_ratFuncQ_eq_neg_mul_inv`,
  `qEgf_qEulerianPoly_one_ratFuncQ_eq_mul_inv`,
  `qEgf_qEulerianPoly_one_ratFuncQ_eq_inv_one_sub`: Shareshian--Wachs $(q, t)$-Eulerian EGF
  rational-inverse identities at general $t \ne 1$ and at $t = 1$.
- `leadCoeffPoly_pathGraph_eq_qEulerianPoly`,
  `sum_pathGraph_majorIndex_eq_sum_sub_excedance`,
  `sum_pathGraph_majorIndex_eq_sum_sub_excedance_of_isNaturalLabeling`: polynomial equality and
  path major-index identity over arbitrary commutative semirings and natural labelings.

## Source correspondence

- `qchromatic.tex` (`arXiv:2403.19573v3`):
  - Subset, composition, and Lambert-series expansions `\eqref{eq:c1aslambert}` (lines 937–966).
  - Shareshian--Wachs $(q, t)$-Eulerian polynomial $A_k(q, t)$, general-$t$ $q$-EGF, and $t = 1$
    rational-inverse $q$-EGFs (lines 968–985).
  - Path major-index identity $\sum_{(\rho, \sigma)} q^{\mathrm{maj}(\sigma)} =
    \sum_{\sigma \in S_k} q^{\mathrm{maj}(\sigma) - \mathrm{exc}(\sigma)}$ (lines 986–994).
  - Rescaled generating identity repair (lines 995–998) and analytic $q$-binomial product proof of
    `\eqref{eq:qexpclaim}` (lines 1002–1017).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open scoped Polynomial PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2403_19573

section PathSubsetAndComposition

private lemma qChromaticLeadCoeff_pathGraph_zero :
    qChromaticLeadCoeff (SimpleGraph.pathGraph 0) (fun _ ↦ 1) = 1 := by
  rw [qChromaticLeadCoeff_def, qChromaticPoly_def]
  have hsum_zero : (∑ _v : Fin 0, (1 : ℕ)) = 0 := by simp
  rw [hsum_zero, pow_zero, Polynomial.C_1, one_mul]
  have huniq : ∀ F : GraphFlat (SimpleGraph.pathGraph 0),
      F = GraphFlat.bot (SimpleGraph.pathGraph 0) := fun F ↦ by
    ext e
    simp only [GraphFlat.bot_edges, Finset.notMem_empty, iff_false]
    intro he
    have hed := (isGraphFlat_iff.mp F.isFlat).1 e he
    induction e using Sym2.ind with
    | _ u _ => exact Fin.elim0 u
  rw [Finset.sum_eq_single (GraphFlat.bot (SimpleGraph.pathGraph 0))
    (fun F _ hF ↦ absurd (huniq F) hF) (fun h ↦ absurd (Finset.mem_univ _) h)]
  have hempty : IsEmpty (edgeSubgraph (SimpleGraph.pathGraph 0) ∅).ConnectedComponent :=
    ⟨fun C ↦ by obtain ⟨u, _⟩ := C.exists_rep; exact Fin.elim0 u⟩
  rw [GraphFlat.bot_edges, IncidenceAlgebra.mu_self, Int.cast_one, Polynomial.C_1, one_mul,
    Finset.univ_eq_empty, Finset.prod_empty, Polynomial.coeff_one,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- Subset expansion $c_{P_k}^{\mathbf{1}}(q) = (q - q^2)^k \sum_{S \subseteq E(P_k)}
\prod_{C \in P(S)} (1 - q^{|C|})^{-1}$ for the path graph $P_k$. -/
theorem qChromaticLeadCoeff_pathGraph_one_eq_mul_pow_sum_subsets (k : ℕ) :
    qChromaticLeadCoeff (SimpleGraph.pathGraph k) (fun _ ↦ 1) =
      (ratFuncQ - ratFuncQ ^ 2) ^ k *
        ∑ S ∈ (SimpleGraph.pathGraph k).edgeFinset.powerset,
          ∏ C : (edgeSubgraph (SimpleGraph.pathGraph k) S).ConnectedComponent,
            (1 - ratFuncQ ^ (componentVertexFinset (SimpleGraph.pathGraph k) S C).card)⁻¹ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [qChromaticLeadCoeff_pathGraph_zero, pow_zero, one_mul]
    have hedge : (SimpleGraph.pathGraph 0).edgeFinset = ∅ := by
      ext e
      induction e using Sym2.ind with
      | _ u _ => exact Fin.elim0 u
    rw [hedge, Finset.powerset_empty, Finset.sum_singleton]
    have hempty : IsEmpty (edgeSubgraph (SimpleGraph.pathGraph 0) ∅).ConnectedComponent :=
      ⟨fun C ↦ by obtain ⟨u, _⟩ := C.exists_rep; exact Fin.elim0 u⟩
    rw [Finset.univ_eq_empty, Finset.prod_empty]
  · simpa only [Fintype.card_fin] using
      qChromaticLeadCoeff_one_eq_sum_subsets_of_isTree (SimpleGraph.pathGraph k)
        (SimpleGraph.isTree_pathGraph.mpr hk.ne')

/-- Subset expansion $c_{P_k}^{\mathbf{1}}(q) = q^k \sum_{S \subseteq E(P_k)} \prod_{C \in P(S)}
\frac{(1 - q)^{|C|}}{1 - q^{|C|}}$ for the path graph $P_k$. -/
theorem qChromaticLeadCoeff_pathGraph_one_eq_sum_subsets (k : ℕ) :
    qChromaticLeadCoeff (SimpleGraph.pathGraph k) (fun _ ↦ 1) =
      ratFuncQ ^ k *
        ∑ S ∈ (SimpleGraph.pathGraph k).edgeFinset.powerset,
          ∏ C : (edgeSubgraph (SimpleGraph.pathGraph k) S).ConnectedComponent,
            (1 - ratFuncQ) ^ (componentVertexFinset (SimpleGraph.pathGraph k) S C).card /
              (1 - ratFuncQ ^ (componentVertexFinset (SimpleGraph.pathGraph k) S C).card) := by
  rw [qChromaticLeadCoeff_pathGraph_one_eq_mul_pow_sum_subsets k]
  have hfac : ratFuncQ - ratFuncQ ^ 2 = ratFuncQ * (1 - ratFuncQ) := by ring
  rw [hfac, mul_pow, mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hsum :
      (∑ C : (edgeSubgraph (SimpleGraph.pathGraph k) S).ConnectedComponent,
          (componentVertexFinset (SimpleGraph.pathGraph k) S C).card) = k := by
    simpa [subsetWeight_def] using
      sum_component_subsetWeight (SimpleGraph.pathGraph k) S (fun _ ↦ 1)
  have hpow :
      (1 - ratFuncQ) ^ k =
        ∏ C : (edgeSubgraph (SimpleGraph.pathGraph k) S).ConnectedComponent,
          (1 - ratFuncQ) ^ (componentVertexFinset (SimpleGraph.pathGraph k) S C).card := by
    conv_lhs => rw [← hsum]
    rw [Finset.prod_pow_eq_pow_sum]
  rw [hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun C _ ↦ ?_
  rw [div_eq_mul_inv]

/-- Composition expansion of the path leading-coefficient generating series
$\sum_{k \ge 1} c_{P_k}^{\mathbf{1}}(q)\, t^k =
\sum_{\mu} \prod_{m \in P(\mu)} \frac{((1 - q) q t)^m}{1 - q^m}$. -/
theorem pathLeadGenSeries_eq_sum_composition_div :
    pathLeadGenSeries =
      PowerSeries.mk fun k ↦
        if k = 0 then 0
        else ∑ μ : Composition k,
          (μ.blocks.map fun m ↦ ((1 - ratFuncQ) * ratFuncQ) ^ m / (1 - ratFuncQ ^ m)).prod := by
  rw [pathLeadGenSeries_eq_sum_composition]
  ext k
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  split_ifs with hk
  · rfl
  · refine Finset.sum_congr rfl fun μ _ ↦ ?_
    congr 1
    refine List.map_congr_left fun m _ ↦ ?_
    rw [div_eq_inv_mul]
    congr 1
    congr 1
    ring

end PathSubsetAndComposition

section LambertSeriesAndPath

/-- The classical Lambert series $L(q, x) = \sum_{n \ge 1} \frac{x^n}{1 - q^n}$ viewed as a
formal power series in $x$ over a field $K$. -/
noncomputable def lambertSeriesQ {K : Type*} [Field K] (q : K) : PowerSeries K :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else (1 - q ^ n)⁻¹

/-- Definitional unfolding of `lambertSeriesQ`. -/
theorem lambertSeriesQ_def {K : Type*} [Field K] (q : K) :
    lambertSeriesQ q = PowerSeries.mk fun n ↦ if n = 0 then 0 else (1 - q ^ n)⁻¹ := by
  unfold lambertSeriesQ; rfl

/-- Coefficient extraction for `lambertSeriesQ`: $[X^n]\, L(q, X) = (1 - q^n)^{-1}$ for $n \ge 1$
and $0$ at $n = 0$. -/
@[simp, grind =] theorem coeff_lambertSeriesQ {K : Type*} [Field K] (q : K) (n : ℕ) :
    PowerSeries.coeff n (lambertSeriesQ q) = if n = 0 then 0 else (1 - q ^ n)⁻¹ := by
  rw [lambertSeriesQ_def, PowerSeries.coeff_mk]

/-- Constant coefficient of `lambertSeriesQ`: $L(q, 0) = 0$. -/
@[simp, grind =] theorem constantCoeff_lambertSeriesQ {K : Type*} [Field K] (q : K) :
    PowerSeries.constantCoeff (lambertSeriesQ q) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_lambertSeriesQ,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- Identification of the path block series $\sum_{m \ge 1} \frac{((q - q^2) t)^m}{1 - q^m}$
with the rescaled Lambert series $L(q, (1 - q) q t)$. -/
theorem pathLeadBlockSeries_eq_rescale_lambertSeriesQ :
    pathLeadBlockSeries =
      PowerSeries.rescale ((1 - ratFuncQ) * ratFuncQ) (lambertSeriesQ ratFuncQ) := by
  ext m
  rw [coeff_pathLeadBlockSeries, PowerSeries.coeff_rescale, coeff_lambertSeriesQ]
  split_ifs with hm
  · rw [mul_zero]
  · rw [show (1 - ratFuncQ) * ratFuncQ = ratFuncQ - ratFuncQ ^ 2 by ring, mul_comm]

/-- Functional equation $(1 - L(q, (1 - q) q t))
\left(1 + \sum_{k \ge 1} c_{P_k}^{\mathbf{1}}(q)\, t^k\right) = 1$. -/
theorem one_sub_rescale_lambertSeriesQ_mul_one_add_pathLeadGenSeries :
    (1 - PowerSeries.rescale ((1 - ratFuncQ) * ratFuncQ) (lambertSeriesQ ratFuncQ)) *
        (1 + pathLeadGenSeries) = 1 := by
  rw [← pathLeadBlockSeries_eq_rescale_lambertSeriesQ]
  exact one_sub_pathLeadBlockSeries_mul_one_add_pathLeadGenSeries

/-- Closed-form Lambert-series identity for the path leading-coefficient generating function:
$\sum_{k \ge 1} c_{P_k}^{\mathbf{1}}(q)\, t^k = \frac{1}{1 - L(q, (1 - q) q t)} - 1$. -/
theorem pathLeadGenSeries_eq_inv_rescale_lambertSeriesQ_sub_one :
    pathLeadGenSeries =
      PowerSeries.invOfUnit
        (1 - PowerSeries.rescale ((1 - ratFuncQ) * ratFuncQ) (lambertSeriesQ ratFuncQ)) 1 -
        1 := by
  rw [← pathLeadBlockSeries_eq_rescale_lambertSeriesQ]
  exact pathLeadGenSeries_eq_inv_sub_one

/-- Field-inverse form of the Lambert-series identity for `pathLeadGenSeries`. -/
theorem pathLeadGenSeries_eq_inv_rescale_lambertSeriesQ_sub_one' :
    pathLeadGenSeries =
      (1 - PowerSeries.rescale ((1 - ratFuncQ) * ratFuncQ) (lambertSeriesQ ratFuncQ))⁻¹ - 1 := by
  have hc :
      PowerSeries.constantCoeff
          (1 - PowerSeries.rescale ((1 - ratFuncQ) * ratFuncQ) (lambertSeriesQ ratFuncQ)) =
        ((1 : (RatFunc ℚ)ˣ) : RatFunc ℚ) := by
    rw [map_sub, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_rescale, pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      constantCoeff_lambertSeriesQ, sub_zero, Units.val_one]
  rw [pathLeadGenSeries_eq_inv_rescale_lambertSeriesQ_sub_one, PowerSeries.invOfUnit_eq' _ _ hc]

end LambertSeriesAndPath

section AlgebraicLambertQExp

private lemma derivative_rescale {R : Type*} [CommRing R] (c : R) (f : R⟦X⟧) :
    PowerSeries.derivative (PowerSeries.rescale c f) =
      PowerSeries.C c * PowerSeries.rescale c (PowerSeries.derivative f) := by
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_rescale, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_rescale, PowerSeries.coeff_derivative, pow_succ']
  ring

private lemma one_sub_qInt_ne_zero {K : Type*} [Field K] {q : K}
    (hq : ∀ m : ℕ, 1 ≤ m → q ^ m ≠ 1) (m : ℕ) (hm : 1 ≤ m) :
    IsUnit (QAnalogue.qInt q m) := by
  refine QAnalogue.forall_isUnit_qInt_of_ne_zero (fun k hk h0 ↦ ?_) m hm
  have hmul := QAnalogue.one_sub_mul_qInt q k
  rw [h0, mul_zero] at hmul
  exact hq k hk (sub_eq_zero.mp hmul.symm).symm

private lemma one_sub_X_mul_sub_rescale_q_lambertSeriesQ {K : Type*} [Field K] {q : K}
    (hq : ∀ m : ℕ, 1 ≤ m → q ^ m ≠ 1) :
    (1 - PowerSeries.C (1 - q) * PowerSeries.X) *
        ((lambertSeriesQ q).rescale (1 - q) -
          PowerSeries.rescale q ((lambertSeriesQ q).rescale (1 - q))) =
      PowerSeries.C (1 - q) * PowerSeries.X := by
  let L₁ : K⟦X⟧ := (lambertSeriesQ q).rescale (1 - q)
  have hdiff : L₁ - PowerSeries.rescale q L₁ =
      PowerSeries.mk fun n ↦ if n = 0 then 0 else (1 - q) ^ n := by
    ext n
    rw [map_sub, PowerSeries.coeff_rescale, PowerSeries.coeff_mk]
    cases n with
    | zero => simp [L₁, PowerSeries.coeff_rescale]
    | succ m =>
      have hne : 1 - q ^ (m + 1) ≠ 0 := sub_ne_zero.mpr (hq (m + 1) (Nat.succ_pos m)).symm
      simp only [L₁, PowerSeries.coeff_rescale, coeff_lambertSeriesQ, Nat.succ_ne_zero,
        ↓reduceIte]
      calc
        (1 - q) ^ (m + 1) * (1 - q ^ (m + 1))⁻¹ -
            q ^ (m + 1) * ((1 - q) ^ (m + 1) * (1 - q ^ (m + 1))⁻¹)
          = (1 - q) ^ (m + 1) * ((1 - q ^ (m + 1)) * (1 - q ^ (m + 1))⁻¹) := by ring
        _ = (1 - q) ^ (m + 1) := by rw [mul_inv_cancel₀ hne, mul_one]
  change (1 - PowerSeries.C (1 - q) * PowerSeries.X) * (L₁ - PowerSeries.rescale q L₁) =
    PowerSeries.C (1 - q) * PowerSeries.X
  rw [hdiff]
  ext n
  rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul]
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, mul_zero, sub_zero, PowerSeries.coeff_mk,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
      ite_eq_right_iff.mpr fun h ↦ absurd h.symm one_ne_zero, mul_zero]
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
    cases m with
    | zero => simp
    | succ r => simp [pow_succ']

private lemma qExp_rescale_tel {K : Type*} [Field K] {q : K}
    (hq : ∀ m : ℕ, 1 ≤ m → q ^ m ≠ 1) :
    (1 - PowerSeries.C (1 - q) * PowerSeries.X) * QAnalogue.qExp q =
      PowerSeries.rescale q (QAnalogue.qExp q) := by
  have hode : QAnalogue.qDerivSeries q (QAnalogue.qExp q) = (1 : K⟦X⟧) * QAnalogue.qExp q := by
    rw [one_mul]
    exact QAnalogue.qDerivSeries_qExp (one_sub_qInt_ne_zero hq)
  simpa only [mul_one] using QAnalogue.one_sub_mul_eq_rescale hode

private lemma X_mul_derivative_qExp_qDiff {K : Type*} [Field K] {q : K}
    (hq : ∀ m : ℕ, 1 ≤ m → q ^ m ≠ 1) :
    (1 - PowerSeries.C (1 - q) * PowerSeries.X) *
          (PowerSeries.X * PowerSeries.derivative (QAnalogue.qExp q)) -
        PowerSeries.rescale q (PowerSeries.X * PowerSeries.derivative (QAnalogue.qExp q)) =
      PowerSeries.C (1 - q) * PowerSeries.X * QAnalogue.qExp q := by
  have hder := congrArg PowerSeries.derivative (qExp_rescale_tel hq)
  have hdu :
      PowerSeries.derivative ((1 : K⟦X⟧) - PowerSeries.C (1 - q) * PowerSeries.X) =
        -PowerSeries.C (1 - q) := by
    simp
  rw [Derivation.leibniz, derivative_rescale, hdu, smul_eq_mul, smul_eq_mul] at hder
  have hX := congrArg (PowerSeries.X * ·) hder
  have hres :
      PowerSeries.X *
          (PowerSeries.C q * PowerSeries.rescale q (PowerSeries.derivative (QAnalogue.qExp q))) =
        PowerSeries.rescale q (PowerSeries.X * PowerSeries.derivative (QAnalogue.qExp q)) := by
    rw [map_mul, PowerSeries.rescale_X]
    ring
  rw [hres] at hX
  have hXF :
      PowerSeries.X *
          ((1 - PowerSeries.C (1 - q) * PowerSeries.X) *
              PowerSeries.derivative (QAnalogue.qExp q) +
            QAnalogue.qExp q * -PowerSeries.C (1 - q)) =
        (1 - PowerSeries.C (1 - q) * PowerSeries.X) *
            (PowerSeries.X * PowerSeries.derivative (QAnalogue.qExp q)) -
          PowerSeries.C (1 - q) * PowerSeries.X * QAnalogue.qExp q := by
    ring
  rw [hXF] at hX
  exact sub_eq_of_eq_add (by rw [← hX]; ring)

private lemma lambert_mul_qExp_qDiff {K : Type*} [Field K] {q : K}
    (hq : ∀ m : ℕ, 1 ≤ m → q ^ m ≠ 1) :
    (1 - PowerSeries.C (1 - q) * PowerSeries.X) *
          ((lambertSeriesQ q).rescale (1 - q) * QAnalogue.qExp q) -
        PowerSeries.rescale q ((lambertSeriesQ q).rescale (1 - q) * QAnalogue.qExp q) =
      PowerSeries.C (1 - q) * PowerSeries.X * QAnalogue.qExp q := by
  rw [map_mul, ← qExp_rescale_tel hq]
  calc
    (1 - PowerSeries.C (1 - q) * PowerSeries.X) *
          ((lambertSeriesQ q).rescale (1 - q) * QAnalogue.qExp q) -
        PowerSeries.rescale q ((lambertSeriesQ q).rescale (1 - q)) *
          ((1 - PowerSeries.C (1 - q) * PowerSeries.X) * QAnalogue.qExp q)
      = (1 - PowerSeries.C (1 - q) * PowerSeries.X) *
          ((lambertSeriesQ q).rescale (1 - q) -
            PowerSeries.rescale q ((lambertSeriesQ q).rescale (1 - q))) *
          QAnalogue.qExp q := by ring
    _ = PowerSeries.C (1 - q) * PowerSeries.X * QAnalogue.qExp q := by
        rw [one_sub_X_mul_sub_rescale_q_lambertSeriesQ hq]

private lemma eq_zero_of_one_sub_mul_eq_rescale {K : Type*} [Field K] {q : K}
    (hq : ∀ m : ℕ, 1 ≤ m → q ^ m ≠ 1) {D : K⟦X⟧} (h0 : PowerSeries.constantCoeff D = 0)
    (hD : (1 - PowerSeries.C (1 - q) * PowerSeries.X) * D = PowerSeries.rescale q D) :
    D = 0 := by
  ext n
  rw [map_zero]
  induction n with
  | zero => rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, h0]
  | succ m ih =>
    have hc := congrArg (PowerSeries.coeff (m + 1)) hD
    rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, ih, mul_zero, sub_zero, PowerSeries.coeff_rescale] at hc
    have hmul : (1 - q ^ (m + 1)) * PowerSeries.coeff (m + 1) D = 0 := by
      linear_combination hc
    have hne : (1 - q ^ (m + 1) : K) ≠ 0 :=
      sub_ne_zero.mpr (hq (m + 1) (Nat.succ_pos m)).symm
    exact (mul_eq_zero.mp hmul).resolve_left hne

/-- Algebraic form of $L(q, (1 - q) x)\, \exp_q(x) = x\, \exp_q'(x)$ over any field $K$
satisfying $q^m \ne 1$ for all $m \ge 1$. -/
theorem rescale_lambertSeriesQ_mul_qExp {K : Type*} [Field K] {q : K}
    (hq : ∀ m : ℕ, 1 ≤ m → q ^ m ≠ 1) :
    (lambertSeriesQ q).rescale (1 - q) * QAnalogue.qExp q =
      PowerSeries.X * PowerSeries.derivative (QAnalogue.qExp q) := by
  have hdiff :
      (1 - PowerSeries.C (1 - q) * PowerSeries.X) *
          (PowerSeries.X * PowerSeries.derivative (QAnalogue.qExp q) -
            (lambertSeriesQ q).rescale (1 - q) * QAnalogue.qExp q) =
        PowerSeries.rescale q
          (PowerSeries.X * PowerSeries.derivative (QAnalogue.qExp q) -
            (lambertSeriesQ q).rescale (1 - q) * QAnalogue.qExp q) := by
    rw [mul_sub, map_sub (PowerSeries.rescale q)]
    linear_combination X_mul_derivative_qExp_qDiff hq - lambert_mul_qExp_qDiff hq
  have hcc :
      PowerSeries.constantCoeff
          (PowerSeries.X * PowerSeries.derivative (QAnalogue.qExp q) -
            (lambertSeriesQ q).rescale (1 - q) * QAnalogue.qExp q) = 0 := by
    have hccL : PowerSeries.constantCoeff ((lambertSeriesQ q).rescale (1 - q)) = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
        one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_lambertSeriesQ]
    rw [map_sub, map_mul, PowerSeries.constantCoeff_X, zero_mul, map_mul, hccL, zero_mul,
      sub_zero]
  exact (sub_eq_zero.mp (eq_zero_of_one_sub_mul_eq_rescale hq hcc hdiff)).symm

/-- Logarithmic-derivative identity $L(q, (1 - q) x) = x \frac{\exp_q'(x)}{\exp_q(x)}$ via
`PowerSeries.invOfUnit` over any field $K$ with $q^m \ne 1$ ($m \ge 1$). -/
theorem rescale_lambertSeriesQ_eq_X_mul_derivative_qExp_mul_invOfUnit {K : Type*} [Field K]
    {q : K} (hq : ∀ m : ℕ, 1 ≤ m → q ^ m ≠ 1) :
    PowerSeries.rescale (1 - q) (lambertSeriesQ q) =
      PowerSeries.X * PowerSeries.derivative (QAnalogue.qExp q) *
        PowerSeries.invOfUnit (QAnalogue.qExp q) 1 := by
  have hmul := congrArg (· * PowerSeries.invOfUnit (QAnalogue.qExp q) 1)
    (rescale_lambertSeriesQ_mul_qExp hq)
  have hc : PowerSeries.constantCoeff (QAnalogue.qExp q) = ((1 : Kˣ) : K) := by
    simp
  rwa [mul_assoc, PowerSeries.mul_invOfUnit _ 1 hc, mul_one] at hmul

/-- Field-inverse form of $L(q, (1 - q) x) = x \frac{\exp_q'(x)}{\exp_q(x)}$ over any field
$K$ with $q^m \ne 1$ ($m \ge 1$). -/
theorem rescale_lambertSeriesQ_eq_X_mul_derivative_qExp_mul_inv {K : Type*} [Field K]
    {q : K} (hq : ∀ m : ℕ, 1 ≤ m → q ^ m ≠ 1) :
    PowerSeries.rescale (1 - q) (lambertSeriesQ q) =
      PowerSeries.X * PowerSeries.derivative (QAnalogue.qExp q) * (QAnalogue.qExp q)⁻¹ := by
  have hc : PowerSeries.constantCoeff (QAnalogue.qExp q) = ((1 : Kˣ) : K) := by
    simp
  rw [rescale_lambertSeriesQ_eq_X_mul_derivative_qExp_mul_invOfUnit hq,
    PowerSeries.invOfUnit_eq' _ 1 hc]

/-- For every $m \ge 1$, $q^m \ne 1$ in $\mathbb{Q}(q)$. -/
theorem ratFuncQ_pow_ne_one {m : ℕ} (hm : 1 ≤ m) : ratFuncQ ^ m ≠ 1 :=
  (sub_ne_zero.mp (one_sub_ratFuncQ_pow_ne_zero hm)).symm

/-- Rational-function specialization of $L(q, (1 - q) x)\, \exp_q(x) = x\, \exp_q'(x)$ over
$\mathbb{Q}(q)$. -/
theorem rescale_lambertSeriesQ_ratFuncQ_mul_qExp :
    (lambertSeriesQ ratFuncQ).rescale (1 - ratFuncQ) * QAnalogue.qExp ratFuncQ =
      PowerSeries.X * PowerSeries.derivative (QAnalogue.qExp ratFuncQ) :=
  rescale_lambertSeriesQ_mul_qExp fun _ hm ↦ ratFuncQ_pow_ne_one hm

/-- Rational-function specialization of $L(q, (1 - q) x) = x \frac{\exp_q'(x)}{\exp_q(x)}$ via
`PowerSeries.invOfUnit` over $\mathbb{Q}(q)$. -/
theorem rescale_lambertSeriesQ_ratFuncQ_eq_X_mul_derivative_qExp_mul_invOfUnit :
    PowerSeries.rescale (1 - ratFuncQ) (lambertSeriesQ ratFuncQ) =
      PowerSeries.X * PowerSeries.derivative (QAnalogue.qExp ratFuncQ) *
        PowerSeries.invOfUnit (QAnalogue.qExp ratFuncQ) 1 :=
  rescale_lambertSeriesQ_eq_X_mul_derivative_qExp_mul_invOfUnit fun _ hm ↦ ratFuncQ_pow_ne_one hm

/-- Rational-function field-inverse specialization of
$L(q, (1 - q) x) = x \frac{\exp_q'(x)}{\exp_q(x)}$ over $\mathbb{Q}(q)$. -/
theorem rescale_lambertSeriesQ_ratFuncQ_eq_X_mul_derivative_qExp_mul_inv :
    PowerSeries.rescale (1 - ratFuncQ) (lambertSeriesQ ratFuncQ) =
      PowerSeries.X * PowerSeries.derivative (QAnalogue.qExp ratFuncQ) *
        (QAnalogue.qExp ratFuncQ)⁻¹ :=
  rescale_lambertSeriesQ_eq_X_mul_derivative_qExp_mul_inv fun _ hm ↦ ratFuncQ_pow_ne_one hm

end AlgebraicLambertQExp

section AnalyticLambertQExp

private lemma tendsto_derivative {R : Type*} [CommSemiring R] [TopologicalSpace R]
    [ContinuousMul R] {ι : Type*} {F : ι → R⟦X⟧} {u : Filter ι} {L : R⟦X⟧}
    (hF : Filter.Tendsto F u (nhds L)) :
    Filter.Tendsto (fun i ↦ PowerSeries.derivative (F i)) u
      (nhds (PowerSeries.derivative L)) := by
  rw [PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto] at hF ⊢
  intro d
  simpa only [PowerSeries.coeff_derivative, Nat.cast_add, Nat.cast_one] using
    (hF (d + 1)).mul_const ((d : R) + 1)

private lemma neg_X_mul_derivative_prod_range_eulerFactor {K : Type*} [Field K] (q : K) (N : ℕ) :
    -(PowerSeries.X *
        PowerSeries.derivative
          (∏ k ∈ Finset.range N,
            ((1 : K⟦X⟧) - PowerSeries.C ((1 - q) * q ^ k) * PowerSeries.X))) *
        (∏ k ∈ Finset.range N,
          Ring.inverse ((1 : K⟦X⟧) - PowerSeries.C ((1 - q) * q ^ k) * PowerSeries.X)) =
      ∑ k ∈ Finset.range N,
        (PowerSeries.C ((1 - q) * q ^ k) * PowerSeries.X) *
          Ring.inverse ((1 : K⟦X⟧) - PowerSeries.C ((1 - q) * q ^ k) * PowerSeries.X) := by
  let u : ℕ → K⟦X⟧ := fun k ↦ (1 : K⟦X⟧) - PowerSeries.C ((1 - q) * q ^ k) * PowerSeries.X
  have hu : ∀ k : ℕ, IsUnit (u k) := fun k ↦ by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [u]
  have hPQ : ∀ M : ℕ,
      (∏ k ∈ Finset.range M, u k) * (∏ k ∈ Finset.range M, Ring.inverse (u k)) = 1 := fun M ↦ by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun k _ ↦ Ring.mul_inverse_cancel _ (hu k)
  change -(PowerSeries.X * PowerSeries.derivative (∏ k ∈ Finset.range N, u k)) *
      (∏ k ∈ Finset.range N, Ring.inverse (u k)) =
    ∑ k ∈ Finset.range N, (PowerSeries.C ((1 - q) * q ^ k) * PowerSeries.X) * Ring.inverse (u k)
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.sum_range_succ]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have hdu : PowerSeries.derivative (u N) = -PowerSeries.C ((1 - q) * q ^ N) := by
      dsimp only [u]
      rw [map_sub, PowerSeries.derivative_one, PowerSeries.derivative_C_mul_X, zero_sub]
    rw [hdu]
    calc
      -(PowerSeries.X * ((∏ k ∈ Finset.range N, u k) * (-PowerSeries.C ((1 - q) * q ^ N)) +
          u N * PowerSeries.derivative (∏ k ∈ Finset.range N, u k))) *
          ((∏ k ∈ Finset.range N, Ring.inverse (u k)) * Ring.inverse (u N))
        = ((∏ k ∈ Finset.range N, u k) * (∏ k ∈ Finset.range N, Ring.inverse (u k))) *
            ((PowerSeries.C ((1 - q) * q ^ N) * PowerSeries.X) * Ring.inverse (u N)) +
          (u N * Ring.inverse (u N)) *
            (-(PowerSeries.X * PowerSeries.derivative (∏ k ∈ Finset.range N, u k)) *
              (∏ k ∈ Finset.range N, Ring.inverse (u k))) := by ring
      _ = (∑ k ∈ Finset.range N,
              (PowerSeries.C ((1 - q) * q ^ k) * PowerSeries.X) * Ring.inverse (u k)) +
            (PowerSeries.C ((1 - q) * q ^ N) * PowerSeries.X) * Ring.inverse (u N) := by
          rw [hPQ N, Ring.mul_inverse_cancel _ (hu N), one_mul, one_mul, ih, add_comm]

private lemma coeff_C_mul_X_pow_succ {K : Type*} [CommRing K] (a : K) (j n : ℕ) :
    PowerSeries.coeff n ((PowerSeries.C a * PowerSeries.X) ^ (j + 1)) =
      if n = j + 1 then a ^ (j + 1) else 0 := by
  rw [mul_pow, ← map_pow, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  split_ifs with h
  · rw [mul_one]
  · rw [mul_zero]

private lemma hasSum_double_qExp_logDerivTerm {K : Type*} [NormedField K]
    {q : K} (hq : ‖q‖ < 1) :
    HasSum
      (fun p : ℕ × ℕ ↦ (PowerSeries.C ((1 - q) * q ^ p.1) * PowerSeries.X) ^ (p.2 + 1))
      (PowerSeries.rescale (1 - q) (lambertSeriesQ q)) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro n
  cases n with
  | zero =>
    have h0 : (fun p : ℕ × ℕ ↦
        PowerSeries.coeff 0 ((PowerSeries.C ((1 - q) * q ^ p.1) * PowerSeries.X) ^ (p.2 + 1))) =
        fun _ ↦ (0 : K) := by
      ext p
      rw [coeff_C_mul_X_pow_succ, ite_eq_right (Nat.succ_ne_zero p.2).symm]
    rw [h0, PowerSeries.coeff_rescale, pow_zero, one_mul, coeff_lambertSeriesQ,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    exact hasSum_zero
  | succ m =>
    let ι : ℕ → ℕ × ℕ := fun k ↦ (k, m)
    have hinj : Function.Injective ι := fun k₁ k₂ h ↦ (Prod.ext_iff.mp h).1
    have hout : ∀ p : ℕ × ℕ, p ∉ Set.range ι →
        PowerSeries.coeff (m + 1)
          ((PowerSeries.C ((1 - q) * q ^ p.1) * PowerSeries.X) ^ (p.2 + 1)) = 0 := by
      intro p hp
      rw [coeff_C_mul_X_pow_succ]
      split_ifs with h
      · exfalso
        apply hp
        refine ⟨p.1, ?_⟩
        ext <;> simp [ι, Nat.succ.inj h]
      · rfl
    rw [← hinj.hasSum_iff hout]
    have hcomp :
        ((fun p : ℕ × ℕ ↦ PowerSeries.coeff (m + 1)
            ((PowerSeries.C ((1 - q) * q ^ p.1) * PowerSeries.X) ^ (p.2 + 1))) ∘ ι) =
          fun k : ℕ ↦ (1 - q) ^ (m + 1) * (q ^ (m + 1)) ^ k := by
      ext k
      dsimp only [Function.comp_def, ι]
      rw [coeff_C_mul_X_pow_succ, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_pow,
        ← pow_mul, mul_comm k (m + 1), pow_mul]
    rw [hcomp, PowerSeries.coeff_rescale, coeff_lambertSeriesQ,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m))]
    have hnorm : ‖q ^ (m + 1)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero m)
    exact (hasSum_geometric_of_norm_lt_one hnorm).mul_left ((1 - q) ^ (m + 1))

private lemma hasSum_inner_j_qExp_logDerivTerm {K : Type*} [NormedField K] (q : K) (k : ℕ) :
    HasSum (fun j : ℕ ↦ (PowerSeries.C ((1 - q) * q ^ k) * PowerSeries.X) ^ (j + 1))
      ((PowerSeries.C ((1 - q) * q ^ k) * PowerSeries.X) *
        Ring.inverse ((1 : K⟦X⟧) - PowerSeries.C ((1 - q) * q ^ k) * PowerSeries.X)) := by
  let f : K⟦X⟧ := PowerSeries.C ((1 - q) * q ^ k) * PowerSeries.X
  have hf0 : PowerSeries.constantCoeff f = 0 := by simp [f]
  have hsum := (PowerSeries.WithPiTopology.summable_pow_of_constantCoeff_eq_zero hf0).hasSum
  have hmul : (∑' j : ℕ, f ^ j) * (1 - f) = 1 :=
    PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero hf0
  have hu : IsUnit (1 - f) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, hf0, sub_zero]
    exact isUnit_one
  have htsum : ∑' j : ℕ, f ^ j = Ring.inverse (1 - f) := by
    have h' := congrArg (· * Ring.inverse (1 - f)) hmul
    rwa [mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one, one_mul] at h'
  have hsum' : HasSum (fun j : ℕ ↦ f * f ^ j) (f * Ring.inverse (1 - f)) := by
    simpa only [htsum] using hsum.mul_left f
  simpa only [f, ← pow_succ'] using hsum'

/-- Geometric-series expansion of the Lambert summands for $\lVert q \rVert < 1$:
$\sum_{k \ge 0} \frac{(1 - q) q^k X}{1 - (1 - q) q^k X} = L(q, (1 - q) X)$ in
`PowerSeries.WithPiTopology`. -/
theorem hasSum_qExp_logDerivTerm_eq_rescale_lambertSeriesQ {K : Type*} [NormedField K]
    {q : K} (hq : ‖q‖ < 1) :
    HasSum
      (fun k : ℕ ↦
        (PowerSeries.C ((1 - q) * q ^ k) * PowerSeries.X) *
          Ring.inverse ((1 : K⟦X⟧) - PowerSeries.C ((1 - q) * q ^ k) * PowerSeries.X))
      (PowerSeries.rescale (1 - q) (lambertSeriesQ q)) :=
  (hasSum_double_qExp_logDerivTerm hq).prod_fiberwise fun k ↦
    hasSum_inner_j_qExp_logDerivTerm q k

/-- Infinite-sum identity $\sum_{k = 0}^{\infty} \frac{(1 - q) q^k X}{1 - (1 - q) q^k X} =
L(q, (1 - q) X)$ for $\lVert q \rVert < 1$. -/
theorem tsum_qExp_logDerivTerm_eq_rescale_lambertSeriesQ {K : Type*} [NormedField K]
    {q : K} (hq : ‖q‖ < 1) :
    (∑' k : ℕ,
        (PowerSeries.C ((1 - q) * q ^ k) * PowerSeries.X) *
          Ring.inverse ((1 : K⟦X⟧) - PowerSeries.C ((1 - q) * q ^ k) * PowerSeries.X)) =
      PowerSeries.rescale (1 - q) (lambertSeriesQ q) :=
  (hasSum_qExp_logDerivTerm_eq_rescale_lambertSeriesQ hq).tsum_eq

/-- Double-sum exchange identity for $\lVert q \rVert < 1$:
$\sum_{k \ge 0} \sum_{j \ge 0} ((1 - q) q^k X)^{j+1} =
\sum_{j \ge 0} \frac{((1 - q) X)^{j+1}}{1 - q^{j+1}} = L(q, (1 - q) X)$. -/
theorem tsum_double_qExp_logDerivTerm_eq_rescale_lambertSeriesQ {K : Type*} [NormedField K]
    {q : K} (hq : ‖q‖ < 1) :
    (∑' k : ℕ, ∑' j : ℕ, (PowerSeries.C ((1 - q) * q ^ k) * PowerSeries.X) ^ (j + 1)) =
      ∑' j : ℕ, (1 - q ^ (j + 1))⁻¹ • (PowerSeries.C (1 - q) * PowerSeries.X) ^ (j + 1) ∧
      (∑' j : ℕ, (1 - q ^ (j + 1))⁻¹ • (PowerSeries.C (1 - q) * PowerSeries.X) ^ (j + 1)) =
        PowerSeries.rescale (1 - q) (lambertSeriesQ q) := by
  have hprod := hasSum_double_qExp_logDerivTerm hq
  have houter_k :
      (∑' k : ℕ, ∑' j : ℕ, (PowerSeries.C ((1 - q) * q ^ k) * PowerSeries.X) ^ (j + 1)) =
        PowerSeries.rescale (1 - q) (lambertSeriesQ q) := by
    have h1 := (hasSum_qExp_logDerivTerm_eq_rescale_lambertSeriesQ hq).tsum_eq
    refine Eq.trans ?_ h1
    exact tsum_congr fun k ↦ (hasSum_inner_j_qExp_logDerivTerm q k).tsum_eq
  have hinner_j : ∀ j : ℕ,
      HasSum (fun k : ℕ ↦ (PowerSeries.C ((1 - q) * q ^ k) * PowerSeries.X) ^ (j + 1))
        ((1 - q ^ (j + 1))⁻¹ • (PowerSeries.C (1 - q) * PowerSeries.X) ^ (j + 1)) := by
    intro j
    rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
    intro n
    simp_rw [coeff_C_mul_X_pow_succ]
    rw [PowerSeries.coeff_smul, coeff_C_mul_X_pow_succ, smul_eq_mul]
    split_ifs with hn
    · have hgeom : HasSum (fun k : ℕ ↦ (q ^ (j + 1)) ^ k) (1 - q ^ (j + 1))⁻¹ := by
        refine hasSum_geometric_of_norm_lt_one ?_
        rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero j)
      have hfun : (fun k : ℕ ↦ ((1 - q) * q ^ k) ^ (j + 1)) =
          fun k : ℕ ↦ (q ^ (j + 1)) ^ k * (1 - q) ^ (j + 1) := by
        ext k
        rw [mul_pow, ← pow_mul, mul_comm k (j + 1), pow_mul, mul_comm]
      rw [hfun]
      exact hgeom.mul_right ((1 - q) ^ (j + 1))
    · rw [mul_zero]
      exact hasSum_zero
  have hhas_j :
      HasSum (fun j : ℕ ↦ (1 - q ^ (j + 1))⁻¹ • (PowerSeries.C (1 - q) * PowerSeries.X) ^ (j + 1))
        (PowerSeries.rescale (1 - q) (lambertSeriesQ q)) :=
    ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hprod).prod_fiberwise fun j ↦ hinner_j j
  exact ⟨houter_k.trans hhas_j.tsum_eq.symm, hhas_j.tsum_eq⟩

/-- Logarithmic derivative of Euler's $q$-exponential product for $\lVert q \rVert < 1$:
$\sum_{k = 0}^{\infty} \frac{(1 - q) q^k X}{1 - (1 - q) q^k X} =
X \frac{\exp_q'(X)}{\exp_q(X)}$ via `QAnalogue.qExp_eq_tprod_ringInverse`. -/
theorem hasSum_qExp_logDerivTerm_eq_X_mul_derivative_qExp_mul_ringInverse {K : Type*}
    [NormedField K] [CompleteSpace K] {q : K} (hq : ‖q‖ < 1) :
    HasSum
      (fun k : ℕ ↦
        (PowerSeries.C ((1 - q) * q ^ k) * PowerSeries.X) *
          Ring.inverse ((1 : K⟦X⟧) - PowerSeries.C ((1 - q) * q ^ k) * PowerSeries.X))
      (PowerSeries.X * PowerSeries.derivative (QAnalogue.qExp q) *
        Ring.inverse (QAnalogue.qExp q)) := by
  have hinv_prod : HasProd
      (fun k : ℕ ↦ (1 : K⟦X⟧) - PowerSeries.C ((1 - q) * q ^ k) * PowerSeries.X)
      (Ring.inverse (QAnalogue.qExp q)) :=
    QAnalogue.hasProd_euler_qExp_inv hq
  have hprod : HasProd
      (fun k : ℕ ↦ Ring.inverse ((1 : K⟦X⟧) - PowerSeries.C ((1 - q) * q ^ k) * PowerSeries.X))
      (QAnalogue.qExp q) := by
    have ht := QAnalogue.qExp_eq_tprod_ringInverse hq
    have hp := (QAnalogue.hasProd_ringInverse_euler_qExp hq).multipliable.hasProd
    rwa [← ht] at hp
  have hP := hinv_prod.tendsto_prod_nat
  have hQ := hprod.tendsto_prod_nat
  have hdP := tendsto_derivative hP
  have hlim_lhs :
      Filter.Tendsto
        (fun N : ℕ ↦
          -(PowerSeries.X *
              PowerSeries.derivative (∏ k ∈ Finset.range N,
                ((1 : K⟦X⟧) - PowerSeries.C ((1 - q) * q ^ k) * PowerSeries.X))) *
            (∏ k ∈ Finset.range N,
              Ring.inverse ((1 : K⟦X⟧) - PowerSeries.C ((1 - q) * q ^ k) * PowerSeries.X)))
        Filter.atTop
        (nhds (-(PowerSeries.X * PowerSeries.derivative (Ring.inverse (QAnalogue.qExp q))) *
          QAnalogue.qExp q)) :=
    ((tendsto_const_nhds.mul hdP).neg).mul hQ
  have heq_lim :
      -(PowerSeries.X * PowerSeries.derivative (Ring.inverse (QAnalogue.qExp q))) *
          QAnalogue.qExp q =
        PowerSeries.X * PowerSeries.derivative (QAnalogue.qExp q) *
          Ring.inverse (QAnalogue.qExp q) := by
    have hmul : QAnalogue.qExp q * Ring.inverse (QAnalogue.qExp q) = 1 :=
      Ring.mul_inverse_cancel _ (QAnalogue.isUnit_qExp q)
    have hder := congrArg PowerSeries.derivative hmul
    rw [Derivation.leibniz, PowerSeries.derivative_one, smul_eq_mul, smul_eq_mul] at hder
    have hder' : -(PowerSeries.derivative (Ring.inverse (QAnalogue.qExp q)) * QAnalogue.qExp q) =
        PowerSeries.derivative (QAnalogue.qExp q) * Ring.inverse (QAnalogue.qExp q) := by
      linear_combination -hder
    calc
      -(PowerSeries.X * PowerSeries.derivative (Ring.inverse (QAnalogue.qExp q))) *
          QAnalogue.qExp q
        = PowerSeries.X *
            (-(PowerSeries.derivative (Ring.inverse (QAnalogue.qExp q)) * QAnalogue.qExp q)) := by
            ring
      _ = PowerSeries.X * PowerSeries.derivative (QAnalogue.qExp q) *
            Ring.inverse (QAnalogue.qExp q) := by rw [hder', mul_assoc]
  rw [heq_lim] at hlim_lhs
  have hsum_lim :
      Filter.Tendsto
        (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
          (PowerSeries.C ((1 - q) * q ^ k) * PowerSeries.X) *
            Ring.inverse ((1 : K⟦X⟧) - PowerSeries.C ((1 - q) * q ^ k) * PowerSeries.X))
        Filter.atTop
        (nhds (PowerSeries.X * PowerSeries.derivative (QAnalogue.qExp q) *
          Ring.inverse (QAnalogue.qExp q))) := by
    simpa only [neg_X_mul_derivative_prod_range_eulerFactor q] using hlim_lhs
  have hsumm :
      Summable (fun k : ℕ ↦
        (PowerSeries.C ((1 - q) * q ^ k) * PowerSeries.X) *
          Ring.inverse ((1 : K⟦X⟧) - PowerSeries.C ((1 - q) * q ^ k) * PowerSeries.X)) :=
    (hasSum_qExp_logDerivTerm_eq_rescale_lambertSeriesQ hq).summable
  have hlim_sum := hsumm.hasSum.tendsto_sum_nat
  have hval := tendsto_nhds_unique hlim_sum hsum_lim
  have hsum_final := hsumm.hasSum
  rwa [hval] at hsum_final

/-- Infinite-sum identity $\sum_{k = 0}^{\infty} \frac{(1 - q) q^k X}{1 - (1 - q) q^k X} =
X \frac{\exp_q'(X)}{\exp_q(X)}$ for $\lVert q \rVert < 1$. -/
theorem tsum_qExp_logDerivTerm_eq_X_mul_derivative_qExp_mul_ringInverse {K : Type*}
    [NormedField K] [CompleteSpace K] {q : K} (hq : ‖q‖ < 1) :
    (∑' k : ℕ,
        (PowerSeries.C ((1 - q) * q ^ k) * PowerSeries.X) *
          Ring.inverse ((1 : K⟦X⟧) - PowerSeries.C ((1 - q) * q ^ k) * PowerSeries.X)) =
      PowerSeries.X * PowerSeries.derivative (QAnalogue.qExp q) *
        Ring.inverse (QAnalogue.qExp q) :=
  (hasSum_qExp_logDerivTerm_eq_X_mul_derivative_qExp_mul_ringInverse hq).tsum_eq

/-- Analytic $\lVert q \rVert < 1$ proof of $L(q, (1 - q) X) = X \frac{\exp_q'(X)}{\exp_q(X)}$
deduced directly from Euler's infinite product and the logarithmic-derivative series without
invoking the algebraic recurrence proof. -/
theorem rescale_lambertSeriesQ_eq_X_mul_derivative_qExp_mul_invOfUnit_of_norm_lt_one {K : Type*}
    [NormedField K] [CompleteSpace K] {q : K} (hq : ‖q‖ < 1) :
    PowerSeries.rescale (1 - q) (lambertSeriesQ q) =
      PowerSeries.X * PowerSeries.derivative (QAnalogue.qExp q) *
        PowerSeries.invOfUnit (QAnalogue.qExp q) 1 := by
  have h1 := tsum_qExp_logDerivTerm_eq_rescale_lambertSeriesQ hq
  have h2 := tsum_qExp_logDerivTerm_eq_X_mul_derivative_qExp_mul_ringInverse hq
  have h3 := h1.symm.trans h2
  have hc : PowerSeries.constantCoeff (QAnalogue.qExp q) = ((1 : Kˣ) : K) := by simp
  have hring : Ring.inverse (QAnalogue.qExp q) = PowerSeries.invOfUnit (QAnalogue.qExp q) 1 := by
    have hprod : QAnalogue.qExp q * PowerSeries.invOfUnit (QAnalogue.qExp q) 1 = 1 :=
      PowerSeries.mul_invOfUnit _ 1 hc
    have hmul := congrArg (Ring.inverse (QAnalogue.qExp q) * ·) hprod
    rw [← mul_assoc, Ring.inverse_mul_cancel _ (QAnalogue.isUnit_qExp q), one_mul, mul_one]
      at hmul
    exact hmul.symm
  rwa [hring] at h3

end AnalyticLambertQExp

section PathQExpConnectionAndRepair

private lemma rescale_inv_one_sub_rescale_lambertSeriesQ :
    PowerSeries.rescale ratFuncQ⁻¹
        (PowerSeries.rescale ((1 - ratFuncQ) * ratFuncQ) (lambertSeriesQ ratFuncQ)) =
      PowerSeries.rescale (1 - ratFuncQ) (lambertSeriesQ ratFuncQ) := by
  rw [PowerSeries.rescale_rescale, mul_assoc, mul_inv_cancel₀ ratFuncQ_ne_zero, mul_one]

/-- Product form of the sharp repair of the path $q$-exponential generating identity:
$(\exp_q(t) - t \exp_q'(t)) \left(1 + \sum_{k \ge 1} c_{P_k}^{\mathbf{1}}(q) (t / q)^k\right)
= \exp_q(t)$. -/
theorem qExp_sub_X_mul_derivative_mul_one_add_rescale_inv_pathLeadGenSeries :
    (QAnalogue.qExp ratFuncQ - PowerSeries.X * PowerSeries.derivative (QAnalogue.qExp ratFuncQ)) *
        (1 + PowerSeries.rescale ratFuncQ⁻¹ pathLeadGenSeries) =
      QAnalogue.qExp ratFuncQ := by
  have h1 := congrArg (PowerSeries.rescale ratFuncQ⁻¹)
    one_sub_rescale_lambertSeriesQ_mul_one_add_pathLeadGenSeries
  simp only [map_mul, map_sub, map_add, map_one, rescale_inv_one_sub_rescale_lambertSeriesQ] at h1
  have h2 := congrArg (QAnalogue.qExp ratFuncQ * ·) h1
  rw [mul_one, ← mul_assoc, mul_sub, mul_one] at h2
  have hmul :
      QAnalogue.qExp ratFuncQ * PowerSeries.rescale (1 - ratFuncQ) (lambertSeriesQ ratFuncQ) =
        PowerSeries.X * PowerSeries.derivative (QAnalogue.qExp ratFuncQ) := by
    rw [mul_comm]
    exact rescale_lambertSeriesQ_ratFuncQ_mul_qExp
  rwa [hmul] at h2

/-- Sharp repair of the printed path $q$-exponential identity via `PowerSeries.invOfUnit`:
$1 + \sum_{k \ge 1} c_{P_k}^{\mathbf{1}}(q) (t / q)^k =
\frac{\exp_q(t)}{\exp_q(t) - t \exp_q'(t)}$. -/
theorem one_add_rescale_inv_pathLeadGenSeries_eq_qExp_div :
    1 + PowerSeries.rescale ratFuncQ⁻¹ pathLeadGenSeries =
      QAnalogue.qExp ratFuncQ *
        PowerSeries.invOfUnit
          (QAnalogue.qExp ratFuncQ -
            PowerSeries.X * PowerSeries.derivative (QAnalogue.qExp ratFuncQ)) 1 := by
  have hc :
      PowerSeries.constantCoeff
          (QAnalogue.qExp ratFuncQ -
            PowerSeries.X * PowerSeries.derivative (QAnalogue.qExp ratFuncQ)) =
        ((1 : (RatFunc ℚ)ˣ) : RatFunc ℚ) := by
    simp
  have hmul := congrArg
    (PowerSeries.invOfUnit
      (QAnalogue.qExp ratFuncQ -
        PowerSeries.X * PowerSeries.derivative (QAnalogue.qExp ratFuncQ)) 1 * ·)
    qExp_sub_X_mul_derivative_mul_one_add_rescale_inv_pathLeadGenSeries
  rw [← mul_assoc, PowerSeries.invOfUnit_mul _ 1 hc, one_mul, mul_comm _ (QAnalogue.qExp ratFuncQ)]
    at hmul
  exact hmul

/-- Field-inverse form of the sharp repair of the printed path $q$-exponential identity:
$1 + \sum_{k \ge 1} c_{P_k}^{\mathbf{1}}(q) (t / q)^k =
\exp_q(t)\, (\exp_q(t) - t \exp_q'(t))^{-1}$. -/
theorem one_add_rescale_inv_pathLeadGenSeries_eq_qExp_mul_inv :
    1 + PowerSeries.rescale ratFuncQ⁻¹ pathLeadGenSeries =
      QAnalogue.qExp ratFuncQ *
        (QAnalogue.qExp ratFuncQ -
          PowerSeries.X * PowerSeries.derivative (QAnalogue.qExp ratFuncQ))⁻¹ := by
  have hc :
      PowerSeries.constantCoeff
          (QAnalogue.qExp ratFuncQ -
            PowerSeries.X * PowerSeries.derivative (QAnalogue.qExp ratFuncQ)) =
        ((1 : (RatFunc ℚ)ˣ) : RatFunc ℚ) := by
    simp
  rw [one_add_rescale_inv_pathLeadGenSeries_eq_qExp_div, PowerSeries.invOfUnit_eq' _ 1 hc]

/-- Case-1 disproof of the literal printed identity
$\sum_{k \ge 1} c_{P_k}^{\mathbf{1}}(q) (t / q)^k = \frac{\exp_q(t)}{\exp_q(t) - t \exp_q'(t)}$:
the constant term $[t^0]$ of the left-hand side is $0$, whereas that of the right-hand side is
$1$. -/
theorem not_rescale_inv_pathLeadGenSeries_eq_qExp_div :
    PowerSeries.rescale ratFuncQ⁻¹ pathLeadGenSeries ≠
      QAnalogue.qExp ratFuncQ *
        PowerSeries.invOfUnit
          (QAnalogue.qExp ratFuncQ -
            PowerSeries.X * PowerSeries.derivative (QAnalogue.qExp ratFuncQ)) 1 := by
  intro heq
  have hc := congrArg PowerSeries.constantCoeff heq
  have hlhs :
      PowerSeries.constantCoeff (PowerSeries.rescale ratFuncQ⁻¹ pathLeadGenSeries) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
      one_mul, coeff_pathLeadGenSeries, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  have hrhs :
      PowerSeries.constantCoeff
          (QAnalogue.qExp ratFuncQ *
            PowerSeries.invOfUnit
              (QAnalogue.qExp ratFuncQ -
                PowerSeries.X * PowerSeries.derivative (QAnalogue.qExp ratFuncQ)) 1) = 1 := by
    simp
  rw [hlhs, hrhs] at hc
  exact zero_ne_one hc

/-- Case-1 disproof of the literal printed identity in field-inverse form. -/
theorem not_rescale_inv_pathLeadGenSeries_eq_qExp_mul_inv :
    PowerSeries.rescale ratFuncQ⁻¹ pathLeadGenSeries ≠
      QAnalogue.qExp ratFuncQ *
        (QAnalogue.qExp ratFuncQ -
          PowerSeries.X * PowerSeries.derivative (QAnalogue.qExp ratFuncQ))⁻¹ := by
  have hc :
      PowerSeries.constantCoeff
          (QAnalogue.qExp ratFuncQ -
            PowerSeries.X * PowerSeries.derivative (QAnalogue.qExp ratFuncQ)) =
        ((1 : (RatFunc ℚ)ˣ) : RatFunc ℚ) := by
    simp
  rw [← PowerSeries.invOfUnit_eq' _ 1 hc]
  exact not_rescale_inv_pathLeadGenSeries_eq_qExp_div

/-- Case-1 disproof of the literal printed identity in cleared-denominator product form. -/
theorem not_qExp_sub_mul_rescale_inv_pathLeadGenSeries_eq_qExp :
    (QAnalogue.qExp ratFuncQ - PowerSeries.X * PowerSeries.derivative (QAnalogue.qExp ratFuncQ)) *
        PowerSeries.rescale ratFuncQ⁻¹ pathLeadGenSeries ≠
      QAnalogue.qExp ratFuncQ := by
  intro heq
  have hc := congrArg PowerSeries.constantCoeff heq
  have hlhs :
      PowerSeries.constantCoeff (PowerSeries.rescale ratFuncQ⁻¹ pathLeadGenSeries) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
      one_mul, coeff_pathLeadGenSeries, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  simp [hlhs] at hc

/-- Bridge between `leadCoeffPoly (SimpleGraph.pathGraph k)` and the rescaled generating series
$1 + \sum_{k \ge 1} c_{P_k}^{\mathbf{1}}(q) (t / q)^k$. -/
theorem qEgf_leadCoeffPoly_pathGraph_eq_one_add_rescale_inv_pathLeadGenSeries :
    QAnalogue.qEgf ratFuncQ
        (fun k ↦ algebraMap ℚ[X] (RatFunc ℚ)
          ((leadCoeffPoly (SimpleGraph.pathGraph k)).map (Nat.castRingHom ℚ))) =
      1 + PowerSeries.rescale ratFuncQ⁻¹ pathLeadGenSeries := by
  ext k
  rw [QAnalogue.coeff_qEgf, map_add, PowerSeries.coeff_rescale]
  have hrel := ratFuncQFactorial_mul_qChromaticLeadCoeff_one_eq (SimpleGraph.pathGraph k)
  simp only [Fintype.card_fin] at hrel
  have hfac_ne : ratFuncQFactorial k ≠ 0 := ratFuncQFactorial_ne_zero k
  have hring : Ring.inverse (QAnalogue.qFactorial ratFuncQ k) = (ratFuncQFactorial k)⁻¹ := by
    rw [← ratFuncQFactorial_def, Ring.inverse_eq_inv]
  cases k with
  | zero =>
    rw [pow_zero, ratFuncQFactorial_def, QAnalogue.qFactorial_zero, one_mul,
      qChromaticLeadCoeff_pathGraph_zero, one_mul] at hrel
    rw [← hrel, QAnalogue.qFactorial_zero, Ring.inverse_one, mul_one, PowerSeries.coeff_one,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h, coeff_pathLeadGenSeries,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_zero, add_zero]
  | succ m =>
    have hq_ne : ratFuncQ ^ (m + 1) ≠ 0 := pow_ne_zero _ ratFuncQ_ne_zero
    rw [hring]
    have hcoeff :
        algebraMap ℚ[X] (RatFunc ℚ)
            ((leadCoeffPoly (SimpleGraph.pathGraph (m + 1))).map (Nat.castRingHom ℚ)) *
          (ratFuncQFactorial (m + 1))⁻¹ =
          (ratFuncQ⁻¹) ^ (m + 1) *
            qChromaticLeadCoeff (SimpleGraph.pathGraph (m + 1)) (fun _ ↦ 1) := by
      have hrel' :
          algebraMap ℚ[X] (RatFunc ℚ)
              ((leadCoeffPoly (SimpleGraph.pathGraph (m + 1))).map (Nat.castRingHom ℚ)) =
            (ratFuncQ ^ (m + 1))⁻¹ *
              (ratFuncQFactorial (m + 1) *
                qChromaticLeadCoeff (SimpleGraph.pathGraph (m + 1)) (fun _ ↦ 1)) := by
        rw [hrel, ← mul_assoc, inv_mul_cancel₀ hq_ne, one_mul]
      rw [hrel', inv_pow]
      field_simp [hfac_ne, hq_ne]
    rw [hcoeff, PowerSeries.coeff_one,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m)), zero_add,
      coeff_pathLeadGenSeries, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m))]

/-- Closed-form $q$-exponential generating function for `leadCoeffPoly (SimpleGraph.pathGraph k)`:
$1 + \sum_{k \ge 1} \left(\sum_{(\rho, \sigma)} q^{\mathrm{maj}(\sigma)}\right)
\frac{t^k}{[k]_q!} = \frac{\exp_q(t)}{\exp_q(t) - t \exp_q'(t)}$. -/
theorem qEgf_leadCoeffPoly_pathGraph_eq_qExp_div :
    QAnalogue.qEgf ratFuncQ
        (fun k ↦ algebraMap ℚ[X] (RatFunc ℚ)
          ((leadCoeffPoly (SimpleGraph.pathGraph k)).map (Nat.castRingHom ℚ))) =
      QAnalogue.qExp ratFuncQ *
        PowerSeries.invOfUnit
          (QAnalogue.qExp ratFuncQ -
            PowerSeries.X * PowerSeries.derivative (QAnalogue.qExp ratFuncQ)) 1 :=
  qEgf_leadCoeffPoly_pathGraph_eq_one_add_rescale_inv_pathLeadGenSeries.trans
    one_add_rescale_inv_pathLeadGenSeries_eq_qExp_div

end PathQExpConnectionAndRepair

section ShareshianWachsPathEulerian

private lemma constantCoeff_rescale {R : Type*} [CommRing R] (c : R) (f : R⟦X⟧) :
    PowerSeries.constantCoeff (PowerSeries.rescale c f) = PowerSeries.constantCoeff f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
    one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- Field-inverse form of the Shareshian--Wachs $(q, t)$-Eulerian exponential generating
function over any field $K$ with $q^m \ne 1$ ($m \ge 1$) and $t \ne 1$:
$1 + \sum_{k \ge 1} A_k(q, t) \frac{x^k}{[k]_q!} =
\frac{(1 - t) \exp_q(x)}{\exp_q(t x) - t \exp_q(x)}$. -/
theorem qEgf_qEulerianPoly_eq_mul_inv {K : Type*} [Field K] (q t : K)
    (hq : ∀ m : ℕ, 1 ≤ m → q ^ m ≠ 1) (ht : t ≠ 1) :
    QAnalogue.qEgf q (Equiv.Perm.qEulerianPoly q t) =
      PowerSeries.C (1 - t) * QAnalogue.qExp q *
        (PowerSeries.rescale t (QAnalogue.qExp q) - PowerSeries.C t * QAnalogue.qExp q)⁻¹ := by
  have hc :
      PowerSeries.constantCoeff
          (PowerSeries.rescale t (QAnalogue.qExp q) - PowerSeries.C t * QAnalogue.qExp q) ≠
        0 := by
    rw [map_sub, map_mul, PowerSeries.constantCoeff_C, constantCoeff_rescale,
      QAnalogue.constantCoeff_qExp, mul_one]
    exact sub_ne_zero.mpr ht.symm
  rw [PowerSeries.eq_mul_inv_iff_mul_eq hc, mul_comm]
  exact Equiv.Perm.qEgf_qEulerianPoly_mul_eq q t (one_sub_qInt_ne_zero hq)

/-- Unit-inverse (`PowerSeries.invOfUnit`) form of the Shareshian--Wachs $(q, t)$-Eulerian
exponential generating function using the normalized denominator
$(1 - t)^{-1} \bullet (\exp_q(t x) - t \exp_q(x))$. -/
theorem qEgf_qEulerianPoly_eq_mul_invOfUnit {K : Type*} [Field K] (q t : K)
    (hq : ∀ m : ℕ, 1 ≤ m → q ^ m ≠ 1) (ht : t ≠ 1) :
    QAnalogue.qEgf q (Equiv.Perm.qEulerianPoly q t) =
      QAnalogue.qExp q *
        PowerSeries.invOfUnit
          ((1 - t)⁻¹ •
            (PowerSeries.rescale t (QAnalogue.qExp q) - PowerSeries.C t * QAnalogue.qExp q))
          1 := by
  have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht.symm
  let D : PowerSeries K :=
    (1 - t)⁻¹ • (PowerSeries.rescale t (QAnalogue.qExp q) - PowerSeries.C t * QAnalogue.qExp q)
  have hc : PowerSeries.constantCoeff D = ((1 : Kˣ) : K) := by
    dsimp only [D]
    rw [PowerSeries.smul_eq_C_mul, map_mul, PowerSeries.constantCoeff_C, map_sub, map_mul,
      PowerSeries.constantCoeff_C, constantCoeff_rescale, QAnalogue.constantCoeff_qExp, mul_one,
      inv_mul_cancel₀ h1t, Units.val_one]
  have hmul : D * QAnalogue.qEgf q (Equiv.Perm.qEulerianPoly q t) = QAnalogue.qExp q := by
    dsimp only [D]
    rw [PowerSeries.smul_eq_C_mul, mul_assoc,
      Equiv.Perm.qEgf_qEulerianPoly_mul_eq q t (one_sub_qInt_ne_zero hq), ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ h1t, map_one, one_mul]
  have hinv := congrArg (PowerSeries.invOfUnit D 1 * ·) hmul
  rw [← mul_assoc, PowerSeries.invOfUnit_mul D 1 hc, one_mul] at hinv
  exact hinv.trans (mul_comm _ _)

/-- Rational-function specialization of the Shareshian--Wachs $(q, t)$-Eulerian $q$-EGF over
$\mathbb{Q}(q)$ for $t \ne 1$. -/
theorem qEgf_qEulerianPoly_ratFuncQ_eq_mul_inv (t : RatFunc ℚ) (ht : t ≠ 1) :
    QAnalogue.qEgf ratFuncQ (Equiv.Perm.qEulerianPoly ratFuncQ t) =
      PowerSeries.C (1 - t) * QAnalogue.qExp ratFuncQ *
        (PowerSeries.rescale t (QAnalogue.qExp ratFuncQ) -
          PowerSeries.C t * QAnalogue.qExp ratFuncQ)⁻¹ :=
  qEgf_qEulerianPoly_eq_mul_inv ratFuncQ t (fun _ hm ↦ ratFuncQ_pow_ne_one hm) ht

/-- Negated-denominator rational-inverse form of the $t = 1$ Shareshian--Wachs $q$-EGF over any
field $K$ with $q^m \ne 1$ ($m \ge 1$):
$1 + \sum_{k \ge 1} A_k(q, 1) \frac{x^k}{[k]_q!} =
\frac{-\exp_q(x)}{x \exp_q'(x) - \exp_q(x)}$. -/
theorem qEgf_qEulerianPoly_one_eq_neg_mul_inv {K : Type*} [Field K] (q : K)
    (hq : ∀ m : ℕ, 1 ≤ m → q ^ m ≠ 1) :
    QAnalogue.qEgf q (Equiv.Perm.qEulerianPoly q 1) =
      (-QAnalogue.qExp q) *
        (PowerSeries.X * PowerSeries.derivative (QAnalogue.qExp q) - QAnalogue.qExp q)⁻¹ := by
  have hc :
      PowerSeries.constantCoeff
          (PowerSeries.X * PowerSeries.derivative (QAnalogue.qExp q) - QAnalogue.qExp q) ≠
        0 := by
    simp
  rw [PowerSeries.eq_mul_inv_iff_mul_eq hc]
  have hmul := Equiv.Perm.qEgf_qEulerianPoly_one_mul_eq q (one_sub_qInt_ne_zero hq)
  linear_combination -hmul

/-- Rational-inverse form of the $t = 1$ Shareshian--Wachs $q$-EGF over any field $K$ with
$q^m \ne 1$ ($m \ge 1$):
$1 + \sum_{k \ge 1} A_k(q, 1) \frac{x^k}{[k]_q!} =
\frac{\exp_q(x)}{\exp_q(x) - x \exp_q'(x)}$. -/
theorem qEgf_qEulerianPoly_one_eq_mul_inv {K : Type*} [Field K] (q : K)
    (hq : ∀ m : ℕ, 1 ≤ m → q ^ m ≠ 1) :
    QAnalogue.qEgf q (Equiv.Perm.qEulerianPoly q 1) =
      QAnalogue.qExp q *
        (QAnalogue.qExp q - PowerSeries.X * PowerSeries.derivative (QAnalogue.qExp q))⁻¹ := by
  have hc :
      PowerSeries.constantCoeff
          (QAnalogue.qExp q - PowerSeries.X * PowerSeries.derivative (QAnalogue.qExp q)) ≠
        0 := by
    simp
  rw [PowerSeries.eq_mul_inv_iff_mul_eq hc, mul_comm]
  exact Equiv.Perm.qEgf_qEulerianPoly_one_mul_eq q (one_sub_qInt_ne_zero hq)

/-- Logarithmic-derivative rational-inverse form of the $t = 1$ Shareshian--Wachs $q$-EGF over
any field $K$ with $q^m \ne 1$ ($m \ge 1$):
$1 + \sum_{k \ge 1} A_k(q, 1) \frac{x^k}{[k]_q!} =
\frac{1}{1 - x \frac{\exp_q'(x)}{\exp_q(x)}}$. -/
theorem qEgf_qEulerianPoly_one_eq_inv_one_sub {K : Type*} [Field K] (q : K)
    (hq : ∀ m : ℕ, 1 ≤ m → q ^ m ≠ 1) :
    QAnalogue.qEgf q (Equiv.Perm.qEulerianPoly q 1) =
      (1 - PowerSeries.X * PowerSeries.derivative (QAnalogue.qExp q) * (QAnalogue.qExp q)⁻¹)⁻¹ := by
  have h1 : PowerSeries.constantCoeff (QAnalogue.qExp q) = ((1 : Kˣ) : K) := by simp
  have h2 :
      PowerSeries.constantCoeff
          (1 - PowerSeries.X * PowerSeries.derivative (QAnalogue.qExp q) *
            (QAnalogue.qExp q)⁻¹) =
        ((1 : Kˣ) : K) := by
    simp
  rw [Equiv.Perm.qEgf_qEulerianPoly_one_eq_invOfUnit q (one_sub_qInt_ne_zero hq),
    PowerSeries.invOfUnit_eq' _ 1 h1, PowerSeries.invOfUnit_eq' _ 1 h2]

/-- Rational-function specialization of `qEgf_qEulerianPoly_one_eq_neg_mul_inv` over
$\mathbb{Q}(q)$. -/
theorem qEgf_qEulerianPoly_one_ratFuncQ_eq_neg_mul_inv :
    QAnalogue.qEgf ratFuncQ (Equiv.Perm.qEulerianPoly ratFuncQ 1) =
      (-QAnalogue.qExp ratFuncQ) *
        (PowerSeries.X * PowerSeries.derivative (QAnalogue.qExp ratFuncQ) -
          QAnalogue.qExp ratFuncQ)⁻¹ :=
  qEgf_qEulerianPoly_one_eq_neg_mul_inv ratFuncQ fun _ hm ↦ ratFuncQ_pow_ne_one hm

/-- Rational-function specialization of `qEgf_qEulerianPoly_one_eq_mul_inv` over
$\mathbb{Q}(q)$. -/
theorem qEgf_qEulerianPoly_one_ratFuncQ_eq_mul_inv :
    QAnalogue.qEgf ratFuncQ (Equiv.Perm.qEulerianPoly ratFuncQ 1) =
      QAnalogue.qExp ratFuncQ *
        (QAnalogue.qExp ratFuncQ -
          PowerSeries.X * PowerSeries.derivative (QAnalogue.qExp ratFuncQ))⁻¹ :=
  qEgf_qEulerianPoly_one_eq_mul_inv ratFuncQ fun _ hm ↦ ratFuncQ_pow_ne_one hm

/-- Rational-function specialization of `qEgf_qEulerianPoly_one_eq_inv_one_sub` over
$\mathbb{Q}(q)$. -/
theorem qEgf_qEulerianPoly_one_ratFuncQ_eq_inv_one_sub :
    QAnalogue.qEgf ratFuncQ (Equiv.Perm.qEulerianPoly ratFuncQ 1) =
      (1 -
        PowerSeries.X * PowerSeries.derivative (QAnalogue.qExp ratFuncQ) *
          (QAnalogue.qExp ratFuncQ)⁻¹)⁻¹ :=
  qEgf_qEulerianPoly_one_eq_inv_one_sub ratFuncQ fun _ hm ↦ ratFuncQ_pow_ne_one hm

/-- Polynomial equality $\sum_{(\rho, \sigma)} q^{\mathrm{maj}(\sigma)} = A_k(q, 1)$ in
$\mathbb{N}[q]$ for every path graph $P_k$, obtained by equating the $q$-EGF of `leadCoeffPoly
(SimpleGraph.pathGraph k)` with the $t = 1$ Shareshian--Wachs $q$-EGF over $\mathbb{Q}(q)$. -/
theorem leadCoeffPoly_pathGraph_eq_qEulerianPoly (k : ℕ) :
    leadCoeffPoly (SimpleGraph.pathGraph k) = Equiv.Perm.qEulerianPoly Polynomial.X 1 k := by
  have hq : ∀ m : ℕ, 1 ≤ m → IsUnit (QAnalogue.qInt ratFuncQ m) := by
    refine QAnalogue.forall_isUnit_qInt_of_ne_zero fun m hm h0 ↦ ?_
    have hmul := QAnalogue.one_sub_mul_qInt ratFuncQ m
    rw [h0, mul_zero] at hmul
    exact ratFuncQ_pow_ne_one hm (sub_eq_zero.mp hmul.symm).symm
  have hc :
      PowerSeries.constantCoeff
          (QAnalogue.qExp ratFuncQ -
            PowerSeries.X * PowerSeries.derivative (QAnalogue.qExp ratFuncQ)) ≠
        0 := by
    simp
  have hcc :
      PowerSeries.constantCoeff
          (QAnalogue.qExp ratFuncQ -
            PowerSeries.X * PowerSeries.derivative (QAnalogue.qExp ratFuncQ)) =
        ((1 : (RatFunc ℚ)ˣ) : RatFunc ℚ) := by
    simp
  have hsw :
      QAnalogue.qEgf ratFuncQ (Equiv.Perm.qEulerianPoly ratFuncQ 1) =
        QAnalogue.qExp ratFuncQ *
          (QAnalogue.qExp ratFuncQ -
            PowerSeries.X * PowerSeries.derivative (QAnalogue.qExp ratFuncQ))⁻¹ := by
    rw [PowerSeries.eq_mul_inv_iff_mul_eq hc, mul_comm]
    exact Equiv.Perm.qEgf_qEulerianPoly_one_mul_eq ratFuncQ hq
  have hpath :
      QAnalogue.qEgf ratFuncQ
          (fun n ↦ algebraMap ℚ[X] (RatFunc ℚ)
            ((leadCoeffPoly (SimpleGraph.pathGraph n)).map (Nat.castRingHom ℚ))) =
        QAnalogue.qExp ratFuncQ *
          (QAnalogue.qExp ratFuncQ -
            PowerSeries.X * PowerSeries.derivative (QAnalogue.qExp ratFuncQ))⁻¹ := by
    rw [qEgf_leadCoeffPoly_pathGraph_eq_qExp_div, PowerSeries.invOfUnit_eq' _ 1 hcc]
  have hseq := QAnalogue.qEgf_injective hq (hpath.trans hsw.symm)
  have hk := congrFun hseq k
  have hrhs :
      Equiv.Perm.qEulerianPoly ratFuncQ 1 k =
        algebraMap ℚ[X] (RatFunc ℚ)
          ((Equiv.Perm.qEulerianPoly (Polynomial.X : ℕ[X]) 1 k).map (Nat.castRingHom ℚ)) := by
    have hqpoly :
        (Equiv.Perm.qEulerianPoly (Polynomial.X : ℕ[X]) 1 k).map (Nat.castRingHom ℚ) =
          Equiv.Perm.qEulerianPoly (Polynomial.X : ℚ[X]) 1 k := by
      change Polynomial.mapRingHom (Nat.castRingHom ℚ)
          (Equiv.Perm.qEulerianPoly (Polynomial.X : ℕ[X]) 1 k) =
        Equiv.Perm.qEulerianPoly (Polynomial.X : ℚ[X]) 1 k
      rw [Equiv.Perm.map_qEulerianPoly, map_one]
      congr 1
      exact Polynomial.map_X (Nat.castRingHom ℚ)
    rw [hqpoly, Equiv.Perm.map_qEulerianPoly (algebraMap ℚ[X] (RatFunc ℚ)) Polynomial.X 1 k]
    simp [ratFuncQ_def]
  exact Polynomial.map_injective (Nat.castRingHom ℚ) Nat.cast_injective
    (RatFunc.algebraMap_injective ℚ (hk.trans hrhs))

/-- Shareshian--Wachs major-index identity for the path graph $P_k$ over any commutative
semiring $R$:
$\sum_{(\rho, \sigma)} q^{\mathrm{maj}(\sigma)} =
\sum_{\sigma \in S_k} q^{\mathrm{maj}(\sigma) - \mathrm{exc}(\sigma)}$,
summed over all acyclic orientations $\rho$ of $P_k$ and linear extensions $\sigma$ of the
induced poset equipped with its canonical natural labeling. -/
theorem sum_pathGraph_majorIndex_eq_sum_sub_excedance {R : Type*} [CommSemiring R] (q : R)
    (k : ℕ) :
    (∑ ρ : (SimpleGraph.pathGraph k).AcyclicOrientation,
        ∑ σ ∈ Order.jordanHolderSet ρ.InducedPoset (Order.naturalLabeling ρ.InducedPoset),
          q ^ σ.majorIndex) =
      ∑ σ : Equiv.Perm (Fin k), q ^ (σ.majorIndex - σ.excedanceCount) := by
  have hev := congrArg (Polynomial.eval₂ (Nat.castRingHom R) q)
    (leadCoeffPoly_pathGraph_eq_qEulerianPoly k)
  change (Polynomial.eval₂RingHom (Nat.castRingHom R) q)
      (leadCoeffPoly (SimpleGraph.pathGraph k)) =
    (Polynomial.eval₂RingHom (Nat.castRingHom R) q)
      (Equiv.Perm.qEulerianPoly Polynomial.X 1 k) at hev
  rw [leadCoeffPoly_def, Equiv.Perm.map_qEulerianPoly] at hev
  simpa [Equiv.Perm.qEulerianPoly_def] using hev

private lemma sum_jordanHolderSet_eq_of_card_eq {P : Type*} [PartialOrder P] {m n : ℕ}
    (h : m = n) (ω : P ≃ Fin m) {R : Type*} [CommSemiring R] (q : R) :
    (∑ σ ∈ Order.jordanHolderSet P (ω.trans (finCongr h)), q ^ σ.majorIndex) =
      ∑ σ ∈ Order.jordanHolderSet P ω, q ^ σ.majorIndex := by
  subst h
  have hω : ω.trans (finCongr rfl) = ω := by
    ext x
    simp [finCongr]
  rw [hω]

/-- Arbitrary-natural-labeling form of the Shareshian--Wachs major-index identity for $P_k$:
for any choice of natural labelings $\omega(\rho) : \rho.\mathrm{InducedPoset} \simeq
\mathrm{Fin}\, k$,
$\sum_{(\rho, \sigma)} q^{\mathrm{maj}(\sigma)} =
\sum_{\sigma \in S_k} q^{\mathrm{maj}(\sigma) - \mathrm{exc}(\sigma)}$. -/
theorem sum_pathGraph_majorIndex_eq_sum_sub_excedance_of_isNaturalLabeling
    {R : Type*} [CommSemiring R] (q : R) (k : ℕ)
    (ω : ∀ ρ : (SimpleGraph.pathGraph k).AcyclicOrientation, ρ.InducedPoset ≃ Fin k)
    (hω : ∀ ρ : (SimpleGraph.pathGraph k).AcyclicOrientation, Order.IsNaturalLabeling (ω ρ)) :
    (∑ ρ : (SimpleGraph.pathGraph k).AcyclicOrientation,
        ∑ σ ∈ Order.jordanHolderSet ρ.InducedPoset (ω ρ), q ^ σ.majorIndex) =
      ∑ σ : Equiv.Perm (Fin k), q ^ (σ.majorIndex - σ.excedanceCount) := by
  let fc : Fin k ≃ Fin (Fintype.card (Fin k)) := finCongr (Fintype.card_fin k).symm
  let ω' : ∀ ρ : (SimpleGraph.pathGraph k).AcyclicOrientation,
      ρ.InducedPoset ≃ Fin (Fintype.card (Fin k)) := fun ρ ↦ (ω ρ).trans fc
  have hω' : ∀ ρ : (SimpleGraph.pathGraph k).AcyclicOrientation,
      Order.IsNaturalLabeling (ω' ρ) := fun ρ _ _ hxy ↦ by
    change Fin.cast (Fintype.card_fin k).symm (ω ρ _) <
      Fin.cast (Fintype.card_fin k).symm (ω ρ _)
    rw [Fin.lt_def, Fin.val_cast, Fin.val_cast]
    exact hω ρ hxy
  have hlead := leadCoeffPoly_eq_sum_of_isNaturalLabeling (SimpleGraph.pathGraph k) ω' hω'
  have hcongr :
      (∑ ρ : (SimpleGraph.pathGraph k).AcyclicOrientation,
          ∑ σ ∈ Order.jordanHolderSet ρ.InducedPoset (ω' ρ), (Polynomial.X : ℕ[X]) ^ σ.majorIndex) =
        ∑ ρ : (SimpleGraph.pathGraph k).AcyclicOrientation,
          ∑ σ ∈ Order.jordanHolderSet ρ.InducedPoset (ω ρ), (Polynomial.X : ℕ[X]) ^ σ.majorIndex :=
    Finset.sum_congr rfl fun ρ _ ↦
      sum_jordanHolderSet_eq_of_card_eq (Fintype.card_fin k).symm (ω ρ) (Polynomial.X : ℕ[X])
  have hpoly :
      (∑ ρ : (SimpleGraph.pathGraph k).AcyclicOrientation,
          ∑ σ ∈ Order.jordanHolderSet ρ.InducedPoset (ω ρ), (Polynomial.X : ℕ[X]) ^ σ.majorIndex) =
        Equiv.Perm.qEulerianPoly Polynomial.X 1 k :=
    hcongr.symm.trans (hlead.symm.trans (leadCoeffPoly_pathGraph_eq_qEulerianPoly k))
  have hev := congrArg (Polynomial.eval₂ (Nat.castRingHom R) q) hpoly
  change (Polynomial.eval₂RingHom (Nat.castRingHom R) q) _ =
    (Polynomial.eval₂RingHom (Nat.castRingHom R) q)
      (Equiv.Perm.qEulerianPoly Polynomial.X 1 k) at hev
  rw [Equiv.Perm.map_qEulerianPoly] at hev
  simpa [Equiv.Perm.qEulerianPoly_def] using hev

end ShareshianWachsPathEulerian

end Papers.arxiv_2403_19573
