module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaogan Mensah, "Sobolev spaces of
   vector-valued functions on compact groups", arXiv:2406.10191v3 (2024-06-14),
   https://arxiv.org/abs/2406.10191v3. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Group.Circle
public import Papers.arxiv_2406_10191.SobolevEmbeddings

import PaperLib.RepresentationTheory.Compact.BochnerGodement.Pontryagin
import PaperLib.Topology.Circle.MapDegree
import Mathlib.Analysis.PSeries
import TauCeti.RepresentationTheory.Compact.DegreeSum
import TauCeti.RepresentationTheory.Compact.Finite

/-!
# Banach-Space Counterexamples to Theorems 3.1, 3.3, and 3.9 of `arXiv:2406.10191v3`

In `arXiv:2406.10191v3` (2024-06-14, Section 3), Theorems 3.1, 3.3, and
3.9 are stated for an arbitrary complex Banach space $E$, relying on Plancherel's identity
$L^2(G, E) \simeq \mathscr{S}_2(\widehat{G}, E)$ and the constant-$1$ inverse Hausdorff–Young
inequality $\|f\|_{L^{\alpha'}} \le \|\widehat{f}\|_{\mathscr{S}_\alpha}$ ($1 < \alpha < 2$),
both of which hold when $E$ is a complex Hilbert space (or under Hilbert/Fourier-type hypotheses)
but fail for general complex Banach spaces $E$.

This module constructs compiling counterexamples on genuine compact Hausdorff groups and complex
Banach spaces:

1. **Finite-dimensional counterexamples ($G = O(1) \cong \mathbb{Z}/2\mathbb{Z}$,
   $E = \ell^\infty_2(\mathbb{C})$)**:
   * `not_norm_toLp_le_sobolev_finiteDim`: for every $s \in \mathbb{R}$, there exists
     $f \in H_0^s(O(1), \ell^\infty_2(\mathbb{C}))$ with $\|f\|_{H_0^s} < \|f\|_{L^2}$
     ($1/\sqrt{2} < 1$).
   * `not_subcritical_lp_le_sobolev_finiteDim`: for $G = O(1)$, $E = \ell^\infty_2(\mathbb{C})$,
     $\gamma \equiv 0$, $s = 1$, $t = 3$, $\alpha' = 2t/(t-s) = 3$, there exists
     $f \in H_0^1$ with
     $(\sum_\sigma d_\sigma^3 / (1 + \gamma(\sigma)^2)^t)^{s/(2t)} \|f\|_{H_0^1} < \|f\|_{L^3}$
     ($2^{-1/3} < 1$).
2. **Infinite-dimensional counterexamples ($G = \mathrm{Circle}$,
   $E = \ell^1(\mathbb{N}, \mathbb{C})$)**:
   * `not_bounded_sobolev_to_L2_circle_l1`: with $\gamma \equiv 0$ and any $s \in \mathbb{R}$, no
     constant $C \in \mathbb{R}$ satisfies $\|f\|_{L^2} \le C \|f\|_{H_0^s}$ for all
     $f \in H_0^s(\mathrm{Circle}, \ell^1)$.
   * `not_bounded_sobolev_to_subcritical_Lp_circle_l1`: with $\gamma(\sigma) = |n_\sigma|$ on
     $\widehat{\mathrm{Circle}} \cong \mathbb{Z}$, $s = 1/4$, $t = 2$, $\alpha' = 16/7$, the
     supercritical sum $\sum_\sigma d_\sigma^3 / (1 + \gamma(\sigma)^2)^2 < \infty$ holds,
     yet no constant $C \in \mathbb{R}$ satisfies $\|f\|_{L^{\alpha'}} \le C \|f\|_{H_\gamma^s}$.
   * `not_completeSpace_sobolevSpace_circle_l1`: with $\gamma \equiv 0$ and any $s \in \mathbb{R}$,
     $H_0^s(\mathrm{Circle}, \ell^1(\mathbb{N}, \mathbb{C}))$ is not complete
     (`¬ CompleteSpace`).

## Main declarations

* `Papers.arxiv_2406_10191.O1Group`, `Papers.arxiv_2406_10191.lInftyTwo`,
  `Papers.arxiv_2406_10191.l1Seq`, `Papers.arxiv_2406_10191.circleWeight`
* `Papers.arxiv_2406_10191.not_norm_toLp_le_sobolev_finiteDim`
* `Papers.arxiv_2406_10191.not_subcritical_lp_le_sobolev_finiteDim`
* `Papers.arxiv_2406_10191.not_bounded_sobolev_to_L2_circle_l1`
* `Papers.arxiv_2406_10191.not_bounded_sobolev_to_subcritical_Lp_circle_l1`
* `Papers.arxiv_2406_10191.not_completeSpace_sobolevSpace_circle_l1`

## Source correspondence

* Section 3 of `arXiv:2406.10191v3`:
  * Theorem 3.1 (`main.tex:158-163`): `not_completeSpace_sobolevSpace_circle_l1`.
  * Theorem 3.3 (`main.tex:171-182`): `not_norm_toLp_le_sobolev_finiteDim`,
    `not_bounded_sobolev_to_L2_circle_l1`.
  * Theorem 3.9 (`main.tex:260-299`): `not_subcritical_lp_le_sobolev_finiteDim`,
    `not_bounded_sobolev_to_subcritical_Lp_circle_l1`.

## Formalization Notes

* Documents and proves the compiling counterexamples for the three Banach-space discrepancies in
  Section 3 of `arXiv:2406.10191v3` recorded in `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory Topology
open scoped ENNReal InnerProductSpace BigOperators

namespace Papers.arxiv_2406_10191

/-! ### Finite-dimensional counterexamples on $G = O(1)$, $E = \ell^\infty_2(\mathbb{C})$ -/

section FiniteDimCounterexample

/-- Real orthogonal group $O(1)$ of $1 \times 1$ orthogonal matrices, a compact group of order $2$.
-/
abbrev O1Group : Type := Matrix.orthogonalGroup (Fin 1) ℝ

/-- Two-dimensional complex sequence space $\ell^\infty_2(\mathbb{C})$. -/
abbrev lInftyTwo : Type := PiLp ⊤ (fun _ : Fin 2 ↦ ℂ)

private def o1NegOne : O1Group :=
  ⟨-1, (Matrix.mem_orthogonalGroup_iff (n := Fin 1) (R := ℝ)).mpr (by simp)⟩

private lemma o1_eq_one_or_negOne (g : O1Group) : g = 1 ∨ g = o1NegOne := by
  have hg : (g : Matrix (Fin 1) (Fin 1) ℝ) * Matrix.transpose (g : Matrix (Fin 1) (Fin 1) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff (n := Fin 1) (R := ℝ)).mp g.prop
  have hsq : (g : Matrix (Fin 1) (Fin 1) ℝ) 0 0 ^ 2 = 1 := by
    have h00 := congrFun (congrFun hg 0) 0
    simpa [Matrix.mul_apply, sq] using h00
  rcases sq_eq_one_iff.mp hsq with hpos | hneg
  · left
    ext i j
    fin_cases i; fin_cases j
    simpa using hpos
  · right
    ext i j
    fin_cases i; fin_cases j
    simpa [o1NegOne] using hneg

private lemma o1_one_ne_negOne : (1 : O1Group) ≠ o1NegOne := by
  intro h
  have h00 : ((1 : O1Group) : Matrix (Fin 1) (Fin 1) ℝ) 0 0 =
      ((o1NegOne : O1Group) : Matrix (Fin 1) (Fin 1) ℝ) 0 0 :=
    congrFun (congrFun (congrArg Subtype.val h) 0) 0
  change (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = (-1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 at h00
  norm_num at h00

private lemma o1_natCard_eq_two : Nat.card O1Group = 2 := by
  classical
  let e : O1Group ≃ Bool :=
    { toFun := fun g ↦ decide (g = 1)
      invFun := fun b ↦ if b then 1 else o1NegOne
      left_inv := fun g ↦ by
        rcases o1_eq_one_or_negOne g with rfl | rfl
        · simp
        · simp [o1_one_ne_negOne.symm]
      right_inv := fun b ↦ by
        cases b
        · simp [o1_one_ne_negOne.symm]
        · simp }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

private lemma o1_finite : Finite O1Group :=
  Nat.finite_of_card_ne_zero (by rw [o1_natCard_eq_two]; decide)

private lemma o1_repDim_eq_one (σ : UnitaryDual O1Group) : repDim σ = 1 := by
  classical
  let _ : Finite O1Group := o1_finite
  let _ : DiscreteTopology O1Group := Finite.instDiscreteTopology
  have hfin : Finite (UnitaryDual O1Group) := TauCeti.finite_irrepClass ℂ O1Group
  let _ : Fintype (UnitaryDual O1Group) := Fintype.ofFinite _
  have hsum : ∑ τ : UnitaryDual O1Group, repDim τ ^ 2 = 2 := by
    simp_rw [repDim_def]
    simpa only [o1_natCard_eq_two] using
      (TauCeti.sum_sq_dim_irrepClass_eq_natCard ℂ O1Group)
  have hle_two : repDim σ ^ 2 ≤ 2 :=
    (Finset.single_le_sum (fun τ _ ↦ sq_nonneg (repDim τ)) (Finset.mem_univ σ)).trans_eq hsum
  have hpos : 0 < repDim σ := repDim_pos σ
  nlinarith

private lemma o1_card_unitaryDual_eq_two :
    Nat.card (UnitaryDual O1Group) = 2 := by
  classical
  let _ : Finite O1Group := o1_finite
  let _ : DiscreteTopology O1Group := Finite.instDiscreteTopology
  have hfin : Finite (UnitaryDual O1Group) := TauCeti.finite_irrepClass ℂ O1Group
  let _ : Fintype (UnitaryDual O1Group) := Fintype.ofFinite _
  have hsum : ∑ τ : UnitaryDual O1Group, repDim τ ^ 2 = 2 := by
    simp_rw [repDim_def]
    simpa only [o1_natCard_eq_two] using
      (TauCeti.sum_sq_dim_irrepClass_eq_natCard ℂ O1Group)
  have hsum1 : ∑ _τ : UnitaryDual O1Group, (1 : ℕ) = 2 := by
    simpa [o1_repDim_eq_one] using hsum
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hsum1
  rw [Nat.card_eq_fintype_card, hsum1]

private noncomputable def o1CounterFn : C(O1Group, lInftyTwo) where
  toFun g := by
    classical
    exact if g = 1 then WithLp.toLp ⊤ ![1, 0] else WithLp.toLp ⊤ ![0, 1]
  continuous_toFun := by
    let _ : Finite O1Group := o1_finite
    exact continuous_of_discreteTopology

private lemma norm_o1CounterFn_apply (g : O1Group) : ‖o1CounterFn g‖ = 1 := by
  classical
  by_cases hg : g = 1
  · simp only [o1CounterFn, ContinuousMap.coe_mk, hg, ↓reduceIte, PiLp.norm_eq_ciSup]
    refine le_antisymm (ciSup_le fun i ↦ by fin_cases i <;> simp) ?_
    simpa using le_ciSup (f := fun i : Fin 2 ↦ ‖(WithLp.toLp ⊤ ![1, 0] : lInftyTwo) i‖)
      (Finite.bddAbove_range _) 0
  · simp only [o1CounterFn, ContinuousMap.coe_mk, hg, ↓reduceIte, PiLp.norm_eq_ciSup]
    refine le_antisymm (ciSup_le fun i ↦ by fin_cases i <;> simp) ?_
    simpa using le_ciSup (f := fun i : Fin 2 ↦ ‖(WithLp.toLp ⊤ ![0, 1] : lInftyTwo) i‖)
      (Finite.bddAbove_range _) 1

private lemma memLp_o1CounterFn (p : ℝ≥0∞) :
    MeasureTheory.MemLp o1CounterFn p (TauCeti.haarProb O1Group) :=
  MeasureTheory.MemLp.of_bound
    (TauCeti.integrable_continuousMap O1Group o1CounterFn).aestronglyMeasurable 1
    (Eventually.of_forall fun g ↦ (norm_o1CounterFn_apply g).le)

private lemma eLpNorm_o1CounterFn {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpTop : p ≠ ⊤) :
    MeasureTheory.eLpNorm (o1CounterFn : O1Group → lInftyTwo) p (TauCeti.haarProb O1Group) = 1 := by
  have hnorm : ∀ g : O1Group, ‖o1CounterFn g‖ₑ = 1 := fun g ↦ by
    rw [← eNorm_norm, norm_o1CounterFn_apply, eNorm_one]
  rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpTop
    (TauCeti.integrable_continuousMap O1Group o1CounterFn).aestronglyMeasurable]
  simp only [hnorm, ENNReal.one_rpow, MeasureTheory.lintegral_const, measure_univ, mul_one]

private lemma norm_fourierTransformFun_o1CounterFn (σ : UnitaryDual O1Group)
    (i j : Fin (repDim σ)) :
    ‖fourierTransformFun (o1CounterFn : O1Group → lInftyTwo) σ (repBasis σ j) (repBasis σ i)‖ =
      1 / 2 := by
  classical
  let _ : Finite O1Group := o1_finite
  let _ : DiscreteTopology O1Group := Finite.instDiscreteTopology
  let _ : Fintype O1Group := Fintype.ofFinite O1Group
  let _ : DecidableEq O1Group := Classical.decEq O1Group
  rw [fourierTransformFun_apply, TauCeti.integral_haarProb, o1_natCard_eq_two]
  have huniv : (Finset.univ : Finset O1Group) = {1, o1NegOne} := by
    ext g
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact o1_eq_one_or_negOne g
  have hsum :
      ∑ g : O1Group, ⟪((repModel σ).rep g).adjoint (repBasis σ j), repBasis σ i⟫_ℂ •
          o1CounterFn g =
        ⟪((repModel σ).rep 1).adjoint (repBasis σ j), repBasis σ i⟫_ℂ •
          WithLp.toLp ⊤ ![1, 0] +
        ⟪((repModel σ).rep o1NegOne).adjoint (repBasis σ j), repBasis σ i⟫_ℂ •
          WithLp.toLp ⊤ ![0, 1] := by
    rw [huniv, Finset.sum_pair o1_one_ne_negOne]
    simp [o1CounterFn, o1_one_ne_negOne.symm]
  have hij : i = j := by
    have h1 : repDim σ = 1 := o1_repDim_eq_one σ
    omega
  subst hij
  have hcoeff1 : ⟪((repModel σ).rep 1).adjoint (repBasis σ i), repBasis σ i⟫_ℂ = 1 := by
    rw [map_one (repModel σ).rep, ContinuousLinearMap.adjoint_inner_left, one_apply_eq_self,
      orthonormal_iff_ite.mp (repBasis σ).orthonormal i i, ite_eq_left rfl]
  have hcoeff_neg1_norm :
      ‖⟪((repModel σ).rep o1NegOne).adjoint (repBasis σ i), repBasis σ i⟫_ℂ‖ ≤ 1 := by
    have hadj : ⟪((repModel σ).rep o1NegOne).adjoint (repBasis σ i), repBasis σ i⟫_ℂ =
        ⟪repBasis σ i, (repModel σ).rep o1NegOne (repBasis σ i)⟫_ℂ :=
      ContinuousLinearMap.adjoint_inner_left _ _ _
    rw [hadj, ← Complex.norm_conj, inner_conj_symm]
    have h := (repModel σ).isUnitary.norm_inner_map_le o1NegOne (repBasis σ i) (repBasis σ i)
    simpa [(repBasis σ).norm_eq_one i] using h
  rw [hsum, hcoeff1, one_smul, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos two_pos,
    PiLp.norm_eq_ciSup]
  let c₁ := ⟪((repModel σ).rep o1NegOne).adjoint (repBasis σ i), repBasis σ i⟫_ℂ
  let v : lInftyTwo := WithLp.toLp ⊤ ![1, 0] + c₁ • WithLp.toLp ⊤ ![0, 1]
  have hcoord0 : ‖v 0‖ = 1 := by simp [v]
  have hcoord1 : ‖v 1‖ ≤ 1 := by
    change ‖((WithLp.toLp ⊤ ![1, 0] + c₁ • WithLp.toLp ⊤ ![0, 1] : lInftyTwo) 1)‖ ≤ 1
    simpa [smul_eq_mul, c₁] using hcoeff_neg1_norm
  have hsup : (⨆ k : Fin 2, ‖v k‖) = 1 := by
    refine le_antisymm (ciSup_le fun k ↦ ?_) ?_
    · fin_cases k
      · exact hcoord0.le
      · exact hcoord1
    · exact hcoord0.symm.le.trans (le_ciSup (f := fun k : Fin 2 ↦ ‖v k‖)
        (Finite.bddAbove_range _) 0)
  calc ((2 : ℝ)⁻¹ * ⨆ k : Fin 2, ‖v k‖) = (2 : ℝ)⁻¹ * 1 := by rw [hsup]
    _ = 1 / 2 := by norm_num

private noncomputable def o1SobolevCounter (s : ℝ) :
    SobolevSpace O1Group lInftyTwo (fun _ ↦ 0) s :=
  ⟨(memLp_o1CounterFn 2).toLp o1CounterFn, by
    let _ : Finite O1Group := o1_finite
    let _ : DiscreteTopology O1Group := Finite.instDiscreteTopology
    have _ : Finite (UnitaryDual O1Group) := TauCeti.finite_irrepClass ℂ O1Group
    exact Summable.of_finite⟩

private lemma norm_sq_o1SobolevCounter (s : ℝ) :
    ‖o1SobolevCounter s‖ ^ 2 = 1 / 2 := by
  rw [sobolevNorm_sq_eq]
  let _ : Finite O1Group := o1_finite
  let _ : DiscreteTopology O1Group := Finite.instDiscreteTopology
  have hfin : Finite (UnitaryDual O1Group) := TauCeti.finite_irrepClass ℂ O1Group
  let _ : Fintype (UnitaryDual O1Group) := Fintype.ofFinite _
  have hterm : ∀ σ : UnitaryDual O1Group,
      (repDim σ : ℝ) * (1 + (0 : ℝ) ^ 2) ^ s *
        ∑ i : Fin (repDim σ), ∑ j : Fin (repDim σ),
          ‖fourierTransformLp (o1SobolevCounter s).toLp σ (repBasis σ j) (repBasis σ i)‖ ^ 2 =
        1 / 4 := by
    intro σ
    have hdim : repDim σ = 1 := o1_repDim_eq_one σ
    have hcoeff : ∀ i j : Fin (repDim σ),
        ‖fourierTransformLp (o1SobolevCounter s).toLp σ (repBasis σ j) (repBasis σ i)‖ =
          1 / 2 := by
      intro i j
      change ‖fourierTransformLp ((memLp_o1CounterFn 2).toLp o1CounterFn) σ
          (repBasis σ j) (repBasis σ i)‖ = 1 / 2
      rw [fourierTransformLp_apply,
        fourierTransformFun_congr_ae (memLp_o1CounterFn 2).coeFn_toLp]
      exact norm_fourierTransformFun_o1CounterFn σ i j
    simp only [hcoeff]
    let i₀ : Fin (repDim σ) := ⟨0, by omega⟩
    have h0 : ∀ P : Fin (repDim σ) → ℝ, (∑ i : Fin (repDim σ), P i) = P i₀ := fun P ↦ by
      rw [Finset.sum_eq_single i₀]
      · intro k _ hk; exfalso; exact hk (Fin.ext (by omega))
      · intro hi0; exact absurd (Finset.mem_univ _) hi0
    rw [h0 (fun _ ↦ ∑ _j : Fin (repDim σ), (1 / 2 : ℝ) ^ 2), h0, hdim]
    norm_num
  rw [tsum_fintype]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card, o1_card_unitaryDual_eq_two]
  norm_num

private lemma norm_toLp_o1SobolevCounter (s : ℝ) :
    ‖(o1SobolevCounter s).toLp‖ = 1 := by
  change ‖(memLp_o1CounterFn 2).toLp o1CounterFn‖ = 1
  rw [MeasureTheory.Lp.norm_def,
    MeasureTheory.eLpNorm_congr_ae (memLp_o1CounterFn 2).coeFn_toLp,
    eLpNorm_o1CounterFn two_ne_zero ENNReal.ofNat_ne_top, ENNReal.toReal_one]

/-- Finite-dimensional Banach counterexample to the universal constant-$1$ $L^2$ inequality: for
$G = O(1)$, $E = \ell^\infty_2(\mathbb{C})$, $\gamma \equiv 0$, and any $s \in \mathbb{R}$, there
exists $f \in H_0^s(G, E)$ with $\|f\|_{H_0^s} < \|f\|_{L^2(G, E)}$ (specifically
$1 / \sqrt{2} < 1$). -/
theorem not_norm_toLp_le_sobolev_finiteDim (s : ℝ) :
    ¬ ∀ f : SobolevSpace O1Group lInftyTwo (fun _ ↦ 0) s, ‖f.toLp‖ ≤ ‖f‖ := by
  intro h
  have hle := h (o1SobolevCounter s)
  have hsq : ‖(o1SobolevCounter s).toLp‖ ^ 2 ≤ ‖o1SobolevCounter s‖ ^ 2 := by
    have h0 : 0 ≤ ‖o1SobolevCounter s‖ := norm_nonneg _
    exact sq_le_sq' (by linarith [norm_nonneg (o1SobolevCounter s).toLp]) hle
  rw [norm_toLp_o1SobolevCounter s, norm_sq_o1SobolevCounter s] at hsq
  norm_num at hsq

/-- Finite-dimensional Banach counterexample to the universal subcritical $L^{\alpha'}$
inequality: for $G = O(1)$, $E = \ell^\infty_2(\mathbb{C})$, $\gamma \equiv 0$, $s = 1$, $t = 3$,
$\alpha' = 2t/(t - s) = 3$, the weight sum converges and there exists $f \in H_0^1(G, E)$ whose
$L^3$ norm strictly exceeds
$(\sum_\sigma d_\sigma^3 / (1 + \gamma(\sigma)^2)^t)^{s/(2t)} \|f\|_{H_0^1}$
(specifically $1 > 2^{-1/3}$). -/
theorem not_subcritical_lp_le_sobolev_finiteDim :
    Summable (fun σ : UnitaryDual O1Group ↦
        (repDim σ : ℝ) ^ 3 / (1 + (0 : ℝ) ^ 2) ^ (3 : ℝ)) ∧
    ∃ f : SobolevSpace O1Group lInftyTwo (fun _ ↦ 0) 1,
      MeasureTheory.MemLp (f.toLp : O1Group → lInftyTwo)
        (ENNReal.ofReal (2 * (3 : ℝ) / (3 - 1))) (TauCeti.haarProb O1Group) ∧
        ENNReal.ofReal
            ((∑' σ : UnitaryDual O1Group, (repDim σ : ℝ) ^ 3 / (1 + (0 : ℝ) ^ 2) ^ (3 : ℝ)) ^
              ((1 : ℝ) / (2 * 3)) * ‖f‖) <
          MeasureTheory.eLpNorm (f.toLp : O1Group → lInftyTwo)
            (ENNReal.ofReal (2 * (3 : ℝ) / (3 - 1))) (TauCeti.haarProb O1Group) := by
  let _ : Finite O1Group := o1_finite
  let _ : DiscreteTopology O1Group := Finite.instDiscreteTopology
  have _ : Finite (UnitaryDual O1Group) := TauCeti.finite_irrepClass ℂ O1Group
  refine ⟨Summable.of_finite, o1SobolevCounter 1, ?_, ?_⟩
  · exact (memLp_o1CounterFn _).ae_eq (memLp_o1CounterFn 2).coeFn_toLp.symm
  · have heLp :
        MeasureTheory.eLpNorm ((o1SobolevCounter 1).toLp : O1Group → lInftyTwo)
          (ENNReal.ofReal (2 * (3 : ℝ) / (3 - 1))) (TauCeti.haarProb O1Group) = 1 := by
      change MeasureTheory.eLpNorm ((memLp_o1CounterFn 2).toLp o1CounterFn : O1Group → lInftyTwo)
        _ _ = 1
      rw [MeasureTheory.eLpNorm_congr_ae (memLp_o1CounterFn 2).coeFn_toLp]
      exact eLpNorm_o1CounterFn (by norm_num) ENNReal.ofReal_ne_top
    rw [heLp, ENNReal.ofReal_lt_one]
    have hfin : Finite (UnitaryDual O1Group) := TauCeti.finite_irrepClass ℂ O1Group
    let _ : Fintype (UnitaryDual O1Group) := Fintype.ofFinite _
    have htsum : (∑' σ : UnitaryDual O1Group, (repDim σ : ℝ) ^ 3 / (1 + (0 : ℝ) ^ 2) ^ (3 : ℝ)) =
        2 := by
      rw [tsum_fintype]
      have hterm : ∀ σ : UnitaryDual O1Group,
          (repDim σ : ℝ) ^ 3 / (1 + (0 : ℝ) ^ 2) ^ (3 : ℝ) = 1 := fun σ ↦ by
        simp [o1_repDim_eq_one σ]
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        ← Nat.card_eq_fintype_card, o1_card_unitaryDual_eq_two]
      norm_num
    have hnorm : ‖o1SobolevCounter 1‖ = (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := by
      have hsq : ‖o1SobolevCounter 1‖ ^ 2 = 1 / 2 := norm_sq_o1SobolevCounter 1
      calc ‖o1SobolevCounter 1‖
          = (‖o1SobolevCounter 1‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel two_ne_zero, Real.rpow_one]
        _ = (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := by
            rw [Real.rpow_two, hsq]
    rw [htsum, hnorm]
    have hlt : (2 : ℝ) ^ ((1 : ℝ) / (2 * 3)) * (1 / 2 : ℝ) ^ (1 / 2 : ℝ) < 1 := by
      have hbase_pos : 0 ≤ (2 : ℝ) ^ ((1 : ℝ) / (2 * 3)) * (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := by
        positivity
      rw [← Real.rpow_lt_rpow_iff hbase_pos zero_le_one (by norm_num : (0 : ℝ) < 6)]
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
      norm_num
    exact hlt

end FiniteDimCounterexample

/-! ### Infinite-dimensional counterexamples on `Circle`, `E = ℓ¹(ℕ, ℂ)` -/

section InfiniteDimCounterexample

/-- Infinite-dimensional complex sequence space $\ell^1(\mathbb{N}, \mathbb{C})$. -/
abbrev l1Seq : Type := lp (fun _ : ℕ ↦ ℂ) 1

private noncomputable def circleDualEquivInt : UnitaryDual Circle ≃ ℤ :=
  (TauCeti.pontryaginDualEquivIrrepClass Circle).symm.trans
    (Circle.pontryaginDualMulEquivInt.toEquiv.trans Multiplicative.toAdd)

private noncomputable def circleMode (n : ℤ) : UnitaryDual Circle :=
  circleDualEquivInt.symm n

private lemma circle_repDim_eq_one (σ : UnitaryDual Circle) : repDim σ = 1 := by
  have h := TauCeti.dim_model_pontryaginDualEquivIrrepClass
    ((TauCeti.pontryaginDualEquivIrrepClass Circle).symm σ)
  simpa only [Equiv.apply_symm_apply] using h

private noncomputable def circleIdx (σ : UnitaryDual Circle) : Fin (repDim σ) :=
  ⟨0, by rw [circle_repDim_eq_one σ]; exact zero_lt_one⟩

private lemma norm_circle_matrixCoeffFn_eq_one (σ : UnitaryDual Circle)
    (i j : Fin (repDim σ)) (z : Circle) :
    ‖matrixCoeffFn σ i j z‖ = 1 := by
  have hi : i = circleIdx σ := Fin.ext (by
    have h1 := circle_repDim_eq_one σ
    have hi' := i.isLt
    omega)
  have hj : j = circleIdx σ := Fin.ext (by
    have h1 := circle_repDim_eq_one σ
    have hj' := j.isLt
    omega)
  subst hi; subst hj
  have hU := (repModel σ).isUnitary
  have hnorm_v : ‖(repModel σ).rep z (repBasis σ (circleIdx σ))‖ = 1 := by
    rw [hU.norm_map z (repBasis σ (circleIdx σ)), (repBasis σ).norm_eq_one (circleIdx σ)]
  have hspan : (repModel σ).rep z (repBasis σ (circleIdx σ)) =
      ⟪repBasis σ (circleIdx σ), (repModel σ).rep z (repBasis σ (circleIdx σ))⟫_ℂ •
        repBasis σ (circleIdx σ) := by
    have hrec := (repBasis σ).sum_repr' ((repModel σ).rep z (repBasis σ (circleIdx σ)))
    rw [Finset.sum_eq_single (circleIdx σ)] at hrec
    · exact hrec.symm
    · intro k _ hk
      exfalso
      exact hk (Fin.ext (by have h := circle_repDim_eq_one σ; omega))
    · intro h0
      exact absurd (Finset.mem_univ (circleIdx σ)) h0
  have hnorm_inner :
      ‖⟪repBasis σ (circleIdx σ), (repModel σ).rep z (repBasis σ (circleIdx σ))⟫_ℂ‖ = 1 := by
    have h1 := congrArg norm hspan
    rw [hnorm_v, norm_smul, (repBasis σ).norm_eq_one (circleIdx σ), mul_one] at h1
    exact h1.symm
  rw [matrixCoeffFn_apply]
  rw [← Complex.norm_conj, inner_conj_symm]
  exact hnorm_inner

private lemma lp_norm_sum_single_l1 {c : ℕ → ℂ} (S : Finset ℕ) :
    ‖∑ m ∈ S, lp.single (E := fun _ : ℕ ↦ ℂ) 1 m (c m)‖ = ∑ m ∈ S, ‖c m‖ := by
  have h := lp.norm_sum_single (E := fun _ : ℕ ↦ ℂ) (p := 1) (by simp) c S
  simpa using h

private lemma norm_sum_matrixCoeff_smul_single (c : ℕ → ℂ) (S : Finset ℕ) (z : Circle) :
    ‖∑ m ∈ S,
        matrixCoeffFn (circleMode m) (circleIdx (circleMode m)) (circleIdx (circleMode m)) z •
          lp.single (E := fun _ : ℕ ↦ ℂ) 1 m (c m)‖ =
      ∑ m ∈ S, ‖c m‖ := by
  have hseq :
      (∑ m ∈ S,
          matrixCoeffFn (circleMode m) (circleIdx (circleMode m)) (circleIdx (circleMode m)) z •
            lp.single (E := fun _ : ℕ ↦ ℂ) 1 m (c m)) =
        ∑ m ∈ S, lp.single (E := fun _ : ℕ ↦ ℂ) 1 m
          (matrixCoeffFn (circleMode m) (circleIdx (circleMode m)) (circleIdx (circleMode m)) z *
            c m) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← lp.single_smul]
    rfl
  rw [hseq, lp_norm_sum_single_l1]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [norm_mul, norm_circle_matrixCoeffFn_eq_one, one_mul]

private noncomputable def circleL1Seq (N : ℕ) (c : ℕ → ℂ) : SesqFormSpace Circle l1Seq :=
  fun σ ↦
    let n := circleDualEquivInt σ
    if 0 ≤ n ∧ n.toNat < N then
      let m := n.toNat
      { toFun := fun ξ ↦
          { toFun := fun η ↦
              (starRingEnd ℂ ⟪repBasis σ (circleIdx σ), ξ⟫_ℂ *
                ⟪repBasis σ (circleIdx σ), η⟫_ℂ) •
                lp.single (E := fun _ : ℕ ↦ ℂ) 1 m (c m)
            map_add' := fun η₁ η₂ ↦ by
              simp only [inner_add_right, mul_add, add_smul]
            map_smul' := fun a η ↦ by
              simp only [inner_smul_right, RingHom.id_apply, smul_smul]; ring_nf }
        map_add' := fun ξ₁ ξ₂ ↦ by
          ext η
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
            inner_add_right, map_add, add_mul, add_smul]
        map_smul' := fun a ξ ↦ by
          ext η
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
            inner_smul_right, map_mul, smul_smul]
          ring_nf }
    else 0

private lemma circleL1Seq_mode (N : ℕ) (c : ℕ → ℂ) (m : ℕ) (hm : m < N) :
    circleL1Seq N c (circleMode m) (repBasis (circleMode m) (circleIdx (circleMode m)))
        (repBasis (circleMode m) (circleIdx (circleMode m))) =
      lp.single (E := fun _ : ℕ ↦ ℂ) 1 m (c m) := by
  have hn : circleDualEquivInt (circleMode m) = (m : ℤ) := by
    simp [circleMode]
  have hcond : 0 ≤ circleDualEquivInt (circleMode m) ∧
      (circleDualEquivInt (circleMode m)).toNat < N := by
    rw [hn]
    exact ⟨Int.natCast_nonneg m, by simpa using hm⟩
  rw [circleL1Seq, ite_eq_left hcond]
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [orthonormal_iff_ite.mp (repBasis (circleMode m)).orthonormal
    (circleIdx (circleMode m)) (circleIdx (circleMode m)), ite_eq_left rfl,
    map_one, one_mul, one_smul, hn, Int.toNat_natCast]

private lemma circleL1Seq_of_not_lt (N : ℕ) (c : ℕ → ℂ) {σ : UnitaryDual Circle}
    (hnot : ¬ (0 ≤ circleDualEquivInt σ ∧ (circleDualEquivInt σ).toNat < N)) :
    circleL1Seq N c σ = 0 := by
  simp [circleL1Seq, hnot]

private noncomputable def circleModeEmb : ℕ ↪ UnitaryDual Circle :=
  ⟨fun m : ℕ ↦ circleMode m,
    fun _ _ h ↦ Int.ofNat.inj (circleDualEquivInt.symm.injective h)⟩

private lemma circleL1ModeFinset_mem_iff (N : ℕ) (σ : UnitaryDual Circle) :
    σ ∈ (Finset.range N).map circleModeEmb ↔
      0 ≤ circleDualEquivInt σ ∧ (circleDualEquivInt σ).toNat < N := by
  simp only [Finset.mem_map, Finset.mem_range, circleModeEmb]
  constructor
  · rintro ⟨m, hm, rfl⟩
    simp [circleMode, hm]
  · rintro ⟨hn0, hn⟩
    refine ⟨(circleDualEquivInt σ).toNat, hn, ?_⟩
    change circleDualEquivInt.symm ((circleDualEquivInt σ).toNat : ℤ) = σ
    rw [Int.toNat_of_nonneg hn0, Equiv.symm_apply_apply]

private noncomputable def circleL1Poly (N : ℕ) (c : ℕ → ℂ) : C(Circle, l1Seq) :=
  fourierInversionSum ((Finset.range N).map circleModeEmb) (circleL1Seq N c)

private lemma norm_circleL1Poly_apply (N : ℕ) (c : ℕ → ℂ) (z : Circle) :
    ‖circleL1Poly N c z‖ = ∑ m ∈ Finset.range N, ‖c m‖ := by
  classical
  rw [circleL1Poly, fourierInversionSum_apply, Finset.sum_map]
  have hsum_eq :
      (∑ m ∈ Finset.range N,
        (repDim (circleModeEmb m) : ℂ) •
          ∑ i : Fin (repDim (circleModeEmb m)), ∑ j : Fin (repDim (circleModeEmb m)),
            matrixCoeffFn (circleModeEmb m) i j z •
              circleL1Seq N c (circleModeEmb m) (repBasis (circleModeEmb m) j)
                (repBasis (circleModeEmb m) i)) =
        ∑ m ∈ Finset.range N,
          matrixCoeffFn (circleMode m) (circleIdx (circleMode m)) (circleIdx (circleMode m)) z •
            lp.single (E := fun _ : ℕ ↦ ℂ) 1 m (c m) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_lt : m < N := Finset.mem_range.mp hm
    have hmode : circleModeEmb m = circleMode m := rfl
    have hdim : repDim (circleMode m) = 1 := circle_repDim_eq_one _
    have h0 : ∀ P : Fin (repDim (circleMode m)) → l1Seq,
        (∑ i : Fin (repDim (circleMode m)), P i) = P (circleIdx (circleMode m)) := fun P ↦ by
      rw [Finset.sum_eq_single (circleIdx (circleMode m))]
      · intro k _ hk; exfalso; exact hk (Fin.ext (by omega))
      · intro h0; exact absurd (Finset.mem_univ _) h0
    rw [hmode, h0 (fun i ↦ ∑ j : Fin (repDim (circleMode m)),
      matrixCoeffFn (circleMode m) i j z •
        circleL1Seq N c (circleMode m) (repBasis (circleMode m) j)
          (repBasis (circleMode m) i)), h0]
    rw (occs := .pos [1]) [hdim]
    rw [Nat.cast_one, one_smul]
    congr 1
    exact circleL1Seq_mode N c m hm_lt
  rw [hsum_eq]
  exact norm_sum_matrixCoeff_smul_single c (Finset.range N) z

private lemma memLp_circleL1Poly (N : ℕ) (c : ℕ → ℂ) (p : ℝ≥0∞) :
    MeasureTheory.MemLp (circleL1Poly N c) p (TauCeti.haarProb Circle) :=
  MeasureTheory.MemLp.of_bound
    (TauCeti.integrable_continuousMap Circle (circleL1Poly N c)).aestronglyMeasurable
    (∑ m ∈ Finset.range N, ‖c m‖)
    (Eventually.of_forall fun z ↦ (norm_circleL1Poly_apply N c z).le)

private lemma eLpNorm_circleL1Poly (N : ℕ) (c : ℕ → ℂ) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpTop : p ≠ ⊤) :
    MeasureTheory.eLpNorm (circleL1Poly N c : Circle → l1Seq) p (TauCeti.haarProb Circle) =
      ENNReal.ofReal (∑ m ∈ Finset.range N, ‖c m‖) := by
  have hconst : ∀ z : Circle, ‖circleL1Poly N c z‖ₑ =
      ENNReal.ofReal (∑ m ∈ Finset.range N, ‖c m‖) := fun z ↦ by
    rw [← eNorm_norm, norm_circleL1Poly_apply, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
  rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpTop
    (TauCeti.integrable_continuousMap Circle (circleL1Poly N c)).aestronglyMeasurable]
  simp only [hconst, MeasureTheory.lintegral_const, measure_univ, mul_one]
  rw [← ENNReal.rpow_mul, mul_one_div_cancel (ENNReal.toReal_pos hp0 hpTop).ne', ENNReal.rpow_one]

private lemma fourierTransformFun_circleL1Poly (N : ℕ) (c : ℕ → ℂ) (σ : UnitaryDual Circle)
    (ξ η : repSpace σ) :
    fourierTransformFun (circleL1Poly N c : Circle → l1Seq) σ ξ η = circleL1Seq N c σ ξ η := by
  classical
  rw [circleL1Poly, fourierTransformFun_fourierInversionSum]
  by_cases hmem : 0 ≤ circleDualEquivInt σ ∧ (circleDualEquivInt σ).toNat < N
  · rw [ite_eq_left ((circleL1ModeFinset_mem_iff N σ).2 hmem)]
  · rw [ite_eq_right ((circleL1ModeFinset_mem_iff N σ).not.2 hmem),
      circleL1Seq_of_not_lt N c hmem, LinearMap.zero_apply, LinearMap.zero_apply]

private noncomputable def circleL1Sobolev (γ : UnitaryDual Circle → ℝ) (s : ℝ)
    (N : ℕ) (c : ℕ → ℂ) : SobolevSpace Circle l1Seq γ s :=
  ⟨(memLp_circleL1Poly N c 2).toLp (circleL1Poly N c), by
    classical
    have hfour : ∀ σ : UnitaryDual Circle,
        fourierTransformLp ((memLp_circleL1Poly N c 2).toLp (circleL1Poly N c)) σ =
          circleL1Seq N c σ := by
      intro σ
      ext ξ η
      rw [fourierTransformLp_apply,
        fourierTransformFun_congr_ae (memLp_circleL1Poly N c 2).coeFn_toLp,
        fourierTransformFun_circleL1Poly]
    refine summable_of_ne_finset_zero (s := (Finset.range N).map circleModeEmb) fun σ hnot ↦ ?_
    have hnot' : ¬ (0 ≤ circleDualEquivInt σ ∧ (circleDualEquivInt σ).toNat < N) :=
      (circleL1ModeFinset_mem_iff N σ).not.1 hnot
    simp [hfour σ, circleL1Seq_of_not_lt N c hnot']⟩

private lemma fourierTransformLp_circleL1Sobolev (γ : UnitaryDual Circle → ℝ) (s : ℝ)
    (N : ℕ) (c : ℕ → ℂ) (σ : UnitaryDual Circle) :
    fourierTransformLp (circleL1Sobolev γ s N c).toLp σ = circleL1Seq N c σ := by
  ext ξ η
  have htoLp : (circleL1Sobolev γ s N c).toLp =
      (memLp_circleL1Poly N c 2).toLp (circleL1Poly N c) := rfl
  rw [htoLp, fourierTransformLp_apply,
    fourierTransformFun_congr_ae (memLp_circleL1Poly N c 2).coeFn_toLp,
    fourierTransformFun_circleL1Poly]

private lemma norm_sq_circleL1Sobolev (γ : UnitaryDual Circle → ℝ) (s : ℝ)
    (N : ℕ) (c : ℕ → ℂ) :
    ‖circleL1Sobolev γ s N c‖ ^ 2 =
      ∑ m ∈ Finset.range N, (1 + γ (circleMode m) ^ 2) ^ s * ‖c m‖ ^ 2 := by
  classical
  rw [sobolevNorm_sq_eq]
  rw [tsum_eq_sum (s := (Finset.range N).map circleModeEmb)]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_lt : m < N := Finset.mem_range.mp hm
    have hmode : circleModeEmb m = circleMode m := rfl
    have hdim : repDim (circleMode m) = 1 := circle_repDim_eq_one _
    have h0 : ∀ P : Fin (repDim (circleMode m)) → ℝ,
        (∑ i : Fin (repDim (circleMode m)), P i) = P (circleIdx (circleMode m)) := fun P ↦ by
      rw [Finset.sum_eq_single (circleIdx (circleMode m))]
      · intro k _ hk; exfalso; exact hk (Fin.ext (by omega))
      · intro h0; exact absurd (Finset.mem_univ _) h0
    rw [hmode, fourierTransformLp_circleL1Sobolev]
    rw [h0 (fun i ↦ ∑ j : Fin (repDim (circleMode m)),
      ‖circleL1Seq N c (circleMode m) (repBasis (circleMode m) j)
        (repBasis (circleMode m) i)‖ ^ 2),
      h0, circleL1Seq_mode N c m hm_lt]
    rw (occs := .pos [1]) [hdim]
    rw [Nat.cast_one, one_mul]
    congr 1
    simp [lp.norm_single ENNReal.one_pos m (c m)]
  · intro σ hnot
    have hnot' : ¬ (0 ≤ circleDualEquivInt σ ∧ (circleDualEquivInt σ).toNat < N) :=
      (circleL1ModeFinset_mem_iff N σ).not.1 hnot
    simp [fourierTransformLp_circleL1Sobolev, circleL1Seq_of_not_lt N c hnot']

private lemma norm_toLp_circleL1Sobolev (γ : UnitaryDual Circle → ℝ) (s : ℝ)
    (N : ℕ) (c : ℕ → ℂ) :
    ‖(circleL1Sobolev γ s N c).toLp‖ = ∑ m ∈ Finset.range N, ‖c m‖ := by
  change ‖(memLp_circleL1Poly N c 2).toLp (circleL1Poly N c)‖ = _
  rw [MeasureTheory.Lp.norm_def,
    MeasureTheory.eLpNorm_congr_ae (memLp_circleL1Poly N c 2).coeFn_toLp,
    eLpNorm_circleL1Poly N c two_ne_zero ENNReal.ofNat_ne_top]
  exact ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

/-- Infinite-dimensional Banach counterexample to bounded $L^2$ Sobolev embedding: for
$G = \mathrm{Circle}$, $E = \ell^1(\mathbb{N}, \mathbb{C})$, $\gamma \equiv 0$, and any
$s \in \mathbb{R}$, no constant $C \in \mathbb{R}$ satisfies
$\|f\|_{L^2(G, E)} \le C \|f\|_{H_0^s(G, E)}$ for all $f \in H_0^s(G, E)$. -/
theorem not_bounded_sobolev_to_L2_circle_l1 (s : ℝ) :
    ¬ ∃ C : ℝ, ∀ f : SobolevSpace Circle l1Seq (fun _ ↦ 0) s, ‖f.toLp‖ ≤ C * ‖f‖ := by
  rintro ⟨C, hC⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (C ^ 2)
  have hN_pos : (0 : ℝ) < N := by
    have : (0 : ℝ) ≤ C ^ 2 := sq_nonneg C
    linarith
  let f := circleL1Sobolev (fun _ ↦ 0) s N (fun _ ↦ 1)
  have hf_norm_sq : ‖f‖ ^ 2 = (N : ℝ) := by
    rw [norm_sq_circleL1Sobolev]
    simp
  have hf_toLp : ‖f.toLp‖ = (N : ℝ) := by
    rw [norm_toLp_circleL1Sobolev]
    simp
  have hbound := hC f
  have hC_pos : 0 ≤ C := by
    have h1 : 0 ≤ ‖f.toLp‖ := norm_nonneg _
    have h2 : 0 < ‖f‖ := by
      have hsq_pos : 0 < ‖f‖ ^ 2 := by rw [hf_norm_sq]; exact hN_pos
      exact lt_of_le_of_ne (norm_nonneg _) (fun h0 ↦ by rw [← h0] at hsq_pos; norm_num at hsq_pos)
    exact nonneg_of_mul_nonneg_left (h1.trans hbound) h2
  have hsq : ‖f.toLp‖ ^ 2 ≤ (C * ‖f‖) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg f.toLp, mul_nonneg hC_pos (norm_nonneg f)]) hbound
  rw [hf_toLp, mul_pow, hf_norm_sq] at hsq
  have hN_le : (N : ℝ) ≤ C ^ 2 := by nlinarith
  linarith

/-- Frequency weight $\gamma(\sigma) = |n_\sigma|$ on $\widehat{\mathrm{Circle}} \cong \mathbb{Z}$.
-/
noncomputable def circleWeight (σ : UnitaryDual Circle) : ℝ :=
  |(circleDualEquivInt σ : ℝ)|

private lemma summable_circle_subcritical_weight :
    Summable fun σ : UnitaryDual Circle ↦
      (repDim σ : ℝ) ^ 3 / (1 + circleWeight σ ^ 2) ^ (2 : ℝ) := by
  have hsum_int : Summable fun n : ℤ ↦ (1 : ℝ) / (1 + (n : ℝ) ^ 2) ^ (2 : ℝ) := by
    have hdom : Summable fun n : ℤ ↦ 1 / |((n : ℝ) + 0)| ^ (4 : ℝ) := by
      simpa using (Real.summable_one_div_int_add_rpow 0 4).2 (by norm_num)
    have h0 : Summable fun n : ℤ ↦ if n = 0 then (1 : ℝ) else 0 :=
      ⟨1, hasSum_ite_eq 0 1⟩
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) (hdom.add h0)
    by_cases hn : n = 0
    · subst hn; simp
    · simp only [hn, ite_false, add_zero]
      have hge : |(n : ℝ)| ^ (4 : ℝ) ≤ (1 + (n : ℝ) ^ 2) ^ (2 : ℝ) := by
        have hsq : |(n : ℝ)| ^ 2 ≤ 1 + (n : ℝ) ^ 2 := by
          rw [sq_abs]; linarith
        have hpow : (|(n : ℝ)| ^ 2) ^ (2 : ℝ) ≤ (1 + (n : ℝ) ^ 2) ^ (2 : ℝ) :=
          Real.rpow_le_rpow (sq_nonneg _) hsq (by norm_num)
        rw [← Real.rpow_natCast |(n : ℝ)| 2, ← Real.rpow_mul (abs_nonneg _)] at hpow
        simpa [show (2 : ℝ) * 2 = 4 by norm_num] using hpow
      have hpos : 0 < |(n : ℝ)| ^ (4 : ℝ) :=
        Real.rpow_pos_of_pos (abs_pos.2 (Int.cast_ne_zero.2 hn)) _
      have hdiv : 1 / (1 + (n : ℝ) ^ 2) ^ (2 : ℝ) ≤ 1 / |(n : ℝ)| ^ (4 : ℝ) :=
        one_div_le_one_div_of_le hpos hge
      exact hdiv
  have heq : (fun σ : UnitaryDual Circle ↦
      (repDim σ : ℝ) ^ 3 / (1 + circleWeight σ ^ 2) ^ (2 : ℝ)) =
      (fun n : ℤ ↦ (1 : ℝ) / (1 + (n : ℝ) ^ 2) ^ (2 : ℝ)) ∘ circleDualEquivInt := by
    ext σ
    simp [circle_repDim_eq_one σ, circleWeight, sq_abs]
  rw [heq]
  exact hsum_int.comp_injective circleDualEquivInt.injective

/-- Infinite-dimensional Banach counterexample to bounded subcritical $L^{\alpha'}$ Sobolev
embedding: for $G = \mathrm{Circle}$, $E = \ell^1(\mathbb{N}, \mathbb{C})$,
$\gamma(\sigma) = |n_\sigma|$, $s = 1/4$, $t = 2$, and $\alpha' = 2t/(t - s) = 16/7$, the weight
summability condition $\sum_\sigma d_\sigma^3 / (1 + \gamma(\sigma)^2)^2 < \infty$ holds, yet no
$C \in \mathbb{R}$ satisfies $\|f\|_{L^{16/7}} \le C \|f\|_{H_\gamma^{1/4}}$ for all
$f \in H_\gamma^{1/4}$. -/
theorem not_bounded_sobolev_to_subcritical_Lp_circle_l1 :
    Summable (fun σ : UnitaryDual Circle ↦
      (repDim σ : ℝ) ^ 3 / (1 + circleWeight σ ^ 2) ^ (2 : ℝ)) ∧
    ¬ ∃ C : ℝ, ∀ f : SobolevSpace Circle l1Seq circleWeight (1 / 4),
      MeasureTheory.MemLp (f.toLp : Circle → l1Seq)
          (ENNReal.ofReal (2 * (2 : ℝ) / (2 - 1 / 4))) (TauCeti.haarProb Circle) ∧
        MeasureTheory.eLpNorm (f.toLp : Circle → l1Seq)
          (ENNReal.ofReal (2 * (2 : ℝ) / (2 - 1 / 4))) (TauCeti.haarProb Circle) ≤
          ENNReal.ofReal (C * ‖f‖) := by
  refine ⟨summable_circle_subcritical_weight, ?_⟩
  rintro ⟨C, hC⟩
  let c : ℕ → ℂ := fun m ↦ ((((m : ℝ) + 1) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
  have hc_norm : ∀ m : ℕ, ‖c m‖ = ((m : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := fun m ↦ by
    have hnonneg : 0 ≤ ((m : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by positivity) _
    simp only [c, Complex.norm_real, Real.norm_of_nonneg hnonneg]
  have hdiv_tend : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, ((m : ℝ) + 1) ^ (-(1 / 2 : ℝ)))
      atTop atTop := by
    refine tendsto_atTop_mono (fun N ↦ Finset.sum_le_sum fun m _ ↦ ?_)
      Real.tendsto_sum_range_one_div_nat_succ_atTop
    have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [one_div, ← Real.rpow_neg_one ((m : ℝ) + 1)]
    exact Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    ((tendsto_atTop.1 hdiv_tend) (2 ^ (1 / 4 : ℝ) * max C 0 ^ 2 + 1))
  let S := ∑ m ∈ Finset.range N, ((m : ℝ) + 1) ^ (-(1 / 2 : ℝ))
  have hS_pos : 0 < S := by
    have h0 : 0 ≤ 2 ^ (1 / 4 : ℝ) * max C 0 ^ 2 := by positivity
    linarith [hN N le_rfl]
  let f := circleL1Sobolev circleWeight (1 / 4) N c
  have hf_norm_sq : ‖f‖ ^ 2 ≤ 2 ^ (1 / 4 : ℝ) * S := by
    rw [norm_sq_circleL1Sobolev]
    calc ∑ m ∈ Finset.range N, (1 + circleWeight (circleMode m) ^ 2) ^ (1 / 4 : ℝ) * ‖c m‖ ^ 2
        = ∑ m ∈ Finset.range N,
            (1 + (m : ℝ) ^ 2) ^ (1 / 4 : ℝ) * ((m : ℝ) + 1) ^ (-1 : ℝ) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          have hwt : circleWeight (circleMode m) = (m : ℝ) := by
            simp [circleWeight, circleMode]
          rw [hwt, hc_norm]
          rw [← Real.rpow_natCast (((m : ℝ) + 1) ^ (-(1 / 2 : ℝ))) 2,
            ← Real.rpow_mul (by positivity)]
          norm_num
      _ ≤ ∑ m ∈ Finset.range N,
            (2 : ℝ) ^ (1 / 4 : ℝ) * ((m : ℝ) + 1) ^ (1 / 2 : ℝ) * ((m : ℝ) + 1) ^ (-1 : ℝ) := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          have h12 : 1 + (m : ℝ) ^ 2 ≤ 2 * ((m : ℝ) + 1) ^ 2 := by nlinarith
          have hrpow : (1 + (m : ℝ) ^ 2) ^ (1 / 4 : ℝ) ≤
              (2 : ℝ) ^ (1 / 4 : ℝ) * ((m : ℝ) + 1) ^ (1 / 2 : ℝ) := by
            calc (1 + (m : ℝ) ^ 2) ^ (1 / 4 : ℝ)
                ≤ (2 * ((m : ℝ) + 1) ^ 2) ^ (1 / 4 : ℝ) :=
                  Real.rpow_le_rpow (by positivity) h12 (by norm_num)
              _ = (2 : ℝ) ^ (1 / 4 : ℝ) * (((m : ℝ) + 1) ^ 2) ^ (1 / 4 : ℝ) :=
                  Real.mul_rpow (by positivity) (by positivity)
              _ = (2 : ℝ) ^ (1 / 4 : ℝ) * ((m : ℝ) + 1) ^ (1 / 2 : ℝ) := by
                  rw [← Real.rpow_natCast ((m : ℝ) + 1) 2, ← Real.rpow_mul (by positivity)]
                  norm_num
          exact mul_le_mul_of_nonneg_right hrpow (Real.rpow_nonneg (by positivity) _)
      _ = 2 ^ (1 / 4 : ℝ) * S := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [mul_assoc, ← Real.rpow_add (by positivity)]
          norm_num
  have heLp_eq :
      MeasureTheory.eLpNorm (f.toLp : Circle → l1Seq)
          (ENNReal.ofReal (2 * (2 : ℝ) / (2 - 1 / 4))) (TauCeti.haarProb Circle) =
        ENNReal.ofReal S := by
    change MeasureTheory.eLpNorm ((memLp_circleL1Poly N c 2).toLp (circleL1Poly N c) :
        Circle → l1Seq) _ _ = _
    rw [MeasureTheory.eLpNorm_congr_ae (memLp_circleL1Poly N c 2).coeFn_toLp,
      eLpNorm_circleL1Poly N c (by norm_num) ENNReal.ofReal_ne_top]
    congr 1
    exact Finset.sum_congr rfl fun m _ ↦ hc_norm m
  have hle_enn := (hC f).2
  rw [heLp_eq] at hle_enn
  rcases le_or_gt C 0 with hC0 | hCpos
  · have hmul0 : ENNReal.ofReal (C * ‖f‖) = 0 :=
      ENNReal.ofReal_eq_zero.2 (mul_nonpos_of_nonpos_of_nonneg hC0 (norm_nonneg _))
    rw [hmul0, le_zero_iff, ENNReal.ofReal_eq_zero] at hle_enn
    linarith
  · have hle_real : S ≤ C * ‖f‖ :=
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hCpos.le (norm_nonneg f))).1 hle_enn
    have hsq : S ^ 2 ≤ (C * ‖f‖) ^ 2 :=
      sq_le_sq' (by linarith [mul_nonneg hCpos.le (norm_nonneg f)]) hle_real
    have hmul : S ^ 2 ≤ (C ^ 2 * 2 ^ (1 / 4 : ℝ)) * S := by
      calc S ^ 2 ≤ C ^ 2 * ‖f‖ ^ 2 := by simpa [mul_pow] using hsq
        _ ≤ C ^ 2 * (2 ^ (1 / 4 : ℝ) * S) := mul_le_mul_of_nonneg_left hf_norm_sq (sq_nonneg C)
        _ = (C ^ 2 * 2 ^ (1 / 4 : ℝ)) * S := by ring
    have hle_const : S ≤ C ^ 2 * 2 ^ (1 / 4 : ℝ) := by nlinarith
    have hmax : max C 0 = C := max_eq_left hCpos.le
    have hN_le := hN N le_rfl
    rw [hmax] at hN_le
    linarith

/-- Non-completeness counterexample for Banach-valued Sobolev spaces: for $G = \mathrm{Circle}$,
$E = \ell^1(\mathbb{N}, \mathbb{C})$, $\gamma \equiv 0$, and every $s \in \mathbb{R}$, the Sobolev
space $H_0^s(\mathrm{Circle}, \ell^1(\mathbb{N}, \mathbb{C}))$ is not complete. -/
theorem not_completeSpace_sobolevSpace_circle_l1 (s : ℝ) :
    ¬ CompleteSpace (SobolevSpace Circle l1Seq (fun _ ↦ 0) s) := by
  intro _
  let c : ℕ → ℂ := fun m ↦ ((((m : ℝ) + 1) ^ (-(3 / 4 : ℝ)) : ℝ) : ℂ)
  have hc_norm : ∀ m : ℕ, ‖c m‖ = ((m : ℝ) + 1) ^ (-(3 / 4 : ℝ)) := fun m ↦ by
    have hnonneg : 0 ≤ ((m : ℝ) + 1) ^ (-(3 / 4 : ℝ)) := Real.rpow_nonneg (by positivity) _
    simp only [c, Complex.norm_real, Real.norm_of_nonneg hnonneg]
  have hc_sq_sum : Summable fun m : ℕ ↦ ‖c m‖ ^ 2 := by
    have hsum : Summable fun m : ℕ ↦ ((m : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
      have h1 : Summable fun m : ℕ ↦ 1 / |((m : ℝ) + 1)| ^ (3 / 2 : ℝ) :=
        (Real.summable_one_div_nat_add_rpow 1 (3 / 2 : ℝ)).2 (by norm_num)
      refine h1.congr fun m ↦ ?_
      rw [abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1),
        one_div, Real.rpow_neg (by positivity)]
    refine hsum.congr fun m ↦ ?_
    rw [hc_norm, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
    norm_num
  let f : ℕ → SobolevSpace Circle l1Seq (fun _ ↦ 0) s :=
    fun N ↦ circleL1Sobolev (fun _ ↦ 0) s N c
  have hf_diff : ∀ N M : ℕ, N ≤ M →
      ‖f M - f N‖ ^ 2 = ∑ m ∈ Finset.Ico N M, ‖c m‖ ^ 2 := by
    intro N M hNM
    have hseq : ∀ σ : UnitaryDual Circle,
        fourierTransformLp (f M - f N).toLp σ =
          circleL1Seq M c σ - circleL1Seq N c σ := fun σ ↦ by
      rw [SobolevSpace.sub_toLp, fourierTransformLp_sub, Pi.sub_apply,
        fourierTransformLp_circleL1Sobolev, fourierTransformLp_circleL1Sobolev]
    classical
    rw [sobolevNorm_sq_eq]
    rw [tsum_eq_sum (s := (Finset.Ico N M).map circleModeEmb)]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmN : N ≤ m := (Finset.mem_Ico.mp hm).1
      have hmM : m < M := (Finset.mem_Ico.mp hm).2
      have hmode : circleModeEmb m = circleMode m := rfl
      have hdim : repDim (circleMode m) = 1 := circle_repDim_eq_one _
      have h0 : ∀ P : Fin (repDim (circleMode m)) → ℝ,
          (∑ i : Fin (repDim (circleMode m)), P i) = P (circleIdx (circleMode m)) := fun P ↦ by
        rw [Finset.sum_eq_single (circleIdx (circleMode m))]
        · intro k _ hk; exfalso; exact hk (Fin.ext (by omega))
        · intro h0; exact absurd (Finset.mem_univ _) h0
      have hnotN : ¬ (0 ≤ circleDualEquivInt (circleMode m) ∧
          (circleDualEquivInt (circleMode m)).toNat < N) := by
        simp [circleMode]; omega
      rw [hmode, hseq]
      have hpow0 : (1 + (0 : ℝ) ^ 2) ^ s = 1 := by norm_num
      rw [h0 (fun i ↦ ∑ j : Fin (repDim (circleMode m)),
          ‖(circleL1Seq M c (circleMode m) - circleL1Seq N c (circleMode m))
            (repBasis (circleMode m) j) (repBasis (circleMode m) i)‖ ^ 2),
        h0, LinearMap.sub_apply, LinearMap.sub_apply,
        circleL1Seq_mode M c m hmM, circleL1Seq_of_not_lt N c hnotN,
        LinearMap.zero_apply, LinearMap.zero_apply, sub_zero,
        hdim, Nat.cast_one, hpow0, one_mul, one_mul]
      simp [lp.norm_single ENNReal.one_pos m (c m)]
    · intro σ hnot
      have hnot_ico : ¬ (0 ≤ circleDualEquivInt σ ∧
          N ≤ (circleDualEquivInt σ).toNat ∧ (circleDualEquivInt σ).toNat < M) := by
        intro ⟨h0, hN, hM⟩
        apply hnot
        simp only [Finset.mem_map, Finset.mem_Ico, circleModeEmb]
        exact ⟨(circleDualEquivInt σ).toNat, ⟨hN, hM⟩, by
          change circleDualEquivInt.symm ((circleDualEquivInt σ).toNat : ℤ) = σ
          rw [Int.toNat_of_nonneg h0, Equiv.symm_apply_apply]⟩
      have heq_coeff : circleL1Seq M c σ = circleL1Seq N c σ := by
        by_cases h0 : 0 ≤ circleDualEquivInt σ
        · by_cases hltN : (circleDualEquivInt σ).toNat < N
          · have hltM : (circleDualEquivInt σ).toNat < M := hltN.trans_le hNM
            ext ξ η
            rw [circleL1Seq, ite_eq_left ⟨h0, hltM⟩, circleL1Seq, ite_eq_left ⟨h0, hltN⟩]
          · have hgeM : ¬ (circleDualEquivInt σ).toNat < M :=
              fun hltM ↦ hnot_ico ⟨h0, le_of_not_gt hltN, hltM⟩
            rw [circleL1Seq_of_not_lt M c (fun h ↦ hgeM h.2),
              circleL1Seq_of_not_lt N c (fun h ↦ hltN h.2)]
        · rw [circleL1Seq_of_not_lt M c (fun h ↦ h0 h.1),
            circleL1Seq_of_not_lt N c (fun h ↦ h0 h.1)]
      have hfour_sub : fourierTransformLp (f M - f N).toLp σ = 0 := by
        rw [hseq σ, heq_coeff, sub_self]
      rw [hfour_sub]
      simp
  have hcauchy : CauchySeq f := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hsum_eps : 0 < ε ^ 2 / 4 := by positivity
    obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.1 hc_sq_sum.hasSum.tendsto_sum_nat.cauchySeq
      (ε ^ 2 / 4) hsum_eps
    refine ⟨K, fun M hM N hN ↦ ?_⟩
    have hle : ∀ a b : ℕ, K ≤ a → a ≤ b → dist (f a) (f b) < ε := by
      intro a b ha hab
      rw [dist_eq_norm, ← norm_neg, neg_sub]
      have hsum_ico : ∑ m ∈ Finset.Ico a b, ‖c m‖ ^ 2 < ε ^ 2 / 4 := by
        have hk := hK b (ha.trans hab) a ha
        have hsub_eq : (∑ m ∈ Finset.range b, ‖c m‖ ^ 2) -
            ∑ m ∈ Finset.range a, ‖c m‖ ^ 2 = ∑ m ∈ Finset.Ico a b, ‖c m‖ ^ 2 := by
          linarith [Finset.sum_range_add_sum_Ico (fun m ↦ ‖c m‖ ^ 2) hab]
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab)
            fun _ _ _ ↦ sq_nonneg _)), hsub_eq] at hk
        exact hk
      have hnorm_sq : ‖f b - f a‖ ^ 2 < ε ^ 2 := by
        rw [hf_diff a b hab]
        linarith [sq_pos_iff.mpr hε.ne']
      nlinarith [norm_nonneg (f b - f a)]
    rcases le_total M N with hMN | hNM
    · exact hle M N hM hMN
    · rw [dist_comm]; exact hle N M hN hNM
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hg_four : ∀ m : ℕ,
      fourierTransformLp g.toLp (circleMode m) (repBasis (circleMode m) (circleIdx (circleMode m)))
        (repBasis (circleMode m) (circleIdx (circleMode m))) =
        lp.single (E := fun _ : ℕ ↦ ℂ) 1 m (c m) := by
    intro m
    let Φ : SobolevSpace Circle l1Seq (fun _ ↦ 0) s →L[ℂ] l1Seq :=
      LinearMap.mkContinuous
        { toFun := fun h ↦
            fourierTransformLp h.toLp (circleMode m)
              (repBasis (circleMode m) (circleIdx (circleMode m)))
              (repBasis (circleMode m) (circleIdx (circleMode m)))
          map_add' := fun h₁ h₂ ↦ by simp
          map_smul' := fun a h ↦ by simp }
        1 fun h ↦ by
          rw [one_mul]
          have hnorm_le :
              ‖fourierTransformLp h.toLp (circleMode m)
                (repBasis (circleMode m) (circleIdx (circleMode m)))
                (repBasis (circleMode m) (circleIdx (circleMode m)))‖ ^ 2 ≤ ‖h‖ ^ 2 := by
            rw [sobolevNorm_sq_eq]
            have hsum_h := h.mem_sobolev
            have hsingle := hsum_h.le_tsum (circleMode m) (fun σ _ ↦ by positivity)
            have hdim : repDim (circleMode m) = 1 := circle_repDim_eq_one _
            have hterm :
                (repDim (circleMode m) : ℝ) * (1 + (0 : ℝ) ^ 2) ^ s *
                  ∑ i : Fin (repDim (circleMode m)), ∑ j : Fin (repDim (circleMode m)),
                    ‖fourierTransformLp h.toLp (circleMode m)
                        (repBasis (circleMode m) j) (repBasis (circleMode m) i)‖ ^ 2 =
                  ‖fourierTransformLp h.toLp (circleMode m)
                      (repBasis (circleMode m) (circleIdx (circleMode m)))
                      (repBasis (circleMode m) (circleIdx (circleMode m)))‖ ^ 2 := by
              have h0 : ∀ P : Fin (repDim (circleMode m)) → ℝ,
                  (∑ i : Fin (repDim (circleMode m)), P i) = P (circleIdx (circleMode m)) :=
                fun P ↦ by
                  rw [Finset.sum_eq_single (circleIdx (circleMode m))]
                  · intro k _ hk; exfalso; exact hk (Fin.ext (by omega))
                  · intro h0; exact absurd (Finset.mem_univ _) h0
              have hpow0 : (1 + (0 : ℝ) ^ 2) ^ s = 1 := by norm_num
              rw [h0 (fun i ↦ ∑ j : Fin (repDim (circleMode m)),
                  ‖fourierTransformLp h.toLp (circleMode m)
                    (repBasis (circleMode m) j) (repBasis (circleMode m) i)‖ ^ 2),
                h0]
              rw (occs := .pos [1]) [hdim]
              rw [Nat.cast_one, hpow0, one_mul, one_mul]
            rw [hterm] at hsingle
            exact hsingle
          exact le_of_sq_le_sq hnorm_le (norm_nonneg h)
    have htend : Tendsto (fun N ↦ Φ (f N)) atTop (𝓝 (Φ g)) :=
      (Φ.continuous.tendsto g).comp hg
    have hevent : ∀ᶠ N : ℕ in atTop,
        Φ (f N) = lp.single (E := fun _ : ℕ ↦ ℂ) 1 m (c m) := by
      refine Filter.eventually_atTop.2 ⟨m + 1, fun N hN ↦ ?_⟩
      change fourierTransformLp (f N).toLp (circleMode m)
        (repBasis (circleMode m) (circleIdx (circleMode m)))
        (repBasis (circleMode m) (circleIdx (circleMode m))) = _
      rw [fourierTransformLp_circleL1Sobolev, circleL1Seq_mode N c m (by omega)]
    exact tendsto_nhds_unique htend
      (tendsto_const_nhds.congr' (hevent.mono fun _ hx ↦ hx.symm))
  have hg_int : MeasureTheory.Integrable (g.toLp : Circle → l1Seq) (TauCeti.haarProb Circle) :=
    (MeasureTheory.Lp.memLp g.toLp).integrable one_le_two
  have hg_norm_int : MeasureTheory.Integrable (fun z : Circle ↦ ‖(g.toLp : Circle → l1Seq) z‖)
      (TauCeti.haarProb Circle) := hg_int.norm
  have hg_sum_range : ∀ N : ℕ,
      ∑ m ∈ Finset.range N, ‖c m‖ ≤
        ∫ z : Circle, ‖(g.toLp : Circle → l1Seq) z‖ ∂TauCeti.haarProb Circle := by
    intro N
    have hcoord_norm : ∀ m : ℕ,
        ‖c m‖ ≤ ∫ z : Circle, ‖((g.toLp : Circle → l1Seq) z) m‖ ∂TauCeti.haarProb Circle := by
      intro m
      let πm : l1Seq →L[ℂ] ℂ := lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 1 m
      have hπm_four :
          πm (fourierTransformLp g.toLp (circleMode m)
            (repBasis (circleMode m) (circleIdx (circleMode m)))
            (repBasis (circleMode m) (circleIdx (circleMode m)))) =
            fourierTransformFun (fun z ↦ πm ((g.toLp : Circle → l1Seq) z)) (circleMode m)
              (repBasis (circleMode m) (circleIdx (circleMode m)))
              (repBasis (circleMode m) (circleIdx (circleMode m))) := by
        rw [fourierTransformLp_apply, fourierTransformFun_eq_fourierSesqFun,
          fourierTransformFun_eq_fourierSesqFun]
        exact CompactGroupHarmonic.continuousLinearMap_comp_fourierSesqFun πm
          (repModel (circleMode m)) hg_int
          (repBasis (circleMode m) (circleIdx (circleMode m)))
          (repBasis (circleMode m) (circleIdx (circleMode m)))
      have hc_eq : ‖c m‖ =
          ‖fourierTransformFun (fun z ↦ πm ((g.toLp : Circle → l1Seq) z)) (circleMode m)
            (repBasis (circleMode m) (circleIdx (circleMode m)))
            (repBasis (circleMode m) (circleIdx (circleMode m)))‖ := by
        rw [← hπm_four, hg_four m]
        simp [πm, lp.evalCLM]
      rw [hc_eq]
      have hbd := norm_fourierTransformFun_le (πm.integrable_comp hg_int) (circleMode m)
        (repBasis (circleMode m) (circleIdx (circleMode m)))
        (repBasis (circleMode m) (circleIdx (circleMode m)))
      simpa [πm, lp.evalCLM, (repBasis (circleMode m)).norm_eq_one (circleIdx (circleMode m))]
        using hbd
    calc ∑ m ∈ Finset.range N, ‖c m‖
        ≤ ∑ m ∈ Finset.range N,
            ∫ z : Circle, ‖((g.toLp : Circle → l1Seq) z) m‖ ∂TauCeti.haarProb Circle :=
          Finset.sum_le_sum fun m _ ↦ hcoord_norm m
      _ = ∫ z : Circle, ∑ m ∈ Finset.range N, ‖((g.toLp : Circle → l1Seq) z) m‖
            ∂TauCeti.haarProb Circle := by
          refine (MeasureTheory.integral_finsetSum (Finset.range N) fun m _ ↦ ?_).symm
          exact ((lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 1 m).integrable_comp hg_int).norm
      _ ≤ ∫ z : Circle, ‖(g.toLp : Circle → l1Seq) z‖ ∂TauCeti.haarProb Circle := by
          refine MeasureTheory.integral_mono ?_ hg_norm_int fun z ↦ ?_
          · exact MeasureTheory.integrable_finsetSum (Finset.range N) fun m _ ↦
              ((lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 1 m).integrable_comp hg_int).norm
          · simpa only [ENNReal.toReal_one, Real.rpow_one] using
              lp.sum_rpow_le_norm_rpow (p := (1 : ℝ≥0∞)) (by simp)
                ((g.toLp : Circle → l1Seq) z) (Finset.range N)
  have hdiv_tend : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, ‖c m‖) atTop atTop := by
    refine tendsto_atTop_mono (fun N ↦ Finset.sum_le_sum fun m _ ↦ ?_)
      Real.tendsto_sum_range_one_div_nat_succ_atTop
    have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [hc_norm m, one_div, ← Real.rpow_neg_one ((m : ℝ) + 1)]
    exact Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 ((tendsto_atTop.1 hdiv_tend)
    (∫ z : Circle, ‖(g.toLp : Circle → l1Seq) z‖ ∂TauCeti.haarProb Circle + 1))
  linarith [hg_sum_range N, hN N le_rfl]

end InfiniteDimCounterexample

end Papers.arxiv_2406_10191
