module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Lee, C. A. Morales, "L-shadowing lemma
   for the Cauchy equation", arXiv:2406.03951v1, https://arxiv.org/abs/2406.03951. Original paper
   Copyright © 2024 K. Lee, C. A. Morales, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03951.Applications
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import TauCeti.MeasureTheory.Function.Lp.BoundedContinuous
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
public import TauCeti.MeasureTheory.Function.Lp.Indicator

/-!
# Generalized Hyperbolicity and Proposition 3 (Section 4, Part 3)

This module formalizes the generalized hyperbolicity definitions and Proposition 3 from the end of
Section 4 (`\label{sec4}`, `main.tex:914-1024`) of K. Lee and C. A. Morales, *L-shadowing lemma
for the Cauchy equation* (`arXiv:2406.03951v1`):

* **Generalized hyperbolicity (`main.tex:914-949`)**:
  - `IsGeneralizedHyperbolicOperator` (`main.tex:917-925`),
    `IsGeneralizedHyperbolicSemigroupLiteral` (literal text of Definition 5, `main.tex:933-944`),
    and `IsGeneralizedHyperbolicSemigroup` (Definition 5 with the backward-preimage expansion
    condition on $N$ verified in `main.tex:998-1007` and `\cite{bcdmp,cgp}`), together with
    `IsHyperbolicSemigroup.isGeneralizedHyperbolicSemigroup` (`main.tex:948`) and
    `IsHyperbolicSemigroup.isGeneralizedHyperbolicSemigroupLiteral`.
  - Case-1 discrepancy refutations for `README.md#formalization-notes`:
    `isHyperbolicSemigroup_of_isGeneralizedHyperbolicSemigroupLiteral`,
    `not_exists_isGeneralizedHyperbolicSemigroupLiteral_not_hyperbolic`,
    `not_isGeneralizedHyperbolicSemigroupLiteral_weightedShiftSemigroup`, and
    `not_literal_lower_bound_on_N_of_tendsto_zero` (proving that the literal forward bound
    $\|T(t) x\| \ge K^{-1} e^{t\lambda} \|x\|$ on $N$ in `main.tex:940` forces forward invariance
    $T(t) N \subseteq N$, collapses literal Definition 5 to hyperbolicity on every complex Banach
    space, and refutes literal Proposition 3 universally), plus
    `weightedShift_literal_exp_abs_counterexample` (refuting the literal weight sign
    $w(x) = e^{|x|}$ in `main.tex:959`).
* **Proposition 3 (`main.tex:954-1019`)**:
  - The weighted shift $C_0$-semigroup $(T(t) u)(x) = \frac{w(x)}{w(x+t)} u(x+t)$ with
    $w(x) = e^{-|x|}$ on $L^2(\mathbb{R}) = \mathrm{Lp}\ \mathbb{C}\ 2\ \mathrm{volume}$:
    `weightedShiftSemigroup`, `weightedShiftM`, `weightedShiftN`,
    `isCompl_weightedShiftM_weightedShiftN`, `norm_weightedShiftSemigroup_on_M`,
    `norm_weightedShiftInv_on_N`, `weightedShiftSemigroup_isGeneralizedHyperbolicSemigroup`,
    `not_isHyperbolicSemigroup_weightedShiftSemigroup`, and
    `proposition_generalizedHyperbolic_not_hyperbolic`.

All proofs run under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric NormedSpace Set TauCeti.Semigroups
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Papers.arxiv_2406_03951

/-! ### Section 4.6: Generalized hyperbolicity (`main.tex:917-949`) -/

section GeneralizedHyperbolicityDefs

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma isClosed_and_isCompl_range_ker_of_isIdempotentElem
    (P : X →L[ℝ] X) (hP : IsIdempotentElem P) :
    IsClosed (LinearMap.range P.toLinearMap : Set X) ∧
      IsClosed (LinearMap.ker P.toLinearMap : Set X) ∧
      IsCompl (LinearMap.range P.toLinearMap) (LinearMap.ker P.toLinearMap) := by
  have hPP : ∀ x : X, P (P x) = P x := fun x ↦ by
    simpa only [mul_apply_eq_comp] using DFunLike.congr_fun hP.eq x
  have hrange_eq : (LinearMap.range P.toLinearMap : Set X) =
      (LinearMap.ker (1 - P).toLinearMap : Set X) := by
    ext x
    simp only [SetLike.mem_coe, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
      LinearMap.mem_ker, sub_apply, one_apply_eq_self, sub_eq_zero]
    exact ⟨by rintro ⟨y, rfl⟩; exact (hPP y).symm, fun hx ↦ ⟨x, hx.symm⟩⟩
  refine ⟨hrange_eq ▸ (1 - P).isClosed_ker, P.isClosed_ker,
    IsCompl.of_eq ?_ ?_⟩
  · rw [eq_bot_iff]
    rintro x ⟨⟨y, rfl⟩, hx_ker⟩
    rw [Submodule.mem_bot]
    change P y = 0
    change P (P y) = 0 at hx_ker
    rw [← hPP y]
    exact hx_ker
  · rw [eq_top_iff]
    intro x _
    have hsplit : x = P x + (x - P x) := (add_sub_cancel (P x) x).symm
    rw [hsplit]
    refine Submodule.add_mem_sup ⟨x, rfl⟩ ?_
    change P (x - P x) = 0
    rw [map_sub, hPP x, sub_self]

/-- A bounded linear operator `B : X →L[ℝ] X` on a Banach space `X` is **generalized hyperbolic**
(`main.tex:917-925`, Cirilo–Gollobit–Pujals \cite{cgp}, Bernardes et al. \cite{bcdmp}) if there
exist closed complementary subspaces `M, N` (`X = M ⊕ N`) and `K, lam > 0` such that `B(M) ⊆ M`,
`N ⊆ B(N)`, `‖B^n x‖ ≤ K e^{-n lam} ‖x‖` for all `x ∈ M, n ≥ 0`, and for every `y ∈ N` and `n ≥ 0`
there exists `x ∈ N` with `B^n x = y` and `‖x‖ ≤ K e^{-n lam} ‖y‖`. -/
def IsGeneralizedHyperbolicOperator (B : X →L[ℝ] X) : Prop :=
  ∃ (M N : Submodule ℝ X),
    IsClosed (M : Set X) ∧ IsClosed (N : Set X) ∧ IsCompl M N ∧
      (∀ x ∈ M, B x ∈ M) ∧ (∀ y ∈ N, ∃ x ∈ N, B x = y) ∧
      ∃ K > 0, ∃ lam > 0,
        (∀ (n : ℕ) (x : X), x ∈ M → ‖(B ^ n) x‖ ≤ K * Real.exp (-(n : ℝ) * lam) * ‖x‖) ∧
        (∀ (n : ℕ) (y : X), y ∈ N →
          ∃ x ∈ N, (B ^ n) x = y ∧ ‖x‖ ≤ K * Real.exp (-(n : ℝ) * lam) * ‖y‖)

theorem isGeneralizedHyperbolicOperator_def (B : X →L[ℝ] X) :
    IsGeneralizedHyperbolicOperator B =
      (∃ (M N : Submodule ℝ X),
        IsClosed (M : Set X) ∧ IsClosed (N : Set X) ∧ IsCompl M N ∧
          (∀ x ∈ M, B x ∈ M) ∧ (∀ y ∈ N, ∃ x ∈ N, B x = y) ∧
          ∃ K > 0, ∃ lam > 0,
            (∀ (n : ℕ) (x : X), x ∈ M → ‖(B ^ n) x‖ ≤ K * Real.exp (-(n : ℝ) * lam) * ‖x‖) ∧
            (∀ (n : ℕ) (y : X), y ∈ N →
              ∃ x ∈ N, (B ^ n) x = y ∧ ‖x‖ ≤ K * Real.exp (-(n : ℝ) * lam) * ‖y‖)) := by rfl

@[simp, grind =]
theorem isGeneralizedHyperbolicOperator_iff {B : X →L[ℝ] X} :
    IsGeneralizedHyperbolicOperator B ↔
      ∃ (M N : Submodule ℝ X),
        IsClosed (M : Set X) ∧ IsClosed (N : Set X) ∧ IsCompl M N ∧
          (∀ x ∈ M, B x ∈ M) ∧ (∀ y ∈ N, ∃ x ∈ N, B x = y) ∧
          ∃ K > 0, ∃ lam > 0,
            (∀ (n : ℕ) (x : X), x ∈ M → ‖(B ^ n) x‖ ≤ K * Real.exp (-(n : ℝ) * lam) * ‖x‖) ∧
            (∀ (n : ℕ) (y : X), y ∈ N →
              ∃ x ∈ N, (B ^ n) x = y ∧ ‖x‖ ≤ K * Real.exp (-(n : ℝ) * lam) * ‖y‖) := by
  rw [isGeneralizedHyperbolicOperator_def]

/-- **Definition 5 (`main.tex:933-944`, with backward-preimage expansion on $N$ as verified in
`main.tex:998-1007`)**: a $C_0$-semigroup `S` on a Banach space `X` is **generalized hyperbolic**
if there exist closed complementary subspaces `M, N` (`X = M ⊕ N`) and `K, lam > 0` such that
for all `t ≥ 0`:
* `S(t)(M) ⊆ M` and `N ⊆ S(t)(N)`,
* `‖S(t) x‖ ≤ K e^{-t lam} ‖x‖` for all `x ∈ M`, and
* for every `y ∈ N`, there exists `x ∈ N` such that `S(t) x = y` and
  `‖x‖ ≤ K e^{-t lam} ‖y‖` (i.e. `‖S(t) x‖ ≥ K⁻¹ e^{t lam} ‖x‖` along the backward orbit in `N`,
  matching `‖T(t)⁻¹ u‖ = e^{-t} ‖u‖` for `u ∈ N` in `main.tex:1007`). -/
def IsGeneralizedHyperbolicSemigroup (S : StronglyContinuousSemigroup X) : Prop :=
  ∃ (M N : Submodule ℝ X),
    IsClosed (M : Set X) ∧ IsClosed (N : Set X) ∧ IsCompl M N ∧
      (∀ (t : ℝ≥0) (x : X), x ∈ M → S t x ∈ M) ∧
      ∃ K > 0, ∃ lam > 0,
        (∀ (t : ℝ≥0) (x : X), x ∈ M → ‖S t x‖ ≤ K * Real.exp (-(t : ℝ) * lam) * ‖x‖) ∧
        (∀ (t : ℝ≥0) (y : X), y ∈ N →
          ∃ x ∈ N, S t x = y ∧ ‖x‖ ≤ K * Real.exp (-(t : ℝ) * lam) * ‖y‖)

theorem isGeneralizedHyperbolicSemigroup_def (S : StronglyContinuousSemigroup X) :
    IsGeneralizedHyperbolicSemigroup S =
      (∃ (M N : Submodule ℝ X),
        IsClosed (M : Set X) ∧ IsClosed (N : Set X) ∧ IsCompl M N ∧
          (∀ (t : ℝ≥0) (x : X), x ∈ M → S t x ∈ M) ∧
          ∃ K > 0, ∃ lam > 0,
            (∀ (t : ℝ≥0) (x : X), x ∈ M → ‖S t x‖ ≤ K * Real.exp (-(t : ℝ) * lam) * ‖x‖) ∧
            (∀ (t : ℝ≥0) (y : X), y ∈ N →
              ∃ x ∈ N, S t x = y ∧ ‖x‖ ≤ K * Real.exp (-(t : ℝ) * lam) * ‖y‖)) := by rfl

@[simp, grind =]
theorem isGeneralizedHyperbolicSemigroup_iff {S : StronglyContinuousSemigroup X} :
    IsGeneralizedHyperbolicSemigroup S ↔
      ∃ (M N : Submodule ℝ X),
        IsClosed (M : Set X) ∧ IsClosed (N : Set X) ∧ IsCompl M N ∧
          (∀ (t : ℝ≥0) (x : X), x ∈ M → S t x ∈ M) ∧
          ∃ K > 0, ∃ lam > 0,
            (∀ (t : ℝ≥0) (x : X), x ∈ M → ‖S t x‖ ≤ K * Real.exp (-(t : ℝ) * lam) * ‖x‖) ∧
            (∀ (t : ℝ≥0) (y : X), y ∈ N →
              ∃ x ∈ N, S t x = y ∧ ‖x‖ ≤ K * Real.exp (-(t : ℝ) * lam) * ‖y‖) := by
  rw [isGeneralizedHyperbolicSemigroup_def]

/-- Literal text of Definition 5 (`main.tex:933-944`), where line 940 states the forward lower
bound `‖S(t) x‖ ≥ K⁻¹ e^{t lam} ‖x‖` for all `x ∈ N` and `t ≥ 0`. -/
def IsGeneralizedHyperbolicSemigroupLiteral (S : StronglyContinuousSemigroup X) : Prop :=
  ∃ (M N : Submodule ℝ X),
    IsClosed (M : Set X) ∧ IsClosed (N : Set X) ∧ IsCompl M N ∧
      (∀ (t : ℝ≥0) (x : X), x ∈ M → S t x ∈ M) ∧
      (∀ (t : ℝ≥0) (y : X), y ∈ N → ∃ x ∈ N, S t x = y) ∧
      ∃ K > 0, ∃ lam > 0,
        (∀ (t : ℝ≥0) (x : X), x ∈ M → ‖S t x‖ ≤ K * Real.exp (-(t : ℝ) * lam) * ‖x‖) ∧
        (∀ (t : ℝ≥0) (x : X), x ∈ N → K⁻¹ * Real.exp ((t : ℝ) * lam) * ‖x‖ ≤ ‖S t x‖)

theorem isGeneralizedHyperbolicSemigroupLiteral_def (S : StronglyContinuousSemigroup X) :
    IsGeneralizedHyperbolicSemigroupLiteral S =
      (∃ (M N : Submodule ℝ X),
        IsClosed (M : Set X) ∧ IsClosed (N : Set X) ∧ IsCompl M N ∧
          (∀ (t : ℝ≥0) (x : X), x ∈ M → S t x ∈ M) ∧
          (∀ (t : ℝ≥0) (y : X), y ∈ N → ∃ x ∈ N, S t x = y) ∧
          ∃ K > 0, ∃ lam > 0,
            (∀ (t : ℝ≥0) (x : X), x ∈ M → ‖S t x‖ ≤ K * Real.exp (-(t : ℝ) * lam) * ‖x‖) ∧
            (∀ (t : ℝ≥0) (x : X), x ∈ N →
              K⁻¹ * Real.exp ((t : ℝ) * lam) * ‖x‖ ≤ ‖S t x‖)) := by rfl

/-- **Case-1 discrepancy refutation (`main.tex:940` vs `main.tex:1013-1017`,
`README.md#formalization-notes`)**:
no nonzero vector `u : X` can simultaneously satisfy `S(t) u → 0` as `t → ∞` (used in
`main.tex:1013-1017` for a compactly supported `0 ≠ u ∈ N`) and the literal forward lower bound
`K⁻¹ e^{t lam} ‖u‖ ≤ ‖S(t) u‖` for all `t ≥ 0` with `K > 0, lam > 0`. -/
theorem not_literal_lower_bound_on_N_of_tendsto_zero
    (S : StronglyContinuousSemigroup X) {u : X} (hu : u ≠ 0)
    (htend : Tendsto (fun t : ℝ≥0 ↦ S t u) atTop (𝓝 0))
    {K lam : ℝ} (hK : 0 < K) (hlam : 0 < lam) :
    ¬ (∀ t : ℝ≥0, K⁻¹ * Real.exp ((t : ℝ) * lam) * ‖u‖ ≤ ‖S t u‖) := by
  intro hlow
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have h0_pos : 0 < K⁻¹ * ‖u‖ := mul_pos (inv_pos.mpr hK) hu_pos
  have hnorm_tend : Tendsto (fun t : ℝ≥0 ↦ ‖S t u‖) atTop (𝓝 0) := by
    simpa using htend.norm
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hnorm_tend (K⁻¹ * ‖u‖) h0_pos
  have h1 := hT T le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
  have h2 := hlow T
  have hexp : 1 ≤ Real.exp ((T : ℝ) * lam) :=
    Real.one_le_exp (mul_nonneg T.coe_nonneg hlam.le)
  have h3 : K⁻¹ * ‖u‖ ≤ K⁻¹ * Real.exp ((T : ℝ) * lam) * ‖u‖ := by
    calc K⁻¹ * ‖u‖ = K⁻¹ * 1 * ‖u‖ := by ring
      _ ≤ K⁻¹ * Real.exp ((T : ℝ) * lam) * ‖u‖ := by gcongr
  linarith

/-- **Every hyperbolic Cauchy problem is generalized hyperbolic (`main.tex:948`)**. -/
theorem IsHyperbolicSemigroup.isGeneralizedHyperbolicSemigroup
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
    {S : StronglyContinuousSemigroup Z} {hS : S.IsComplexLinear}
    (hHyp : IsHyperbolicSemigroup S hS) :
    IsGeneralizedHyperbolicSemigroup S := by
  have hdich : S.HasExponentialDichotomy hS := by
    have hHyp' := hHyp; rwa [isHyperbolicSemigroup_iff_hasExponentialDichotomy] at hHyp'
  obtain ⟨P, hP, K, hK_pos, lam, hlam_pos, hcomm, hstab, hunstab⟩ := hdich
  let P_R : Z →L[ℝ] Z := P.restrictScalars ℝ
  have hPR_idem : IsIdempotentElem P_R := by
    ext x
    simpa [P_R, mul_apply_eq_comp] using DFunLike.congr_fun hP.eq x
  obtain ⟨hM_closed, hN_closed, hCompl⟩ :=
    isClosed_and_isCompl_range_ker_of_isIdempotentElem P_R hPR_idem
  let M : Submodule ℝ Z := LinearMap.range P_R.toLinearMap
  let N : Submodule ℝ Z := LinearMap.ker P_R.toLinearMap
  refine ⟨M, N, hM_closed, hN_closed, hCompl, fun t x hx ↦ ?_,
    K, hK_pos, lam, hlam_pos, fun t x hx ↦ ?_, fun t y hy ↦ ?_⟩
  · rcases hx with ⟨y, rfl⟩
    refine ⟨S t y, ?_⟩
    have hc := DFunLike.congr_fun (hcomm t) y
    simpa [P_R, mul_apply_eq_comp, S.complexLinearOperator_apply hS] using hc.symm
  · simpa [mul_comm (t : ℝ) lam] using hstab t ⟨x, hx⟩
  · obtain ⟨et, het_apply, het_symm⟩ := hunstab t
    let y' : LinearMap.ker P.toLinearMap := ⟨y, hy⟩
    refine ⟨(et.symm y' : Z), (et.symm y').2, ?_, ?_⟩
    · have h1 := het_apply (et.symm y')
      rw [et.apply_symm_apply] at h1
      exact h1.symm
    · simpa [mul_comm (t : ℝ) lam] using het_symm y'

/-- Because the unstable subspace `N = ker P` of a hyperbolic semigroup is forward invariant as well
as backward invariant under `S(t)`, every hyperbolic semigroup also satisfies the literal forward
bound `IsGeneralizedHyperbolicSemigroupLiteral` (`main.tex:948`). -/
theorem IsHyperbolicSemigroup.isGeneralizedHyperbolicSemigroupLiteral
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
    {S : StronglyContinuousSemigroup Z} {hS : S.IsComplexLinear}
    (hHyp : IsHyperbolicSemigroup S hS) :
    IsGeneralizedHyperbolicSemigroupLiteral S := by
  have hdich : S.HasExponentialDichotomy hS := by
    have hHyp' := hHyp; rwa [isHyperbolicSemigroup_iff_hasExponentialDichotomy] at hHyp'
  obtain ⟨P, hP, K, hK_pos, lam, hlam_pos, hcomm, hstab, hunstab⟩ := hdich
  let P_R : Z →L[ℝ] Z := P.restrictScalars ℝ
  have hPR_idem : IsIdempotentElem P_R := by
    ext x
    simpa [P_R, mul_apply_eq_comp] using DFunLike.congr_fun hP.eq x
  obtain ⟨hM_closed, hN_closed, hCompl⟩ :=
    isClosed_and_isCompl_range_ker_of_isIdempotentElem P_R hPR_idem
  let M : Submodule ℝ Z := LinearMap.range P_R.toLinearMap
  let N : Submodule ℝ Z := LinearMap.ker P_R.toLinearMap
  refine ⟨M, N, hM_closed, hN_closed, hCompl,
    fun t x hx ↦ ?_, fun t y hy ↦ ?_, K, hK_pos, lam, hlam_pos, fun t x hx ↦ ?_, fun t x hx ↦ ?_⟩
  · rcases hx with ⟨y, rfl⟩
    refine ⟨S t y, ?_⟩
    simpa [P_R, mul_apply_eq_comp, S.complexLinearOperator_apply hS]
      using (DFunLike.congr_fun (hcomm t) y).symm
  · obtain ⟨et, het_apply, _⟩ := hunstab t
    let y' : LinearMap.ker P.toLinearMap := ⟨y, hy⟩
    refine ⟨(et.symm y' : Z), (et.symm y').2, ?_⟩
    have h1 := het_apply (et.symm y')
    rw [et.apply_symm_apply] at h1
    exact h1.symm
  · simpa [mul_comm (t : ℝ) lam] using hstab t ⟨x, hx⟩
  · obtain ⟨et, het_apply, het_symm⟩ := hunstab t
    let x' : LinearMap.ker P.toLinearMap := ⟨x, hx⟩
    have hsymm := het_symm (et x')
    rw [et.symm_apply_apply] at hsymm
    have hnorm_et : ‖et x'‖ = ‖S t x‖ := by
      rw [← Submodule.norm_coe (et x'), het_apply x']
    rw [hnorm_et] at hsymm
    change ‖x‖ ≤ K * Real.exp (-lam * (t : ℝ)) * ‖S t x‖ at hsymm
    have hpos : 0 < K * Real.exp (-lam * (t : ℝ)) := mul_pos hK_pos (Real.exp_pos _)
    have h1 : (K * Real.exp (-lam * (t : ℝ)))⁻¹ * ‖x‖ ≤ ‖S t x‖ :=
      (inv_mul_le_iff₀ hpos).mpr hsymm
    have h2 : K⁻¹ * Real.exp ((t : ℝ) * lam) = (K * Real.exp (-lam * (t : ℝ)))⁻¹ := by
      rw [mul_inv, ← Real.exp_neg]
      congr 2; ring
    rwa [h2]

/-- **Case-1 universal disproof of literal Definition 5 (`main.tex:933-944`,
`README.md#formalization-notes`)**: on
any complex Banach space `Z`, a complex-linear $C_0$-semigroup `S` satisfying the literal forward
lower bound `IsGeneralizedHyperbolicSemigroupLiteral S` (`‖S(t) x‖ ≥ K⁻¹ e^{t lam} ‖x‖` for all
`x ∈ N` and `t ≥ 0`) necessarily leaves `N` forward invariant (`S(t) N ⊆ N`), forces both `M` and
`N` to be closed $\mathbb{C}$-subspaces, and therefore implies `IsHyperbolicSemigroup S hS`.
Consequently, literal Definition 5 collapses to ordinary hyperbolicity and literal Proposition 3
is universally false. -/
theorem isHyperbolicSemigroup_of_isGeneralizedHyperbolicSemigroupLiteral
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
    {S : StronglyContinuousSemigroup Z} {hS : S.IsComplexLinear}
    (hLit : IsGeneralizedHyperbolicSemigroupLiteral S) :
    IsHyperbolicSemigroup S hS := by
  obtain ⟨M, N, hM_closed, hN_closed, hCompl, hM_inv, hN_surj, K, hK, lam, hlam,
    hM_bound, hN_bound⟩ := hLit
  have hcoe_atTop : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hexp_tend : Tendsto (fun t : ℝ≥0 ↦ Real.exp (-(t : ℝ) * lam)) atTop (𝓝 0) := by
    have hneg : Tendsto (fun t : ℝ≥0 ↦ (-lam) * (t : ℝ)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam) hcoe_atTop
    exact Real.tendsto_exp_atBot.comp (hneg.congr fun t ↦ by ring)
  have hM_tend : ∀ m ∈ M, Tendsto (fun t : ℝ≥0 ↦ S t m) atTop (𝓝 0) := by
    intro m hm
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ hM_bound t m hm) ?_
    simpa [mul_assoc] using (hexp_tend.const_mul K).mul_const ‖m‖
  let P_R : Z →L[ℝ] Z := closedComplProjection M N hCompl hM_closed hN_closed
  have hPR_mem : ∀ z : Z, P_R z ∈ M := closedComplProjection_mem M N hCompl hM_closed hN_closed
  have hPR_sub_mem : ∀ z : Z, z - P_R z ∈ N := fun z ↦ by
    dsimp only [P_R]
    rw [closedComplProjection_apply, ← M.projection_eq_self_sub_projection hCompl z]
    exact N.projection_apply_mem hCompl.symm z
  -- Step 1: S(t) maps N into N (main.tex:940 forces forward invariance of N).
  have hN_inv : ∀ (t : ℝ≥0) (x : Z), x ∈ N → S t x ∈ N := by
    intro t x hx
    let m : Z := P_R (S t x)
    let n : Z := S t x - m
    have hm : m ∈ M := hPR_mem (S t x)
    have hn : n ∈ N := hPR_sub_mem (S t x)
    obtain ⟨x₁, hx₁, hx₁_eq⟩ := hN_surj t n hn
    let z : Z := x - x₁
    have hzN : z ∈ N := N.sub_mem hx hx₁
    have hStz : S t z = m := by
      dsimp only [z]
      rw [map_sub, hx₁_eq]
      dsimp only [n]
      abel
    have hz_tend : Tendsto (fun r : ℝ≥0 ↦ S r z) atTop (𝓝 0) := by
      have hshift : Tendsto (fun r : ℝ≥0 ↦ S (r - t) m) atTop (𝓝 0) :=
        (hM_tend m hm).comp (tendsto_atTop_atTop.mpr fun b ↦
          ⟨b + t, fun r hr ↦ le_tsub_of_add_le_right hr⟩)
      refine hshift.congr' ((eventually_ge_atTop t).mono fun r hr ↦ ?_)
      have hrt : (r - t) + t = r := tsub_add_cancel_of_le hr
      rw [← hStz, ← S.map_add_apply (r - t) t z, hrt]
    have hz0 : z = 0 := by
      by_contra hz_ne
      exact not_literal_lower_bound_on_N_of_tendsto_zero S hz_ne hz_tend hK hlam
        (fun r ↦ hN_bound r z hzN)
    have hm0 : m = 0 := by rw [← hStz, hz0, map_zero]
    have hEq : S t x = n := by dsimp only [n]; rw [hm0, sub_zero]
    rwa [hEq]
  -- Step 2: P_R commutes with S(t) for all t ≥ 0.
  have hPR_comm : ∀ (t : ℝ≥0) (z : Z), P_R (S t z) = S t (P_R z) := fun t z ↦
    closedComplProjection_comm_of_invariant M N hCompl hM_closed hN_closed
      (S t).toLinearMap (fun x hx ↦ hM_inv t x hx) (fun x hx ↦ hN_inv t x hx) z
  -- Step 3: Both M and N are closed under ℂ-scalar multiplication.
  have hM_smul : ∀ (c : ℂ) (x : Z), x ∈ M → c • x ∈ M := by
    intro c x hx
    have hcx_tend : Tendsto (fun t : ℝ≥0 ↦ S t (c • x)) atTop (𝓝 0) := by
      have h1 : (fun t : ℝ≥0 ↦ S t (c • x)) = fun t : ℝ≥0 ↦ c • S t x := by
        ext t; exact (S.isComplexLinear_iff.mp hS) t c x
      rw [h1]
      simpa using (hM_tend x hx).const_smul c
    let n : Z := c • x - P_R (c • x)
    have hnN : n ∈ N := hPR_sub_mem (c • x)
    have hn_tend : Tendsto (fun t : ℝ≥0 ↦ S t n) atTop (𝓝 0) := by
      have h1 : (fun t : ℝ≥0 ↦ S t n) = fun t : ℝ≥0 ↦ S t (c • x) - S t (P_R (c • x)) := by
        ext t; exact map_sub (S t) (c • x) (P_R (c • x))
      rw [h1]
      simpa using hcx_tend.sub (hM_tend (P_R (c • x)) (hPR_mem (c • x)))
    have hn0 : n = 0 := by
      by_contra hn_ne
      exact not_literal_lower_bound_on_N_of_tendsto_zero S hn_ne hn_tend hK hlam
        (fun t ↦ hN_bound t n hnN)
    have hEq : c • x = P_R (c • x) := sub_eq_zero.mp hn0
    rw [hEq]
    exact hPR_mem (c • x)
  have hN_inv_bound : ∀ (t : ℝ≥0) (x : Z), x ∈ N →
      ‖x‖ ≤ K * Real.exp (-(t : ℝ) * lam) * ‖S t x‖ := by
    intro t x hx
    have hlow := hN_bound t x hx
    have hpos : 0 < K * Real.exp (-(t : ℝ) * lam) := mul_pos hK (Real.exp_pos _)
    have h1 := mul_le_mul_of_nonneg_left hlow hpos.le
    have hmul : K * Real.exp (-(t : ℝ) * lam) * (K⁻¹ * Real.exp ((t : ℝ) * lam) * ‖x‖) =
        ‖x‖ := by
      have h2 : Real.exp (-(t : ℝ) * lam) * Real.exp ((t : ℝ) * lam) = 1 := by
        rw [← Real.exp_add]
        have : -(t : ℝ) * lam + (t : ℝ) * lam = 0 := by ring
        rw [this, Real.exp_zero]
      calc K * Real.exp (-(t : ℝ) * lam) * (K⁻¹ * Real.exp ((t : ℝ) * lam) * ‖x‖)
          = (K * K⁻¹) * (Real.exp (-(t : ℝ) * lam) * Real.exp ((t : ℝ) * lam)) * ‖x‖ := by ring
        _ = 1 * 1 * ‖x‖ := by rw [mul_inv_cancel₀ hK.ne', h2]
        _ = ‖x‖ := by ring
    linarith
  have hN_smul : ∀ (c : ℂ) (x : Z), x ∈ N → c • x ∈ N := by
    intro c x hx
    let m : Z := P_R (c • x)
    have hm_le : ∀ t : ℝ≥0,
        ‖m‖ ≤ K * Real.exp (-(t : ℝ) * lam) *
          (‖P_R‖ * ‖c‖ * (K * Real.exp (-(t : ℝ) * lam) * ‖x‖)) := by
      intro t
      obtain ⟨xt, hxtN, hxt_eq⟩ := hN_surj t x hx
      have hSt_cxt : S t (c • xt) = c • x := by
        rw [(S.isComplexLinear_iff.mp hS) t c xt, hxt_eq]
      have hm_eq : m = S t (P_R (c • xt)) := by
        dsimp only [m]
        rw [← hSt_cxt, hPR_comm t (c • xt)]
      calc ‖m‖ = ‖S t (P_R (c • xt))‖ := congrArg norm hm_eq
        _ ≤ K * Real.exp (-(t : ℝ) * lam) * ‖P_R (c • xt)‖ := hM_bound t _ (hPR_mem _)
        _ ≤ K * Real.exp (-(t : ℝ) * lam) * (‖P_R‖ * ‖c • xt‖) := by
            gcongr
            exact P_R.le_opNorm _
        _ = K * Real.exp (-(t : ℝ) * lam) * (‖P_R‖ * (‖c‖ * ‖xt‖)) := by rw [norm_smul]
        _ ≤ K * Real.exp (-(t : ℝ) * lam) *
              (‖P_R‖ * (‖c‖ * (K * Real.exp (-(t : ℝ) * lam) * ‖x‖))) := by
            gcongr
            simpa [hxt_eq] using hN_inv_bound t xt hxtN
        _ = K * Real.exp (-(t : ℝ) * lam) *
              (‖P_R‖ * ‖c‖ * (K * Real.exp (-(t : ℝ) * lam) * ‖x‖)) := by ring
    have hrhs_tend : Tendsto (fun t : ℝ≥0 ↦
        K * Real.exp (-(t : ℝ) * lam) *
          (‖P_R‖ * ‖c‖ * (K * Real.exp (-(t : ℝ) * lam) * ‖x‖))) atTop (𝓝 0) := by
      have h1 := (hexp_tend.const_mul K).mul_const ‖x‖
      have h2 := (h1.const_mul (‖P_R‖ * ‖c‖))
      have h3 := (hexp_tend.const_mul K).mul h2
      simpa using h3
    have hm_norm_le : ‖m‖ ≤ 0 :=
      ge_of_tendsto' hrhs_tend hm_le
    have hm0 : m = 0 := norm_le_zero_iff.mp hm_norm_le
    have hEq : c • x = c • x - P_R (c • x) := by dsimp only [m] at hm0; rw [hm0, sub_zero]
    rw [hEq]
    exact hPR_sub_mem (c • x)
  -- Step 4: Promote P_R to a continuous ℂ-linear idempotent projection P_C.
  have hPR_smul : ∀ (c : ℂ) (z : Z), P_R (c • z) = c • P_R z := by
    intro c z
    have hz_split : z = P_R z + (z - P_R z) := (add_sub_cancel (P_R z) z).symm
    conv_lhs => rw [hz_split, smul_add, map_add]
    rw [closedComplProjection_eq_self_of_mem M N hCompl hM_closed hN_closed
        (hM_smul c (P_R z) (hPR_mem z)),
      closedComplProjection_eq_zero_of_mem_right M N hCompl hM_closed hN_closed
        (hN_smul c (z - P_R z) (hPR_sub_mem z)),
      add_zero]
  let P_C : Z →L[ℂ] Z :=
    LinearMap.mkContinuous
      { toFun := P_R
        map_add' := P_R.map_add
        map_smul' := hPR_smul }
      ‖P_R‖ (fun z ↦ P_R.le_opNorm z)
  have hPC_idem : IsIdempotentElem P_C := by
    ext z
    change P_R (P_R z) = P_R z
    exact closedComplProjection_eq_self_of_mem M N hCompl hM_closed hN_closed (hPR_mem z)
  have hPC_comm : ∀ t : ℝ≥0,
      S.complexLinearOperator hS t * P_C = P_C * S.complexLinearOperator hS t := by
    intro t
    ext z
    simp only [mul_apply_eq_comp, S.complexLinearOperator_apply hS]
    exact (hPR_comm t z).symm
  have hrange_PC : ∀ z : Z, z ∈ LinearMap.range P_C.toLinearMap → z ∈ M := by
    rintro z ⟨w, rfl⟩
    exact hPR_mem w
  have hker_PC_iff : ∀ z : Z, z ∈ LinearMap.ker P_C.toLinearMap ↔ z ∈ N := by
    intro z
    change P_R z = 0 ↔ z ∈ N
    constructor
    · intro hz0
      have : z = z - P_R z := by rw [hz0, sub_zero]
      rw [this]
      exact hPR_sub_mem z
    · exact closedComplProjection_eq_zero_of_mem_right M N hCompl hM_closed hN_closed
  -- Step 5: Assemble S.HasExponentialDichotomy hS and conclude IsHyperbolicSemigroup S hS.
  rw [isHyperbolicSemigroup_iff_hasExponentialDichotomy]
  refine ⟨P_C, hPC_idem, K, hK, lam, hlam, hPC_comm, fun t x ↦ ?_, fun t ↦ ?_⟩
  · simpa [mul_comm (t : ℝ) lam] using hM_bound t x.1 (hrange_PC x.1 x.2)
  · let K₀ := LinearMap.ker P_C.toLinearMap
    let fwdLin : K₀ →ₗ[ℂ] K₀ :=
      { toFun := fun x ↦ ⟨S t x.1, (hker_PC_iff _).mpr (hN_inv t x.1 ((hker_PC_iff x.1).mp x.2))⟩
        map_add' := fun x y ↦ Subtype.ext (map_add (S t) x.1 y.1)
        map_smul' := fun c x ↦ Subtype.ext ((S.isComplexLinear_iff.mp hS) t c x.1) }
    have hfwd_inj : Function.Injective fwdLin := by
      intro x y hxy
      have hsub : S t (x.1 - y.1) = 0 := by
        rw [map_sub]
        exact sub_eq_zero.mpr (congrArg Subtype.val hxy)
      have hxyN : x.1 - y.1 ∈ N :=
        N.sub_mem ((hker_PC_iff x.1).mp x.2) ((hker_PC_iff y.1).mp y.2)
      have hnorm0 : ‖x.1 - y.1‖ ≤ 0 := by
        simpa [hsub] using hN_inv_bound t (x.1 - y.1) hxyN
      exact Subtype.ext (sub_eq_zero.mp (norm_le_zero_iff.mp hnorm0))
    have hfwd_surj : Function.Surjective fwdLin := by
      intro y
      obtain ⟨x, hxN, hx_eq⟩ := hN_surj t y.1 ((hker_PC_iff y.1).mp y.2)
      exact ⟨⟨x, (hker_PC_iff x).mpr hxN⟩, Subtype.ext hx_eq⟩
    let eLin : K₀ ≃ₗ[ℂ] K₀ := LinearEquiv.ofBijective fwdLin ⟨hfwd_inj, hfwd_surj⟩
    have hfwd_cont : Continuous eLin :=
      ((S t).continuous.comp continuous_subtype_val).subtype_mk _
    have hbwd_bound : ∀ y : K₀, ‖eLin.symm y‖ ≤ K * Real.exp (-lam * (t : ℝ)) * ‖y‖ := by
      intro y
      have hsymm_eq : S t (eLin.symm y).1 = y.1 := congrArg Subtype.val (eLin.apply_symm_apply y)
      simpa [hsymm_eq, mul_comm (t : ℝ) lam] using
        hN_inv_bound t (eLin.symm y).1 ((hker_PC_iff _).mp (eLin.symm y).2)
    let bwdCLM : K₀ →L[ℂ] K₀ :=
      LinearMap.mkContinuous eLin.symm.toLinearMap (K * Real.exp (-lam * (t : ℝ))) hbwd_bound
    let et : K₀ ≃L[ℂ] K₀ :=
      { eLin with
        continuous_toFun := hfwd_cont
        continuous_invFun := bwdCLM.continuous }
    exact ⟨et, fun _ ↦ rfl, hbwd_bound⟩

/-- **Case-1 universal refutation of literal Proposition 3 (`main.tex:933-956`,
`README.md#formalization-notes`)**:
no complex-linear $C_0$-semigroup on any complex Banach space `Z` can satisfy literal Definition 5
(`IsGeneralizedHyperbolicSemigroupLiteral S`) while failing to be hyperbolic. -/
theorem not_exists_isGeneralizedHyperbolicSemigroupLiteral_not_hyperbolic
    (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z] :
    ¬ ∃ (S : StronglyContinuousSemigroup Z) (hS : S.IsComplexLinear),
      IsGeneralizedHyperbolicSemigroupLiteral S ∧ ¬ IsHyperbolicSemigroup S hS := by
  rintro ⟨S, hS, hLit, hNotHyp⟩
  exact hNotHyp (isHyperbolicSemigroup_of_isGeneralizedHyperbolicSemigroupLiteral hLit)

end GeneralizedHyperbolicityDefs

/-! ### Section 4.7: Proposition 3 — Generalized hyperbolic but not hyperbolic (`main.tex:954`) -/

section WeightedShiftProposition3

attribute [local instance 10000] NormedSpace.complexToReal

/-- **Case-1 discrepancy refutation for the literal weight sign $w(x) = e^{+|x|}$
(`main.tex:959, 1001-1006`, `README.md#formalization-notes`)**: for $w_{\mathrm{lit}}(x) = e^{|x|}$,
on the negative
half-line $x < -t < 0$ (where $u(x + t)$ is supported when $u \in M$ is supported on
$(-\infty, 0]$), the ratio $w_{\mathrm{lit}}(x) / w_{\mathrm{lit}}(x + t)$ equals $e^{+t} > 1$
rather than $e^{-t} < 1$, whereas $w(x) = e^{-|x|}$ gives $w(x) / w(x + t) = e^{-t}$. -/
theorem weightedShift_literal_exp_abs_counterexample
    {x t : ℝ} (ht : 0 < t) (hx : x + t ≤ 0) :
    Real.exp |x| / Real.exp |x + t| = Real.exp t ∧
      Real.exp t ≠ Real.exp (-t) ∧
      Real.exp (-|x|) / Real.exp (-|x + t|) = Real.exp (-t) := by
  have hx_nonpos : x ≤ 0 := by linarith
  rw [abs_of_nonpos hx_nonpos, abs_of_nonpos hx, ← Real.exp_sub, ← Real.exp_sub]
  have h1 : -x - -(x + t) = t := by ring
  have h2 : -(-x) - -(-(x + t)) = -t := by ring
  rw [h1, h2]
  refine ⟨rfl, fun h ↦ ?_, rfl⟩
  have := Real.exp_injective h
  linarith

/-- The exponential weight $w(x) = e^{-|x|}$ on $\mathbb{R}$ (`main.tex:959, 1001-1007`) for which
$\frac{w(x)}{w(x+t)} = e^{-t}$ on $x + t \le 0$ ($t \ge 0$) and $\frac{w(x)}{w(x-t)} = e^{-t}$ on
$x - t \ge 0$ ($t \ge 0$). -/
def expWeight (x : ℝ) : ℝ :=
  Real.exp (-|x|)

@[simp]
theorem expWeight_pos (x : ℝ) : 0 < expWeight x :=
  Real.exp_pos _

theorem expWeight_div_expWeight_add (x t : ℝ) :
    expWeight x / expWeight (x + t) = Real.exp (|x + t| - |x|) := by
  dsimp [expWeight]
  rw [← Real.exp_sub]
  congr 1; ring

/-- For each shift `t : ℝ`, the bounded continuous weight-ratio function
$m_t(x) = \frac{w(x)}{w(x+t)} = e^{|x+t| - |x|} \in [e^{-|t|}, e^{|t|}]$ (`main.tex:970`), valued
in `ℂ`. -/
def weightRatioBCF (t : ℝ) : ℝ →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : ℝ ↦ (Real.exp (|x + t| - |x|) : ℂ))
    (by fun_prop)
    (Real.exp |t|)
    (fun x ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp]
      have h1 := abs_abs_sub_abs_le (x + t) x
      rw [add_sub_cancel_left] at h1
      exact (le_abs_self _).trans h1)

@[simp]
theorem weightRatioBCF_apply (t x : ℝ) :
    weightRatioBCF t x = (Real.exp (|x + t| - |x|) : ℂ) := by rfl

/-- The map `t ↦ weightRatioBCF t : ℝ → (ℝ →ᵇ ℂ)` is continuous in the supremum norm, because
$|(|x + t| - |x|) - (|x + s| - |x|)| = ||x + t| - |x + s|| \le |t - s|$ uniformly in
$x \in \mathbb{R}$. -/
theorem continuous_weightRatioBCF : Continuous weightRatioBCF := by
  rw [continuous_iff_continuousAt]
  intro s
  rw [Metric.continuousAt_iff]
  intro ε hε
  have huc : UniformContinuousOn Real.exp (Set.Icc (-(|s| + 1)) (|s| + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous Real.continuous_exp.continuousOn
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  refine ⟨min δ₀ 1, lt_min hδ₀_pos zero_lt_one, fun {t} hts ↦ ?_⟩
  have hts_δ₀ : dist t s < δ₀ := hts.trans_le (min_le_left _ _)
  have hts_one : dist t s < 1 := hts.trans_le (min_le_right _ _)
  have ht_abs : |t| ≤ |s| + 1 := by
    have h1 : |t| - |s| ≤ |t - s| := (le_abs_self _).trans (abs_abs_sub_abs_le t s)
    rw [← Real.dist_eq] at h1
    linarith
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le (half_pos hε).le).mpr fun x ↦ ?_)
    (half_lt_self hε)
  have hx_t : |x + t| - |x| ∈ Set.Icc (-(|s| + 1)) (|s| + 1) := by
    rw [Set.mem_Icc, ← abs_le]
    have h1 := abs_abs_sub_abs_le (x + t) x
    rw [add_sub_cancel_left] at h1
    exact h1.trans ht_abs
  have hx_s : |x + s| - |x| ∈ Set.Icc (-(|s| + 1)) (|s| + 1) := by
    rw [Set.mem_Icc, ← abs_le]
    have h1 := abs_abs_sub_abs_le (x + s) x
    rw [add_sub_cancel_left] at h1
    exact h1.trans (by linarith)
  have hdist_xs : dist (|x + t| - |x|) (|x + s| - |x|) < δ₀ := by
    rw [Real.dist_eq, sub_sub_sub_cancel_right]
    have h1 := abs_abs_sub_abs_le (x + t) (x + s)
    rw [add_sub_add_left_eq_sub, ← Real.dist_eq] at h1
    exact h1.trans_lt hts_δ₀
  have hexp := hδ₀ (|x + t| - |x|) hx_t (|x + s| - |x|) hx_s hdist_xs
  change ‖(Real.exp (|x + t| - |x|) : ℂ) - (Real.exp (|x + s| - |x|) : ℂ)‖ ≤ ε / 2
  rw [← Complex.ofReal_sub, Complex.norm_real, ← dist_eq_norm]
  exact hexp.le

/-- Continuous $\mathbb{C}$-linear multiplication on
$L^2(\mathbb{R}) = \mathrm{Lp}\ \mathbb{C}\ 2\ \mathrm{volume}$ by an
$L^\infty(\mathbb{R}, \mathbb{C})$ multiplier `m : Lp ℂ ∞ volume`. -/
def lpComplexMulCLM (m : Lp ℂ ∞ (volume : Measure ℝ)) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  ((ContinuousLinearMap.mul ℂ ℂ).holderL (volume : Measure ℝ) ∞ 2 2) m

theorem coeFn_lpComplexMulCLM (m : Lp ℂ ∞ (volume : Measure ℝ))
    (u : Lp ℂ 2 (volume : Measure ℝ)) :
    (lpComplexMulCLM m u : ℝ → ℂ) =ᵐ[volume] fun x ↦ m x * u x :=
  (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) m u

theorem continuous_lpComplexMulCLM :
    Continuous lpComplexMulCLM :=
  ((ContinuousLinearMap.mul ℂ ℂ).holderL (volume : Measure ℝ) ∞ 2 2).continuous

/-- Translation by `t : ℝ` on $L^2(\mathbb{R}) = \mathrm{Lp}\ \mathbb{C}\ 2\ \mathrm{volume}$ as a
$\mathbb{C}$-linear isometric equivalence `(shiftLpEquiv t u)(x) = u(x + t)`. -/
def shiftLpEquiv (t : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ (measurePreserving_add_right volume t)
    (measurePreserving_add_right volume (-t))
    (EventuallyEq.of_eq (funext fun x ↦ by simp))

theorem coeFn_shiftLpEquiv (t : ℝ) (u : Lp ℂ 2 (volume : Measure ℝ)) :
    (shiftLpEquiv t u : ℝ → ℂ) =ᵐ[volume] fun x ↦ u (x + t) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ _ _ _ u

theorem shiftLpEquiv_apply (t : ℝ) (u : Lp ℂ 2 (volume : Measure ℝ)) :
    shiftLpEquiv t u = Lp.compMeasurePreserving (· + t) (measurePreserving_add_right volume t) u :=
  Lp.compMeasurePreservingₗᵢEquiv_apply ℂ _ _ _ u

theorem norm_shiftLpEquiv (t : ℝ) (u : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖shiftLpEquiv t u‖ = ‖u‖ :=
  (shiftLpEquiv t).norm_map u

theorem continuous_shiftLpEquiv_apply (u : Lp ℂ 2 (volume : Measure ℝ)) :
    Continuous fun t : ℝ ↦ shiftLpEquiv t u := by
  let T : ℝ → C(ℝ, ℝ) := fun t ↦ ⟨(· + t), by fun_prop⟩
  have hT : Continuous T := ContinuousMap.continuous_of_continuous_uncurry T <| by
    dsimp only [T, Function.uncurry_apply_pair, ContinuousMap.coe_mk]
    fun_prop
  simp_rw [shiftLpEquiv_apply]
  exact continuous_const.compMeasurePreservingLp hT
    (fun t ↦ measurePreserving_add_right volume t) ENNReal.ofNat_ne_top

/-- The weighted shift operator $(T(t) u)(x) = \frac{w(x)}{w(x+t)} u(x + t)$ (`t : ℝ`) on
$L^2(\mathbb{R}) = \mathrm{Lp}\ \mathbb{C}\ 2\ \mathrm{volume}$ (`main.tex:970, 996`). -/
def weightedShiftOp (t : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  (lpComplexMulCLM (BoundedContinuousFunction.toLpTop volume ℂ (weightRatioBCF t))).comp
    (shiftLpEquiv t).toLinearIsometry.toContinuousLinearMap

theorem coeFn_weightedShiftOp (t : ℝ) (u : Lp ℂ 2 (volume : Measure ℝ)) :
    (weightedShiftOp t u : ℝ → ℂ) =ᵐ[volume]
      fun x ↦ Real.exp (|x + t| - |x|) • u (x + t) := by
  have hdef : weightedShiftOp t u =
      lpComplexMulCLM (BoundedContinuousFunction.toLpTop volume ℂ (weightRatioBCF t))
        (shiftLpEquiv t u) := rfl
  rw [hdef]
  have h1 := coeFn_lpComplexMulCLM
    (BoundedContinuousFunction.toLpTop volume ℂ (weightRatioBCF t)) (shiftLpEquiv t u)
  have h2 := BoundedContinuousFunction.coeFn_toLpTop (μ := volume) (𝕜 := ℂ) (weightRatioBCF t)
  have h3 := coeFn_shiftLpEquiv t u
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  rw [hx1, hx2, hx3, weightRatioBCF_apply, Complex.real_smul]

@[simp]
theorem weightedShiftOp_zero : weightedShiftOp 0 = 1 := by
  ext u : 1
  refine Lp.ext ?_
  filter_upwards [coeFn_weightedShiftOp 0 u] with x hx
  rw [hx, add_zero, sub_self, Real.exp_zero, one_smul, one_apply_eq_self]

theorem weightedShiftOp_add (s t : ℝ) :
    weightedShiftOp (s + t) = weightedShiftOp s * weightedShiftOp t := by
  ext u : 1
  refine Lp.ext ?_
  have h_lhs := coeFn_weightedShiftOp (s + t) u
  have h_s := coeFn_weightedShiftOp s (weightedShiftOp t u)
  have h_t := (measurePreserving_add_right volume s).quasiMeasurePreserving.ae_eq_comp
    (coeFn_weightedShiftOp t u)
  filter_upwards [h_lhs, h_s, h_t] with x h1 h2 h3
  dsimp only [Function.comp_apply] at h3
  change (weightedShiftOp (s + t) u : ℝ → ℂ) x =
    (weightedShiftOp s (weightedShiftOp t u) : ℝ → ℂ) x
  rw [h1, h2, h3, smul_smul, ← Real.exp_add]
  have hexp : (|x + s| - |x|) + (|x + s + t| - |x + s|) = |x + (s + t)| - |x| := by
    rw [add_assoc x s t]; ring
  rw [hexp, add_assoc]

/-- The weighted shift $C_0$-semigroup $(T(t) u)(x) = \frac{w(x)}{w(x+t)} u(x + t)$ with
$w(x) = e^{-|x|}$ on $L^2(\mathbb{R}) = \mathrm{Lp}\ \mathbb{C}\ 2\ \mathrm{volume}$
(`main.tex:968-971`). -/
def weightedShiftSemigroup : StronglyContinuousSemigroup (Lp ℂ 2 (volume : Measure ℝ)) where
  toFun t := (weightedShiftOp (t : ℝ)).restrictScalars ℝ
  map_zero' := by ext u : 1; simp; rfl
  map_add' s t := by
    ext u : 1
    change weightedShiftOp ((s + t : ℝ≥0) : ℝ) u =
      weightedShiftOp (s : ℝ) (weightedShiftOp (t : ℝ) u)
    rw [NNReal.coe_add, weightedShiftOp_add, mul_apply_eq_comp]
  continuousAt_zero' u := by
    have hcont : Continuous fun t : ℝ ↦ weightedShiftOp t u := by
      have hmul : Continuous fun t : ℝ ↦
          lpComplexMulCLM (BoundedContinuousFunction.toLpTop volume ℂ (weightRatioBCF t)) :=
        continuous_lpComplexMulCLM.comp
          ((BoundedContinuousFunction.toLpTop volume ℂ).continuous.comp continuous_weightRatioBCF)
      exact hmul.clm_apply (continuous_shiftLpEquiv_apply u)
    have hcont_nn : Continuous fun t : ℝ≥0 ↦ weightedShiftOp (t : ℝ) u :=
      hcont.comp continuous_subtype_val
    exact hcont_nn.continuousAt

theorem weightedShiftSemigroup_apply (t : ℝ≥0) (u : Lp ℂ 2 (volume : Measure ℝ)) :
    weightedShiftSemigroup t u = weightedShiftOp (t : ℝ) u := by rfl

theorem weightedShiftSemigroup_isComplexLinear :
    weightedShiftSemigroup.IsComplexLinear := by
  rw [StronglyContinuousSemigroup.isComplexLinear_iff]
  intro t c u
  rw [weightedShiftSemigroup_apply, weightedShiftSemigroup_apply, map_smul]

/-- The indicator projection $P_M : L^2(\mathbb{R}) \to L^2(\mathbb{R})$ multiplying by
$\mathbf{1}_{(-\infty, 0)}$. -/
def weightedShiftProjM :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  lpComplexMulCLM
    (SimpleFunc.toLpTop volume ℂ
      (SimpleFunc.piecewise (Set.Iio (0 : ℝ)) measurableSet_Iio (SimpleFunc.const ℝ (1 : ℂ)) 0))

theorem coeFn_weightedShiftProjM (u : Lp ℂ 2 (volume : Measure ℝ)) :
    (weightedShiftProjM u : ℝ → ℂ) =ᵐ[volume] (Set.Iio (0 : ℝ)).indicator u := by
  let ind := SimpleFunc.piecewise (Set.Iio (0 : ℝ)) measurableSet_Iio
    (SimpleFunc.const ℝ (1 : ℂ)) 0
  have hdef : weightedShiftProjM u = lpComplexMulCLM (SimpleFunc.toLpTop volume ℂ ind) u := rfl
  rw [hdef]
  have h1 := coeFn_lpComplexMulCLM (SimpleFunc.toLpTop volume ℂ ind) u
  have h2 := SimpleFunc.coeFn_toLpTop (μ := volume) (𝕜 := ℂ) ind
  filter_upwards [h1, h2] with x hx1 hx2
  rw [hx1, hx2]
  dsimp [ind]
  by_cases hx : x ∈ Set.Iio (0 : ℝ) <;> simp [hx]

theorem isIdempotentElem_weightedShiftProjM :
    IsIdempotentElem weightedShiftProjM := by
  ext u : 1
  refine Lp.ext ?_
  filter_upwards [coeFn_weightedShiftProjM (weightedShiftProjM u),
    coeFn_weightedShiftProjM u] with x hx1 hx2
  change (weightedShiftProjM (weightedShiftProjM u) : ℝ → ℂ) x =
    (weightedShiftProjM u : ℝ → ℂ) x
  rw [hx1]
  by_cases hx : x ∈ Set.Iio (0 : ℝ)
  · rw [Set.indicator_of_mem hx, hx2]
  · rw [Set.indicator_of_notMem hx, hx2, Set.indicator_of_notMem hx]

/-- The closed subspace $M = \{u \in L^2(\mathbb{R}) : u = 0\text{ a.e. in }[0, \infty)\}$
(`main.tex:986`). -/
def weightedShiftM : Submodule ℝ (Lp ℂ 2 (volume : Measure ℝ)) :=
  LinearMap.range (weightedShiftProjM.restrictScalars ℝ).toLinearMap

/-- The closed subspace $N = \{u \in L^2(\mathbb{R}) : u = 0\text{ a.e. in }(-\infty, 0]\}$
(`main.tex:988`). -/
def weightedShiftN : Submodule ℝ (Lp ℂ 2 (volume : Measure ℝ)) :=
  LinearMap.ker (weightedShiftProjM.restrictScalars ℝ).toLinearMap

private theorem isIdempotentElem_weightedShiftProjM_restrictScalars :
    IsIdempotentElem (weightedShiftProjM.restrictScalars ℝ) := by
  ext u : 1
  exact DFunLike.congr_fun isIdempotentElem_weightedShiftProjM.eq u

theorem isClosed_weightedShiftM :
    IsClosed (weightedShiftM : Set (Lp ℂ 2 (volume : Measure ℝ))) :=
  (isClosed_and_isCompl_range_ker_of_isIdempotentElem
    (weightedShiftProjM.restrictScalars ℝ)
    isIdempotentElem_weightedShiftProjM_restrictScalars).1

theorem isClosed_weightedShiftN :
    IsClosed (weightedShiftN : Set (Lp ℂ 2 (volume : Measure ℝ))) :=
  (isClosed_and_isCompl_range_ker_of_isIdempotentElem
    (weightedShiftProjM.restrictScalars ℝ)
    isIdempotentElem_weightedShiftProjM_restrictScalars).2.1

/-- $L^2(\mathbb{R}) = M \oplus N$ (`main.tex:990`). -/
theorem isCompl_weightedShiftM_weightedShiftN :
    IsCompl weightedShiftM weightedShiftN :=
  (isClosed_and_isCompl_range_ker_of_isIdempotentElem
    (weightedShiftProjM.restrictScalars ℝ)
    isIdempotentElem_weightedShiftProjM_restrictScalars).2.2

theorem mem_weightedShiftM_iff {u : Lp ℂ 2 (volume : Measure ℝ)} :
    u ∈ weightedShiftM ↔ weightedShiftProjM u = u := by
  change (∃ v, weightedShiftProjM v = u) ↔ weightedShiftProjM u = u
  refine ⟨by rintro ⟨v, rfl⟩; exact DFunLike.congr_fun isIdempotentElem_weightedShiftProjM.eq v,
    fun hu ↦ ⟨u, hu⟩⟩

theorem mem_weightedShiftN_iff {u : Lp ℂ 2 (volume : Measure ℝ)} :
    u ∈ weightedShiftN ↔ weightedShiftProjM u = 0 :=
  Iff.rfl

theorem ae_eq_zero_of_mem_weightedShiftM {u : Lp ℂ 2 (volume : Measure ℝ)}
    (hu : u ∈ weightedShiftM) :
    ∀ᵐ x ∂(volume : Measure ℝ), 0 ≤ x → u x = 0 := by
  have hP : weightedShiftProjM u = u := mem_weightedShiftM_iff.mp hu
  filter_upwards [coeFn_weightedShiftProjM u] with x hx h0
  have hnot : x ∉ Set.Iio (0 : ℝ) := not_lt.mpr h0
  have hx' : weightedShiftProjM u x = 0 := by rw [hx, Set.indicator_of_notMem hnot]
  rwa [hP] at hx'

theorem ae_eq_zero_of_mem_weightedShiftN {u : Lp ℂ 2 (volume : Measure ℝ)}
    (hu : u ∈ weightedShiftN) :
    ∀ᵐ x ∂(volume : Measure ℝ), x < 0 → u x = 0 := by
  have hP : weightedShiftProjM u = 0 := mem_weightedShiftN_iff.mp hu
  filter_upwards [coeFn_weightedShiftProjM u, Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)]
    with x hx h0 hlt
  have hmem : x ∈ Set.Iio (0 : ℝ) := hlt
  rw [hP, h0, Pi.zero_apply, Set.indicator_of_mem hmem] at hx
  exact hx.symm

/-- On $M$, for every $t \ge 0$, $T(t) u = e^{-t} \bullet \mathrm{shiftLpEquiv}(t) u$, because for
$u \in M$ the shifted function $u(x + t)$ vanishes a.e. on $x + t \ge 0$, and on $x + t < 0$ we
have $x < 0$ and $|x + t| - |x| = -t$. -/
theorem weightedShiftOp_eq_exp_neg_smul_shift_of_mem_weightedShiftM
    {t : ℝ} (ht : 0 ≤ t) {u : Lp ℂ 2 (volume : Measure ℝ)} (hu : u ∈ weightedShiftM) :
    weightedShiftOp t u = (Real.exp (-t) : ℂ) • shiftLpEquiv t u := by
  refine Lp.ext ?_
  have h1 := coeFn_weightedShiftOp t u
  have h2 := Lp.coeFn_smul (Real.exp (-t) : ℂ) (shiftLpEquiv t u)
  have h3 := coeFn_shiftLpEquiv t u
  have h4 := (measurePreserving_add_right volume t).quasiMeasurePreserving.ae
    (ae_eq_zero_of_mem_weightedShiftM hu)
  filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
  rw [hx1, hx2, Pi.smul_apply, hx3, Complex.coe_smul]
  by_cases hxt : 0 ≤ x + t
  · rw [hx4 hxt, smul_zero, smul_zero]
  · have hxt' : x + t < 0 := not_le.mp hxt
    have hx_neg : x < 0 := by linarith
    rw [abs_of_neg hxt', abs_of_neg hx_neg]
    have hsub : -(x + t) - -x = -t := by ring
    rw [hsub]

/-- Forward invariance $T(t) M \subseteq M$ for all $t \ge 0$ (`main.tex:991-992`). -/
theorem weightedShiftSemigroup_mapsTo_M (t : ℝ≥0) {u : Lp ℂ 2 (volume : Measure ℝ)}
    (hu : u ∈ weightedShiftM) :
    weightedShiftSemigroup t u ∈ weightedShiftM := by
  rw [mem_weightedShiftM_iff]
  refine Lp.ext ?_
  have h1 := coeFn_weightedShiftProjM (weightedShiftSemigroup t u)
  have h2 := coeFn_weightedShiftOp (t : ℝ) u
  have h3 := (measurePreserving_add_right volume (t : ℝ)).quasiMeasurePreserving.ae
    (ae_eq_zero_of_mem_weightedShiftM hu)
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  rw [hx1]
  by_cases hx : x ∈ Set.Iio (0 : ℝ)
  · exact Set.indicator_of_mem hx _
  · rw [Set.indicator_of_notMem hx]
    have hx_nn : 0 ≤ x := not_lt.mp hx
    have hxt_nn : 0 ≤ x + (t : ℝ) := add_nonneg hx_nn t.coe_nonneg
    change 0 = (weightedShiftOp (t : ℝ) u : ℝ → ℂ) x
    rw [hx2, hx3 hxt_nn, smul_zero]

/-- Exact norm decay $\|T(t) u\|_{L^2} = e^{-t} \|u\|_{L^2}$ for all $u \in M$ and $t \ge 0$
(`main.tex:1000-1006`). -/
theorem norm_weightedShiftSemigroup_on_M (t : ℝ≥0) {u : Lp ℂ 2 (volume : Measure ℝ)}
    (hu : u ∈ weightedShiftM) :
    ‖weightedShiftSemigroup t u‖ = Real.exp (-(t : ℝ)) * ‖u‖ := by
  rw [weightedShiftSemigroup_apply,
    weightedShiftOp_eq_exp_neg_smul_shift_of_mem_weightedShiftM t.coe_nonneg hu,
    norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_nonneg _), norm_shiftLpEquiv]

/-- On $N$, for every $t \ge 0$, $T(t)^{-1} u = \mathrm{weightedShiftOp}(-t) u =
e^{-t} \bullet \mathrm{shiftLpEquiv}(-t) u$, because for $u \in N$ the shifted function
$u(x - t)$ vanishes a.e. on $x - t < 0$, and on $x - t \ge 0$ we have $x \ge 0$ and
$|x - t| - |x| = -t$. -/
theorem weightedShiftOp_neg_eq_exp_neg_smul_shift_of_mem_weightedShiftN
    {t : ℝ} (ht : 0 ≤ t) {u : Lp ℂ 2 (volume : Measure ℝ)} (hu : u ∈ weightedShiftN) :
    weightedShiftOp (-t) u = (Real.exp (-t) : ℂ) • shiftLpEquiv (-t) u := by
  refine Lp.ext ?_
  have h1 := coeFn_weightedShiftOp (-t) u
  have h2 := Lp.coeFn_smul (Real.exp (-t) : ℂ) (shiftLpEquiv (-t) u)
  have h3 := coeFn_shiftLpEquiv (-t) u
  have h4 := (measurePreserving_add_right volume (-t)).quasiMeasurePreserving.ae
    (ae_eq_zero_of_mem_weightedShiftN hu)
  filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
  rw [hx1, hx2, Pi.smul_apply, hx3, Complex.coe_smul]
  by_cases hxt : x + -t < 0
  · rw [hx4 hxt, smul_zero, smul_zero]
  · have hxt' : 0 ≤ x + -t := not_lt.mp hxt
    have hx_nn : 0 ≤ x := by linarith
    rw [abs_of_nonneg hxt', abs_of_nonneg hx_nn]
    have hsub : (x + -t) - x = -t := by ring
    rw [hsub]

/-- Backward invariance $T(t)^{-1} N \subseteq N$ for all $t \ge 0$ (`main.tex:998`). -/
theorem weightedShiftInv_mapsTo_N (t : ℝ≥0) {u : Lp ℂ 2 (volume : Measure ℝ)}
    (hu : u ∈ weightedShiftN) :
    weightedShiftOp (-(t : ℝ)) u ∈ weightedShiftN := by
  rw [mem_weightedShiftN_iff]
  refine Lp.ext ?_
  have h1 := coeFn_weightedShiftProjM (weightedShiftOp (-(t : ℝ)) u)
  have h2 := coeFn_weightedShiftOp (-(t : ℝ)) u
  have h3 := (measurePreserving_add_right volume (-(t : ℝ))).quasiMeasurePreserving.ae
    (ae_eq_zero_of_mem_weightedShiftN hu)
  have h0 := Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)
  filter_upwards [h1, h2, h3, h0] with x hx1 hx2 hx3 hx0
  rw [hx1, hx0, Pi.zero_apply]
  by_cases hx : x ∈ Set.Iio (0 : ℝ)
  · rw [Set.indicator_of_mem hx, hx2]
    have hx_neg : x < 0 := hx
    have hxt_neg : x + -(t : ℝ) < 0 := by linarith [t.coe_nonneg]
    rw [hx3 hxt_neg, smul_zero]
  · exact Set.indicator_of_notMem hx _

/-- Exact inverse norm decay $\|T(t)^{-1} u\|_{L^2} = e^{-t} \|u\|_{L^2}$ for all $u \in N$ and
$t \ge 0$ (`main.tex:1006-1007`). -/
theorem norm_weightedShiftInv_on_N (t : ℝ≥0) {u : Lp ℂ 2 (volume : Measure ℝ)}
    (hu : u ∈ weightedShiftN) :
    ‖weightedShiftOp (-(t : ℝ)) u‖ = Real.exp (-(t : ℝ)) * ‖u‖ := by
  rw [weightedShiftOp_neg_eq_exp_neg_smul_shift_of_mem_weightedShiftN t.coe_nonneg hu,
    norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_nonneg _), norm_shiftLpEquiv]

/-- **First half of Proposition 3 (`main.tex:984-1007`)**: the weighted shift $C_0$-semigroup
`weightedShiftSemigroup` on $L^2(\mathbb{R})$ is generalized hyperbolic with constants
$K = 1, \lambda = 1$. -/
theorem weightedShiftSemigroup_isGeneralizedHyperbolicSemigroup :
    IsGeneralizedHyperbolicSemigroup weightedShiftSemigroup := by
  rw [isGeneralizedHyperbolicSemigroup_iff]
  refine ⟨weightedShiftM, weightedShiftN, isClosed_weightedShiftM, isClosed_weightedShiftN,
    isCompl_weightedShiftM_weightedShiftN, fun t u hu ↦ weightedShiftSemigroup_mapsTo_M t hu,
    1, zero_lt_one, 1, zero_lt_one, fun t u hu ↦ ?_, fun t y hy ↦ ?_⟩
  · rw [mul_one, one_mul, norm_weightedShiftSemigroup_on_M t hu]
  · refine ⟨weightedShiftOp (-(t : ℝ)) y, weightedShiftInv_mapsTo_N t hy, ?_, ?_⟩
    · change (weightedShiftOp (t : ℝ) * weightedShiftOp (-(t : ℝ))) y = y
      rw [← weightedShiftOp_add, add_neg_cancel, weightedShiftOp_zero, one_apply_eq_self]
    · rw [mul_one, one_mul, norm_weightedShiftInv_on_N t hy]

/-- General recurrence criterion from `main.tex:1013-1018`: if a vector `u : X` has both forward
decay `S(t) u → 0` and backward preimages `v(t)` with `S(t) (v t) = u` and `v(t) → 0` as
`t → ∞`, then `u` is a chain recurrent point of `S`. -/
theorem isChainRecurrentPoint_of_tendsto_zero_and_preimage_tendsto_zero
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : StronglyContinuousSemigroup X) {u : X} (v : ℝ≥0 → X)
    (hSv : ∀ t : ℝ≥0, S t (v t) = u)
    (h_fwd : Tendsto (fun t : ℝ≥0 ↦ S t u) atTop (𝓝 0))
    (h_bwd : Tendsto v atTop (𝓝 0)) :
    IsChainRecurrentPoint S u := by
  rw [isChainRecurrentPoint_iff]
  intro δ hδ R hR
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp h_fwd (δ / 2) (half_pos hδ)
  obtain ⟨T₂, hT₂⟩ := Metric.tendsto_atTop.mp h_bwd (δ / 2) (half_pos hδ)
  set T : ℝ≥0 := max (max T₁ T₂) R.toNNReal
  have hT_ge_R : R ≤ (T : ℝ) := by
    have h1 : R.toNNReal ≤ T := le_max_right _ _
    exact (Real.le_coe_toNNReal R).trans (NNReal.coe_le_coe.mpr h1)
  have hST_lt : ‖S T u‖ < δ / 2 := by
    simpa [dist_zero_right] using hT₁ T ((le_max_left T₁ T₂).trans (le_max_left _ _))
  have hvT_lt : ‖v T‖ < δ / 2 := by
    simpa [dist_zero_right] using hT₂ T ((le_max_right T₁ T₂).trans (le_max_left _ _))
  rw [hasChain_iff]
  refine ⟨2, fun i ↦ if i = 1 then v T else u, fun _ ↦ (T : ℝ), ?_, by simp, by simp⟩
  rw [isChain_iff]
  refine ⟨by norm_num, fun i hi ↦ ⟨hT_ge_R, ?_⟩⟩
  rw [S.realOperator_coe]
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi0 | rfl
  · have hi_eq : i = 0 := Nat.lt_one_iff.mp hi0
    subst hi_eq
    simp only [zero_ne_one, ↓reduceIte, zero_add]
    calc ‖S T u - v T‖ ≤ ‖S T u‖ + ‖v T‖ := norm_sub_le _ _
      _ < δ / 2 + δ / 2 := add_lt_add hST_lt hvT_lt
      _ = δ := add_halves δ
  · simp only [↓reduceIte, show (1 + 1 : ℕ) ≠ 1 by norm_num]
    rw [hSv T, sub_self, norm_zero]
    exact hδ

private lemma volume_Ioo_one_two_ne_top :
    (volume : Measure ℝ) (Set.Ioo (1 : ℝ) 2) ≠ ∞ := by
  rw [Real.volume_Ioo]
  exact ENNReal.ofReal_ne_top

/-- The test function $u_0 = \mathbf{1}_{(1, 2)} \in L^2(\mathbb{R})$ supported in the compact
interval $[1, 2] \subset (0, \infty)$ (`main.tex:1010-1012`). -/
def weightedShiftTestVec : Lp ℂ 2 (volume : Measure ℝ) :=
  indicatorConstLp 2 measurableSet_Ioo volume_Ioo_one_two_ne_top (1 : ℂ)

theorem coeFn_weightedShiftTestVec :
    (weightedShiftTestVec : ℝ → ℂ) =ᵐ[volume] (Set.Ioo (1 : ℝ) 2).indicator (fun _ ↦ (1 : ℂ)) :=
  indicatorConstLp_coeFn

theorem weightedShiftTestVec_ne_zero : weightedShiftTestVec ≠ 0 := by
  intro h0
  have hnorm := congrArg norm h0
  rw [norm_zero, weightedShiftTestVec, norm_indicatorConstLp (by norm_num) (by norm_num)] at hnorm
  rw [Measure.real_def, Real.volume_Ioo, show (2 : ℝ) - 1 = 1 by ring, ENNReal.ofReal_one,
    ENNReal.toReal_one, norm_one, one_div, Real.one_rpow, mul_one] at hnorm
  exact one_ne_zero hnorm

theorem weightedShiftTestVec_mem_N : weightedShiftTestVec ∈ weightedShiftN := by
  rw [mem_weightedShiftN_iff]
  refine Lp.ext ?_
  have h1 := coeFn_weightedShiftProjM weightedShiftTestVec
  have h2 := coeFn_weightedShiftTestVec
  have h0 := Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)
  filter_upwards [h1, h2, h0] with x hx1 hx2 hx0
  rw [hx1, hx0, Pi.zero_apply]
  by_cases hx : x ∈ Set.Iio (0 : ℝ)
  · rw [Set.indicator_of_mem hx, hx2]
    have hnot : x ∉ Set.Ioo (1 : ℝ) 2 := fun h ↦ by linarith [show x < 0 from hx, h.1]
    exact Set.indicator_of_notMem hnot _
  · exact Set.indicator_of_notMem hx _

/-- At time $t = 2$, the shifted test function $T(2) u_0$ is supported in
$(-1, 0) \subset (-\infty, 0)$, so $T(2) u_0 \in M$ (`main.tex:1015-1016`). -/
theorem weightedShiftSemigroup_two_testVec_mem_M :
    weightedShiftSemigroup 2 weightedShiftTestVec ∈ weightedShiftM := by
  rw [mem_weightedShiftM_iff]
  refine Lp.ext ?_
  have h1 := coeFn_weightedShiftProjM (weightedShiftSemigroup 2 weightedShiftTestVec)
  have h2 := coeFn_weightedShiftOp (2 : ℝ) weightedShiftTestVec
  have h3 := (measurePreserving_add_right volume (2 : ℝ)).quasiMeasurePreserving.ae_eq_comp
    coeFn_weightedShiftTestVec
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  dsimp only [Function.comp_apply] at hx3
  rw [hx1]
  by_cases hx : x ∈ Set.Iio (0 : ℝ)
  · exact Set.indicator_of_mem hx _
  · rw [Set.indicator_of_notMem hx]
    have hx_nn : 0 ≤ x := not_lt.mp hx
    have hnot : x + 2 ∉ Set.Ioo (1 : ℝ) 2 := fun h ↦ by linarith [h.2]
    change 0 = (weightedShiftOp (2 : ℝ) weightedShiftTestVec : ℝ → ℂ) x
    rw [hx2, hx3, Set.indicator_of_notMem hnot, smul_zero]

/-- Both forward orbit $T(t) u_0 \to 0$ and backward orbit $T(t)^{-1} u_0 \to 0$ as $t \to \infty$,
so $u_0 \ne 0$ is a chain recurrent point of `weightedShiftSemigroup` (`main.tex:1013-1018`). -/
theorem isChainRecurrentPoint_weightedShiftTestVec :
    IsChainRecurrentPoint weightedShiftSemigroup weightedShiftTestVec := by
  have hcoe_atTop : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  refine isChainRecurrentPoint_of_tendsto_zero_and_preimage_tendsto_zero
    weightedShiftSemigroup (fun t : ℝ≥0 ↦ weightedShiftOp (-(t : ℝ)) weightedShiftTestVec)
    (fun t ↦ ?_) ?_ ?_
  · change (weightedShiftOp (t : ℝ) * weightedShiftOp (-(t : ℝ))) weightedShiftTestVec = _
    rw [← weightedShiftOp_add, add_neg_cancel, weightedShiftOp_zero, one_apply_eq_self]
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    let v₂ := weightedShiftSemigroup 2 weightedShiftTestVec
    have hv₂_M : v₂ ∈ weightedShiftM := weightedShiftSemigroup_two_testVec_mem_M
    have hdom : Tendsto (fun t : ℝ≥0 ↦ Real.exp (2 - (t : ℝ)) * ‖v₂‖) atTop (𝓝 0) := by
      have hexp : Tendsto (fun t : ℝ≥0 ↦ Real.exp (2 - (t : ℝ))) atTop (𝓝 0) := by
        have hsub : Tendsto (fun t : ℝ≥0 ↦ (2 : ℝ) - (t : ℝ)) atTop atBot := by
          have h1 : Tendsto (fun t : ℝ≥0 ↦ (2 : ℝ) + (-1 : ℝ) * (t : ℝ)) atTop atBot :=
            tendsto_atBot_add_const_left _ 2
              (Tendsto.const_mul_atTop_of_neg (by norm_num) hcoe_atTop)
          simpa [sub_eq_add_neg] using h1
        exact Real.tendsto_exp_atBot.comp hsub
      simpa using hexp.mul_const ‖v₂‖
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((eventually_ge_atTop (2 : ℝ≥0)).mono fun t ht ↦ ?_) hdom
    have hsplit : t = (t - 2) + 2 := (tsub_add_cancel_of_le ht).symm
    have h1 : weightedShiftSemigroup t weightedShiftTestVec =
        weightedShiftSemigroup (t - 2) v₂ := by
      dsimp [v₂]
      rw [← weightedShiftSemigroup.map_add_apply (t - 2) 2, ← hsplit]
    rw [h1, norm_weightedShiftSemigroup_on_M (t - 2) hv₂_M, NNReal.coe_sub ht, NNReal.coe_two,
      neg_sub]
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    have heq : (fun t : ℝ≥0 ↦ ‖weightedShiftOp (-(t : ℝ)) weightedShiftTestVec‖) =
        fun t : ℝ≥0 ↦ Real.exp (-(t : ℝ)) * ‖weightedShiftTestVec‖ := by
      ext t
      exact norm_weightedShiftInv_on_N t weightedShiftTestVec_mem_N
    rw [heq]
    have hexp : Tendsto (fun t : ℝ≥0 ↦ Real.exp (-(t : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ≥0 ↦ (-1 : ℝ) * (t : ℝ)) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by norm_num) hcoe_atTop
      exact Real.tendsto_exp_atBot.comp (by simpa using h1)
    simpa using hexp.mul_const ‖weightedShiftTestVec‖

/-- **Second half of Proposition 3 (`main.tex:1009-1019`)**: the weighted shift $C_0$-semigroup on
$L^2(\mathbb{R})$ is not hyperbolic, because $u_0 = \mathbf{1}_{(1, 2)} \ne 0$ is chain recurrent,
which contradicts Proposition 2 (`proposition_poco`). -/
theorem not_isHyperbolicSemigroup_weightedShiftSemigroup :
    ¬ IsHyperbolicSemigroup weightedShiftSemigroup weightedShiftSemigroup_isComplexLinear := by
  intro hHyp
  have hpoco := Set.ext_iff.mp (proposition_poco hHyp) weightedShiftTestVec
  have h0 : weightedShiftTestVec = 0 :=
    (hpoco.mp isChainRecurrentPoint_weightedShiftTestVec)
  exact weightedShiftTestVec_ne_zero h0

/-- **Case-1 refutation on `weightedShiftSemigroup` (`main.tex:940, 954-1019`,
`README.md#formalization-notes`)**:
no closed splitting $L^2(\mathbb{R}) = M' \oplus N'$ can satisfy literal Definition 5
(`IsGeneralizedHyperbolicSemigroupLiteral`) for `weightedShiftSemigroup`. -/
theorem not_isGeneralizedHyperbolicSemigroupLiteral_weightedShiftSemigroup :
    ¬ IsGeneralizedHyperbolicSemigroupLiteral weightedShiftSemigroup :=
  fun hLit ↦ not_isHyperbolicSemigroup_weightedShiftSemigroup
    (isHyperbolicSemigroup_of_isGeneralizedHyperbolicSemigroupLiteral
      (hS := weightedShiftSemigroup_isComplexLinear) hLit)

/-- **Proposition 3 (`main.tex:954-1019`)**: there exists a complex-linear $C_0$-semigroup on
$L^2(\mathbb{R})$ (namely `weightedShiftSemigroup`) whose Cauchy problem is generalized hyperbolic
but not hyperbolic. -/
theorem proposition_generalizedHyperbolic_not_hyperbolic :
    ∃ (S : StronglyContinuousSemigroup (Lp ℂ 2 (volume : Measure ℝ)))
      (hS : S.IsComplexLinear),
      IsGeneralizedHyperbolicSemigroup S ∧ ¬ IsHyperbolicSemigroup S hS :=
  ⟨weightedShiftSemigroup, weightedShiftSemigroup_isComplexLinear,
    weightedShiftSemigroup_isGeneralizedHyperbolicSemigroup,
    not_isHyperbolicSemigroup_weightedShiftSemigroup⟩

end WeightedShiftProposition3

end Papers.arxiv_2406_03951

end
