module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy E. Faver, Hermen Jan Hupkes, J.
   Douglas Wright, "Small-amplitude periodic traveling waves in dimer Fermi-Pasta-Ulam-Tsingou
   lattices", arXiv:2412.17733, https://arxiv.org/abs/2412.17733v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_17733.LyapunovSchmidt
public import Papers.arxiv_2412_17733.ErrataCounterexamples

import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# Abstract Dimer Symmetries, Symmetry-Adapted Eigenbasis, and Symmetric Subspaces

This module formalizes under standard Lean axioms the abstract dimer symmetry framework
(`defn: S`, `lem: Scal`, repaired `lem: nub-pm`) and the symmetric Lyapunov–Schmidt spaces
(`Y_S`, `X_S`) of `arXiv:2412.17733v1` (Section 5.1 and beginning of Section 5.2). The
one-dimensional symmetric bifurcation proof (`thm_main_via_symmetry`) lives in
`SymmetricBifurcation.lean`, and concrete mass-dimer / spring-dimer symmetries (`S_M`, `S_K`) are
instantiated in `ConcreteSymmetries.lean`.

## Main declarations

* `Papers.arxiv_2412_17733.DimerSymmetry`, `lem_Scal_phib`, `lem_Scal_linL`,
  `lem_Scal_linLPrime`, `lem_Scal_nub_iff`: abstract symmetry operators and equivariance of `Φ_c`,
  `L_c[ω]`, `L_c'[ω]`, and kernel eigenvectors.
* `Papers.arxiv_2412_17733.nubPlus`, `nubMinus`, `lem_nub_pm_sym`, `lem_nub_pm_orthonormal`,
  `lem_nub_pm_transv`: symmetry-adapted orthonormal oscillatory kernel basis and repaired
  transversality.
* `Papers.arxiv_2412_17733.YSym`, `XSym`, `Phib_mem_YSym`, `inner_Phib_nubMinus_eq_zero`:
  symmetric subspaces, nonlinear invariance, and automatic annihilation of `ν_-^c`.

## Formalization Notes

* Uses the repaired antisymmetric combination `nubMinus` (satisfying `S ν_-^c = -ν_-^c`), notes
  strict negativity `⟨L_c'[ω_c] ν_+^c, ν_+^c⟩ < 0` in `lem_nub_pm_transv`, and includes `|·|` in the
  transversality infimum.
-/

public section

noncomputable section

open Complex Filter Real Sobolev Topology TauCeti
open scoped InnerProductSpace Sobolev.CircleRealSobolev

namespace Papers.arxiv_2412_17733

/-! ### Section 5.1: Abstract symmetry operators and their properties -/

section SymmetryOperators

/-- Abstract symmetry operator `S` (`defn: S`) acting continuously on `SobolevPair 0` and
`SobolevPair 2`, preserving `actionFunctionalG`, self-adjoint and involutive on `L²_per`, and
anticommuting with spatial differentiation `∂_x`. -/
structure DimerSymmetry (V₁ V₂ : ℝ → ℝ) (m : ℝ) where
  /-- Continuous linear action of the symmetry on `L²_per(ℝ²)`. -/
  op0 : SobolevPair 0 →L[ℝ] SobolevPair 0
  /-- Continuous linear action of the symmetry on `H²_per(ℝ²)`. -/
  op2 : SobolevPair 2 →L[ℝ] SobolevPair 2
  /-- Compatibility of `op2` and `op0` under the canonical embedding `H²_per ↪ L²_per`. -/
  incl_op2 : ∀ φ : SobolevPair 2,
    pairInclusion (by norm_num : (0 : ℝ) ≤ 2) (op2 φ) =
      op0 (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) φ)
  /-- Invariance of the action functional `G_c` under `S`. -/
  G_invar : ∀ (c ω : ℝ) (φ : SobolevPair 2),
    actionFunctionalG V₁ V₂ m c (op2 φ) ω = actionFunctionalG V₁ V₂ m c φ ω
  /-- Involution property `S² = I` on `L²_per(ℝ²)`. -/
  involution : ∀ φ : SobolevPair 0, op0 (op0 φ) = φ
  /-- Self-adjointness of `S` with respect to the `L²_per(ℝ²)` inner product. -/
  selfAdjoint : ∀ φ η : SobolevPair 0, inner ℝ (op0 φ) η = inner ℝ φ (op0 η)
  /-- Anticommutation `∂_x ∘ S = - S ∘ ∂_x` on `H²_per(ℝ²)`. -/
  anticomm_deriv : ∀ φ : SobolevPair 2,
    pairDeriv (by norm_num : (0 : ℝ) + 1 ≤ 2) (op2 φ) =
      -(op0 (pairDeriv (by norm_num : (0 : ℝ) + 1 ≤ 2) φ))

theorem DimerSymmetry.op2_involution {V₁ V₂ : ℝ → ℝ} {m : ℝ} (S : DimerSymmetry V₁ V₂ m)
    (φ : SobolevPair 2) :
    S.op2 (S.op2 φ) = φ := by
  refine pairInclusion_injective (by norm_num : (0 : ℝ) ≤ 2) ?_
  rw [S.incl_op2, S.incl_op2, S.involution]

private theorem eq_zero_of_forall_inner_pairInclusion {u : SobolevPair 0}
    (hu : ∀ η : SobolevPair 2, inner ℝ u (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) η) = 0) :
    u = 0 := by
  apply ext_coeffPair; intro n
  rcases eq_or_ne n 0 with rfl | hn
  · have h0 := hu (pairConstMode 1 0)
    have h1 := hu (pairConstMode 0 1)
    rw [pairInclusion_pairConstMode, inner_pairConstMode_right, mul_one, mul_zero, add_zero] at h0
    rw [pairInclusion_pairConstMode, inner_pairConstMode_right, mul_zero, mul_one, zero_add] at h1
    ext i; fin_cases i
    · exact Complex.ext h0 (by simpa using im_coeffPair_zero u 0)
    · exact Complex.ext h1 (by simpa using im_coeffPair_zero u 1)
  · have ha0 := hu (pairRealMode n 1 0)
    have hb0 := hu (pairRealMode n I 0)
    have ha1 := hu (pairRealMode n 0 1)
    have hb1 := hu (pairRealMode n 0 I)
    simp only [pairInclusion_pairRealMode, inner_pairRealMode_right _ hn, map_one, map_zero,
      mul_one, mul_zero, add_zero, zero_add, Complex.star_def, Complex.conj_I, mul_neg,
      Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im] at ha0 hb0 ha1 hb1
    have h0re : ((coeffPair u n) 0).re = 0 := by linarith
    have h0im : ((coeffPair u n) 0).im = 0 := by linarith
    have h1re : ((coeffPair u n) 1).re = 0 := by linarith
    have h1im : ((coeffPair u n) 1).im = 0 := by linarith
    ext i; fin_cases i
    · exact Complex.ext h0re h0im
    · exact Complex.ext h1re h1im

/-- Symmetry equivariance of the periodic wave operator (`lem: Scal` (i)):
`Φ_c(S φ, ω) = S Φ_c(φ, ω)` for all `φ ∈ H²_per(ℝ²)` and `ω ∈ ℝ`. -/
theorem lem_Scal_phib {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ 3 V₁) (hV₂ : ContDiff ℝ 3 V₂)
    {m : ℝ} (S : DimerSymmetry V₁ V₂ m) (c ω : ℝ) (φ : SobolevPair 2) :
    Phib V₁ V₂ m c (S.op2 φ) ω = S.op0 (Phib V₁ V₂ m c φ ω) := by
  have hcomp : HasFDerivAt (fun ψ : SobolevPair 2 ↦ actionFunctionalG V₁ V₂ m c (S.op2 ψ) ω)
      ((fderiv ℝ (fun ζ ↦ actionFunctionalG V₁ V₂ m c ζ ω) (S.op2 φ)).comp S.op2) φ := by
    have hf := (hasFDerivAt_actionFunctionalG_fst hV₁ hV₂ m c (S.op2 φ) ω).fderiv
    have hfd := (hasFDerivAt_actionFunctionalG_fst hV₁ hV₂ m c (S.op2 φ) ω).comp φ
      S.op2.hasFDerivAt
    rwa [← hf] at hfd
  have hEq : (fun ψ : SobolevPair 2 ↦ actionFunctionalG V₁ V₂ m c (S.op2 ψ) ω) =
      fun ψ ↦ actionFunctionalG V₁ V₂ m c ψ ω :=
    funext (S.G_invar c ω)
  have hfd_eq : (fderiv ℝ (fun ζ ↦ actionFunctionalG V₁ V₂ m c ζ ω) (S.op2 φ)).comp S.op2 =
      fderiv ℝ (fun ψ ↦ actionFunctionalG V₁ V₂ m c ψ ω) φ := by
    rw [← hcomp.fderiv, hEq]
  have horth : S.op0 (Phib V₁ V₂ m c (S.op2 φ) ω) - Phib V₁ V₂ m c φ ω = 0 := by
    refine eq_zero_of_forall_inner_pairInclusion fun η ↦ ?_
    have happ := congrArg (fun L : SobolevPair 2 →L[ℝ] ℝ ↦ L η) hfd_eq
    simp only [ContinuousLinearMap.comp_apply, fderiv_actionFunctionalG_fst_apply hV₁ hV₂] at happ
    rw [S.incl_op2, ← S.selfAdjoint] at happ
    rw [inner_sub_left, happ, sub_self]
  have h0 := sub_eq_zero.1 horth
  calc Phib V₁ V₂ m c (S.op2 φ) ω
      = S.op0 (S.op0 (Phib V₁ V₂ m c (S.op2 φ) ω)) := (S.involution _).symm
    _ = S.op0 (Phib V₁ V₂ m c φ ω) := congrArg S.op0 h0

/-- Symmetry commutation with the linearized operator (`lem: Scal` (ii), part 1):
`L_c[ω] S = S L_c[ω]`. -/
theorem lem_Scal_linL {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ 4 V₁) (hV₂ : ContDiff ℝ 4 V₂)
    {κ m : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    (S : DimerSymmetry V₁ V₂ m) (c ω : ℝ) (φ : SobolevPair 2) :
    linL 0 2 (by norm_num) κ m c ω (S.op2 φ) = S.op0 (linL 0 2 (by norm_num) κ m c ω φ) := by
  have hP1 : HasFDerivAt (fun ψ : SobolevPair 2 ↦ Phib V₁ V₂ m c (S.op2 ψ) ω)
      ((linL 0 2 (by norm_num) κ m c ω).comp S.op2) 0 := by
    have hz := hasFDerivAt_Phib_zero hV₁ hV₂ hV₁'' hV₂'' m c ω
    rw [show (0 : SobolevPair 2) = S.op2 0 from (map_zero S.op2).symm] at hz
    exact hz.comp 0 S.op2.hasFDerivAt
  have hP2 : HasFDerivAt (fun ψ : SobolevPair 2 ↦ S.op0 (Phib V₁ V₂ m c ψ ω))
      (S.op0.comp (linL 0 2 (by norm_num) κ m c ω)) 0 :=
    S.op0.hasFDerivAt.comp 0 (hasFDerivAt_Phib_zero hV₁ hV₂ hV₁'' hV₂'' m c ω)
  have hfn : (fun ψ : SobolevPair 2 ↦ Phib V₁ V₂ m c (S.op2 ψ) ω) =
      fun ψ ↦ S.op0 (Phib V₁ V₂ m c ψ ω) :=
    funext (lem_Scal_phib (hV₁.of_le (by norm_num)) (hV₂.of_le (by norm_num)) S c ω)
  rw [hfn] at hP1
  exact congrArg (fun L : SobolevPair 2 →L[ℝ] SobolevPair 0 ↦ L φ) (hP1.unique hP2)

/-- Symmetry commutation with the frequency derivative (`lem: Scal` (ii), part 2):
`L_c'[ω] S = S L_c'[ω]`. -/
theorem lem_Scal_linLPrime {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ 4 V₁) (hV₂ : ContDiff ℝ 4 V₂)
    {κ m : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    (S : DimerSymmetry V₁ V₂ m) (c ω : ℝ) (φ : SobolevPair 2) :
    linLPrime 0 2 (by norm_num) κ m c ω (S.op2 φ) =
      S.op0 (linLPrime 0 2 (by norm_num) κ m c ω φ) := by
  have hd1 : HasDerivAt (fun θ ↦ (linL 0 2 (by norm_num) κ m c θ).comp S.op2)
      ((linLPrime 0 2 (by norm_num) κ m c ω).comp S.op2) ω := by
    let post := (ContinuousLinearMap.compL ℝ (SobolevPair 2) (SobolevPair 2) (SobolevPair 0)).flip
      S.op2
    exact post.hasFDerivAt.comp_hasDerivAt ω (hasDerivAt_linL 0 2 (by norm_num) κ m c ω)
  have hd2 : HasDerivAt (fun θ ↦ S.op0.comp (linL 0 2 (by norm_num) κ m c θ))
      (S.op0.comp (linLPrime 0 2 (by norm_num) κ m c ω)) ω := by
    let pre := ContinuousLinearMap.compL ℝ (SobolevPair 2) (SobolevPair 0) (SobolevPair 0) S.op0
    exact pre.hasFDerivAt.comp_hasDerivAt ω (hasDerivAt_linL 0 2 (by norm_num) κ m c ω)
  have hfn : (fun θ ↦ (linL 0 2 (by norm_num) κ m c θ).comp S.op2) =
      fun θ ↦ S.op0.comp (linL 0 2 (by norm_num) κ m c θ) :=
    funext fun θ ↦ ContinuousLinearMap.ext (lem_Scal_linL hV₁ hV₂ hV₁'' hV₂'' S c θ)
  rw [hfn] at hd1
  exact congrArg (fun L : SobolevPair 2 →L[ℝ] SobolevPair 0 ↦ L φ) (hd1.unique hd2)

/-- Action of a symmetry on the kernel eigenmodes (`lem: Scal` (iii)):
`S ν₁^c = σ ν₁^c ↔ S ν₂^c = (-σ) ν₂^c` for any `σ : ℝ` (in particular `σ = ±1`). -/
theorem lem_Scal_nub_iff {V₁ V₂ : ℝ → ℝ} {m : ℝ} (S : DimerSymmetry V₁ V₂ m) (κ c σ : ℝ) :
    S.op2 (nub1 (s := 2) κ m c) = σ • nub1 (s := 2) κ m c ↔
      S.op2 (nub2 (s := 2) κ m c) = (-σ) • nub2 (s := 2) κ m c := by
  constructor
  · intro h1
    refine pairInclusion_injective (by norm_num : (0 : ℝ) ≤ 2) ?_
    have hderiv1 := congrArg (pairDeriv (by norm_num : (0 : ℝ) + 1 ≤ 2)) h1
    rw [S.anticomm_deriv, pairDeriv_nub1, map_neg, neg_neg, map_smul, pairDeriv_nub1,
      smul_neg, ← neg_smul] at hderiv1
    calc pairInclusion (by norm_num : (0 : ℝ) ≤ 2) (S.op2 (nub2 (s := 2) κ m c))
        = S.op0 (nub2 (s := 0) κ m c) := by rw [S.incl_op2, pairInclusion_nub2]
      _ = (-σ) • nub2 (s := 0) κ m c := hderiv1
      _ = pairInclusion (by norm_num : (0 : ℝ) ≤ 2) ((-σ) • nub2 (s := 2) κ m c) := by
            rw [map_smul, pairInclusion_nub2]
  · intro h2
    refine pairInclusion_injective (by norm_num : (0 : ℝ) ≤ 2) ?_
    have hderiv2 := congrArg (pairDeriv (by norm_num : (0 : ℝ) + 1 ≤ 2)) h2
    rw [S.anticomm_deriv, pairDeriv_nub2, map_smul, pairDeriv_nub2, neg_smul] at hderiv2
    have hneg := congrArg Neg.neg hderiv2
    rw [neg_neg, neg_neg] at hneg
    calc pairInclusion (by norm_num : (0 : ℝ) ≤ 2) (S.op2 (nub1 (s := 2) κ m c))
        = S.op0 (nub1 (s := 0) κ m c) := by rw [S.incl_op2, pairInclusion_nub1]
      _ = σ • nub1 (s := 0) κ m c := hneg
      _ = pairInclusion (by norm_num : (0 : ℝ) ≤ 2) (σ • nub1 (s := 2) κ m c) := by
            rw [map_smul, pairInclusion_nub1]

/-- Symmetry-invariant unit kernel eigenfunction `ν_+^c` (`lem: nub-pm`). -/
def nubPlus {V₁ V₂ : ℝ → ℝ} {m : ℝ} (S : DimerSymmetry V₁ V₂ m) (κ c : ℝ) : SobolevPair 2 := by
  classical
  exact if S.op2 (nub1 κ m c) = nub1 κ m c then nub1 κ m c
    else if S.op2 (nub1 κ m c) = -nub1 κ m c then nub2 κ m c
    else (‖nub1 (s := 0) κ m c + S.op0 (nub1 (s := 0) κ m c)‖)⁻¹ •
      (nub1 κ m c + S.op2 (nub1 κ m c))

/-- Symmetry-antiinvariant unit kernel eigenfunction `ν_-^c` (`lem: nub-pm`, using the
repaired antisymmetric normalization from `ErrataCounterexamples.repairedNubMinus`). -/
def nubMinus {V₁ V₂ : ℝ → ℝ} {m : ℝ} (S : DimerSymmetry V₁ V₂ m) (κ c : ℝ) : SobolevPair 2 := by
  classical
  exact if S.op2 (nub1 κ m c) = nub1 κ m c then nub2 κ m c
    else if S.op2 (nub1 κ m c) = -nub1 κ m c then nub1 κ m c
    else (‖nub2 (s := 0) κ m c - S.op0 (nub2 (s := 0) κ m c)‖)⁻¹ •
      (nub2 κ m c - S.op2 (nub2 κ m c))

/-- Agreement of the `L²` inclusion of `nubMinus` with `ErrataCounterexamples.repairedNubMinus`. -/
theorem pairInclusion_nubMinus_eq_repairedNubMinus {V₁ V₂ : ℝ → ℝ} {m : ℝ}
    (S : DimerSymmetry V₁ V₂ m) (κ c : ℝ) :
    pairInclusion (by norm_num : (0 : ℝ) ≤ 2) (nubMinus S κ c) =
      repairedNubMinus S.op0 (nub1 (s := 0) κ m c) (nub2 (s := 0) κ m c) := by
  classical
  have h1iff : S.op2 (nub1 (s := 2) κ m c) = nub1 κ m c ↔
      S.op0 (nub1 (s := 0) κ m c) = nub1 κ m c := by
    constructor
    · intro h
      have h0 := congrArg (pairInclusion (by norm_num : (0 : ℝ) ≤ 2)) h
      rwa [S.incl_op2, pairInclusion_nub1] at h0
    · intro h
      refine pairInclusion_injective (by norm_num : (0 : ℝ) ≤ 2) ?_
      rwa [S.incl_op2, pairInclusion_nub1]
  have h2iff : S.op2 (nub1 (s := 2) κ m c) = -nub1 κ m c ↔
      S.op0 (nub1 (s := 0) κ m c) = -nub1 κ m c := by
    constructor
    · intro h
      have h0 := congrArg (pairInclusion (by norm_num : (0 : ℝ) ≤ 2)) h
      rwa [S.incl_op2, map_neg, pairInclusion_nub1] at h0
    · intro h
      refine pairInclusion_injective (by norm_num : (0 : ℝ) ≤ 2) ?_
      rwa [S.incl_op2, map_neg, pairInclusion_nub1]
  rw [repairedNubMinus_def]
  dsimp only [nubMinus]
  by_cases h1 : S.op2 (nub1 (s := 2) κ m c) = nub1 κ m c
  · have h1' := h1iff.1 h1
    rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h1'),
      pairInclusion_nub2]
  · have h1' : S.op0 (nub1 (s := 0) κ m c) ≠ nub1 κ m c := fun h ↦ h1 (h1iff.2 h)
    rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h1')]
    by_cases h2 : S.op2 (nub1 (s := 2) κ m c) = -nub1 κ m c
    · have h2' := h2iff.1 h2
      rw [ite_eq_left_of_eq_true _ _ (eq_true h2), ite_eq_left_of_eq_true _ _ (eq_true h2'),
        pairInclusion_nub1]
    · have h2' : S.op0 (nub1 (s := 0) κ m c) ≠ -nub1 κ m c := fun h ↦ h2 (h2iff.2 h)
      rw [ite_eq_right_of_eq_false _ _ (eq_false h2), ite_eq_right_of_eq_false _ _ (eq_false h2'),
        map_smul, map_sub, pairInclusion_nub2, S.incl_op2, pairInclusion_nub2]

theorem op0_nub0_eq_pos_or_neg {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ 4 V₁)
    (hV₂ : ContDiff ℝ 4 V₂) {κ m : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1)
    (hV₂'' : deriv (deriv V₂) 0 = κ) (hκ : 0 < κ) (S : DimerSymmetry V₁ V₂ m) :
    S.op0 (nub0 (s := 0)) = nub0 (s := 0) ∨ S.op0 (nub0 (s := 0)) = -nub0 (s := 0) := by
  have hderiv : pairDeriv (by norm_num : (0 : ℝ) + 1 ≤ 2) (S.op2 (nub0 (s := 2))) = 0 := by
    have hd0 : pairDeriv (by norm_num : (0 : ℝ) + 1 ≤ 2) (nub0 (s := 2)) = 0 := by
      apply ext_coeffPair; intro n
      rcases eq_or_ne n 0 with rfl | hn
      · simp [nub0_def]
      · simp [nub0_def, hn]
    rw [S.anticomm_deriv, hd0, map_zero, neg_zero]
  have hc_zero : ∀ n : ℤ, n ≠ 0 → coeffPair (S.op2 (nub0 (s := 2))) n = 0 := by
    intro n hn
    have hcn := congrArg (fun u ↦ coeffPair u n) hderiv
    rw [coeffPair_pairDeriv, coeffPair_zero] at hcn
    have hin : ((I * (n : ℂ)) : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (Int.cast_ne_zero.2 hn)
    exact (smul_eq_zero.1 hcn).resolve_left hin
  have hL : linL 0 2 (by norm_num) κ m 0 0 (S.op2 (nub0 (s := 2))) = 0 := by
    rw [lem_Scal_linL hV₁ hV₂ hV₁'' hV₂'' S 0 0 (nub0 (s := 2)), linL_nub0, map_zero]
  have hc0_eq : coeffPair (S.op2 (nub0 (s := 2))) 0 0 =
      coeffPair (S.op2 (nub0 (s := 2))) 0 1 := by
    have h0 := congrArg (fun u ↦ (coeffPair u 0) 0) hL
    simp only [coeffPair_linL, Int.cast_zero, mul_zero, coeffPair_zero, PiLp.zero_apply,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      symbolL_zero_zero, symbolL_zero_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Complex.ofReal_zero, neg_zero, zero_add, Complex.exp_zero] at h0
    have hk : ((1 + κ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
    have hsub : ((1 + κ : ℝ) : ℂ) *
        (coeffPair (S.op2 (nub0 (s := 2))) 0 0 - coeffPair (S.op2 (nub0 (s := 2))) 0 1) = 0 := by
      push_cast at h0 ⊢; linear_combination h0
    exact sub_eq_zero.1 ((mul_eq_zero.1 hsub).resolve_left hk)
  let α : ℝ := √2 * (coeffPair (S.op2 (nub0 (s := 2))) 0 0).re
  have hS_eq : S.op2 (nub0 (s := 2)) = α • nub0 (s := 2) := by
    apply ext_coeffPair; intro n
    rcases eq_or_ne n 0 with rfl | hn
    · have hre : coeffPair (S.op2 (nub0 (s := 2))) 0 0 =
          ((coeffPair (S.op2 (nub0 (s := 2))) 0 0).re : ℂ) :=
        Complex.ext rfl (by simpa using im_coeffPair_zero (S.op2 (nub0 (s := 2))) 0)
      have hs2 : (√2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 zero_lt_two).ne'
      ext i; fin_cases i
      · change coeffPair (S.op2 (nub0 (s := 2))) 0 0 = coeffPair (α • nub0 (s := 2)) 0 0
        rw [hre, coeffPair_smul, PiLp.smul_apply, Complex.real_smul]
        conv_rhs => rw [nub0_def, coeffPair_pairConstMode]
        simp only [Matrix.cons_val_zero, Pi.single_eq_same]
        dsimp [α]; push_cast; field_simp [hs2]
      · change coeffPair (S.op2 (nub0 (s := 2))) 0 1 = coeffPair (α • nub0 (s := 2)) 0 1
        rw [← hc0_eq, hre, coeffPair_smul, PiLp.smul_apply, Complex.real_smul]
        conv_rhs => rw [nub0_def, coeffPair_pairConstMode]
        simp only [Matrix.cons_val_one, Pi.single_eq_same]
        dsimp [α]; push_cast; field_simp [hs2]
    · rw [hc_zero n hn, coeffPair_smul]
      ext i; fin_cases i <;> simp [nub0_def, hn]
  have h0_eq : S.op0 (nub0 (s := 0)) = α • nub0 (s := 0) := by
    have h' := congrArg (pairInclusion (by norm_num : (0 : ℝ) ≤ 2)) hS_eq
    rwa [S.incl_op2, pairInclusion_nub0, map_smul, pairInclusion_nub0] at h'
  have hsq : α ^ 2 = 1 := by
    have hi : (α ^ 2) • nub0 (s := 0) = (1 : ℝ) • nub0 (s := 0) := by
      calc (α ^ 2) • nub0 (s := 0) = α • (α • nub0 (s := 0)) := by rw [sq, mul_smul]
        _ = α • S.op0 (nub0 (s := 0)) := by rw [h0_eq]
        _ = S.op0 (α • nub0 (s := 0)) := (map_smul _ _ _).symm
        _ = S.op0 (S.op0 (nub0 (s := 0))) := by rw [h0_eq]
        _ = nub0 (s := 0) := S.involution _
        _ = (1 : ℝ) • nub0 (s := 0) := (one_smul _ _).symm
    have hne : nub0 (s := 0) ≠ 0 := by
      intro h0
      have hn := congrArg (fun u ↦ inner ℝ u u) h0
      have h1 := (nub0_orthonormal_nub1_nub2 (m := 1) (c := 0) (κ := 1) (by
        rw [Nu_c_def]; norm_num; positivity)).1
      rw [h1] at hn; norm_num at hn
    exact smul_left_injective ℝ hne hi
  rcases sq_eq_one_iff.1 hsq with h | h <;> rw [h] at h0_eq <;> [left; right] <;> simpa using h0_eq

theorem op2_mem_ZcSpace {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ 4 V₁) (hV₂ : ContDiff ℝ 4 V₂)
    {κ m c : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|)
    (S : DimerSymmetry V₁ V₂ m) {ν : SobolevPair 2} (hν : ν ∈ ZcSpace (s := 2) κ m c) :
    S.op2 ν ∈ ZcSpace (s := 2) κ m c := by
  have hν_X := ZcSpace_le_XScale 2 (by norm_num) κ m c hν
  have h0_mem : inner ℝ (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) (S.op2 ν)) nub0 = 0 := by
    rw [S.incl_op2, S.selfAdjoint]
    rcases op0_nub0_eq_pos_or_neg hV₁ hV₂ hV₁'' hV₂'' hκ S with h | h
    · rw [h]; exact (mem_XScale_iff (by norm_num : (0 : ℝ) ≤ 2) ν).1 hν_X
    · rw [h, inner_neg_right, (mem_XScale_iff (by norm_num : (0 : ℝ) ≤ 2) ν).1 hν_X, neg_zero]
  have hL0 : linL 0 2 (by norm_num) κ m c (criticalFreq κ m c) (S.op2 ν) = 0 := by
    rw [lem_Scal_linL hV₁ hV₂ hV₁'' hV₂'' S c (criticalFreq κ m c) ν]
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 ((mem_ZcSpace_iff κ m c ν).1 hν)
    simp [map_add, map_smul, linL_nub1, linL_nub2]
  rw [← ker_linL_inter_XSpace_eq_ZcSpace hκ hm hhet hc, Submodule.mem_inf, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, mem_XSpace_iff]
  exact ⟨hL0, h0_mem⟩

/-- Parity of the symmetry-adapted eigenvectors (`lem: nub-pm` (i)):
`S ν_+^c = ν_+^c` and `S ν_-^c = -ν_-^c`. -/
theorem lem_nub_pm_sym {V₁ V₂ : ℝ → ℝ} {m : ℝ} (S : DimerSymmetry V₁ V₂ m) (κ c : ℝ) :
    S.op2 (nubPlus S κ c) = nubPlus S κ c ∧
      S.op2 (nubMinus S κ c) = -nubMinus S κ c := by
  classical
  constructor
  · dsimp only [nubPlus]
    split_ifs with h1 h2
    · exact h1
    · have h2' : S.op2 (nub1 (s := 2) κ m c) = (-1 : ℝ) • nub1 κ m c := by rwa [neg_one_smul]
      exact ((lem_Scal_nub_iff S κ c (-1)).1 h2').trans (by simp)
    · rw [map_smul, map_add, S.op2_involution, add_comm (S.op2 _)]
  · dsimp only [nubMinus]
    split_ifs with h1 h2
    · exact ((lem_Scal_nub_iff S κ c 1).1 (by simpa using h1)).trans (by simp)
    · exact h2
    · rw [map_smul, map_sub, S.op2_involution, ← neg_sub (nub2 (s := 2) κ m c), smul_neg]

theorem nubPlus_mem_ZcSpace {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ 4 V₁) (hV₂ : ContDiff ℝ 4 V₂)
    {κ m c : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|)
    (S : DimerSymmetry V₁ V₂ m) :
    nubPlus S κ c ∈ ZcSpace (s := 2) κ m c := by
  classical
  dsimp only [nubPlus]
  split_ifs
  · exact nub1_mem_ZcSpace κ m c
  · exact nub2_mem_ZcSpace κ m c
  · exact Submodule.smul_mem _ _ (add_mem (nub1_mem_ZcSpace κ m c)
      (op2_mem_ZcSpace hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc S (nub1_mem_ZcSpace κ m c)))

theorem nubMinus_mem_ZcSpace {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ 4 V₁) (hV₂ : ContDiff ℝ 4 V₂)
    {κ m c : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|)
    (S : DimerSymmetry V₁ V₂ m) :
    nubMinus S κ c ∈ ZcSpace (s := 2) κ m c := by
  classical
  dsimp only [nubMinus]
  split_ifs
  · exact nub2_mem_ZcSpace κ m c
  · exact nub1_mem_ZcSpace κ m c
  · exact Submodule.smul_mem _ _ (sub_mem (nub2_mem_ZcSpace κ m c)
      (op2_mem_ZcSpace hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc S (nub2_mem_ZcSpace κ m c)))

/-- Orthonormal basis property (`lem: nub-pm` (ii)): `ν_+^c` and `ν_-^c` form an `L²`-orthonormal
basis of `Z_c`. -/
theorem lem_nub_pm_orthonormal {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ 4 V₁) (hV₂ : ContDiff ℝ 4 V₂)
    {κ m c : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|)
    (S : DimerSymmetry V₁ V₂ m) :
    inner ℝ (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) (nubPlus S κ c))
        (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) (nubPlus S κ c)) = 1 ∧
      inner ℝ (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) (nubMinus S κ c))
        (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) (nubMinus S κ c)) = 1 ∧
      inner ℝ (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) (nubPlus S κ c))
        (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) (nubMinus S κ c)) = 0 ∧
      Submodule.span ℝ ({nubPlus S κ c, nubMinus S κ c} : Set (SobolevPair 2)) =
        ZcSpace (s := 2) κ m c := by
  classical
  obtain ⟨_, h11, h22, _, _, h12⟩ :=
    nub0_orthonormal_nub1_nub2 (m := m) (Nu_c_pos hκ hm hhet hc).ne'
  have h21 : inner ℝ (nub2 (s := 0) κ m c) (nub1 κ m c) = 0 := by rw [real_inner_comm]; exact h12
  have hp_norm : inner ℝ (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) (nubPlus S κ c))
      (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) (nubPlus S κ c)) = 1 := by
    dsimp only [nubPlus]
    split_ifs with h1 h2
    · simpa using h11
    · simpa using h22
    · have hne : nub1 (s := 0) κ m c + S.op0 (nub1 (s := 0) κ m c) ≠ 0 := by
        intro h0
        have heq : S.op0 (nub1 (s := 0) κ m c) = -nub1 (s := 0) κ m c :=
          eq_neg_of_add_eq_zero_right h0
        apply h2; refine pairInclusion_injective (by norm_num : (0 : ℝ) ≤ 2) ?_
        rwa [S.incl_op2, map_neg, pairInclusion_nub1]
      have hn : ‖nub1 (s := 0) κ m c + S.op0 (nub1 (s := 0) κ m c)‖ ≠ 0 := norm_ne_zero_iff.2 hne
      simp only [map_smul, map_add, pairInclusion_nub1, S.incl_op2, inner_smul_left,
        inner_smul_right, conj_trivial, real_inner_self_eq_norm_sq]
      field_simp [hn]
  have hm_norm : inner ℝ (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) (nubMinus S κ c))
      (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) (nubMinus S κ c)) = 1 := by
    dsimp only [nubMinus]
    split_ifs with h1 h2
    · simpa using h22
    · simpa using h11
    · have hne : nub2 (s := 0) κ m c - S.op0 (nub2 (s := 0) κ m c) ≠ 0 := by
        intro h0
        have heq : S.op0 (nub2 (s := 0) κ m c) = nub2 (s := 0) κ m c := (sub_eq_zero.1 h0).symm
        apply h2
        rw [← neg_one_smul ℝ (nub1 (s := 2) κ m c)]
        refine (lem_Scal_nub_iff S κ c (-1)).2 ?_
        refine pairInclusion_injective (by norm_num : (0 : ℝ) ≤ 2) ?_
        rw [S.incl_op2, map_smul, neg_neg, one_smul, pairInclusion_nub2]; exact heq
      have hn : ‖nub2 (s := 0) κ m c - S.op0 (nub2 (s := 0) κ m c)‖ ≠ 0 := norm_ne_zero_iff.2 hne
      simp only [map_smul, map_sub, pairInclusion_nub2, S.incl_op2, inner_smul_left,
        inner_smul_right, conj_trivial, real_inner_self_eq_norm_sq]
      field_simp [hn]
  have hpm_ortho : inner ℝ (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) (nubPlus S κ c))
      (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) (nubMinus S κ c)) = 0 := by
    have hsym := lem_nub_pm_sym S κ c
    have heq : inner ℝ (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) (nubPlus S κ c))
        (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) (nubMinus S κ c)) =
        -inner ℝ (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) (nubPlus S κ c))
          (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) (nubMinus S κ c)) := by
      calc inner ℝ (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) (nubPlus S κ c))
            (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) (nubMinus S κ c))
          = inner ℝ (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) (S.op2 (nubPlus S κ c)))
              (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) (nubMinus S κ c)) := by rw [hsym.1]
        _ = inner ℝ (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) (nubPlus S κ c))
              (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) (S.op2 (nubMinus S κ c))) := by
              rw [S.incl_op2, S.selfAdjoint, ← S.incl_op2]
        _ = -inner ℝ (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) (nubPlus S κ c))
              (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) (nubMinus S κ c)) := by
              rw [hsym.2, map_neg, inner_neg_right]
    linarith
  have hspan : Submodule.span ℝ ({nubPlus S κ c, nubMinus S κ c} : Set (SobolevPair 2)) =
      ZcSpace (s := 2) κ m c := by
    have hle : Submodule.span ℝ ({nubPlus S κ c, nubMinus S κ c} : Set (SobolevPair 2)) ≤
        ZcSpace (s := 2) κ m c := by
      rw [Submodule.span_le]
      intro x hx
      rcases hx with rfl | rfl
      · exact nubPlus_mem_ZcSpace hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc S
      · exact nubMinus_mem_ZcSpace hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc S
    refine le_antisymm hle ?_
    rw [ZcSpace_def, Submodule.span_le]
    intro v hv
    by_cases h1 : S.op2 (nub1 κ m c) = nub1 κ m c
    · have hp : nubPlus S κ c = nub1 κ m c := by simp [nubPlus, h1]
      have hm_eq : nubMinus S κ c = nub2 κ m c := by simp [nubMinus, h1]
      rw [hp, hm_eq]; exact Submodule.subset_span hv
    · by_cases h2 : S.op2 (nub1 κ m c) = -nub1 κ m c
      · have hp : nubPlus S κ c = nub2 κ m c := by
          dsimp only [nubPlus]
          rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
            ite_eq_left_of_eq_true _ _ (eq_true h2)]
        have hm_eq : nubMinus S κ c = nub1 κ m c := by
          dsimp only [nubMinus]
          rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
            ite_eq_left_of_eq_true _ _ (eq_true h2)]
        rw [hp, hm_eq, Set.pair_comm]; exact Submodule.subset_span hv
      · have hS1_mem := op2_mem_ZcSpace hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc S
          (nub1_mem_ZcSpace κ m c)
        obtain ⟨a₁, a₂, hS1⟩ := Submodule.mem_span_pair.1
          ((mem_ZcSpace_iff κ m c _).1 hS1_mem)
        have hS1' : S.op2 (nub1 (s := 2) κ m c) = a₁ • nub1 κ m c + a₂ • nub2 κ m c := hS1.symm
        have hS1_0 : S.op0 (nub1 (s := 0) κ m c) = a₁ • nub1 κ m c + a₂ • nub2 κ m c := by
          have hi := congrArg (pairInclusion (by norm_num : (0 : ℝ) ≤ 2)) hS1'
          rwa [S.incl_op2, map_add, map_smul, map_smul, pairInclusion_nub1, pairInclusion_nub2]
            at hi
        have hS2' : S.op2 (nub2 (s := 2) κ m c) = a₂ • nub1 κ m c - a₁ • nub2 κ m c := by
          refine pairInclusion_injective (by norm_num : (0 : ℝ) ≤ 2) ?_
          have hd := congrArg (pairDeriv (by norm_num : (0 : ℝ) + 1 ≤ 2)) hS1'
          rw [S.anticomm_deriv, pairDeriv_nub1, map_neg, neg_neg, map_add, map_smul, map_smul,
            pairDeriv_nub1, pairDeriv_nub2] at hd
          rw [S.incl_op2, pairInclusion_nub2, hd, map_sub, map_smul, map_smul,
            pairInclusion_nub1, pairInclusion_nub2]
          simp [smul_neg]; abel
        have ha_sq : a₁ ^ 2 + a₂ ^ 2 = 1 := by
          have hi : inner ℝ (S.op0 (nub1 (s := 0) κ m c)) (S.op0 (nub1 (s := 0) κ m c)) = 1 := by
            rw [S.selfAdjoint, S.involution, h11]
          rw [hS1_0] at hi
          simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
            conj_trivial, h11, h12, h21, h22] at hi
          linarith
        have ha1_ne : 1 + a₁ ≠ 0 := by
          intro heq
          have ha1_m : a₁ = -1 := by linarith
          rw [ha1_m] at ha_sq
          have ha2_0 : a₂ = 0 := by nlinarith
          apply h2; rw [hS1', ha1_m, ha2_0, zero_smul, add_zero, neg_one_smul]
        let α := ‖nub1 (s := 0) κ m c + S.op0 (nub1 (s := 0) κ m c)‖
        let β := ‖nub2 (s := 0) κ m c - S.op0 (nub2 (s := 0) κ m c)‖
        have hp_eq : nubPlus S κ c = α⁻¹ • ((1 + a₁) • nub1 κ m c + a₂ • nub2 κ m c) := by
          dsimp only [nubPlus, α]
          rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
            ite_eq_right_of_eq_false _ _ (eq_false h2), hS1']
          congr 1; module
        have hm_eq : nubMinus S κ c = β⁻¹ • ((-a₂) • nub1 κ m c + (1 + a₁) • nub2 κ m c) := by
          dsimp only [nubMinus, β]
          rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
            ite_eq_right_of_eq_false _ _ (eq_false h2), hS2']
          congr 1; module
        have hdet : (1 + a₁) ^ 2 + a₂ ^ 2 = 2 * (1 + a₁) := by linear_combination ha_sq
        have hdet_ne : 2 * (1 + a₁) ≠ 0 := mul_ne_zero two_ne_zero ha1_ne
        have hα : α ≠ 0 := norm_ne_zero_iff.2 fun h0 ↦ h2 (pairInclusion_injective
          (by norm_num : (0 : ℝ) ≤ 2) (by
            rw [S.incl_op2, map_neg, pairInclusion_nub1]; exact eq_neg_of_add_eq_zero_right h0))
        have hβ : β ≠ 0 := norm_ne_zero_iff.2 fun h0 ↦ by
          apply h2
          rw [← neg_one_smul ℝ (nub1 (s := 2) κ m c)]
          refine (lem_Scal_nub_iff S κ c (-1)).2 ?_
          refine pairInclusion_injective (by norm_num : (0 : ℝ) ≤ 2) ?_
          rw [S.incl_op2, map_smul, neg_neg, one_smul, pairInclusion_nub2]
          exact (sub_eq_zero.1 h0).symm
        have hn1_comb : ((1 + a₁) / (2 * (1 + a₁)) * α) • nubPlus S κ c -
            (a₂ / (2 * (1 + a₁)) * β) • nubMinus S κ c = nub1 (s := 2) κ m c := by
          rw [hp_eq, hm_eq, smul_smul, smul_smul,
            mul_assoc _ α α⁻¹, mul_inv_cancel₀ hα, mul_one,
            mul_assoc _ β β⁻¹, mul_inv_cancel₀ hβ, mul_one,
            smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
          have hc1 : (1 + a₁) / (2 * (1 + a₁)) * (1 + a₁) - a₂ / (2 * (1 + a₁)) * -a₂ = 1 := by
            field_simp [hdet_ne]; linear_combination hdet
          have hc2 : (1 + a₁) / (2 * (1 + a₁)) * a₂ - a₂ / (2 * (1 + a₁)) * (1 + a₁) = 0 := by
            field_simp [hdet_ne]; ring
          have hlin : ((1 + a₁) / (2 * (1 + a₁)) * (1 + a₁)) • nub1 (s := 2) κ m c +
              ((1 + a₁) / (2 * (1 + a₁)) * a₂) • nub2 (s := 2) κ m c -
              ((a₂ / (2 * (1 + a₁)) * -a₂) • nub1 (s := 2) κ m c +
                (a₂ / (2 * (1 + a₁)) * (1 + a₁)) • nub2 (s := 2) κ m c) =
              ((1 + a₁) / (2 * (1 + a₁)) * (1 + a₁) -
                a₂ / (2 * (1 + a₁)) * -a₂) • nub1 (s := 2) κ m c +
              ((1 + a₁) / (2 * (1 + a₁)) * a₂ -
                a₂ / (2 * (1 + a₁)) * (1 + a₁)) • nub2 (s := 2) κ m c := by
            module
          rw [hlin, hc1, hc2, one_smul, zero_smul, add_zero]
        have hn2_comb : (a₂ / (2 * (1 + a₁)) * α) • nubPlus S κ c +
            ((1 + a₁) / (2 * (1 + a₁)) * β) • nubMinus S κ c = nub2 (s := 2) κ m c := by
          rw [hp_eq, hm_eq, smul_smul, smul_smul,
            mul_assoc _ α α⁻¹, mul_inv_cancel₀ hα, mul_one,
            mul_assoc _ β β⁻¹, mul_inv_cancel₀ hβ, mul_one,
            smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
          have hc1 : a₂ / (2 * (1 + a₁)) * (1 + a₁) + (1 + a₁) / (2 * (1 + a₁)) * -a₂ = 0 := by
            field_simp [hdet_ne]; ring
          have hc2 : a₂ / (2 * (1 + a₁)) * a₂ + (1 + a₁) / (2 * (1 + a₁)) * (1 + a₁) = 1 := by
            field_simp [hdet_ne]; linear_combination hdet
          have hlin : (a₂ / (2 * (1 + a₁)) * (1 + a₁)) • nub1 (s := 2) κ m c +
              (a₂ / (2 * (1 + a₁)) * a₂) • nub2 (s := 2) κ m c +
              (((1 + a₁) / (2 * (1 + a₁)) * -a₂) • nub1 (s := 2) κ m c +
                ((1 + a₁) / (2 * (1 + a₁)) * (1 + a₁)) • nub2 (s := 2) κ m c) =
              (a₂ / (2 * (1 + a₁)) * (1 + a₁) +
                (1 + a₁) / (2 * (1 + a₁)) * -a₂) • nub1 (s := 2) κ m c +
              (a₂ / (2 * (1 + a₁)) * a₂ +
                (1 + a₁) / (2 * (1 + a₁)) * (1 + a₁)) • nub2 (s := 2) κ m c := by
            module
          rw [hlin, hc1, hc2, zero_smul, one_smul, zero_add]
        rcases hv with rfl | rfl
        · rw [SetLike.mem_coe, ← hn1_comb]
          exact sub_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
            (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        · rw [SetLike.mem_coe, ← hn2_comb]
          exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
            (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  exact ⟨hp_norm, hm_norm, hpm_ortho, hspan⟩

/-- Transversality on `ν_+^c` (`lem: nub-pm` (iii), repaired sign and magnitude infimum):
`⟨L_c'[ω_c] ν_+^c, ν_+^c⟩ = ⟨L_c'[ω_c] ν₁^c, ν₁^c⟩ < 0`, and its absolute value has strictly
positive infimum over `|c| > c_⋆`. -/
theorem lem_nub_pm_transv {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ 4 V₁) (hV₂ : ContDiff ℝ 4 V₂)
    {κ m : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ) (S : DimerSymmetry V₁ V₂ m) :
    (∀ {c : ℝ}, speedOfSound κ (1 / m) < |c| →
      inner ℝ (linLPrime 0 2 (by norm_num) κ m c (criticalFreq κ m c) (nubPlus S κ c))
          (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) (nubPlus S κ c)) =
        inner ℝ (linLPrime 0 2 (by norm_num) κ m c (criticalFreq κ m c) (nub1 κ m c))
          (nub1 κ m c) ∧
      inner ℝ (linLPrime 0 2 (by norm_num) κ m c (criticalFreq κ m c) (nubPlus S κ c))
          (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) (nubPlus S κ c)) < 0) ∧
    0 < sInf ((fun c ↦ |inner ℝ (linLPrime 0 2 (by norm_num) κ m c (criticalFreq κ m c)
      (nubPlus S κ c)) (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) (nubPlus S κ c))|) ''
      {c : ℝ | speedOfSound κ (1 / m) < |c|}) := by
  have heq : ∀ {c : ℝ}, speedOfSound κ (1 / m) < |c| →
      inner ℝ (linLPrime 0 2 (by norm_num) κ m c (criticalFreq κ m c) (nubPlus S κ c))
          (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) (nubPlus S κ c)) =
        inner ℝ (linLPrime 0 2 (by norm_num) κ m c (criticalFreq κ m c) (nub1 κ m c))
          (nub1 κ m c) := by
    intro c hc
    have hmem := nubPlus_mem_ZcSpace hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc S
    rw [mem_ZcSpace_iff] at hmem
    have hquad := inner_linLPrime_mem_span_nub1_nub2 (ω := criticalFreq κ m c) hmem
    have hnorm := (lem_nub_pm_orthonormal hV₁ hV₂ hV₁'' hV₂'' hκ hm hhet hc S).1
    rw [real_inner_self_eq_norm_sq] at hnorm
    rw [hquad, hnorm, one_mul]
  refine ⟨fun {c} hc ↦ ⟨heq hc, (heq hc).symm ▸ inner_linLPrime_nub1_self_lt_zero hκ hm hhet hc⟩,
    ?_⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_le_abs_inner_linLPrime_nub1 hκ hm hhet
  let c₀ : ℝ := speedOfSound κ (1 / m) + 1
  have hc₀ : c₀ ∈ {c : ℝ | speedOfSound κ (1 / m) < |c|} := by
    change speedOfSound κ (1 / m) < |c₀|; linarith [le_abs_self c₀]
  refine hδ_pos.trans_le (le_csInf ⟨_, ⟨c₀, hc₀, rfl⟩⟩ ?_)
  rintro _ ⟨c, hc, rfl⟩
  dsimp only
  rw [heq hc]; exact hδ c hc

end SymmetryOperators

/-! ### Section 5.2 (part 1): Symmetric function spaces and automatic vanishing -/

section SymmetricSpaces

/-- Symmetric periodic `L²` target space `Y_S = {η ∈ L²_per(ℝ²) | ⟨η, ν₀⟩ = 0 ∧ S η = η}`. -/
def YSym {V₁ V₂ : ℝ → ℝ} {m : ℝ} (S : DimerSymmetry V₁ V₂ m) : Submodule ℝ (SobolevPair 0) where
  carrier := {η | inner ℝ η nub0 = 0 ∧ S.op0 η = η}
  add_mem' {a b} ha hb := by
    change inner ℝ (a + b) nub0 = 0 ∧ S.op0 (a + b) = a + b
    change inner ℝ a nub0 = 0 ∧ S.op0 a = a at ha
    change inner ℝ b nub0 = 0 ∧ S.op0 b = b at hb
    exact ⟨by rw [inner_add_left, ha.1, hb.1, add_zero],
      by rw [map_add, ha.2, hb.2]⟩
  zero_mem' := ⟨inner_zero_left _, map_zero _⟩
  smul_mem' a {x} hx := by
    change inner ℝ (a • x) nub0 = 0 ∧ S.op0 (a • x) = a • x
    change inner ℝ x nub0 = 0 ∧ S.op0 x = x at hx
    exact ⟨by rw [inner_smul_left, conj_trivial, hx.1, mul_zero],
      by rw [map_smul, hx.2]⟩

@[simp]
theorem mem_YSym_iff {V₁ V₂ : ℝ → ℝ} {m : ℝ} (S : DimerSymmetry V₁ V₂ m) (η : SobolevPair 0) :
    η ∈ YSym S ↔ inner ℝ η nub0 = 0 ∧ S.op0 η = η := by rfl

theorem isClosed_YSym {V₁ V₂ : ℝ → ℝ} {m : ℝ} (S : DimerSymmetry V₁ V₂ m) :
    IsClosed (YSym S : Set (SobolevPair 0)) := by
  have heq : (YSym S : Set (SobolevPair 0)) =
      ((innerSL ℝ (nub0 (s := 0))) ⁻¹' {0}) ∩
        ((S.op0 - ContinuousLinearMap.id ℝ (SobolevPair 0)) ⁻¹' {0}) := by
    ext η; simp [real_inner_comm, sub_eq_zero]
  rw [heq]
  exact (isClosed_singleton.preimage (innerSL ℝ (nub0 (s := 0))).continuous).inter
    (isClosed_singleton.preimage
      (S.op0 - ContinuousLinearMap.id ℝ (SobolevPair 0)).continuous)

instance instCompleteSpaceYSym {V₁ V₂ : ℝ → ℝ} {m : ℝ} (S : DimerSymmetry V₁ V₂ m) :
    CompleteSpace (YSym S) :=
  (isClosed_YSym S).completeSpace_coe

/-- Symmetric periodic `H²` domain space `X_S = {φ ∈ H²_per(ℝ²) | ⟨φ, ν₀⟩ = 0 ∧ S φ = φ}`. -/
def XSym {V₁ V₂ : ℝ → ℝ} {m : ℝ} (S : DimerSymmetry V₁ V₂ m) : Submodule ℝ (SobolevPair 2) where
  carrier := {φ | inner ℝ (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) φ) nub0 = 0 ∧ S.op2 φ = φ}
  add_mem' {a b} ha hb := by
    change inner ℝ (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) (a + b)) nub0 = 0 ∧
      S.op2 (a + b) = a + b
    change inner ℝ (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) a) nub0 = 0 ∧ S.op2 a = a at ha
    change inner ℝ (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) b) nub0 = 0 ∧ S.op2 b = b at hb
    exact ⟨by rw [map_add, inner_add_left, ha.1, hb.1, add_zero],
      by rw [map_add, ha.2, hb.2]⟩
  zero_mem' := ⟨by simp, map_zero _⟩
  smul_mem' a {x} hx := by
    change inner ℝ (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) (a • x)) nub0 = 0 ∧
      S.op2 (a • x) = a • x
    change inner ℝ (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) x) nub0 = 0 ∧ S.op2 x = x at hx
    exact ⟨by rw [map_smul, inner_smul_left, conj_trivial, hx.1, mul_zero],
      by rw [map_smul, hx.2]⟩

@[simp]
theorem mem_XSym_iff {V₁ V₂ : ℝ → ℝ} {m : ℝ} (S : DimerSymmetry V₁ V₂ m) (φ : SobolevPair 2) :
    φ ∈ XSym S ↔
      inner ℝ (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) φ) nub0 = 0 ∧ S.op2 φ = φ := by rfl

theorem isClosed_XSym {V₁ V₂ : ℝ → ℝ} {m : ℝ} (S : DimerSymmetry V₁ V₂ m) :
    IsClosed (XSym S : Set (SobolevPair 2)) := by
  have heq : (XSym S : Set (SobolevPair 2)) =
      (((innerSL ℝ (nub0 (s := 0))).comp (pairInclusion (by norm_num : (0 : ℝ) ≤ 2))) ⁻¹' {0}) ∩
        ((S.op2 - ContinuousLinearMap.id ℝ (SobolevPair 2)) ⁻¹' {0}) := by
    ext φ; simp [real_inner_comm, sub_eq_zero]
  rw [heq]
  exact (isClosed_singleton.preimage
    ((innerSL ℝ (nub0 (s := 0))).comp (pairInclusion (by norm_num : (0 : ℝ) ≤ 2))).continuous).inter
    (isClosed_singleton.preimage
      (S.op2 - ContinuousLinearMap.id ℝ (SobolevPair 2)).continuous)

instance instCompleteSpaceXSym {V₁ V₂ : ℝ → ℝ} {m : ℝ} (S : DimerSymmetry V₁ V₂ m) :
    CompleteSpace (XSym S) :=
  (isClosed_XSym S).completeSpace_coe

/-- Invariance of `YSym S` under `Phib` for inputs `φ ∈ XSym S`. -/
theorem Phib_mem_YSym {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ 3 V₁) (hV₂ : ContDiff ℝ 3 V₂)
    {m : ℝ} (S : DimerSymmetry V₁ V₂ m) (c ω : ℝ) {φ : SobolevPair 2} (hφ : φ ∈ XSym S) :
    Phib V₁ V₂ m c φ ω ∈ YSym S := by
  rw [mem_YSym_iff]
  refine ⟨inner_Phib_nub0_eq_zero V₁ V₂ m c φ ω, ?_⟩
  rw [← lem_Scal_phib hV₁ hV₂ S c ω φ, ((mem_XSym_iff S φ).1 hφ).2]

/-- Automatic vanishing (`eqn: ip nub-`) of `⟨Φ_c(φ, ω), ν_-^c⟩ = 0` for all `φ ∈ XSym S`. -/
theorem inner_Phib_nubMinus_eq_zero {V₁ V₂ : ℝ → ℝ} (hV₁ : ContDiff ℝ 3 V₁)
    (hV₂ : ContDiff ℝ 3 V₂) {m : ℝ} (S : DimerSymmetry V₁ V₂ m) (κ c ω : ℝ)
    {φ : SobolevPair 2} (hφ : φ ∈ XSym S) :
    inner ℝ (Phib V₁ V₂ m c φ ω) (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) (nubMinus S κ c)) =
      0 := by
  have hY := (mem_YSym_iff S _).1 (Phib_mem_YSym hV₁ hV₂ S c ω hφ)
  have hneg : inner ℝ (Phib V₁ V₂ m c φ ω)
        (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) (nubMinus S κ c)) =
      -inner ℝ (Phib V₁ V₂ m c φ ω)
        (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) (nubMinus S κ c)) := by
    calc inner ℝ (Phib V₁ V₂ m c φ ω)
          (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) (nubMinus S κ c))
        = inner ℝ (S.op0 (Phib V₁ V₂ m c φ ω))
            (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) (nubMinus S κ c)) := by rw [hY.2]
      _ = inner ℝ (Phib V₁ V₂ m c φ ω)
            (S.op0 (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) (nubMinus S κ c))) :=
            S.selfAdjoint _ _
      _ = inner ℝ (Phib V₁ V₂ m c φ ω)
            (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) (S.op2 (nubMinus S κ c))) := by
            rw [← S.incl_op2]
      _ = -inner ℝ (Phib V₁ V₂ m c φ ω)
            (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) (nubMinus S κ c)) := by
            rw [(lem_nub_pm_sym S κ c).2, map_neg, inner_neg_right]
  linarith

end SymmetricSpaces

end Papers.arxiv_2412_17733
