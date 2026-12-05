module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Schöbi, Nicolas Lanzetti, Florian
   Dörfler, Raffaello D'Andrea, Antonio Terpin, "Distributionally Robust Linear Quadratic
   Gaussian Regulator with Stationary Distributions", arXiv:2410.22826,
   https://arxiv.org/abs/2410.22826. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22826.Algorithm

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Convergence of Regularized Iterated Best Response (Theorem 2 & Frank–Wolfe Equivalence)

Formalization of Sections III.A–III.C (`standalone.tex:71-93`, `convergence.tex`,
`technicalities.tex`, `equivalence.tex`) of `arXiv:2410.22826`:

1. **Theorem 2(a) — Simultaneous Damped Best Response (`thm:convergence` (a), `convergence.tex`)**:
   under step sizes $\alpha_k = \beta_k \in (0, 1]$ with $\beta_k \to 0$ and $\sum_k \beta_k =
   \infty$ and simultaneous updates ($\delta = 0$), the iterates $(K^{(k)}, \Sigma^{(k)})$ of
   Algorithm 1 converge in distance to the covariance saddle set, admit cluster points, have every
   accumulation point $(K^\star, \Sigma^\star)$ form a covariance saddle point on $\mathcal{K}
   \times \mathcal{G}$ (hence inducing a linear-Gaussian Nash equilibrium solving the DR-LQG
   problem), and satisfy $\mathcal{J}_{\mathrm{lin}}(K^{(k)}, \Sigma^{(k)}) \to \heartsuit$
   (`regularizedIBR_convergence_simultaneous`).
2. **Frank–Wolfe Equivalence (`equivalence.tex:20-76`)**: on $\mathcal{G}'$, the inner minimax
   envelope $g(\Sigma) := \min_{K \in \mathcal{K}'} \mathcal{J}_{\mathrm{lin}}(K, \Sigma)$
   (`drlqgEnvelope`) is concave and $L$-smooth with domain-restricted Danskin derivative
   `drlqgEnvelopeGrad`; for $\alpha_k = 1$ and $\delta = 1$, Algorithm 1 is step-by-step equivalent
   to Frank–Wolfe maximization of `drlqgEnvelope` on $\mathcal{G}'$
   (`isRegularizedIBRTraj_unit_alt_iff_frankWolfe`).
3. **Theorem 2(b) & $\mathcal{O}(1/k)$ Rate (`thm:convergence` (b), `equivalence.tex:78-90`)**:
   under $\alpha_k = 1$, $\delta = 1$, and $\beta_k \in [0, 1]$ with $\beta_k \to 0$ and $\sum_k
   \beta_k = \infty$, $(K^{(k+1)}, \Sigma^{(k)})$ admits cluster points, every accumulation point
   $(K^\star, \Sigma^\star)$ forms a covariance saddle point on $\mathcal{K} \times \mathcal{G}$
   inducing a linear-Gaussian Nash equilibrium solving DR-LQG, and
   $\mathcal{J}_{\mathrm{lin}}(K^{(k+1)}, \Sigma^{(k)}) \to \heartsuit$
   (`regularizedIBR_convergence_alternating`), with an explicit $\mathcal{O}(1/k)$ suboptimality
   bound under $\beta_k = 2 / (k + 2)$ (`regularizedIBR_rate_alternating`).
4. **Concrete Non-Vacuity Witness**: end-to-end instantiation of both regimes (a) and (b) and the
   $\mathcal{O}(1/k)$ rate on `unitDRLQGSystem 1` (`exists_unitDRLQG_convergence_witness`).

## Axioms

All results in this module rely only on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2410_22826

section PsdRetract

open Matrix MeasureTheory Optimization
open scoped MatrixOrder

/-- Continuous retraction $M \mapsto \sqrt{\mathrm{sym}(M)^\top \mathrm{sym}(M)}$ onto the positive
semidefinite cone, fixing every positive semidefinite matrix. -/
private def psdRetract {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    Matrix ι ι ℝ :=
  CFC.sqrt ((symPart M)ᵀ * symPart M)

private lemma posSemidef_psdRetract {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    (psdRetract M).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)

private lemma psdRetract_eq_self_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) : psdRetract S = S := by
  have hsym : symPart S = S := symPart_eq_self_of_isSymm hS.isHermitian.isSymm
  have htr : Sᵀ = S := hS.isHermitian.eq
  rw [psdRetract, hsym, htr]
  exact CFC.sqrt_unique rfl hS.nonneg

private lemma continuous_psdRetract {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Continuous (psdRetract (ι := ι)) := by
  have hsqrt : ContinuousOn (CFC.sqrt : Matrix ι ι ℝ → Matrix ι ι ℝ) {A | A.PosSemidef} := by
    open scoped Matrix.Norms.L2Operator in
    let _instAlg := Matrix.l2OpNormedAlgebraReal (n := ι) (𝕜 := ℝ)
    simpa only [Matrix.nonneg_iff_posSemidef] using
      (CFC.continuousOn_sqrt : ContinuousOn (CFC.sqrt : Matrix ι ι ℝ → Matrix ι ι ℝ) {A | 0 ≤ A})
  have hsq : Continuous (fun M : Matrix ι ι ℝ ↦ (symPart M)ᵀ * symPart M) :=
    continuous_symPart.matrix_transpose.mul continuous_symPart
  exact hsqrt.comp_continuous hsq fun M ↦ by
    change ((symPart M)ᵀ * symPart M).PosSemidef
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (symPart M)

end PsdRetract

open Filter GameTheory Matrix MeasureTheory Optimization ProbabilityTheory Set Topology WithLp
open scoped ENNReal InnerProductSpace Matrix.Norms.Elementwise MatrixOrder NNReal

/-! ### 1. Theorem 2(a): Simultaneous Damped Best Response (`thm:convergence` (a)) -/

section SimultaneousRegime

variable {T : ℕ} {n m p : Type*} [Fintype n] [Fintype m] [Fintype p] [DecidableEq n] [DecidableEq p]

private def drlqgRetractedCost (sys : DRLQGSystem T n m p)
    (K : Matrix (Fin T × m) (Fin T × p) ℝ)
    (sig : Matrix n n ℝ × Matrix n n ℝ × Matrix p p ℝ) : ℝ :=
  drlqgLinearCost sys K (psdRetract sig.1, psdRetract sig.2.1, psdRetract sig.2.2)

private lemma drlqgRetractedCost_eq_on_gelbrich (sys : DRLQGSystem T n m p)
    (K : Matrix (Fin T × m) (Fin T × p) ℝ)
    {sig : Matrix n n ℝ × Matrix n n ℝ × Matrix p p ℝ}
    (hsig : sig ∈ gelbrichAmbiguitySet sys) :
    drlqgRetractedCost sys K sig = drlqgLinearCost sys K sig := by
  rw [drlqgRetractedCost, psdRetract_eq_self_of_posSemidef hsig.1.1,
    psdRetract_eq_self_of_posSemidef hsig.2.1.1, psdRetract_eq_self_of_posSemidef hsig.2.2.1]

/-- **Theorem 2(a) (`thm:convergence` (a), `convergence.tex`)**: under simultaneous updates
(`δ = false`) with step sizes $\alpha_k = \beta_k \in (0, 1]$, $\beta_k \to 0$, and
$\sum_{k=0}^\infty \beta_k = \infty$, any Algorithm 1 trajectory `(KSeq, sigSeq)` satisfies:
1. Distance convergence to the covariance saddle set on $\mathcal{K}'' \times \mathcal{G}'$;
2. Existence of cluster points of `(KSeq k, sigSeq k)`;
3. Every accumulation point `(KStar, sigStar)` lies in $\mathcal{K}' \times \mathcal{G}'$, is a
   saddle point of `drlqgLinearCost sys` on $\mathcal{K} \times \mathcal{G}$, and induces a
   linear-Gaussian Nash equilibrium solving the DR-LQG control problem;
4. Value convergence `drlqgLinearCost sys (KSeq k) (sigSeq k) → upperSecurityLevel sys`. -/
theorem regularizedIBR_convergence_simultaneous {sys : DRLQGSystem T n m p}
    {β : ℕ → ℝ}
    {KSeq : ℕ → Matrix (Fin T × m) (Fin T × p) ℝ}
    {sigSeq : ℕ → Matrix n n ℝ × Matrix n n ℝ × Matrix p p ℝ}
    (htraj : IsRegularizedIBRTraj sys β β false KSeq sigSeq)
    (hβ_pos : ∀ k, 0 < β k) (hβ_le : ∀ k, β k ≤ 1)
    (hβ_zero : Tendsto β atTop (𝓝 0)) (hβ_div : ¬ Summable β) :
    Tendsto (fun k ↦ Metric.infDist (KSeq k, sigSeq k)
        (saddleSet (drlqgAugReducedGainSet sys) (reducedGelbrichAmbiguitySet sys)
          (drlqgLinearCost sys))) atTop (𝓝 0) ∧
      (∃ KStar ∈ drlqgReducedGainSet sys, ∃ sigStar ∈ reducedGelbrichAmbiguitySet sys,
        MapClusterPt (KStar, sigStar) atTop (fun k ↦ (KSeq k, sigSeq k))) ∧
      (∀ KStar sigStar, MapClusterPt (KStar, sigStar) atTop (fun k ↦ (KSeq k, sigSeq k)) →
        KStar ∈ drlqgReducedGainSet sys ∧
          sigStar ∈ reducedGelbrichAmbiguitySet sys ∧
          IsSaddlePointOn (causalGainSet T m p) (gelbrichAmbiguitySet sys)
            (drlqgLinearCost sys) KStar sigStar ∧
          IsDRLQGNashEquilibrium sys (drlqgPolicyOfGain sys KStar)
            (gaussianDisturbanceMeasure T sigStar.1 sigStar.2.1 sigStar.2.2) ∧
          IsMinOn (drlqgWorstCaseCost sys) (measurablePolicySet T m p)
            (drlqgPolicyOfGain sys KStar)) ∧
      Tendsto (fun k ↦ drlqgLinearCost sys (KSeq k) (sigSeq k)) atTop
        (𝓝 (upperSecurityLevel sys)) := by
  let X := drlqgAugReducedGainSet sys
  let Y := reducedGelbrichAmbiguitySet sys
  let J := drlqgLinearCost sys
  let Jext := drlqgRetractedCost sys
  have hX_ne : X.Nonempty := nonempty_drlqgAugReducedGainSet sys
  have hX_comp : IsCompact X := isCompact_drlqgAugReducedGainSet sys
  have hY_ne : Y.Nonempty :=
    ⟨nominalCovTriple sys, nominalCovTriple_mem_reducedGelbrichAmbiguitySet sys⟩
  have hY_comp : IsCompact Y := isCompact_reducedGelbrichAmbiguitySet sys
  have hJ_eq_Y : ∀ K, ∀ sig ∈ Y, Jext K sig = J K sig := fun K sig hsig ↦
    drlqgRetractedCost_eq_on_gelbrich sys K
      (reducedGelbrichAmbiguitySet_subset_gelbrichAmbiguitySet sys hsig)
  have hJext_cont : Continuous (Function.uncurry Jext) := by
    have hmap : Continuous (fun q : Matrix (Fin T × m) (Fin T × p) ℝ ×
        (Matrix n n ℝ × Matrix n n ℝ × Matrix p p ℝ) ↦
        (q.1, (psdRetract q.2.1, psdRetract q.2.2.1, psdRetract q.2.2.2))) :=
      continuous_fst.prodMk
        ((continuous_psdRetract.comp (continuous_fst.comp continuous_snd)).prodMk
          ((continuous_psdRetract.comp
              (continuous_fst.comp (continuous_snd.comp continuous_snd))).prodMk
            (continuous_psdRetract.comp
              (continuous_snd.comp (continuous_snd.comp continuous_snd)))))
    exact (continuous_purifiedLinearCost sys.P sys.Q sys.R sys.A sys.B sys.C).comp hmap
  obtain ⟨L, hL_raw⟩ := exists_lipschitzOnWith_purifiedLinearCost
    sys.P sys.Q sys.R sys.A sys.B sys.C hX_comp.isBounded hY_comp.isBounded
  have hJext_lip : LipschitzOnWith L (Function.uncurry Jext) (X ×ˢ Y) := fun q₁ hq₁ q₂ hq₂ ↦ by
    change edist (Jext q₁.1 q₁.2) (Jext q₂.1 q₂.2) ≤ L * edist q₁ q₂
    rw [hJ_eq_Y q₁.1 q₁.2 hq₁.2, hJ_eq_Y q₂.1 q₂.2 hq₂.2]
    exact hL_raw hq₁ hq₂
  have hJext_conv : ∀ sig, ConvexOn ℝ X (fun K ↦ Jext K sig) := fun sig ↦
    convexOn_purifiedLinearCost_gain sys.hP sys.hQ (fun t ↦ (sys.hR t).posSemidef)
      sys.A sys.B sys.C (posSemidef_psdRetract sig.1) (posSemidef_psdRetract sig.2.1)
      (posSemidef_psdRetract sig.2.2) (convex_drlqgAugReducedGainSet sys)
  have hJext_conc : ∀ K, ConcaveOn ℝ Y (fun sig ↦ Jext K sig) := fun K ↦
    (concaveOn_purifiedLinearCost_cov sys.P sys.Q sys.R sys.A sys.B sys.C K
      (convex_reducedGelbrichAmbiguitySet sys)).congr fun sig hsig ↦ (hJ_eq_Y K sig hsig).symm
  obtain ⟨hmem_seq, hK_step⟩ := mem_augReduced_of_isRegularizedIBRTraj htraj
    (fun k ↦ (hβ_pos k).le) hβ_le (fun k ↦ (hβ_pos k).le) hβ_le
  choose sigBR hsigBR_mem hsigBR_max hsig_step using fun k ↦ (htraj.2.2 k).2
  have h0_mem : (KSeq 0, sigSeq 0) ∈ X ×ˢ Y := ⟨(hmem_seq 0).1, (hmem_seq 0).2⟩
  have hBR : ∀ k, (engineerTurn sys (sigSeq k), sigBR k) ∈
      bestResponseSet X Y Jext (KSeq k, sigSeq k) := by
    intro k
    rw [mem_bestResponseSet_iff]
    obtain ⟨-, heng_aug, -, -, -, heng_min, -⟩ := engineerTurn_spec (hmem_seq k).2
    have hdev_maxY := isMaxOn_gelbrichAmbiguitySet_iff_reduced.mp (hsigBR_max k)
    refine ⟨⟨heng_aug, fun K' hK' ↦ ?_⟩, ⟨hsigBR_mem k, fun y' hy' ↦ ?_⟩⟩
    · rw [hJ_eq_Y _ _ (hmem_seq k).2, hJ_eq_Y _ _ (hmem_seq k).2]
      exact heng_min hK'
    · rw [hJ_eq_Y _ _ hy', hJ_eq_Y _ _ (hsigBR_mem k)]
      exact hdev_maxY hy'
  obtain ⟨hinf, hclus, hpay⟩ := dampedBestResponse_convergence
    hX_ne hX_comp hY_ne hY_comp hJext_cont hJext_lip hJext_conv hJext_conc
    hβ_pos hβ_le hβ_zero hβ_div h0_mem hK_step hsig_step hBR
  have hsaddle_eq : saddleSet X Y Jext = saddleSet X Y J := by
    ext ⟨K, sig⟩
    simp only [mem_saddleSet_iff, mem_prod]
    refine and_congr_right fun ⟨_, hsig⟩ ↦ forall₂_congr fun K' _ ↦ forall₂_congr fun y' hy' ↦ ?_
    rw [hJ_eq_Y K y' hy', hJ_eq_Y K' sig hsig]
  have hmmin_eq : maximinValue X Y Jext = upperSecurityLevel sys := by
    obtain ⟨KStar, hKStar_red, sigStar, hsigStar_Y, -, hs_aug, hs_full⟩ :=
      exists_drlqg_covariance_saddlePoint sys
    have hKStar_X := drlqgReducedGainSet_subset_augReducedGainSet sys hKStar_red
    have hs_ext : IsSaddlePointOn X Y Jext KStar sigStar := fun K' hK' y' hy' ↦ by
      rw [hJ_eq_Y KStar y' hy', hJ_eq_Y K' sigStar hsigStar_Y]
      exact hs_aug K' hK' y' hy'
    have hb_below : ∀ y ∈ Y, BddBelow ((fun K ↦ Jext K y) '' X) := fun y hy ↦ by
      refine ⟨0, ?_⟩
      rintro _ ⟨K, _, rfl⟩
      dsimp only
      rw [hJ_eq_Y K y hy]
      have hyG := reducedGelbrichAmbiguitySet_subset_gelbrichAmbiguitySet sys hy
      exact drlqgLinearCost_nonneg sys K hyG.1.1 hyG.2.1.1 hyG.2.2.1
    obtain ⟨-, -, -, -, -, -, hup⟩ := isDRLQGNashEquilibrium_of_covariance_saddlePoint
      (drlqgReducedGainSet_subset_causalGainSet sys hKStar_red)
      (reducedGelbrichAmbiguitySet_subset_gelbrichAmbiguitySet sys hsigStar_Y) hs_full
    rw [maximinValue_eq_of_isSaddlePointOn hKStar_X hsigStar_Y hs_ext hb_below,
      hJ_eq_Y KStar sigStar hsigStar_Y, hup]
  have hclus_lift : ∀ KStar sigStar,
      MapClusterPt (KStar, sigStar) atTop (fun k ↦ (KSeq k, sigSeq k)) →
      KStar ∈ drlqgReducedGainSet sys ∧
        sigStar ∈ Y ∧
        IsSaddlePointOn (causalGainSet T m p) (gelbrichAmbiguitySet sys) J KStar sigStar ∧
        IsDRLQGNashEquilibrium sys (drlqgPolicyOfGain sys KStar)
          (gaussianDisturbanceMeasure T sigStar.1 sigStar.2.1 sigStar.2.2) ∧
        IsMinOn (drlqgWorstCaseCost sys) (measurablePolicySet T m p)
          (drlqgPolicyOfGain sys KStar) := by
    intro KStar sigStar hcl
    have hmem_s : (KStar, sigStar) ∈ saddleSet X Y J := hsaddle_eq ▸ hclus (KStar, sigStar) hcl
    rw [mem_saddleSet_iff] at hmem_s
    obtain ⟨⟨hKStar_X, hsigStar_Y⟩, hs_aug⟩ := hmem_s
    have hiff := isSaddlePointOn_reduced_iff_full
      (drlqgReducedGainSet_subset_augReducedGainSet sys)
      (drlqgAugReducedGainSet_subset_causalGainSet sys) hKStar_X hsigStar_Y
    have hs_full := hiff.1.mp hs_aug
    have hKStar_red := hiff.2 hs_aug
    obtain ⟨-, -, -, -, hne, -, -⟩ := isDRLQGNashEquilibrium_of_covariance_saddlePoint
      (drlqgReducedGainSet_subset_causalGainSet sys hKStar_red)
      (reducedGelbrichAmbiguitySet_subset_gelbrichAmbiguitySet sys hsigStar_Y) hs_full
    exact ⟨hKStar_red, hsigStar_Y, hs_full, hne,
      (isMinOn_drlqgWorstCaseCost_of_isDRLQGNashEquilibrium hne).1⟩
  have h_in : Tendsto (fun k ↦ (KSeq k, sigSeq k)) atTop (𝓟 (X ×ˢ Y)) :=
    tendsto_principal.2 (Eventually.of_forall fun k ↦ ⟨(hmem_seq k).1, (hmem_seq k).2⟩)
  obtain ⟨⟨KStar₀, sigStar₀⟩, -, hcl₀⟩ := (hX_comp.prod hY_comp).exists_mapClusterPt h_in
  obtain ⟨hK₀_red, hsig₀_Y, -⟩ := hclus_lift KStar₀ sigStar₀ hcl₀
  have hpay_J : Tendsto (fun k ↦ J (KSeq k) (sigSeq k)) atTop (𝓝 (upperSecurityLevel sys)) := by
    rw [← hmmin_eq]
    exact hpay.congr fun k ↦ hJ_eq_Y (KSeq k) (sigSeq k) (hmem_seq k).2
  exact ⟨hsaddle_eq ▸ hinf, ⟨KStar₀, hK₀_red, sigStar₀, hsig₀_Y, hcl₀⟩, hclus_lift, hpay_J⟩

end SimultaneousRegime

/-! ### 2. Frank–Wolfe Equivalence, Theorem 2(b), and $\mathcal{O}(1/k)$ Rate (`equivalence.tex`) -/

section AlternatingFrankWolfeRegime

variable {T : ℕ} {n m p : Type*} [Fintype n] [Fintype m] [Fintype p] [DecidableEq n] [DecidableEq p]

/-- Inner maximin envelope $g(\Sigma) := \inf_{K \in \mathcal{K}'} \mathcal{J}_{\mathrm{lin}}(K,
\Sigma)$ over `drlqgReducedGainSet sys` (`equivalence.tex:10`). -/
def drlqgEnvelope (sys : DRLQGSystem T n m p)
    (sig : Matrix n n ℝ × Matrix n n ℝ × Matrix p p ℝ) : ℝ :=
  purifiedEnvelope sys.P sys.Q sys.R sys.A sys.B sys.C (drlqgReducedGainSet sys) sig

/-- Continuous linear Danskin covariance gradient $\nabla g(\Sigma) =
\mathcal{J}_{\mathrm{lin}}(K^{\mathrm{min}}(\Sigma), \cdot)$ (`equivalence.tex:24-35`). -/
def drlqgEnvelopeGrad (sys : DRLQGSystem T n m p)
    (sig : Matrix n n ℝ × Matrix n n ℝ × Matrix p p ℝ) :
    (Matrix n n ℝ × Matrix n n ℝ × Matrix p p ℝ) →L[ℝ] ℝ :=
  purifiedCostCovGrad sys.P sys.Q sys.R sys.A sys.B sys.C (engineerTurn sys sig)

omit [DecidableEq p] in
/-- Pointwise evaluation of `drlqgEnvelopeGrad` as `drlqgLinearCost` at `engineerTurn sys sig₀`. -/
@[simp] theorem drlqgEnvelopeGrad_apply (sys : DRLQGSystem T n m p)
    (sig₀ sig : Matrix n n ℝ × Matrix n n ℝ × Matrix p p ℝ) :
    drlqgEnvelopeGrad sys sig₀ sig = drlqgLinearCost sys (engineerTurn sys sig₀) sig :=
  purifiedCostCovGrad_apply sys.P sys.Q sys.R sys.A sys.B sys.C (engineerTurn sys sig₀) sig

/-- On `reducedGelbrichAmbiguitySet sys`, `drlqgEnvelope sys sig` equals
`drlqgLinearCost sys (engineerTurn sys sig) sig`. -/
theorem drlqgEnvelope_eq_engineerTurn {sys : DRLQGSystem T n m p}
    {sig : Matrix n n ℝ × Matrix n n ℝ × Matrix p p ℝ}
    (hsig : sig ∈ reducedGelbrichAmbiguitySet sys) :
    drlqgEnvelope sys sig = drlqgLinearCost sys (engineerTurn sys sig) sig := by
  obtain ⟨hmem_red, -, -, -, hmin_red, -, -⟩ := engineerTurn_spec hsig
  exact purifiedEnvelope_eq_of_isMinOn sys.P sys.Q sys.R sys.A sys.B sys.C hmem_red hmin_red

/-- **Concavity and Danskin $L$-smoothness of `drlqgEnvelope` (`equivalence.tex:37-44, 80-81`)**:
`drlqgEnvelope sys` is concave on `reducedGelbrichAmbiguitySet sys`, `engineerTurn sys` is
continuous on `reducedGelbrichAmbiguitySet sys`, and `drlqgEnvelopeGrad sys` is a
`LipschitzOnWith` domain-restricted Fréchet derivative of `drlqgEnvelope sys`. -/
theorem concaveOn_and_smooth_drlqgEnvelope (sys : DRLQGSystem T n m p) :
    ConcaveOn ℝ (reducedGelbrichAmbiguitySet sys) (drlqgEnvelope sys) ∧
      ContinuousOn (engineerTurn sys) (reducedGelbrichAmbiguitySet sys) ∧
      (∀ sig₀ ∈ reducedGelbrichAmbiguitySet sys,
        HasFDerivWithinAt (drlqgEnvelope sys) (drlqgEnvelopeGrad sys sig₀)
          (reducedGelbrichAmbiguitySet sys) sig₀) ∧
      ∃ Lenv : ℝ≥0,
        LipschitzOnWith Lenv (drlqgEnvelopeGrad sys) (reducedGelbrichAmbiguitySet sys) := by
  have hmin : ∀ sig ∈ reducedGelbrichAmbiguitySet sys,
      engineerTurn sys sig ∈ drlqgReducedGainSet sys ∧
        IsMinOn (fun U ↦ drlqgLinearCost sys U sig) (drlqgReducedGainSet sys)
          (engineerTurn sys sig) :=
    fun _ hsig ↦ ⟨(engineerTurn_spec hsig).1, (engineerTurn_spec hsig).2.2.2.2.1⟩
  have hconc : ConcaveOn ℝ (reducedGelbrichAmbiguitySet sys) (drlqgEnvelope sys) :=
    concaveOn_purifiedEnvelope sys.P sys.Q sys.R sys.A sys.B sys.C
      (convex_reducedGelbrichAmbiguitySet sys)
      fun sig hsig ↦ ⟨engineerTurn sys sig, (hmin sig hsig).1, (hmin sig hsig).2⟩
  have himg_sub :
      engineerTurn sys '' reducedGelbrichAmbiguitySet sys ⊆ drlqgReducedGainSet sys := by
    rintro _ ⟨sig, hsig, rfl⟩
    exact (hmin sig hsig).1
  have hbdd : Bornology.IsBounded (engineerTurn sys '' reducedGelbrichAmbiguitySet sys) :=
    (isCompact_drlqgReducedGainSet sys).isBounded.subset himg_sub
  obtain ⟨Lenv, hLenv, hcont, hfderiv⟩ := exists_lipschitzOnWith_purifiedCostCovGrad_argmin
    sys.hP sys.hQ sys.hR sys.A sys.B sys.C (convex_drlqgReducedGainSet sys)
    (eigenvalueFloor_pos sys.hShatW)
    (fun _ hsig ↦ ⟨(posDef_of_mem_reducedGelbrichAmbiguitySet hsig).1.posSemidef,
      (posDef_of_mem_reducedGelbrichAmbiguitySet hsig).2.1.posSemidef,
      (posDef_of_mem_reducedGelbrichAmbiguitySet hsig).2.2.2⟩)
    hmin hbdd
  exact ⟨hconc, hcont, hfderiv, ⟨Lenv, hLenv⟩⟩

/-- **Frank–Wolfe linear-oracle identity (`equivalence.tex:52-66`)**: for any `sig₀` and `sigBR`,
maximizing the linearized envelope objective `sig ↦ drlqgEnvelopeGrad sys sig₀ (sig - sig₀)` over
`reducedGelbrichAmbiguitySet sys` is equivalent to the Devil's turn maximization of
`drlqgLinearCost sys (engineerTurn sys sig₀)` over `gelbrichAmbiguitySet sys`. -/
theorem isMaxOn_drlqgEnvelopeGrad_iff_devilTurn {sys : DRLQGSystem T n m p}
    {sig₀ sigBR : Matrix n n ℝ × Matrix n n ℝ × Matrix p p ℝ} :
    IsMaxOn (fun sig ↦ drlqgEnvelopeGrad sys sig₀ (sig - sig₀))
        (reducedGelbrichAmbiguitySet sys) sigBR ↔
      IsMaxOn (drlqgLinearCost sys (engineerTurn sys sig₀))
        (gelbrichAmbiguitySet sys) sigBR := by
  rw [isMaxOn_gelbrichAmbiguitySet_iff_reduced]
  refine ⟨fun hmax sig hsig ↦ ?_, fun hmax sig hsig ↦ ?_⟩
  · have hle : drlqgEnvelopeGrad sys sig₀ (sig - sig₀) ≤
        drlqgEnvelopeGrad sys sig₀ (sigBR - sig₀) := hmax hsig
    simp only [map_sub, drlqgEnvelopeGrad_apply] at hle
    change drlqgLinearCost sys (engineerTurn sys sig₀) sig ≤
      drlqgLinearCost sys (engineerTurn sys sig₀) sigBR
    linarith
  · have hle : drlqgLinearCost sys (engineerTurn sys sig₀) sig ≤
        drlqgLinearCost sys (engineerTurn sys sig₀) sigBR := hmax hsig
    change drlqgEnvelopeGrad sys sig₀ (sig - sig₀) ≤
      drlqgEnvelopeGrad sys sig₀ (sigBR - sig₀)
    simp only [map_sub, drlqgEnvelopeGrad_apply]
    linarith

/-- **Exact algorithmic equivalence between Algorithm 1 (`α = 1`, `δ = true`) and Frank–Wolfe on
`drlqgEnvelope` (`equivalence.tex:15-76`)**. -/
theorem isRegularizedIBRTraj_unit_alt_iff_frankWolfe {sys : DRLQGSystem T n m p}
    {β : ℕ → ℝ} (hβ_nn : ∀ k, 0 ≤ β k) (hβ_le : ∀ k, β k ≤ 1)
    {KSeq : ℕ → Matrix (Fin T × m) (Fin T × p) ℝ}
    {sigSeq : ℕ → Matrix n n ℝ × Matrix n n ℝ × Matrix p p ℝ} :
    IsRegularizedIBRTraj sys (fun _ ↦ 1) β true KSeq sigSeq ↔
      KSeq 0 = 0 ∧
        sigSeq 0 = nominalCovTriple sys ∧
        (∀ k, KSeq (k + 1) = engineerTurn sys (sigSeq k)) ∧
        ∀ k, ∃ sigBR ∈ reducedGelbrichAmbiguitySet sys,
          IsMaxOn (fun sig ↦ drlqgEnvelopeGrad sys (sigSeq k) (sig - sigSeq k))
            (reducedGelbrichAmbiguitySet sys) sigBR ∧
          sigSeq (k + 1) = (1 - β k) • sigSeq k + β k • sigBR := by
  constructor
  · intro htraj
    obtain ⟨_, hK_step⟩ := mem_augReduced_of_isRegularizedIBRTraj htraj
      (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl) hβ_nn hβ_le
    have hK_eq : ∀ k, KSeq (k + 1) = engineerTurn sys (sigSeq k) := fun k ↦ by
      simpa using hK_step k
    refine ⟨htraj.1, htraj.2.1, hK_eq, fun k ↦ ?_⟩
    obtain ⟨sigBR, hsigBR_mem, hsigBR_max, hsig_step⟩ := (htraj.2.2 k).2
    change IsMaxOn (drlqgLinearCost sys (KSeq (k + 1))) (gelbrichAmbiguitySet sys) sigBR
      at hsigBR_max
    rw [hK_eq k] at hsigBR_max
    exact ⟨sigBR, hsigBR_mem,
      isMaxOn_drlqgEnvelopeGrad_iff_devilTurn.mpr hsigBR_max, hsig_step⟩
  · rintro ⟨hK0, hsig0, hK_eq, hFW⟩
    choose sigBR hsigBR_mem hsigBR_fw hsig_step using hFW
    have hsig_mem : ∀ k, sigSeq k ∈ reducedGelbrichAmbiguitySet sys :=
      frankWolfe_mem_of_convex (convex_reducedGelbrichAmbiguitySet sys)
        (hsig0 ▸ nominalCovTriple_mem_reducedGelbrichAmbiguitySet sys)
        hsigBR_mem hsig_step hβ_nn hβ_le
    refine ⟨hK0, hsig0, fun k ↦ ⟨?_, ?_⟩⟩
    · obtain ⟨-, -, hK_mem, hK_min, -, -, -⟩ := engineerTurn_spec (hsig_mem k)
      refine ⟨engineerTurn sys (sigSeq k), hK_mem, hK_min, ?_⟩
      rw [hK_eq k]; simp
    · refine ⟨sigBR k, hsigBR_mem k, ?_, hsig_step k⟩
      change IsMaxOn (drlqgLinearCost sys (KSeq (k + 1))) (gelbrichAmbiguitySet sys) (sigBR k)
      rw [hK_eq k]
      exact isMaxOn_drlqgEnvelopeGrad_iff_devilTurn.mp (hsigBR_fw k)

private lemma sSup_drlqgEnvelope_eq_upperSecurityLevel (sys : DRLQGSystem T n m p) :
    sSup ((fun sig ↦ sInf ((fun K ↦ drlqgLinearCost sys K sig) '' drlqgReducedGainSet sys)) ''
        reducedGelbrichAmbiguitySet sys) = upperSecurityLevel sys := by
  obtain ⟨KStar, hKStar_red, sigStar, hsigStar_red, hs_red, -, hs_full⟩ :=
    exists_drlqg_covariance_saddlePoint sys
  have hb_below : ∀ sig ∈ reducedGelbrichAmbiguitySet sys,
      BddBelow ((fun K ↦ drlqgLinearCost sys K sig) '' drlqgReducedGainSet sys) := fun sig hsig ↦ by
    refine ⟨0, ?_⟩
    rintro _ ⟨K, _, rfl⟩
    have hsigG := reducedGelbrichAmbiguitySet_subset_gelbrichAmbiguitySet sys hsig
    exact drlqgLinearCost_nonneg sys K hsigG.1.1 hsigG.2.1.1 hsigG.2.2.1
  obtain ⟨-, -, -, -, -, -, hup⟩ := isDRLQGNashEquilibrium_of_covariance_saddlePoint
    (drlqgReducedGainSet_subset_causalGainSet sys hKStar_red)
    (reducedGelbrichAmbiguitySet_subset_gelbrichAmbiguitySet sys hsigStar_red) hs_full
  rw [← maximinValue_def,
    maximinValue_eq_of_isSaddlePointOn hKStar_red hsigStar_red hs_red hb_below, hup]

/-- **Theorem 2(b) (`thm:convergence` (b), `equivalence.tex:78-85`)**: under alternating updates
(`δ = true`) with unit engineer step size `α = fun _ ↦ 1` and Devil step sizes `β k ∈ [0, 1]`
satisfying `β k → 0` and `¬ Summable β`, the iterates `(KSeq (k + 1), sigSeq k)` satisfy:
1. Existence of cluster points in `drlqgReducedGainSet sys ×ˢ reducedGelbrichAmbiguitySet sys`;
2. Every accumulation point `(KStar, sigStar)` satisfies `KStar = engineerTurn sys sigStar`, is a
   saddle point of `drlqgLinearCost sys` on `causalGainSet T m p ×ˢ gelbrichAmbiguitySet sys`, and
   induces a linear-Gaussian Nash equilibrium solving the DR-LQG control problem;
3. Value convergence `drlqgLinearCost sys (KSeq (k + 1)) (sigSeq k) → upperSecurityLevel sys`. -/
theorem regularizedIBR_convergence_alternating {sys : DRLQGSystem T n m p}
    {β : ℕ → ℝ}
    {KSeq : ℕ → Matrix (Fin T × m) (Fin T × p) ℝ}
    {sigSeq : ℕ → Matrix n n ℝ × Matrix n n ℝ × Matrix p p ℝ}
    (htraj : IsRegularizedIBRTraj sys (fun _ ↦ 1) β true KSeq sigSeq)
    (hβ_nn : ∀ k, 0 ≤ β k) (hβ_le : ∀ k, β k ≤ 1)
    (hβ_zero : Tendsto β atTop (𝓝 0)) (hβ_div : ¬ Summable β) :
    (∃ KStar ∈ drlqgReducedGainSet sys, ∃ sigStar ∈ reducedGelbrichAmbiguitySet sys,
      MapClusterPt (KStar, sigStar) atTop (fun k ↦ (KSeq (k + 1), sigSeq k))) ∧
      (∀ KStar sigStar, MapClusterPt (KStar, sigStar) atTop (fun k ↦ (KSeq (k + 1), sigSeq k)) →
        KStar ∈ drlqgReducedGainSet sys ∧
          sigStar ∈ reducedGelbrichAmbiguitySet sys ∧
          KStar = engineerTurn sys sigStar ∧
          IsSaddlePointOn (causalGainSet T m p) (gelbrichAmbiguitySet sys)
            (drlqgLinearCost sys) KStar sigStar ∧
          IsDRLQGNashEquilibrium sys (drlqgPolicyOfGain sys KStar)
            (gaussianDisturbanceMeasure T sigStar.1 sigStar.2.1 sigStar.2.2) ∧
          IsMinOn (drlqgWorstCaseCost sys) (measurablePolicySet T m p)
            (drlqgPolicyOfGain sys KStar)) ∧
      Tendsto (fun k ↦ drlqgLinearCost sys (KSeq (k + 1)) (sigSeq k)) atTop
        (𝓝 (upperSecurityLevel sys)) := by
  obtain ⟨_, hsig0, hK_eq, hFW⟩ :=
    (isRegularizedIBRTraj_unit_alt_iff_frankWolfe hβ_nn hβ_le).mp htraj
  choose sigBR hsigBR_mem hsigBR_max hsig_step using hFW
  obtain ⟨_, heng_cont, hfderiv, ⟨Lenv, hLenv⟩⟩ := concaveOn_and_smooth_drlqgEnvelope sys
  obtain ⟨KTw, hKTw, sigTw, hsigTw, hs_red, -, -⟩ := exists_drlqg_covariance_saddlePoint sys
  have hxBest : ∀ z ∈ reducedGelbrichAmbiguitySet sys,
      (engineerTurn sys z ∈ drlqgReducedGainSet sys ∧
        IsMinOn (fun u ↦ drlqgLinearCost sys u z) (drlqgReducedGainSet sys) (engineerTurn sys z)) ∧
      ∀ u ∈ drlqgReducedGainSet sys,
        IsMinOn (fun w ↦ drlqgLinearCost sys w z) (drlqgReducedGainSet sys) u →
          u = engineerTurn sys z := fun z hz ↦
    ⟨⟨(engineerTurn_spec hz).1, (engineerTurn_spec hz).2.2.2.2.1⟩,
      fun u hu hmin ↦ eq_engineerTurn_of_isMinOn_reduced Subset.rfl
        (drlqgReducedGainSet_subset_causalGainSet sys) hz hu hmin⟩
  have hJ_conc : ∀ K ∈ drlqgReducedGainSet sys,
      ConcaveOn ℝ (reducedGelbrichAmbiguitySet sys) (fun z ↦ drlqgLinearCost sys K z) :=
    fun K _ ↦ concaveOn_purifiedLinearCost_cov sys.P sys.Q sys.R sys.A sys.B sys.C K
      (convex_reducedGelbrichAmbiguitySet sys)
  have hEnv_eq : drlqgEnvelope sys =
      fun w ↦ sInf ((fun x ↦ drlqgLinearCost sys x w) '' drlqgReducedGainSet sys) :=
    funext fun w ↦ purifiedEnvelope_def sys.P sys.Q sys.R sys.A sys.B sys.C
      (drlqgReducedGainSet sys) w
  have hlift := minimax_frankWolfe_vanishing_lifting
    (convex_reducedGelbrichAmbiguitySet sys) (isCompact_reducedGelbrichAmbiguitySet sys)
    (continuous_purifiedLinearCost sys.P sys.Q sys.R sys.A sys.B sys.C).continuousOn
    hJ_conc hxBest heng_cont (hEnv_eq ▸ hfderiv) hLenv hKTw hsigTw hs_red
    (hsig0 ▸ nominalCovTriple_mem_reducedGelbrichAmbiguitySet sys)
    hsigBR_mem hsig_step hsigBR_max hβ_nn hβ_le hβ_zero hβ_div
  have hpair_eq : (fun k ↦ (engineerTurn sys (sigSeq k), sigSeq k)) =
      fun k ↦ (KSeq (k + 1), sigSeq k) :=
    funext fun k ↦ by rw [hK_eq k]
  rw [hpair_eq, sSup_drlqgEnvelope_eq_upperSecurityLevel sys] at hlift
  obtain ⟨hval_lim, ⟨KStar₀, hK₀, sigStar₀, hsig₀, hcl₀, -, -⟩, hclus⟩ := hlift
  refine ⟨⟨KStar₀, hK₀, sigStar₀, hsig₀, hcl₀⟩, fun KStar sigStar hcl ↦ ?_, ?_⟩
  · obtain ⟨hK_red, hsig_red, hK_best, hs_red', -⟩ := hclus KStar sigStar hcl
    have hs_full := ((isSaddlePointOn_reduced_iff_full Subset.rfl
      (drlqgReducedGainSet_subset_causalGainSet sys) hK_red hsig_red).1).mp hs_red'
    obtain ⟨-, -, -, -, hne, -, -⟩ := isDRLQGNashEquilibrium_of_covariance_saddlePoint
      (drlqgReducedGainSet_subset_causalGainSet sys hK_red)
      (reducedGelbrichAmbiguitySet_subset_gelbrichAmbiguitySet sys hsig_red) hs_full
    exact ⟨hK_red, hsig_red, hK_best, hs_full, hne,
      (isMinOn_drlqgWorstCaseCost_of_isDRLQGNashEquilibrium hne).1⟩
  · exact hval_lim.congr fun k ↦ by rw [hK_eq k]

/-- **$\mathcal{O}(1/k)$ Suboptimality Rate (`equivalence.tex:87-90`)**: under canonical Frank–Wolfe
step size `β k = TauCeti.frankWolfeStepSize k = 2 / (k + 2)`, `α k = 1`, and `δ = true`, the
suboptimality gap `upperSecurityLevel sys - drlqgLinearCost sys (KSeq (k + 1)) (sigSeq k)` is
nonnegative and bounded by `C / (k + 2)` for all `k ≥ 1`. -/
theorem regularizedIBR_rate_alternating {sys : DRLQGSystem T n m p}
    {KSeq : ℕ → Matrix (Fin T × m) (Fin T × p) ℝ}
    {sigSeq : ℕ → Matrix n n ℝ × Matrix n n ℝ × Matrix p p ℝ}
    (htraj : IsRegularizedIBRTraj sys (fun _ ↦ 1) TauCeti.frankWolfeStepSize true KSeq sigSeq) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ k : ℕ, 1 ≤ k →
        0 ≤ upperSecurityLevel sys - drlqgLinearCost sys (KSeq (k + 1)) (sigSeq k) ∧
        upperSecurityLevel sys - drlqgLinearCost sys (KSeq (k + 1)) (sigSeq k) ≤
          C / ((k : ℝ) + 2) := by
  obtain ⟨_, hsig0, hK_eq, hFW⟩ := (isRegularizedIBRTraj_unit_alt_iff_frankWolfe
    TauCeti.frankWolfeStepSize_nonneg TauCeti.frankWolfeStepSize_le_one).mp htraj
  choose sigBR hsigBR_mem hsigBR_max hsig_step using hFW
  obtain ⟨_, heng_cont, hfderiv, ⟨Lenv, hLenv⟩⟩ := concaveOn_and_smooth_drlqgEnvelope sys
  obtain ⟨KTw, hKTw, sigTw, hsigTw, hs_red, -, hs_full⟩ := exists_drlqg_covariance_saddlePoint sys
  have hxBest : ∀ z ∈ reducedGelbrichAmbiguitySet sys,
      (engineerTurn sys z ∈ drlqgReducedGainSet sys ∧
        IsMinOn (fun u ↦ drlqgLinearCost sys u z) (drlqgReducedGainSet sys) (engineerTurn sys z)) ∧
      ∀ u ∈ drlqgReducedGainSet sys,
        IsMinOn (fun w ↦ drlqgLinearCost sys w z) (drlqgReducedGainSet sys) u →
          u = engineerTurn sys z := fun z hz ↦
    ⟨⟨(engineerTurn_spec hz).1, (engineerTurn_spec hz).2.2.2.2.1⟩,
      fun u hu hmin ↦ eq_engineerTurn_of_isMinOn_reduced Subset.rfl
        (drlqgReducedGainSet_subset_causalGainSet sys) hz hu hmin⟩
  have hJ_conc : ∀ K ∈ drlqgReducedGainSet sys,
      ConcaveOn ℝ (reducedGelbrichAmbiguitySet sys) (fun z ↦ drlqgLinearCost sys K z) :=
    fun K _ ↦ concaveOn_purifiedLinearCost_cov sys.P sys.Q sys.R sys.A sys.B sys.C K
      (convex_reducedGelbrichAmbiguitySet sys)
  have hEnv_eq : drlqgEnvelope sys =
      fun w ↦ sInf ((fun x ↦ drlqgLinearCost sys x w) '' drlqgReducedGainSet sys) :=
    funext fun w ↦ purifiedEnvelope_def sys.P sys.Q sys.R sys.A sys.B sys.C
      (drlqgReducedGainSet sys) w
  obtain ⟨hrate, -, -⟩ := minimax_frankWolfe_rate_lifting
    (convex_reducedGelbrichAmbiguitySet sys) (isCompact_reducedGelbrichAmbiguitySet sys)
    (continuous_purifiedLinearCost sys.P sys.Q sys.R sys.A sys.B sys.C).continuousOn
    hJ_conc hxBest heng_cont (hEnv_eq ▸ hfderiv) hLenv hKTw hsigTw hs_red
    (hsig0 ▸ nominalCovTriple_mem_reducedGelbrichAmbiguitySet sys)
    hsigBR_mem hsig_step hsigBR_max
  have hsig_mem : ∀ k, sigSeq k ∈ reducedGelbrichAmbiguitySet sys :=
    frankWolfe_mem_of_convex (convex_reducedGelbrichAmbiguitySet sys)
      (hsig0 ▸ nominalCovTriple_mem_reducedGelbrichAmbiguitySet sys)
      hsigBR_mem hsig_step TauCeti.frankWolfeStepSize_nonneg TauCeti.frankWolfeStepSize_le_one
  obtain ⟨-, -, -, -, -, -, hup⟩ := isDRLQGNashEquilibrium_of_covariance_saddlePoint
    (drlqgReducedGainSet_subset_causalGainSet sys hKTw)
    (reducedGelbrichAmbiguitySet_subset_gelbrichAmbiguitySet sys hsigTw) hs_full
  refine ⟨2 * ((Lenv : ℝ) * Metric.diam (reducedGelbrichAmbiguitySet sys) ^ 2), by positivity,
    fun k hk ↦ ⟨?_, ?_⟩⟩
  · have hle1 : drlqgLinearCost sys (KSeq (k + 1)) (sigSeq k) ≤
        drlqgLinearCost sys KTw (sigSeq k) := by
      rw [hK_eq k]
      exact (engineerTurn_spec (hsig_mem k)).2.2.2.2.1 hKTw
    have hle2 : drlqgLinearCost sys KTw (sigSeq k) ≤ drlqgLinearCost sys KTw sigTw :=
      hs_red KTw hKTw (sigSeq k) (hsig_mem k)
    rw [hup]
    linarith
  · have hr := hrate k hk
    rwa [sSup_drlqgEnvelope_eq_upperSecurityLevel sys, ← hK_eq k] at hr

end AlternatingFrankWolfeRegime

/-! ### 3. Concrete Non-Vacuity Witness on `unitDRLQGSystem 1` -/

section ConcreteWitness

private lemma not_summable_harmonic : ¬ Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) := by
  intro hsum
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp
    (hsum.congr fun k ↦ by simp [one_div]))

/-- Concrete end-to-end convergence witness on `unitDRLQGSystem 1` verifying both Regime (a)
(harmonic step size `1 / (k + 1)`, simultaneous updates) and Regime (b) (canonical Frank–Wolfe step
size `2 / (k + 2)`, alternating updates with explicit `O(1/k)` rate) for `regularizedIBRIterate`. -/
theorem exists_unitDRLQG_convergence_witness :
    let sys := unitDRLQGSystem 1
    let βHarm : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    let simIter := regularizedIBRIterate sys βHarm βHarm false
    let altIter := regularizedIBRIterate sys (fun _ ↦ 1) TauCeti.frankWolfeStepSize true
    Tendsto (fun k ↦ drlqgLinearCost sys (simIter k).1 (simIter k).2) atTop
        (𝓝 (upperSecurityLevel sys)) ∧
      Tendsto (fun k ↦ drlqgLinearCost sys (altIter (k + 1)).1 (altIter k).2) atTop
        (𝓝 (upperSecurityLevel sys)) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 1 ≤ k →
        upperSecurityLevel sys - drlqgLinearCost sys (altIter (k + 1)).1 (altIter k).2 ≤
          C / ((k : ℝ) + 2) := by
  intro sys βHarm simIter altIter
  have hβ_pos : ∀ k, 0 < βHarm k := fun k ↦ by dsimp only [βHarm]; positivity
  have hβ_le : ∀ k, βHarm k ≤ 1 := fun k ↦
    (div_le_one (by positivity)).mpr (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  have htraj_sim := isRegularizedIBRTraj_regularizedIBRIterate sys (α := βHarm) false
    (fun k ↦ (hβ_pos k).le) hβ_le
  have htraj_alt := isRegularizedIBRTraj_regularizedIBRIterate sys (α := fun _ ↦ 1) true
    TauCeti.frankWolfeStepSize_nonneg TauCeti.frankWolfeStepSize_le_one
  have hsim := (regularizedIBR_convergence_simultaneous htraj_sim hβ_pos hβ_le
    tendsto_one_div_add_atTop_nhds_zero_nat not_summable_harmonic).2.2.2
  have halt := (regularizedIBR_convergence_alternating htraj_alt
    TauCeti.frankWolfeStepSize_nonneg TauCeti.frankWolfeStepSize_le_one
    tendsto_frankWolfeStepSize_zero not_summable_frankWolfeStepSize).2.2
  obtain ⟨C, hC_nn, hrate⟩ := regularizedIBR_rate_alternating htraj_alt
  exact ⟨hsim, halt, C, hC_nn, fun k hk ↦ (hrate k hk).2⟩

end ConcreteWitness

end Papers.arxiv_2410_22826

end
