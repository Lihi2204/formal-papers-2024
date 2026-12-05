module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emilie Chouzenoux, Cecile Della Valle,
   Jean-Christophe Pesquet, "Stability Bounds for the Unfolded Forward-Backward Algorithm",
   arXiv:2412.17888, https://arxiv.org/abs/2412.17888, DOI:
   https://doi.org/10.1007/s10851-025-01258-6. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_17888.SpectralVirtualNetwork

import TauCeti.Analysis.Normed.Lp.ProdLp

/-!
# Operator Seminorms and SISO Stability Bounds (`arXiv:2412.17888`)

Formalization of Sections 4.4–4.5 of E. Chouzenoux, C. Della Valle, and J.-C. Pesquet,
*Stability Bounds for the Unfolded Forward-Backward Algorithm* (`arXiv:2412.17888`):

- **Product seminorm and operator seminorm (Section 4.4, Lemma `e:normUni-proj`)**:
  first-coordinate seminorm $|(x, b)| = \|x\|$, induced operator seminorm
  $|L| = \sup_{\|z\|=1} \|(Lz)_{\mathrm{x}}\|$, exact formula $|U_n \circ \cdots \circ U_i| =
  \sqrt{\overline{a}_{i,n}}$, and inequality $\overline{a}_{i,n} \le a_{i,n}$.
- **Projected $(x_0, b_0) \mapsto x_m$ Lipschitz bound (Section 4.4.1, Proposition `p:LipVNN-proj`,
  `\eqref{e:overthetabettertheta}`)**: refined constant $\overline{\theta}_m / 2^{m-1}$, two-sided
  bounds $\sqrt{\overline{a}_{1,m}} \le \overline{\theta}_m / 2^{m-1} \le
  \sqrt{\overline{a}_{m,m}} (\prod_{n=1}^{m-1} a_{n,n})^{1/2}$, and $\overline{\theta}_m \le
  \theta_m$.
- **Single-input single-output (SISO) network (Section 4.4.2, `\eqref{e:NNreal}`,
  Lemma `e:normUni-proj2`, Proposition `p:LipVNN-proj2`, Proposition `prop:influencephi`)**:
  diagonal pre-filter $F$ ($F = 0$, $F = I$, general diagonal $F$), exact SISO slice norms
  $\sqrt{\widehat{a}_{1,n}}$ ($1 \le n \le m - 1$) and $\sqrt{\widehat{a}_{1,m}}$, recursive
  Lipschitz bound $\widehat{\theta}_m / 2^{m-1}$ with two-sided bounds, and monotonicity of
  $\widehat{\theta}_m(\phi)$ in nonnegative pre-filter responses $\phi$ under the step-size bound
  $\sup_p \lambda_n(\beta_{T,p} + \beta_{D_n,p}) \le 1$.
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace NNReal RealInnerProductSpace

namespace UnfoldedFB

/-! ### Section 4.4: Product Seminorm, Operator Seminorm, and Projected Lipschitz Bound -/

section SeminormBounds

/-- First-coordinate vector seminorm $|(x, b)| = \|x\|$ on `WithLp 2 (X × E)`. -/
def vnnSeminorm {X E : Type*} [Norm X] (z : WithLp 2 (X × E)) : ℝ := ‖z.fst‖

/-- Definitional unfolding of `vnnSeminorm`. -/
theorem vnnSeminorm_def {X E : Type*} [Norm X] (z : WithLp 2 (X × E)) :
    vnnSeminorm z = ‖z.fst‖ := rfl

/-- Associated operator seminorm $|L| = \|(\mathrm{WithLp.fstL}\, 2\, \mathbb{R}\, X\, E) \circ L\|
= \sup_{\|z\| = 1} \|(Lz)_{\mathrm{x}}\|$. -/
noncomputable def vnnOpSeminorm {X E : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (L : WithLp 2 (X × E) →L[ℝ] WithLp 2 (X × E)) : ℝ :=
  ‖(WithLp.fstL 2 ℝ X E).comp L‖

/-- Definitional unfolding of `vnnOpSeminorm`. -/
theorem vnnOpSeminorm_def {X E : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (L : WithLp 2 (X × E) →L[ℝ] WithLp 2 (X × E)) :
    vnnOpSeminorm L = ‖(WithLp.fstL 2 ℝ X E).comp L‖ := rfl

/-- Nonnegativity of `vnnOpSeminorm`. -/
theorem vnnOpSeminorm_nonneg {X E : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (L : WithLp 2 (X × E) →L[ℝ] WithLp 2 (X × E)) : 0 ≤ vnnOpSeminorm L :=
  norm_nonneg _

/-- Seminorm domination: $|L| \le \|L\|$. -/
theorem vnnOpSeminorm_le_opNorm {X E : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (L : WithLp 2 (X × E) →L[ℝ] WithLp 2 (X × E)) : vnnOpSeminorm L ≤ ‖L‖ :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg L) (WithLp.norm_fstL_le_one 2 ℝ X E))

/-- Characterization of `vnnOpSeminorm L` as $\sup_{\|z\| = 1} \|(Lz)_{\mathrm{x}}\|$ whenever
$X \times E$ is nontrivial. -/
theorem vnnOpSeminorm_eq_sSup_sphere {X E : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial X]
    (L : WithLp 2 (X × E) →L[ℝ] WithLp 2 (X × E)) :
    vnnOpSeminorm L = sSup ((fun z ↦ ‖(L z).fst‖) '' Metric.sphere (0 : WithLp 2 (X × E)) 1) := by
  have : Nontrivial (WithLp 2 (X × E)) := by
    obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
    exact ⟨⟨WithLp.toLp 2 (x₀, 0), 0, fun h ↦ hx₀ (congrArg WithLp.fst h)⟩⟩
  have hnorm := ((WithLp.fstL 2 ℝ X E).comp L).sSup_sphere_eq_norm
  simpa only [vnnOpSeminorm, ContinuousLinearMap.comp_apply, WithLp.fstL_apply] using hnorm.symm

/-- Projected spectral squared seminorm quantity
$\overline{a}_{i,n} = \sup_p (\beta_{i,n,p}^2 + \varpi_p \widetilde{\beta}_{i,n,p}^2)$. -/
noncomputable def vnnSpectralABar {ι : Type*} (ϖ βT : ι → ℝ) (βD : ℕ → ι → ℝ) (lam μ η : ℕ → ℝ)
    (chiBar : ℝ) (i n : ℕ) : ℝ :=
  ⨆ p : ι, (eigBetaProd βT βD lam μ chiBar i n p ^ 2 +
    ϖ p * eigTildeBeta βT βD lam μ η chiBar i n p ^ 2)

/-- Definitional unfolding of `vnnSpectralABar`. -/
theorem vnnSpectralABar_def {ι : Type*} (ϖ βT : ι → ℝ) (βD : ℕ → ι → ℝ) (lam μ η : ℕ → ℝ)
    (chiBar : ℝ) (i n : ℕ) :
    vnnSpectralABar ϖ βT βD lam μ η chiBar i n =
      ⨆ p : ι, (eigBetaProd βT βD lam μ chiBar i n p ^ 2 +
        ϖ p * eigTildeBeta βT βD lam μ η chiBar i n p ^ 2) := rfl

/-- Nonnegativity of `vnnSpectralABar` for positive weights $\varpi$. -/
theorem vnnSpectralABar_nonneg {ι : Type*} (ϖ βT : ι → ℝ) (βD : ℕ → ι → ℝ) (lam μ η : ℕ → ℝ)
    (chiBar : ℝ) (i n : ℕ) (hpos : ∀ p, 0 < ϖ p) :
    0 ≤ vnnSpectralABar ϖ βT βD lam μ η chiBar i n := by
  by_cases hne : Nonempty ι
  · exact Real.iSup_nonneg fun p ↦ by have := hpos p; positivity
  · have : IsEmpty ι := not_nonempty_iff.mp hne; simp [vnnSpectralABar]

/-- Refined recursive complexity parameter $\overline{\theta}_m = \sum_{i=1}^m \theta_{i-1}
\sqrt{\overline{a}_{i,m}}$ for the network mapping $(x_0, b_0) \mapsto x_m$. -/
noncomputable def vnnProjTheta {ι : Type*} (ϖ βT : ι → ℝ) (βD : ℕ → ι → ℝ) (lam μ η : ℕ → ℝ)
    (chiBar : ℝ) (m : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 m,
    vnnSpectralTheta ϖ βT βD lam μ η chiBar (i - 1) *
      Real.sqrt (vnnSpectralABar ϖ βT βD lam μ η chiBar i m)

/-- Definitional unfolding of `vnnProjTheta`. -/
theorem vnnProjTheta_def {ι : Type*} (ϖ βT : ι → ℝ) (βD : ℕ → ι → ℝ) (lam μ η : ℕ → ℝ)
    (chiBar : ℝ) (m : ℕ) :
    vnnProjTheta ϖ βT βD lam μ η chiBar m =
      ∑ i ∈ Finset.Icc 1 m,
        vnnSpectralTheta ϖ βT βD lam μ η chiBar (i - 1) *
          Real.sqrt (vnnSpectralABar ϖ βT βD lam μ η chiBar i m) := rfl

/-- Nonnegativity of `vnnProjTheta`. -/
theorem vnnProjTheta_nonneg {ι : Type*} (ϖ βT : ι → ℝ) (βD : ℕ → ι → ℝ) (lam μ η : ℕ → ℝ)
    (chiBar : ℝ) (m : ℕ) : 0 ≤ vnnProjTheta ϖ βT βD lam μ η chiBar m :=
  Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (vnnSpectralTheta_nonneg _ _ _ _ _ _ _ _) (Real.sqrt_nonneg _)

private lemma etaProd_zeroAtM_eq (η : ℕ → ℝ) (m i n : ℕ) (hn : n < m) :
    etaProd (fun k ↦ if k = m then 0 else η k) i n = etaProd η i n := by
  rw [etaProd_eq_prod_Icc, etaProd_eq_prod_Icc]
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  have hkm : k ≠ m := by have := (Finset.mem_Icc.mp hk).2; omega
  simp [hkm]

private lemma unfoldedLeakageNet_zeroAtM_eq {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (W V : ℕ → X →L[ℝ] X) (η : ℕ → ℝ) (R : ℕ → X → X) (m : ℕ)
    (b₀ x₀ : X) :
    ∀ n ≤ m,
      unfoldedLeakageNet W V (fun k ↦ if k = m then 0 else η k) R b₀ x₀ n =
        unfoldedLeakageNet W V η R b₀ x₀ n := by
  intro n hnm
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [unfoldedLeakageNet_succ, unfoldedLeakageNet_succ, ih (Nat.le_of_succ_le hnm),
      leakageBiasStepOp_def, leakageBiasStepOp_def, Nat.add_sub_cancel,
      etaProd_zeroAtM_eq η m 1 k hnm]

section ProjectedTheorems

variable {ι X Y Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]

/-- **Lemma `e:normUni-proj`**:
on the weighted product space $X \times_\varpi X$, for all $1 \le i \le n + 1$,
$|U_n \circ \cdots \circ U_i| = \sqrt{\overline{a}_{i,n}}$ and
$\overline{a}_{i,n} \le a_{i,n}$. -/
theorem norm_linSlice_vnnWeighted_proj_eq (v : HilbertBasis ι ℝ X) (T : X →L[ℝ] Y)
    (D : ℕ → X →L[ℝ] Z) (βT : ι → ℝ) (βD : ℕ → ι → ℝ)
    (hT : ∀ p, (T.adjoint.comp T) (v p) = βT p • v p)
    (hD : ∀ n p, ((D n).adjoint.comp (D n)) (v p) = βD n p • v p)
    {ϖ : ι → ℝ} (hpos : ∀ p, 0 < ϖ p) {wMin wMax : ℝ} (hwMin : 0 < wMin)
    (hlow : ∀ p, wMin ≤ ϖ p) (hwMax : 0 < wMax) (hup : ∀ p, ϖ p ≤ wMax)
    (lam μ η : ℕ → ℝ) (chiBar : ℝ) {i n : ℕ} (hi : 1 ≤ i) (hin : i ≤ n + 1) :
    let e := v.weightedEquiv hpos hwMin hlow hwMax hup
    let USeq := fun k ↦ vnnBlockOp e (rescaledStateOp T D lam μ chiBar (k + 1))
      (rescaledBiasOp lam μ chiBar (k + 1)) (η (k + 1))
    vnnOpSeminorm (linSlice USeq (i - 1) n) =
        Real.sqrt (vnnSpectralABar ϖ βT βD lam μ η chiBar i n) ∧
      vnnSpectralABar ϖ βT βD lam μ η chiBar i n ≤
        vnnSpectralA ϖ βT βD lam μ η chiBar i n := by
  intro e USeq
  have hslice := linSlice_vnnBlockOp_eq e (rescaledBiasOp lam μ chiBar)
    (rescaledStateOp T D lam μ chiBar) η hi hin
  have hbdd1 : BddAbove (Set.range fun p ↦ |eigBetaProd βT βD lam μ chiBar i n p|) :=
    bddAbove_abs_of_eigenvector v (rangeProdW (rescaledStateOp T D lam μ chiBar) i n) _
      (rangeProdW_rescaled_eig v T D βT βD hT hD lam μ chiBar i n)
  have hbdd2 : BddAbove (Set.range fun p ↦ |eigTildeBeta βT βD lam μ η chiBar i n p|) :=
    bddAbove_abs_of_eigenvector v
      (leakageBiasOp (rescaledBiasOp lam μ chiBar) (rescaledStateOp T D lam μ chiBar) η i n) _
      (leakageBiasOp_rescaled_eig v T D βT βD hT hD lam μ η chiBar i n)
  have h1 := rangeProdW_rescaled_eq_diagonalCLM v T D βT βD hT hD lam μ chiBar i n hbdd1
  have h2 := leakageBiasOp_rescaled_eq_diagonalCLM v T D βT βD hT hD lam μ η chiBar i n hbdd2
  have hfst := v.opNorm_sq_fstL_comp_blockOp_weighted_eq hbdd1 hbdd2 hpos hwMin hlow hwMax hup
    (etaProd η i n)
  dsimp only at hfst
  have hM_eq : ContinuousLinearMap.blockOp
      (v.diagonalCLM (eigBetaProd βT βD lam μ chiBar i n) hbdd1)
      ((v.diagonalCLM (eigTildeBeta βT βD lam μ η chiBar i n) hbdd2).comp
        e.toContinuousLinearMap)
      0 (etaProd η i n • ContinuousLinearMap.id ℝ (v.WeightedScale ϖ hpos)) =
      linSlice USeq (i - 1) n := by
    rw [hslice, vnnBlockOp_def, h1, h2]
  rw [hM_eq] at hfst
  refine ⟨?_, ?_⟩
  · change ‖(WithLp.fstL 2 ℝ X (v.WeightedScale ϖ hpos)).comp (linSlice USeq (i - 1) n)‖ = _
    rw [vnnSpectralABar_def, ← hfst.1, Real.sqrt_sq (norm_nonneg _)]
  · have hA := norm_linSlice_vnnWeighted_eq v T D βT βD hT hD hpos hwMin hlow hwMax hup lam μ η
      chiBar hi hin
    dsimp only at hA
    have hA_sq : vnnSpectralA ϖ βT βD lam μ η chiBar i n = ‖linSlice USeq (i - 1) n‖ ^ 2 := by
      rw [hA, Real.sq_sqrt (vnnSpectralA_nonneg ϖ βT βD lam μ η chiBar i n hpos)]
    rw [vnnSpectralABar_def, hA_sq]
    exact hfst.2

/-- **Eq. `\eqref{e:overthetabettertheta}`**: $\overline{\theta}_m \le \theta_m$. -/
theorem vnnProjTheta_le_vnnSpectralTheta (v : HilbertBasis ι ℝ X) (T : X →L[ℝ] Y)
    (D : ℕ → X →L[ℝ] Z) (βT : ι → ℝ) (βD : ℕ → ι → ℝ)
    (hT : ∀ p, (T.adjoint.comp T) (v p) = βT p • v p)
    (hD : ∀ n p, ((D n).adjoint.comp (D n)) (v p) = βD n p • v p)
    {ϖ : ι → ℝ} (hpos : ∀ p, 0 < ϖ p) {wMin wMax : ℝ} (hwMin : 0 < wMin)
    (hlow : ∀ p, wMin ≤ ϖ p) (hwMax : 0 < wMax) (hup : ∀ p, ϖ p ≤ wMax)
    (lam μ η : ℕ → ℝ) (chiBar : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    vnnProjTheta ϖ βT βD lam μ η chiBar m ≤
      vnnSpectralTheta ϖ βT βD lam μ η chiBar m := by
  cases m with
  | zero => omega
  | succ k =>
    rw [vnnProjTheta, vnnSpectralTheta_succ]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi_bounds := Finset.mem_Icc.mp hi
    have hle := (norm_linSlice_vnnWeighted_proj_eq v T D βT βD hT hD hpos hwMin hlow hwMax hup
      lam μ η chiBar hi_bounds.1 (Nat.le_succ_of_le hi_bounds.2)).2
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle)
      (vnnSpectralTheta_nonneg _ _ _ _ _ _ _ _)

private lemma eigTildeBeta_zeroAtM_eq {ι : Type*} (βT : ι → ℝ) (βD : ℕ → ι → ℝ)
    (lam μ η : ℕ → ℝ) (chiBar : ℝ) (m i n : ℕ) (hi : 1 ≤ i) (hnm : n ≤ m) (p : ι) :
    eigTildeBeta βT βD lam μ (fun k ↦ if k = m then 0 else η k) chiBar i n p =
      eigTildeBeta βT βD lam μ η chiBar i n p := by
  rw [eigTildeBeta_def, eigTildeBeta_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_mem := Finset.mem_Icc.mp hj
  have hlt : j - 1 < m := by omega
  rw [etaProd_zeroAtM_eq η m i (j - 1) hlt]

private lemma vnnSpectralA_zeroAtM_eq_below {ι : Type*} (ϖ βT : ι → ℝ) (βD : ℕ → ι → ℝ)
    (lam μ η : ℕ → ℝ) (chiBar : ℝ) (m i n : ℕ) (hi : 1 ≤ i) (hnm : n < m) :
    vnnSpectralA ϖ βT βD lam μ (fun k ↦ if k = m then 0 else η k) chiBar i n =
      vnnSpectralA ϖ βT βD lam μ η chiBar i n := by
  simp only [vnnSpectralA_def]
  congr 1; ext p
  rw [eigTildeBeta_zeroAtM_eq βT βD lam μ η chiBar m i n hi hnm.le p,
    etaProd_zeroAtM_eq η m i n hnm]

private lemma vnnSpectralA_zeroAtM_eq_top {ι : Type*} (ϖ βT : ι → ℝ) (βD : ℕ → ι → ℝ)
    (lam μ η : ℕ → ℝ) (chiBar : ℝ) (m i : ℕ) (hi : 1 ≤ i) (him : i ≤ m) (hpos : ∀ p, 0 < ϖ p) :
    vnnSpectralA ϖ βT βD lam μ (fun k ↦ if k = m then 0 else η k) chiBar i m =
      vnnSpectralABar ϖ βT βD lam μ η chiBar i m := by
  let η₀ := fun k ↦ if k = m then (0 : ℝ) else η k
  have hη₀ : etaProd η₀ i m = 0 := by
    rw [etaProd_eq_prod_Icc]
    exact Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨him, le_refl m⟩) (by simp [η₀])
  simp only [vnnSpectralA_def, vnnSpectralABar]
  congr 1; ext p
  rw [eigTildeBeta_zeroAtM_eq βT βD lam μ η chiBar m i m hi (le_refl m) p, hη₀,
    zero_pow two_ne_zero]
  have := hpos p
  exact Real.diagQuadMaxEig_zero_right (by positivity)

private lemma vnnSpectralTheta_zeroAtM_eq_below {ι : Type*} (ϖ βT : ι → ℝ) (βD : ℕ → ι → ℝ)
    (lam μ η : ℕ → ℝ) (chiBar : ℝ) (m n : ℕ) (hnm : n < m) :
    vnnSpectralTheta ϖ βT βD lam μ (fun k ↦ if k = m then 0 else η k) chiBar n =
      vnnSpectralTheta ϖ βT βD lam μ η chiBar n := by
  rw [vnnSpectralTheta_def, vnnSpectralTheta_def]
  refine cascadeRecTheta_congr (m := n) (fun i j _ hjn ↦ ?_) n (le_refl n)
  exact congrArg Real.sqrt (vnnSpectralA_zeroAtM_eq_below ϖ βT βD lam μ η chiBar m (i + 1) j
    (Nat.succ_pos i) (lt_of_le_of_lt hjn hnm))

private lemma vnnSpectralTheta_zeroAtM_eq_proj {ι : Type*} (ϖ βT : ι → ℝ) (βD : ℕ → ι → ℝ)
    (lam μ η : ℕ → ℝ) (chiBar : ℝ) {m : ℕ} (hm : 1 ≤ m) (hpos : ∀ p, 0 < ϖ p) :
    vnnSpectralTheta ϖ βT βD lam μ (fun k ↦ if k = m then 0 else η k) chiBar m =
      vnnProjTheta ϖ βT βD lam μ η chiBar m := by
  cases m with
  | zero => omega
  | succ k =>
    rw [vnnSpectralTheta_succ, vnnProjTheta]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi1 := (Finset.mem_Icc.mp hi).1
    have him := (Finset.mem_Icc.mp hi).2
    have hlt : i - 1 < k + 1 := by omega
    rw [vnnSpectralTheta_zeroAtM_eq_below ϖ βT βD lam μ η chiBar (k + 1) (i - 1) hlt,
      vnnSpectralA_zeroAtM_eq_top ϖ βT βD lam μ η chiBar (k + 1) i hi1 him hpos]

/-- **Proposition `p:LipVNN-proj`** (weighted norm on $X \times_\varpi X \to X$):
the map sending $(x_0, b_0) \in X \times_\varpi X$ to the $m$-th layer output $x_m \in X$ of the
leaky unfolded network is $(\overline{\theta}_m / 2^{m-1})$-Lipschitz, and satisfies
$$\sqrt{\overline{a}_{1,m}} \le \frac{\overline{\theta}_m}{2^{m-1}} \le
\sqrt{\overline{a}_{m,m}} \Bigl(\prod_{n=1}^{m-1} a_{n,n}\Bigr)^{1/2}.$$ -/
theorem prop_lipVNN_proj (v : HilbertBasis ι ℝ X) (T : X →L[ℝ] Y) (D : ℕ → X →L[ℝ] Z)
    (βT : ι → ℝ) (βD : ℕ → ι → ℝ)
    (hT : ∀ p, (T.adjoint.comp T) (v p) = βT p • v p)
    (hD : ∀ n p, ((D n).adjoint.comp (D n)) (v p) = βD n p • v p)
    {ϖ : ι → ℝ} (hpos : ∀ p, 0 < ϖ p) {wMin wMax : ℝ} (hwMin : 0 < wMin)
    (hlow : ∀ p, wMin ≤ ϖ p) (hwMax : 0 < wMax) (hup : ∀ p, ϖ p ≤ wMax)
    {g₀ : X → EReal} (hg₀ : VariationalAnalysis.InGamma0 g₀)
    {lam μ : ℕ → ℝ} (hlam : ∀ n, 0 < lam n) (hμ : ∀ n, 0 < μ n) (chiBar : ℝ) (hχ : 0 ≤ chiBar)
    (η : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    let e := v.weightedEquiv hpos hwMin hlow hwMax hup
    let netOut : WithLp 2 (X × v.WeightedScale ϖ hpos) → X := fun z ↦
      unfoldedLeakageNet (rescaledStateOp T D lam μ chiBar) (rescaledBiasOp lam μ chiBar) η
        (rescaledProxOp g₀ lam μ chiBar) (e z.snd) z.fst m
    let θBar := vnnProjTheta ϖ βT βD lam μ η chiBar m
    LipschitzWith (Real.toNNReal (θBar / (2 : ℝ) ^ (m - 1))) netOut ∧
      Real.sqrt (vnnSpectralABar ϖ βT βD lam μ η chiBar 1 m) ≤ θBar / (2 : ℝ) ^ (m - 1) ∧
      θBar / (2 : ℝ) ^ (m - 1) ≤
        Real.sqrt (vnnSpectralABar ϖ βT βD lam μ η chiBar m m) *
          (∏ n ∈ Finset.Icc 1 (m - 1), vnnSpectralA ϖ βT βD lam μ η chiBar n n) ^ (1 / 2 : ℝ) := by
  intro e netOut θBar
  let η₀ := fun k ↦ if k = m then (0 : ℝ) else η k
  have hmain := prop_lipVNN_bias_weighted v T D βT βD hT hD hpos hwMin hlow hwMax hup hg₀
    hlam hμ chiBar hχ η₀ hm
  have hθ_eq : vnnSpectralTheta ϖ βT βD lam μ η₀ chiBar m = θBar :=
    vnnSpectralTheta_zeroAtM_eq_proj ϖ βT βD lam μ η chiBar hm hpos
  have ha_eq : vnnSpectralA ϖ βT βD lam μ η₀ chiBar 1 m =
      vnnSpectralABar ϖ βT βD lam μ η chiBar 1 m :=
    vnnSpectralA_zeroAtM_eq_top ϖ βT βD lam μ η chiBar m 1 (le_refl 1) hm hpos
  rw [hθ_eq, ha_eq] at hmain
  have hLip : LipschitzWith (Real.toNNReal (θBar / (2 : ℝ) ^ (m - 1))) netOut := by
    refine LipschitzWith.of_dist_le_mul fun z z' ↦ ?_
    let S₀ := vnnLayer e (rescaledStateOp T D lam μ chiBar) (rescaledBiasOp lam μ chiBar) η₀
      (rescaledProxOp g₀ lam μ chiBar) m
    have hnet : ∀ w : WithLp 2 (X × v.WeightedScale ϖ hpos), netOut w = (S₀ w).fst := fun w ↦ by
      have hw : w = WithLp.toLp 2 (w.fst, w.snd) := rfl
      dsimp only [S₀]
      conv_rhs => rw [hw, vnnLayer_fst_eq_unfoldedLeakageNet]
      exact (unfoldedLeakageNet_zeroAtM_eq _ _ η _ m (e w.snd) w.fst m (le_refl m)).symm
    rw [dist_eq_norm, dist_eq_norm, hnet z, hnet z']
    have hfst_le : ‖(S₀ z).fst - (S₀ z').fst‖ ≤ ‖S₀ z - S₀ z'‖ :=
      WithLp.norm_fst_le X (S₀ z - S₀ z')
    have hdist := hmain.1.dist_le_mul z z'
    rw [dist_eq_norm, dist_eq_norm] at hdist
    exact hfst_le.trans hdist
  have hupp : θBar / (2 : ℝ) ^ (m - 1) ≤
      Real.sqrt (vnnSpectralABar ϖ βT βD lam μ η chiBar m m) *
        (∏ n ∈ Finset.Icc 1 (m - 1), vnnSpectralA ϖ βT βD lam μ η chiBar n n) ^ (1 / 2 : ℝ) := by
    have hsplit : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_insert]
      constructor
      · intro ⟨h1, h2⟩
        rcases eq_or_lt_of_le h2 with rfl | hlt
        · left; rfl
        · right; exact ⟨h1, Nat.le_sub_one_of_lt hlt⟩
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨hm, le_rfl⟩
        · exact ⟨h1, h2.trans (Nat.sub_le m 1)⟩
    have hnot : m ∉ Finset.Icc 1 (m - 1) := by simp only [Finset.mem_Icc]; omega
    have hprod_split :
        ∏ n ∈ Finset.Icc 1 m, vnnSpectralA ϖ βT βD lam μ η₀ chiBar n n =
          vnnSpectralABar ϖ βT βD lam μ η chiBar m m *
            ∏ n ∈ Finset.Icc 1 (m - 1), vnnSpectralA ϖ βT βD lam μ η chiBar n n := by
      rw [hsplit, Finset.prod_insert hnot,
        vnnSpectralA_zeroAtM_eq_top ϖ βT βD lam μ η chiBar m m hm (le_refl m) hpos]
      congr 1
      refine Finset.prod_congr rfl fun n hn ↦ ?_
      have hn1 := (Finset.mem_Icc.mp hn).1
      have hn2 := (Finset.mem_Icc.mp hn).2
      have hnm : n < m := by omega
      exact vnnSpectralA_zeroAtM_eq_below ϖ βT βD lam μ η chiBar m n n hn1 hnm
    have hrpow : (vnnSpectralABar ϖ βT βD lam μ η chiBar m m *
          ∏ n ∈ Finset.Icc 1 (m - 1), vnnSpectralA ϖ βT βD lam μ η chiBar n n) ^ (1 / 2 : ℝ) =
        Real.sqrt (vnnSpectralABar ϖ βT βD lam μ η chiBar m m) *
          (∏ n ∈ Finset.Icc 1 (m - 1), vnnSpectralA ϖ βT βD lam μ η chiBar n n) ^ (1 / 2 : ℝ) := by
      rw [Real.mul_rpow (vnnSpectralABar_nonneg _ _ _ _ _ _ _ m m hpos)
          (Finset.prod_nonneg fun n _ ↦ vnnSpectralA_nonneg _ _ _ _ _ _ _ n n hpos),
        ← Real.sqrt_eq_rpow]
    exact hmain.2.2.trans_eq (by rw [hprod_split, hrpow])
  exact ⟨hLip, hmain.2.1, hupp⟩

end ProjectedTheorems

end SeminormBounds

/-! ### Section 4.5: Network with a Single Input and a Single Output (SISO) -/

section SISO

/-- Column spectral squared norm for $1 \le n \le m - 1$ (`\eqref{e:defain-bias2}`):
$\widehat{a}_{1,n} = \bigl(\sup_p \varpi_p |\beta_{1,n,p}\phi_p +
\widetilde{\beta}_{1,n,p}|^2\bigr) + \eta_{1,n}^2$. -/
noncomputable def vnnSpectralAHat {ι : Type*} (ϖ βT : ι → ℝ) (βD : ℕ → ι → ℝ) (lam μ η : ℕ → ℝ)
    (chiBar : ℝ) (φ : ι → ℝ) (n : ℕ) : ℝ :=
  (⨆ p : ι, ϖ p * (eigBetaProd βT βD lam μ chiBar 1 n p * φ p +
      eigTildeBeta βT βD lam μ η chiBar 1 n p) ^ 2) +
    etaProd η 1 n ^ 2

/-- Definitional unfolding of `vnnSpectralAHat`. -/
theorem vnnSpectralAHat_def {ι : Type*} (ϖ βT : ι → ℝ) (βD : ℕ → ι → ℝ) (lam μ η : ℕ → ℝ)
    (chiBar : ℝ) (φ : ι → ℝ) (n : ℕ) :
    vnnSpectralAHat ϖ βT βD lam μ η chiBar φ n =
      (⨆ p : ι, ϖ p * (eigBetaProd βT βD lam μ chiBar 1 n p * φ p +
          eigTildeBeta βT βD lam μ η chiBar 1 n p) ^ 2) +
        etaProd η 1 n ^ 2 := rfl

/-- Terminal SISO spectral squared norm (`\eqref{e:defain-projm2}`):
$\widehat{a}_{1,m} = \sup_p \varpi_p |\beta_{1,m,p}\phi_p + \widetilde{\beta}_{1,m,p}|^2$. -/
noncomputable def vnnSpectralAHatTerm {ι : Type*} (ϖ βT : ι → ℝ) (βD : ℕ → ι → ℝ)
    (lam μ η : ℕ → ℝ) (chiBar : ℝ) (φ : ι → ℝ) (m : ℕ) : ℝ :=
  ⨆ p : ι, ϖ p * (eigBetaProd βT βD lam μ chiBar 1 m p * φ p +
    eigTildeBeta βT βD lam μ η chiBar 1 m p) ^ 2

/-- Definitional unfolding of `vnnSpectralAHatTerm`. -/
theorem vnnSpectralAHatTerm_def {ι : Type*} (ϖ βT : ι → ℝ) (βD : ℕ → ι → ℝ)
    (lam μ η : ℕ → ℝ) (chiBar : ℝ) (φ : ι → ℝ) (m : ℕ) :
    vnnSpectralAHatTerm ϖ βT βD lam μ η chiBar φ m =
      ⨆ p : ι, ϖ p * (eigBetaProd βT βD lam μ chiBar 1 m p * φ p +
        eigTildeBeta βT βD lam μ η chiBar 1 m p) ^ 2 := rfl

/-- Nonnegativity of `vnnSpectralAHat`. -/
theorem vnnSpectralAHat_nonneg {ι : Type*} (ϖ βT : ι → ℝ) (βD : ℕ → ι → ℝ) (lam μ η : ℕ → ℝ)
    (chiBar : ℝ) (φ : ι → ℝ) (n : ℕ) (hpos : ∀ p, 0 < ϖ p) :
    0 ≤ vnnSpectralAHat ϖ βT βD lam μ η chiBar φ n := by
  rw [vnnSpectralAHat_def]
  have h1 : 0 ≤ ⨆ p : ι, ϖ p * (eigBetaProd βT βD lam μ chiBar 1 n p * φ p +
      eigTildeBeta βT βD lam μ η chiBar 1 n p) ^ 2 := by
    by_cases hne : Nonempty ι
    · exact Real.iSup_nonneg fun p ↦ by have := hpos p; positivity
    · have : IsEmpty ι := not_nonempty_iff.mp hne; simp
  linarith [sq_nonneg (etaProd η 1 n)]

/-- Nonnegativity of `vnnSpectralAHatTerm`. -/
theorem vnnSpectralAHatTerm_nonneg {ι : Type*} (ϖ βT : ι → ℝ) (βD : ℕ → ι → ℝ)
    (lam μ η : ℕ → ℝ) (chiBar : ℝ) (φ : ι → ℝ) (m : ℕ) (hpos : ∀ p, 0 < ϖ p) :
    0 ≤ vnnSpectralAHatTerm ϖ βT βD lam μ η chiBar φ m := by
  by_cases hne : Nonempty ι
  · exact Real.iSup_nonneg fun p ↦ by have := hpos p; positivity
  · have : IsEmpty ι := not_nonempty_iff.mp hne; simp [vnnSpectralAHatTerm]

/-- Dynamic programming SISO parameter $\widehat{\theta}_n$ (`\eqref{e:widehathetan}`):
$\widehat{\theta}_0 = 1$, $\widehat{\theta}_n = \sqrt{\widehat{a}_{1,n}} +
\sum_{i=2}^n \widehat{\theta}_{i-1}\sqrt{a_{i,n}}$. -/
noncomputable def vnnHatTheta {ι : Type*} (ϖ βT : ι → ℝ) (βD : ℕ → ι → ℝ) (lam μ η : ℕ → ℝ)
    (chiBar : ℝ) (φ : ι → ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => Real.sqrt (vnnSpectralAHat ϖ βT βD lam μ η chiBar φ (n + 1)) +
      ∑ i : Fin n,
        vnnHatTheta ϖ βT βD lam μ η chiBar φ (i.1 + 1) *
          Real.sqrt (vnnSpectralA ϖ βT βD lam μ η chiBar (i.1 + 2) (n + 1))
  decreasing_by exact Nat.succ_lt_succ i.isLt

/-- Zero-layer value `vnnHatTheta ... 0 = 1`. -/
@[simp, grind =]
theorem vnnHatTheta_zero {ι : Type*} (ϖ βT : ι → ℝ) (βD : ℕ → ι → ℝ) (lam μ η : ℕ → ℝ)
    (chiBar : ℝ) (φ : ι → ℝ) : vnnHatTheta ϖ βT βD lam μ η chiBar φ 0 = 1 := by
  rw [vnnHatTheta]

/-- Successor-layer recurrence of `vnnHatTheta`. -/
theorem vnnHatTheta_succ {ι : Type*} (ϖ βT : ι → ℝ) (βD : ℕ → ι → ℝ) (lam μ η : ℕ → ℝ)
    (chiBar : ℝ) (φ : ι → ℝ) (n : ℕ) :
    vnnHatTheta ϖ βT βD lam μ η chiBar φ (n + 1) =
      Real.sqrt (vnnSpectralAHat ϖ βT βD lam μ η chiBar φ (n + 1)) +
        ∑ i ∈ Finset.Icc 2 (n + 1),
          vnnHatTheta ϖ βT βD lam μ η chiBar φ (i - 1) *
            Real.sqrt (vnnSpectralA ϖ βT βD lam μ η chiBar i (n + 1)) := by
  rw [vnnHatTheta]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun j ↦
    vnnHatTheta ϖ βT βD lam μ η chiBar φ (j + 1) *
      Real.sqrt (vnnSpectralA ϖ βT βD lam μ η chiBar (j + 2) (n + 1)))]
  refine Finset.sum_bij (fun j _ ↦ j + 2) (fun j hj ↦ ?_) (fun j₁ _ j₂ _ h ↦ by omega)
    (fun i hi ↦ ⟨i - 2, ?_, by have := (Finset.mem_Icc.mp hi).1; omega⟩) (fun j _ ↦ ?_)
  · have := Finset.mem_range.mp hj
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · have := Finset.mem_Icc.mp hi
    exact Finset.mem_range.mpr (by omega)
  · rfl

/-- Nonnegativity of `vnnHatTheta`. -/
theorem vnnHatTheta_nonneg {ι : Type*} (ϖ βT : ι → ℝ) (βD : ℕ → ι → ℝ) (lam μ η : ℕ → ℝ)
    (chiBar : ℝ) (φ : ι → ℝ) (n : ℕ) :
    0 ≤ vnnHatTheta ϖ βT βD lam μ η chiBar φ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ k =>
      rw [vnnHatTheta_succ]
      refine add_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun i hi ↦ ?_)
      have hi_le : i - 1 < k + 1 := by have := (Finset.mem_Icc.mp hi).2; omega
      exact mul_nonneg (ih (i - 1) hi_le) (Real.sqrt_nonneg _)

/-- Terminal SISO complexity parameter $\widehat{\theta}_m$ (`\eqref{e:widehathetam}`):
$\widehat{\theta}_m = \sqrt{\widehat{a}_{1,m}} +
\sum_{i=2}^m \widehat{\theta}_{i-1}\sqrt{\overline{a}_{i,m}}$. -/
noncomputable def vnnHatThetaTerm {ι : Type*} (ϖ βT : ι → ℝ) (βD : ℕ → ι → ℝ) (lam μ η : ℕ → ℝ)
    (chiBar : ℝ) (φ : ι → ℝ) (m : ℕ) : ℝ :=
  Real.sqrt (vnnSpectralAHatTerm ϖ βT βD lam μ η chiBar φ m) +
    ∑ i ∈ Finset.Icc 2 m,
      vnnHatTheta ϖ βT βD lam μ η chiBar φ (i - 1) *
        Real.sqrt (vnnSpectralABar ϖ βT βD lam μ η chiBar i m)

/-- Definitional unfolding of `vnnHatThetaTerm`. -/
theorem vnnHatThetaTerm_def {ι : Type*} (ϖ βT : ι → ℝ) (βD : ℕ → ι → ℝ) (lam μ η : ℕ → ℝ)
    (chiBar : ℝ) (φ : ι → ℝ) (m : ℕ) :
    vnnHatThetaTerm ϖ βT βD lam μ η chiBar φ m =
      Real.sqrt (vnnSpectralAHatTerm ϖ βT βD lam μ η chiBar φ m) +
        ∑ i ∈ Finset.Icc 2 m,
          vnnHatTheta ϖ βT βD lam μ η chiBar φ (i - 1) *
            Real.sqrt (vnnSpectralABar ϖ βT βD lam μ η chiBar i m) := rfl

/-- Nonnegativity of `vnnHatThetaTerm`. -/
theorem vnnHatThetaTerm_nonneg {ι : Type*} (ϖ βT : ι → ℝ) (βD : ℕ → ι → ℝ) (lam μ η : ℕ → ℝ)
    (chiBar : ℝ) (φ : ι → ℝ) (m : ℕ) :
    0 ≤ vnnHatThetaTerm ϖ βT βD lam μ η chiBar φ m :=
  add_nonneg (Real.sqrt_nonneg _)
    (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (vnnHatTheta_nonneg ϖ βT βD lam μ η chiBar φ (i - 1)) (Real.sqrt_nonneg _))

section SISOChain

universe u

/-- Space family for the SISO cascade: input space $E$ at index $0$, and `WithLp 2 (X × E)` at
every positive index $n \ge 1$. -/
def sisoSpace (X E : Type u) : ℕ → Type u
  | 0 => E
  | _ + 1 => WithLp 2 (X × E)

/-- Normed additive commutative group structure on `sisoSpace X E n` ($E$ at $n = 0$ and
`WithLp 2 (X × E)` at $n + 1$). -/
@[instance_reducible]
noncomputable instance instNormedAddCommGroupSisoSpace {X E : Type u}
    [NormedAddCommGroup X] [NormedAddCommGroup E] (n : ℕ) :
    NormedAddCommGroup (sisoSpace X E n) :=
  match n with
  | 0 => inferInstanceAs (NormedAddCommGroup E)
  | _ + 1 => inferInstanceAs (NormedAddCommGroup (WithLp 2 (X × E)))

/-- Real inner product space structure on `sisoSpace X E n` ($E$ at $n = 0$ and
`WithLp 2 (X × E)` at $n + 1$). -/
@[instance_reducible]
noncomputable instance instInnerProductSpaceSisoSpace {X E : Type u}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (n : ℕ) :
    InnerProductSpace ℝ (sisoSpace X E n) :=
  match n with
  | 0 => inferInstanceAs (InnerProductSpace ℝ E)
  | _ + 1 => inferInstanceAs (InnerProductSpace ℝ (WithLp 2 (X × E)))

/-- Canonical linear isometry equivalence identifying `E` with `sisoSpace X E 0`. -/
noncomputable def sisoZeroEquiv (X E : Type u) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] : E ≃ₗᵢ[ℝ] sisoSpace X E 0 where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

/-- Evaluation of `sisoZeroEquiv`. -/
theorem sisoZeroEquiv_apply (X E : Type u) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x : E) :
    sisoZeroEquiv X E x = x := rfl

/-- Evaluation of `(sisoZeroEquiv X E).symm`. -/
theorem sisoZeroEquiv_symm_apply (X E : Type u) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x : sisoSpace X E 0) :
    (sisoZeroEquiv X E).symm x = x := rfl

/-- Canonical linear isometry equivalence identifying `WithLp 2 (X × E)` with
`sisoSpace X E (n + 1)`. -/
noncomputable def sisoSuccEquiv (X E : Type u) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (n : ℕ) :
    WithLp 2 (X × E) ≃ₗᵢ[ℝ] sisoSpace X E (n + 1) where
  toFun z := z
  invFun z := z
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

/-- Evaluation of `sisoSuccEquiv`. -/
theorem sisoSuccEquiv_apply (X E : Type u) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (n : ℕ) (z : WithLp 2 (X × E)) :
    sisoSuccEquiv X E n z = z := rfl

/-- Evaluation of `(sisoSuccEquiv X E n).symm`. -/
theorem sisoSuccEquiv_symm_apply (X E : Type u) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (n : ℕ) (z : sisoSpace X E (n + 1)) :
    (sisoSuccEquiv X E n).symm z = z := rfl

/-- First-coordinate projection `sisoSpace X E (n + 1) →L[ℝ] X` (decimation operator $D_x$). -/
noncomputable def sisoProjFst (X E : Type u) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (n : ℕ) : sisoSpace X E (n + 1) →L[ℝ] X :=
  (WithLp.fstL 2 ℝ X E).comp
    (sisoSuccEquiv X E n).symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- Definitional unfolding of `sisoProjFst`. -/
theorem sisoProjFst_def (X E : Type u) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (n : ℕ) :
    sisoProjFst X E n =
      (WithLp.fstL 2 ℝ X E).comp
        (sisoSuccEquiv X E n).symm.toContinuousLinearEquiv.toContinuousLinearMap := rfl

variable {X E : Type u} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma opNorm_conj_equiv {H₁ H₁' H₂ H₂' : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [NormedAddCommGroup H₁'] [NormedSpace ℝ H₁']
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [NormedAddCommGroup H₂'] [NormedSpace ℝ H₂']
    (e₂ : H₂ ≃ₗᵢ[ℝ] H₂') (e₁ : H₁' ≃ₗᵢ[ℝ] H₁) (L : H₁ →L[ℝ] H₂) :
    ‖(e₂.toContinuousLinearEquiv.toContinuousLinearMap.comp L).comp
        e₁.toContinuousLinearEquiv.toContinuousLinearMap‖ = ‖L‖ := by
  set M := (e₂.toContinuousLinearEquiv.toContinuousLinearMap.comp L).comp
    e₁.toContinuousLinearEquiv.toContinuousLinearMap
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) fun x ↦ ?_
    change ‖e₂ (L (e₁ x))‖ ≤ ‖L‖ * ‖x‖
    rw [e₂.norm_map]
    exact (L.le_opNorm (e₁ x)).trans_eq (by rw [e₁.norm_map])
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun y ↦ ?_
    have hy : L y = e₂.symm (M (e₁.symm y)) := by
      change L y = e₂.symm (e₂ (L (e₁ (e₁.symm y))))
      simp
    rw [hy, e₂.symm.norm_map]
    exact (M.le_opNorm (e₁.symm y)).trans_eq (by rw [e₁.symm.norm_map])

private lemma norm_sisoProjFst_le_one (n : ℕ) : ‖sisoProjFst X E n‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
  change ‖((sisoSuccEquiv X E n).symm z).fst‖ ≤ 1 * ‖z‖
  rw [one_mul]
  exact (WithLp.norm_fst_le X ((sisoSuccEquiv X E n).symm z)).trans_eq
    ((sisoSuccEquiv X E n).symm.norm_map z)

/-- First linear SISO block $\widehat{U}_1 = U_1 \circ \begin{bmatrix} F \\ I \end{bmatrix} :
E \to X \times E$. -/
noncomputable def sisoInitOp (e : E ≃L[ℝ] X) (F W₁ V₁ : X →L[ℝ] X) (η₁ : ℝ) :
    E →L[ℝ] WithLp 2 (X × E) :=
  (vnnBlockOp e W₁ V₁ η₁).comp
    ((WithLp.inlL 2 ℝ X E).comp (F.comp e.toContinuousLinearMap) +
      (WithLp.inrL 2 ℝ X E))

/-- Definitional unfolding of `sisoInitOp`. -/
theorem sisoInitOp_def (e : E ≃L[ℝ] X) (F W₁ V₁ : X →L[ℝ] X) (η₁ : ℝ) :
    sisoInitOp e F W₁ V₁ η₁ =
      (vnnBlockOp e W₁ V₁ η₁).comp
        ((WithLp.inlL 2 ℝ X E).comp (F.comp e.toContinuousLinearMap) +
          (WithLp.inrL 2 ℝ X E)) := rfl

/-- Linear step sequence for the SISO cascade (`k = 0` uses $\widehat{U}_1$, `k ≥ 1` uses
$U_{k+1}$). -/
noncomputable def sisoLinStep (e : E ≃L[ℝ] X) (F : X →L[ℝ] X) (W V : ℕ → X →L[ℝ] X)
    (η : ℕ → ℝ) : (k : ℕ) → sisoSpace X E k →L[ℝ] sisoSpace X E (k + 1)
  | 0 =>
      ((sisoSuccEquiv X E 0).toContinuousLinearEquiv.toContinuousLinearMap.comp
          (sisoInitOp e F (W 1) (V 1) (η 1))).comp
        (sisoZeroEquiv X E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  | k + 1 =>
      ((sisoSuccEquiv X E (k + 1)).toContinuousLinearEquiv.toContinuousLinearMap.comp
          (vnnBlockOp e (W (k + 2)) (V (k + 2)) (η (k + 2)))).comp
        (sisoSuccEquiv X E k).symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- Nonlinear step sequence for the SISO cascade. -/
noncomputable def sisoNonlinStep (R : ℕ → X → X) :
    (k : ℕ) → sisoSpace X E (k + 1) → sisoSpace X E (k + 1)
  | k => fun z ↦ sisoSuccEquiv X E k (vnnNonlinOp (R (k + 1)) ((sisoSuccEquiv X E k).symm z))

private lemma isFirmlyNonexpansive_sisoNonlinStep {R : X → X} (hR : IsFirmlyNonexpansive R)
    (k : ℕ) :
    IsFirmlyNonexpansive (fun z : sisoSpace X E (k + 1) ↦
      sisoSuccEquiv X E k (vnnNonlinOp R ((sisoSuccEquiv X E k).symm z))) := by
  intro z w
  have hfn := isFirmlyNonexpansive_vnnNonlinOp (E := E) hR
    ((sisoSuccEquiv X E k).symm z) ((sisoSuccEquiv X E k).symm w)
  have h1 : ‖sisoSuccEquiv X E k (vnnNonlinOp R ((sisoSuccEquiv X E k).symm z)) -
        sisoSuccEquiv X E k (vnnNonlinOp R ((sisoSuccEquiv X E k).symm w))‖ =
      ‖vnnNonlinOp R ((sisoSuccEquiv X E k).symm z) -
        vnnNonlinOp R ((sisoSuccEquiv X E k).symm w)‖ := by
    rw [← map_sub, (sisoSuccEquiv X E k).norm_map]
  have h2 : ‖(z - sisoSuccEquiv X E k (vnnNonlinOp R ((sisoSuccEquiv X E k).symm z))) -
        (w - sisoSuccEquiv X E k (vnnNonlinOp R ((sisoSuccEquiv X E k).symm w)))‖ =
      ‖((sisoSuccEquiv X E k).symm z - vnnNonlinOp R ((sisoSuccEquiv X E k).symm z)) -
        ((sisoSuccEquiv X E k).symm w - vnnNonlinOp R ((sisoSuccEquiv X E k).symm w))‖ := by
    have hz : z = sisoSuccEquiv X E k ((sisoSuccEquiv X E k).symm z) :=
      ((sisoSuccEquiv X E k).apply_symm_apply z).symm
    have hw : w = sisoSuccEquiv X E k ((sisoSuccEquiv X E k).symm w) :=
      ((sisoSuccEquiv X E k).apply_symm_apply w).symm
    conv_lhs => rw [hz, hw, ← map_sub, ← map_sub, ← map_sub]
    exact (sisoSuccEquiv X E k).norm_map _
  have h3 : ‖z - w‖ = ‖(sisoSuccEquiv X E k).symm z - (sisoSuccEquiv X E k).symm w‖ := by
    rw [← map_sub, (sisoSuccEquiv X E k).symm.norm_map]
  rw [h1, h2, h3]
  exact hfn

/-- Explicit form of `sisoInitOp` as a column block operator. -/
theorem sisoInitOp_eq_col (e : E ≃L[ℝ] X) (F W₁ V₁ : X →L[ℝ] X) (η₁ : ℝ) :
    sisoInitOp e F W₁ V₁ η₁ =
      (WithLp.inlL 2 ℝ X E).comp (((W₁.comp F + V₁)).comp e.toContinuousLinearMap) +
        (WithLp.inrL 2 ℝ X E).comp (η₁ • ContinuousLinearMap.id ℝ E) := by
  apply ContinuousLinearMap.ext
  intro b
  apply WithLp.ofLp_injective 2
  simp [sisoInitOp, WithLp.inlL_apply, WithLp.inrL_apply]

/-- For every $k$, `(sisoSuccEquiv X E k).symm ∘ linSlice (sisoLinStep e F W V η) 0 (k + 1)
∘ sisoZeroEquiv X E` equals the column block operator
$\begin{bmatrix} (W_{1, k+1} F + \widetilde{W}_{1, k+1}) \circ e \\ \eta_{1, k+1} \mathrm{id}
\end{bmatrix}$. -/
theorem linSlice_sisoLinStep_zero (e : E ≃L[ℝ] X) (F : X →L[ℝ] X) (W V : ℕ → X →L[ℝ] X)
    (η : ℕ → ℝ) (k : ℕ) :
    ((sisoSuccEquiv X E k).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (linSlice (sisoLinStep e F W V η) 0 (k + 1))).comp
      (sisoZeroEquiv X E).toContinuousLinearEquiv.toContinuousLinearMap =
      (WithLp.inlL 2 ℝ X E).comp
          ((((rangeProdW W 1 (k + 1)).comp F + leakageBiasOp V W η 1 (k + 1))).comp
            e.toContinuousLinearMap) +
        (WithLp.inrL 2 ℝ X E).comp (etaProd η 1 (k + 1) • ContinuousLinearMap.id ℝ E) := by
  induction k with
  | zero =>
    rw [linSlice_step]
    apply ContinuousLinearMap.ext
    intro b
    apply WithLp.ofLp_injective 2
    simp [sisoLinStep, sisoInitOp_eq_col]
  | succ k ih =>
    rw [linSlice_succ _ (Nat.zero_le (k + 1))]
    have hstep : sisoLinStep e F W V η (k + 1) =
        ((sisoSuccEquiv X E (k + 1)).toContinuousLinearEquiv.toContinuousLinearMap.comp
          (vnnBlockOp e (W (k + 2)) (V (k + 2)) (η (k + 2)))).comp
          (sisoSuccEquiv X E k).symm.toContinuousLinearEquiv.toContinuousLinearMap := rfl
    have hconj :
        ((sisoSuccEquiv X E (k + 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((sisoLinStep e F W V η (k + 1)).comp (linSlice (sisoLinStep e F W V η) 0 (k + 1)))).comp
          (sisoZeroEquiv X E).toContinuousLinearEquiv.toContinuousLinearMap =
        (vnnBlockOp e (W (k + 2)) (V (k + 2)) (η (k + 2))).comp
          (((sisoSuccEquiv X E k).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
            (linSlice (sisoLinStep e F W V η) 0 (k + 1))).comp
            (sisoZeroEquiv X E).toContinuousLinearEquiv.toContinuousLinearMap) := by
      apply ContinuousLinearMap.ext
      intro b
      simp [hstep]
    rw [hconj, ih]
    apply ContinuousLinearMap.ext
    intro b
    have hk2 : k + 2 = k + 1 + 1 := rfl
    have hz : ((WithLp.inlL 2 ℝ X E).comp
          ((((rangeProdW W 1 (k + 1)).comp F + leakageBiasOp V W η 1 (k + 1))).comp
            e.toContinuousLinearMap) +
        (WithLp.inrL 2 ℝ X E).comp
          (etaProd η 1 (k + 1) • ContinuousLinearMap.id ℝ E)) b =
        WithLp.toLp 2
          (rangeProdW W 1 (k + 1) (F (e b)) + leakageBiasOp V W η 1 (k + 1) (e b),
           etaProd η 1 (k + 1) • b) := by
      simp [WithLp.inlL_apply, WithLp.inrL_apply, ← WithLp.toLp_smul, ← WithLp.toLp_add]
    have hL :
        (vnnBlockOp e (W (k + 2)) (V (k + 2)) (η (k + 2)))
          (((WithLp.inlL 2 ℝ X E).comp
              ((((rangeProdW W 1 (k + 1)).comp F + leakageBiasOp V W η 1 (k + 1))).comp
                e.toContinuousLinearMap) +
            (WithLp.inrL 2 ℝ X E).comp
              (etaProd η 1 (k + 1) • ContinuousLinearMap.id ℝ E)) b) =
        WithLp.toLp 2
          (W (k + 2) (rangeProdW W 1 (k + 1) (F (e b)) + leakageBiasOp V W η 1 (k + 1) (e b)) +
            etaProd η 1 (k + 1) • V (k + 2) (e b),
           (η (k + 2) * etaProd η 1 (k + 1)) • b) := by
      rw [hz, vnnBlockOp_apply, WithLp.toLp_fst, WithLp.toLp_snd, map_smul, map_smul, smul_smul]
    have hR :
        ((WithLp.inlL 2 ℝ X E).comp
            ((((rangeProdW W 1 (k + 1 + 1)).comp F + leakageBiasOp V W η 1 (k + 1 + 1))).comp
              e.toContinuousLinearMap) +
          (WithLp.inrL 2 ℝ X E).comp
            (etaProd η 1 (k + 1 + 1) • ContinuousLinearMap.id ℝ E)) b =
        WithLp.toLp 2
          (rangeProdW W 1 (k + 1 + 1) (F (e b)) + leakageBiasOp V W η 1 (k + 1 + 1) (e b),
           etaProd η 1 (k + 1 + 1) • b) := by
      simp [WithLp.inlL_apply, WithLp.inrL_apply, ← WithLp.toLp_smul, ← WithLp.toLp_add]
    rw [ContinuousLinearMap.comp_apply, hL, hR]
    refine congrArg (WithLp.toLp 2) (Prod.ext ?_ ?_)
    · rw [rangeProdW_succ_of_le W (by omega : 1 ≤ k + 1 + 1),
        leakageBiasOp_succ V W η (by omega : 1 ≤ k + 1 + 1), hk2]
      simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply, map_add]
      module
    · rw [etaProd_succ_of_le η (by omega : 1 ≤ k + 1 + 1), hk2]

/-- For every $j \le k$ (representing $2 \le i = j + 2 \le (k + 1) + 1$), conjugating
`linSlice (sisoLinStep e F W V η) (j + 1) (k + 1)` by `sisoSuccEquiv` equals
`vnnBlockOp e (rangeProdW W (j + 2) (k + 1)) (leakageBiasOp V W η (j + 2) (k + 1))
(etaProd η (j + 2) (k + 1))`. -/
theorem linSlice_sisoLinStep_pos (e : E ≃L[ℝ] X) (F : X →L[ℝ] X) (W V : ℕ → X →L[ℝ] X)
    (η : ℕ → ℝ) {j k : ℕ} (hjk : j ≤ k) :
    ((sisoSuccEquiv X E k).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (linSlice (sisoLinStep e F W V η) (j + 1) (k + 1))).comp
      (sisoSuccEquiv X E j).toContinuousLinearEquiv.toContinuousLinearMap =
      vnnBlockOp e (rangeProdW W (j + 2) (k + 1)) (leakageBiasOp V W η (j + 2) (k + 1))
        (etaProd η (j + 2) (k + 1)) := by
  induction k with
  | zero =>
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hjk
    subst hj0
    rw [linSlice_self, rangeProdW_of_lt W (by omega), leakageBiasOp_of_lt V W η (by omega),
      etaProd_of_lt η (by omega), vnnBlockOp_def, ContinuousLinearMap.zero_comp, one_smul,
      ContinuousLinearMap.blockOp_id]
    apply ContinuousLinearMap.ext
    intro z
    simp
  | succ k ih =>
    rcases eq_or_lt_of_le hjk with rfl | hlt
    · rw [linSlice_self, rangeProdW_of_lt W (by omega),
        leakageBiasOp_of_lt V W η (by omega), etaProd_of_lt η (by omega),
        vnnBlockOp_def, ContinuousLinearMap.zero_comp, one_smul, ContinuousLinearMap.blockOp_id]
      apply ContinuousLinearMap.ext
      intro z
      simp
    · have hk_le : j ≤ k := Nat.lt_succ_iff.mp hlt
      have hjk_le : j + 2 ≤ k + 1 + 1 := by omega
      rw [linSlice_succ _ (Nat.succ_le_succ hk_le)]
      have hstep : sisoLinStep e F W V η (k + 1) =
          ((sisoSuccEquiv X E (k + 1)).toContinuousLinearEquiv.toContinuousLinearMap.comp
            (vnnBlockOp e (W (k + 2)) (V (k + 2)) (η (k + 2)))).comp
            (sisoSuccEquiv X E k).symm.toContinuousLinearEquiv.toContinuousLinearMap := rfl
      have hconj :
          ((sisoSuccEquiv X E (k + 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
            ((sisoLinStep e F W V η (k + 1)).comp
              (linSlice (sisoLinStep e F W V η) (j + 1) (k + 1)))).comp
            (sisoSuccEquiv X E j).toContinuousLinearEquiv.toContinuousLinearMap =
          (vnnBlockOp e (W (k + 2)) (V (k + 2)) (η (k + 2))).comp
            (((sisoSuccEquiv X E k).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
              (linSlice (sisoLinStep e F W V η) (j + 1) (k + 1))).comp
              (sisoSuccEquiv X E j).toContinuousLinearEquiv.toContinuousLinearMap) := by
        apply ContinuousLinearMap.ext
        intro z
        simp [hstep]
      rw [hconj, ih hk_le]
      apply ContinuousLinearMap.ext
      intro z
      apply WithLp.ofLp_injective 2
      refine Prod.ext ?_ ?_
      · simp only [ContinuousLinearMap.comp_apply, vnnBlockOp_apply, WithLp.toLp_fst,
          WithLp.toLp_snd, rangeProdW_succ_of_le W hjk_le,
          leakageBiasOp_succ V W η hjk_le, add_apply, smul_apply, map_add, map_smul]
        module
      · simp only [ContinuousLinearMap.comp_apply, vnnBlockOp_apply, WithLp.toLp_snd,
          etaProd_succ_of_le η hjk_le, smul_smul]

/-- The $n$-layer SISO cascade (`n = k + 1 ≥ 1`) coincides in its first coordinate with
`unfoldedLeakageNet W V η R (e b₀) (F (e b₀)) (k + 1)` and in its second coordinate with
$\eta_{1, k+1} b_0$. -/
theorem cascadedLayer_siso_eq_unfoldedLeakageNet (e : E ≃L[ℝ] X) (F : X →L[ℝ] X)
    (W V : ℕ → X →L[ℝ] X) (η : ℕ → ℝ) (R : ℕ → X → X) (b₀ : E) (k : ℕ) :
    (sisoSuccEquiv X E k).symm
        (cascadedLayer (sisoLinStep e F W V η) (sisoNonlinStep R) (k + 1)
          (sisoZeroEquiv X E b₀)) =
      WithLp.toLp 2 (unfoldedLeakageNet W V η R (e b₀) (F (e b₀)) (k + 1),
        etaProd η 1 (k + 1) • b₀) := by
  induction k with
  | zero =>
    rw [cascadedLayer_succ, cascadedLayer_zero, sisoNonlinStep, sisoLinStep]
    change (sisoSuccEquiv X E 0).symm (sisoSuccEquiv X E 0 (vnnNonlinOp (R 1)
      ((sisoSuccEquiv X E 0).symm (sisoSuccEquiv X E 0 (sisoInitOp e F (W 1) (V 1) (η 1)
        ((sisoZeroEquiv X E).symm (sisoZeroEquiv X E b₀))))))) = _
    simp only [LinearIsometryEquiv.symm_apply_apply, sisoInitOp, ContinuousLinearMap.comp_apply,
      add_apply, WithLp.inlL_apply, WithLp.inrL_apply, vnnBlockOp_apply, vnnNonlinOp_def,
      unfoldedLeakageNet_succ, unfoldedLeakageNet_zero, leakageBiasStepOp_apply, Nat.sub_self,
      etaProd_of_lt η zero_lt_one, one_smul, etaProd_self η 1]
    congr 1
    refine Prod.ext ?_ ?_
    · congr 1
      simp
    · simp
  | succ k ih =>
    rw [cascadedLayer_succ, sisoNonlinStep, sisoLinStep]
    change (sisoSuccEquiv X E (k + 1)).symm (sisoSuccEquiv X E (k + 1) (vnnNonlinOp (R (k + 2))
      ((sisoSuccEquiv X E (k + 1)).symm (sisoSuccEquiv X E (k + 1)
        (vnnBlockOp e (W (k + 2)) (V (k + 2)) (η (k + 2))
          ((sisoSuccEquiv X E k).symm
            (cascadedLayer (sisoLinStep e F W V η) (sisoNonlinStep R) (k + 1)
              (sisoZeroEquiv X E b₀)))))))) = _
    simp only [LinearIsometryEquiv.symm_apply_apply]
    rw [ih, vnnBlockOp_apply, vnnNonlinOp_def]
    conv_rhs => rw [unfoldedLeakageNet_succ]
    refine congrArg (WithLp.toLp 2) (Prod.ext ?_ ?_)
    · simp only [WithLp.toLp_fst, WithLp.toLp_snd, leakageBiasStepOp_apply, Nat.add_sub_cancel,
        map_smul]
    · simp only [WithLp.toLp_snd, smul_smul, etaProd_succ_of_le η (Nat.le_add_left 1 (k + 1))]

end SISOChain

section SISOTheorems

variable {ι X Y Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]

/-- **Lemma `e:normUni-proj2`** (SISO linear slice operator norms):
for $m \ge 2$ and diagonal pre-filter $F = v.\mathrm{diagonalCLM}(\phi)$:
1. for $1 \le n \le m - 1$, $\|U_n \circ \cdots \circ U_2 \circ \widehat{U}_1\| =
   \sqrt{\widehat{a}_{1,n}}$ (when $\iota$ is nonempty);
2. for the terminal projected operator $\overline{U}_m \circ U_{m-1} \circ \cdots \circ
   \widehat{U}_1$ (where $\overline{U}_m = \mathrm{fstL} \circ U_m$), its norm equals
   $\sqrt{\widehat{a}_{1,m}}$. -/
theorem norm_linSlice_siso_eq [Nonempty ι] (v : HilbertBasis ι ℝ X) (T : X →L[ℝ] Y)
    (D : ℕ → X →L[ℝ] Z) (βT : ι → ℝ) (βD : ℕ → ι → ℝ)
    (hT : ∀ p, (T.adjoint.comp T) (v p) = βT p • v p)
    (hD : ∀ n p, ((D n).adjoint.comp (D n)) (v p) = βD n p • v p)
    {ϖ : ι → ℝ} (hpos : ∀ p, 0 < ϖ p) {wMin wMax : ℝ} (hwMin : 0 < wMin)
    (hlow : ∀ p, wMin ≤ ϖ p) (hwMax : 0 < wMax) (hup : ∀ p, ϖ p ≤ wMax)
    (lam μ η : ℕ → ℝ) (chiBar : ℝ) {φ : ι → ℝ} (hφ : BddAbove (Set.range fun p ↦ |φ p|)) :
    let e := v.weightedEquiv hpos hwMin hlow hwMax hup
    let F := v.diagonalCLM φ hφ
    let USeq := sisoLinStep e F (rescaledStateOp T D lam μ chiBar)
      (rescaledBiasOp lam μ chiBar) η
    (∀ n, 1 ≤ n →
        ‖linSlice USeq 0 n‖ = Real.sqrt (vnnSpectralAHat ϖ βT βD lam μ η chiBar φ n)) ∧
      (∀ k,
        ‖(sisoProjFst X (v.WeightedScale ϖ hpos) k).comp (linSlice USeq 0 (k + 1))‖ =
          Real.sqrt (vnnSpectralAHatTerm ϖ βT βD lam μ η chiBar φ (k + 1))) := by
  intro e F USeq
  let E := v.WeightedScale ϖ hpos
  let eZero := (sisoZeroEquiv X E).toContinuousLinearEquiv.toContinuousLinearMap
  have hdiag (n : ℕ) : ∃ (hψ : BddAbove (Set.range fun p ↦
      |eigBetaProd βT βD lam μ chiBar 1 n p * φ p + eigTildeBeta βT βD lam μ η chiBar 1 n p|)),
      (rangeProdW (rescaledStateOp T D lam μ chiBar) 1 n).comp F +
        leakageBiasOp (rescaledBiasOp lam μ chiBar) (rescaledStateOp T D lam μ chiBar) η 1 n =
      v.diagonalCLM (fun p ↦ eigBetaProd βT βD lam μ chiBar 1 n p * φ p +
        eigTildeBeta βT βD lam μ η chiBar 1 n p) hψ := by
    have heig : ∀ p, ((rangeProdW (rescaledStateOp T D lam μ chiBar) 1 n).comp F +
        leakageBiasOp (rescaledBiasOp lam μ chiBar) (rescaledStateOp T D lam μ chiBar) η 1 n)
          (v p) =
        (eigBetaProd βT βD lam μ chiBar 1 n p * φ p +
          eigTildeBeta βT βD lam μ η chiBar 1 n p) • v p := fun p ↦ by
      simp only [add_apply, ContinuousLinearMap.comp_apply, F,
        v.diagonalCLM_basis, map_smul,
        rangeProdW_rescaled_eig v T D βT βD hT hD lam μ chiBar 1 n p,
        leakageBiasOp_rescaled_eig v T D βT βD hT hD lam μ η chiBar 1 n p, smul_smul, add_smul]
      ring_nf
    exact ⟨bddAbove_abs_of_eigenvector v _ _ heig, clm_eq_diagonalCLM_of_eigenvector v _ _ heig⟩
  refine ⟨fun n hn ↦ ?_, fun k ↦ ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    obtain ⟨hψ, hL⟩ := hdiag (k + 1)
    let eSucc := (sisoSuccEquiv X E k).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hnorm_eq : ‖linSlice USeq 0 (k + 1)‖ =
        ‖(eSucc.comp (linSlice USeq 0 (k + 1))).comp eZero‖ :=
      (opNorm_conj_equiv (sisoSuccEquiv X E k).symm (sisoZeroEquiv X E)
        (linSlice USeq 0 (k + 1))).symm
    rw [hnorm_eq, linSlice_sisoLinStep_zero e F _ _ η k, hL]
    have hsq := v.opNorm_sq_blockColOp_weighted_eq_add hψ hpos hwMin hlow hwMax hup
      (etaProd η 1 (k + 1))
    dsimp only at hsq
    change ‖(WithLp.inlL 2 ℝ X E).comp ((v.diagonalCLM _ hψ).comp e.toContinuousLinearMap) +
      (WithLp.inrL 2 ℝ X E).comp (etaProd η 1 (k + 1) • ContinuousLinearMap.id ℝ E)‖ = _
    have hsq' : _ ^ 2 = vnnSpectralAHat ϖ βT βD lam μ η chiBar φ (k + 1) := hsq
    rw [← hsq', Real.sqrt_sq (norm_nonneg _)]
  · obtain ⟨hψ, hL⟩ := hdiag (k + 1)
    let eSucc := (sisoSuccEquiv X E k).symm.toContinuousLinearEquiv.toContinuousLinearMap
    let eZeroInv := (sisoZeroEquiv X E).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hcomp_eq : (sisoProjFst X E k).comp (linSlice USeq 0 (k + 1)) =
        ((WithLp.fstL 2 ℝ X E).comp
          ((eSucc.comp (linSlice USeq 0 (k + 1))).comp eZero)).comp eZeroInv := by
      ext z
      simp [sisoProjFst, eSucc, eZero, eZeroInv]
    have hnorm_eq : ‖(sisoProjFst X E k).comp (linSlice USeq 0 (k + 1))‖ =
        ‖(WithLp.fstL 2 ℝ X E).comp
          ((eSucc.comp (linSlice USeq 0 (k + 1))).comp eZero)‖ := by
      rw [hcomp_eq]
      have hid := opNorm_conj_equiv (LinearIsometryEquiv.refl ℝ X) (sisoZeroEquiv X E).symm
        ((WithLp.fstL 2 ℝ X E).comp ((eSucc.comp (linSlice USeq 0 (k + 1))).comp eZero))
      simpa [eZeroInv] using hid
    rw [hnorm_eq, linSlice_sisoLinStep_zero e F _ _ η k, hL]
    have hcomp : (WithLp.fstL 2 ℝ X E).comp
        ((WithLp.inlL 2 ℝ X E).comp ((v.diagonalCLM _ hψ).comp e.toContinuousLinearMap) +
          (WithLp.inrL 2 ℝ X E).comp (etaProd η 1 (k + 1) • ContinuousLinearMap.id ℝ E)) =
        (v.diagonalCLM _ hψ).comp e.toContinuousLinearMap := by
      ext z
      change (v.diagonalCLM _ hψ) (e z) + (0 : X) = (v.diagonalCLM _ hψ) (e z)
      exact add_zero _
    rw [hcomp]
    have hsq := v.opNorm_sq_diagonalCLM_comp_weightedEquiv_eq hψ hpos hwMin hlow hwMax hup
    dsimp only at hsq
    have hsq' : ‖(v.diagonalCLM _ hψ).comp e.toContinuousLinearMap‖ ^ 2 =
        vnnSpectralAHatTerm ϖ βT βD lam μ η chiBar φ (k + 1) := hsq
    rw [← hsq', Real.sqrt_sq (norm_nonneg _)]

/-- **Proposition `p:LipVNN-proj2`** (SISO Lipschitz bound and two-sided bounds):
for $m \ge 2$ and bounded diagonal pre-filter $F = v.\mathrm{diagonalCLM}(\phi)$, the SISO
network $b_0 \mapsto x_m(F b_0, b_0)$ from $X_\varpi$ to $X$ is
$(\widehat{\theta}_m / 2^{m-1})$-Lipschitz and satisfies
$$\sqrt{\widehat{a}_{1,m}} \le \frac{\widehat{\theta}_m}{2^{m-1}} \le
\Bigl(\overline{a}_{m,m} \Bigl(\prod_{n=2}^{m-1} a_{n,n}\Bigr) \widehat{a}_{1,1}\Bigr)^{1/2}.$$
-/
theorem prop_lipVNN_proj2 [Nonempty ι] (v : HilbertBasis ι ℝ X) (T : X →L[ℝ] Y)
    (D : ℕ → X →L[ℝ] Z) (βT : ι → ℝ) (βD : ℕ → ι → ℝ)
    (hT : ∀ p, (T.adjoint.comp T) (v p) = βT p • v p)
    (hD : ∀ n p, ((D n).adjoint.comp (D n)) (v p) = βD n p • v p)
    {ϖ : ι → ℝ} (hpos : ∀ p, 0 < ϖ p) {wMin wMax : ℝ} (hwMin : 0 < wMin)
    (hlow : ∀ p, wMin ≤ ϖ p) (hwMax : 0 < wMax) (hup : ∀ p, ϖ p ≤ wMax)
    {g₀ : X → EReal} (hg₀ : VariationalAnalysis.InGamma0 g₀)
    {lam μ : ℕ → ℝ} (hlam : ∀ n, 0 < lam n) (hμ : ∀ n, 0 < μ n) (chiBar : ℝ) (hχ : 0 ≤ chiBar)
    (η : ℕ → ℝ) {φ : ι → ℝ} (hφ : BddAbove (Set.range fun p ↦ |φ p|))
    {m : ℕ} (hm : 2 ≤ m) :
    let e := v.weightedEquiv hpos hwMin hlow hwMax hup
    let F := v.diagonalCLM φ hφ
    let sisoOut : v.WeightedScale ϖ hpos → X := fun b₀ ↦
      unfoldedLeakageNet (rescaledStateOp T D lam μ chiBar) (rescaledBiasOp lam μ chiBar) η
        (rescaledProxOp g₀ lam μ chiBar) (e b₀) (F (e b₀)) m
    let θHat := vnnHatThetaTerm ϖ βT βD lam μ η chiBar φ m
    LipschitzWith (Real.toNNReal (θHat / (2 : ℝ) ^ (m - 1))) sisoOut ∧
      Real.sqrt (vnnSpectralAHatTerm ϖ βT βD lam μ η chiBar φ m) ≤
        θHat / (2 : ℝ) ^ (m - 1) ∧
      θHat / (2 : ℝ) ^ (m - 1) ≤
        (vnnSpectralABar ϖ βT βD lam μ η chiBar m m *
          (∏ n ∈ Finset.Icc 2 (m - 1), vnnSpectralA ϖ βT βD lam μ η chiBar n n) *
          vnnSpectralAHat ϖ βT βD lam μ η chiBar φ 1) ^ (1 / 2 : ℝ) := by
  intro e F sisoOut θHat
  let E := v.WeightedScale ϖ hpos
  let η₀ := fun k ↦ if k = m then (0 : ℝ) else η k
  let USeq := sisoLinStep e F (rescaledStateOp T D lam μ chiBar)
    (rescaledBiasOp lam μ chiBar) η₀
  let QSeq := sisoNonlinStep (E := E) (rescaledProxOp g₀ lam μ chiBar)
  have hQ : ∀ k < m, IsFirmlyNonexpansive (QSeq k) := fun k _ ↦
    isFirmlyNonexpansive_sisoNonlinStep
      (isFirmlyNonexpansive_rescaledProxOp hg₀ hlam hμ hχ (k + 1)) k
  have hnorms_η₀ := norm_linSlice_siso_eq v T D βT βD hT hD hpos hwMin hlow hwMax hup lam μ η₀
    chiBar hφ
  have hslice_pos_norm : ∀ {j n : ℕ}, 1 ≤ j → j + 1 ≤ n → n ≤ m →
      ‖linSlice USeq j n‖ =
        Real.sqrt (vnnSpectralA ϖ βT βD lam μ η₀ chiBar (j + 1) n) := by
    intro j n hj hjn _
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hjk : j' ≤ k := by omega
    let eSucc := (sisoSuccEquiv X E k).symm.toContinuousLinearEquiv.toContinuousLinearMap
    let eIn := (sisoSuccEquiv X E j').toContinuousLinearEquiv.toContinuousLinearMap
    have hnorm_eq : ‖linSlice USeq (j' + 1) (k + 1)‖ =
        ‖(eSucc.comp (linSlice USeq (j' + 1) (k + 1))).comp eIn‖ :=
      (opNorm_conj_equiv (sisoSuccEquiv X E k).symm (sisoSuccEquiv X E j')
        (linSlice USeq (j' + 1) (k + 1))).symm
    rw [hnorm_eq, linSlice_sisoLinStep_pos e F _ _ η₀ hjk, vnnBlockOp_def]
    have hbdd1 :
        BddAbove (Set.range fun p ↦ |eigBetaProd βT βD lam μ chiBar (j' + 2) (k + 1) p|) :=
      bddAbove_abs_of_eigenvector v (rangeProdW (rescaledStateOp T D lam μ chiBar) (j' + 2) (k + 1))
        _ (rangeProdW_rescaled_eig v T D βT βD hT hD lam μ chiBar (j' + 2) (k + 1))
    have hbdd2 : BddAbove (Set.range fun p ↦
        |eigTildeBeta βT βD lam μ η₀ chiBar (j' + 2) (k + 1) p|) :=
      bddAbove_abs_of_eigenvector v
        (leakageBiasOp (rescaledBiasOp lam μ chiBar) (rescaledStateOp T D lam μ chiBar) η₀
          (j' + 2) (k + 1)) _
        (leakageBiasOp_rescaled_eig v T D βT βD hT hD lam μ η₀ chiBar (j' + 2) (k + 1))
    have h1 := rangeProdW_rescaled_eq_diagonalCLM v T D βT βD hT hD lam μ chiBar (j' + 2) (k + 1)
      hbdd1
    have h2 := leakageBiasOp_rescaled_eq_diagonalCLM v T D βT βD hT hD lam μ η₀ chiBar (j' + 2)
      (k + 1) hbdd2
    rw [h1, h2]
    have hsq := v.opNorm_sq_blockOp_weighted_eq hbdd1 hbdd2 hpos hwMin hlow hwMax hup
      (etaProd η₀ (j' + 2) (k + 1))
    dsimp only at hsq
    have hnorm_sq : ‖ContinuousLinearMap.blockOp
        (v.diagonalCLM (eigBetaProd βT βD lam μ chiBar (j' + 2) (k + 1)) hbdd1)
        ((v.diagonalCLM (eigTildeBeta βT βD lam μ η₀ chiBar (j' + 2) (k + 1)) hbdd2).comp
          e.toContinuousLinearMap)
        0 (etaProd η₀ (j' + 2) (k + 1) • ContinuousLinearMap.id ℝ E)‖ ^ 2 =
        vnnSpectralA ϖ βT βD lam μ η₀ chiBar (j' + 2) (k + 1) := hsq
    rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]
  have hθ_below : ∀ n < m, cascadeTheta USeq n =
      vnnHatTheta ϖ βT βD lam μ η chiBar φ n := by
    intro n hnm
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero => simp [cascadeTheta_zero, vnnHatTheta_zero]
      | succ k =>
        rw [cascadeTheta_succ, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos k),
          cascadeTheta_zero, one_mul, vnnHatTheta_succ]
        congr 1
        · rw [hnorms_η₀.1 (k + 1) (Nat.succ_pos k), vnnSpectralAHat_def, vnnSpectralAHat_def]
          refine congrArg Real.sqrt (congrArg₂ (· + ·) ?_ ?_)
          · exact congrArg (fun f : ι → ℝ ↦ ⨆ p, f p) (funext fun p ↦ by
              rw [eigTildeBeta_zeroAtM_eq βT βD lam μ η chiBar m 1 (k + 1) (le_refl 1) hnm.le p])
          · rw [etaProd_zeroAtM_eq η m 1 (k + 1) hnm]
        · refine Finset.sum_bij (fun i _ ↦ i + 1) (fun i hi ↦ ?_) (fun i₁ _ i₂ _ h ↦ by omega)
            (fun j hj ↦ ⟨j - 1, ?_, by have := (Finset.mem_Icc.mp hj).1; omega⟩) (fun i hi ↦ ?_)
          · have := Finset.mem_Ico.mp hi
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          · have := Finset.mem_Icc.mp hj
            exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          · have hi_mem := Finset.mem_Ico.mp hi
            have hik : i < k + 1 := hi_mem.2
            rw [ih i hik (hik.trans hnm), hslice_pos_norm hi_mem.1 hi_mem.2 hnm.le,
              Nat.add_sub_cancel, vnnSpectralA_zeroAtM_eq_below ϖ βT βD lam μ η chiBar m
                (i + 1) (k + 1) (by omega) hnm]
  have hθ_m : cascadeTheta USeq m = θHat := by
    cases m with
    | zero => omega
    | succ k =>
      dsimp only [θHat]
      rw [cascadeTheta_succ, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos k),
        cascadeTheta_zero, one_mul, vnnHatThetaTerm_def]
      congr 1
      · have hzero : etaProd η₀ 1 (k + 1) = 0 := by
          rw [etaProd_eq_prod_Icc]
          exact Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨Nat.succ_pos k, le_refl _⟩) (by simp [η₀])
        let eSucc := (sisoSuccEquiv X E k).symm.toContinuousLinearEquiv.toContinuousLinearMap
        let eZero := (sisoZeroEquiv X E).toContinuousLinearEquiv.toContinuousLinearMap
        let eZeroInv := (sisoZeroEquiv X E).symm.toContinuousLinearEquiv.toContinuousLinearMap
        have hslice0 := linSlice_sisoLinStep_zero e F (rescaledStateOp T D lam μ chiBar)
          (rescaledBiasOp lam μ chiBar) η₀ k
        have hnorm_eq1 : ‖linSlice USeq 0 (k + 1)‖ =
            ‖(eSucc.comp (linSlice USeq 0 (k + 1))).comp eZero‖ :=
          (opNorm_conj_equiv (sisoSuccEquiv X E k).symm (sisoZeroEquiv X E)
            (linSlice USeq 0 (k + 1))).symm
        have hcomp_eq : ‖linSlice USeq 0 (k + 1)‖ =
            ‖(sisoProjFst X E k).comp (linSlice USeq 0 (k + 1))‖ := by
          rw [hnorm_eq1]
          have hnorm_eq2 : ‖(sisoProjFst X E k).comp (linSlice USeq 0 (k + 1))‖ =
              ‖(WithLp.fstL 2 ℝ X E).comp ((eSucc.comp (linSlice USeq 0 (k + 1))).comp eZero)‖ := by
            have hcomp' : (sisoProjFst X E k).comp (linSlice USeq 0 (k + 1)) =
                ((WithLp.fstL 2 ℝ X E).comp
                  ((eSucc.comp (linSlice USeq 0 (k + 1))).comp eZero)).comp eZeroInv := by
              ext z
              simp [sisoProjFst, eSucc, eZero, eZeroInv]
            rw [hcomp']
            simpa [eZeroInv] using opNorm_conj_equiv (LinearIsometryEquiv.refl ℝ X)
              (sisoZeroEquiv X E).symm _
          rw [hnorm_eq2, hslice0]
          set Mcol := (WithLp.inlL 2 ℝ X E).comp
            (((rangeProdW (rescaledStateOp T D lam μ chiBar) 1 (k + 1)).comp F +
              leakageBiasOp (rescaledBiasOp lam μ chiBar) (rescaledStateOp T D lam μ chiBar)
                η₀ 1 (k + 1)).comp e.toContinuousLinearMap) +
            (WithLp.inrL 2 ℝ X E).comp
              (etaProd η₀ 1 (k + 1) • ContinuousLinearMap.id ℝ E)
          refine le_antisymm
            (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun b₀ ↦ ?_)
            ((ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_of_le_one_left (norm_nonneg _) (WithLp.norm_fstL_le_one 2 ℝ _ _)))
          have hsnd : (Mcol b₀).snd = 0 := by
            simp [Mcol, WithLp.inlL_apply, hzero]
          have hnorm_b : ‖Mcol b₀‖ = ‖((WithLp.fstL 2 ℝ X E).comp Mcol) b₀‖ := by
            have hsq : ‖Mcol b₀‖ ^ 2 = ‖((WithLp.fstL 2 ℝ X E).comp Mcol) b₀‖ ^ 2 := by
              rw [WithLp.prod_norm_sq_eq_of_L2, hsnd, norm_zero, zero_pow two_ne_zero, add_zero]
              rfl
            exact le_antisymm
              (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq.le)
              (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq.symm.le)
          rw [hnorm_b]
          exact ContinuousLinearMap.le_opNorm _ b₀
        rw [hcomp_eq, hnorms_η₀.2 k, vnnSpectralAHatTerm_def, vnnSpectralAHatTerm_def]
        exact congrArg Real.sqrt (congrArg (fun f : ι → ℝ ↦ ⨆ p, f p) (funext fun p ↦ by
          rw [eigTildeBeta_zeroAtM_eq βT βD lam μ η chiBar (k + 1) 1 (k + 1) (le_refl 1)
            (le_refl (k + 1)) p]))
      · refine Finset.sum_bij (fun i _ ↦ i + 1) (fun i hi ↦ ?_) (fun i₁ _ i₂ _ h ↦ by omega)
          (fun j hj ↦ ⟨j - 1, ?_, by have := (Finset.mem_Icc.mp hj).1; omega⟩) (fun i hi ↦ ?_)
        · have := Finset.mem_Ico.mp hi
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · have := Finset.mem_Icc.mp hj
          exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        · have hi_mem := Finset.mem_Ico.mp hi
          rw [hθ_below i hi_mem.2, hslice_pos_norm hi_mem.1 hi_mem.2 (le_refl (k + 1)),
            Nat.add_sub_cancel, vnnSpectralA_zeroAtM_eq_top ϖ βT βD lam μ η chiBar
              (k + 1) (i + 1) (by omega) hi_mem.2 hpos]
  have hm1 : 1 ≤ m := by omega
  have hLip_raw := lipschitzWith_cascadedLayer USeq QSeq hm1 hQ
  rw [hθ_m] at hLip_raw
  have hLip : LipschitzWith (Real.toNNReal (θHat / (2 : ℝ) ^ (m - 1))) sisoOut := by
    refine LipschitzWith.of_dist_le_mul fun b₀ b'₀ ↦ ?_
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hnet : ∀ w : E,
        sisoOut w = ((sisoSuccEquiv X E k).symm
          (cascadedLayer USeq QSeq (k + 1) (sisoZeroEquiv X E w))).fst :=
      fun w ↦ by
        rw [cascadedLayer_siso_eq_unfoldedLeakageNet e F _ _ η₀ _ w k]
        exact (unfoldedLeakageNet_zeroAtM_eq _ _ η _ (k + 1) (e w) (F (e w)) (k + 1)
          (le_refl (k + 1))).symm
    rw [dist_eq_norm, dist_eq_norm, hnet b₀, hnet b'₀]
    have hfst := WithLp.norm_fst_le X
      ((sisoSuccEquiv X E k).symm (cascadedLayer USeq QSeq (k + 1) (sisoZeroEquiv X E b₀)) -
       (sisoSuccEquiv X E k).symm (cascadedLayer USeq QSeq (k + 1) (sisoZeroEquiv X E b'₀)))
    rw [← map_sub, (sisoSuccEquiv X E k).symm.norm_map] at hfst
    have hdist := hLip_raw.dist_le_mul (sisoZeroEquiv X E b₀) (sisoZeroEquiv X E b'₀)
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, (sisoZeroEquiv X E).norm_map] at hdist
    exact hfst.trans hdist
  have hlow_raw := norm_linSlice_le_cascadeTheta_div USeq hm1
  rw [hθ_m] at hlow_raw
  have hnorm_top : Real.sqrt (vnnSpectralAHatTerm ϖ βT βD lam μ η chiBar φ m) ≤
      ‖linSlice USeq 0 m‖ := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hcomp_le : ‖(sisoProjFst X E k).comp (linSlice USeq 0 (k + 1))‖ ≤
        ‖linSlice USeq 0 (k + 1)‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (norm_sisoProjFst_le_one k))
    rw [hnorms_η₀.2 k] at hcomp_le
    refine le_trans (le_of_eq ?_) hcomp_le
    rw [vnnSpectralAHatTerm_def, vnnSpectralAHatTerm_def]
    exact congrArg Real.sqrt (congrArg (fun f : ι → ℝ ↦ ⨆ p, f p) (funext fun p ↦ by
      rw [eigTildeBeta_zeroAtM_eq βT βD lam μ η chiBar (k + 1) 1 (k + 1) (le_refl 1)
        (le_refl (k + 1)) p]))
  have hupp_raw := cascadeTheta_div_le_prod_norm USeq hm1
  rw [hθ_m] at hupp_raw
  have hprod_eq : ∏ k ∈ Finset.range m, ‖USeq k‖ =
      (vnnSpectralABar ϖ βT βD lam μ η chiBar m m *
        (∏ n ∈ Finset.Icc 2 (m - 1), vnnSpectralA ϖ βT βD lam μ η chiBar n n) *
        vnnSpectralAHat ϖ βT βD lam μ η chiBar φ 1) ^ (1 / 2 : ℝ) := by
    have hm_split : m = (m - 1) + 1 := by omega
    have hsplit_range : ∏ k ∈ Finset.range m, ‖USeq k‖ =
        ‖USeq 0‖ * (∏ k ∈ Finset.Ico 1 (m - 1), ‖USeq k‖) * ‖USeq (m - 1)‖ := by
      conv_lhs => rw [hm_split, Finset.prod_range_succ]
      rw [← Nat.Ico_zero_eq_range]
      have h1_le : 1 ≤ m - 1 := by omega
      have hIco : Finset.Ico 0 (m - 1) = insert 0 (Finset.Ico 1 (m - 1)) := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      rw [hIco, Finset.prod_insert (by simp)]
    have hU0 : ‖USeq 0‖ = Real.sqrt (vnnSpectralAHat ϖ βT βD lam μ η chiBar φ 1) := by
      have h0 := hnorms_η₀.1 1 (le_refl 1)
      rw [linSlice_step USeq 0] at h0
      rw [h0, vnnSpectralAHat_def, vnnSpectralAHat_def]
      refine congrArg Real.sqrt (congrArg₂ (· + ·) ?_ ?_)
      · exact congrArg (fun f : ι → ℝ ↦ ⨆ p, f p) (funext fun p ↦ by
          rw [eigTildeBeta_zeroAtM_eq βT βD lam μ η chiBar m 1 1 (le_refl 1) hm1 p])
      · rw [etaProd_zeroAtM_eq η m 1 1 hm]
    have hUm : ‖USeq (m - 1)‖ = Real.sqrt (vnnSpectralABar ϖ βT βD lam μ η chiBar m m) := by
      have hm_eq : m - 1 + 1 = m := by omega
      have hslice_m :=
        hslice_pos_norm (j := m - 1) (n := m - 1 + 1) (by omega) (le_refl _) hm_eq.le
      rw [linSlice_step USeq (m - 1)] at hslice_m
      have htop := vnnSpectralA_zeroAtM_eq_top ϖ βT βD lam μ η chiBar m m hm1 (le_refl m) hpos
      have harg : vnnSpectralA ϖ βT βD lam μ η₀ chiBar (m - 1 + 1) (m - 1 + 1) =
          vnnSpectralA ϖ βT βD lam μ η₀ chiBar m m := by rw [hm_eq]
      exact hslice_m.trans (congrArg Real.sqrt (harg.trans htop))
    have hUmid : ∏ k ∈ Finset.Ico 1 (m - 1), ‖USeq k‖ =
        ∏ n ∈ Finset.Icc 2 (m - 1), Real.sqrt (vnnSpectralA ϖ βT βD lam μ η chiBar n n) := by
      refine Finset.prod_bij (fun k _ ↦ k + 1) (fun k hk ↦ ?_) (fun k₁ _ k₂ _ h ↦ by omega)
        (fun n hn ↦ ⟨n - 1, ?_, by have := (Finset.mem_Icc.mp hn).1; omega⟩) (fun k hk ↦ ?_)
      · have := Finset.mem_Ico.mp hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · have := Finset.mem_Icc.mp hn; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · have hk := Finset.mem_Ico.mp hk
        have hk_slice := hslice_pos_norm hk.1 (le_refl (k + 1)) (by omega : k + 1 ≤ m)
        rw [linSlice_step USeq k] at hk_slice
        rw [hk_slice, vnnSpectralA_zeroAtM_eq_below ϖ βT βD lam μ η chiBar m (k + 1) (k + 1)
          (by omega) (by omega)]
    rw [hsplit_range, hU0, hUm, hUmid]
    simp_rw [Real.sqrt_eq_rpow]
    rw [← real_finset_prod_rpow (Finset.Icc 2 (m - 1)) _
      (fun n _ ↦ vnnSpectralA_nonneg ϖ βT βD lam μ η chiBar n n hpos) (1 / 2 : ℝ)]
    have hnn1 : 0 ≤ vnnSpectralAHat ϖ βT βD lam μ η chiBar φ 1 :=
      vnnSpectralAHat_nonneg ϖ βT βD lam μ η chiBar φ 1 hpos
    have hnn2 : 0 ≤ ∏ n ∈ Finset.Icc 2 (m - 1), vnnSpectralA ϖ βT βD lam μ η chiBar n n :=
      Finset.prod_nonneg fun n _ ↦ vnnSpectralA_nonneg ϖ βT βD lam μ η chiBar n n hpos
    have hnn3 : 0 ≤ vnnSpectralABar ϖ βT βD lam μ η chiBar m m :=
      vnnSpectralABar_nonneg ϖ βT βD lam μ η chiBar m m hpos
    rw [← Real.mul_rpow hnn1 hnn2, ← Real.mul_rpow (mul_nonneg hnn1 hnn2) hnn3]
    congr 1
    ring
  exact ⟨hLip, hnorm_top.trans hlow_raw, hupp_raw.trans_eq hprod_eq⟩

/-- **Proposition `prop:influencephi`** (monotonicity in nonnegative pre-filter responses):
assuming $\lambda_n (\beta_{T,p} + \beta_{D_n,p}) \le 1$ for all $1 \le n \le m$ and $p \in \iota$,
$\lambda_n > 0, \chi_n \ge 0, \eta_n \ge 0$, for any bounded sequences $\phi, \phi' : \iota \to
\mathbb{R}$ with $0 \le \phi'_p \le \phi_p$, we have $\widehat{\theta}_m(\phi') \le
\widehat{\theta}_m(\phi)$. -/
theorem prop_influencephi (v : HilbertBasis ι ℝ X) (T : X →L[ℝ] Y) (D : ℕ → X →L[ℝ] Z)
    (βT : ι → ℝ) (βD : ℕ → ι → ℝ)
    (hT : ∀ p, (T.adjoint.comp T) (v p) = βT p • v p)
    (hD : ∀ n p, ((D n).adjoint.comp (D n)) (v p) = βD n p • v p)
    {ϖ : ι → ℝ} (hpos : ∀ p, 0 < ϖ p) {wMax : ℝ} (hwMax : 0 < wMax)
    (hup : ∀ p, ϖ p ≤ wMax)
    {lam μ η : ℕ → ℝ} (hlam : ∀ n, 0 < lam n) (hμ : ∀ n, 0 ≤ μ n) {chiBar : ℝ} (hχ : 0 ≤ chiBar)
    (hη : ∀ n, 0 ≤ η n) {m : ℕ}
    (hstep : ∀ n ∈ Finset.Icc 1 m, ∀ p, lam n * (βT p + βD n p) ≤ 1)
    {φ φ' : ι → ℝ} (hφ : BddAbove (Set.range fun p ↦ |φ p|))
    (hφ'_nonneg : ∀ p, 0 ≤ φ' p) (hφ_le : ∀ p, φ' p ≤ φ p) :
    vnnHatThetaTerm ϖ βT βD lam μ η chiBar φ' m ≤
      vnnHatThetaTerm ϖ βT βD lam μ η chiBar φ m := by
  have hβ_nonneg : ∀ n ∈ Finset.Icc 1 m, ∀ p, 0 ≤ eigBeta βT βD lam μ chiBar n p := by
    intro n hn p
    rw [eigBeta_def, rescaledChi_def]
    have hden : 0 < 1 + lam n * (μ n * chiBar) := by
      have hμn := hμ n
      have hln := hlam n
      positivity
    exact mul_nonneg (inv_nonneg.2 hden.le) (sub_nonneg.2 (hstep n hn p))
  have hβprod_nonneg : ∀ i n, 1 ≤ i → n ≤ m → ∀ p, 0 ≤ eigBetaProd βT βD lam μ chiBar i n p := by
    intro i n hi1 hnm p
    rw [eigBetaProd_def]
    exact Finset.prod_nonneg fun j hj ↦
      hβ_nonneg j (Finset.mem_Icc.mpr ⟨hi1.trans (Finset.mem_Icc.mp hj).1,
        (Finset.mem_Icc.mp hj).2.trans hnm⟩) p
  have hηprod_nonneg : ∀ i n, 0 ≤ etaProd η i n := by
    intro i n
    rw [etaProd_eq_prod_Icc]
    exact Finset.prod_nonneg fun j _ ↦ hη j
  have hβtilde_nonneg : ∀ n, n ≤ m → ∀ p, 0 ≤ eigTildeBeta βT βD lam μ η chiBar 1 n p := by
    intro n hnm p
    rw [eigTildeBeta_def]
    refine Finset.sum_nonneg fun j hj ↦ ?_
    have hj_mem := Finset.mem_Icc.mp hj
    have hbp := hβprod_nonneg (j + 1) n (by omega) hnm p
    have hlj : 0 ≤ lam j := (hlam j).le
    have hηj : 0 ≤ etaProd η 1 (j - 1) := hηprod_nonneg 1 (j - 1)
    have hden : 0 ≤ 1 + lam j * rescaledChi μ chiBar j := by
      rw [rescaledChi_def]
      have hμj := hμ j
      positivity
    positivity
  have hbdd_quad : ∀ n : ℕ, BddAbove (Set.range fun p ↦
      ϖ p * (eigBetaProd βT βD lam μ chiBar 1 n p * φ p +
        eigTildeBeta βT βD lam μ η chiBar 1 n p) ^ 2) := by
    intro n
    obtain ⟨C₁, hC₁⟩ := bddAbove_abs_of_eigenvector v _ _
      (rangeProdW_rescaled_eig v T D βT βD hT hD lam μ chiBar 1 n)
    obtain ⟨C₂, hC₂⟩ := bddAbove_abs_of_eigenvector v _ _
      (leakageBiasOp_rescaled_eig v T D βT βD hT hD lam μ η chiBar 1 n)
    obtain ⟨Cφ, hCφ⟩ := hφ
    refine ⟨wMax * (max C₁ 0 * max Cφ 0 + max C₂ 0) ^ 2, ?_⟩
    rintro _ ⟨p, rfl⟩
    have ha : |eigBetaProd βT βD lam μ chiBar 1 n p| ≤ max C₁ 0 :=
      (hC₁ ⟨p, rfl⟩).trans (le_max_left _ _)
    have hb : |eigTildeBeta βT βD lam μ η chiBar 1 n p| ≤ max C₂ 0 :=
      (hC₂ ⟨p, rfl⟩).trans (le_max_left _ _)
    have hfc : |φ p| ≤ max Cφ 0 := (hCφ ⟨p, rfl⟩).trans (le_max_left _ _)
    have habs : |eigBetaProd βT βD lam μ chiBar 1 n p * φ p +
        eigTildeBeta βT βD lam μ η chiBar 1 n p| ≤ max C₁ 0 * max Cφ 0 + max C₂ 0 := by
      calc |eigBetaProd βT βD lam μ chiBar 1 n p * φ p + eigTildeBeta βT βD lam μ η chiBar 1 n p|
          ≤ |eigBetaProd βT βD lam μ chiBar 1 n p * φ p| +
              |eigTildeBeta βT βD lam μ η chiBar 1 n p| := abs_add_le _ _
        _ = |eigBetaProd βT βD lam μ chiBar 1 n p| * |φ p| +
              |eigTildeBeta βT βD lam μ η chiBar 1 n p| := by rw [abs_mul]
        _ ≤ max C₁ 0 * max Cφ 0 + max C₂ 0 :=
            add_le_add (mul_le_mul ha hfc (abs_nonneg _) (le_max_right _ _)) hb
    have hsq : (eigBetaProd βT βD lam μ chiBar 1 n p * φ p +
          eigTildeBeta βT βD lam μ η chiBar 1 n p) ^ 2 ≤
        (max C₁ 0 * max Cφ 0 + max C₂ 0) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
    exact mul_le_mul (hup p) hsq (sq_nonneg _) hwMax.le
  have hpoint : ∀ n ≤ m, ∀ p,
      ϖ p * (eigBetaProd βT βD lam μ chiBar 1 n p * φ' p +
          eigTildeBeta βT βD lam μ η chiBar 1 n p) ^ 2 ≤
        ϖ p * (eigBetaProd βT βD lam μ chiBar 1 n p * φ p +
          eigTildeBeta βT βD lam μ η chiBar 1 n p) ^ 2 := by
    intro n hnm p
    have hbp := hβprod_nonneg 1 n (le_refl 1) hnm p
    have hbt := hβtilde_nonneg n hnm p
    have hφ'p := hφ'_nonneg p
    have hnonneg : 0 ≤ eigBetaProd βT βD lam μ chiBar 1 n p * φ' p +
        eigTildeBeta βT βD lam μ η chiBar 1 n p := add_nonneg (mul_nonneg hbp hφ'p) hbt
    have hle_lin : eigBetaProd βT βD lam μ chiBar 1 n p * φ' p +
          eigTildeBeta βT βD lam μ η chiBar 1 n p ≤
        eigBetaProd βT βD lam μ chiBar 1 n p * φ p +
          eigTildeBeta βT βD lam μ η chiBar 1 n p :=
      add_le_add (mul_le_mul_of_nonneg_left (hφ_le p) hbp) le_rfl
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnonneg hle_lin 2) (hpos p).le
  have hAhat_le : ∀ n ≤ m, vnnSpectralAHat ϖ βT βD lam μ η chiBar φ' n ≤
      vnnSpectralAHat ϖ βT βD lam μ η chiBar φ n := by
    intro n hnm
    rw [vnnSpectralAHat, vnnSpectralAHat]
    refine add_le_add ?_ le_rfl
    by_cases hne : Nonempty ι
    · exact ciSup_le fun p ↦ (hpoint n hnm p).trans (le_ciSup (hbdd_quad n) p)
    · have : IsEmpty ι := not_nonempty_iff.mp hne
      simp
  have hAhatTerm_le : vnnSpectralAHatTerm ϖ βT βD lam μ η chiBar φ' m ≤
      vnnSpectralAHatTerm ϖ βT βD lam μ η chiBar φ m := by
    rw [vnnSpectralAHatTerm, vnnSpectralAHatTerm]
    by_cases hne : Nonempty ι
    · exact ciSup_le fun p ↦ (hpoint m (le_refl m) p).trans (le_ciSup (hbdd_quad m) p)
    · have : IsEmpty ι := not_nonempty_iff.mp hne
      simp
  have hθ_le : ∀ n ≤ m, vnnHatTheta ϖ βT βD lam μ η chiBar φ' n ≤
      vnnHatTheta ϖ βT βD lam μ η chiBar φ n := by
    intro n hnm
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero => simp
      | succ k =>
        rw [vnnHatTheta_succ, vnnHatTheta_succ]
        refine add_le_add (Real.sqrt_le_sqrt (hAhat_le (k + 1) hnm)) (Finset.sum_le_sum ?_)
        intro i hi
        have hik : i - 1 < k + 1 := by have := (Finset.mem_Icc.mp hi).2; omega
        exact mul_le_mul_of_nonneg_right (ih (i - 1) hik (hik.le.trans hnm)) (Real.sqrt_nonneg _)
  rw [vnnHatThetaTerm, vnnHatThetaTerm]
  refine add_le_add (Real.sqrt_le_sqrt hAhatTerm_le) (Finset.sum_le_sum fun i hi ↦ ?_)
  have him : i - 1 ≤ m := by have := (Finset.mem_Icc.mp hi).2; omega
  exact mul_le_mul_of_nonneg_right (hθ_le (i - 1) him) (Real.sqrt_nonneg _)

/-- Specialization of **Proposition `prop:influencephi`** comparing zero initialization
($x_0 = 0$, $F = 0$) with data-coupled initialization ($x_0 = b_0$, $F = I$). -/
theorem vnnHatThetaTerm_zero_le_one (v : HilbertBasis ι ℝ X) (T : X →L[ℝ] Y) (D : ℕ → X →L[ℝ] Z)
    (βT : ι → ℝ) (βD : ℕ → ι → ℝ)
    (hT : ∀ p, (T.adjoint.comp T) (v p) = βT p • v p)
    (hD : ∀ n p, ((D n).adjoint.comp (D n)) (v p) = βD n p • v p)
    {ϖ : ι → ℝ} (hpos : ∀ p, 0 < ϖ p) {wMax : ℝ} (hwMax : 0 < wMax)
    (hup : ∀ p, ϖ p ≤ wMax)
    {lam μ η : ℕ → ℝ} (hlam : ∀ n, 0 < lam n) (hμ : ∀ n, 0 ≤ μ n) {chiBar : ℝ} (hχ : 0 ≤ chiBar)
    (hη : ∀ n, 0 ≤ η n) {m : ℕ}
    (hstep : ∀ n ∈ Finset.Icc 1 m, ∀ p, lam n * (βT p + βD n p) ≤ 1) :
    vnnHatThetaTerm ϖ βT βD lam μ η chiBar (fun _ ↦ (0 : ℝ)) m ≤
      vnnHatThetaTerm ϖ βT βD lam μ η chiBar (fun _ ↦ (1 : ℝ)) m :=
  prop_influencephi v T D βT βD hT hD hpos hwMax hup hlam hμ hχ hη hstep
    ⟨1, by rintro _ ⟨p, rfl⟩; norm_num⟩ (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)

end SISOTheorems

end SISO

end UnfoldedFB

end
