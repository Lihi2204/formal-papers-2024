module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paula Belzig, Li Gao, Graeme Smith, Peixue
   Wu, "Reverse-Type Data Processing Inequality", arXiv:2411.19890,
   https://arxiv.org/abs/2411.19890, DOI: https://doi.org/10.1007/s00220-025-05474-4. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19890.Channels
public import Papers.arxiv_2411_19890.MutualInfoIdentities

import PaperLib.InformationTheory.QuantumChannel.DataProcessing
import PaperLib.InformationTheory.QuantumEntropy.Bipartite
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Kronecker

/-!
# Complete Relative Coefficients and Informational Degradability (Section 7)

Formalizes the mathematical statements in Section 7 (`Final.tex:1706-1725`) following
Definition 7.1 (`remark:complete version`):
- **Mutual-information representation**: for every positive definite bipartite density matrix
  $\rho_{VA}$, $I(V; A) = D(\rho_{VA} \| \rho_V \otimes \rho_A)$.
- **Complete contraction bound for depolarizing channels** (`Final.tex:1714`):
  $\eta_{\mathcal{D}_p, \mathrm{id}}^{cb} \le 1 - p$ via joint convexity of relative entropy
  (`completeRelContractionCoeff_depolarizing_le`).
- **Informational degradability of flagged mixtures** (`Final.tex:1721-1725`):
  if $\mathcal{N}, \mathcal{M}$ are degradable with $\mathcal{D}_1 \circ \mathcal{N} =
  \mathcal{N}^c$, $\widecheck{\eta}_{\mathcal{N}, \mathcal{M}}^{cb} > 0$, and
  $\eta_{\mathcal{D}_1, \mathrm{id}}^{cb} < 1$, then for every
  $p \in \bigl[\frac{1}{1 + \widecheck{\eta}_{\mathcal{N},\mathcal{M}}^{cb}
  (1 - \eta_{\mathcal{D}_1,\mathrm{id}}^{cb})}, 1\bigr]$, the flagged mixture
  $\Psi_{p,\mathcal{N},\mathcal{M}}$ is informationally degradable
  (`isInfoDegradable_flaggedSum`, `isInfoDegradable_flaggedMixture`).
-/

public section

namespace Papers.arxiv_2411_19890

open scoped ENNReal Matrix Kronecker ComplexOrder Topology
open InformationTheory Filter

/-! ### Complete Relative Coefficients of Depolarizing Channels -/

section CompleteDepolarizing

private lemma isHermitian_partialTraceRight {v m : Type*} [Fintype m]
    {ρ : Matrix (v × m) (v × m) ℂ} (hρ : ρ.IsHermitian) : ρ.partialTraceRight.IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply, Matrix.partialTraceRight_apply, star_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h := congrFun (congrFun hρ.eq (a, j)) (b, j)
  simpa [Matrix.conjTranspose_apply] using h

private lemma isHermitian_partialTraceLeft {v m : Type*} [Fintype v]
    {ρ : Matrix (v × m) (v × m) ℂ} (hρ : ρ.IsHermitian) : ρ.partialTraceLeft.IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.partialTraceLeft_apply, star_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have h := congrFun (congrFun hρ.eq (a, i)) (a, j)
  simpa [Matrix.conjTranspose_apply] using h

private lemma posSemidef_add_posDef {n : Type*} [Finite n]
    {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosDef) : (A + B).PosDef := by
  let _ := Fintype.ofFinite n
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hA.isHermitian.add hB.isHermitian, fun x hx ↦ ?_⟩
  rw [Matrix.add_mulVec, dotProduct_add]
  exact add_pos_of_nonneg_of_pos (hA.dotProduct_mulVec_nonneg x) (hB.dotProduct_mulVec_pos hx)

private lemma partialTraceRight_posDef {v m : Type*} [Finite v] [Fintype m]
    [Nonempty m] {ρ : Matrix (v × m) (v × m) ℂ} (hρ : ρ.PosDef) : ρ.partialTraceRight.PosDef := by
  classical
  let _ := Fintype.ofFinite v
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_partialTraceRight hρ.isHermitian, fun x hx ↦ ?_⟩
  have hsum : star x ⬝ᵥ ρ.partialTraceRight *ᵥ x =
      ∑ j : m, star (fun p : v × m ↦ if p.2 = j then x p.1 else 0) ⬝ᵥ
        ρ *ᵥ (fun p : v × m ↦ if p.2 = j then x p.1 else 0) := by
    have hterm (j : m) :
        star (fun p : v × m ↦ if p.2 = j then x p.1 else 0) ⬝ᵥ
          ρ *ᵥ (fun p : v × m ↦ if p.2 = j then x p.1 else 0) =
        ∑ a : v, ∑ b : v, star (x a) * (ρ (a, j) (b, j) * x b) := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Pi.star_apply]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk]) (by simp)]
      simp only [↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk]) (by simp)]
      simp
    simp_rw [hterm]
    simp only [dotProduct, Matrix.mulVec, Matrix.partialTraceRight_apply, Pi.star_apply,
      Finset.mul_sum, Finset.sum_mul]
    conv_rhs =>
      rw [Finset.sum_comm]
      arg 2; ext a
      rw [Finset.sum_comm]
  rw [hsum]
  obtain ⟨j₀⟩ := ‹Nonempty m›
  have hterm_nn (j : m) : 0 ≤ star (fun p : v × m ↦ if p.2 = j then x p.1 else 0) ⬝ᵥ
      ρ *ᵥ (fun p : v × m ↦ if p.2 = j then x p.1 else 0) :=
    hρ.posSemidef.dotProduct_mulVec_nonneg _
  have hne : (fun p : v × m ↦ if p.2 = j₀ then x p.1 else 0) ≠ 0 := by
    intro h0
    apply hx; funext a
    have := congrFun h0 (a, j₀); simpa using this
  have hpos : 0 < star (fun p : v × m ↦ if p.2 = j₀ then x p.1 else 0) ⬝ᵥ
      ρ *ᵥ (fun p : v × m ↦ if p.2 = j₀ then x p.1 else 0) := hρ.dotProduct_mulVec_pos hne
  exact Finset.sum_pos' (fun j _ ↦ hterm_nn j) ⟨j₀, Finset.mem_univ j₀, hpos⟩

private lemma partialTraceLeft_posDef {v m : Type*} [Fintype v] [Finite m]
    [Nonempty v] {ρ : Matrix (v × m) (v × m) ℂ} (hρ : ρ.PosDef) : ρ.partialTraceLeft.PosDef := by
  classical
  let _ := Fintype.ofFinite m
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_partialTraceLeft hρ.isHermitian, fun y hy ↦ ?_⟩
  have hsum : star y ⬝ᵥ ρ.partialTraceLeft *ᵥ y =
      ∑ a : v, star (fun p : v × m ↦ if p.1 = a then y p.2 else 0) ⬝ᵥ
        ρ *ᵥ (fun p : v × m ↦ if p.1 = a then y p.2 else 0) := by
    have hterm (a : v) :
        star (fun p : v × m ↦ if p.1 = a then y p.2 else 0) ⬝ᵥ
          ρ *ᵥ (fun p : v × m ↦ if p.1 = a then y p.2 else 0) =
        ∑ i : m, ∑ j : m, star (y i) * (ρ (a, i) (a, j) * y j) := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Pi.star_apply]
      rw [Finset.sum_eq_single a (fun b _ hb ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hb]) (by simp)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [↓reduceIte, Finset.mul_sum]
      rw [Finset.sum_eq_single a (fun b _ hb ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hb]) (by simp)]
      refine Finset.sum_congr rfl fun j _ ↦ by simp
    simp_rw [hterm]
    simp only [dotProduct, Matrix.mulVec, Matrix.partialTraceLeft_apply, Pi.star_apply,
      Finset.mul_sum, Finset.sum_mul]
    conv_rhs =>
      rw [Finset.sum_comm]
      arg 2; ext i
      rw [Finset.sum_comm]
  rw [hsum]
  obtain ⟨a₀⟩ := ‹Nonempty v›
  have hterm_nn (a : v) : 0 ≤ star (fun p : v × m ↦ if p.1 = a then y p.2 else 0) ⬝ᵥ
      ρ *ᵥ (fun p : v × m ↦ if p.1 = a then y p.2 else 0) :=
    hρ.posSemidef.dotProduct_mulVec_nonneg _
  have hne : (fun p : v × m ↦ if p.1 = a₀ then y p.2 else 0) ≠ 0 := by
    intro h0
    apply hy; funext i
    have := congrFun h0 (a₀, i); simpa using this
  have hpos : 0 < star (fun p : v × m ↦ if p.1 = a₀ then y p.2 else 0) ⬝ᵥ
      ρ *ᵥ (fun p : v × m ↦ if p.1 = a₀ then y p.2 else 0) := hρ.dotProduct_mulVec_pos hne
  exact Finset.sum_pos' (fun a _ ↦ hterm_nn a) ⟨a₀, Finset.mem_univ a₀, hpos⟩

private lemma trace_mul_kronecker_one {v m : Type*} [Fintype v] [Fintype m] [DecidableEq m]
    (ρ : Matrix (v × m) (v × m) ℂ) (A : Matrix v v ℂ) :
    (ρ * (A ⊗ₖ (1 : Matrix m m ℂ))).trace = (ρ.partialTraceRight * A).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.partialTraceRight_apply, Finset.sum_mul]
  have hinner (a : v) (j : m) (b : v) :
      ∑ k : m, ρ (a, j) (b, k) * (A b a * if k = j then (1 : ℂ) else 0) =
        ρ (a, j) (b, j) * A b a := by
    rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk]) (by simp)]; simp
  simp_rw [hinner]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]

private lemma trace_mul_one_kronecker {v m : Type*} [Fintype v] [DecidableEq v] [Fintype m]
    (ρ : Matrix (v × m) (v × m) ℂ) (B : Matrix m m ℂ) :
    (ρ * ((1 : Matrix v v ℂ) ⊗ₖ B)).trace = (ρ.partialTraceLeft * B).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.partialTraceLeft_apply, Finset.sum_mul]
  have hinner (a : v) (i : m) :
      ∑ b : v, ∑ j : m, ρ (a, i) (b, j) * ((if b = a then (1 : ℂ) else 0) * B j i) =
        ∑ j : m, ρ (a, i) (a, j) * B j i := by
    rw [Finset.sum_eq_single a (fun b _ hb ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hb]) (by simp)]
    simp
  simp_rw [hinner]
  conv_lhs =>
    rw [Finset.sum_comm]
    arg 2; ext i
    rw [Finset.sum_comm]

private lemma relativeEntropy_eq_quantumMutualInfo_of_posDef {v m : Type*}
    [Fintype v] [DecidableEq v] [Fintype m] [DecidableEq m] [Nonempty v] [Nonempty m]
    {ρ : Matrix (v × m) (v × m) ℂ} (hρ : ρ.PosDef) :
    Matrix.relativeEntropy ρ (ρ.partialTraceRight ⊗ₖ ρ.partialTraceLeft) =
      ((ρ.quantumMutualInfo : ℝ) : EReal) := by
  have hA : ρ.partialTraceRight.PosDef := partialTraceRight_posDef hρ
  have hB : ρ.partialTraceLeft.PosDef := partialTraceLeft_posDef hρ
  have hAB : (ρ.partialTraceRight ⊗ₖ ρ.partialTraceLeft).PosDef := hA.kronecker hB
  have hker : LinearMap.ker (ρ.partialTraceRight ⊗ₖ ρ.partialTraceLeft).mulVecLin ≤
      LinearMap.ker ρ.mulVecLin := by
    rw [LinearMap.ker_eq_bot.mpr hAB.mulVec_injective]; exact bot_le
  rw [hρ.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub hker,
    Matrix.PosDef.cfc_log_kronecker hA hB, Matrix.mul_add, Matrix.trace_add, map_add,
    trace_mul_kronecker_one, trace_mul_one_kronecker]
  have hSA := hA.isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log
  have hSB := hB.isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log
  rw [Matrix.quantumMutualInfo_def]
  congr 1; linarith

private lemma tensorId_depolarizing_eq {v m : Type*} [Fintype v] [DecidableEq v]
    [Fintype m] [DecidableEq m] [Nonempty m] {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (ρ : Matrix (v × m) (v × m) ℂ) :
    (depolarizingChannel m p hp).tensorId v ρ =
      (1 - p) • ρ +
        p • (ρ.partialTraceRight ⊗ₖ ((Fintype.card m : ℝ)⁻¹ • (1 : Matrix m m ℂ))) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [QuantumChannel.tensorId_apply, depolarizingChannel_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.partialTraceRight_apply,
    Matrix.trace, Matrix.diag_apply, Matrix.of_apply, Complex.real_smul]
  push_cast
  ring

private lemma quantumMutualInfo_depolarizing_le_of_posDef {v m : Type*}
    [Fintype v] [DecidableEq v] [Fintype m] [DecidableEq m] [Nonempty v] [Nonempty m]
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {ρ : Matrix (v × m) (v × m) ℂ} (hρ_dm : ρ.IsDensityMatrix) (hρ_pd : ρ.PosDef) :
    ((depolarizingChannel m p hp).tensorId v ρ).quantumMutualInfo ≤
      (1 - p) * ρ.quantumMutualInfo := by
  set I_m : Matrix m m ℂ := (Fintype.card m : ℝ)⁻¹ • (1 : Matrix m m ℂ)
  have hIm_pd : I_m.PosDef := Matrix.PosDef.one.smul (by positivity)
  have hIm_dm : I_m.IsDensityMatrix := by
    refine Matrix.isDensityMatrix_iff.mpr ⟨hIm_pd.posSemidef, ?_⟩
    simp only [I_m, Matrix.trace_smul, Matrix.trace_one, Complex.real_smul]
    have hcard : (Fintype.card m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    push_cast; exact inv_mul_cancel₀ hcard
  have hA_dm : ρ.partialTraceRight.IsDensityMatrix := hρ_dm.partialTraceRight
  have hB_dm : ρ.partialTraceLeft.IsDensityMatrix := hρ_dm.partialTraceLeft
  have hA_pd : ρ.partialTraceRight.PosDef := partialTraceRight_posDef hρ_pd
  have hProd_dm : (ρ.partialTraceRight ⊗ₖ ρ.partialTraceLeft).IsDensityMatrix :=
    hA_dm.kroneckerProd hB_dm
  have hMix_dm : (ρ.partialTraceRight ⊗ₖ I_m).IsDensityMatrix := hA_dm.kroneckerProd hIm_dm
  have hMix_pd : (ρ.partialTraceRight ⊗ₖ I_m).PosDef := hA_pd.kronecker hIm_pd
  set σ : Matrix (v × m) (v × m) ℂ := (depolarizingChannel m p hp).tensorId v ρ
  have hσ_eq : σ = (1 - p) • ρ + p • (ρ.partialTraceRight ⊗ₖ I_m) :=
    tensorId_depolarizing_eq hp ρ
  have hσ_pd : σ.PosDef := by
    rw [hσ_eq]
    rcases hp.1.eq_or_lt with rfl | hp_pos
    · simpa using hρ_pd
    · rcases hp.2.eq_or_lt with rfl | hp_lt1
      · simpa using hMix_pd
      · exact (hρ_pd.smul (sub_pos.mpr hp_lt1)).add (hMix_pd.smul hp_pos)
  have hσ_ptR : σ.partialTraceRight = ρ.partialTraceRight := by
    ext a b
    rw [Matrix.partialTraceRight_apply, Matrix.partialTraceRight_apply]
    simp only [σ, QuantumChannel.tensorId_apply]
    have htr := (depolarizingChannel m p hp).map_trace
      (Matrix.of fun i j ↦ ρ (a, i) (b, j))
    simpa [Matrix.trace, Matrix.diag_apply] using htr
  have hσ_ptL : σ.partialTraceLeft = (1 - p) • ρ.partialTraceLeft + p • I_m := by
    ext i j
    rw [hσ_eq]
    simp only [Matrix.partialTraceLeft_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.kroneckerMap_apply, Finset.sum_add_distrib, Complex.real_smul]
    have htrA : ∑ a : v, ρ.partialTraceRight a a = 1 := by
      simpa [Matrix.trace, Matrix.diag_apply] using hA_dm.trace
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, htrA, one_mul]
  have hσ_prod : σ.partialTraceRight ⊗ₖ σ.partialTraceLeft =
      (1 - p) • (ρ.partialTraceRight ⊗ₖ ρ.partialTraceLeft) +
        p • (ρ.partialTraceRight ⊗ₖ I_m) := by
    rw [hσ_ptR, hσ_ptL, Matrix.kronecker_add, Matrix.kronecker_smul, Matrix.kronecker_smul]
  have hconv := Matrix.IsDensityMatrix.relativeEntropy_convexComb_le hρ_dm hMix_dm hProd_dm
    hMix_dm hp
  rw [← hσ_eq, ← hσ_prod, relativeEntropy_eq_quantumMutualInfo_of_posDef hσ_pd,
    relativeEntropy_eq_quantumMutualInfo_of_posDef hρ_pd, Matrix.relativeEntropy_self,
    mul_zero, add_zero] at hconv
  have h1p_nn : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
  rw [EReal.coe_ennreal_ofReal, max_eq_left h1p_nn, ← EReal.coe_mul, EReal.coe_le_coe_iff] at hconv
  exact hconv

private lemma continuousOn_vonNeumannEntropy {n : Type*} [Fintype n] [DecidableEq n] :
    ContinuousOn (fun A : Matrix n n ℂ ↦ A.vonNeumannEntropy) {A | A.IsHermitian} := by
  have h1 : ContinuousOn (cfc Real.negMulLog : Matrix n n ℂ → Matrix n n ℂ) {A | A.IsHermitian} :=
    TauCeti.continuousOn_matrix_cfc Real.continuous_negMulLog
  have htr : Continuous (fun M : Matrix n n ℂ ↦ M.trace) :=
    LinearMap.continuous_of_finiteDimensional (Matrix.traceLinearMap n ℂ ℂ)
  have h2 : Continuous (fun M : Matrix n n ℂ ↦ RCLike.re M.trace) :=
    Complex.continuous_re.comp htr
  have h3 : ContinuousOn (fun A : Matrix n n ℂ ↦ RCLike.re (cfc Real.negMulLog A).trace)
      {A | A.IsHermitian} := h2.comp_continuousOn h1
  exact h3.congr fun A _ ↦ Matrix.vonNeumannEntropy_def A

private lemma continuousOn_quantumMutualInfo {v m : Type*} [Fintype v] [DecidableEq v]
    [Fintype m] [DecidableEq m] :
    ContinuousOn (fun A : Matrix (v × m) (v × m) ℂ ↦ A.quantumMutualInfo) {A | A.IsHermitian} := by
  let ptR : Matrix (v × m) (v × m) ℂ →ₗ[ℂ] Matrix v v ℂ :=
    { toFun := Matrix.partialTraceRight
      map_add' := fun A B ↦ by
        ext a b; simp [Matrix.partialTraceRight_apply, Finset.sum_add_distrib]
      map_smul' := fun c A ↦ by
        ext a b; simp [Matrix.partialTraceRight_apply, Finset.mul_sum] }
  let ptL : Matrix (v × m) (v × m) ℂ →ₗ[ℂ] Matrix m m ℂ :=
    { toFun := Matrix.partialTraceLeft
      map_add' := fun A B ↦ by
        ext i j; simp [Matrix.partialTraceLeft_apply, Finset.sum_add_distrib]
      map_smul' := fun c A ↦ by
        ext i j; simp [Matrix.partialTraceLeft_apply, Finset.mul_sum] }
  have hptR_cont : Continuous (fun A : Matrix (v × m) (v × m) ℂ ↦ A.partialTraceRight) :=
    LinearMap.continuous_of_finiteDimensional ptR
  have hptL_cont : Continuous (fun A : Matrix (v × m) (v × m) ℂ ↦ A.partialTraceLeft) :=
    LinearMap.continuous_of_finiteDimensional ptL
  have hA : ContinuousOn (fun A : Matrix (v × m) (v × m) ℂ ↦ A.partialTraceRight.vonNeumannEntropy)
      {A | A.IsHermitian} :=
    continuousOn_vonNeumannEntropy.comp hptR_cont.continuousOn
      fun _ hA ↦ isHermitian_partialTraceRight hA
  have hB : ContinuousOn (fun A : Matrix (v × m) (v × m) ℂ ↦ A.partialTraceLeft.vonNeumannEntropy)
      {A | A.IsHermitian} :=
    continuousOn_vonNeumannEntropy.comp hptL_cont.continuousOn
      fun _ hA ↦ isHermitian_partialTraceLeft hA
  have hcomb : ContinuousOn (fun A : Matrix (v × m) (v × m) ℂ ↦
      A.partialTraceRight.vonNeumannEntropy + A.partialTraceLeft.vonNeumannEntropy -
        A.vonNeumannEntropy) {A | A.IsHermitian} :=
    (hA.add hB).sub continuousOn_vonNeumannEntropy
  exact hcomb.congr fun A _ ↦ Matrix.quantumMutualInfo_def A

/-- Mutual-information contraction for the depolarizing channel coupled with any quantum
reference system $V$ (`Final.tex:1714`). -/
theorem quantumMutualInfo_depolarizing_tensorId_le {v m : Type*}
    [Fintype v] [DecidableEq v] [Fintype m] [DecidableEq m] [Nonempty m]
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {ρ : Matrix (v × m) (v × m) ℂ} (hρ : ρ.IsDensityMatrix) :
    ((depolarizingChannel m p hp).tensorId v ρ).quantumMutualInfo ≤
      (1 - p) * ρ.quantumMutualInfo := by
  have hv_ne : Nonempty v := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 : ρ.trace = 0 := by simp [Matrix.trace]
    exact one_ne_zero (hρ.trace.symm.trans h0)
  let I_vm : Matrix (v × m) (v × m) ℂ :=
    (Fintype.card (v × m) : ℝ)⁻¹ • (1 : Matrix (v × m) (v × m) ℂ)
  have hI_pd : I_vm.PosDef := Matrix.PosDef.one.smul (by positivity)
  have hI_dm : I_vm.IsDensityMatrix := by
    refine Matrix.isDensityMatrix_iff.mpr ⟨hI_pd.posSemidef, ?_⟩
    simp only [I_vm, Matrix.trace_smul, Matrix.trace_one, Complex.real_smul]
    have hcard : (Fintype.card (v × m) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    push_cast; exact inv_mul_cancel₀ hcard
  let eps : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
  let ρ_seq : ℕ → Matrix (v × m) (v × m) ℂ := fun k ↦ (1 - eps k) • ρ + eps k • I_vm
  have heps_pos (k : ℕ) : 0 < eps k := by dsimp [eps]; positivity
  have heps_lt1 (k : ℕ) : eps k < 1 := by
    dsimp [eps]; rw [div_lt_one (by positivity)]; linarith
  have heps_mem (k : ℕ) : eps k ∈ Set.Icc (0 : ℝ) 1 := ⟨(heps_pos k).le, (heps_lt1 k).le⟩
  have hρ_seq_dm (k : ℕ) : (ρ_seq k).IsDensityMatrix := hρ.convexComb hI_dm (heps_mem k)
  have hρ_seq_pd (k : ℕ) : (ρ_seq k).PosDef :=
    posSemidef_add_posDef (hρ.posSemidef.smul (sub_nonneg.mpr (heps_lt1 k).le))
      (hI_pd.smul (heps_pos k))
  have hle_seq (k : ℕ) :
      ((depolarizingChannel m p hp).tensorId v (ρ_seq k)).quantumMutualInfo ≤
        (1 - p) * (ρ_seq k).quantumMutualInfo :=
    quantumMutualInfo_depolarizing_le_of_posDef hp (hρ_seq_dm k) (hρ_seq_pd k)
  have heps_tend : Tendsto eps atTop (𝓝 (0 : ℝ)) := by
    have hadd : Tendsto (fun k : ℕ ↦ (k : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp hadd
    simpa [eps, one_div] using hinv
  have hρ_tend : Tendsto ρ_seq atTop (𝓝 ρ) := by
    have h1 : Tendsto (fun k ↦ (1 - eps k) • ρ) atTop (𝓝 ((1 - (0 : ℝ)) • ρ)) :=
      (tendsto_const_nhds.sub heps_tend).smul tendsto_const_nhds
    have h2 : Tendsto (fun k ↦ eps k • I_vm) atTop (𝓝 ((0 : ℝ) • I_vm)) :=
      heps_tend.smul tendsto_const_nhds
    simpa [ρ_seq] using h1.add h2
  have hDp_cont : Continuous (fun A : Matrix (v × m) (v × m) ℂ ↦
      (depolarizingChannel m p hp).tensorId v A) := by
    have hlin := LinearMap.continuous_of_finiteDimensional
      ((depolarizingChannel m p hp).tensorId v).toLinearMap
    exact hlin.congr fun A ↦ by simp [QuantumChannel.toLinearMap_apply]
  have hDp_tend : Tendsto (fun k ↦ (depolarizingChannel m p hp).tensorId v (ρ_seq k))
      atTop (𝓝 ((depolarizingChannel m p hp).tensorId v ρ)) :=
    hDp_cont.continuousAt.tendsto.comp hρ_tend
  have hMI_rhs : Tendsto (fun k ↦ (1 - p) * (ρ_seq k).quantumMutualInfo) atTop
      (𝓝 ((1 - p) * ρ.quantumMutualInfo)) := by
    have hcont := continuousOn_quantumMutualInfo ρ hρ.isHermitian
    have hmem : ∀ᶠ k in atTop, ρ_seq k ∈ {A : Matrix (v × m) (v × m) ℂ | A.IsHermitian} :=
      Eventually.of_forall fun k ↦ (hρ_seq_dm k).isHermitian
    exact tendsto_const_nhds.mul
      (hcont.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hρ_tend hmem))
  have hMI_lhs : Tendsto
      (fun k ↦ ((depolarizingChannel m p hp).tensorId v (ρ_seq k)).quantumMutualInfo) atTop
      (𝓝 (((depolarizingChannel m p hp).tensorId v ρ).quantumMutualInfo)) := by
    have hcont := continuousOn_quantumMutualInfo _
      (((depolarizingChannel m p hp).tensorId v).map_isDensityMatrix hρ).isHermitian
    have hmem : ∀ᶠ k in atTop, (depolarizingChannel m p hp).tensorId v (ρ_seq k) ∈
        {A : Matrix (v × m) (v × m) ℂ | A.IsHermitian} :=
      Eventually.of_forall fun k ↦
        (((depolarizingChannel m p hp).tensorId v).map_isDensityMatrix (hρ_seq_dm k)).isHermitian
    exact hcont.tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hDp_tend hmem)
  exact le_of_tendsto_of_tendsto hMI_lhs hMI_rhs (Eventually.of_forall hle_seq)

/-- **Section 7 complete contraction bound for depolarizing channels** (`Final.tex:1714`):
$\eta_{\mathcal{D}_p, \mathrm{id}}^{cb} \le 1 - p$ for every $p \in [0, 1]$, hence
$\eta_{\mathcal{D}_p, \mathrm{id}}^{cb} < 1$ whenever $p \in (0, 1]$. -/
theorem completeRelContractionCoeff_depolarizing_le {m : Type*} [Fintype m] [DecidableEq m]
    [Nonempty m] {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    completeRelContractionCoeff (depolarizingChannel m p hp) (QuantumChannel.id m) ≤
      ENNReal.ofReal (1 - p) := by
  rw [completeRelContractionCoeff_def]
  refine sSup_le fun r hr ↦ ?_
  rw [completeRelRatioSet_def] at hr
  rcases hr with ⟨v, _, _, ρ, hρ, hne, rfl⟩
  have hid : (QuantumChannel.id m).tensorId v ρ = ρ := by
    ext ⟨a, i⟩ ⟨b, j⟩; simp [QuantumChannel.tensorId_apply]
  rw [hid] at hne ⊢
  have hle := quantumMutualInfo_depolarizing_tensorId_le hp hρ
  have hI_nn : 0 ≤ ρ.quantumMutualInfo := hρ.quantumMutualInfo_nonneg
  have hD_nn : 0 ≤ ((depolarizingChannel m p hp).tensorId v ρ).quantumMutualInfo :=
    (((depolarizingChannel m p hp).tensorId v).map_isDensityMatrix hρ).quantumMutualInfo_nonneg
  have hI_pos : 0 < ρ.quantumMutualInfo := by
    rcases hI_nn.eq_or_lt with h0 | hpos
    · exfalso
      have hD0 : ((depolarizingChannel m p hp).tensorId v ρ).quantumMutualInfo = 0 := by
        nlinarith [hp.2]
      exact hne.elim (fun h ↦ h h0.symm) (fun h ↦ h hD0)
    · exact hpos
  have hI_ofReal_pos : 0 < ENNReal.ofReal ρ.quantumMutualInfo := ENNReal.ofReal_pos.mpr hI_pos
  rw [ENNReal.div_le_iff_le_mul (Or.inl hI_ofReal_pos.ne') (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_mul (sub_nonneg.mpr hp.2)]
  exact ENNReal.ofReal_le_ofReal hle

end CompleteDepolarizing

/-! ### Informational Degradability of Flagged Mixtures (Section 7) -/

section CompleteInfoDegradable

private lemma quantumMutualInfo_le_of_completeRelExpansion {v m n₁ n₂ : Type}
    [Fintype v] [DecidableEq v] [Fintype m] [DecidableEq m]
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (N : QuantumChannel m n₁) (M : QuantumChannel m n₂)
    {c : ℝ} (hc : 0 ≤ c) (hη : ENNReal.ofReal c ≤ completeRelExpansionCoeff N M)
    {ρ : Matrix (v × m) (v × m) ℂ} (hρ : ρ.IsDensityMatrix) :
    c * (M.tensorId v ρ).quantumMutualInfo ≤ (N.tensorId v ρ).quantumMutualInfo := by
  have hN_nn : 0 ≤ (N.tensorId v ρ).quantumMutualInfo :=
    ((N.tensorId v).map_isDensityMatrix hρ).quantumMutualInfo_nonneg
  have hM_nn : 0 ≤ (M.tensorId v ρ).quantumMutualInfo :=
    ((M.tensorId v).map_isDensityMatrix hρ).quantumMutualInfo_nonneg
  rcases hM_nn.eq_or_lt with hM0 | hM_pos
  · rw [← hM0, mul_zero]; exact hN_nn
  · have hmem : ENNReal.ofReal (N.tensorId v ρ).quantumMutualInfo /
        ENNReal.ofReal (M.tensorId v ρ).quantumMutualInfo ∈ completeRelRatioSet N M := by
      rw [completeRelRatioSet_def]
      exact ⟨v, inferInstance, inferInstance, ρ, hρ, Or.inl hM_pos.ne', rfl⟩
    have hle : ENNReal.ofReal c ≤ ENNReal.ofReal (N.tensorId v ρ).quantumMutualInfo /
        ENNReal.ofReal (M.tensorId v ρ).quantumMutualInfo :=
      hη.trans (completeRelExpansionCoeff_def N M ▸ sInf_le hmem)
    rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hM_pos).ne')
      (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul hc,
      ENNReal.ofReal_le_ofReal_iff hN_nn] at hle
    exact hle

private lemma quantumMutualInfo_le_of_completeRelContraction {v m n : Type}
    [Fintype v] [DecidableEq v] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (D : QuantumChannel m n) {d : ℝ} (hd : 0 ≤ d)
    (hη : completeRelContractionCoeff D (QuantumChannel.id m) ≤ ENNReal.ofReal d)
    {ρ : Matrix (v × m) (v × m) ℂ} (hρ : ρ.IsDensityMatrix) :
    (D.tensorId v ρ).quantumMutualInfo ≤ d * ρ.quantumMutualInfo := by
  have hD_nn : 0 ≤ (D.tensorId v ρ).quantumMutualInfo :=
    ((D.tensorId v).map_isDensityMatrix hρ).quantumMutualInfo_nonneg
  have hI_nn : 0 ≤ ρ.quantumMutualInfo := hρ.quantumMutualInfo_nonneg
  have hid : (QuantumChannel.id m).tensorId v ρ = ρ := by
    ext ⟨a, i⟩ ⟨b, j⟩; simp [QuantumChannel.tensorId_apply]
  rcases hD_nn.eq_or_lt with hD0 | hD_pos
  · rw [← hD0]; exact mul_nonneg hd hI_nn
  · have hmem : ENNReal.ofReal (D.tensorId v ρ).quantumMutualInfo /
        ENNReal.ofReal ((QuantumChannel.id m).tensorId v ρ).quantumMutualInfo ∈
        completeRelRatioSet D (QuantumChannel.id m) := by
      rw [completeRelRatioSet_def]
      exact ⟨v, inferInstance, inferInstance, ρ, hρ, Or.inr hD_pos.ne', rfl⟩
    have hle : ENNReal.ofReal (D.tensorId v ρ).quantumMutualInfo /
        ENNReal.ofReal ρ.quantumMutualInfo ≤ ENNReal.ofReal d := by
      have h1 :=
        (completeRelContractionCoeff_def D (QuantumChannel.id m) ▸ le_sSup hmem).trans hη
      rwa [hid] at h1
    rcases hI_nn.eq_or_lt with hI0 | hI_pos
    · exfalso
      rw [← hI0, ENNReal.ofReal_zero, ENNReal.div_zero (ENNReal.ofReal_pos.mpr hD_pos).ne'] at hle
      exact absurd (top_le_iff.mp hle) ENNReal.ofReal_ne_top
    · rw [ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hI_pos).ne')
        (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul hd,
        ENNReal.ofReal_le_ofReal_iff (mul_nonneg hd hI_pos.le)] at hle
      exact hle

private lemma flagged_quantum_mutualInfo_le {m n₁ n₂ e₁ e₂ v : Type}
    [Fintype m] [DecidableEq m] [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] [Fintype e₁] [DecidableEq e₁]
    [Fintype e₂] [DecidableEq e₂] [Fintype v] [DecidableEq v]
    (N : QuantumChannel m n₁) (M : QuantumChannel m n₂)
    (Nc : QuantumChannel m e₁) (Mc : QuantumChannel m e₂)
    {D₁ : QuantumChannel n₁ e₁} (hD₁ : D₁.comp N = Nc)
    (hη_pos : 0 < completeRelExpansionCoeff N M)
    (hD₁_lt : completeRelContractionCoeff D₁ (QuantumChannel.id n₁) < 1)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hp_lb : (1 : ℝ≥0∞) / (1 + completeRelExpansionCoeff N M *
        (1 - completeRelContractionCoeff D₁ (QuantumChannel.id n₁))) ≤ ENNReal.ofReal p)
    {ρ : Matrix (v × m) (v × m) ℂ} (hρ : ρ.IsDensityMatrix) :
    p * (Nc.tensorId v ρ).quantumMutualInfo + (1 - p) * (M.tensorId v ρ).quantumMutualInfo ≤
      p * (N.tensorId v ρ).quantumMutualInfo + (1 - p) * (Mc.tensorId v ρ).quantumMutualInfo := by
  set IB₁ := (N.tensorId v ρ).quantumMutualInfo
  set IE₁ := (Nc.tensorId v ρ).quantumMutualInfo
  set IB₂ := (M.tensorId v ρ).quantumMutualInfo
  set IE₂ := (Mc.tensorId v ρ).quantumMutualInfo
  have hIB₁_nn : 0 ≤ IB₁ := ((N.tensorId v).map_isDensityMatrix hρ).quantumMutualInfo_nonneg
  have hIB₂_nn : 0 ≤ IB₂ := ((M.tensorId v).map_isDensityMatrix hρ).quantumMutualInfo_nonneg
  have hIE₂_nn : 0 ≤ IE₂ := ((Mc.tensorId v).map_isDensityMatrix hρ).quantumMutualInfo_nonneg
  have hη_D₁_ntop : completeRelContractionCoeff D₁ (QuantumChannel.id n₁) ≠ ⊤ :=
    ne_top_of_lt (hD₁_lt.trans ENNReal.one_lt_top)
  set d : ℝ := (completeRelContractionCoeff D₁ (QuantumChannel.id n₁)).toReal
  have hd_nn : 0 ≤ d := ENNReal.toReal_nonneg
  have hd_lt1 : d < 1 := by
    have := ENNReal.toReal_strict_mono ENNReal.one_ne_top hD₁_lt; simpa [d] using this
  have hd_eq : ENNReal.ofReal d = completeRelContractionCoeff D₁ (QuantumChannel.id n₁) :=
    ENNReal.ofReal_toReal hη_D₁_ntop
  have hIE₁_le : IE₁ ≤ d * IB₁ := by
    have hcomp_eq : Nc.tensorId v ρ = D₁.tensorId v (N.tensorId v ρ) := by
      ext ⟨a, i⟩ ⟨b, j⟩
      rw [← hD₁, QuantumChannel.tensorId_apply, QuantumChannel.tensorId_apply]
      simp only [Matrix.of_apply, QuantumChannel.comp_apply]
      have harg : (Matrix.of fun r s ↦ (N.tensorId v ρ) (a, r) (b, s)) =
          N (Matrix.of fun r s ↦ ρ (a, r) (b, s)) := by
        ext r s; simp [QuantumChannel.tensorId_apply]
      rw [harg]
    have h := quantumMutualInfo_le_of_completeRelContraction D₁ hd_nn (le_of_eq hd_eq.symm)
      ((N.tensorId v).map_isDensityMatrix hρ)
    change (Nc.tensorId v ρ).quantumMutualInfo ≤ d * (N.tensorId v ρ).quantumMutualInfo
    rwa [hcomp_eq]
  by_cases hη_top : completeRelExpansionCoeff N M = ⊤
  · have hIB₂_zero : IB₂ = 0 := by
      by_contra hne
      have hpos : 0 < IB₂ := lt_of_le_of_ne hIB₂_nn (Ne.symm hne)
      have hbig := quantumMutualInfo_le_of_completeRelExpansion N M
        (by positivity : 0 ≤ (IB₁ + 1) / IB₂) (by rw [hη_top]; exact le_top) hρ
      have heq : (IB₁ + 1) / IB₂ * IB₂ = IB₁ + 1 := div_mul_cancel₀ _ hpos.ne'
      change (IB₁ + 1) / IB₂ * IB₂ ≤ IB₁ at hbig; linarith
    have hIE₁_le_IB₁ : IE₁ ≤ IB₁ := hIE₁_le.trans (by nlinarith [hd_lt1, hIB₁_nn])
    rw [hIB₂_zero]; nlinarith [hp.1, hp.2, hIE₁_le_IB₁, hIE₂_nn]
  · set c : ℝ := (completeRelExpansionCoeff N M).toReal
    have hc_pos : 0 < c := ENNReal.toReal_pos hη_pos.ne' hη_top
    have hc_eq : ENNReal.ofReal c = completeRelExpansionCoeff N M := ENNReal.ofReal_toReal hη_top
    have hIB₁_ge : c * IB₂ ≤ IB₁ :=
      quantumMutualInfo_le_of_completeRelExpansion N M hc_pos.le (le_of_eq hc_eq) hρ
    have hden_pos : 0 < 1 + c * (1 - d) := by nlinarith
    have hlb_eq : (1 : ℝ≥0∞) / (1 + completeRelExpansionCoeff N M *
          (1 - completeRelContractionCoeff D₁ (QuantumChannel.id n₁))) =
        ENNReal.ofReal (1 / (1 + c * (1 - d))) := by
      rw [← hc_eq, ← hd_eq, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hd_nn,
        ← ENNReal.ofReal_mul hc_pos.le, ← ENNReal.ofReal_add zero_le_one (by nlinarith),
        ENNReal.ofReal_div_of_pos hden_pos]
    rw [hlb_eq, ENNReal.ofReal_le_ofReal_iff hp.1] at hp_lb
    have hmul : 1 ≤ p * (1 + c * (1 - d)) := by
      have := (div_le_iff₀ hden_pos).mp hp_lb; linarith
    have hp_ineq : 1 - p ≤ p * c * (1 - d) := by linarith
    have h1 : (1 - p) * IB₂ ≤ p * (1 - d) * (c * IB₂) := by
      have := mul_le_mul_of_nonneg_right hp_ineq hIB₂_nn; linarith
    have h2 : p * (1 - d) * (c * IB₂) ≤ p * (1 - d) * IB₁ :=
      mul_le_mul_of_nonneg_left hIB₁_ge (mul_nonneg hp.1 (sub_pos.mpr hd_lt1).le)
    nlinarith [hp.1, hp.2, hIE₁_le, hIE₂_nn]

/-- **Section 7 informational degradability of flagged sums** (`Final.tex:1721-1725`):
direct-sum version on $\mathcal{H}_{B_1} \oplus \mathcal{H}_{E_2}$. -/
theorem isInfoDegradable_flaggedSum {m n₁ n₂ e₁ e₂ : Type}
    [Fintype m] [DecidableEq m] [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] [Fintype e₁] [DecidableEq e₁] [Fintype e₂] [DecidableEq e₂]
    (N : QuantumChannel m n₁) (M : QuantumChannel m n₂)
    {VN : Matrix (n₁ × e₁) m ℂ} {VM : Matrix (n₂ × e₂) m ℂ}
    (hVN : VNᴴ * VN = 1) (hVM : VMᴴ * VM = 1)
    (hN_iso : IsStinespringIsometry N VN) (hM_iso : IsStinespringIsometry M VM)
    {D₁ : QuantumChannel n₁ e₁} (hD₁ : D₁.comp N = complementaryOfIsometry VN hVN)
    {D₂ : QuantumChannel n₂ e₂} (_hD₂ : D₂.comp M = complementaryOfIsometry VM hVM)
    (hη_pos : 0 < completeRelExpansionCoeff N M)
    (hD₁_lt : completeRelContractionCoeff D₁ (QuantumChannel.id n₁) < 1)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hp_lb : (1 : ℝ≥0∞) / (1 + completeRelExpansionCoeff N M *
        (1 - completeRelContractionCoeff D₁ (QuantumChannel.id n₁))) ≤ ENNReal.ofReal p) :
    IsInfoDegradable (flaggedSumChannel p hp N (complementaryOfIsometry VM hVM)) := by
  let VM' := swapStinespring VM
  have hVM' := swapStinespring_conjTranspose_mul hVM
  let VΨ := flaggedSumIsometry p VN VM'
  have hVΨ := flaggedSumIsometry_conjTranspose_mul hp hVN hVM'
  rw [isInfoDegradable_iff]
  refine ⟨e₁ ⊕ n₂, inferInstance, inferInstance, VΨ, hVΨ,
    flaggedSumIsometry_isStinespring hp hN_iso (swapStinespring_isStinespring hVM), ?_⟩
  rw [complementary_flaggedSumIsometry hp hVN hVM', complementary_swapStinespring hVM hM_iso]
  rw [isInfoDegradableFor_def]
  intro v _ _ ρ hρ
  rw [quantumMutualInfo_flaggedSum_tensorId hp N (complementaryOfIsometry VM hVM) hρ,
    quantumMutualInfo_flaggedSum_tensorId hp (complementaryOfIsometry VN hVN) M hρ]
  exact flagged_quantum_mutualInfo_le N M (complementaryOfIsometry VN hVN)
    (complementaryOfIsometry VM hVM) hD₁ hη_pos hD₁_lt hp hp_lb hρ

/-- **Section 7 informational degradability of flagged mixtures** (`Final.tex:1721-1725`):
specialized to $\Psi_{p, \mathcal{N}, \mathcal{M}} = p |0\rangle\langle 0| \otimes \mathcal{N} +
(1 - p) |1\rangle\langle 1| \otimes \mathcal{M}^c$. -/
theorem isInfoDegradable_flaggedMixture {m n e : Type}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype e] [DecidableEq e]
    (N : QuantumChannel m n) (M : QuantumChannel m e)
    {VN : Matrix (n × e) m ℂ} {VM : Matrix (e × n) m ℂ}
    (hVN : VNᴴ * VN = 1) (hVM : VMᴴ * VM = 1)
    (hN_iso : IsStinespringIsometry N VN) (hM_iso : IsStinespringIsometry M VM)
    {D₁ : QuantumChannel n e} (hD₁ : D₁.comp N = complementaryOfIsometry VN hVN)
    {D₂ : QuantumChannel e n} (_hD₂ : D₂.comp M = complementaryOfIsometry VM hVM)
    (hη_pos : 0 < completeRelExpansionCoeff N M)
    (hD₁_lt : completeRelContractionCoeff D₁ (QuantumChannel.id n) < 1)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hp_lb : (1 : ℝ≥0∞) / (1 + completeRelExpansionCoeff N M *
        (1 - completeRelContractionCoeff D₁ (QuantumChannel.id n))) ≤ ENNReal.ofReal p) :
    IsInfoDegradable (QuantumChannel.flaggedMixture p hp N (complementaryOfIsometry VM hVM)) := by
  let VM' := swapStinespring VM
  have hVM' := swapStinespring_conjTranspose_mul hVM
  let VΨ := flaggedMixtureIsometry p VN VM'
  have hVΨ := flaggedMixtureIsometry_conjTranspose_mul hp hVN hVM'
  rw [isInfoDegradable_iff]
  refine ⟨Fin 2 × e, inferInstance, inferInstance, VΨ, hVΨ,
    flaggedMixtureIsometry_isStinespring hp hN_iso (swapStinespring_isStinespring hVM), ?_⟩
  rw [complementary_flaggedMixtureIsometry hp hVN hVM', complementary_swapStinespring hVM hM_iso]
  rw [isInfoDegradableFor_def]
  intro v _ _ ρ hρ
  rw [quantumMutualInfo_flaggedMixture_tensorId hp N (complementaryOfIsometry VM hVM) hρ,
    quantumMutualInfo_flaggedMixture_tensorId hp (complementaryOfIsometry VN hVN) M hρ]
  exact flagged_quantum_mutualInfo_le N M (complementaryOfIsometry VN hVN)
    (complementaryOfIsometry VM hVM) hD₁ hη_pos hD₁_lt hp hp_lb hρ

end CompleteInfoDegradable

end Papers.arxiv_2411_19890

end
