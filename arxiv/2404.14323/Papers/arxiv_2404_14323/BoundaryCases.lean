module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiping Liu, Chengkai Zhu, Hua-Lei Yin, Xin
   Wang, "Quantum Coherence and Distinguishability as Complementary Resources: A
   Resource-Theoretic Perspective from Wave-Particle Duality", arXiv:2404.14323 (v4),
   https://arxiv.org/abs/2404.14323, DOI: https://doi.org/10.1103/PhysRevA.111.062215. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_14323.Duality
public import Papers.arxiv_2404_14323.FourierGates

import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# Boundary Cases, Tightness, and Saturation Condition for Coherence-Distinguishability Duality

Formalization of the boundary regimes, Fourier-basis saturation, and necessary saturation condition
for the coherence-distinguishability duality relation:

1. **Complete orthonormal basis ($|\kappa| = d$)**: full classical distinguishability forces
   $\mathbf{C}_{\mathrm{MIO}}(\Omega) = 0$ and requires every post-discrimination output state
   $\sigma_j$ of a perfectly discriminating MIO channel to be incoherent.
2. **Singleton ensemble ($|\kappa| = 1$)**: zero classical distinguishability preserves all input
   coherence, $\mathbf{C}_{\mathrm{MIO}}(\{(1, \rho)\}) = C_{\max}(\rho)$ and
   $\mathbf{S}(\Omega) = 0$ for pure singletons.
3. **Tightness via $d$-dimensional Fourier maximally coherent ensembles**: for $1 \le k \le d$, the
   uniform ensemble of $k$ mutually orthogonal Fourier states $|\phi_j\rangle = H X^j |0\rangle$
   saturates $\mathbf{C}_{\mathrm{MIO}}(\Omega) + \mathbf{S}(\Omega) = \log_2 d$.
4. **Necessary condition for duality saturation**: any uniform mutually orthogonal pure-state
   ensemble saturating $\mathbf{C}_{\mathrm{MIO}}(\Omega) + \mathbf{S}(\Omega) = \log_2 d$ must
   satisfy $C_{\max}(\hat{\omega}) + S(\hat{\omega}) = \log_2 d$ on its average state
   $\hat{\omega}$.

## Main declarations

- `Papers.arxiv_2404_14323.postDiscCoherence_eq_zero_of_card_eq`,
  `Papers.arxiv_2404_14323.isIncoherentState_of_mio_perfect_disc_basis`
- `Papers.arxiv_2404_14323.postDiscCoherence_of_unique`,
  `Papers.arxiv_2404_14323.ensembleEntropy_pure_of_unique`
- `Papers.arxiv_2404_14323.quditFourierEnsemble`,
  `Papers.arxiv_2404_14323.isMutuallyOrthogonal_quditFourierEnsemble`,
  `Papers.arxiv_2404_14323.coherence_distinguishability_duality_tight`
- `Papers.arxiv_2404_14323.maxRelEntropyCoherence_add_entropy_averageState_le`,
  `Papers.arxiv_2404_14323.saturation_necessary_condition`

## Source correspondence

- `Main.tex` (`arXiv:2404.14323v4`), Section V (Proposition 4 and boundary regimes, lines 538–552)
  and Appendix D (Proposition 3 restatement proof, lines 908–937; Proposition S10, lines 944–969).
-/

@[expose] public section
noncomputable section

open scoped CStarAlgebra ComplexOrder Kronecker Matrix MatrixOrder
open QuantumInformation

namespace Papers.arxiv_2404_14323

/-! ### 1. Boundary case $|\kappa| = d$: complete orthonormal basis -/

section CompleteBasisBoundary

/-- When a mutually orthogonal pure-state ensemble with positive prior weights spans a complete
orthonormal basis ($|\kappa| = d$), no post-discrimination coherence can be preserved under MIO:
$\mathbf{C}_{\mathrm{MIO}}(\Omega) = 0$. -/
theorem postDiscCoherence_eq_zero_of_card_eq {n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq n]
    [DecidableEq κ] {Ω : PureStateEnsemble n κ} (horth : Ω.IsMutuallyOrthogonal)
    (hpos : ∀ i : κ, 0 < Ω.prob i) (hcard : Fintype.card κ = Fintype.card n) :
    postDiscCoherence Ω.toStateEnsemble = 0 := by
  have hSpos : (Finset.univ.filter fun i : κ ↦ 0 < Ω.prob i) = Finset.univ :=
    Finset.filter_eq_self.mpr fun i _ ↦ hpos i
  have heta_le := postDiscCoherenceEta_le_of_isMutuallyOrthogonal horth
  rw [hSpos, Finset.card_univ, hcard, sub_self, mul_zero] at heta_le
  have heta_eq : postDiscCoherenceEta Ω.toStateEnsemble = 0 :=
    le_antisymm heta_le (postDiscCoherenceEta_nonneg Ω.toStateEnsemble)
  rw [postDiscCoherence_def, heta_eq, add_zero, Real.logb_one]

/-- If an MIO channel $\Phi$ maps each element $|\psi_j\rangle\langle\psi_j|$ of a complete
orthonormal basis ($|\kappa| = d$) to $|j\rangle\langle j| \otimes \sigma_j$, then every residual
state $\sigma_j$ must be incoherent. -/
theorem isIncoherentState_of_mio_perfect_disc_basis {n κ : Type*} [Fintype n] [Fintype κ]
    [DecidableEq n] [DecidableEq κ] [Nonempty κ] {vec : κ → n → ℂ}
    (hunit : ∀ j : κ, ∑ a : n, vec j a * star (vec j a) = 1)
    (horth : Pairwise fun i j ↦ ∑ a : n, star (vec i a) * vec j a = 0)
    (hcard : Fintype.card κ = Fintype.card n)
    {Φ : QuantumChannel n (κ × n)} (hΦ : IsMIO Φ)
    {σ : κ → CStarMatrix n n ℂ} (hσ : ∀ j : κ, CStarMatrix.IsDensityMatrix (σ j))
    (hmap : ∀ j : κ, Φ (CStarMatrix.pureState (vec j)) =
      CStarMatrix.ofMatrix
        (CStarMatrix.ofMatrix.symm (CStarMatrix.stdBasis j j) ⊗ₖ
          CStarMatrix.ofMatrix.symm (σ j))) :
    ∀ j : κ, IsIncoherentState (σ j) := by
  have : Nonempty n := Fintype.card_pos_iff.mp (hcard ▸ Fintype.card_pos)
  have hd_ne : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum_one : ∑ i : κ, CStarMatrix.pureState (vec i) = 1 :=
    sum_pureState_eq_one_of_card_eq hunit horth hcard
  have hΦ_mix : IsIncoherentState (Φ ((Fintype.card n : ℝ)⁻¹ • (1 : CStarMatrix n n ℂ))) :=
    hΦ _ isIncoherentState_inv_card_smul_one
  have hsmul : Φ ((Fintype.card n : ℝ)⁻¹ • (1 : CStarMatrix n n ℂ)) =
      (Fintype.card n : ℝ)⁻¹ • ∑ i : κ, CStarMatrix.ofMatrix
        (CStarMatrix.ofMatrix.symm (CStarMatrix.stdBasis i i) ⊗ₖ
          CStarMatrix.ofMatrix.symm (σ i)) := by
    change Φ ((((Fintype.card n : ℝ)⁻¹ : ℝ) : ℂ) • (1 : CStarMatrix n n ℂ)) = _
    rw [map_smul, ← hsum_one, map_sum]
    simp_rw [hmap]
    rfl
  intro j
  rw [isIncoherentState_iff_offDiag]
  refine ⟨hσ j, fun a b hab ↦ ?_⟩
  have hoff := ((isIncoherentState_iff_offDiag _).mp hΦ_mix).2 (j, a) (j, b)
    (fun h ↦ hab (Prod.mk.inj h).2)
  rw [hsmul] at hoff
  simp only [CStarMatrix.smul_apply, CStarMatrix.sum_apply, CStarMatrix.ofMatrix_apply,
    Matrix.kroneckerMap_apply, CStarMatrix.stdBasis_def, CStarMatrix.ofMatrix.symm_apply_apply,
    Matrix.single_apply, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
    mul_eq_zero, inv_eq_zero, hd_ne, false_or] at hoff
  rw [Finset.sum_eq_single j] at hoff
  · simpa using hoff
  · intro i _ hij; simp [hij]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

end CompleteBasisBoundary

/-! ### 2. Boundary case $|\kappa| = 1$: singleton ensemble -/

section SingletonBoundary

private def prependBasisKraus {n κ : Type*} [DecidableEq n] [DecidableEq κ] (j₀ : κ) :
    Unit → CStarMatrix (κ × n) n ℂ :=
  fun _ ↦ CStarMatrix.ofMatrix (Matrix.of fun p b ↦ if p.1 = j₀ ∧ p.2 = b then 1 else 0)

private lemma prependBasisKraus_norm {n κ : Type*} [Fintype n] [Fintype κ]
    [DecidableEq n] [DecidableEq κ] (j₀ : κ) :
    ∑ u : Unit, (prependBasisKraus (n := n) j₀ u).conjTranspose *
      prependBasisKraus (n := n) j₀ u = 1 := by
  rw [Fintype.sum_unique]
  ext a b
  rw [CStarMatrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single j₀]
  · rw [Finset.sum_eq_single a]
    · by_cases hab : a = b <;> simp [prependBasisKraus, CStarMatrix.conjTranspose_apply,
        CStarMatrix.one_apply, hab]
    · intro c _ hca; simp [prependBasisKraus, CStarMatrix.conjTranspose_apply, hca]
    · intro ha; exact (ha (Finset.mem_univ a)).elim
  · intro q _ hq
    exact Finset.sum_eq_zero fun c _ ↦ by
      simp [prependBasisKraus, CStarMatrix.conjTranspose_apply, hq]
  · intro hj; exact (hj (Finset.mem_univ j₀)).elim

private def prependBasisChannel (n κ : Type*) [Fintype n] [Fintype κ]
    [DecidableEq n] [DecidableEq κ] (j₀ : κ) : QuantumChannel n (κ × n) :=
  QuantumChannel.ofSchrodingerKraus (prependBasisKraus j₀) (prependBasisKraus_norm j₀)

private lemma prependBasisChannel_apply {n κ : Type*} [Fintype n] [Fintype κ]
    [DecidableEq n] [DecidableEq κ] (j₀ : κ) (X : CStarMatrix n n ℂ) :
    prependBasisChannel n κ j₀ X = CStarMatrix.ofMatrix
      (CStarMatrix.ofMatrix.symm (CStarMatrix.stdBasis j₀ j₀) ⊗ₖ CStarMatrix.ofMatrix.symm X) := by
  ext ⟨q₁, a₁⟩ ⟨q₂, a₂⟩
  rw [prependBasisChannel, QuantumChannel.ofSchrodingerKraus_apply, Fintype.sum_unique,
    CStarMatrix.mul_apply, Finset.sum_eq_single a₂]
  · rw [CStarMatrix.mul_apply, Finset.sum_eq_single a₁]
    · by_cases h1 : q₁ = j₀ <;> by_cases h2 : q₂ = j₀
      · subst h1 h2
        simp [prependBasisKraus, CStarMatrix.conjTranspose_apply, CStarMatrix.stdBasis_apply]
      · subst h1
        simp [prependBasisKraus, CStarMatrix.conjTranspose_apply, CStarMatrix.stdBasis_apply,
          h2, Ne.symm h2]
      · subst h2
        simp [prependBasisKraus, CStarMatrix.conjTranspose_apply, CStarMatrix.stdBasis_apply,
          h1, Ne.symm h1]
      · simp [prependBasisKraus, CStarMatrix.conjTranspose_apply, CStarMatrix.stdBasis_apply,
          h1, Ne.symm h1]
    · intro c _ hca₁; simp [prependBasisKraus, Ne.symm hca₁]
    · intro ha₁; exact (ha₁ (Finset.mem_univ a₁)).elim
  · intro c _ hca₂; simp [prependBasisKraus, CStarMatrix.conjTranspose_apply, Ne.symm hca₂]
  · intro ha₂; exact (ha₂ (Finset.mem_univ a₂)).elim

private lemma isMIO_prependBasisChannel {n κ : Type*} [Fintype n] [Fintype κ]
    [DecidableEq n] [DecidableEq κ] (j₀ : κ) :
    IsMIO (prependBasisChannel n κ j₀) := by
  rw [isMIO_iff_forall_stdBasis]
  intro i
  rw [prependBasisChannel_apply]
  exact isIncoherentState_kronecker (isIncoherentState_stdBasis j₀) (isIncoherentState_stdBasis i)

private lemma partialTraceLeft_kronecker_stdBasis {n κ : Type*} [Fintype n] [Fintype κ]
    [DecidableEq κ] (j : κ) (X : CStarMatrix n n ℂ) :
    QuantumChannel.partialTraceLeft κ n
      (CStarMatrix.ofMatrix
        (CStarMatrix.ofMatrix.symm (CStarMatrix.stdBasis j j) ⊗ₖ
          CStarMatrix.ofMatrix.symm X)) = X := by
  ext a b
  rw [QuantumChannel.partialTraceLeft_apply, CStarMatrix.partialTraceLeftCP_apply,
    Finset.sum_eq_single j]
  · simp [CStarMatrix.stdBasis_apply]
  · intro q _ hqj
    change CStarMatrix.stdBasis j j q q * X a b = 0
    simp [CStarMatrix.stdBasis_apply, Ne.symm hqj]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

/-- For a singleton ensemble $\Omega = \{(1, \rho)\}$ (`[Unique κ]`), post-discrimination coherence
equals the maximum relative entropy of coherence of $\rho$:
$\mathbf{C}_{\mathrm{MIO}}(\Omega) = C_{\max}(\rho)$. -/
theorem postDiscCoherence_of_unique {n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq n]
    [DecidableEq κ] [Unique κ] (Ω : StateEnsemble n κ) :
    postDiscCoherence Ω = maxRelEntropyCoherence (Ω.state default) := by
  have hp1 : Ω.prob default = 1 := by
    have hs := Ω.sum_prob_eq_one
    rwa [Fintype.sum_unique] at hs
  have havg : Ω.averageState = Ω.state default := by
    rw [StateEnsemble.averageState_def, Fintype.sum_unique, hp1, one_smul]
  have horth : Ω.IsMutuallyOrthogonal := fun i j hij ↦ absurd (Subsingleton.elim i j) hij
  refine le_antisymm ?_ ?_
  · rw [← havg]
    exact postDiscCoherence_le_maxRelEntropyCoherence_averageState horth
  · let Φ : QuantumChannel n (κ × n) := prependBasisChannel n κ default
    have hdisc : bipartiteChannelDiscProb Ω Φ = 1 := by
      rw [bipartiteChannelDiscProb_def, Fintype.sum_unique, hp1, one_mul, prependBasisChannel_apply]
      have hprod : CStarMatrix.ofMatrix
          (CStarMatrix.ofMatrix.symm (CStarMatrix.stdBasis (default : κ) default) ⊗ₖ
            CStarMatrix.ofMatrix.symm (Ω.state default)) *
          CStarMatrix.ofMatrix
            (CStarMatrix.ofMatrix.symm (CStarMatrix.stdBasis (default : κ) default) ⊗ₖ 1) =
          CStarMatrix.ofMatrix
            (CStarMatrix.ofMatrix.symm (CStarMatrix.stdBasis (default : κ) default) ⊗ₖ
              CStarMatrix.ofMatrix.symm (Ω.state default)) := by
        apply CStarMatrix.ofMatrix.symm.injective
        simp only [CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix.symm_apply_apply,
          ← Matrix.mul_kronecker_mul, mul_one]
        congr 1
        change CStarMatrix.ofMatrix.symm
          (CStarMatrix.stdBasis (default : κ) default * CStarMatrix.stdBasis default default) = _
        simp
      rw [hprod, CStarMatrix.trace_ofMatrix, Matrix.trace_kronecker, ← CStarMatrix.trace_def,
        ← CStarMatrix.trace_def]
      simp [(Ω.isDensityMatrix default).trace_eq_one]
    have hΦ_mem : Φ ∈ mioOptimalDiscSet Ω :=
      ⟨isMIO_prependBasisChannel default,
        hdisc.trans (povmSuccessProb_eq_one_of_isMutuallyOrthogonal horth).symm⟩
    have hobj : postDiscCoherenceObj Ω Φ = robustnessOfCoherence (Ω.state default) := by
      rw [postDiscCoherenceObj_def, Fintype.sum_unique, hp1, one_mul, prependBasisChannel_apply,
        partialTraceLeft_kronecker_stdBasis]
    rw [maxRelEntropyCoherence_eq_log_two_one_add (Ω.isDensityMatrix default),
      postDiscCoherence_def]
    refine Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by linarith [robustnessOfCoherence_nonneg (Ω.state default)]) ?_
    linarith [le_postDiscCoherenceEta_of_mem hΦ_mem, hobj]

/-- For any pure-state ensemble on a singleton index type `[Unique κ]`, the ensemble von Neumann
entropy vanishes: $\mathbf{S}(\Omega) = 0$. -/
theorem ensembleEntropy_pure_of_unique {n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq n]
    [Unique κ] (Ω : PureStateEnsemble n κ) :
    ensembleEntropy Ω.toStateEnsemble = 0 := by
  have hp1 : Ω.prob default = 1 := by
    have hs := Ω.sum_prob_eq_one
    rwa [Fintype.sum_unique] at hs
  have horth : Ω.IsMutuallyOrthogonal := fun i j hij ↦ absurd (Subsingleton.elim i j) hij
  rw [ensembleEntropy_pure_eq horth, Fintype.sum_unique, hp1, Real.negMulLog_one, zero_div]

end SingletonBoundary

/-! ### 3. Tightness on $d$-dimensional Fourier maximally coherent ensembles -/

section FourierSaturation

/-- The uniform pure-state ensemble $\Omega = \{(1/k, |\phi_i\rangle)\}_{i=0}^{k-1}$ of the first
$k$ $d$-dimensional Fourier states $|\phi_i\rangle = H X^i |0\rangle$. -/
def quditFourierEnsemble (d k : ℕ) [NeZero d] [NeZero k] (_hk : k ≤ d) :
    PureStateEnsemble (Fin d) (Fin k) :=
  PureStateEnsemble.uniform (fun i : Fin k ↦ quditFourierVec d i.val)
    (fun i ↦ quditFourierVec_unit_norm d i.val)

/-- State vector at index `i` of `quditFourierEnsemble d k hk`. -/
@[simp] theorem quditFourierEnsemble_vec (d k : ℕ) [NeZero d] [NeZero k] (hk : k ≤ d)
    (i : Fin k) :
    (quditFourierEnsemble d k hk).vec i = quditFourierVec d i.val := rfl

/-- Prior probability at index `i` of `quditFourierEnsemble d k hk`. -/
@[simp] theorem quditFourierEnsemble_prob (d k : ℕ) [NeZero d] [NeZero k] (hk : k ≤ d)
    (i : Fin k) :
    (quditFourierEnsemble d k hk).prob i = (k : ℝ)⁻¹ := by
  simp [quditFourierEnsemble]

/-- The $k$ Fourier states in `quditFourierEnsemble d k hk` ($k \le d$) are mutually orthogonal. -/
theorem isMutuallyOrthogonal_quditFourierEnsemble (d k : ℕ) [NeZero d] [NeZero k] (hk : k ≤ d) :
    (quditFourierEnsemble d k hk).IsMutuallyOrthogonal := by
  intro i j hij
  exact quditFourierVec_orthogonal d (lt_of_lt_of_le i.isLt hk) (lt_of_lt_of_le j.isLt hk)
    (fun h ↦ hij (Fin.ext h))

/-- Tightness of the coherence-distinguishability duality relation: for the uniform ensemble
$\Omega = \{(1/k, |\phi_i\rangle)\}_{i=0}^{k-1}$ ($1 \le k \le d$) of $d$-dimensional Fourier
maximally coherent states $|\phi_i\rangle = H X^i |0\rangle$,
$$\mathbf{C}_{\mathrm{MIO}}(\Omega) + \mathbf{S}(\Omega) = \log_2 d.$$ -/
theorem coherence_distinguishability_duality_tight (d k : ℕ) [NeZero d] [NeZero k] (hk : k ≤ d) :
    postDiscCoherence (quditFourierEnsemble d k hk).toStateEnsemble +
      ensembleEntropy (quditFourierEnsemble d k hk).toStateEnsemble =
      Real.logb 2 d := by
  have horth := isMutuallyOrthogonal_quditFourierEnsemble d k hk
  have hupper : postDiscCoherence (quditFourierEnsemble d k hk).toStateEnsemble +
      ensembleEntropy (quditFourierEnsemble d k hk).toStateEnsemble ≤ Real.logb 2 d := by
    simpa [quditFourierEnsemble, Fintype.card_fin] using coherence_distinguishability_duality horth
  refine le_antisymm hupper ?_
  let Φ := quditSaturationChannel d k hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hdisc : bipartiteChannelDiscProb (quditFourierEnsemble d k hk).toStateEnsemble Φ = 1 := by
    rw [bipartiteChannelDiscProb_def]
    have hterm (i : Fin k) :
        (CStarMatrix.trace (Φ ((quditFourierEnsemble d k hk).toStateEnsemble.state i) *
          CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm (CStarMatrix.stdBasis i i) ⊗ₖ 1))).re
          = 1 := by
      change (CStarMatrix.trace (quditSaturationChannel d k hk
        (CStarMatrix.pureState (quditFourierVec d i.val)) * _)).re = 1
      rw [quditSaturationChannel_apply_fourier d k hk i]
      have hprod : CStarMatrix.ofMatrix
          (CStarMatrix.ofMatrix.symm (CStarMatrix.stdBasis i i) ⊗ₖ
            CStarMatrix.ofMatrix.symm (quditSaturationState d k)) *
          CStarMatrix.ofMatrix (CStarMatrix.ofMatrix.symm (CStarMatrix.stdBasis i i) ⊗ₖ 1) =
          CStarMatrix.ofMatrix
            (CStarMatrix.ofMatrix.symm (CStarMatrix.stdBasis i i) ⊗ₖ
              CStarMatrix.ofMatrix.symm (quditSaturationState d k)) := by
        apply CStarMatrix.ofMatrix.symm.injective
        simp only [CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix.symm_apply_apply,
          ← Matrix.mul_kronecker_mul, mul_one]
        congr 1
        change CStarMatrix.ofMatrix.symm
          (CStarMatrix.stdBasis i i * CStarMatrix.stdBasis i i) = _
        simp
      rw [hprod, CStarMatrix.trace_ofMatrix, Matrix.trace_kronecker, ← CStarMatrix.trace_def,
        ← CStarMatrix.trace_def]
      simp [(isDensityMatrix_quditSaturationState d k hk).trace_eq_one]
    simp_rw [hterm, mul_one]
    exact (quditFourierEnsemble d k hk).sum_prob_eq_one
  have horth_st := (PureStateEnsemble.isMutuallyOrthogonal_iff_toStateEnsemble _).mp horth
  have hΦ_mem : Φ ∈ mioOptimalDiscSet (quditFourierEnsemble d k hk).toStateEnsemble :=
    ⟨isMIO_quditSaturationChannel d k hk,
      hdisc.trans (povmSuccessProb_eq_one_of_isMutuallyOrthogonal horth_st).symm⟩
  have hobj : postDiscCoherenceObj (quditFourierEnsemble d k hk).toStateEnsemble Φ =
      ((d : ℝ) - (k : ℝ)) / (k : ℝ) := by
    rw [postDiscCoherenceObj_def]
    have hpt (i : Fin k) :
        QuantumChannel.partialTraceLeft (Fin k) (Fin d)
          (Φ ((quditFourierEnsemble d k hk).toStateEnsemble.state i)) =
          quditSaturationState d k := by
      change QuantumChannel.partialTraceLeft (Fin k) (Fin d)
        (quditSaturationChannel d k hk (CStarMatrix.pureState (quditFourierVec d i.val))) = _
      rw [quditSaturationChannel_apply_fourier d k hk i, partialTraceLeft_kronecker_stdBasis]
    simp_rw [hpt, robustnessOfCoherence_quditSaturationState d k hk, ← Finset.sum_mul,
      (quditFourierEnsemble d k hk).toStateEnsemble.sum_prob_eq_one, one_mul]
  have heta_ge : (d : ℝ) / (k : ℝ) ≤
      1 + postDiscCoherenceEta (quditFourierEnsemble d k hk).toStateEnsemble := by
    have h1 : 1 + ((d : ℝ) - (k : ℝ)) / (k : ℝ) = (d : ℝ) / (k : ℝ) := by
      field_simp [hk_pos.ne']
      ring
    linarith [le_postDiscCoherenceEta_of_mem hΦ_mem, hobj, h1]
  have hlog_ge : Real.logb 2 d - Real.logb 2 k ≤
      postDiscCoherence (quditFourierEnsemble d k hk).toStateEnsemble := by
    rw [← Real.logb_div hd_pos.ne' hk_pos.ne', postDiscCoherence_def]
    exact Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (div_pos hd_pos hk_pos) heta_ge
  have hent : ensembleEntropy (quditFourierEnsemble d k hk).toStateEnsemble = Real.logb 2 k := by
    simpa [quditFourierEnsemble, Fintype.card_fin] using ensembleEntropy_uniform horth
  linarith

end FourierSaturation

/-! ### 4. Necessary condition for saturating coherence-distinguishability duality -/

section SaturationCondition

/-- For every uniform mutually orthogonal pure-state ensemble $\Omega$ on a $d$-dimensional space,
the average state $\hat{\omega} = \frac{1}{|\kappa|} \sum_i |\psi_i\rangle\langle\psi_i|$ satisfies
$$C_{\max}(\hat{\omega}) + S(\hat{\omega}) \le \log_2 d.$$ -/
theorem maxRelEntropyCoherence_add_entropy_averageState_le {n κ : Type*} [Fintype n] [Fintype κ]
    [DecidableEq n] [Nonempty κ] {vec : κ → n → ℂ}
    {hunit : ∀ j : κ, ∑ a : n, vec j a * star (vec j a) = 1}
    (horth : (PureStateEnsemble.uniform vec hunit).IsMutuallyOrthogonal) :
    maxRelEntropyCoherence (PureStateEnsemble.uniform vec hunit).toStateEnsemble.averageState +
      vonNeumannEntropyBits (PureStateEnsemble.uniform vec hunit).toStateEnsemble.averageState ≤
      Real.logb 2 (Fintype.card n) := by
  classical
  let Ω := PureStateEnsemble.uniform vec hunit
  have : Nonempty n := Ω.toStateEnsemble.nonempty_sys
  have hk_le_d : Fintype.card κ ≤ Fintype.card n := Ω.card_le_of_isMutuallyOrthogonal horth
  have hk_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  have hd_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  have hent : vonNeumannEntropyBits Ω.toStateEnsemble.averageState =
      Real.logb 2 (Fintype.card κ) := by
    rw [← ensembleEntropy_def]
    exact ensembleEntropy_uniform horth
  rcases hk_le_d.eq_or_lt with hcard_eq | hcard_lt
  · have hsum_one : ∑ i : κ, CStarMatrix.pureState (vec i) = 1 :=
      sum_pureState_eq_one_of_card_eq hunit horth hcard_eq
    have havg : Ω.toStateEnsemble.averageState =
        (Fintype.card n : ℝ)⁻¹ • (1 : CStarMatrix n n ℂ) := by
      rw [StateEnsemble.averageState_def]
      simp only [Ω, PureStateEnsemble.toStateEnsemble_prob, PureStateEnsemble.uniform_prob,
        PureStateEnsemble.toStateEnsemble_state, PureStateEnsemble.uniform_vec, ← Finset.smul_sum,
        hsum_one, hcard_eq]
    have hc0 : maxRelEntropyCoherence Ω.toStateEnsemble.averageState = 0 := by
      rw [maxRelEntropyCoherence_eq_zero_iff Ω.toStateEnsemble.isDensityMatrix_averageState, havg]
      exact isIncoherentState_inv_card_smul_one
    rw [hc0, zero_add, hent, hcard_eq]
  · let Pperp : CStarMatrix n n ℂ := 1 - ∑ i : κ, CStarMatrix.pureState (vec i)
    have hP_nn : 0 ≤ Pperp :=
      one_sub_sum_pureState_nonneg Finset.univ (fun i _ ↦ hunit i) fun i _ j _ hij ↦ horth hij
    have hP_tr : CStarMatrix.trace Pperp = (Fintype.card n : ℂ) - (Fintype.card κ : ℂ) := by
      dsimp [Pperp]
      rw [trace_one_sub_sum_pureState Finset.univ (fun i _ ↦ hunit i), Finset.card_univ]
    set diff : ℝ := (Fintype.card n : ℝ) - (Fintype.card κ : ℝ)
    have hdiff_pos : 0 < diff := by
      dsimp [diff]
      exact sub_pos.mpr (Nat.cast_lt.mpr hcard_lt)
    let τ : CStarMatrix n n ℂ := diff⁻¹ • Pperp
    have hτ_dens : CStarMatrix.IsDensityMatrix τ := by
      rw [CStarMatrix.isDensityMatrix_iff]
      refine ⟨smul_nonneg (inv_nonneg.mpr hdiff_pos.le) hP_nn, ?_⟩
      dsimp [τ]
      rw [trace_real_smul, hP_tr]
      change ((diff⁻¹ : ℝ) : ℂ) * (((Fintype.card n : ℝ) : ℂ) - ((Fintype.card κ : ℝ) : ℂ)) = 1
      rw [← Complex.ofReal_sub, ← Complex.ofReal_mul, inv_mul_cancel₀ hdiff_pos.ne',
        Complex.ofReal_one]
    set s : ℝ := diff / (Fintype.card κ : ℝ)
    have hs_nn : 0 ≤ s := div_nonneg hdiff_pos.le hk_pos.le
    have hcomb : ((1 + s)⁻¹ : ℝ) • (Ω.toStateEnsemble.averageState + s • τ) =
        (Fintype.card n : ℝ)⁻¹ • (1 : CStarMatrix n n ℂ) := by
      have hsτ : s • τ = (Fintype.card κ : ℝ)⁻¹ • Pperp := by
        dsimp [s, τ]
        rw [smul_smul]
        congr 1
        field_simp [hdiff_pos.ne', hk_pos.ne']
      have havg_sum : Ω.toStateEnsemble.averageState + (Fintype.card κ : ℝ)⁻¹ • Pperp =
          (Fintype.card κ : ℝ)⁻¹ • (1 : CStarMatrix n n ℂ) := by
        rw [StateEnsemble.averageState_def]
        simp only [Ω, PureStateEnsemble.toStateEnsemble_prob, PureStateEnsemble.uniform_prob,
          PureStateEnsemble.toStateEnsemble_state, PureStateEnsemble.uniform_vec,
          ← Finset.smul_sum, ← smul_add, Pperp, add_sub_cancel]
      have h1s : ((1 + s)⁻¹ : ℝ) * (Fintype.card κ : ℝ)⁻¹ = (Fintype.card n : ℝ)⁻¹ := by
        have hsum_s : 1 + s = (Fintype.card n : ℝ) / (Fintype.card κ : ℝ) := by
          dsimp [s, diff]
          field_simp [hk_pos.ne']
          ring
        rw [hsum_s, inv_div]
        field_simp [hd_pos.ne', hk_pos.ne']
      rw [hsτ, havg_sum, smul_smul, h1s]
    have hmem : s ∈ robustnessFeasibleSet Ω.toStateEnsemble.averageState := by
      refine ⟨hs_nn, τ, hτ_dens, ?_⟩
      rw [hcomb]
      exact isIncoherentState_inv_card_smul_one
    have hcr_le : 1 + robustnessOfCoherence Ω.toStateEnsemble.averageState ≤
        (Fintype.card n : ℝ) / (Fintype.card κ : ℝ) := by
      have h1s : 1 + s = (Fintype.card n : ℝ) / (Fintype.card κ : ℝ) := by
        dsimp [s, diff]
        field_simp [hk_pos.ne']
        ring
      linarith [robustnessOfCoherence_le_of_mem hmem, h1s]
    have hcmax_le : maxRelEntropyCoherence Ω.toStateEnsemble.averageState ≤
        Real.logb 2 (Fintype.card n) - Real.logb 2 (Fintype.card κ) := by
      rw [maxRelEntropyCoherence_eq_log_two_one_add Ω.toStateEnsemble.isDensityMatrix_averageState,
        ← Real.logb_div hd_pos.ne' hk_pos.ne']
      exact Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
        (by linarith [robustnessOfCoherence_nonneg Ω.toStateEnsemble.averageState]) hcr_le
    linarith

/-- Necessary condition for a uniform mutually orthogonal pure-state ensemble $\Omega$ (in
particular for $|\kappa| < d$) to saturate the coherence-distinguishability duality relation:
if $\mathbf{C}_{\mathrm{MIO}}(\Omega) + \mathbf{S}(\Omega) = \log_2 d$, then the average state
$\hat{\omega} = \frac{1}{|\kappa|} \sum_i |\psi_i\rangle\langle\psi_i|$ satisfies
$$C_{\max}(\hat{\omega}) + S(\hat{\omega}) = \log_2 d.$$ -/
theorem saturation_necessary_condition {n κ : Type*} [Fintype n] [Fintype κ]
    [DecidableEq n] [DecidableEq κ] [Nonempty κ] {vec : κ → n → ℂ}
    {hunit : ∀ j : κ, ∑ a : n, vec j a * star (vec j a) = 1}
    (horth : (PureStateEnsemble.uniform vec hunit).IsMutuallyOrthogonal)
    (hsat : postDiscCoherence (PureStateEnsemble.uniform vec hunit).toStateEnsemble +
      ensembleEntropy (PureStateEnsemble.uniform vec hunit).toStateEnsemble =
      Real.logb 2 (Fintype.card n)) :
    maxRelEntropyCoherence (PureStateEnsemble.uniform vec hunit).toStateEnsemble.averageState +
      vonNeumannEntropyBits (PureStateEnsemble.uniform vec hunit).toStateEnsemble.averageState =
      Real.logb 2 (Fintype.card n) := by
  have horth_st :=
    (PureStateEnsemble.isMutuallyOrthogonal_iff_toStateEnsemble _).mp horth
  have hle_cmax := postDiscCoherence_le_maxRelEntropyCoherence_averageState horth_st
  have hupper := maxRelEntropyCoherence_add_entropy_averageState_le horth
  rw [ensembleEntropy_def] at hsat
  linarith

end SaturationCondition

end Papers.arxiv_2404_14323
