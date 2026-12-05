module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Treschev, "On quantum Floquet
   theorem", arXiv:2404.06999, https://arxiv.org/abs/2404.06999. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06999.CompactNormBounds
public import Papers.arxiv_2404_06999.GaugeReduction
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Main Quantum Floquet Theorems (Theorems 1 and 2)

This module formalizes the two headline results of Dmitry Treschev's *On quantum Floquet theorem*
(`arXiv:2404.06999v1`):

1. **Theorem 1 (`\label{theo:mono}`, `\label{M0}`–`\label{Mc}`)**: unitary conjugation of the
   monodromy operator $\mathcal{M}$ to $\mathcal{M}^{(0)} + \mathcal{M}^{(d)} + \mathcal{M}^{(c)}$,
   where $\mathcal{M}^{(0)} = \exp\bigl(-\frac{2\pi}{ih}\partial_x^2\bigr)$,
   $\mathcal{M}^{(d)}$ is anti-diagonal, and $\mathcal{M}^{(c)}$ is compact with explicit
   exponential-polynomial decay (`monodromySeq_unitary_conj_decomp`,
   `monodromyTorus_unitary_conj_decomp`, and the general-potential corollaries
   `monodromySeq_general_unitary_conj` and `monodromyTorus_general_unitary_conj` via Remark 3).
2. **Theorem 2 (`\label{theo:mono1}`, `\label{tildeM}`–`\label{tildeMc}`)**: for every
   sufficiently large $N \ge N_0(h, c_v, \alpha)$, unitary conjugation of $\mathcal{M}$ to
   $\tilde{\mathcal{M}}^{(0)} + \tilde{\mathcal{M}}^{(d)} + \tilde{\mathcal{M}}^{(c)}$, where
   $\tilde{\mathcal{M}}^{(0)}$ is diagonal with unimodular eigenvalues agreeing with
   $e^{\frac{2\pi}{ih} k^2}$ for $|k| > N$ (or $e^{\frac{2\pi}{ih}(k^2 + v_{00})}$ for general
   potentials without zero spatial mean), $\tilde{\mathcal{M}}^{(c)}$ satisfies the sharp
   four-regime decay estimate with exponent $\beta$, and
   $\tilde{\mathcal{M}}^{(d)} + \tilde{\mathcal{M}}^{(c)}$ is compact with operator norm
   $O((N + 1)^{-1/2})$ (`monodromySeq_approx_diagonalization`,
   `monodromySeq_general_approx_diagonalization`), yielding unitary conjugation of $\mathcal{M}$
   to a unimodular diagonal operator plus a compact operator of arbitrarily small norm both for
   zero-mean potentials (`monodromySeq_unitary_conj_diag_add_compact_small`,
   `monodromyTorus_unitary_conj_diag_add_compact_small`) and for arbitrary smooth potentials
   (`monodromySeq_general_unitary_conj_diag_add_compact_small`,
   `monodromyTorus_general_unitary_conj_diag_add_compact_small`).
3. **Counterexamples to the literal Abstract wording**: formal refutations showing that replacing
   the modified diagonal operator $\tilde{\mathcal{M}}^{(0)}$ by the unmodified free propagator
   $\exp\bigl(-\frac{2\pi}{ih}\partial_x^2\bigr)$ in the Abstract (`lines 153–155`) fails both for
   general smooth potentials (`not_abstract_literal_conj_freePropagatorTorus_general`, where the
   difference $-2I$ at $V \equiv 1/2, h = 1$ is non-compact of norm $2$) and even for smooth
   potentials of zero spatial mean (`not_abstract_literal_conj_freePropagatorTorus_zeroMean`).
4. **Concrete benchmark (`exampleCosPotential_quantum_floquet`)**: joint non-vacuity and
   explicit instantiation of Theorems 1 and 2 on the cosine potential $V(x, t) = \cos x$.

## Main declarations

* `Papers.arxiv_2404_06999.monodromySeq_unitary_conj_decomp` and
  `Papers.arxiv_2404_06999.monodromyTorus_unitary_conj_decomp`: Theorem 1.
* `Papers.arxiv_2404_06999.monodromySeq_general_unitary_conj` and
  `Papers.arxiv_2404_06999.monodromyTorus_general_unitary_conj`: Remark 3 + Theorem 1 for general
  smooth potentials $V \in C^{\alpha,\beta,2}$ without zero spatial mean.
* `Papers.arxiv_2404_06999.monodromySeq_approx_diagonalization` and
  `monodromySeq_general_approx_diagonalization`: Theorem 2 for zero-mean and arbitrary smooth
  potentials.
* `Papers.arxiv_2404_06999.monodromySeq_unitary_conj_diag_add_compact_small`,
  `Papers.arxiv_2404_06999.monodromyTorus_unitary_conj_diag_add_compact_small`,
  `Papers.arxiv_2404_06999.monodromySeq_general_unitary_conj_diag_add_compact_small`, and
  `Papers.arxiv_2404_06999.monodromyTorus_general_unitary_conj_diag_add_compact_small`:
  quantitative small-norm diagonal-plus-compact decompositions (`Abstract` and lines 329–330).
* `Papers.arxiv_2404_06999.not_abstract_literal_conj_freePropagatorTorus_general` and
  `Papers.arxiv_2404_06999.not_abstract_literal_conj_freePropagatorTorus_zeroMean`: formal
  counterexamples refuting unitary conjugation to the unmodified free propagator
  $\exp\bigl(-\frac{2\pi}{ih}\partial_x^2\bigr) + \mathcal{C}$ (`Abstract`, lines 153–155).
* `Papers.arxiv_2404_06999.exampleCosPotential_quantum_floquet`: non-degenerate instantiation on
  $V(x, t) = \cos x$.

## Source correspondence

* Theorem 1 (`Theorem 1`):
  `monodromySeq_unitary_conj_decomp`, `monodromyTorus_unitary_conj_decomp`.
* Scalar-mean gauge reduction + Theorem 1 (`Section 1`, Remark 3):
  `monodromySeq_general_unitary_conj`, `monodromyTorus_general_unitary_conj`.
* Theorem 2 (`Theorem 2`): `monodromySeq_approx_diagonalization`,
  `monodromySeq_general_approx_diagonalization`.
* Arbitrarily small compact perturbation (`Abstract`, lines 153–155, and `Section 1`, lines
  329–330): `monodromySeq_unitary_conj_diag_add_compact_small`,
  `monodromyTorus_unitary_conj_diag_add_compact_small`,
  `monodromySeq_general_unitary_conj_diag_add_compact_small`,
  `monodromyTorus_general_unitary_conj_diag_add_compact_small`,
  `not_abstract_literal_conj_freePropagatorTorus_general`,
  `not_abstract_literal_conj_freePropagatorTorus_zeroMean`.

## Formalization Notes

1. **Outer decay exponent in Theorem 2**: Theorem 2 writes $2\beta$ instead of
   $\beta$ in the three outer regimes of, due to keeping $2\beta$ after taking
   the square root in Section 4.2 Case (b) and citing (which has exponent $\beta$)
   in Case (a). Formalized with sharp exponent $\beta$ in `monodromySeq_approx_diagonalization` and
   `monodromySeq_general_approx_diagonalization`; the $2\beta$ bound is formally refuted in
   `not_boxEmbed_approx_diag_decomp_two_beta` (`ApproxDiagonalizationStep2.lean`).
2. **Literal Abstract wording (`lines 153–155`)**: The Abstract summarizes Theorem 2 as unitary
   conjugation of $\mathcal{M}$ to $\exp\bigl(-\frac{T}{ih}\partial_x^2\bigr) + \mathcal{C}$ with
   $\mathcal{C}$ compact of arbitrarily small norm, omitting both the space-time-mean phase shift
   $e^{\frac{2\pi v_{00}}{ih}}$ (Remark 3) and the finite-rank unimodular eigenvalue adjustment on
   $|k| \le N$ (`\label{tildeM}`, Section 1 lines 329–330). Both omissions are formally refuted by
   `not_abstract_literal_conj_freePropagatorTorus_general` and
   `not_abstract_literal_conj_freePropagatorTorus_zeroMean`.
3. **Lemma 4.2**: See `README.md#formalization-notes` and
   `not_lemma_gs_restricted_index` (`Orthogonalization.lean`).
-/

public section

open Filter MeasureTheory Topology
open scoped ComplexConjugate InnerProductSpace Matrix Real
open scoped Papers.arxiv_2404_06999

namespace Papers.arxiv_2404_06999

/-! ### 1. Theorem 1: unitary conjugation (`\label{M0}`–`\label{Mc}`) -/

/-- **Theorem 1 (`\label{theo:mono}`, `\label{M0}`–`\label{Mc}`)**:
Suppose $V \in C^{\alpha,\beta,2}$ with $\alpha > 2$ and zero spatial mean ($v_0(t) \equiv 0$),
and $h > 0$. Then $\mathcal{M}$ on $\ell^2(\mathbb{Z}, \mathbb{C})$ is unitarily conjugated by
$S = e^{-G}$ to $\mathcal{M}^{(0)} + \mathcal{M}^{(d)} + \mathcal{M}^{(c)}$, with
$\mathcal{M}^{(0)}_{jk} = \delta_{jk} e^{\frac{2\pi}{ih} k^2}$,
$\mathcal{M}^{(d)}_{jk} = \delta_{-jk} \frac{e^{\frac{2\pi}{ih} k^2}}{ih}
\int_0^{2\pi} v_{-2k}(\tau)\,d\tau$ (for $j, k \in \mathbb{Z}$), and $\mathcal{M}^{(c)}$ compact
satisfying. -/
theorem monodromySeq_unitary_conj_decomp
    {V : AddCircle (2 * Real.pi) → ℝ → ℝ} {α γ : ℕ} {β c_v : ℝ}
    (hV : IsSmoothPotential V α γ β c_v) (hmean : HasZeroSpatialMean V)
    (hα : 2 < α) (hγ : 2 ≤ γ) {h : ℝ} (hh : 0 < h) :
    ∃ (S : SeqL2 →L[ℂ] SeqL2) (M_c : SeqL2 →L[ℂ] SeqL2),
      S ∈ unitary (SeqL2 →L[ℂ] SeqL2) ∧
      IsCompactOperator M_c ∧
      (ContinuousLinearMap.adjoint S).comp
        ((monodromySeq V hV (Nat.le_of_lt hα) h).comp S) =
        monodromyM0 h + monodromyMd V hV h + M_c ∧
      ∀ j k : ℤ,
        ‖seqMatrixEntry M_c j k‖ ≤
          conjRemConst c_v h α (monodromyRemConst c_v h α) * Real.exp (-β * |(j - k : ℝ)|) /
            (japaneseBracket j * japaneseBracket k * (japaneseBracket (j - k)) ^ (α - 1)) := by
  have hα2 : 2 ≤ α := Nat.le_of_lt hα
  have hα3 : 3 ≤ α := hα
  let S : SeqL2 →L[ℂ] SeqL2 := homologicalUnitary V hV hα2
  let M : SeqL2 →L[ℂ] SeqL2 := monodromySeq V hV hα2 h
  let M_c : SeqL2 →L[ℂ] SeqL2 :=
    (ContinuousLinearMap.adjoint S).comp (M.comp S) - monodromyM0 h - monodromyMd V hV h
  have h_rem := norm_seqMatrixEntry_conj_sub_le hV hh hα M
    (norm_seqMatrixEntry_monodromyRem_le hV hmean hα3 hγ hh)
  have hC : 0 ≤ conjRemConst c_v h α (monodromyRemConst c_v h α) := by
    have h0 := h_rem 0 0
    simp only [Int.cast_zero, sub_self, abs_zero, mul_zero, Real.exp_zero, mul_one,
      japaneseBracket_zero, one_pow, div_one] at h0
    exact (norm_nonneg _).trans h0
  refine ⟨S, M_c, homologicalUnitary_mem_unitary V hV hα2,
    isCompactOperator_of_decay_bound hα3 hV.beta_nonneg hC M_c h_rem, ?_, h_rem⟩
  dsimp only [M_c, M]
  abel

private lemma monodromyTorus_conj_fourierConjEquiv_symm
    {V : AddCircle (2 * Real.pi) → ℝ → ℝ} {α γ : ℕ} {β c_v : ℝ}
    (hV : IsSmoothPotential V α γ β c_v) (hα : 2 ≤ α) (h : ℝ)
    (W A C : SeqL2 →L[ℂ] SeqL2)
    (h_conj : (ContinuousLinearMap.adjoint W).comp ((monodromySeq V hV hα h).comp W) = A + C) :
    (ContinuousLinearMap.adjoint (fourierConjEquiv.symm W)).comp
      ((monodromyTorus V hV hα h).comp (fourierConjEquiv.symm W)) =
      fourierConjEquiv.symm A + fourierConjEquiv.symm C := by
  apply fourierConjEquiv.injective
  have h_adj_eq : ContinuousLinearMap.adjoint (fourierConjEquiv.symm W) =
      fourierConjEquiv.symm (ContinuousLinearMap.adjoint W) := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint, ← map_star]
  change fourierConjEquiv
      ((ContinuousLinearMap.adjoint (fourierConjEquiv.symm W)).comp
        ((monodromyTorus V hV hα h).comp (fourierConjEquiv.symm W))) =
    fourierConjEquiv (fourierConjEquiv.symm A + fourierConjEquiv.symm C)
  rw [h_adj_eq, monodromyTorus_def,
    ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def,
    map_mul, map_mul, StarAlgEquiv.apply_symm_apply, StarAlgEquiv.apply_symm_apply,
    StarAlgEquiv.apply_symm_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
    h_conj, map_add, StarAlgEquiv.apply_symm_apply, StarAlgEquiv.apply_symm_apply]

/-- **Theorem 1 on $L^2(\mathbb{R}/2\pi\mathbb{Z})$**:
Under the hypotheses of `monodromySeq_unitary_conj_decomp`, the spatial monodromy operator
$\mathcal{M}_{\mathbb{T}}$ on $L^2(\mathbb{R}/2\pi\mathbb{Z})$ is unitarily conjugated via the
Fourier isomorphism `fourierConjEquiv` to
$\mathcal{F}^{-1} (\mathcal{M}^{(0)} + \mathcal{M}^{(d)}) \mathcal{F} + C_{\mathbb{T}}$, where
$C_{\mathbb{T}}$ is a compact operator on $L^2(\mathbb{R}/2\pi\mathbb{Z})$. -/
theorem monodromyTorus_unitary_conj_decomp
    {V : AddCircle (2 * Real.pi) → ℝ → ℝ} {α γ : ℕ} {β c_v : ℝ}
    (hV : IsSmoothPotential V α γ β c_v) (hmean : HasZeroSpatialMean V)
    (hα : 2 < α) (hγ : 2 ≤ γ) {h : ℝ} (hh : 0 < h) :
    ∃ (U : TorusL2 →L[ℂ] TorusL2) (C_torus : TorusL2 →L[ℂ] TorusL2),
      U ∈ unitary (TorusL2 →L[ℂ] TorusL2) ∧
      IsCompactOperator C_torus ∧
      (ContinuousLinearMap.adjoint U).comp
        ((monodromyTorus V hV (Nat.le_of_lt hα) h).comp U) =
        fourierConjEquiv.symm (monodromyM0 h + monodromyMd V hV h) + C_torus := by
  obtain ⟨S, M_c, hS_unit, hMc_comp, h_conj, _⟩ :=
    monodromySeq_unitary_conj_decomp hV hmean hα hγ hh
  let U : TorusL2 →L[ℂ] TorusL2 := fourierConjEquiv.symm S
  let C_torus : TorusL2 →L[ℂ] TorusL2 := fourierConjEquiv.symm M_c
  have hU_unit : U ∈ unitary (TorusL2 →L[ℂ] TorusL2) := by
    rw [← fourierConjEquiv_mem_unitary_iff]
    simpa [U] using hS_unit
  have hC_comp : IsCompactOperator C_torus := by
    rw [← isCompactOperator_fourierConjEquiv_iff]
    simpa [C_torus] using hMc_comp
  exact ⟨U, C_torus, hU_unit, hC_comp,
    monodromyTorus_conj_fourierConjEquiv_symm hV (Nat.le_of_lt hα) h S _ M_c h_conj⟩

/-- **Remark 3 + Theorem 1 for arbitrary smooth potentials**:
For any smooth potential $V \in C^{\alpha,\beta,\gamma}$ ($\alpha > 2, \gamma \ge 2, h > 0$)
without assuming $v_0(t) \equiv 0$, subtracting the spatial mean $v_0(t)$ reduces $\mathcal{M}(V)$
to $e^{\frac{2\pi v_{00}}{ih}} \mathcal{M}(V - v_0)$, which is unitarily conjugated to
$e^{\frac{2\pi v_{00}}{ih}} (\mathcal{M}^{(0)} + \mathcal{M}^{(d)}(V - v_0) + \mathcal{M}^{(c)})$
with $\mathcal{M}^{(c)}$ compact and obeying. -/
theorem monodromySeq_general_unitary_conj
    {V : AddCircle (2 * Real.pi) → ℝ → ℝ} {α γ : ℕ} {β c_v : ℝ}
    (hV : IsSmoothPotential V α γ β c_v)
    (hα : 2 < α) (hγ : 2 ≤ γ) {h : ℝ} (hh : 0 < h) :
    let V₀ := zeroMeanPotential V
    let hV₀ := isSmoothPotential_zeroMeanPotential V hV
    ∃ (S : SeqL2 →L[ℂ] SeqL2) (M_c : SeqL2 →L[ℂ] SeqL2),
      S ∈ unitary (SeqL2 →L[ℂ] SeqL2) ∧
      IsCompactOperator M_c ∧
      (ContinuousLinearMap.adjoint S).comp
        ((monodromySeq V hV (Nat.le_of_lt hα) h).comp S) =
        Complex.exp ((2 * Real.pi * spaceTimeMean V : ℂ) / (Complex.I * (h : ℂ))) •
          (monodromyM0 h + monodromyMd V₀ hV₀ h + M_c) ∧
      ∀ j k : ℤ,
        ‖seqMatrixEntry M_c j k‖ ≤
          conjRemConst c_v h α (monodromyRemConst c_v h α) *
            Real.exp (-β * |(j - k : ℝ)|) /
            (japaneseBracket j * japaneseBracket k * (japaneseBracket (j - k)) ^ (α - 1)) := by
  intro V₀ hV₀
  obtain ⟨S, M_c, hS_unit, hMc_comp, h_conj, h_rem⟩ :=
    monodromySeq_unitary_conj_decomp hV₀ (hasZeroSpatialMean_zeroMeanPotential V hV) hα hγ hh
  refine ⟨S, M_c, hS_unit, hMc_comp, ?_, h_rem⟩
  rw [monodromySeq_zeroMeanPotential V hV (Nat.le_of_lt hα) h,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, h_conj]

/-- **Remark 3 + Theorem 1 on $L^2(\mathbb{R}/2\pi\mathbb{Z})$**:
For any smooth potential $V \in C^{\alpha,\beta,\gamma}$ ($\alpha > 2, \gamma \ge 2, h > 0$)
without assuming zero spatial mean, the spatial monodromy operator $\mathcal{M}_{\mathbb{T}}$ is
unitarily conjugated to
$e^{\frac{2\pi v_{00}}{ih}} \bigl(\mathcal{F}^{-1}(\mathcal{M}^{(0)} +
\mathcal{M}^{(d)}(V - v_0))\mathcal{F} + C_{\mathbb{T}}\bigr)$ with $C_{\mathbb{T}}$ compact. -/
theorem monodromyTorus_general_unitary_conj
    {V : AddCircle (2 * Real.pi) → ℝ → ℝ} {α γ : ℕ} {β c_v : ℝ}
    (hV : IsSmoothPotential V α γ β c_v)
    (hα : 2 < α) (hγ : 2 ≤ γ) {h : ℝ} (hh : 0 < h) :
    let V₀ := zeroMeanPotential V
    let hV₀ := isSmoothPotential_zeroMeanPotential V hV
    ∃ (U : TorusL2 →L[ℂ] TorusL2) (C_torus : TorusL2 →L[ℂ] TorusL2),
      U ∈ unitary (TorusL2 →L[ℂ] TorusL2) ∧
      IsCompactOperator C_torus ∧
      (ContinuousLinearMap.adjoint U).comp
        ((monodromyTorus V hV (Nat.le_of_lt hα) h).comp U) =
        Complex.exp ((2 * Real.pi * spaceTimeMean V : ℂ) / (Complex.I * (h : ℂ))) •
          (fourierConjEquiv.symm (monodromyM0 h + monodromyMd V₀ hV₀ h) + C_torus) := by
  intro V₀ hV₀
  obtain ⟨S, M_c, hS_unit, hMc_comp, h_conj, _⟩ :=
    monodromySeq_general_unitary_conj hV hα hγ hh
  let U : TorusL2 →L[ℂ] TorusL2 := fourierConjEquiv.symm S
  let C_torus : TorusL2 →L[ℂ] TorusL2 := fourierConjEquiv.symm M_c
  have hU_unit : U ∈ unitary (TorusL2 →L[ℂ] TorusL2) := by
    rw [← fourierConjEquiv_mem_unitary_iff]
    simpa [U] using hS_unit
  have hC_comp : IsCompactOperator C_torus := by
    rw [← isCompactOperator_fourierConjEquiv_iff]
    simpa [C_torus] using hMc_comp
  refine ⟨U, C_torus, hU_unit, hC_comp, ?_⟩
  apply fourierConjEquiv.injective
  have h_adj_eq : ContinuousLinearMap.adjoint U =
      fourierConjEquiv.symm (ContinuousLinearMap.adjoint S) := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint, ← map_star]
  change fourierConjEquiv
      ((ContinuousLinearMap.adjoint U).comp
        ((monodromyTorus V hV (Nat.le_of_lt hα) h).comp U)) =
    fourierConjEquiv
      (Complex.exp ((2 * Real.pi * spaceTimeMean V : ℂ) / (Complex.I * (h : ℂ))) •
        (fourierConjEquiv.symm (monodromyM0 h + monodromyMd V₀ hV₀ h) + C_torus))
  rw [h_adj_eq, monodromyTorus_def,
    ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def,
    map_mul, map_mul, StarAlgEquiv.apply_symm_apply, StarAlgEquiv.apply_symm_apply,
    StarAlgEquiv.apply_symm_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
    h_conj, map_smul, map_add, StarAlgEquiv.apply_symm_apply, StarAlgEquiv.apply_symm_apply]

/-! ### 2. Theorem 2: approximate diagonalization -/

/-- **Theorem 2 (`\label{theo:mono1}`, `\label{tildeM}`–`\label{tildeMc}`)**:
Suppose $V \in C^{\alpha,\beta,2}$ with $\alpha > 2$ and zero spatial mean, and $h > 0$. Let
$c = \mathrm{conjRemConst}(c_v, h, \alpha, c_{\mathcal{M}}(c_v, h, \alpha))$ and
$N_0 = \mathrm{blockApproxThreshold}(c, \alpha)$. Then for every $N \ge N_0$, the monodromy
operator $\mathcal{M}$ is unitarily conjugated by $\mathcal{W} = S \hat{\mathcal{U}}$ to
$\tilde{\mathcal{M}}^{(0)} + \tilde{\mathcal{M}}^{(d)} + \tilde{\mathcal{M}}^{(c)}$, where:
* $\tilde{\mathcal{M}}^{(0)}_{jk} = d_j \delta_{jk}$ with $|d_j| = 1$ and
  $d_k = e^{\frac{2\pi}{ih} k^2}$ for all $|k| > N$;
* $\tilde{\mathcal{M}}^{(d)}$ vanishes on $-N \le j, k \le N$ and equals $\mathcal{M}^{(d)}$
  outside;
* $\tilde{\mathcal{M}}^{(c)}$ satisfies the four-regime decay estimate with
  constant $\tilde c = \mathrm{tildeMcConst}(c_v, h, c, \alpha)$;
* $\tilde{\mathcal{M}}^{(c)}$ and $\tilde{\mathcal{M}}^{(d)} + \tilde{\mathcal{M}}^{(c)}$ are
  compact operators on $\ell^2(\mathbb{Z}, \mathbb{C})$ with
  $\|\tilde{\mathcal{M}}^{(d)} + \tilde{\mathcal{M}}^{(c)}\| = O((N + 1)^{-1/2})$. -/
theorem monodromySeq_approx_diagonalization
    {V : AddCircle (2 * Real.pi) → ℝ → ℝ} {α γ : ℕ} {β c_v : ℝ}
    (hV : IsSmoothPotential V α γ β c_v) (hmean : HasZeroSpatialMean V)
    (hα : 2 < α) (hγ : 2 ≤ γ) {h : ℝ} (hh : 0 < h)
    {N : ℕ} (hN : blockApproxThreshold
      (conjRemConst c_v h α (monodromyRemConst c_v h α)) α ≤ N) :
    let c := conjRemConst c_v h α (monodromyRemConst c_v h α)
    let c_tilde := tildeMcConst c_v h c α
    ∃ (W : SeqL2 →L[ℂ] SeqL2) (d : ℤ → ℂ) (hd : ∀ j : ℤ, ‖d j‖ = 1)
      (tildeMc : SeqL2 →L[ℂ] SeqL2),
      W ∈ unitary (SeqL2 →L[ℂ] SeqL2) ∧
      (∀ k : ℤ, (N : ℤ) < |k| →
        d k = Complex.exp (((2 * Real.pi : ℂ) * (k : ℂ) ^ 2) / (Complex.I * (h : ℂ)))) ∧
      (ContinuousLinearMap.adjoint W).comp
        ((monodromySeq V hV (Nat.le_of_lt hα) h).comp W) =
        tildeM0 d hd + tildeMd V hV h N + tildeMc ∧
      IsCompactOperator tildeMc ∧
      IsCompactOperator (tildeMd V hV h N + tildeMc) ∧
      ‖tildeMd V hV h N + tildeMc‖ ≤
        ((4 * Real.pi * c_v / h) * Real.sqrt (convConst 2) +
          c_tilde * Real.sqrt (4 + 4 * convConst 2 + (convConst (3 / 2)) ^ 2)) /
          Real.sqrt (N + 1 : ℝ) ∧
      ∀ j k : ℤ,
        (((N : ℤ) < |j| ∧ (N : ℤ) < |k|) →
          ‖seqMatrixEntry tildeMc j k‖ ≤
            c_tilde * Real.exp (-β * |(j - k : ℝ)|) /
              (japaneseBracket j * japaneseBracket k * (japaneseBracket (j - k)) ^ (α - 1))) ∧
        ((|k| ≤ (N : ℤ) ∧ (N : ℤ) < |j|) →
          ‖seqMatrixEntry tildeMc j k‖ ≤
            c_tilde * Real.exp (-β * (|(j : ℝ)| - (N : ℝ))) / (japaneseBracket j) ^ 2) ∧
        ((|j| ≤ (N : ℤ) ∧ (N : ℤ) < |k|) →
          ‖seqMatrixEntry tildeMc j k‖ ≤
            c_tilde * Real.exp (-β * (|(k : ℝ)| - (N : ℝ))) / (japaneseBracket k) ^ 2) ∧
        ((|j| ≤ (N : ℤ) ∧ |k| ≤ (N : ℤ)) →
          ‖seqMatrixEntry tildeMc j k‖ ≤ c_tilde / (N + 1 : ℝ) ^ 2) := by
  intro c c_tilde
  have hα3 : 3 ≤ α := hα
  obtain ⟨S, M_c, hS_unit, _, h_conj1, h_rem1⟩ :=
    monodromySeq_unitary_conj_decomp hV hmean hα hγ hh
  let N_op : SeqL2 →L[ℂ] SeqL2 :=
    (ContinuousLinearMap.adjoint S).comp
      ((monodromySeq V hV (Nat.le_of_lt hα) h).comp S)
  have hN_unit : N_op ∈ unitary (SeqL2 →L[ℂ] SeqL2) := by
    have hS_star : ContinuousLinearMap.adjoint S ∈ unitary (SeqL2 →L[ℂ] SeqL2) := by
      rw [← ContinuousLinearMap.star_eq_adjoint]
      exact Unitary.star_mem hS_unit
    have hM_unit := monodromySeq_mem_unitary V hV (Nat.le_of_lt hα) h
    have h1 := Submonoid.mul_mem (unitary _) hS_star
      (Submonoid.mul_mem (unitary _) hM_unit hS_unit)
    simpa only [N_op, ContinuousLinearMap.mul_def] using h1
  have hN_rem : ∀ j k : ℤ,
      ‖seqMatrixEntry (N_op - monodromyM0 h - monodromyMd V hV h) j k‖ ≤
        c * Real.exp (-β * |(j - k : ℝ)|) /
          (japaneseBracket j * japaneseBracket k * (japaneseBracket (j - k)) ^ (α - 1)) := by
    intro j k
    have heq : N_op - monodromyM0 h - monodromyMd V hV h = M_c := by
      dsimp only [N_op]; rw [h_conj1]; abel
    rw [heq]; exact h_rem1 j k
  have hc : 0 ≤ c := by
    have h0 := hN_rem 0 0
    simp only [Int.cast_zero, sub_self, abs_zero, mul_zero, Real.exp_zero, mul_one,
      japaneseBracket_zero, one_pow, div_one] at h0
    exact (norm_nonneg _).trans h0
  obtain ⟨U_hat_op, d, hd, hU_unit, hd_outer, h_four⟩ :=
    exists_unitary_approx_diag_decomp hV hh hα3 hc N_op hN_unit hN_rem hN
  let W : SeqL2 →L[ℂ] SeqL2 := S.comp U_hat_op
  let tildeMc : SeqL2 →L[ℂ] SeqL2 :=
    (ContinuousLinearMap.adjoint U_hat_op).comp (N_op.comp U_hat_op) -
      tildeM0 d hd - tildeMd V hV h N
  have hW_unit : W ∈ unitary (SeqL2 →L[ℂ] SeqL2) := by
    simpa only [W, ContinuousLinearMap.mul_def] using
      Submonoid.mul_mem (unitary _) hS_unit hU_unit
  have h_conj2 : (ContinuousLinearMap.adjoint W).comp
      ((monodromySeq V hV (Nat.le_of_lt hα) h).comp W) =
      tildeM0 d hd + tildeMd V hV h N + tildeMc := by
    have hadj_W : ContinuousLinearMap.adjoint W =
        (ContinuousLinearMap.adjoint U_hat_op).comp (ContinuousLinearMap.adjoint S) := by
      dsimp only [W]
      rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.star_eq_adjoint, star_mul,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.mul_def]
    have h_assoc : (ContinuousLinearMap.adjoint W).comp
        ((monodromySeq V hV (Nat.le_of_lt hα) h).comp W) =
        (ContinuousLinearMap.adjoint U_hat_op).comp (N_op.comp U_hat_op) := by
      rw [hadj_W]
      dsimp only [W, N_op]
      simp only [ContinuousLinearMap.comp_assoc]
    rw [h_assoc]
    dsimp only [tildeMc]
    abel
  have hc_tilde : 0 ≤ c_tilde := tildeMcConst_nonneg hV.cv_nonneg hh hc α
  obtain ⟨hMc_comp, hMc_norm⟩ :=
    isCompactOperator_and_norm_le_of_four_regime hα3 hV.beta_nonneg hc_tilde N tildeMc h_four
  obtain ⟨hMd_comp, hMd_norm⟩ :=
    isCompactOperator_and_norm_tildeMd_le hV hα3 hh N
  refine ⟨W, d, hd, tildeMc, hW_unit, hd_outer, h_conj2,
    hMc_comp, hMd_comp.add hMc_comp, ?_, h_four⟩
  calc
    ‖tildeMd V hV h N + tildeMc‖ ≤ ‖tildeMd V hV h N‖ + ‖tildeMc‖ := norm_add_le _ _
    _ ≤ (4 * Real.pi * c_v / h) * Real.sqrt (convConst 2) / Real.sqrt (N + 1 : ℝ) +
          c_tilde * Real.sqrt (4 + 4 * convConst 2 + (convConst (3 / 2)) ^ 2) /
            Real.sqrt (N + 1 : ℝ) := add_le_add hMd_norm hMc_norm
    _ = ((4 * Real.pi * c_v / h) * Real.sqrt (convConst 2) +
          c_tilde * Real.sqrt (4 + 4 * convConst 2 + (convConst (3 / 2)) ^ 2)) /
          Real.sqrt (N + 1 : ℝ) := by ring

/-- **Quantum Floquet Theorem on $\ell^2(\mathbb{Z}, \mathbb{C})$ (Abstract & Section 1)**:
For any smooth zero-mean potential $V \in C^{\alpha,\beta,2}$ ($\alpha > 2$), $h > 0$, and any
$\varepsilon > 0$, the monodromy operator $\mathcal{M}$ is unitarily conjugated to $D + C$, where
$D$ is diagonal with unimodular entries agreeing with $e^{\frac{2\pi}{ih} k^2}$ for all
sufficiently large $|k|$, and $C$ is a compact operator with $\|C\| < \varepsilon$. -/
theorem monodromySeq_unitary_conj_diag_add_compact_small
    {V : AddCircle (2 * Real.pi) → ℝ → ℝ} {α γ : ℕ} {β c_v : ℝ}
    (hV : IsSmoothPotential V α γ β c_v) (hmean : HasZeroSpatialMean V)
    (hα : 2 < α) (hγ : 2 ≤ γ) {h : ℝ} (hh : 0 < h)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (W : SeqL2 →L[ℂ] SeqL2) (d : ℤ → ℂ) (hd : ∀ j : ℤ, ‖d j‖ = 1)
      (N : ℕ) (C : SeqL2 →L[ℂ] SeqL2),
      W ∈ unitary (SeqL2 →L[ℂ] SeqL2) ∧
      (∀ k : ℤ, (N : ℤ) < |k| →
        d k = Complex.exp (((2 * Real.pi : ℂ) * (k : ℂ) ^ 2) / (Complex.I * (h : ℂ)))) ∧
      IsCompactOperator C ∧
      ‖C‖ < ε ∧
      (ContinuousLinearMap.adjoint W).comp
        ((monodromySeq V hV (Nat.le_of_lt hα) h).comp W) =
        tildeM0 d hd + C := by
  let c := conjRemConst c_v h α (monodromyRemConst c_v h α)
  let c_tilde := tildeMcConst c_v h c α
  let K : ℝ := (4 * Real.pi * c_v / h) * Real.sqrt (convConst 2) +
    c_tilde * Real.sqrt (4 + 4 * convConst 2 + (convConst (3 / 2)) ^ 2)
  let N₀ := blockApproxThreshold c α
  let N := max N₀ (Nat.ceil ((K / ε) ^ 2))
  have hN : N₀ ≤ N := le_max_left _ _
  obtain ⟨W, d, hd, tildeMc, hW_unit, hd_outer, h_conj, _, hC_comp, hC_norm, _⟩ :=
    monodromySeq_approx_diagonalization hV hmean hα hγ hh hN
  refine ⟨W, d, hd, N, tildeMd V hV h N + tildeMc, hW_unit, hd_outer, hC_comp, ?_, ?_⟩
  · have hK_nn : 0 ≤ K := by
      have h_rem := norm_seqMatrixEntry_conj_sub_le hV hh hα
        (monodromySeq V hV (Nat.le_of_lt hα) h)
        (norm_seqMatrixEntry_monodromyRem_le hV hmean hα hγ hh) 0 0
      simp only [Int.cast_zero, sub_self, abs_zero, mul_zero, Real.exp_zero, mul_one,
        japaneseBracket_zero, one_pow, div_one] at h_rem
      have hc_nn : 0 ≤ c := (norm_nonneg _).trans h_rem
      have hct_nn : 0 ≤ c_tilde := tildeMcConst_nonneg hV.cv_nonneg hh hc_nn α
      dsimp only [K]
      have hpi := Real.pi_pos.le
      have hcv := hV.cv_nonneg
      positivity
    have hN_ge : ((K / ε) ^ 2 : ℝ) < (N + 1 : ℝ) := by
      have hceil : ((K / ε) ^ 2 : ℝ) ≤ (Nat.ceil ((K / ε) ^ 2) : ℝ) := Nat.le_ceil _
      have hmax : (Nat.ceil ((K / ε) ^ 2) : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_right _ _
      linarith
    have hsqrt_gt : K / ε < Real.sqrt (N + 1 : ℝ) := by
      rw [← Real.sqrt_sq (div_nonneg hK_nn hε.le)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hN_ge
    refine lt_of_le_of_lt hC_norm ?_
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by positivity))]
    calc
      K = (K / ε) * ε := (div_mul_cancel₀ K hε.ne').symm
      _ < Real.sqrt (N + 1 : ℝ) * ε := mul_lt_mul_of_pos_right hsqrt_gt hε
      _ = ε * Real.sqrt (N + 1 : ℝ) := mul_comm _ _
  · rw [h_conj, add_assoc]

/-- **Quantum Floquet Theorem on $L^2(\mathbb{R}/2\pi\mathbb{Z})$ (Abstract)**:
Under the hypotheses of `monodromySeq_unitary_conj_diag_add_compact_small`, for every
$\varepsilon > 0$ the monodromy operator $\mathcal{M}_{\mathbb{T}} = W(2\pi)$ on
$L^2(\mathbb{R}/2\pi\mathbb{Z})$ is unitarily conjugated to
$\exp\bigl(-\frac{2\pi}{ih}\partial_x^2\bigr) + C_{\mathbb{T}}$ up to a finite-rank diagonal
unitary phase adjustment, where $C_{\mathbb{T}}$ is a compact operator with
$\|C_{\mathbb{T}}\| < \varepsilon$. -/
theorem monodromyTorus_unitary_conj_diag_add_compact_small
    {V : AddCircle (2 * Real.pi) → ℝ → ℝ} {α γ : ℕ} {β c_v : ℝ}
    (hV : IsSmoothPotential V α γ β c_v) (hmean : HasZeroSpatialMean V)
    (hα : 2 < α) (hγ : 2 ≤ γ) {h : ℝ} (hh : 0 < h)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (U : TorusL2 →L[ℂ] TorusL2) (d : ℤ → ℂ) (hd : ∀ j : ℤ, ‖d j‖ = 1)
      (N : ℕ) (C_torus : TorusL2 →L[ℂ] TorusL2),
      U ∈ unitary (TorusL2 →L[ℂ] TorusL2) ∧
      (∀ k : ℤ, (N : ℤ) < |k| →
        d k = Complex.exp (((2 * Real.pi : ℂ) * (k : ℂ) ^ 2) / (Complex.I * (h : ℂ)))) ∧
      IsCompactOperator C_torus ∧
      ‖C_torus‖ < ε ∧
      (ContinuousLinearMap.adjoint U).comp
        ((monodromyTorus V hV (Nat.le_of_lt hα) h).comp U) =
        fourierConjEquiv.symm (tildeM0 d hd) + C_torus := by
  obtain ⟨W, d, hd, N, C, hW_unit, hd_outer, hC_comp, hC_norm, h_conj⟩ :=
    monodromySeq_unitary_conj_diag_add_compact_small hV hmean hα hγ hh hε
  let U : TorusL2 →L[ℂ] TorusL2 := fourierConjEquiv.symm W
  let C_torus : TorusL2 →L[ℂ] TorusL2 := fourierConjEquiv.symm C
  have hU_unit : U ∈ unitary (TorusL2 →L[ℂ] TorusL2) := by
    rw [← fourierConjEquiv_mem_unitary_iff]
    simpa [U] using hW_unit
  have hC_comp' : IsCompactOperator C_torus := by
    rw [← isCompactOperator_fourierConjEquiv_iff]
    simpa [C_torus] using hC_comp
  have hC_norm' : ‖C_torus‖ < ε := by
    simpa only [C_torus, norm_fourierConjEquiv_symm] using hC_norm
  exact ⟨U, d, hd, N, C_torus, hU_unit, hd_outer, hC_comp', hC_norm',
    monodromyTorus_conj_fourierConjEquiv_symm hV (Nat.le_of_lt hα) h W (tildeM0 d hd) C h_conj⟩

private lemma norm_spaceTimeMean_phase (V : AddCircle (2 * Real.pi) → ℝ → ℝ) (h : ℝ) :
    ‖Complex.exp ((2 * Real.pi * spaceTimeMean V : ℂ) / (Complex.I * (h : ℂ)))‖ = 1 := by
  rw [Complex.norm_exp]
  have hre : (((2 * Real.pi * spaceTimeMean V : ℂ) / (Complex.I * (h : ℂ)))).re = 0 := by
    by_cases hh : h = 0
    · simp [hh]
    · have hhc : (h : ℂ) ≠ 0 := by exact_mod_cast hh
      have heq : ((2 * Real.pi * spaceTimeMean V : ℂ) / (Complex.I * (h : ℂ))) =
          ((-(2 * Real.pi * spaceTimeMean V / h) : ℝ) : ℂ) * Complex.I := by
        push_cast
        field_simp [hhc]
        rw [Complex.I_sq]
        ring
      rw [heq, Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
  rw [hre, Real.exp_zero]

private lemma smul_tildeM0 {φ : ℂ} (hφ : ‖φ‖ = 1) (d₀ : ℤ → ℂ) (hd₀ : ∀ j : ℤ, ‖d₀ j‖ = 1) :
    φ • tildeM0 d₀ hd₀ =
      tildeM0 (fun j ↦ φ * d₀ j) (fun j ↦ by rw [norm_mul, hφ, hd₀ j, one_mul]) := by
  apply ext_seqMatrixEntry; intro j k
  rw [seqMatrixEntry_smul, seqMatrixEntry_tildeM0, seqMatrixEntry_tildeM0]
  split_ifs <;> ring

/-- **Remark 3 + Theorem 2 for arbitrary smooth potentials**:
For any smooth potential $V \in C^{\alpha,\beta,\gamma}$ ($\alpha > 2, \gamma \ge 2, h > 0$)
without assuming zero spatial mean, absorbing the unimodular space-time-mean phase
$\varphi = \exp\bigl(\frac{2\pi v_{00}}{ih}\bigr)$ into the unimodular diagonal sequence $d_j$
yields unitary conjugation of $\mathcal{M}$ on $\ell^2(\mathbb{Z}, \mathbb{C})$ to
$\tilde{\mathcal{M}}^{(0)}(d) + \varphi \tilde{\mathcal{M}}^{(d)}(V - v_0) +
\tilde{\mathcal{M}}^{(c)}$ with $d_k = \exp\bigl(\frac{2\pi(k^2 + v_{00})}{ih}\bigr)$ for
$|k| > N$, compact remainders of operator norm $O((N + 1)^{-1/2})$, and the sharp four-regime
decay estimate with exponent $\beta$. -/
theorem monodromySeq_general_approx_diagonalization
    {V : AddCircle (2 * Real.pi) → ℝ → ℝ} {α γ : ℕ} {β c_v : ℝ}
    (hV : IsSmoothPotential V α γ β c_v)
    (hα : 2 < α) (hγ : 2 ≤ γ) {h : ℝ} (hh : 0 < h)
    {N : ℕ} (hN : blockApproxThreshold
      (conjRemConst c_v h α (monodromyRemConst c_v h α)) α ≤ N) :
    let V₀ := zeroMeanPotential V
    let hV₀ := isSmoothPotential_zeroMeanPotential V hV
    let c := conjRemConst c_v h α (monodromyRemConst c_v h α)
    let c_tilde := tildeMcConst c_v h c α
    let φ : ℂ := Complex.exp ((2 * Real.pi * spaceTimeMean V : ℂ) / (Complex.I * (h : ℂ)))
    ∃ (W : SeqL2 →L[ℂ] SeqL2) (d : ℤ → ℂ) (hd : ∀ j : ℤ, ‖d j‖ = 1)
      (tildeMc : SeqL2 →L[ℂ] SeqL2),
      W ∈ unitary (SeqL2 →L[ℂ] SeqL2) ∧
      (∀ k : ℤ, (N : ℤ) < |k| →
        d k = Complex.exp
          (((2 * Real.pi : ℂ) * ((k : ℂ) ^ 2 + (spaceTimeMean V : ℂ))) /
            (Complex.I * (h : ℂ)))) ∧
      (ContinuousLinearMap.adjoint W).comp
        ((monodromySeq V hV (Nat.le_of_lt hα) h).comp W) =
        tildeM0 d hd + φ • tildeMd V₀ hV₀ h N + tildeMc ∧
      IsCompactOperator tildeMc ∧
      IsCompactOperator (φ • tildeMd V₀ hV₀ h N + tildeMc) ∧
      ‖φ • tildeMd V₀ hV₀ h N + tildeMc‖ ≤
        ((4 * Real.pi * c_v / h) * Real.sqrt (convConst 2) +
          c_tilde * Real.sqrt (4 + 4 * convConst 2 + (convConst (3 / 2)) ^ 2)) /
          Real.sqrt (N + 1 : ℝ) ∧
      ∀ j k : ℤ,
        (((N : ℤ) < |j| ∧ (N : ℤ) < |k|) →
          ‖seqMatrixEntry tildeMc j k‖ ≤
            c_tilde * Real.exp (-β * |(j - k : ℝ)|) /
              (japaneseBracket j * japaneseBracket k * (japaneseBracket (j - k)) ^ (α - 1))) ∧
        ((|k| ≤ (N : ℤ) ∧ (N : ℤ) < |j|) →
          ‖seqMatrixEntry tildeMc j k‖ ≤
            c_tilde * Real.exp (-β * (|(j : ℝ)| - (N : ℝ))) / (japaneseBracket j) ^ 2) ∧
        ((|j| ≤ (N : ℤ) ∧ (N : ℤ) < |k|) →
          ‖seqMatrixEntry tildeMc j k‖ ≤
            c_tilde * Real.exp (-β * (|(k : ℝ)| - (N : ℝ))) / (japaneseBracket k) ^ 2) ∧
        ((|j| ≤ (N : ℤ) ∧ |k| ≤ (N : ℤ)) →
          ‖seqMatrixEntry tildeMc j k‖ ≤ c_tilde / (N + 1 : ℝ) ^ 2) := by
  intro V₀ hV₀ c c_tilde φ
  obtain ⟨W, d₀, hd₀, tildeMc₀, hW_unit, hd₀_outer, h_conj0, hMc0_comp, hSum0_comp,
    hSum0_norm, h_four0⟩ :=
    monodromySeq_approx_diagonalization hV₀ (hasZeroSpatialMean_zeroMeanPotential V hV) hα hγ hh hN
  have hφ : ‖φ‖ = 1 := norm_spaceTimeMean_phase V h
  let d : ℤ → ℂ := fun j ↦ φ * d₀ j
  have hd : ∀ j : ℤ, ‖d j‖ = 1 := fun j ↦ by rw [norm_mul, hφ, hd₀ j, one_mul]
  let tildeMc : SeqL2 →L[ℂ] SeqL2 := φ • tildeMc₀
  have hsum_eq : φ • tildeMd V₀ hV₀ h N + tildeMc = φ • (tildeMd V₀ hV₀ h N + tildeMc₀) :=
    (smul_add φ _ _).symm
  refine ⟨W, d, hd, tildeMc, hW_unit, ?_, ?_, hMc0_comp.smul φ, ?_, ?_, ?_⟩
  · intro k hk
    dsimp only [d, φ]
    rw [hd₀_outer k hk, ← Complex.exp_add]
    congr 1
    ring
  · rw [monodromySeq_zeroMeanPotential V hV (Nat.le_of_lt hα) h,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, h_conj0,
      smul_add, smul_add, smul_tildeM0 hφ d₀ hd₀]
  · rw [hsum_eq]
    exact hSum0_comp.smul φ
  · rw [hsum_eq, norm_smul, hφ, one_mul]
    exact hSum0_norm
  · intro j k
    simpa only [tildeMc, seqMatrixEntry_smul, norm_mul, hφ, one_mul] using h_four0 j k

/-- **Quantum Floquet Theorem on $\ell^2(\mathbb{Z}, \mathbb{C})$ for arbitrary smooth potentials**:
For any smooth potential $V \in C^{\alpha,\beta,\gamma}$ ($\alpha > 2, \gamma \ge 2$), $h > 0$,
and $\varepsilon > 0$ (without assuming zero spatial mean), the monodromy operator $\mathcal{M}$
is unitarily conjugated to $\tilde{\mathcal{M}}^{(0)}(d) + C$, where $d$ has unimodular entries
agreeing with $\exp\bigl(\frac{2\pi(k^2 + v_{00})}{ih}\bigr)$ for $|k| > N$ and $C$ is compact
with $\|C\| < \varepsilon$. -/
theorem monodromySeq_general_unitary_conj_diag_add_compact_small
    {V : AddCircle (2 * Real.pi) → ℝ → ℝ} {α γ : ℕ} {β c_v : ℝ}
    (hV : IsSmoothPotential V α γ β c_v)
    (hα : 2 < α) (hγ : 2 ≤ γ) {h : ℝ} (hh : 0 < h)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (W : SeqL2 →L[ℂ] SeqL2) (d : ℤ → ℂ) (hd : ∀ j : ℤ, ‖d j‖ = 1)
      (N : ℕ) (C : SeqL2 →L[ℂ] SeqL2),
      W ∈ unitary (SeqL2 →L[ℂ] SeqL2) ∧
      (∀ k : ℤ, (N : ℤ) < |k| →
        d k = Complex.exp
          (((2 * Real.pi : ℂ) * ((k : ℂ) ^ 2 + (spaceTimeMean V : ℂ))) /
            (Complex.I * (h : ℂ)))) ∧
      IsCompactOperator C ∧
      ‖C‖ < ε ∧
      (ContinuousLinearMap.adjoint W).comp
        ((monodromySeq V hV (Nat.le_of_lt hα) h).comp W) =
        tildeM0 d hd + C := by
  let V₀ := zeroMeanPotential V
  let hV₀ := isSmoothPotential_zeroMeanPotential V hV
  let φ : ℂ := Complex.exp ((2 * Real.pi * spaceTimeMean V : ℂ) / (Complex.I * (h : ℂ)))
  have hφ : ‖φ‖ = 1 := norm_spaceTimeMean_phase V h
  obtain ⟨W, d₀, hd₀, N, C₀, hW_unit, hd₀_outer, hC₀_comp, hC₀_norm, h_conj0⟩ :=
    monodromySeq_unitary_conj_diag_add_compact_small hV₀ (hasZeroSpatialMean_zeroMeanPotential V hV)
      hα hγ hh hε
  let d : ℤ → ℂ := fun j ↦ φ * d₀ j
  have hd : ∀ j : ℤ, ‖d j‖ = 1 := fun j ↦ by rw [norm_mul, hφ, hd₀ j, one_mul]
  refine ⟨W, d, hd, N, φ • C₀, hW_unit, ?_, hC₀_comp.smul φ, ?_, ?_⟩
  · intro k hk
    dsimp only [d, φ]
    rw [hd₀_outer k hk, ← Complex.exp_add]
    congr 1
    ring
  · rwa [norm_smul, hφ, one_mul]
  · rw [monodromySeq_zeroMeanPotential V hV (Nat.le_of_lt hα) h,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, h_conj0,
      smul_add, smul_tildeM0 hφ d₀ hd₀]

/-- **Quantum Floquet Theorem on $L^2(\mathbb{R}/2\pi\mathbb{Z})$ for arbitrary smooth potentials**:
For any smooth potential $V \in C^{\alpha,\beta,\gamma}$ ($\alpha > 2, \gamma \ge 2$), $h > 0$,
and $\varepsilon > 0$ (without assuming zero spatial mean), the spatial monodromy operator
$\mathcal{M}_{\mathbb{T}} = W(2\pi)$ is unitarily conjugated to
$\mathcal{F}^{-1}\tilde{\mathcal{M}}^{(0)}(d)\mathcal{F} + C_{\mathbb{T}}$, where $|d_j| = 1$ with
$d_k = \exp\bigl(\frac{2\pi(k^2 + v_{00})}{ih}\bigr)$ for $|k| > N$ and $C_{\mathbb{T}}$ is compact
with $\|C_{\mathbb{T}}\| < \varepsilon$. -/
theorem monodromyTorus_general_unitary_conj_diag_add_compact_small
    {V : AddCircle (2 * Real.pi) → ℝ → ℝ} {α γ : ℕ} {β c_v : ℝ}
    (hV : IsSmoothPotential V α γ β c_v)
    (hα : 2 < α) (hγ : 2 ≤ γ) {h : ℝ} (hh : 0 < h)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (U : TorusL2 →L[ℂ] TorusL2) (d : ℤ → ℂ) (hd : ∀ j : ℤ, ‖d j‖ = 1)
      (N : ℕ) (C_torus : TorusL2 →L[ℂ] TorusL2),
      U ∈ unitary (TorusL2 →L[ℂ] TorusL2) ∧
      (∀ k : ℤ, (N : ℤ) < |k| →
        d k = Complex.exp
          (((2 * Real.pi : ℂ) * ((k : ℂ) ^ 2 + (spaceTimeMean V : ℂ))) /
            (Complex.I * (h : ℂ)))) ∧
      IsCompactOperator C_torus ∧
      ‖C_torus‖ < ε ∧
      (ContinuousLinearMap.adjoint U).comp
        ((monodromyTorus V hV (Nat.le_of_lt hα) h).comp U) =
        fourierConjEquiv.symm (tildeM0 d hd) + C_torus := by
  obtain ⟨W, d, hd, N, C, hW_unit, hd_outer, hC_comp, hC_norm, h_conj⟩ :=
    monodromySeq_general_unitary_conj_diag_add_compact_small hV hα hγ hh hε
  let U : TorusL2 →L[ℂ] TorusL2 := fourierConjEquiv.symm W
  let C_torus : TorusL2 →L[ℂ] TorusL2 := fourierConjEquiv.symm C
  have hU_unit : U ∈ unitary (TorusL2 →L[ℂ] TorusL2) := by
    rw [← fourierConjEquiv_mem_unitary_iff]
    simpa [U] using hW_unit
  have hC_comp' : IsCompactOperator C_torus := by
    rw [← isCompactOperator_fourierConjEquiv_iff]
    simpa [C_torus] using hC_comp
  have hC_norm' : ‖C_torus‖ < ε := by
    simpa only [C_torus, norm_fourierConjEquiv_symm] using hC_norm
  exact ⟨U, d, hd, N, C_torus, hU_unit, hd_outer, hC_comp', hC_norm',
    monodromyTorus_conj_fourierConjEquiv_symm hV (Nat.le_of_lt hα) h W (tildeM0 d hd) C h_conj⟩

/-! ### 3. Counterexamples to the literal Abstract wording (`lines 153–155`) -/

section AbstractCounterexamples

private lemma freePropagatorCoeff_one_two_pi (k : ℤ) :
    freePropagatorCoeff 1 (2 * Real.pi) k = 1 := by
  have h1 := congr_arg (fun T ↦ seqMatrixEntry T k k) monodromyM0_one_eq_id
  simpa only [seqMatrixEntry_monodromyM0, ↓reduceIte, seqMatrixEntry_id,
    freePropagatorCoeff_def, Complex.ofReal_mul, Complex.ofReal_ofNat] using h1

private lemma freePropagatorSeq_one_two_pi :
    freePropagatorSeq 1 (2 * Real.pi) = 1 := by
  apply ext_seqMatrixEntry; intro j k
  rw [seqMatrixEntry_freePropagatorSeq, seqMatrixEntry_one]
  split_ifs with hjk
  · subst hjk; exact freePropagatorCoeff_one_two_pi j
  · rfl

/-- At $h = 1$ and $T = 2\pi$, the free Schrödinger propagator
$\exp\bigl(-\frac{2\pi}{i \cdot 1}\partial_x^2\bigr)$ on $L^2(\mathbb{R}/2\pi\mathbb{Z})$ is the
identity operator. -/
theorem freePropagatorTorus_one_two_pi :
    freePropagatorTorus 1 (2 * Real.pi) = 1 := by
  have h : fourierConjEquiv (freePropagatorTorus 1 (2 * Real.pi)) = 1 := by
    apply ext_seqMatrixEntry; intro j k
    have happ : fourierConjEquiv (freePropagatorTorus 1 (2 * Real.pi)) (seqBasis k) =
        (1 : SeqL2 →L[ℂ] SeqL2) (seqBasis k) := by
      rw [fourierConjEquiv_apply, fourierIsometry_symm_seqBasis, freePropagatorTorus_fourierLp,
        freePropagatorCoeff_one_two_pi, one_smul, ← fourierIsometry_symm_seqBasis,
        LinearIsometryEquiv.apply_symm_apply, one_apply_eq_self]
    rw [seqMatrixEntry_def, happ, ← seqMatrixEntry_def]
  exact fourierConjEquiv.injective (h.trans (map_one fourierConjEquiv).symm)

private lemma not_isCompactOperator_id_seqL2 :
    ¬ IsCompactOperator (ContinuousLinearMap.id ℂ SeqL2) := by
  intro hf
  obtain ⟨K, hK, hK0⟩ := hf
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hK0
  let δ : ℝ := r / 2
  have hδ : 0 < δ := half_pos hr
  let u : ℕ → SeqL2 := fun n ↦ (δ : ℂ) • seqBasis (n : ℤ)
  have hu : ∀ n : ℕ, u n ∈ K := fun n ↦ hball <| by
    change dist (u n) 0 < r
    rw [dist_zero_right, norm_smul, Complex.norm_of_nonneg hδ.le, norm_seqBasis, mul_one]
    exact half_lt_self hr
  obtain ⟨x, _, φ, hφ, hlim⟩ := hK.tendsto_subseq hu
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq δ hδ
  have hlt := hN (N + 1) (Nat.le_succ N) N le_rfl
  rw [dist_eq_norm] at hlt
  dsimp only [Function.comp_apply] at hlt
  have hne : (φ (N + 1) : ℤ) ≠ (φ N : ℤ) := by exact_mod_cast (hφ (Nat.lt_succ_self N)).ne'
  have hge : δ ≤ ‖u (φ (N + 1)) - u (φ N)‖ := by
    have h1 := lp.norm_apply_le_norm (p := 2) (by norm_num)
      (u (φ (N + 1)) - u (φ N)) (φ (N + 1) : ℤ)
    have hcoord : (u (φ (N + 1)) - u (φ N)) (φ (N + 1) : ℤ) = (δ : ℂ) := by
      dsimp only [u]
      rw [← inner_seqBasis_left, inner_sub_right, inner_smul_right, inner_smul_right,
        inner_seqBasis, inner_seqBasis]
      simp [hne]
    rwa [hcoord, Complex.norm_of_nonneg hδ.le] at h1
  linarith

private lemma not_isCompactOperator_smul_one_torusL2 {c : ℂ} (hc : c ≠ 0) :
    ¬ IsCompactOperator (c • (1 : TorusL2 →L[ℂ] TorusL2)) := by
  intro hcomp
  have hseq : IsCompactOperator (c • (1 : SeqL2 →L[ℂ] SeqL2)) := by
    have h1 := (isCompactOperator_fourierConjEquiv_iff (c • (1 : TorusL2 →L[ℂ] TorusL2))).mpr hcomp
    simpa only [map_smul, map_one] using h1
  have hfun : (⇑(ContinuousLinearMap.id ℂ SeqL2) : SeqL2 → SeqL2) =
      c⁻¹ • ⇑(c • (1 : SeqL2 →L[ℂ] SeqL2)) := by
    ext x; simp [smul_smul, inv_mul_cancel₀ hc]
  exact not_isCompactOperator_id_seqL2 (hfun ▸ hseq.smul c⁻¹)

private noncomputable def constHalfPotential (_x : AddCircle (2 * Real.pi)) (_t : ℝ) : ℝ := 1 / 2

private lemma main_periodicCGammaNorm_const_le (γ : ℕ) (c : ℂ) :
    periodicCGammaNorm γ (fun _ : ℝ ↦ c) ≤ ‖c‖ := by
  refine periodicCGammaNorm_le_of_forall_le fun r _ t _ ↦ ?_
  cases r with
  | zero => simp [iteratedDeriv_zero]
  | succ m =>
    rw [iteratedDeriv_succ']
    have hdz : deriv (fun _ : ℝ ↦ c) = 0 := by ext s; simp
    rw [hdz]; simp

private lemma spatialFourierCoeff_constHalfPotential (k : ℤ) (t : ℝ) :
    spatialFourierCoeff constHalfPotential k t = if k = 0 then (1 / 2 : ℂ) else 0 := by
  rw [spatialFourierCoeff_def]
  change fourierCoeff (fun _ : AddCircle (2 * Real.pi) ↦ ((1 / 2 : ℝ) : ℂ)) k = _
  rw [fourierCoeff_const, Pi.single_apply]
  split_ifs <;> simp

private lemma isSmoothPotential_constHalfPotential :
    IsSmoothPotential constHalfPotential 3 2 0 (1 / 2) := by
  have hfn (k : ℤ) : spatialFourierCoeff constHalfPotential k =
      if k = 0 then (fun _ : ℝ ↦ (1 / 2 : ℂ)) else 0 := by
    ext t; rw [spatialFourierCoeff_constHalfPotential]; split_ifs <;> rfl
  refine
    { beta_nonneg := le_rfl
      cv_nonneg := by norm_num
      continuous_space := fun _ ↦ continuous_const
      periodic_time := fun _ _ ↦ rfl
      contDiff_fourier := fun k ↦ by rw [hfn k]; split_ifs <;> exact contDiff_const
      fourier_bound := fun k ↦ ?_ }
  rw [hfn k]
  split_ifs with hk
  · subst hk
    simp only [Int.cast_zero, abs_zero, mul_zero, Real.exp_zero, mul_one, japaneseBracket_zero,
      one_pow, div_one]
    exact (main_periodicCGammaNorm_const_le 2 (1 / 2 : ℂ)).trans (by norm_num)
  · refine (main_periodicCGammaNorm_const_le 2 0).trans ?_
    rw [norm_zero]
    exact div_nonneg (by positivity) (japaneseBracket_pow_pos k 3).le

private lemma monodromyTorus_constHalfPotential_one :
    monodromyTorus constHalfPotential isSmoothPotential_constHalfPotential (by omega) 1 = -1 := by
  have hseq : monodromySeq constHalfPotential isSmoothPotential_constHalfPotential (by omega) 1 =
      -1 := by
    ext x₀ : 1
    rw [monodromySeq_def]
    let Φ : ℝ → ℂ := fun τ ↦ Complex.exp ((τ : ℂ) / (2 * Complex.I))
    let u : ℝ → SeqL2 := fun τ ↦ Φ τ • freePropagatorSeq 1 τ x₀
    have hΦ_deriv : ∀ τ : ℝ, HasDerivAt Φ ((1 / (2 * Complex.I)) * Φ τ) τ := fun τ ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) / (2 * Complex.I)) (1 / (2 * Complex.I)) τ := by
        simpa [Complex.ofRealCLM_apply] using
          (Complex.ofRealCLM.hasDerivAt (x := τ)).div_const (2 * Complex.I)
      simpa [Φ, mul_comm] using hlin.cexp
    have hu_cont : Continuous u :=
      (continuous_iff_continuousAt.mpr fun τ ↦ (hΦ_deriv τ).continuousAt).smul
        (continuous_freePropagatorSeq_apply 1 x₀)
    have hu_ode : ∀ (k : ℤ) (t : ℝ),
        HasDerivAt (fun τ : ℝ ↦ (u τ) k)
          (((k : ℂ) ^ 2 * (u t) k +
              ∑' j : ℤ, spatialFourierCoeff constHalfPotential (k - j) t * (u t) j) /
            (Complex.I * (1 : ℂ))) t := fun k t ↦ by
      have hfun : (fun τ : ℝ ↦ (u τ) k) =
          fun τ : ℝ ↦ (Φ τ * freePropagatorCoeff 1 τ k) * x₀ k := by
        ext τ; simp [u, mul_assoc]
      rw [hfun]
      have hprod := ((hΦ_deriv t).fun_mul (hasDerivAt_freePropagatorCoeff 1 t k)).mul_const (x₀ k)
      refine hprod.congr_deriv ?_
      have htsum : (∑' j : ℤ, spatialFourierCoeff constHalfPotential (k - j) t * (u t) j) =
          (1 / 2 : ℂ) * (u t) k := by
        rw [tsum_eq_single k]
        · rw [sub_self, spatialFourierCoeff_constHalfPotential]; simp
        · intro j hj
          have hne : k - j ≠ 0 := sub_ne_zero.mpr (Ne.symm hj)
          rw [spatialFourierCoeff_constHalfPotential]; simp [hne]
      rw [htsum]
      have hcoord : (u t) k = Φ t * (freePropagatorCoeff 1 t k * x₀ k) := by simp [u]
      rw [hcoord]
      simp only [Complex.ofReal_one]
      field_simp [Complex.I_ne_zero]
      ring
    have heq := eq_schrodingerPropagatorSeq_of_hasDerivAt_coord constHalfPotential
      isSmoothPotential_constHalfPotential (by omega) 1 hu_cont hu_ode
      (x₀ := x₀) (by simp [u, Φ]) (2 * Real.pi)
    rw [← heq]
    dsimp only [u, Φ]
    have hexp : ((2 * Real.pi : ℝ) : ℂ) / (2 * Complex.I) = -(Real.pi * Complex.I) := by
      apply mul_right_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero)
      rw [div_mul_cancel₀ _ (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
      push_cast
      calc
        (2 : ℂ) * Real.pi = -((2 : ℂ) * Real.pi * (-1)) := by ring
        _ = -((2 : ℂ) * Real.pi * (Complex.I * Complex.I)) := by rw [Complex.I_mul_I]
        _ = -(↑Real.pi * Complex.I) * (2 * Complex.I) := by ring
    rw [hexp, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one,
      freePropagatorSeq_one_two_pi, one_apply_eq_self, neg_one_smul, neg_apply, one_apply_eq_self]
  rw [monodromyTorus_def, hseq, map_neg, map_one]

/-- **Refutation of the literal Abstract formula for general smooth potentials (`lines 153–155`)**:
For the smooth $2\pi$-periodic potential $V(x, t) \equiv 1/2 \in C^{3, 0, 2}$ at $h = 1$,
$\mathcal{M}_{\mathbb{T}} = -I$ while $\exp\bigl(-\frac{2\pi}{i \cdot 1}\partial_x^2\bigr) = I$,
so for **every** unitary operator $U$ on $L^2(\mathbb{R}/2\pi\mathbb{Z})$ the difference
$U^* \mathcal{M}_{\mathbb{T}} U - \exp\bigl(-\frac{2\pi}{i \cdot 1}\partial_x^2\bigr) = -2I$ is
non-compact and has operator norm $2$. In particular, the literal Abstract statement (without the
Remark 3 space-time-mean phase shift $e^{\frac{2\pi v_{00}}{ih}}$) is false even before imposing
any smallness condition $\|\mathcal{C}\| < \varepsilon$. -/
theorem not_abstract_literal_conj_freePropagatorTorus_general :
    (∃ (V : AddCircle (2 * Real.pi) → ℝ → ℝ) (c_v : ℝ) (hV : IsSmoothPotential V 3 2 0 c_v),
      ∀ U : TorusL2 →L[ℂ] TorusL2, U ∈ unitary (TorusL2 →L[ℂ] TorusL2) →
        ¬ IsCompactOperator
          ((ContinuousLinearMap.adjoint U).comp ((monodromyTorus V hV (by omega) 1).comp U) -
            freePropagatorTorus 1 (2 * Real.pi)) ∧
        ‖(ContinuousLinearMap.adjoint U).comp ((monodromyTorus V hV (by omega) 1).comp U) -
            freePropagatorTorus 1 (2 * Real.pi)‖ = 2) ∧
    ¬ ∀ (V : AddCircle (2 * Real.pi) → ℝ → ℝ) (α γ : ℕ) (β c_v : ℝ)
        (hV : IsSmoothPotential V α γ β c_v) (hα : 2 < α),
        2 ≤ γ → ∀ h : ℝ, 0 < h → ∀ ε : ℝ, 0 < ε →
        ∃ (U C_torus : TorusL2 →L[ℂ] TorusL2),
          U ∈ unitary (TorusL2 →L[ℂ] TorusL2) ∧
          IsCompactOperator C_torus ∧
          ‖C_torus‖ < ε ∧
          (ContinuousLinearMap.adjoint U).comp
            ((monodromyTorus V hV (Nat.le_of_lt hα) h).comp U) =
            freePropagatorTorus h (2 * Real.pi) + C_torus := by
  have hmain : ∀ U : TorusL2 →L[ℂ] TorusL2, U ∈ unitary (TorusL2 →L[ℂ] TorusL2) →
      (ContinuousLinearMap.adjoint U).comp
        ((monodromyTorus constHalfPotential isSmoothPotential_constHalfPotential
          (by omega) 1).comp U) -
        freePropagatorTorus 1 (2 * Real.pi) = (-2 : ℂ) • (1 : TorusL2 →L[ℂ] TorusL2) := by
    intro U hU
    rw [monodromyTorus_constHalfPotential_one, freePropagatorTorus_one_two_pi]
    have hstar : ContinuousLinearMap.adjoint U * U = 1 := by
      simpa only [ContinuousLinearMap.star_eq_adjoint] using (Unitary.mem_iff.mp hU).1
    rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def, neg_one_mul, mul_neg, hstar]
    module
  have hnorm2 : ‖(-2 : ℂ) • (1 : TorusL2 →L[ℂ] TorusL2)‖ = 2 := by
    rw [← norm_fourierConjEquiv, map_smul, map_one, norm_smul]
    have hc2 : ‖(-2 : ℂ)‖ = 2 := by norm_num
    have hone : ‖(1 : SeqL2 →L[ℂ] SeqL2)‖ = 1 := by
      apply le_antisymm
      · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
      · have h1 := (1 : SeqL2 →L[ℂ] SeqL2).le_opNorm (seqBasis 0)
        simpa using h1
    rw [hc2, hone, mul_one]
  refine ⟨⟨constHalfPotential, 1 / 2, isSmoothPotential_constHalfPotential, fun U hU ↦ ?_⟩, ?_⟩
  · rw [hmain U hU]
    exact ⟨not_isCompactOperator_smul_one_torusL2 (by norm_num), hnorm2⟩
  · intro hAll
    obtain ⟨U, C_torus, hU, hC_comp, _, h_eq⟩ :=
      hAll constHalfPotential 3 2 0 (1 / 2) isSmoothPotential_constHalfPotential
        (by omega) le_rfl 1 zero_lt_one 1 zero_lt_one
    have hC_eq : C_torus =
        (ContinuousLinearMap.adjoint U).comp
          ((monodromyTorus constHalfPotential isSmoothPotential_constHalfPotential
            (by omega) 1).comp U) -
          freePropagatorTorus 1 (2 * Real.pi) := by
      rw [h_eq]; abel
    rw [hC_eq, hmain U hU] at hC_comp
    exact not_isCompactOperator_smul_one_torusL2 (by norm_num) hC_comp

private noncomputable def resonantCosPotential (m : ℕ) (x : AddCircle (2 * Real.pi)) (_t : ℝ) :
    ℝ :=
  (fourier (2 * (m : ℤ)) x).re / (2 * (m : ℝ) + 1) ^ 3

private lemma main_complex_re_eq (z : ℂ) : (z.re : ℂ) = (z + conj z) / 2 := by
  apply Complex.ext <;> simp

private lemma resonantCosPotential_ofReal (m : ℕ) (x : AddCircle (2 * Real.pi)) (t : ℝ) :
    (resonantCosPotential m x t : ℂ) =
      ((1 / (2 * (2 * (m : ℝ) + 1) ^ 3) : ℝ) : ℂ) • fourier (2 * (m : ℤ)) x +
        ((1 / (2 * (2 * (m : ℝ) + 1) ^ 3) : ℝ) : ℂ) • fourier (-(2 * (m : ℤ))) x := by
  have hden : (((2 * (m : ℝ) + 1) ^ 3 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  simp only [resonantCosPotential, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_one, smul_eq_mul, main_complex_re_eq (fourier (2 * (m : ℤ)) x), ← fourier_neg]
  field_simp [hden]

private lemma spatialFourierCoeff_resonantCosPotential (m : ℕ) (hm : 1 ≤ m) (k : ℤ) (t : ℝ) :
    spatialFourierCoeff (resonantCosPotential m) k t =
      if k = 2 * (m : ℤ) ∨ k = -(2 * (m : ℤ)) then
        ((1 / (2 * (2 * (m : ℝ) + 1) ^ 3) : ℝ) : ℂ)
      else 0 := by
  let a : ℂ := ((1 / (2 * (2 * (m : ℝ) + 1) ^ 3) : ℝ) : ℂ)
  have hfun : (fun x : AddCircle (2 * Real.pi) ↦ (resonantCosPotential m x t : ℂ)) =
      a • ⇑(fourier (T := 2 * Real.pi) (2 * (m : ℤ))) +
        a • ⇑(fourier (T := 2 * Real.pi) (-(2 * (m : ℤ)))) :=
    funext fun x ↦ resonantCosPotential_ofReal m x t
  have hint (n : ℤ) : Integrable (a • ⇑(fourier (T := 2 * Real.pi) n))
      AddCircle.haarAddCircle :=
    (fourier n).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      |>.smul _
  rw [spatialFourierCoeff_def, hfun,
    congr_fun (fourierCoeff.add (hint (2 * (m : ℤ))) (hint (-(2 * (m : ℤ))))) k,
    Pi.add_apply, fourierCoeff.const_smul, fourierCoeff.const_smul, fourierCoeff_fourier,
    fourierCoeff_fourier]
  have hne_pm : (2 * (m : ℤ)) ≠ -(2 * (m : ℤ)) := by omega
  rcases eq_or_ne k (2 * (m : ℤ)) with rfl | hk1
  · simp [Pi.single_eq_same, Pi.single_eq_of_ne hne_pm, a]
  · rcases eq_or_ne k (-(2 * (m : ℤ))) with rfl | hk2
    · simp [Pi.single_eq_same, Pi.single_eq_of_ne hne_pm.symm, a]
    · simp [hk1, hk2, Pi.single_eq_of_ne]

private lemma isSmoothPotential_resonantCosPotential (m : ℕ) (hm : 1 ≤ m) :
    0 < resonantCosPotential m 0 0 ∧
      HasZeroSpatialMean (resonantCosPotential m) ∧
      IsSmoothPotential (resonantCosPotential m) 3 2 0 1 := by
  refine ⟨?_, ?_, ?_⟩
  · have h0 : resonantCosPotential m 0 0 = 1 / (2 * (m : ℝ) + 1) ^ 3 := by
      simp [resonantCosPotential]
    rw [h0]; positivity
  · rw [hasZeroSpatialMean_iff]
    intro t
    rw [spatialFourierCoeff_resonantCosPotential m hm 0 t]
    exact ite_eq_right_iff.mpr fun h ↦ by omega
  · let a : ℂ := ((1 / (2 * (2 * (m : ℝ) + 1) ^ 3) : ℝ) : ℂ)
    have hfn (k : ℤ) : spatialFourierCoeff (resonantCosPotential m) k =
        if k = 2 * (m : ℤ) ∨ k = -(2 * (m : ℤ)) then (fun _ : ℝ ↦ a) else 0 := by
      ext t; rw [spatialFourierCoeff_resonantCosPotential m hm k t]; split_ifs <;> rfl
    refine
      { beta_nonneg := le_rfl
        cv_nonneg := zero_le_one
        continuous_space := fun _ ↦
          (Complex.continuous_re.comp (fourier (2 * (m : ℤ))).continuous).div_const _
        periodic_time := fun _ _ ↦ rfl
        contDiff_fourier := fun k ↦ by rw [hfn k]; split_ifs <;> exact contDiff_const
        fourier_bound := fun k ↦ ?_ }
    rw [hfn k]
    split_ifs with hk
    · have hk_jb : japaneseBracket k = 2 * (m : ℝ) + 1 := by
        rcases hk with rfl | rfl
        · rw [japaneseBracket_def]
          push_cast
          rw [abs_of_nonneg (by positivity)]
        · rw [japaneseBracket_neg, japaneseBracket_def]
          push_cast
          rw [abs_of_nonneg (by positivity)]
      have ha_norm : ‖a‖ = 1 / (2 * (2 * (m : ℝ) + 1) ^ 3) := by
        dsimp only [a]
        rw [Complex.norm_of_nonneg (by positivity)]
      refine (main_periodicCGammaNorm_const_le 2 a).trans ?_
      rw [ha_norm, hk_jb]
      simp only [neg_zero, zero_mul, Real.exp_zero, mul_one]
      have hpos : 0 < (2 * (m : ℝ) + 1) ^ 3 := by positivity
      exact div_le_div_of_nonneg_left zero_le_one hpos (by linarith)
    · refine (main_periodicCGammaNorm_const_le 2 0).trans ?_
      rw [norm_zero]
      exact div_nonneg (by positivity) (japaneseBracket_pow_pos k 3).le

private lemma opNorm_le_conj_unitary (T U : TorusL2 →L[ℂ] TorusL2)
    (hU : U ∈ unitary (TorusL2 →L[ℂ] TorusL2)) :
    ‖T‖ ≤ ‖(ContinuousLinearMap.adjoint U).comp (T.comp U)‖ := by
  have hU_star : ContinuousLinearMap.adjoint U ∈ unitary (TorusL2 →L[ℂ] TorusL2) := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact Unitary.star_mem hU
  have hmul : U.comp (ContinuousLinearMap.adjoint U) = ContinuousLinearMap.id ℂ TorusL2 := by
    simpa only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.one_def] using (Unitary.mem_iff.mp hU).2
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ ?_
  have hf_eq : T f =
      U (((ContinuousLinearMap.adjoint U).comp (T.comp U)) (ContinuousLinearMap.adjoint U f)) := by
    have h1 := DFunLike.congr_fun hmul (T (U (ContinuousLinearMap.adjoint U f)))
    have h2 := DFunLike.congr_fun hmul f
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2 ⊢
    rw [h1, h2]
  calc
    ‖T f‖ = ‖U (((ContinuousLinearMap.adjoint U).comp (T.comp U))
        (ContinuousLinearMap.adjoint U f))‖ := congr_arg norm hf_eq
    _ = ‖((ContinuousLinearMap.adjoint U).comp (T.comp U)) (ContinuousLinearMap.adjoint U f)‖ :=
      ContinuousLinearMap.norm_map_of_mem_unitary hU _
    _ ≤ ‖(ContinuousLinearMap.adjoint U).comp (T.comp U)‖ * ‖ContinuousLinearMap.adjoint U f‖ :=
      ((ContinuousLinearMap.adjoint U).comp (T.comp U)).le_opNorm _
    _ = ‖(ContinuousLinearMap.adjoint U).comp (T.comp U)‖ * ‖f‖ := by
      rw [ContinuousLinearMap.norm_map_of_mem_unitary hU_star f]

/-- **Refutation of the literal Abstract formula even for zero-spatial-mean potentials**:
Even when `HasZeroSpatialMean V` holds (so $v_{00} = 0$), the literal Abstract statement claiming
that $\mathcal{M}_{\mathbb{T}}$ is unitarily conjugated to
$\exp\bigl(-\frac{2\pi}{ih}\partial_x^2\bigr) + \mathcal{C}$ with $\|\mathcal{C}\| < \varepsilon$
for arbitrary $\varepsilon > 0$ is false: at $h = 1$,
$\exp\bigl(-\frac{2\pi}{i \cdot 1}\partial_x^2\bigr) = I$ is central, so
$\|U^* \mathcal{M}_{\mathbb{T}} U - \exp(-\frac{2\pi}{ih}\partial_x^2)\| =
\|\mathcal{M}_{\mathbb{T}} - I\| > 0$ is invariant under all unitary conjugations $U$. Thus the
low-frequency unimodular diagonal adjustment $\tilde{\mathcal{M}}^{(0)}(d)$ in
`monodromyTorus_unitary_conj_diag_add_compact_small` cannot be omitted. -/
theorem not_abstract_literal_conj_freePropagatorTorus_zeroMean :
    (∃ (V : AddCircle (2 * Real.pi) → ℝ → ℝ) (hV : IsSmoothPotential V 3 2 0 1) (ε : ℝ),
      0 < V 0 0 ∧
      HasZeroSpatialMean V ∧
      0 < ε ∧
      ∀ U : TorusL2 →L[ℂ] TorusL2, U ∈ unitary (TorusL2 →L[ℂ] TorusL2) →
        ε < ‖(ContinuousLinearMap.adjoint U).comp ((monodromyTorus V hV (by omega) 1).comp U) -
          freePropagatorTorus 1 (2 * Real.pi)‖) ∧
    ¬ ∀ (V : AddCircle (2 * Real.pi) → ℝ → ℝ) (α γ : ℕ) (β c_v : ℝ)
        (hV : IsSmoothPotential V α γ β c_v),
        HasZeroSpatialMean V →
        ∀ (hα : 2 < α), 2 ≤ γ → ∀ h : ℝ, 0 < h → ∀ ε : ℝ, 0 < ε →
        ∃ (U C_torus : TorusL2 →L[ℂ] TorusL2),
          U ∈ unitary (TorusL2 →L[ℂ] TorusL2) ∧
          IsCompactOperator C_torus ∧
          ‖C_torus‖ < ε ∧
          (ContinuousLinearMap.adjoint U).comp
            ((monodromyTorus V hV (Nat.le_of_lt hα) h).comp U) =
            freePropagatorTorus h (2 * Real.pi) + C_torus := by
  let C₀ : ℝ := conjRemConst 1 1 3 (monodromyRemConst 1 1 3)
  let m : ℕ := Nat.ceil (3 * max C₀ 0 / Real.pi) + 1
  have hm : 1 ≤ m := by omega
  obtain ⟨hV_pos, hmean, hV⟩ := isSmoothPotential_resonantCosPotential m hm
  obtain ⟨S, M_c, hS_unit, _, h_conj, h_rem⟩ :=
    monodromySeq_unitary_conj_decomp hV hmean (by omega : 2 < 3) le_rfl zero_lt_one
  let M_T : TorusL2 →L[ℂ] TorusL2 := monodromyTorus (resonantCosPotential m) hV (by omega) 1
  have hne_one : M_T ≠ 1 := by
    intro heq1
    have hseq1 : monodromySeq (resonantCosPotential m) hV (by omega) 1 = 1 := by
      have h := congr_arg fourierConjEquiv heq1
      simpa only [M_T, monodromyTorus_def, StarAlgEquiv.apply_symm_apply, map_one] using h
    have hS_conj1 : (ContinuousLinearMap.adjoint S).comp
        ((monodromySeq (resonantCosPotential m) hV (by omega) 1).comp S) = 1 := by
      rw [hseq1, ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def, one_mul,
        ← ContinuousLinearMap.star_eq_adjoint]
      exact (Unitary.mem_iff.mp hS_unit).1
    rw [hS_conj1, monodromyM0_one_eq_id, ← ContinuousLinearMap.one_def] at h_conj
    have hzero_sum : monodromyMd (resonantCosPotential m) hV 1 + M_c = 0 := by
      have hsub : (1 + (monodromyMd (resonantCosPotential m) hV 1 + M_c)) - 1 = 1 - 1 := by
        rw [← add_assoc, ← h_conj]
      simpa only [add_sub_cancel_left, sub_self] using hsub
    have hentry_eq : seqMatrixEntry M_c (-(m : ℤ)) (m : ℤ) =
        -seqMatrixEntry (monodromyMd (resonantCosPotential m) hV 1) (-(m : ℤ)) (m : ℤ) := by
      have h0 := congr_arg (fun T ↦ seqMatrixEntry T (-(m : ℤ)) (m : ℤ)) hzero_sum
      rw [seqMatrixEntry_add, seqMatrixEntry_zero] at h0
      linear_combination h0
    have hmd_norm :
        ‖seqMatrixEntry (monodromyMd (resonantCosPotential m) hV 1) (-(m : ℤ)) (m : ℤ)‖ =
          Real.pi / (2 * (m : ℝ) + 1) ^ 3 := by
      rw [seqMatrixEntry_monodromyMd, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      have hconst : ∀ τ : ℝ,
          spatialFourierCoeff (resonantCosPotential m) (-2 * (m : ℤ)) τ =
            ((1 / (2 * (2 * (m : ℝ) + 1) ^ 3) : ℝ) : ℂ) := fun τ ↦ by
        rw [spatialFourierCoeff_resonantCosPotential m hm (-2 * (m : ℤ)) τ]
        exact ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr (by ring)) h
      simp_rw [hconst]
      rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul, norm_mul, norm_div]
      simp only [Complex.ofReal_one, mul_one]
      have hexp_norm : ‖Complex.exp (((2 * Real.pi : ℂ) * ((m : ℤ) : ℂ) ^ 2) / Complex.I)‖ = 1 := by
        have h1 := congr_arg (fun T ↦ ‖seqMatrixEntry T (m : ℤ) (m : ℤ)‖) monodromyM0_one_eq_id
        simpa only [seqMatrixEntry_monodromyM0, ↓reduceIte, Complex.ofReal_one, mul_one,
          seqMatrixEntry_id, norm_one] using h1
      rw [hexp_norm, Complex.norm_I, div_one, one_mul, norm_mul,
        Complex.norm_of_nonneg Real.two_pi_pos.le, Complex.norm_of_nonneg (by positivity)]
      field_simp
    have hmc_norm :
        ‖seqMatrixEntry M_c (-(m : ℤ)) (m : ℤ)‖ = Real.pi / (2 * (m : ℝ) + 1) ^ 3 := by
      rw [hentry_eq, norm_neg, hmd_norm]
    have hmc_le := h_rem (-(m : ℤ)) (m : ℤ)
    have hjb1 : japaneseBracket (-(m : ℤ)) = (m : ℝ) + 1 := by
      rw [japaneseBracket_neg, japaneseBracket_natCast]
    have hjb2 : japaneseBracket (m : ℤ) = (m : ℝ) + 1 := japaneseBracket_natCast m
    have hjb_diff : japaneseBracket (-(m : ℤ) - (m : ℤ)) = 2 * (m : ℝ) + 1 := by
      rw [show (-(m : ℤ) - (m : ℤ)) = -((2 * m : ℕ) : ℤ) by push_cast; ring,
        japaneseBracket_neg, japaneseBracket_natCast]
      push_cast; ring
    rw [hmc_norm, hjb1, hjb2, hjb_diff] at hmc_le
    simp only [neg_zero, zero_mul, Real.exp_zero, mul_one, Nat.reduceSub] at hmc_le
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hraw : Real.pi * (((m : ℝ) + 1) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) ^ 2) ≤
        C₀ * (2 * (m : ℝ) + 1) ^ 3 :=
      (div_le_div_iff₀ (by positivity) (by positivity)).mp hmc_le
    have hmul_le : (Real.pi * ((m : ℝ) + 1) ^ 2) * (2 * (m : ℝ) + 1) ^ 2 ≤
        (C₀ * (2 * (m : ℝ) + 1)) * (2 * (m : ℝ) + 1) ^ 2 := by
      linarith [show (Real.pi * ((m : ℝ) + 1) ^ 2) * (2 * (m : ℝ) + 1) ^ 2 =
          Real.pi * (((m : ℝ) + 1) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) ^ 2) by ring,
        show (C₀ * (2 * (m : ℝ) + 1)) * (2 * (m : ℝ) + 1) ^ 2 =
          C₀ * (2 * (m : ℝ) + 1) ^ 3 by ring]
    have hpi_le : Real.pi * ((m : ℝ) + 1) ^ 2 ≤ C₀ * (2 * (m : ℝ) + 1) :=
      le_of_mul_le_mul_right hmul_le (by positivity)
    have hm_gt : 3 * max C₀ 0 / Real.pi < (m : ℝ) := by
      have hm_eq : (m : ℝ) = (Nat.ceil (3 * max C₀ 0 / Real.pi) : ℝ) + 1 := by
        dsimp only [m]; push_cast; rfl
      linarith [Nat.le_ceil (3 * max C₀ 0 / Real.pi)]
    have h1 : C₀ * (2 * (m : ℝ) + 1) ≤ max C₀ 0 * (3 * ((m : ℝ) + 1)) :=
      (mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (by positivity)).trans
        (mul_le_mul_of_nonneg_left (by linarith) (le_max_right C₀ 0))
    have hpi_m : 3 * max C₀ 0 < Real.pi * ((m : ℝ) + 1) := by
      linarith [(div_lt_iff₀ Real.pi_pos).mp hm_gt,
        mul_lt_mul_of_pos_right (by linarith : (m : ℝ) < (m : ℝ) + 1) Real.pi_pos,
        mul_comm ((m : ℝ) + 1) Real.pi]
    have h2 : (3 * max C₀ 0) * ((m : ℝ) + 1) < (Real.pi * ((m : ℝ) + 1)) * ((m : ℝ) + 1) :=
      mul_lt_mul_of_pos_right hpi_m (by positivity)
    linarith [show max C₀ 0 * (3 * ((m : ℝ) + 1)) = (3 * max C₀ 0) * ((m : ℝ) + 1) by ring,
      show (Real.pi * ((m : ℝ) + 1)) * ((m : ℝ) + 1) = Real.pi * ((m : ℝ) + 1) ^ 2 by ring]
  have hδ_pos : 0 < ‖M_T - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne_one)
  let ε : ℝ := ‖M_T - 1‖ / 2
  have hε : 0 < ε := half_pos hδ_pos
  have hU_gt : ∀ U : TorusL2 →L[ℂ] TorusL2, U ∈ unitary (TorusL2 →L[ℂ] TorusL2) →
      ε < ‖(ContinuousLinearMap.adjoint U).comp (M_T.comp U) -
        freePropagatorTorus 1 (2 * Real.pi)‖ := fun U hU ↦ by
    rw [freePropagatorTorus_one_two_pi]
    have hstar : ContinuousLinearMap.adjoint U * U = 1 := by
      simpa only [ContinuousLinearMap.star_eq_adjoint] using (Unitary.mem_iff.mp hU).1
    have hconj_sub : (ContinuousLinearMap.adjoint U).comp ((M_T - 1).comp U) =
        (ContinuousLinearMap.adjoint U).comp (M_T.comp U) - 1 := by
      simp only [← ContinuousLinearMap.mul_def, sub_mul, one_mul, mul_sub, hstar]
    refine (half_lt_self hδ_pos).trans_le ?_
    simpa only [hconj_sub] using opNorm_le_conj_unitary (M_T - 1) U hU
  refine ⟨⟨resonantCosPotential m, hV, ε, hV_pos, hmean, hε, hU_gt⟩, ?_⟩
  intro hAll
  obtain ⟨U, C_torus, hU, _, hC_lt, h_eq⟩ :=
    hAll (resonantCosPotential m) 3 2 0 1 hV hmean (by omega) le_rfl 1 zero_lt_one ε hε
  have hC_eq : C_torus =
      (ContinuousLinearMap.adjoint U).comp (M_T.comp U) - freePropagatorTorus 1 (2 * Real.pi) := by
    dsimp only [M_T]; rw [h_eq]; abel
  exact not_lt_of_ge (by rw [← hC_eq]; exact hC_lt.le) (hU_gt U hU)

end AbstractCounterexamples

/-! ### 4. Joint non-vacuity and concrete instantiation on $V(x, t) = \cos x$ -/

/-- Non-degenerate benchmark instantiation of Theorems 1 and 2 on the cosine potential
$V(x, t) = \cos x$ ($\alpha = 3, \gamma = 2, \beta = 0, h = 1, \varepsilon = 1/10$):
1. $V(0, 0) = 1$ (non-trivial potential) and $V \in C^{3, 0, 2}$ with zero spatial mean;
2. Theorem 1 conjugates $\mathcal{M}$ to
   $\mathcal{M}^{(0)} + \mathcal{M}^{(d)} + \mathcal{M}^{(c)}$ with compact $\mathcal{M}^{(c)}$;
3. Theorem 2 conjugates $\mathcal{M}_{\mathbb{T}}$ on
   $L^2(\mathbb{R}/2\pi\mathbb{Z})$ to a unimodular diagonal operator plus a compact operator of
   norm strictly less than $1/10$. -/
theorem exampleCosPotential_quantum_floquet :
    exampleCosPotential 0 0 = 1 ∧
    HasZeroSpatialMean exampleCosPotential ∧
    (∃ (S M_c : SeqL2 →L[ℂ] SeqL2),
      S ∈ unitary (SeqL2 →L[ℂ] SeqL2) ∧
      IsCompactOperator M_c ∧
      (ContinuousLinearMap.adjoint S).comp
        ((monodromySeq exampleCosPotential
          (isSmoothPotential_exampleCosPotential 3 2 le_rfl).2 (by omega) 1).comp S) =
        monodromyM0 1 +
          monodromyMd exampleCosPotential
            (isSmoothPotential_exampleCosPotential 3 2 le_rfl).2 1 + M_c) ∧
    (∃ (U : TorusL2 →L[ℂ] TorusL2) (d : ℤ → ℂ) (hd : ∀ j : ℤ, ‖d j‖ = 1)
      (N : ℕ) (C_torus : TorusL2 →L[ℂ] TorusL2),
      U ∈ unitary (TorusL2 →L[ℂ] TorusL2) ∧
      (∀ k : ℤ, (N : ℤ) < |k| →
        d k = Complex.exp (((2 * Real.pi : ℂ) * (k : ℂ) ^ 2) / (Complex.I * (1 : ℂ)))) ∧
      IsCompactOperator C_torus ∧
      ‖C_torus‖ < (1 / 10 : ℝ) ∧
      (ContinuousLinearMap.adjoint U).comp
        ((monodromyTorus exampleCosPotential
          (isSmoothPotential_exampleCosPotential 3 2 le_rfl).2 (by omega) 1).comp U) =
        fourierConjEquiv.symm (tildeM0 d hd) + C_torus) := by
  have hcos := isSmoothPotential_exampleCosPotential 3 2 le_rfl
  have hmean := hasZeroSpatialMean_exampleCosPotential
  obtain ⟨S, M_c, hS_unit, hMc_comp, h_conj1, _⟩ :=
    monodromySeq_unitary_conj_decomp hcos.2 hmean (by omega : 2 < 3) (by omega : 2 ≤ 2)
      zero_lt_one
  refine ⟨hcos.1, hmean, ⟨S, M_c, hS_unit, hMc_comp, h_conj1⟩, ?_⟩
  exact monodromyTorus_unitary_conj_diag_add_compact_small hcos.2 hmean
    (by omega : 2 < 3) (by omega : 2 ≤ 2) zero_lt_one (by norm_num : (0 : ℝ) < 1 / 10)

end Papers.arxiv_2404_06999
