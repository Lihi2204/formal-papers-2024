module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neel Mishra, Bamdev Mishra, Pratik
   Jawanpuria, Pawan Kumar, "A Gauss-Newton Approach for Min-Max Optimization in Generative
   Adversarial Networks", arXiv:2404.07172 (v1), https://arxiv.org/abs/2404.07172. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Flow.InvariantSubmanifold
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.Spectrum

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.Analysis.Normed.Module.Complexification

/-!
# Fixed-Point Convergence Rate and Spectral Radius Bounds

This module formalizes the local convergence and $R$-linear rate theory for $C^1$ fixed-point
iterations $p_{k+1} = F(p_k)$ on finite-dimensional real normed spaces (Ostrowski's theorem),
together with an explicit planar counterexample demonstrating why the unguarded
$\mathcal{O}(|\lambda_{\max}|^k)$ rate claimed in Proposition 1 of `arXiv:2404.07172v1` requires
strictly larger rate constants $r > \rho(F'(\bar{p}))$ in the presence of defective Jordan blocks.

## Main declarations

* `Papers.arxiv_2404_07172.spectralRadiusCLM`: spectral radius $\rho(L)$ of a bounded
  $\mathbb{R}$-linear endomorphism $L \colon E \to E$, defined via complexification, with
  `spectralRadiusCLM_def`, `spectralRadiusCLM_nonneg`, `norm_eigenvalue_le_spectralRadiusCLM`,
  and `spectralRadiusCLM_lt_one_iff`.
* `Papers.arxiv_2404_07172.exists_opNorm_pow_le_of_spectralRadiusCLM_lt`: Gelfand operator-norm
  decay $\|L^k\| \le C r^k$ for every $r > \rho(L)$.
* `Papers.arxiv_2404_07172.exists_ball_mapsTo_and_norm_iterate_sub_le` and
  `Papers.arxiv_2404_07172.exists_open_mapsTo_and_norm_iterate_sub_le`: sharp local $R$-linear
  convergence $\|F^{[k]}(p_0) - \bar{p}\| \le C r^k \|p_0 - \bar{p}\|$ for every
  $r \in (\rho(F'(\bar{p})), 1)$ on small balls around $\bar{p}$ and on adapted forward-invariant
  open neighborhoods $U \subseteq \Omega$.
* `Papers.arxiv_2404_07172.tendsto_iterate_of_isFixedPt_of_eigenvalues_norm_lt_one`: existence
  of a forward-invariant open neighborhood $U \subseteq \Omega$ of $\bar{p}$ on which
  $F^{[k]}(p_0) \to \bar{p}$ and $\|F^{[k]}(p_0) - \bar{p}\| = \mathcal{O}(r^k)$ for all
  $r \in (\rho(F'(\bar{p})), 1)$.
* `Papers.arxiv_2404_07172.jordanDefectMap`,
  `Papers.arxiv_2404_07172.contDiff_jordanDefectMap`,
  `Papers.arxiv_2404_07172.jordanDefectMap_zero`,
  `Papers.arxiv_2404_07172.complexifiedSpectrum_fderiv_jordanDefectMap_zero`,
  `Papers.arxiv_2404_07172.not_isBigO_jordanDefectMap_iterate`,
  `Papers.arxiv_2404_07172.not_exists_ball_mapsTo_self_jordanDefectMap`: planar $2 \times 2$
  Jordan block counterexample at eigenvalue $\lambda_{\max} = 1/2$.

## Source correspondence

* Specification file: `main.tex`
* Section 3, Proposition 1 (`\label{prop:fixedpoint}`, lines
  329–340): `Papers.arxiv_2404_07172.tendsto_iterate_of_isFixedPt_of_eigenvalues_norm_lt_one`,
  `Papers.arxiv_2404_07172.exists_ball_mapsTo_and_norm_iterate_sub_le`, and
  `Papers.arxiv_2404_07172.exists_open_mapsTo_and_norm_iterate_sub_le`.

## Formalization Notes

* In `main.tex` (`arXiv:2404.07172v1`), Proposition 1
  (`\label{prop:fixedpoint}`, lines 329–340) states that when all eigenvalues of $F'(\bar{p})$
  have modulus strictly less than $1$, the error $\|F^{(k)}(p_0) - \bar{p}\|$ is
  $\mathcal{O}(|\lambda_{\max}|^k)$ as $k \to \infty$ without assuming that $F'(\bar{p})$ is
  diagonalizable (semisimple). When $F'(\bar{p})$ has a non-trivial Jordan block of size $m \ge 2$
  at an eigenvalue of modulus $|\lambda_{\max}| \in (0, 1)$, the error decays at rate
  $\Theta(k^{m-1} |\lambda_{\max}|^k)$ and fails to be $\mathcal{O}(|\lambda_{\max}|^k)$
  (`not_isBigO_jordanDefectMap_iterate`), whereas $\mathcal{O}(r^k)$ holds for every
  $r \in (\rho(F'(\bar{p})), 1)$. In addition, when $\|F'(\bar{p})\| \ge 1$ (as for
  `jordanDefectMap`), Euclidean balls $B(\bar{p}, \delta)$ need not be forward-invariant under
  $F$ (`not_exists_ball_mapsTo_self_jordanDefectMap`), so forward-invariance $F(U) \subseteq U$
  holds on an adapted open neighborhood $U$ while small Euclidean balls satisfy
  $F^{[k]}(B(\bar{p}, \delta)) \subseteq \Omega$ for all $k \ge 0$.
-/

@[expose] public section

namespace Papers.arxiv_2404_07172

open Filter Metric Set Topology
open scoped Asymptotics ENNReal NNReal

/-! ### Spectral radius of bounded operators on finite-dimensional real normed spaces -/

section SpectralRadiusDef

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The spectral radius $\rho(L) \in \mathbb{R}$ of a bounded $\mathbb{R}$-linear endomorphism
$L \colon E \to E$, defined via the complexified spectrum of $\mathrm{id}_{\mathbb{C}}
\otimes_{\mathbb{R}} L$. -/
noncomputable def spectralRadiusCLM (L : E →L[ℝ] E) : ℝ :=
  (spectralRadius ℂ ((L : E →ₗ[ℝ] E).baseChange ℂ)).toReal

/-- Definitional equality for `spectralRadiusCLM`. -/
lemma spectralRadiusCLM_def (L : E →L[ℝ] E) :
    spectralRadiusCLM L = (spectralRadius ℂ ((L : E →ₗ[ℝ] E).baseChange ℂ)).toReal :=
  rfl

/-- The spectral radius of a bounded real linear operator is nonnegative. -/
theorem spectralRadiusCLM_nonneg (L : E →L[ℝ] E) : 0 ≤ spectralRadiusCLM L :=
  ENNReal.toReal_nonneg

end SpectralRadiusDef

section SpectralRadius

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma spectrum_complexify_eq (L : E →L[ℝ] E) :
    spectrum ℂ L.complexify = Dynamics.complexifiedSpectrum (L : E →ₗ[ℝ] E) := by
  have : CompleteSpace (TauCeti.Complexification E) :=
    TauCeti.Complexification.instCompleteSpace
  rw [ContinuousLinearMap.spectrum_eq, Dynamics.complexifiedSpectrum_def]
  let e := TauCeti.tensorEquivComplexification E
  have hconj : e.conjAlgEquiv ℂ ((L : E →ₗ[ℝ] E).baseChange ℂ) =
      (L.complexify : Module.End ℂ (TauCeti.Complexification E)) := by
    apply LinearMap.ext
    intro z
    rw [LinearEquiv.conjAlgEquiv_apply]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    dsimp only [e]
    rw [TauCeti.tensorEquivComplexification_baseChange,
      (TauCeti.tensorEquivComplexification E).apply_symm_apply]
    rfl
  rw [← hconj, AlgEquiv.spectrum_eq]

private lemma spectralRadius_complexify_eq (L : E →L[ℝ] E) :
    spectralRadius ℂ L.complexify = spectralRadius ℂ ((L : E →ₗ[ℝ] E).baseChange ℂ) := by
  simp only [spectralRadius_eq_of_unital, spectrum_complexify_eq,
    Dynamics.complexifiedSpectrum_def]

private lemma spectralRadius_baseChange_ne_top (L : E →L[ℝ] E) :
    spectralRadius ℂ ((L : E →ₗ[ℝ] E).baseChange ℂ) ≠ ⊤ := by
  have : CompleteSpace (TauCeti.Complexification E) :=
    TauCeti.Complexification.instCompleteSpace
  rw [← spectralRadius_complexify_eq]
  have hle : spectralRadius ℂ L.complexify ≤
      ((‖L.complexify‖₊ * ‖(1 : TauCeti.Complexification E →L[ℂ]
        TauCeti.Complexification E)‖₊ : ℝ≥0) : ℝ≥0∞) := by
    rw [spectralRadius_eq_of_unital]
    refine iSup₂_le fun k hk ↦ ?_
    exact_mod_cast spectrum.norm_le_norm_mul_of_mem hk
  exact ne_top_of_le_ne_top ENNReal.coe_ne_top hle

/-- Every complexified eigenvalue of a bounded real operator has modulus at most its spectral
radius. -/
theorem norm_eigenvalue_le_spectralRadiusCLM (L : E →L[ℝ] E) {μ : ℂ}
    (hμ : μ ∈ Dynamics.complexifiedSpectrum (L : E →ₗ[ℝ] E)) :
    ‖μ‖ ≤ spectralRadiusCLM L := by
  rw [spectralRadiusCLM_def]
  have hmem : μ ∈ spectrum ℂ ((L : E →ₗ[ℝ] E).baseChange ℂ) := hμ
  have hle : (‖μ‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ ((L : E →ₗ[ℝ] E).baseChange ℂ) := by
    rw [spectralRadius_eq_of_unital ((L : E →ₗ[ℝ] E).baseChange ℂ)]
    exact le_iSup₂_of_le μ hmem le_rfl
  have hle' := ENNReal.toReal_mono (spectralRadius_baseChange_ne_top L) hle
  simpa using hle'

/-- All complexified eigenvalues of $L$ lie strictly inside the open unit disk if and only if
$\rho(L) < 1$. -/
theorem spectralRadiusCLM_lt_one_iff (L : E →L[ℝ] E) :
    (∀ μ ∈ Dynamics.complexifiedSpectrum (L : E →ₗ[ℝ] E), ‖μ‖ < 1) ↔
      spectralRadiusCLM L < 1 := by
  constructor
  · intro h
    rcases subsingleton_or_nontrivial E with _ | hnt
    · have h0 : spectralRadius ℂ ((L : E →ₗ[ℝ] E).baseChange ℂ) = 0 :=
        spectrum.SpectralRadius.of_subsingleton _
      rw [spectralRadiusCLM_def, h0]
      norm_num
    · obtain ⟨x, hx⟩ := exists_ne (0 : E)
      have hntC : Nontrivial (TauCeti.Complexification E) :=
        ⟨⟨TauCeti.Complexification.ofReal x, 0, fun h ↦
          hx (by simpa using congrArg TauCeti.Complexification.re h)⟩⟩
      have hntOp : Nontrivial (TauCeti.Complexification E →L[ℂ] TauCeti.Complexification E) :=
        ⟨⟨ContinuousLinearMap.id ℂ _, 0, fun h ↦ by
          have h1 := congrArg TauCeti.Complexification.re
            (ContinuousLinearMap.ext_iff.mp h (TauCeti.Complexification.ofReal x))
          simp only [ContinuousLinearMap.coe_id', id_eq, TauCeti.Complexification.ofReal_re,
            zero_apply, TauCeti.Complexification.zero_re] at h1
          exact hx h1⟩⟩
      have : CompleteSpace (TauCeti.Complexification E) :=
        TauCeti.Complexification.instCompleteSpace
      have hlt : spectralRadius ℂ L.complexify < ((1 : ℝ≥0) : ℝ≥0∞) := by
        refine spectrum.spectralRadius_lt_of_forall_lt L.complexify fun μ hμ ↦ ?_
        rw [spectrum_complexify_eq] at hμ
        exact_mod_cast h μ hμ
      rw [ENNReal.coe_one, ← ENNReal.ofReal_one,
        ENNReal.lt_ofReal_iff_toReal_lt
          (spectralRadius_complexify_eq L ▸ spectralRadius_baseChange_ne_top L)] at hlt
      rwa [spectralRadiusCLM_def, ← spectralRadius_complexify_eq]
  · intro h μ hμ
    exact (norm_eigenvalue_le_spectralRadiusCLM L hμ).trans_lt h

/-- **Gelfand operator-norm power decay**: if $\rho(L) < r$, there exists $C > 0$ such that
$\|L^k\| \le C r^k$ for all $k \in \mathbb{N}$. -/
theorem exists_opNorm_pow_le_of_spectralRadiusCLM_lt (L : E →L[ℝ] E) {r : ℝ}
    (hr : spectralRadiusCLM L < r) :
    ∃ C > 0, ∀ k : ℕ, ‖L ^ k‖ ≤ C * r ^ k := by
  have : CompleteSpace (TauCeti.Complexification E) :=
    TauCeti.Complexification.instCompleteSpace
  have hofReal : ENNReal.ofReal (spectralRadiusCLM L) =
      ENNReal.ofReal (gelfandRadius L.complexify) := by
    rw [spectralRadiusCLM_def, ENNReal.ofReal_toReal (spectralRadius_baseChange_ne_top L),
      ← spectralRadius_complexify_eq, spectrum.spectralRadius_eq_gelfandRadius]
  have hgelf : gelfandRadius L.complexify = spectralRadiusCLM L :=
    (ENNReal.ofReal_eq_ofReal_iff (gelfandRadius_nonneg L.complexify)
      (spectralRadiusCLM_nonneg L)).mp hofReal.symm
  obtain ⟨C, hC, hpow⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt L.complexify (hgelf ▸ hr)
  refine ⟨C, hC, fun k ↦ ?_⟩
  rw [← ContinuousLinearMap.norm_complexify, ContinuousLinearMap.complexify_pow]
  exact hpow k

end SpectralRadius

/-! ### Ostrowski's local $R$-linear fixed-point convergence theorem -/

section FixedPointRate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma contDiffAt_iterate_of_fixed {F : E → E} {pBar : E}
    (hF : ContDiffAt ℝ 1 F pBar) (hfix : F pBar = pBar) (n : ℕ) :
    ContDiffAt ℝ 1 (F^[n]) pBar ∧ fderiv ℝ (F^[n]) pBar = (fderiv ℝ F pBar) ^ n := by
  induction n with
  | zero =>
    refine ⟨contDiffAt_id, ?_⟩
    rw [Function.iterate_zero, pow_zero]
    change fderiv ℝ (fun x : E ↦ x) pBar = ContinuousLinearMap.id ℝ E
    rw [fderiv_fun_id]
  | succ n ih =>
    obtain ⟨hcd, hder⟩ := ih
    have hcd_at : ContDiffAt ℝ 1 (F^[n]) (F pBar) := hfix.symm ▸ hcd
    refine ⟨ContDiffAt.comp pBar hcd_at hF, ?_⟩
    rw [Function.iterate_succ, fderiv_comp pBar (hcd_at.differentiableAt one_ne_zero)
      (hF.differentiableAt one_ne_zero), hfix, hder, pow_succ]
    rfl

omit [FiniteDimensional ℝ E] in
private lemma exists_lipschitz_iterate_lt {F : E → E} {pBar : E}
    (hF : ContDiffAt ℝ 1 F pBar) (hfix : F pBar = pBar) (m : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∃ δ > 0,
      ∀ j < m, ∀ x ∈ Metric.ball pBar δ, ‖F^[j] x - pBar‖ ≤ M * ‖x - pBar‖ := by
  induction m with
  | zero => exact ⟨1, le_rfl, 1, zero_lt_one, fun _ hj ↦ (Nat.not_lt_zero _ hj).elim⟩
  | succ m ih =>
    obtain ⟨M₁, hM₁, δ₁, hδ₁, hih⟩ := ih
    obtain ⟨hcd, _⟩ := contDiffAt_iterate_of_fixed hF hfix m
    obtain ⟨K, V, hV, hlip⟩ := (hcd.hasStrictFDerivAt_fderiv one_ne_zero).exists_lipschitzOnWith
    obtain ⟨δ₂, hδ₂, hball⟩ := Metric.mem_nhds_iff.mp hV
    refine ⟨max M₁ (max (K : ℝ) 1), le_trans hM₁ (le_max_left _ _), min δ₁ δ₂,
      lt_min hδ₁ hδ₂, fun j hj x hx ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
    · have hx₁ : x ∈ Metric.ball pBar δ₁ :=
        Metric.ball_subset_ball (min_le_left _ _) hx
      exact (hih j hlt x hx₁).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · have hx₂ : x ∈ Metric.ball pBar δ₂ :=
        Metric.ball_subset_ball (min_le_right _ _) hx
      have hp₂ : pBar ∈ Metric.ball pBar δ₂ := Metric.mem_ball_self hδ₂
      have hsub := hlip.norm_sub_le (hball hx₂) (hball hp₂)
      rw [Function.IsFixedPt.iterate hfix m] at hsub
      rw [heq]
      exact hsub.trans (mul_le_mul_of_nonneg_right
        ((le_max_left (K : ℝ) 1).trans (le_max_right _ _)) (norm_nonneg _))

omit [FiniteDimensional ℝ E] in
private lemma isOpen_and_mapsTo_adapted {Ω : Set E} {F : E → E}
    (hF : ContDiffOn ℝ 1 F Ω) {pBar : E} (hfix : F pBar = pBar) {m : ℕ} (hm : 1 ≤ m)
    {δ₁ : ℝ} (hδ₁ : 0 < δ₁) (hsub : Metric.ball pBar δ₁ ⊆ Ω)
    (hstep : ∀ x ∈ Metric.ball pBar δ₁, ‖F^[m] x - pBar‖ < δ₁) :
    let U : Set E := {x : E | ∀ j < m, F^[j] x ∈ Metric.ball pBar δ₁}
    IsOpen U ∧ pBar ∈ U ∧ U ⊆ Metric.ball pBar δ₁ ∧ Set.MapsTo F U U := by
  let U_seq : ℕ → Set E := fun n ↦ {x : E | ∀ i ≤ n, F^[i] x ∈ Metric.ball pBar δ₁}
  have hseq : ∀ n : ℕ, IsOpen (U_seq n) ∧ U_seq n ⊆ Metric.ball pBar δ₁ ∧
      ContinuousOn (F^[n]) (U_seq n) := by
    intro n
    induction n with
    | zero =>
      have h0 : U_seq 0 = Metric.ball pBar δ₁ := by
        ext x
        simp [U_seq]
      rw [h0]
      exact ⟨Metric.isOpen_ball, Subset.rfl, continuousOn_id⟩
    | succ n ih =>
      obtain ⟨ho, hsb, hcont⟩ := ih
      have heq : U_seq (n + 1) = U_seq n ∩ (F^[n + 1]) ⁻¹' Metric.ball pBar δ₁ := by
        ext x
        simp only [U_seq, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
        exact ⟨fun h ↦ ⟨fun i hi ↦ h i (Nat.le_succ_of_le hi), h (n + 1) le_rfl⟩,
          fun ⟨h1, h2⟩ i hi ↦ (Nat.le_succ_iff.mp hi).elim (h1 i) (fun h ↦ h ▸ h2)⟩
      have hmaps : Set.MapsTo (F^[n]) (U_seq n) Ω := fun x hx ↦
        hsub (hx n le_rfl)
      have hcont_succ : ContinuousOn (F^[n + 1]) (U_seq n) := by
        rw [Function.iterate_succ']
        exact hF.continuousOn.comp hcont hmaps
      rw [heq]
      exact ⟨hcont_succ.isOpen_inter_preimage ho Metric.isOpen_ball,
        inter_subset_left.trans hsb, hcont_succ.mono inter_subset_left⟩
  have hU_eq : {x : E | ∀ j < m, F^[j] x ∈ Metric.ball pBar δ₁} = U_seq (m - 1) := by
    ext x
    simp only [Set.mem_ofPred_eq, U_seq]
    exact ⟨fun h i hi ↦ h i (by omega), fun h j hj ↦ h j (by omega)⟩
  obtain ⟨ho, hsb, _⟩ := hseq (m - 1)
  rw [hU_eq]
  refine ⟨ho, ?_, hsb, ?_⟩
  · intro i _
    rw [Function.IsFixedPt.iterate hfix i]
    exact Metric.mem_ball_self hδ₁
  · intro x hx i hi
    rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one]
    by_cases him : i + 1 < m
    · exact (hU_eq ▸ hx) (i + 1) him
    · have hieq : i + 1 = m := by omega
      rw [hieq, Metric.mem_ball, dist_eq_norm]
      exact hstep x (hsb hx)

private lemma exists_adapted_neighborhood_rate {Ω : Set E} (hΩ : IsOpen Ω) {F : E → E}
    (hF : ContDiffOn ℝ 1 F Ω) {pBar : E} (hpBar : pBar ∈ Ω) (hfix : F pBar = pBar)
    (hrho1 : spectralRadiusCLM (fderiv ℝ F pBar) < 1)
    {r : ℝ} (hr : spectralRadiusCLM (fderiv ℝ F pBar) < r) (hr1 : r < 1) :
    ∃ U ⊆ Ω, IsOpen U ∧ pBar ∈ U ∧ Set.MapsTo F U U ∧
      ∃ δ₁ > 0, U ⊆ Metric.ball pBar δ₁ ∧
        ∃ C > 0, ∀ p₀ ∈ U, ∀ k : ℕ, ‖F^[k] p₀ - pBar‖ ≤ C * r ^ k * ‖p₀ - pBar‖ := by
  set L := fderiv ℝ F pBar
  have hr0 : 0 < r := (spectralRadiusCLM_nonneg L).trans_lt hr
  set r' := min r ((spectralRadiusCLM L + 1) / 2)
  have hr'L : spectralRadiusCLM L < r' := lt_min hr (by linarith only [hrho1])
  have hr'1 : r' < 1 := (min_le_left _ _).trans_lt hr1
  have hr'0 : 0 < r' := (spectralRadiusCLM_nonneg L).trans_lt hr'L
  obtain ⟨s, hsL, hsr'⟩ := exists_between hr'L
  have hs0 : 0 < s := (spectralRadiusCLM_nonneg L).trans_lt hsL
  obtain ⟨C₁, hC₁, hpow⟩ := exists_opNorm_pow_le_of_spectralRadiusCLM_lt L hsL
  have htend : Tendsto (fun m : ℕ ↦ C₁ * (s / r') ^ m) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one hr'0).mpr hsr'))
  obtain ⟨m, hm_lt, hm1⟩ := ((htend.eventually_lt_const zero_lt_one).and
    (eventually_ge_atTop 1)).exists
  have hLm_lt : ‖L ^ m‖ < r' ^ m := by
    calc ‖L ^ m‖ ≤ C₁ * s ^ m := hpow m
      _ = C₁ * (s / r') ^ m * r' ^ m := by
        rw [div_pow, mul_assoc, div_mul_cancel₀ _ (pow_pos hr'0 m).ne']
      _ < 1 * r' ^ m := mul_lt_mul_of_pos_right hm_lt (pow_pos hr'0 m)
      _ = r' ^ m := one_mul _
  have hq0 : 0 < r' ^ m := pow_pos hr'0 m
  have hq1 : r' ^ m < 1 := pow_lt_one₀ hr'0.le hr'1 (by omega)
  have hF_at : ContDiffAt ℝ 1 F pBar := hF.contDiffAt (hΩ.mem_nhds hpBar)
  obtain ⟨hcd_m, hder_m⟩ := contDiffAt_iterate_of_fixed hF_at hfix m
  let Km : ℝ≥0 := ⟨r' ^ m, hq0.le⟩
  have hKm : ‖fderiv ℝ (F^[m]) pBar‖₊ < Km := by
    rw [hder_m]
    exact_mod_cast hLm_lt
  obtain ⟨Vm, hVm, hlip_m⟩ :=
    (hcd_m.hasStrictFDerivAt_fderiv one_ne_zero).exists_lipschitzOnWith_of_nnNorm_lt Km hKm
  obtain ⟨M, _, δ₂, hδ₂, hlip_rem⟩ := exists_lipschitz_iterate_lt hF_at hfix m
  obtain ⟨δ₀, hδ₀, hball₀⟩ := Metric.mem_nhds_iff.mp (inter_mem hVm (hΩ.mem_nhds hpBar))
  set δ₁ := min δ₀ δ₂
  have hδ₁ : 0 < δ₁ := lt_min hδ₀ hδ₂
  have hball₁_sub : Metric.ball pBar δ₁ ⊆ Ω :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans (hball₀.trans inter_subset_right)
  have hball₁_Vm : Metric.ball pBar δ₁ ⊆ Vm :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans (hball₀.trans inter_subset_left)
  have hstep_norm : ∀ x ∈ Metric.ball pBar δ₁, ‖F^[m] x - pBar‖ ≤ r' ^ m * ‖x - pBar‖ := by
    intro x hx
    have hp_mem : pBar ∈ Vm := hball₁_Vm (Metric.mem_ball_self hδ₁)
    have hsub := hlip_m.norm_sub_le (hball₁_Vm hx) hp_mem
    rw [Function.IsFixedPt.iterate hfix m] at hsub
    exact hsub
  have hstep_lt : ∀ x ∈ Metric.ball pBar δ₁, ‖F^[m] x - pBar‖ < δ₁ := by
    intro x hx
    have hx' : ‖x - pBar‖ < δ₁ := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    have h1 : r' ^ m * ‖x - pBar‖ ≤ ‖x - pBar‖ :=
      mul_le_of_le_one_left (norm_nonneg _) hq1.le
    exact (hstep_norm x hx).trans_lt (h1.trans_lt hx')
  obtain ⟨hU_open, hp_U, hU_sub, hU_maps⟩ :=
    isOpen_and_mapsTo_adapted hF hfix hm1 hδ₁ hball₁_sub hstep_lt
  refine ⟨_, hU_sub.trans hball₁_sub, hU_open, hp_U, hU_maps, δ₁, hδ₁, hU_sub,
    M * r'⁻¹ ^ m, by positivity, fun p₀ hp₀ k ↦ ?_⟩
  have hm_iter : ∀ t : ℕ, ∀ x ∈ Metric.ball pBar δ₁,
      (F^[m])^[t] x ∈ Metric.ball pBar δ₁ ∧
        ‖(F^[m])^[t] x - pBar‖ ≤ (r' ^ m) ^ t * ‖x - pBar‖ := by
    intro t
    induction t with
    | zero => intro x hx; simp [hx]
    | succ t iht =>
      intro x hx
      obtain ⟨hxt, hnorm⟩ := iht x hx
      rw [Function.iterate_succ_apply']
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm]
        exact hstep_lt _ hxt
      · calc ‖F^[m] ((F^[m])^[t] x) - pBar‖
            ≤ r' ^ m * ‖(F^[m])^[t] x - pBar‖ := hstep_norm _ hxt
          _ ≤ r' ^ m * ((r' ^ m) ^ t * ‖x - pBar‖) :=
            mul_le_mul_of_nonneg_left hnorm hq0.le
          _ = (r' ^ m) ^ (t + 1) * ‖x - pBar‖ := by rw [pow_succ']; ring
  set t := k / m
  set j := k % m
  have hj_lt : j < m := Nat.mod_lt k (by omega)
  have hk_eq : k = m * t + j := (Nat.div_add_mod k m).symm
  have hp₀_δ₂ : p₀ ∈ Metric.ball pBar δ₂ :=
    Metric.ball_subset_ball (min_le_right _ _) (hU_sub hp₀)
  have hFj_mem : F^[j] p₀ ∈ Metric.ball pBar δ₁ := hp₀ j hj_lt
  have hFj_lip : ‖F^[j] p₀ - pBar‖ ≤ M * ‖p₀ - pBar‖ := hlip_rem j hj_lt p₀ hp₀_δ₂
  have hiter_eq : F^[k] p₀ = (F^[m])^[t] (F^[j] p₀) := by
    rw [hk_eq, Function.iterate_add_apply, Function.iterate_mul]
  rw [hiter_eq]
  have hinv_gt : 1 ≤ r'⁻¹ := (one_le_inv₀ hr'0).mpr hr'1.le
  have hr'_le_r : r' ≤ r := min_le_left _ _
  calc ‖(F^[m])^[t] (F^[j] p₀) - pBar‖
      ≤ (r' ^ m) ^ t * ‖F^[j] p₀ - pBar‖ := (hm_iter t (F^[j] p₀) hFj_mem).2
    _ ≤ (r' ^ m) ^ t * (M * ‖p₀ - pBar‖) :=
      mul_le_mul_of_nonneg_left hFj_lip (by positivity)
    _ = M * r'⁻¹ ^ j * r' ^ k * ‖p₀ - pBar‖ := by
      rw [hk_eq, pow_add, ← pow_mul, inv_pow]
      field_simp
    _ ≤ M * r'⁻¹ ^ m * r ^ k * ‖p₀ - pBar‖ := by
      have hpow1 : r'⁻¹ ^ j ≤ r'⁻¹ ^ m := pow_le_pow_right₀ hinv_gt hj_lt.le
      have hpow2 : r' ^ k ≤ r ^ k := pow_le_pow_left₀ hr'0.le hr'_le_r k
      have h_le1 : M * r'⁻¹ ^ j * r' ^ k ≤ M * r'⁻¹ ^ m * r ^ k := by
        gcongr
      exact mul_le_mul_of_nonneg_right h_le1 (norm_nonneg _)

/-- **Ostrowski's local $R$-linear convergence on balls**: if $F$ is $C^1$ on an open set
$\Omega \ni \bar{p}$ with $F(\bar{p}) = \bar{p}$ and $\rho(F'(\bar{p})) < r < 1$, then there exist
$\delta > 0$ and $C > 0$ such that all iterates $F^{[k]}$ map $B(\bar{p}, \delta)$ into $\Omega$
and $\|F^{[k]}(p_0) - \bar{p}\| \le C r^k \|p_0 - \bar{p}\|$ for all $p_0 \in B(\bar{p}, \delta)$
and $k \in \mathbb{N}$. -/
theorem exists_ball_mapsTo_and_norm_iterate_sub_le {Ω : Set E} (hΩ : IsOpen Ω)
    {F : E → E} (hF : ContDiffOn ℝ 1 F Ω) {pBar : E} (hpBar : pBar ∈ Ω)
    (hfix : F pBar = pBar)
    (hspec : ∀ μ ∈ Dynamics.complexifiedSpectrum ((fderiv ℝ F pBar : E →L[ℝ] E) : E →ₗ[ℝ] E),
      ‖μ‖ < 1)
    {r : ℝ} (hr : spectralRadiusCLM (fderiv ℝ F pBar) < r) (hr1 : r < 1) :
    ∃ δ > 0, ∃ C > 0, Metric.ball pBar δ ⊆ Ω ∧
      (∀ k : ℕ, Set.MapsTo (F^[k]) (Metric.ball pBar δ) Ω) ∧
      ∀ p₀ ∈ Metric.ball pBar δ, ∀ k : ℕ, ‖F^[k] p₀ - pBar‖ ≤ C * r ^ k * ‖p₀ - pBar‖ := by
  have hrho1 : spectralRadiusCLM (fderiv ℝ F pBar) < 1 :=
    (spectralRadiusCLM_lt_one_iff (fderiv ℝ F pBar)).mp hspec
  obtain ⟨U, hUΩ, hU_open, hpU, hU_maps, _, _, _, C, hC, hbound⟩ :=
    exists_adapted_neighborhood_rate hΩ hF hpBar hfix hrho1 hr hr1
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hU_open.mem_nhds hpU)
  refine ⟨δ, hδ, C, hC, hball.trans hUΩ, fun k p₀ hp₀ ↦ ?_,
    fun p₀ hp₀ k ↦ hbound p₀ (hball hp₀) k⟩
  exact hUΩ (hU_maps.iterate k (hball hp₀))

/-- **Ostrowski's local $R$-linear convergence on an invariant open neighborhood**: under the
hypotheses of `exists_ball_mapsTo_and_norm_iterate_sub_le`, there exist a forward-invariant open
neighborhood $U \subseteq \Omega$ of $\bar{p}$ ($F(U) \subseteq U$) and $C > 0$ such that
$\|F^{[k]}(p_0) - \bar{p}\| \le C r^k \|p_0 - \bar{p}\|$ for all $p_0 \in U$ and
$k \in \mathbb{N}$. -/
theorem exists_open_mapsTo_and_norm_iterate_sub_le {Ω : Set E} (hΩ : IsOpen Ω)
    {F : E → E} (hF : ContDiffOn ℝ 1 F Ω) {pBar : E} (hpBar : pBar ∈ Ω)
    (hfix : F pBar = pBar)
    (hspec : ∀ μ ∈ Dynamics.complexifiedSpectrum ((fderiv ℝ F pBar : E →L[ℝ] E) : E →ₗ[ℝ] E),
      ‖μ‖ < 1)
    {r : ℝ} (hr : spectralRadiusCLM (fderiv ℝ F pBar) < r) (hr1 : r < 1) :
    ∃ U ⊆ Ω, IsOpen U ∧ pBar ∈ U ∧ Set.MapsTo F U U ∧
      ∃ C > 0, ∀ p₀ ∈ U, ∀ k : ℕ, ‖F^[k] p₀ - pBar‖ ≤ C * r ^ k * ‖p₀ - pBar‖ := by
  have hrho1 : spectralRadiusCLM (fderiv ℝ F pBar) < 1 :=
    (spectralRadiusCLM_lt_one_iff (fderiv ℝ F pBar)).mp hspec
  obtain ⟨U, hUΩ, hU_open, hpU, hU_maps, _, _, _, C, hC, hbound⟩ :=
    exists_adapted_neighborhood_rate hΩ hF hpBar hfix hrho1 hr hr1
  exact ⟨U, hUΩ, hU_open, hpU, hU_maps, C, hC, hbound⟩

/-- **Local fixed-point convergence and sharp $R$-linear asymptotic rate** (Proposition 1 of
`arXiv:2404.07172v1`, with the exact $R$-linear rate $r \in (\rho(F'(\bar{p})), 1)$): if $F$ is
$C^1$ on an open set $\Omega \ni \bar{p}$ with $F(\bar{p}) = \bar{p}$ and all complexified
eigenvalues of $F'(\bar{p})$ have modulus strictly less than $1$, then there is an open
neighborhood $U \subseteq \Omega$ of $\bar{p}$ with $F(U) \subseteq U$ such that for every
$p_0 \in U$, $F^{[k]}(p_0) \to \bar{p}$ and $\|F^{[k]}(p_0) - \bar{p}\| = \mathcal{O}(r^k)$ for
every $r \in (\rho(F'(\bar{p})), 1)$. -/
theorem tendsto_iterate_of_isFixedPt_of_eigenvalues_norm_lt_one
    {Ω : Set E} (hΩ : IsOpen Ω) {F : E → E} (hF : ContDiffOn ℝ 1 F Ω)
    {pBar : E} (hpBar : pBar ∈ Ω) (hfix : F pBar = pBar)
    (hspec : ∀ μ ∈ Dynamics.complexifiedSpectrum ((fderiv ℝ F pBar : E →L[ℝ] E) : E →ₗ[ℝ] E),
      ‖μ‖ < 1) :
    ∃ U ⊆ Ω, IsOpen U ∧ pBar ∈ U ∧ Set.MapsTo F U U ∧
      ∀ p₀ ∈ U, Filter.Tendsto (fun k ↦ F^[k] p₀) Filter.atTop (𝓝 pBar) ∧
        ∀ r : ℝ, spectralRadiusCLM (fderiv ℝ F pBar) < r → r < 1 →
          (fun k ↦ ‖F^[k] p₀ - pBar‖) =O[Filter.atTop] (fun k ↦ r ^ k) := by
  set L := fderiv ℝ F pBar
  have hrho1 : spectralRadiusCLM L < 1 := (spectralRadiusCLM_lt_one_iff L).mp hspec
  obtain ⟨r₀, hr₀L, hr₀1⟩ := exists_between hrho1
  have hr₀_pos : 0 < r₀ := (spectralRadiusCLM_nonneg L).trans_lt hr₀L
  obtain ⟨U, hUΩ, hU_open, hpU, hU_maps, C₀, _, hbound₀⟩ :=
    exists_open_mapsTo_and_norm_iterate_sub_le hΩ hF hpBar hfix hspec hr₀L hr₀1
  have htend_of_mem : ∀ p₀ ∈ U, Tendsto (fun k ↦ F^[k] p₀) atTop (𝓝 pBar) := by
    intro p₀ hp₀
    have hpow0 : Tendsto (fun k : ℕ ↦ r₀ ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hr₀_pos.le hr₀1
    have htend0 : Tendsto (fun k : ℕ ↦ C₀ * r₀ ^ k * ‖p₀ - pBar‖) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul hpow0).mul_const ‖p₀ - pBar‖
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend0
      (fun _ ↦ norm_nonneg _) (fun k ↦ hbound₀ p₀ hp₀ k)
  refine ⟨U, hUΩ, hU_open, hpU, hU_maps, fun p₀ hp₀ ↦ ⟨htend_of_mem p₀ hp₀, fun r hrL hr1 ↦ ?_⟩⟩
  obtain ⟨δ, hδ, C, _, _, _, hbound⟩ :=
    exists_ball_mapsTo_and_norm_iterate_sub_le hΩ hF hpBar hfix hspec hrL hr1
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    ((htend_of_mem p₀ hp₀).eventually (Metric.ball_mem_nhds pBar hδ))
  have hr_pos : 0 < r := (spectralRadiusCLM_nonneg L).trans_lt hrL
  refine Asymptotics.isBigO_iff.mpr
    ⟨C * ‖F^[K] p₀ - pBar‖ / r ^ K, eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm K n, Function.iterate_add_apply]
  have hstep := hbound (F^[K] p₀) (hK K le_rfl) n
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (pow_pos hr_pos _).le]
  calc ‖F^[n] (F^[K] p₀) - pBar‖
      ≤ C * r ^ n * ‖F^[K] p₀ - pBar‖ := hstep
    _ = C * ‖F^[K] p₀ - pBar‖ / r ^ K * r ^ (n + K) := by
      rw [pow_add]
      field_simp

end FixedPointRate

/-! ### Planar Jordan block counterexample to unguarded $\mathcal{O}(|\lambda_{\max}|^k)$ rate -/

section JordanCounterexample

private noncomputable def jordanDefectCLM :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.mkContinuous
    { toFun := fun p ↦ WithLp.toLp 2 ![p.ofLp 0 / 2 + p.ofLp 1, p.ofLp 1 / 2]
      map_add' := fun p q ↦ by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun c p ↦ by
        ext i
        fin_cases i <;> simp <;> ring }
    2
    (fun p ↦ by
      have hp2 : ‖p‖ ^ 2 = p.ofLp 0 ^ 2 + p.ofLp 1 ^ 2 := by
        simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using
          PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ ℝ) p
      have hq2 : ‖WithLp.toLp 2 ![p.ofLp 0 / 2 + p.ofLp 1, p.ofLp 1 / 2]‖ ^ 2 =
          (p.ofLp 0 / 2 + p.ofLp 1) ^ 2 + (p.ofLp 1 / 2) ^ 2 := by
        simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using
          PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ ℝ)
            (WithLp.toLp 2 ![p.ofLp 0 / 2 + p.ofLp 1, p.ofLp 1 / 2])
      have hsq : ‖WithLp.toLp 2 ![p.ofLp 0 / 2 + p.ofLp 1, p.ofLp 1 / 2]‖ ^ 2 ≤
          (2 * ‖p‖) ^ 2 := by
        rw [hq2, mul_pow, hp2]
        nlinarith [sq_nonneg (p.ofLp 0 - 2 * p.ofLp 1), sq_nonneg (p.ofLp 0), sq_nonneg (p.ofLp 1)]
      exact (abs_le_of_sq_le_sq' hsq (by positivity)).2)

/-- Planar linear map $F(x, y) = (x / 2 + y, y / 2)$ with a defective $2 \times 2$ Jordan block
at eigenvalue $\lambda_{\max} = 1/2$. -/
noncomputable def jordanDefectMap (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![p.ofLp 0 / 2 + p.ofLp 1, p.ofLp 1 / 2]

/-- Definitional equality for `jordanDefectMap`. -/
lemma jordanDefectMap_def (p : EuclideanSpace ℝ (Fin 2)) :
    jordanDefectMap p = WithLp.toLp 2 ![p.ofLp 0 / 2 + p.ofLp 1, p.ofLp 1 / 2] :=
  rfl

/-- Coordinate evaluation of `jordanDefectMap`. -/
@[simp, grind =]
lemma jordanDefectMap_apply (p : EuclideanSpace ℝ (Fin 2)) :
    jordanDefectMap p = WithLp.toLp 2 ![p.ofLp 0 / 2 + p.ofLp 1, p.ofLp 1 / 2] :=
  rfl

private lemma jordanDefectMap_eq_clm : jordanDefectMap = jordanDefectCLM :=
  rfl

/-- `jordanDefectMap` is smooth ($C^\infty$) on $\mathbb{R}^2$. -/
theorem contDiff_jordanDefectMap : ContDiff ℝ ⊤ jordanDefectMap := by
  rw [jordanDefectMap_eq_clm]
  exact jordanDefectCLM.contDiff

/-- The origin $0 \in \mathbb{R}^2$ is a fixed point of `jordanDefectMap`. -/
theorem jordanDefectMap_zero : jordanDefectMap 0 = 0 := by
  rw [jordanDefectMap_eq_clm]
  exact jordanDefectCLM.map_zero

/-- The complexified spectrum of `fderiv ℝ jordanDefectMap 0` is the singleton $\{1/2\}$. -/
theorem complexifiedSpectrum_fderiv_jordanDefectMap_zero_eq :
    Dynamics.complexifiedSpectrum (fderiv ℝ jordanDefectMap 0).toLinearMap = {(1 / 2 : ℂ)} := by
  have hder : fderiv ℝ jordanDefectMap 0 = jordanDefectCLM := by
    rw [jordanDefectMap_eq_clm]
    exact jordanDefectCLM.fderiv
  rw [hder]
  let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 2, 1], ![0, 1 / 2]]
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] (Fin 2 → ℝ) := WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)
  have hconj : e.conj (jordanDefectCLM : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 2)) = Matrix.toLin' J := by
    ext x i
    fin_cases x <;> fin_cases i <;>
      simp [e, J, jordanDefectCLM, Matrix.toLin'_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two]
  have hchar : (jordanDefectCLM : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 2)).charpoly =
      (Polynomial.X - Polynomial.C (1 / 2 : ℝ)) ^ 2 := by
    rw [← e.charpoly_conj, hconj, Matrix.charpoly_toLin']
    refine Polynomial.funext fun t ↦ ?_
    rw [Matrix.eval_charpoly, Matrix.det_fin_two]
    simp [J]
    ring
  ext μ
  rw [Dynamics.mem_complexifiedSpectrum_iff_aeval_charpoly, hchar, Set.mem_singleton_iff]
  simp only [map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Complex.coe_algebraMap,
    sq_eq_zero_iff, sub_eq_zero]
  norm_num

/-- Every complexified eigenvalue $\mu$ of `fderiv ℝ jordanDefectMap 0` equals $1/2$ (hence
$\|\mu\| = 1/2 < 1$). -/
theorem complexifiedSpectrum_fderiv_jordanDefectMap_zero :
    ∀ μ ∈ Dynamics.complexifiedSpectrum (fderiv ℝ jordanDefectMap 0).toLinearMap,
      μ = (1 / 2 : ℂ) := by
  intro μ hμ
  rw [complexifiedSpectrum_fderiv_jordanDefectMap_zero_eq, Set.mem_singleton_iff] at hμ
  exact hμ

/-- The spectral radius of `fderiv ℝ jordanDefectMap 0` equals $1/2$. -/
theorem spectralRadiusCLM_fderiv_jordanDefectMap_zero :
    spectralRadiusCLM (fderiv ℝ jordanDefectMap 0) = 1 / 2 := by
  refine le_antisymm ?_ ?_
  · have hle : ∀ μ ∈ Dynamics.complexifiedSpectrum (fderiv ℝ jordanDefectMap 0).toLinearMap,
        ‖μ‖ ≤ 1 / 2 := fun μ hμ ↦ by
      rw [complexifiedSpectrum_fderiv_jordanDefectMap_zero μ hμ,
        show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        Complex.norm_of_nonneg (by norm_num)]
    have : CompleteSpace (TauCeti.Complexification (EuclideanSpace ℝ (Fin 2))) :=
      TauCeti.Complexification.instCompleteSpace
    rw [spectralRadiusCLM_def, ← spectralRadius_complexify_eq]
    have hsp : spectralRadius ℂ (fderiv ℝ jordanDefectMap 0).complexify ≤
        ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
      rw [spectralRadius_eq_of_unital]
      refine iSup₂_le fun μ hμ ↦ ?_
      rw [spectrum_complexify_eq] at hμ
      exact_mod_cast hle μ hμ
    have htoReal : (spectralRadius ℂ (fderiv ℝ jordanDefectMap 0).complexify).toReal ≤
        ((1 / 2 : ℝ≥0) : ℝ) :=
      ENNReal.toReal_mono ENNReal.coe_ne_top hsp
    simpa using htoReal
  · have hmem : (1 / 2 : ℂ) ∈
        Dynamics.complexifiedSpectrum (fderiv ℝ jordanDefectMap 0).toLinearMap := by
      rw [complexifiedSpectrum_fderiv_jordanDefectMap_zero_eq]
      exact Set.mem_singleton _
    have h := norm_eigenvalue_le_spectralRadiusCLM (fderiv ℝ jordanDefectMap 0) hmem
    rwa [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      Complex.norm_of_nonneg (by norm_num)] at h

private lemma jordanDefectMap_iterate_apply (p : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    (jordanDefectMap^[k] p).ofLp 0 = (p.ofLp 0 + 2 * k * p.ofLp 1) / 2 ^ k ∧
      (jordanDefectMap^[k] p).ofLp 1 = p.ofLp 1 / 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change ((jordanDefectMap^[k] p).ofLp 0 / 2 + (jordanDefectMap^[k] p).ofLp 1) = _ ∧
      ((jordanDefectMap^[k] p).ofLp 1 / 2) = _
    rw [ih.1, ih.2]
    push_cast
    constructor <;> ring

/-- **Counterexample to unguarded $\mathcal{O}(|\lambda_{\max}|^k)$ rate**: although
`jordanDefectMap` is $C^\infty$ with fixed point $0$ and unique eigenvalue $\lambda_{\max} = 1/2$
($\|\lambda_{\max}\| = 1/2 < 1$), every open neighborhood $U$ of $0$ contains a point $p_0 \in U$
whose iterate error $\|F^{[k]}(p_0) - 0\|$ fails to be $\mathcal{O}((1/2)^k)$ as
$k \to \infty$. -/
theorem not_isBigO_jordanDefectMap_iterate :
    ∀ U : Set (EuclideanSpace ℝ (Fin 2)), IsOpen U → (0 : EuclideanSpace ℝ (Fin 2)) ∈ U →
      ∃ p₀ ∈ U, ¬ ((fun k : ℕ ↦ ‖jordanDefectMap^[k] p₀ - 0‖) =O[Filter.atTop]
        (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k)) := by
  intro U hU h0
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0)
  let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, δ / 2]
  have hp₀_norm : ‖p₀‖ < δ := by
    have hsq : ‖p₀‖ ^ 2 < δ ^ 2 := by
      have hp2 : ‖p₀‖ ^ 2 = p₀.ofLp 0 ^ 2 + p₀.ofLp 1 ^ 2 := by
        simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using
          PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ ℝ) p₀
      rw [hp2]
      simp only [p₀, Matrix.cons_val_zero, Matrix.cons_val_one, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_add]
      nlinarith [sq_pos_of_pos hδ]
    exact (abs_lt_of_sq_lt_sq' hsq hδ.le).2
  have hp₀_U : p₀ ∈ U := hball (by rwa [Metric.mem_ball, dist_zero_right])
  refine ⟨p₀, hp₀_U, fun hO ↦ ?_⟩
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hO
  obtain ⟨N, hN⟩ := eventually_atTop.mp hC
  let k : ℕ := max N (Nat.ceil (C / δ) + 1)
  have hkN : N ≤ k := le_max_left _ _
  have hspec := hN k hkN
  rw [sub_zero, Real.norm_of_nonneg (norm_nonneg _),
    Real.norm_of_nonneg (by positivity)] at hspec
  have hcoord : |(jordanDefectMap^[k] p₀).ofLp 0| ≤ ‖jordanDefectMap^[k] p₀‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (jordanDefectMap^[k] p₀) 0
  have hval : (jordanDefectMap^[k] p₀).ofLp 0 = (k : ℝ) * δ * (1 / 2 : ℝ) ^ k := by
    rw [(jordanDefectMap_iterate_apply p₀ k).1]
    simp only [p₀, Matrix.cons_val_zero, Matrix.cons_val_one, zero_add]
    rw [one_div, inv_pow]
    ring
  have hlow : (k : ℝ) * δ * (1 / 2 : ℝ) ^ k ≤ C * (1 / 2 : ℝ) ^ k := by
    have hnonneg : 0 ≤ (k : ℝ) * δ * (1 / 2 : ℝ) ^ k := by positivity
    calc (k : ℝ) * δ * (1 / 2 : ℝ) ^ k
        = |(jordanDefectMap^[k] p₀).ofLp 0| := by rw [hval, abs_of_nonneg hnonneg]
      _ ≤ ‖jordanDefectMap^[k] p₀‖ := hcoord
      _ ≤ C * (1 / 2 : ℝ) ^ k := hspec
  have hkδ : (k : ℝ) * δ ≤ C :=
    le_of_mul_le_mul_right hlow (by positivity)
  have hkC : C / δ < (k : ℝ) := by
    have hceil : C / δ ≤ Nat.ceil (C / δ) := Nat.le_ceil _
    have h1 : Nat.ceil (C / δ) + 1 ≤ k := le_max_right _ _
    have h2 : (Nat.ceil (C / δ) : ℝ) + 1 ≤ k := by exact_mod_cast h1
    linarith
  have hkδ' : (k : ℝ) * δ > C := (div_lt_iff₀ hδ).mp hkC
  linarith

/-- No open Euclidean ball around $0$ is forward-invariant under `jordanDefectMap` (since the
operator norm of its derivative at $0$ exceeds $1$ while
$\rho(\mathrm{d}(\mathrm{jordanDefectMap})_0) = 1/2 < 1$), illustrating why forward-invariance
$F(U) \subseteq U$ in Proposition 1 holds on an adapted open neighborhood $U$ rather than on
arbitrary Euclidean balls. -/
theorem not_exists_ball_mapsTo_self_jordanDefectMap :
    ∀ δ : ℝ, 0 < δ →
      ¬ Set.MapsTo jordanDefectMap (Metric.ball 0 δ) (Metric.ball 0 δ) := by
  intro δ hδ hmaps
  let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![δ / 2, 4 * δ / 5]
  have hp₀_ball : p₀ ∈ Metric.ball 0 δ := by
    rw [Metric.mem_ball, dist_zero_right]
    have hsq : ‖p₀‖ ^ 2 < δ ^ 2 := by
      have hp2 : ‖p₀‖ ^ 2 = p₀.ofLp 0 ^ 2 + p₀.ofLp 1 ^ 2 := by
        simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using
          PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ ℝ) p₀
      rw [hp2]
      simp only [p₀, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [sq_pos_of_pos hδ]
    exact (abs_lt_of_sq_lt_sq' hsq hδ.le).2
  have hFp₀ : jordanDefectMap p₀ ∈ Metric.ball 0 δ := hmaps hp₀_ball
  rw [Metric.mem_ball, dist_zero_right] at hFp₀
  have hcoord : |(jordanDefectMap p₀).ofLp 0| ≤ ‖jordanDefectMap p₀‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (jordanDefectMap p₀) 0
  have hval : (jordanDefectMap p₀).ofLp 0 = 21 * δ / 20 := by
    simp [jordanDefectMap, p₀]
    ring
  rw [hval, abs_of_pos (by positivity)] at hcoord
  linarith

end JordanCounterexample

end Papers.arxiv_2404_07172
