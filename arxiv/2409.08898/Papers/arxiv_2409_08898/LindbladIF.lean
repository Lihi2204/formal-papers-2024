module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Appelo, Yingda Cheng, "Kraus is
   King: High-order Completely Positive and Trace Preserving (CPTP) Low Rank Method for the
   Lindblad Master Equation", arXiv:2409.08898, https://arxiv.org/abs/2409.08898. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorSpace.LindbladGenerator
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Lindblad Master Equation, Kraus Maps, and Integrating Factor Formulation

Formalizes the Kraus operator representation of completely positive maps, trace renormalization,
the effective non-Hermitian Hamiltonian rewrite of the Lindblad master equation, exact and Taylor
exponential flow propagators, Cholesky factor ODE equivalence, and the integrating factor ODE
transformation from `arXiv:2409.08898`.

## Main declarations

- `Papers.arxiv_2409_08898.krausMap`, `Papers.arxiv_2409_08898.krausMap_isCompletelyPositive`,
  `Papers.arxiv_2409_08898.krausMap_isCPTP`: finite Kraus superoperators, complete positivity,
  and trace preservation.
- `Papers.arxiv_2409_08898.traceNormalize`,
  `Papers.arxiv_2409_08898.traceNormalize_isDensityMatrix`: trace renormalization preserving
  complete positivity and yielding a unit-trace density matrix.
- `Papers.arxiv_2409_08898.effectiveHamiltonian`, `Papers.arxiv_2409_08898.effectiveGenerator`,
  `Papers.arxiv_2409_08898.gklsGenerator_single_eq`,
  `Papers.arxiv_2409_08898.gklsGenerator_multi_eq`: effective Hamiltonian $H_{\mathrm{eff}}$ and
  generator $J = -\mathrm{i}H_{\mathrm{eff}}$ splitting the Lindbladian into
  $\mathcal{L}_J(\rho) + \mathcal{L}_L(\rho)$.
- `Papers.arxiv_2409_08898.exactFlow`, `Papers.arxiv_2409_08898.taylorFlow`,
  `Papers.arxiv_2409_08898.hasDerivAt_mul_conjTranspose_of_hasDerivAt_left`,
  `Papers.arxiv_2409_08898.hasDerivAt_integratingFactor`,
  `Papers.arxiv_2409_08898.hasDerivAt_taylorFlow_succ`: exact and Taylor flow propagators,
  Cholesky factor ODE equivalence, and integrating factor ODE rewrite.

## Source correspondence

Compiled source `main.tex` (`arXiv:2409.08898`):
- Equations `\label{eqn::Lindblad}`, `\label{eq:LindSmall}`:
  multi-channel and single-channel Lindblad master equations via `Matrix.gklsGenerator`.
- Display equations (lines 107–113): Kraus representation `krausMap` and trace renormalization
  `traceNormalize`.
- Equation `\label{eqn:eff_eqn}` (lines 124–130): `effectiveHamiltonian`, `effectiveGenerator`,
  `gklsGenerator_single_eq`, and `gklsGenerator_multi_eq`.
- Equations `\label{eq:ode_rewrite}`, `\label{eq:V_ode}` (lines 134–148):
  `exactFlow`, `hasDerivAt_mul_conjTranspose_of_hasDerivAt_left`, and
  `hasDerivAt_integratingFactor`.
- Paragraph (line 169): $k$-th order Taylor flow `taylorFlow` and recursive derivative relation
  `hasDerivAt_taylorFlow_succ`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped ComplexOrder Matrix

namespace Papers.arxiv_2409_08898

section KrausAndNormalization

variable {n : Type*} [Fintype n]

/-- A finite Kraus superoperator $\mathcal{G}_K(\rho) = \sum_{l \in \iota} K_l \rho K_l^\dagger$. -/
def krausMap {ι : Type*} [Fintype ι] (K : ι → Matrix n n ℂ) :
    Module.End ℂ (Matrix n n ℂ) where
  toFun ρ := ∑ l : ι, K l * ρ * (K l)ᴴ
  map_add' ρ₁ ρ₂ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [mul_add, add_mul]
  map_smul' c ρ := by
    simp only [RingHom.id_apply, Finset.smul_sum, Matrix.mul_smul, Matrix.smul_mul]

theorem krausMap_def {ι : Type*} [Fintype ι] (K : ι → Matrix n n ℂ) :
    ⇑(krausMap K) = fun ρ ↦ ∑ l : ι, K l * ρ * (K l)ᴴ := rfl

@[simp, grind =]
theorem krausMap_apply {ι : Type*} [Fintype ι] (K : ι → Matrix n n ℂ) (ρ : Matrix n n ℂ) :
    krausMap K ρ = ∑ l : ι, K l * ρ * (K l)ᴴ := rfl

/-- Single-operator conjugation superoperator $\rho \mapsto U \rho U^\dagger$. -/
def conjMap (U : Matrix n n ℂ) : Module.End ℂ (Matrix n n ℂ) :=
  krausMap (fun _ : Unit ↦ U)

theorem conjMap_def (U : Matrix n n ℂ) :
    ⇑(conjMap U) = fun ρ ↦ U * ρ * Uᴴ := by
  ext ρ i j; simp [conjMap]

@[simp, grind =]
theorem conjMap_apply (U ρ : Matrix n n ℂ) :
    conjMap U ρ = U * ρ * Uᴴ := by
  simp [conjMap]

/-- Every finite Kraus superoperator is completely positive. -/
theorem krausMap_isCompletelyPositive {ι : Type*} [Fintype ι] (K : ι → Matrix n n ℂ) :
    Matrix.IsCompletelyPositive (krausMap K) :=
  Matrix.isCompletelyPositive_of_eq_sum_mul_conjTranspose K (fun _ ↦ rfl)

/-- Single-operator conjugation $\rho \mapsto U \rho U^\dagger$ is completely positive. -/
theorem conjMap_isCompletelyPositive (U : Matrix n n ℂ) :
    Matrix.IsCompletelyPositive (conjMap U) :=
  krausMap_isCompletelyPositive _

/-- Every finite Kraus superoperator preserves positive semidefiniteness. -/
theorem krausMap_posSemidef {ι : Type*} [Fintype ι] (K : ι → Matrix n n ℂ)
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) : (krausMap K ρ).PosSemidef :=
  (krausMap_isCompletelyPositive K).posSemidef hρ

/-- Every finite Kraus superoperator preserves Hermitian symmetry. -/
theorem krausMap_isHermitian {ι : Type*} [Fintype ι] (K : ι → Matrix n n ℂ)
    {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) : (krausMap K ρ).IsHermitian :=
  (krausMap_isCompletelyPositive K).isHermitian hρ

/-- A finite Kraus superoperator satisfying $\sum_{l \in \iota} K_l^\dagger K_l = I$ is
trace-preserving. -/
theorem krausMap_isTracePreserving {ι : Type*} [Fintype ι] [DecidableEq n]
    (K : ι → Matrix n n ℂ) (hK : ∑ l : ι, (K l)ᴴ * K l = 1) :
    Matrix.IsTracePreserving (krausMap K) := by
  intro ρ
  rw [krausMap_apply, Matrix.trace_sum]
  have hterm : ∀ l : ι, (K l * ρ * (K l)ᴴ).trace = ((K l)ᴴ * K l * ρ).trace := fun l ↦ by
    rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
  simp_rw [hterm, ← Matrix.trace_sum, ← Finset.sum_mul, hK, one_mul]

/-- A finite Kraus superoperator with $\sum_{l \in \iota} K_l^\dagger K_l = I$ is CPTP. -/
theorem krausMap_isCPTP {ι : Type*} [Fintype ι] [DecidableEq n]
    (K : ι → Matrix n n ℂ) (hK : ∑ l : ι, (K l)ᴴ * K l = 1) :
    Matrix.IsCPTP (krausMap K) :=
  ⟨krausMap_isCompletelyPositive K, krausMap_isTracePreserving K hK⟩

/-- A non-zero positive semidefinite complex matrix has strictly positive real trace. -/
theorem posSemidef_trace_re_pos_of_ne_zero {ρ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (hne : ρ ≠ 0) : 0 < ρ.trace.re := by
  open scoped Matrix.Norms.Frobenius in
  have hnorm : 0 < ‖ρ‖ := norm_pos_iff.mpr hne
  exact lt_of_lt_of_le hnorm hρ.frobenius_norm_le_re_trace

/-- Trace renormalization $\rho \mapsto (\mathrm{Re}\,\mathrm{Tr}(\rho))^{-1} \rho$. -/
def traceNormalize (ρ : Matrix n n ℂ) : Matrix n n ℂ :=
  (ρ.trace.re)⁻¹ • ρ

theorem traceNormalize_def (ρ : Matrix n n ℂ) :
    traceNormalize ρ = (ρ.trace.re)⁻¹ • ρ := rfl

@[simp, grind =]
theorem traceNormalize_apply (ρ : Matrix n n ℂ) :
    traceNormalize ρ = (ρ.trace.re)⁻¹ • ρ := rfl

/-- Trace renormalization of a positive semidefinite matrix with strictly positive trace yields
a valid unit-trace density matrix. -/
theorem traceNormalize_isDensityMatrix {ρ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (htr : 0 < ρ.trace.re) :
    (traceNormalize ρ).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨hρ.smul (inv_nonneg.mpr htr.le), ?_⟩
  have him : ρ.trace.im = 0 := by
    have hherm : ρᴴ.trace = ρ.trace := congrArg Matrix.trace hρ.isHermitian.eq
    rw [Matrix.trace_conjTranspose] at hherm
    exact Complex.conj_eq_iff_im.mp hherm
  have htr_eq : (ρ.trace.re : ℂ) = ρ.trace := Complex.ext rfl him.symm
  have hne : (ρ.trace.re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htr.ne'
  rw [traceNormalize_apply, Matrix.trace_smul, Complex.real_smul, Complex.ofReal_inv, ← htr_eq]
  exact inv_mul_cancel₀ hne

end KrausAndNormalization

section EffectiveHamiltonian

variable {n : Type*} [Fintype n]

/-- The effective non-Hermitian Hamiltonian
$H_{\mathrm{eff}} = H + \frac{1}{2\mathrm{i}} L^\dagger L$ for a single jump operator. -/
def effectiveHamiltonian (H L : Matrix n n ℂ) : Matrix n n ℂ :=
  H + (1 / (2 * Complex.I)) • (Lᴴ * L)

theorem effectiveHamiltonian_def (H L : Matrix n n ℂ) :
    effectiveHamiltonian H L = H + (1 / (2 * Complex.I)) • (Lᴴ * L) := rfl

/-- The effective generator
$J = -\mathrm{i} H_{\mathrm{eff}} = -\mathrm{i}H - \frac{1}{2}L^\dagger L$. -/
def effectiveGenerator (H L : Matrix n n ℂ) : Matrix n n ℂ :=
  (-Complex.I) • effectiveHamiltonian H L

theorem effectiveGenerator_def (H L : Matrix n n ℂ) :
    effectiveGenerator H L = (-Complex.I) • effectiveHamiltonian H L := rfl

/-- Explicit expansion $J = -\mathrm{i}H - \frac{1}{2} L^\dagger L$. -/
theorem effectiveGenerator_eq (H L : Matrix n n ℂ) :
    effectiveGenerator H L = (-Complex.I) • H - (1 / 2 : ℂ) • (Lᴴ * L) := by
  have hc : (-Complex.I) * (1 / (2 * Complex.I)) = -(1 / 2 : ℂ) := by
    field_simp [Complex.I_ne_zero]
  rw [effectiveGenerator_def, effectiveHamiltonian_def, smul_add, smul_smul, hc]
  ext i j
  simp [sub_eq_add_neg]

/-- Linear dissipative drift superoperator $\mathcal{L}_J(\rho) = J\rho + \rho J^\dagger$. -/
def linearDriftPart (J : Matrix n n ℂ) : Module.End ℂ (Matrix n n ℂ) where
  toFun ρ := J * ρ + ρ * Jᴴ
  map_add' ρ₁ ρ₂ := by simp only [mul_add, add_mul]; abel
  map_smul' c ρ := by
    simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, smul_add]

theorem linearDriftPart_def (J : Matrix n n ℂ) :
    ⇑(linearDriftPart J) = fun ρ ↦ J * ρ + ρ * Jᴴ := rfl

@[simp, grind =]
theorem linearDriftPart_apply (J ρ : Matrix n n ℂ) :
    linearDriftPart J ρ = J * ρ + ρ * Jᴴ := rfl

/-- Jump superoperator $\mathcal{L}_L(\rho) = L \rho L^\dagger$. -/
def jumpSuperop (L : Matrix n n ℂ) : Module.End ℂ (Matrix n n ℂ) :=
  conjMap L

theorem jumpSuperop_def (L : Matrix n n ℂ) :
    ⇑(jumpSuperop L) = fun ρ ↦ L * ρ * Lᴴ := conjMap_def L

@[simp, grind =]
theorem jumpSuperop_apply (L ρ : Matrix n n ℂ) :
    jumpSuperop L ρ = L * ρ * Lᴴ := conjMap_apply L ρ

private theorem linearDriftPart_effective_eq {H S : Matrix n n ℂ}
    (hH : H.IsHermitian) (hS : S.IsHermitian) (ρ : Matrix n n ℂ) :
    linearDriftPart ((-Complex.I) • H - (1 / 2 : ℂ) • S) ρ =
      (-Complex.I) • (H * ρ - ρ * H) - (1 / 2 : ℂ) • (S * ρ + ρ * S) := by
  rw [linearDriftPart_apply, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_smul, hH.eq, hS.eq]
  simp only [star_div₀, star_one, star_ofNat, RCLike.star_def, map_neg, Complex.conj_I, neg_neg,
    sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Single-channel Lindblad generator rewrite: for Hermitian $H$,
$\mathcal{L}_{H, L}(\rho) = \mathcal{L}_J(\rho) + \mathcal{L}_L(\rho)$. -/
theorem gklsGenerator_single_eq {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (L ρ : Matrix n n ℂ) :
    Matrix.gklsGenerator H (fun _ : Unit ↦ L) ρ =
      linearDriftPart (effectiveGenerator H L) ρ + jumpSuperop L ρ := by
  have hc : (-Complex.I) * (1 / (2 * Complex.I)) = -(1 / 2 : ℂ) := by
    field_simp [Complex.I_ne_zero]
  have hJ : effectiveGenerator H L = (-Complex.I) • H - (1 / 2 : ℂ) • (Lᴴ * L) := by
    rw [effectiveGenerator_def, effectiveHamiltonian_def, smul_add, smul_smul, hc]
    ext i j
    simp [sub_eq_add_neg]
  have hS : (Lᴴ * L).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [Matrix.gklsGenerator_apply, Fintype.sum_unique, jumpSuperop_apply, hJ,
    linearDriftPart_effective_eq hH hS ρ]
  simp only [Matrix.mul_assoc]
  abel

/-- Multi-channel effective Hamiltonian
$H_{\mathrm{eff}} = H + \frac{1}{2\mathrm{i}} \sum_\alpha \gamma_\alpha L_\alpha^\dagger
L_\alpha$. -/
def effectiveHamiltonianMulti {ι : Type*} [Fintype ι]
    (H : Matrix n n ℂ) (γ : ι → ℝ) (L : ι → Matrix n n ℂ) : Matrix n n ℂ :=
  H + (1 / (2 * Complex.I)) • ∑ α : ι, (γ α : ℂ) • ((L α)ᴴ * L α)

theorem effectiveHamiltonianMulti_def {ι : Type*} [Fintype ι]
    (H : Matrix n n ℂ) (γ : ι → ℝ) (L : ι → Matrix n n ℂ) :
    effectiveHamiltonianMulti H γ L =
      H + (1 / (2 * Complex.I)) • ∑ α : ι, (γ α : ℂ) • ((L α)ᴴ * L α) := rfl

/-- Multi-channel effective generator $J = -\mathrm{i} H_{\mathrm{eff}}$. -/
def effectiveGeneratorMulti {ι : Type*} [Fintype ι]
    (H : Matrix n n ℂ) (γ : ι → ℝ) (L : ι → Matrix n n ℂ) : Matrix n n ℂ :=
  (-Complex.I) • effectiveHamiltonianMulti H γ L

theorem effectiveGeneratorMulti_def {ι : Type*} [Fintype ι]
    (H : Matrix n n ℂ) (γ : ι → ℝ) (L : ι → Matrix n n ℂ) :
    effectiveGeneratorMulti H γ L = (-Complex.I) • effectiveHamiltonianMulti H γ L := rfl

/-- Multi-channel Lindblad generator rewrite: for Hermitian $H$ and real rates $\gamma_\alpha$,
the multi-channel Lindblad generator splits as
$\mathcal{L}_J(\rho) + \sum_\alpha \gamma_\alpha L_\alpha \rho L_\alpha^\dagger$. -/
theorem gklsGenerator_multi_eq {ι : Type*} [Fintype ι] {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (γ : ι → ℝ) (L : ι → Matrix n n ℂ) (ρ : Matrix n n ℂ) :
    (-Complex.I) • (H * ρ - ρ * H) +
        ∑ α : ι, (γ α : ℂ) •
          (L α * ρ * (L α)ᴴ - (1 / 2 : ℂ) • ((L α)ᴴ * L α * ρ + ρ * (L α)ᴴ * L α)) =
      linearDriftPart (effectiveGeneratorMulti H γ L) ρ +
        ∑ α : ι, (γ α : ℂ) • (L α * ρ * (L α)ᴴ) := by
  let S : Matrix n n ℂ := ∑ α : ι, (γ α : ℂ) • ((L α)ᴴ * L α)
  have hc : (-Complex.I) * (1 / (2 * Complex.I)) = -(1 / 2 : ℂ) := by
    field_simp [Complex.I_ne_zero]
  have hJ : effectiveGeneratorMulti H γ L = (-Complex.I) • H - (1 / 2 : ℂ) • S := by
    rw [effectiveGeneratorMulti_def, effectiveHamiltonianMulti_def, smul_add, smul_smul, hc]
    ext i j
    simp [S, sub_eq_add_neg]
  have hS : S.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp [Matrix.conjTranspose_mul]
  have hdiss :
      ∑ α : ι, (γ α : ℂ) •
        (L α * ρ * (L α)ᴴ - (1 / 2 : ℂ) • ((L α)ᴴ * L α * ρ + ρ * (L α)ᴴ * L α)) =
      (∑ α : ι, (γ α : ℂ) • (L α * ρ * (L α)ᴴ)) - (1 / 2 : ℂ) • (S * ρ + ρ * S) := by
    simp only [smul_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib, S, Finset.sum_mul,
      Finset.mul_sum, Finset.smul_sum, smul_add, Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, mul_comm (1 / 2 : ℂ)]
  rw [hJ, linearDriftPart_effective_eq hH hS ρ, hdiss]
  abel

end EffectiveHamiltonian

section FlowsAndIntegratingFactor

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Exact matrix exponential flow operator $U(\tau) = \exp(\tau J)$. -/
def exactFlow (J : Matrix n n ℂ) (τ : ℝ) : Matrix n n ℂ :=
  NormedSpace.exp (τ • J)

theorem exactFlow_def (J : Matrix n n ℂ) (τ : ℝ) :
    exactFlow J τ = NormedSpace.exp (τ • J) := rfl

@[simp]
theorem exactFlow_zero (J : Matrix n n ℂ) : exactFlow J 0 = 1 := by
  simp [exactFlow_def, NormedSpace.exp_zero]

/-- Semigroup property $U(s + t) = U(s) U(t)$. -/
theorem exactFlow_add (J : Matrix n n ℂ) (s t : ℝ) :
    exactFlow J (s + t) = exactFlow J s * exactFlow J t := by
  have hcomm : Commute (s • J) (t • J) := ((Commute.refl J).smul_left s).smul_right t
  rw [exactFlow_def, exactFlow_def, exactFlow_def, add_smul,
    Matrix.exp_add_of_commute (s • J) (t • J) hcomm]

/-- Left and right inverse relation $U(-t) U(t) = I$ and $U(t) U(-t) = I$. -/
theorem exactFlow_neg_mul_self (J : Matrix n n ℂ) (t : ℝ) :
    exactFlow J (-t) * exactFlow J t = 1 := by
  rw [← exactFlow_add, neg_add_cancel, exactFlow_zero]

theorem exactFlow_mul_neg_self (J : Matrix n n ℂ) (t : ℝ) :
    exactFlow J t * exactFlow J (-t) = 1 := by
  rw [← exactFlow_add, add_neg_cancel, exactFlow_zero]

private theorem hasDerivAt_matrix_iff {p q : Type*} [Finite p] [Finite q]
    {V : ℝ → Matrix p q ℂ} {V' : Matrix p q ℂ} {t : ℝ} :
    HasDerivAt V V' t ↔ ∀ i j, HasDerivAt (fun s : ℝ ↦ V s i j) (V' i j) t := by
  have := Fintype.ofFinite p
  have := Fintype.ofFinite q
  exact (hasDerivAt_pi (φ := fun s (i : p) (j : q) ↦ V s i j)).trans
    (forall_congr' fun _ ↦ hasDerivAt_pi)

/-- Time derivative $\frac{\mathrm{d}}{\mathrm{d}t} U(t) = J U(t)$. -/
theorem hasDerivAt_exactFlow (J : Matrix n n ℂ) (t : ℝ) :
    HasDerivAt (exactFlow J) (J * exactFlow J t) t := by
  rw [hasDerivAt_matrix_iff]
  intro i j
  open scoped Matrix.Norms.Operator in
  let ev : Matrix n n ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have h0 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • J)) (J * NormedSpace.exp (t • J)) t :=
    hasDerivAt_exp_smul_const' J t
  convert ev.hasFDerivAt.comp_hasDerivAt t h0 using 1
  · rfl
  · rfl

/-- Time derivative $\frac{\mathrm{d}}{\mathrm{d}t} U(-t) = -U(-t) J$. -/
theorem hasDerivAt_exactFlow_neg (J : Matrix n n ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ exactFlow J (-s)) (-(exactFlow J (-t) * J)) t := by
  rw [hasDerivAt_matrix_iff]
  intro i j
  open scoped Matrix.Norms.Operator in
  let ev : Matrix n n ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have h0 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • J))
      (NormedSpace.exp ((-t) • J) * J) (-t) :=
    hasDerivAt_exp_smul_const J (-t)
  have h1 : HasDerivAt (fun s : ℝ ↦ exactFlow J s i j) ((exactFlow J (-t) * J) i j) (-t) := by
    convert ev.hasFDerivAt.comp_hasDerivAt (-t) h0 using 1
    · rfl
    · rfl
  have h2 : HasDerivAt (fun s : ℝ ↦ -s) (-1) t := hasDerivAt_neg t
  exact (h1.scomp t h2).congr_deriv (by simp [Matrix.neg_apply])

private theorem hasDerivAt_conjTranspose {p q : Type*} [Finite p] [Finite q]
    {V : ℝ → Matrix p q ℂ} {V' : Matrix p q ℂ} {t : ℝ}
    (hV : HasDerivAt V V' t) :
    HasDerivAt (fun s : ℝ ↦ (V s)ᴴ) (V'ᴴ) t := by
  rw [hasDerivAt_matrix_iff] at hV ⊢
  intro i j
  have hc := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t (hV j i)
  simpa [Function.comp_def] using hc

private theorem hasDerivAt_matrix_mul {p q r : Type*} [Finite p] [Fintype q] [Finite r]
    {A : ℝ → Matrix p q ℂ} {A' : Matrix p q ℂ}
    {B : ℝ → Matrix q r ℂ} {B' : Matrix q r ℂ} {t : ℝ}
    (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t) :
    HasDerivAt (fun s : ℝ ↦ A s * B s) (A' * B t + A t * B') t := by
  rw [hasDerivAt_matrix_iff] at hA hB ⊢
  intro i j
  have hsum := HasDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦ (hA i k).mul (hB k j)
  convert hsum using 1
  · ext s
    simp [Matrix.mul_apply]
  · simp [Matrix.mul_apply, Finset.sum_add_distrib]

omit [DecidableEq n] in
/-- Cholesky factor ODE equivalence: if $\frac{\mathrm{d}}{\mathrm{d}t} V(t) = J V(t)$, then
$q(t) = V(t) V(t)^\dagger$ satisfies
$\frac{\mathrm{d}}{\mathrm{d}t} q(t) = J q(t) + q(t) J^\dagger$. -/
theorem hasDerivAt_mul_conjTranspose_of_hasDerivAt_left {m : Type*} [Fintype m]
    {J : Matrix n n ℂ} {V : ℝ → Matrix n m ℂ} {t : ℝ}
    (hV : HasDerivAt V (J * V t) t) :
    HasDerivAt (fun s : ℝ ↦ V s * (V s)ᴴ)
      (J * (V t * (V t)ᴴ) + (V t * (V t)ᴴ) * Jᴴ) t := by
  have hVstar : HasDerivAt (fun s : ℝ ↦ (V s)ᴴ) ((V t)ᴴ * Jᴴ) t := by
    simpa [Matrix.conjTranspose_mul] using hasDerivAt_conjTranspose hV
  simpa [Matrix.mul_assoc] using hasDerivAt_matrix_mul hV hVstar

/-- Integrating factor ODE identity: if
$\frac{\mathrm{d}}{\mathrm{d}t} \rho(t) = \mathcal{L}_J(\rho(t)) + \mathcal{L}_L(\rho(t))$, then
$w(t) = U(-t) \rho(t) U(-t)^\dagger$ satisfies
$\frac{\mathrm{d}}{\mathrm{d}t} w(t) = U(-t) \mathcal{L}_L(\rho(t)) U(-t)^\dagger$. -/
theorem hasDerivAt_integratingFactor {J L : Matrix n n ℂ}
    {ρ : ℝ → Matrix n n ℂ} {t : ℝ}
    (hρ : HasDerivAt ρ (linearDriftPart J (ρ t) + jumpSuperop L (ρ t)) t) :
    HasDerivAt (fun s : ℝ ↦ exactFlow J (-s) * ρ s * (exactFlow J (-s))ᴴ)
      (exactFlow J (-t) * jumpSuperop L (ρ t) * (exactFlow J (-t))ᴴ) t := by
  set Uneg : ℝ → Matrix n n ℂ := fun s ↦ exactFlow J (-s)
  have hU : HasDerivAt Uneg (-(Uneg t * J)) t := hasDerivAt_exactFlow_neg J t
  have hUstar : HasDerivAt (fun s ↦ (Uneg s)ᴴ) (-(Jᴴ * (Uneg t)ᴴ)) t := by
    simpa [Matrix.conjTranspose_neg, Matrix.conjTranspose_mul] using hasDerivAt_conjTranspose hU
  have h1 : HasDerivAt (fun s ↦ Uneg s * ρ s)
      ((-(Uneg t * J)) * ρ t + Uneg t * (linearDriftPart J (ρ t) + jumpSuperop L (ρ t))) t :=
    hasDerivAt_matrix_mul hU hρ
  have h2 := hasDerivAt_matrix_mul h1 hUstar
  convert h2 using 1
  simp only [linearDriftPart_apply, jumpSuperop_apply, neg_mul, mul_neg, mul_add, add_mul,
    Matrix.mul_assoc]
  abel

/-- $k$-th order Taylor polynomial approximation
$\hat{U}_k(\tau) = \sum_{m=0}^k \frac{\tau^m}{m!} J^m$ to $\exp(\tau J)$. -/
def taylorFlow (J : Matrix n n ℂ) (k : ℕ) (τ : ℝ) : Matrix n n ℂ :=
  ∑ m ∈ Finset.range (k + 1), (((m.factorial : ℝ)⁻¹ * τ ^ m) : ℝ) • J ^ m

theorem taylorFlow_def (J : Matrix n n ℂ) (k : ℕ) (τ : ℝ) :
    taylorFlow J k τ =
      ∑ m ∈ Finset.range (k + 1), (((m.factorial : ℝ)⁻¹ * τ ^ m) : ℝ) • J ^ m := rfl

@[simp]
theorem taylorFlow_zero_order (J : Matrix n n ℂ) (τ : ℝ) :
    taylorFlow J 0 τ = 1 := by
  simp [taylorFlow_def]

/-- Recursive derivative identity $\frac{\mathrm{d}}{\mathrm{d}\tau} \hat{U}_{k+1}(\tau) =
J \hat{U}_k(\tau)$ for the Taylor flow operator. -/
theorem hasDerivAt_taylorFlow_succ (J : Matrix n n ℂ) (k : ℕ) (τ : ℝ) :
    HasDerivAt (taylorFlow J (k + 1)) (J * taylorFlow J k τ) τ := by
  rw [hasDerivAt_matrix_iff]
  intro i j
  have hterm : ∀ m ∈ Finset.range (k + 2),
      HasDerivAt (fun s : ℝ ↦ (((m.factorial : ℝ)⁻¹ * s ^ m) : ℝ) • (J ^ m) i j)
        (if m = 0 then 0
         else (((((m - 1).factorial : ℝ)⁻¹ * τ ^ (m - 1)) : ℝ) • (J * J ^ (m - 1)) i j)) τ := by
    intro m _
    cases m with
    | zero =>
      simpa using (hasDerivAt_const τ ((1 : Matrix n n ℂ) i j))
    | succ m =>
      have hp : HasDerivAt (fun s : ℝ ↦ s ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * τ ^ m) τ := by
        simpa using hasDerivAt_pow (m + 1) τ
      have hsc : HasDerivAt (fun s : ℝ ↦ ((m + 1).factorial : ℝ)⁻¹ * s ^ (m + 1))
          (((m + 1).factorial : ℝ)⁻¹ * (((m + 1 : ℕ) : ℝ) * τ ^ m)) τ :=
        hp.const_mul (((m + 1).factorial : ℝ)⁻¹)
      have hcoeff : ((m + 1).factorial : ℝ)⁻¹ * (((m + 1 : ℕ) : ℝ) * τ ^ m) =
          (m.factorial : ℝ)⁻¹ * τ ^ m := by
        rw [Nat.factorial_succ, Nat.cast_mul, mul_inv_rev]
        have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        field_simp [hm1]
      have hsm := hsc.smul_const ((J ^ (m + 1)) i j)
      convert hsm using 1
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        hcoeff, pow_succ']
  have hsum := HasDerivAt.sum hterm
  convert hsum using 1
  · ext s
    rw [taylorFlow_def, Matrix.sum_apply, Finset.sum_apply]
    rfl
  · rw [Finset.sum_range_succ', taylorFlow_def, Finset.mul_sum]
    simp only [↓reduceIte, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      Nat.add_sub_cancel, Matrix.sum_apply, Matrix.mul_smul, Matrix.smul_apply]

end FlowsAndIntegratingFactor

end Papers.arxiv_2409_08898
