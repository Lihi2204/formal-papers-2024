module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fahimeh Arabyani Neyshaburi, Ali Akbar
   Arefijamaal, Ghadir Sadeghi, "Topological structure of projective Hilbert spaces associated
   with phase retrieval vectors", arXiv:2408.05317, https://arxiv.org/abs/2408.05317. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Projective Phase Quotients, Frames, and Phase Retrieval Families

This module develops the foundational definitions and preliminary results from Sections 1 and 2 of
Arabyani Neyshaburi, Arefijamaal, and Sadeghi (`arXiv:2408.05317`):

- The unit-modulus scalar group `UnitScalar 𝕜 := Metric.sphere (0 : 𝕜) 1` and the phase-equivalence
  quotient space `PhaseQuotient 𝕜 H` ($\hat{\mathcal{H}} = \mathcal{H} / {\sim}$) identifying
  vectors $x, y \in \mathcal{H}$ with $y = \lambda x$ for some $|\lambda| = 1$.
- The modulus functionals `phaseModulus y : PhaseQuotient 𝕜 H → ℝ` given by
  $\rho_y(\hat{x}) = |\langle x, y \rangle|$ and their point-separation property.
- Bessel sequences (`IsBesselSequence`), frames (`IsFrame`), and the nonlinear analysis map
  `phaseMap` ($\alpha_\Phi : \mathcal{H} \to \ell^2(\iota)$) together with its descent
  `quotientPhaseMap` to $\hat{\mathcal{H}}$.
- The phase retrieval property (`DoesPhaseRetrieval`), its invariance under invertible bounded
  operators, the Casazza–Balan–Edidin full-spark characterization in $\mathbb{R}^n$, and the
  Cahill–Casazza–Daubechies complement-property characterization in real Hilbert spaces.

## Main declarations

- `UnitScalar`, `phaseSetoid`, `PhaseQuotient`, `phaseMk`, `phaseMk_eq_iff`:
  unit-modulus scalars and the projective phase-equivalence quotient $\hat{\mathcal{H}}$.
- `phaseModulus`, `phaseModulus_separates`:
  modulus inner-product functionals $\rho_y(\hat{x}) = |\langle x, y \rangle|$.
- `IsBesselSequence`, `IsFrame`, `phaseMap`, `quotientPhaseMap`:
  frame theory definitions and the nonlinear phaseless measurement operator.
- `DoesPhaseRetrieval`, `DoesPhaseRetrieval.comp_continuousLinearEquiv`:
  phase retrieval families and invariance under invertible operators.
- `IsFullSpark`, `card_ge_two_mul_sub_one_of_doesPhaseRetrieval`,
  `doesPhaseRetrieval_of_isFullSpark`, `doesPhaseRetrieval_iff_isFullSpark`:
  finite-dimensional real phase retrieval via full spark.
- `HasComplementProperty`, `doesPhaseRetrieval_iff_hasComplementProperty`:
  real Hilbert space phase retrieval via the complement property.

## Source correspondence

- Equation : `phaseMap`, `quotientPhaseMap`.
- Equation : `phaseSetoid`, `PhaseQuotient`, `phaseMk_eq_iff`.
- Section 1 point-separation property: `phaseModulus_separates`.
- Equation : `IsBesselSequence`, `IsFrame`.
- Definition : `DoesPhaseRetrieval`.
- Section 2 Proposition (Casazza–Balan–Edidin): `card_ge_two_mul_sub_one_of_doesPhaseRetrieval`,
  `doesPhaseRetrieval_of_isFullSpark`, `doesPhaseRetrieval_iff_isFullSpark`.
- Section 2 invertible operator invariance and complement-property theorem:
  `DoesPhaseRetrieval.comp_continuousLinearEquiv`, `HasComplementProperty`,
  `doesPhaseRetrieval_iff_hasComplementProperty`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function Set Submodule Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2408_05317

open scoped Papers.arxiv_2408_05317

/-! ### Unit-modulus scalars and the phase-equivalence quotient -/

section UnitScalar

variable (𝕜 : Type*) [NormedField 𝕜]

/-- The multiplicative group of unit-modulus scalars $\{\lambda \in \mathbb{K} : |\lambda| = 1\}$.
-/
abbrev UnitScalar := Metric.sphere (0 : 𝕜) 1

private theorem mem_unitScalar_iff {c : 𝕜} : c ∈ Metric.sphere (0 : 𝕜) 1 ↔ ‖c‖ = 1 := by
  simp

theorem unitScalar_norm (c : UnitScalar 𝕜) : ‖(c : 𝕜)‖ = 1 :=
  (mem_unitScalar_iff 𝕜).mp c.2

/-- Scoped multiplicative group structure on `UnitScalar 𝕜`. -/
scoped instance instGroupUnitScalar : Group (UnitScalar 𝕜) where
  mul a b := ⟨a.1 * b.1, by
    rw [mem_unitScalar_iff, norm_mul, unitScalar_norm, unitScalar_norm, mul_one]⟩
  mul_assoc a b c := Subtype.ext (mul_assoc a.1 b.1 c.1)
  one := ⟨1, by simp⟩
  one_mul a := Subtype.ext (one_mul a.1)
  mul_one a := Subtype.ext (mul_one a.1)
  inv a := ⟨a.1⁻¹, by rw [mem_unitScalar_iff, norm_inv, unitScalar_norm, inv_one]⟩
  inv_mul_cancel a := Subtype.ext (inv_mul_cancel₀
    (norm_ne_zero_iff.mp (by rw [unitScalar_norm]; exact one_ne_zero)))

@[scoped simp]
theorem unitScalar_coe_one : ((1 : UnitScalar 𝕜) : 𝕜) = 1 := rfl

@[scoped simp]
theorem unitScalar_coe_mul (a b : UnitScalar 𝕜) : ((a * b : UnitScalar 𝕜) : 𝕜) = a.1 * b.1 := rfl

@[scoped simp]
theorem unitScalar_coe_inv (a : UnitScalar 𝕜) : ((a⁻¹ : UnitScalar 𝕜) : 𝕜) = a.1⁻¹ := rfl

/-- Scoped nonemptiness witness `1` for `UnitScalar 𝕜`. -/
scoped instance instNonemptyUnitScalar : Nonempty (UnitScalar 𝕜) := ⟨1⟩

end UnitScalar

section PhaseQuotient

variable (𝕜 : Type*) (H : Type*) [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Scoped scalar action of `UnitScalar 𝕜` on `H`. -/
scoped instance instSMulUnitScalar : SMul (UnitScalar 𝕜) H where
  smul c x := (c : 𝕜) • x

@[scoped simp]
theorem unitScalar_smul_def (c : UnitScalar 𝕜) (x : H) : c • x = (c : 𝕜) • x := rfl

/-- Scoped multiplicative action of `UnitScalar 𝕜` on `H`. -/
scoped instance instMulActionUnitScalar : MulAction (UnitScalar 𝕜) H where
  one_smul x := one_smul 𝕜 x
  mul_smul a b x := mul_smul (a : 𝕜) (b : 𝕜) x

/-- The phase-equivalence relation
$x \sim y \iff \exists \lambda \in \mathbb{K},\ |\lambda| = 1 \wedge y = \lambda x$. -/
def phaseSetoid : Setoid H :=
  MulAction.orbitRel (UnitScalar 𝕜) H

/-- The quotient space $\hat{\mathcal{H}} = \mathcal{H} / {\sim}$ of vectors modulo unit-modulus
scalars. -/
abbrev PhaseQuotient : Type _ :=
  Quotient (phaseSetoid 𝕜 H)

variable {𝕜 H}

/-- The canonical projection $\pi : \mathcal{H} \to \hat{\mathcal{H}}$, $x \mapsto \hat{x}$. -/
def phaseMk (x : H) : PhaseQuotient 𝕜 H :=
  Quotient.mk (phaseSetoid 𝕜 H) x

theorem phaseMk_surjective : Function.Surjective (phaseMk (𝕜 := 𝕜) (H := H)) :=
  Quotient.mk_surjective

theorem phaseMk_smul (c : UnitScalar 𝕜) (x : H) : phaseMk (𝕜 := 𝕜) (c • x) = phaseMk x :=
  Quotient.sound ⟨c, rfl⟩

@[simp]
theorem phaseMk_unit_smul {c : 𝕜} (hc : ‖c‖ = 1) (x : H) :
    phaseMk (𝕜 := 𝕜) (c • x) = phaseMk x :=
  phaseMk_smul ⟨c, (mem_unitScalar_iff 𝕜).mpr hc⟩ x

theorem phaseMk_eq_iff {x y : H} :
    phaseMk (𝕜 := 𝕜) x = phaseMk y ↔ ∃ c : 𝕜, ‖c‖ = 1 ∧ c • x = y := by
  change Quotient.mk (phaseSetoid 𝕜 H) x = Quotient.mk (phaseSetoid 𝕜 H) y ↔ _
  rw [Quotient.eq]
  change (∃ c : UnitScalar 𝕜, c • y = x) ↔ _
  simp only [unitScalar_smul_def]
  constructor
  · rintro ⟨c, hcy⟩
    refine ⟨(c⁻¹ : UnitScalar 𝕜).1, unitScalar_norm 𝕜 c⁻¹, ?_⟩
    rw [unitScalar_coe_inv, ← hcy, inv_smul_smul₀
      (norm_ne_zero_iff.mp (by rw [unitScalar_norm]; exact one_ne_zero))]
  · rintro ⟨c, hc, hxy⟩
    let u : UnitScalar 𝕜 := ⟨c, (mem_unitScalar_iff 𝕜).mpr hc⟩
    refine ⟨u⁻¹, ?_⟩
    rw [unitScalar_coe_inv, ← hxy, inv_smul_smul₀
      (norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero))]

@[simp]
theorem phaseMk_eq_zero_iff {x : H} :
    phaseMk (𝕜 := 𝕜) x = phaseMk 0 ↔ x = 0 := by
  rw [phaseMk_eq_iff]
  constructor
  · rintro ⟨c, hc, hcx⟩
    have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero)
    exact (smul_eq_zero.mp hcx).resolve_left hc0
  · rintro rfl
    exact ⟨1, norm_one, smul_zero 1⟩

/-- The modulus functional $\rho_y(\hat{x}) = |\langle x, y \rangle|$ on $\hat{\mathcal{H}}$. -/
def phaseModulus (y : H) : PhaseQuotient 𝕜 H → ℝ :=
  Quotient.lift (fun x : H ↦ ‖⟪x, y⟫_𝕜‖) fun x₁ x₂ ⟨c, hcx⟩ ↦ by
    dsimp only at hcx ⊢
    rw [← hcx, unitScalar_smul_def, inner_smul_left, norm_mul, RCLike.norm_conj,
      unitScalar_norm, one_mul]

@[simp]
theorem phaseModulus_mk (y x : H) : phaseModulus y (phaseMk (𝕜 := 𝕜) x) = ‖⟪x, y⟫_𝕜‖ := rfl

theorem phaseModulus_zero_left (y : H) : phaseModulus y (phaseMk (𝕜 := 𝕜) 0) = 0 := by
  rw [phaseModulus_mk, inner_zero_left, norm_zero]

@[simp]
theorem phaseModulus_zero_right (p : PhaseQuotient 𝕜 H) : phaseModulus (0 : H) p = 0 := by
  refine Quotient.inductionOn p fun x ↦ ?_
  change phaseModulus (0 : H) (phaseMk (𝕜 := 𝕜) x) = 0
  rw [phaseModulus_mk, inner_zero_right, norm_zero]

theorem phaseModulus_self (x : H) : phaseModulus x (phaseMk (𝕜 := 𝕜) x) = ‖x‖ ^ 2 := by
  rw [phaseModulus_mk, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg x)]

theorem phaseModulus_nonneg (y : H) (p : PhaseQuotient 𝕜 H) : 0 ≤ phaseModulus y p := by
  refine Quotient.inductionOn p fun x ↦ norm_nonneg _

theorem phaseModulus_symm (x y : H) :
    phaseModulus y (phaseMk (𝕜 := 𝕜) x) = phaseModulus x (phaseMk (𝕜 := 𝕜) y) := by
  rw [phaseModulus_mk, phaseModulus_mk, ← inner_conj_symm, RCLike.norm_conj]

theorem phaseModulus_le_mul (y x : H) :
    phaseModulus y (phaseMk (𝕜 := 𝕜) x) ≤ ‖x‖ * ‖y‖ := by
  rw [phaseModulus_mk]
  exact norm_inner_le_norm x y

theorem phaseModulus_sub_le (y x₁ x₂ : H) :
    |phaseModulus y (phaseMk (𝕜 := 𝕜) x₁) - phaseModulus y (phaseMk (𝕜 := 𝕜) x₂)| ≤
      ‖x₁ - x₂‖ * ‖y‖ := by
  simp only [phaseModulus_mk]
  calc |‖⟪x₁, y⟫_𝕜‖ - ‖⟪x₂, y⟫_𝕜‖|
      ≤ ‖⟪x₁, y⟫_𝕜 - ⟪x₂, y⟫_𝕜‖ := abs_norm_sub_norm_le _ _
    _ = ‖⟪x₁ - x₂, y⟫_𝕜‖ := by rw [inner_sub_left]
    _ ≤ ‖x₁ - x₂‖ * ‖y‖ := norm_inner_le_norm _ _

/-- The family $\{\rho_z\}_{z \in \mathcal{H}}$ separates points of $\hat{\mathcal{H}}$:
$\hat{x} = \hat{y}$ if and only if $|\langle x, z \rangle| = |\langle y, z \rangle|$ for all
$z \in \mathcal{H}$. -/
theorem phaseModulus_separates {p q : PhaseQuotient 𝕜 H} :
    p = q ↔ ∀ z : H, phaseModulus z p = phaseModulus z q := by
  refine ⟨fun h _ ↦ h ▸ rfl, fun h ↦ ?_⟩
  revert h
  refine Quotient.inductionOn₂ p q fun x y h ↦ ?_
  change ∀ z : H, phaseModulus z (phaseMk (𝕜 := 𝕜) x) = phaseModulus z (phaseMk (𝕜 := 𝕜) y) at h
  have hnx : ‖x‖ ^ 2 = ‖⟪y, x⟫_𝕜‖ := by
    simpa [phaseModulus_self, phaseModulus_mk] using h x
  have hny : ‖⟪x, y⟫_𝕜‖ = ‖y‖ ^ 2 := by
    simpa [phaseModulus_self, phaseModulus_mk] using h y
  have hxy_norm : ‖x‖ = ‖y‖ := by
    have h1 : ‖x‖ ^ 2 ≤ ‖y‖ * ‖x‖ := hnx ▸ norm_inner_le_norm y x
    have h2 : ‖y‖ ^ 2 ≤ ‖x‖ * ‖y‖ := hny.symm ▸ norm_inner_le_norm x y
    nlinarith [norm_nonneg x, norm_nonneg y]
  by_cases hx0 : x = 0
  · subst hx0
    have hy0 : y = 0 := norm_eq_zero.mp (by simpa using hxy_norm.symm)
    rw [hy0]
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hy0 : y ≠ 0 := norm_ne_zero_iff.mp (by rw [← hxy_norm]; exact hx_pos.ne')
    have hcs : ‖⟪x, y⟫_𝕜‖ = ‖x‖ * ‖y‖ := by
      rw [hny, hxy_norm, sq]
    obtain ⟨r, _, hxy_eq⟩ := (norm_inner_eq_norm_iff hx0 hy0).mp hcs
    have hrc : ‖r‖ = 1 := by
      have hnorm : ‖y‖ = ‖r • x‖ := congrArg norm hxy_eq
      rw [norm_smul, ← hxy_norm] at hnorm
      exact (mul_eq_right₀ hx_pos.ne').mp hnorm.symm
    exact phaseMk_eq_iff.mpr ⟨r, hrc, hxy_eq.symm⟩

end PhaseQuotient

/-! ### Frames, Bessel sequences, and the phaseless analysis map -/

section Frames

variable (𝕜 : Type*) {H : Type*} {ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H]

/-- A family $\{\phi_i\}_{i \in I}$ in $\mathcal{H}$ is a *Bessel sequence* with Bessel bound
$B \ge 0$ if $\sum_{i \in I} |\langle f, \phi_i \rangle|^2 \le B \|f\|^2$ for all
$f \in \mathcal{H}$. -/
def IsBesselSequence (Φ : ι → H) (B : ℝ) : Prop :=
  0 ≤ B ∧ ∀ f : H, Summable (fun i ↦ ‖⟪f, Φ i⟫_𝕜‖ ^ 2) ∧
    ∑' i, ‖⟪f, Φ i⟫_𝕜‖ ^ 2 ≤ B * ‖f‖ ^ 2

/-- A family $\{\phi_i\}_{i \in I}$ in $\mathcal{H}$ is a *frame* with frame bounds $0 < A \le B$
if $A \|f\|^2 \le \sum_{i \in I} |\langle f, \phi_i \rangle|^2 \le B \|f\|^2$ for all
$f \in \mathcal{H}$. -/
def IsFrame (Φ : ι → H) (A B : ℝ) : Prop :=
  0 < A ∧ A ≤ B ∧ ∀ f : H, Summable (fun i ↦ ‖⟪f, Φ i⟫_𝕜‖ ^ 2) ∧
    A * ‖f‖ ^ 2 ≤ ∑' i, ‖⟪f, Φ i⟫_𝕜‖ ^ 2 ∧ ∑' i, ‖⟪f, Φ i⟫_𝕜‖ ^ 2 ≤ B * ‖f‖ ^ 2

variable {𝕜}

theorem IsFrame.toIsBesselSequence {Φ : ι → H} {A B : ℝ} (h : IsFrame 𝕜 Φ A B) :
    IsBesselSequence 𝕜 Φ B :=
  ⟨by linarith [h.1, h.2.1], fun f ↦ ⟨(h.2.2 f).1, (h.2.2 f).2.2⟩⟩

theorem IsFrame.pos_lower {Φ : ι → H} {A B : ℝ} (h : IsFrame 𝕜 Φ A B) : 0 < A := h.1

theorem IsFrame.pos_upper {Φ : ι → H} {A B : ℝ} (h : IsFrame 𝕜 Φ A B) : 0 < B :=
  lt_of_lt_of_le h.1 h.2.1

/-- Every Bessel sequence is norm-bounded by $\sqrt{B}$. -/
theorem IsBesselSequence.norm_le_sqrt {Φ : ι → H} {B : ℝ} (h : IsBesselSequence 𝕜 Φ B) (i : ι) :
    ‖Φ i‖ ≤ Real.sqrt B := by
  by_cases h0 : Φ i = 0
  · simp [h0, Real.sqrt_nonneg]
  · obtain ⟨hsum, hle⟩ := h.2 (Φ i)
    have hterm : ‖⟪Φ i, Φ i⟫_𝕜‖ ^ 2 ≤ ∑' j, ‖⟪Φ i, Φ j⟫_𝕜‖ ^ 2 :=
      hsum.le_tsum i (fun _ _ ↦ sq_nonneg _)
    have hself : ‖⟪Φ i, Φ i⟫_𝕜‖ = ‖Φ i‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
    rw [hself] at hterm
    have hsq : (‖Φ i‖ ^ 2) ^ 2 ≤ B * ‖Φ i‖ ^ 2 := hterm.trans hle
    have hpos : 0 < ‖Φ i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h0)
    have hleB : ‖Φ i‖ ^ 2 ≤ B := by nlinarith
    exact Real.le_sqrt_of_sq_le hleB

/-- Every Bessel sequence is norm-bounded. -/
theorem IsBesselSequence.exists_norm_le {Φ : ι → H} {B : ℝ} (h : IsBesselSequence 𝕜 Φ B) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i : ι, ‖Φ i‖ ≤ M :=
  ⟨Real.sqrt B, Real.sqrt_nonneg B, h.norm_le_sqrt⟩

/-- The nonlinear phaseless measurement map $\alpha_\Phi : \mathcal{H} \to \ell^2(\iota)$,
$\alpha_\Phi(x) = \{|\langle x, \phi_i \rangle|\}_{i \in \iota}$, for a Bessel sequence $\Phi$. -/
noncomputable def phaseMap {Φ : ι → H} {B : ℝ} (h : IsBesselSequence 𝕜 Φ B) (x : H) :
    lp (fun _ : ι ↦ ℝ) 2 :=
  ⟨fun i ↦ ‖⟪x, Φ i⟫_𝕜‖, by
    change Memℓp (fun i ↦ ‖⟪x, Φ i⟫_𝕜‖) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simpa [Real.norm_of_nonneg (norm_nonneg _)] using (h.2 x).1⟩

@[simp]
theorem phaseMap_apply {Φ : ι → H} {B : ℝ} (h : IsBesselSequence 𝕜 Φ B) (x : H) (i : ι) :
    phaseMap h x i = ‖⟪x, Φ i⟫_𝕜‖ := rfl

/-- The descent $\hat{\alpha}_\Phi : \hat{\mathcal{H}} \to \ell^2(\iota)$ of the phaseless
measurement map to the phase quotient $\hat{\mathcal{H}}$. -/
noncomputable def quotientPhaseMap {Φ : ι → H} {B : ℝ} (h : IsBesselSequence 𝕜 Φ B) :
    PhaseQuotient 𝕜 H → lp (fun _ : ι ↦ ℝ) 2 :=
  Quotient.lift (phaseMap h) fun x₁ x₂ ⟨c, hcx⟩ ↦ by
    ext i
    dsimp only at hcx ⊢
    rw [phaseMap_apply, phaseMap_apply, ← hcx, unitScalar_smul_def, inner_smul_left, norm_mul,
      RCLike.norm_conj, unitScalar_norm, one_mul]

@[simp]
theorem quotientPhaseMap_mk {Φ : ι → H} {B : ℝ} (h : IsBesselSequence 𝕜 Φ B) (x : H) :
    quotientPhaseMap h (phaseMk (𝕜 := 𝕜) x) = phaseMap h x := rfl

end Frames

/-! ### Phase retrieval families and characterizations -/

section PhaseRetrieval

variable (𝕜 : Type*) {H : Type*} {ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H]

/-- Definition 2.1: A family of vectors $\Phi = \{\phi_i\}_{i \in I}$ in $\mathcal{H}$
*does phase retrieval* if whenever $|\langle f, \phi_i \rangle| = |\langle g, \phi_i \rangle|$ for
all $i \in I$, there exists a scalar $\lambda \in \mathbb{K}$ with $|\lambda| = 1$ such that
$f = \lambda g$. -/
def DoesPhaseRetrieval (Φ : ι → H) : Prop :=
  ∀ f g : H, (∀ i : ι, ‖⟪f, Φ i⟫_𝕜‖ = ‖⟪g, Φ i⟫_𝕜‖) → ∃ c : 𝕜, ‖c‖ = 1 ∧ f = c • g

variable {𝕜}

theorem doesPhaseRetrieval_iff_phaseMk_eq (Φ : ι → H) :
    DoesPhaseRetrieval 𝕜 Φ ↔
      ∀ f g : H, (∀ i : ι, phaseModulus (Φ i) (phaseMk (𝕜 := 𝕜) f) =
        phaseModulus (Φ i) (phaseMk (𝕜 := 𝕜) g)) →
        phaseMk (𝕜 := 𝕜) f = phaseMk g := by
  constructor
  · intro hPR f g hfg
    obtain ⟨c, hc, rfl⟩ := hPR f g hfg
    exact phaseMk_unit_smul hc g
  · intro hPR f g hfg
    obtain ⟨c, hc, hcg⟩ := phaseMk_eq_iff.mp (hPR g f (fun i ↦ (hfg i).symm))
    exact ⟨c, hc, hcg.symm⟩

theorem doesPhaseRetrieval_iff_injective_quotientPhaseMap {Φ : ι → H} {B : ℝ}
    (h : IsBesselSequence 𝕜 Φ B) :
    DoesPhaseRetrieval 𝕜 Φ ↔ Function.Injective (quotientPhaseMap h) := by
  rw [doesPhaseRetrieval_iff_phaseMk_eq]
  constructor
  · intro hPR p q
    refine Quotient.inductionOn₂ p q fun f g hpq ↦ ?_
    apply hPR
    intro i
    have hi : quotientPhaseMap h (phaseMk (𝕜 := 𝕜) f) i =
        quotientPhaseMap h (phaseMk (𝕜 := 𝕜) g) i :=
      congrArg (fun u : lp (fun _ : ι ↦ ℝ) 2 ↦ u i) hpq
    simpa only [quotientPhaseMap_mk, phaseMap_apply, phaseModulus_mk] using hi
  · intro hinj f g hfg
    apply hinj
    ext i
    simpa only [quotientPhaseMap_mk, phaseMap_apply, phaseModulus_mk] using hfg i

/-- Equivalent families (under a bounded invertible operator $U \in B(\mathcal{H})$) have the same
phase retrieval property. -/
theorem DoesPhaseRetrieval.comp_continuousLinearEquiv [CompleteSpace H] {Φ : ι → H}
    (hPR : DoesPhaseRetrieval 𝕜 Φ) (U : H ≃L[𝕜] H) :
    DoesPhaseRetrieval 𝕜 (fun i ↦ U (Φ i)) := by
  intro f g hfg
  have hadj : ∀ i : ι, ‖⟪U.toContinuousLinearMap.adjoint f, Φ i⟫_𝕜‖ =
      ‖⟪U.toContinuousLinearMap.adjoint g, Φ i⟫_𝕜‖ := by
    intro i
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
    exact hfg i
  obtain ⟨c, hc, heq⟩ := hPR _ _ hadj
  refine ⟨c, hc, ?_⟩
  have hleft_inv : ∀ y : H, U.symm.toContinuousLinearMap.adjoint
      (U.toContinuousLinearMap.adjoint y) = y := by
    intro y
    refine ext_inner_right 𝕜 fun z ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]
  calc f = U.symm.toContinuousLinearMap.adjoint (U.toContinuousLinearMap.adjoint f) :=
        (hleft_inv f).symm
    _ = U.symm.toContinuousLinearMap.adjoint (c • U.toContinuousLinearMap.adjoint g) := by
        rw [heq]
    _ = c • U.symm.toContinuousLinearMap.adjoint (U.toContinuousLinearMap.adjoint g) :=
        map_smul _ c _
    _ = c • g := by rw [hleft_inv g]

end PhaseRetrieval

/-! ### Full spark in $\mathbb{R}^n$ (Casazza–Balan–Edidin characterization) -/

section FullSpark

/-- A finite family of vectors $\{\phi_i\}_{i \in I_m}$ in $\mathbb{R}^n$ is *full spark*
($\mathrm{spark}(\Phi) = n + 1$) if every subset of size at most $n$ is linearly independent. -/
def IsFullSpark {n m : ℕ} (Φ : Fin m → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ s : Finset (Fin m), s.card ≤ n → LinearIndependent ℝ (fun i : s ↦ Φ i.1)

/-- If a family $\Phi = \{\phi_i\}_{i \in I_m}$ does phase retrieval in $\mathbb{R}^n$, then
$m \ge 2n - 1$. -/
theorem card_ge_two_mul_sub_one_of_doesPhaseRetrieval {n m : ℕ}
    {Φ : Fin m → EuclideanSpace ℝ (Fin n)} (hPR : DoesPhaseRetrieval ℝ Φ) :
    2 * n - 1 ≤ m := by
  classical
  by_cases hn : n = 0
  · subst hn; omega
  by_contra hm
  push Not at hm
  have hle : m ≤ 2 * n - 2 := by omega
  let S₁ : Finset (Fin m) := Finset.univ.filter (fun i : Fin m ↦ i.1 < n - 1)
  let S₂ : Finset (Fin m) := Finset.univ \ S₁
  have hS₁_card : S₁.card ≤ n - 1 := by
    calc S₁.card
        = (Finset.image Fin.val S₁).card :=
          (Finset.card_image_of_injective _ Fin.val_injective).symm
      _ ≤ (Finset.range (n - 1)).card := by
          refine Finset.card_le_card fun k hk ↦ ?_
          rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      _ = n - 1 := Finset.card_range (n - 1)
  have hS₂_card : S₂.card ≤ n - 1 := by
    have hpart : S₂.card + S₁.card = m := by
      simpa [S₂] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S₁)
    by_cases hlt : m < n - 1
    · have : S₁ = Finset.univ := by
        ext i; simp [S₁]; omega
      simp [S₂, this]
    · have hS₁_eq : S₁.card = n - 1 := by
        have hbij : Finset.image Fin.val S₁ = Finset.range (n - 1) := by
          ext k
          simp only [S₁, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_range]
          refine ⟨fun ⟨i, hi, hik⟩ ↦ hik ▸ hi, fun hk ↦ ⟨⟨k, by omega⟩, hk, rfl⟩⟩
        rw [← Finset.card_image_of_injective S₁ Fin.val_injective, hbij, Finset.card_range]
      omega
  have hspan₁ : Submodule.span ℝ (Φ '' (S₁ : Set (Fin m))) ≠ ⊤ := by
    intro htop
    have hdim := congrArg (fun K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) ↦ Module.finrank ℝ K) htop
    rw [finrank_top, finrank_euclideanSpace_fin] at hdim
    have hrange : Φ '' (S₁ : Set (Fin m)) = Set.range (fun i : S₁ ↦ Φ i.1) := by
      ext x; simp
    have hle1 : Module.finrank ℝ (Submodule.span ℝ (Φ '' (S₁ : Set (Fin m)))) ≤ S₁.card := by
      rw [hrange]
      refine (finrank_span_le_card _).trans ?_
      rw [Set.toFinset_range]
      exact Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_coe])
    omega
  have hspan₂ : Submodule.span ℝ (Φ '' (S₂ : Set (Fin m))) ≠ ⊤ := by
    intro htop
    have hdim := congrArg (fun K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) ↦ Module.finrank ℝ K) htop
    rw [finrank_top, finrank_euclideanSpace_fin] at hdim
    have hrange : Φ '' (S₂ : Set (Fin m)) = Set.range (fun i : S₂ ↦ Φ i.1) := by
      ext x; simp
    have hle2 : Module.finrank ℝ (Submodule.span ℝ (Φ '' (S₂ : Set (Fin m)))) ≤ S₂.card := by
      rw [hrange]
      refine (finrank_span_le_card _).trans ?_
      rw [Set.toFinset_range]
      exact Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_coe])
    omega
  obtain ⟨u, hu_orth, hu0⟩ : ∃ u ∈ (Submodule.span ℝ (Φ '' (S₁ : Set (Fin m))))ᗮ, u ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have horth : (Submodule.span ℝ (Φ '' (S₁ : Set (Fin m))))ᗮ = ⊥ :=
      eq_bot_iff.mpr fun x hx ↦ (Submodule.mem_bot ℝ).mpr (hnone x hx)
    exact hspan₁ (Submodule.orthogonal_eq_bot_iff.mp horth)
  obtain ⟨v, hv_orth, hv0⟩ : ∃ v ∈ (Submodule.span ℝ (Φ '' (S₂ : Set (Fin m))))ᗮ, v ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have horth : (Submodule.span ℝ (Φ '' (S₂ : Set (Fin m))))ᗮ = ⊥ :=
      eq_bot_iff.mpr fun x hx ↦ (Submodule.mem_bot ℝ).mpr (hnone x hx)
    exact hspan₂ (Submodule.orthogonal_eq_bot_iff.mp horth)
  have hu_inner : ∀ i ∈ S₁, ⟪Φ i, u⟫_ℝ = 0 := fun i hi ↦
    Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (Set.mem_image_of_mem Φ hi)) hu_orth
  have hv_inner : ∀ i ∈ S₂, ⟪Φ i, v⟫_ℝ = 0 := fun i hi ↦
    Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (Set.mem_image_of_mem Φ hi)) hv_orth
  obtain ⟨c, hc, hfg⟩ := hPR (u + v) (u - v) (fun i ↦ by
    by_cases hi : i ∈ S₁
    · have hui : ⟪u, Φ i⟫_ℝ = 0 := by rw [real_inner_comm]; exact hu_inner i hi
      simp [inner_add_left, inner_sub_left, hui, norm_neg]
    · have hi2 : i ∈ S₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
      have hvi : ⟪v, Φ i⟫_ℝ = 0 := by rw [real_inner_comm]; exact hv_inner i hi2
      simp [inner_add_left, inner_sub_left, hvi])
  have hc_cases : c = 1 ∨ c = -1 := by
    rw [Real.norm_eq_abs, abs_eq (zero_le_one' ℝ)] at hc
    exact hc
  rcases hc_cases with rfl | rfl
  · rw [one_smul, sub_eq_add_neg] at hfg
    have : v = -v := add_left_cancel hfg
    have : (2 : ℝ) • v = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr this
    exact hv0 ((smul_eq_zero.mp this).resolve_left two_ne_zero)
  · rw [neg_one_smul, neg_sub] at hfg
    have : u + v = v - u := hfg
    have : u = -u := by
      have h1 := congrArg (fun w ↦ w - v) this
      simpa [add_sub_cancel_right, sub_sub_cancel_left] using h1
    have : (2 : ℝ) • u = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr this
    exact hu0 ((smul_eq_zero.mp this).resolve_left two_ne_zero)

/-- If $m \ge 2n - 1$ and $\Phi = \{\phi_i\}_{i \in I_m}$ is full spark in $\mathbb{R}^n$, then
$\Phi$ does phase retrieval. -/
theorem doesPhaseRetrieval_of_isFullSpark {n m : ℕ}
    {Φ : Fin m → EuclideanSpace ℝ (Fin n)} (hm : 2 * n - 1 ≤ m) (hspark : IsFullSpark Φ) :
    DoesPhaseRetrieval ℝ Φ := by
  classical
  by_cases hn : n = 0
  · subst hn
    intro f g _
    refine ⟨1, norm_one, ?_⟩
    rw [one_smul]
    ext i
    exact Fin.elim0 i
  intro f g hfg
  let S_sub : Finset (Fin m) := Finset.univ.filter (fun i : Fin m ↦ ⟪f - g, Φ i⟫_ℝ = 0)
  let S_add : Finset (Fin m) := Finset.univ.filter (fun i : Fin m ↦ ⟪f + g, Φ i⟫_ℝ = 0)
  have huniv : S_sub ∪ S_add = Finset.univ := by
    ext i
    simp only [Finset.mem_union, S_sub, S_add, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    have hi := hfg i
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_eq_abs] at hi
    rw [inner_sub_left, inner_add_left, sub_eq_zero, add_eq_zero_iff_eq_neg]
    exact hi
  have hcards : 2 * n - 1 ≤ S_sub.card + S_add.card := by
    calc 2 * n - 1 ≤ m := hm
      _ = (Finset.univ : Finset (Fin m)).card := (Finset.card_fin m).symm
      _ = (S_sub ∪ S_add).card := by rw [huniv]
      _ ≤ S_sub.card + S_add.card := Finset.card_union_le S_sub S_add
  have hspan_eq_top : ∀ s : Finset (Fin m), n ≤ s.card →
      Submodule.span ℝ (Φ '' (s : Set (Fin m))) = ⊤ := by
    intro s hs
    obtain ⟨t, hts, htcard⟩ := Finset.exists_subset_card_eq hs
    have hli : LinearIndependent ℝ (fun i : t ↦ Φ i.1) := hspark t htcard.le
    have hspant : Submodule.span ℝ (Φ '' (t : Set (Fin m))) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_euclideanSpace_fin]
      have hrange : Φ '' (t : Set (Fin m)) = Set.range (fun i : t ↦ Φ i.1) := by
        ext x; simp
      rw [hrange, finrank_span_eq_card hli, Fintype.card_coe, htcard]
    exact top_le_iff.mp (hspant ▸ Submodule.span_mono (Set.image_mono hts))
  have horth_zero : ∀ s : Finset (Fin m), n ≤ s.card →
      ∀ w : EuclideanSpace ℝ (Fin n), (∀ i ∈ s, ⟪w, Φ i⟫_ℝ = 0) → w = 0 := by
    intro s hs w hw
    have hw_orth : w ∈ (Submodule.span ℝ (Φ '' (s : Set (Fin m))))ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro y hy
      induction hy using Submodule.span_induction with
      | mem x hx =>
        rcases hx with ⟨i, hi, rfl⟩
        rw [real_inner_comm]
        exact hw i hi
      | zero => exact inner_zero_left w
      | add x₁ x₂ _ _ ih₁ ih₂ => rw [inner_add_left, ih₁, ih₂, add_zero]
      | smul a x _ ih => rw [inner_smul_left, ih, mul_zero]
    rw [hspan_eq_top s hs, Submodule.top_orthogonal_eq_bot] at hw_orth
    exact (Submodule.mem_bot ℝ).mp hw_orth
  by_cases h1 : n ≤ S_sub.card
  · have hfg0 : f - g = 0 := horth_zero S_sub h1 (f - g) fun i hi ↦ (Finset.mem_filter.mp hi).2
    exact ⟨1, norm_one, by rw [one_smul]; exact sub_eq_zero.mp hfg0⟩
  · have h2 : n ≤ S_add.card := by omega
    have hfg0 : f + g = 0 := horth_zero S_add h2 (f + g) fun i hi ↦ (Finset.mem_filter.mp hi).2
    exact ⟨-1, by norm_num, by rw [neg_one_smul]; exact add_eq_zero_iff_eq_neg.mp hfg0⟩

/-- A family of $2n - 1$ vectors in $\mathbb{R}^n$ ($n \ge 1$) does phase retrieval if and only if
it is full spark. -/
theorem doesPhaseRetrieval_iff_isFullSpark {n : ℕ} (hn : 1 ≤ n)
    (Φ : Fin (2 * n - 1) → EuclideanSpace ℝ (Fin n)) :
    DoesPhaseRetrieval ℝ Φ ↔ IsFullSpark Φ := by
  classical
  refine ⟨fun hPR s hs ↦ ?_, doesPhaseRetrieval_of_isFullSpark le_rfl⟩
  by_contra hnotli
  obtain ⟨t, hst, htcard⟩ : ∃ t : Finset (Fin (2 * n - 1)), s ⊆ t ∧ t.card = n := by
    have huniv : n ≤ Fintype.card (Fin (2 * n - 1)) := by
      rw [Fintype.card_fin]; omega
    exact Finset.exists_superset_card_eq hs huniv
  have ht_notli : ¬ LinearIndependent ℝ (fun i : t ↦ Φ i.1) := by
    intro hli
    have hinj : Function.Injective (fun i : s ↦ (⟨i.1, hst i.2⟩ : t)) := by
      intro a b hab
      exact Subtype.ext (congrArg (Subtype.val : t → Fin (2 * n - 1)) hab)
    exact hnotli (hli.comp _ hinj)
  have hspan_t : Submodule.span ℝ (Φ '' (t : Set (Fin (2 * n - 1)))) ≠ ⊤ := by
    intro htop
    have hrange : Φ '' (t : Set (Fin (2 * n - 1))) = Set.range (fun i : t ↦ Φ i.1) := by
      ext x; simp
    rw [hrange] at htop
    have hcard_eq : Fintype.card t = Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
      rw [Fintype.card_coe, htcard, finrank_euclideanSpace_fin]
    exact ht_notli (linearIndependent_of_top_le_span_of_card_eq_finrank htop.ge hcard_eq)
  let tc : Finset (Fin (2 * n - 1)) := Finset.univ \ t
  have htc_card : tc.card = n - 1 := by
    have hpart := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ t)
    change tc.card + t.card = Fintype.card (Fin (2 * n - 1)) at hpart
    rw [Fintype.card_fin, htcard] at hpart
    omega
  have hspan_tc : Submodule.span ℝ (Φ '' (tc : Set (Fin (2 * n - 1)))) ≠ ⊤ := by
    intro htop
    have hdim := congrArg (fun K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) ↦ Module.finrank ℝ K) htop
    rw [finrank_top, finrank_euclideanSpace_fin] at hdim
    have hrange : Φ '' (tc : Set (Fin (2 * n - 1))) = Set.range (fun i : tc ↦ Φ i.1) := by
      ext x; simp
    have hle :
        Module.finrank ℝ (Submodule.span ℝ (Φ '' (tc : Set (Fin (2 * n - 1))))) ≤ tc.card := by
      rw [hrange]
      refine (finrank_span_le_card _).trans ?_
      rw [Set.toFinset_range]
      exact Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_coe])
    omega
  obtain ⟨u, hu_orth, hu0⟩ :
      ∃ u ∈ (Submodule.span ℝ (Φ '' (t : Set (Fin (2 * n - 1)))))ᗮ, u ≠ 0 := by
    by_contra hnone; push Not at hnone
    exact hspan_t (Submodule.orthogonal_eq_bot_iff.mp
      (eq_bot_iff.mpr fun x hx ↦ (Submodule.mem_bot ℝ).mpr (hnone x hx)))
  obtain ⟨v, hv_orth, hv0⟩ :
      ∃ v ∈ (Submodule.span ℝ (Φ '' (tc : Set (Fin (2 * n - 1)))))ᗮ, v ≠ 0 := by
    by_contra hnone; push Not at hnone
    exact hspan_tc (Submodule.orthogonal_eq_bot_iff.mp
      (eq_bot_iff.mpr fun x hx ↦ (Submodule.mem_bot ℝ).mpr (hnone x hx)))
  obtain ⟨c, hc, hfg⟩ := hPR (u + v) (u - v) (fun i ↦ by
    by_cases hi : i ∈ t
    · have hui : ⟪u, Φ i⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact Submodule.inner_right_of_mem_orthogonal
          (Submodule.subset_span (Set.mem_image_of_mem Φ hi)) hu_orth
      simp [inner_add_left, inner_sub_left, hui, norm_neg]
    · have hitc : i ∈ tc := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
      have hvi : ⟪v, Φ i⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact Submodule.inner_right_of_mem_orthogonal
          (Submodule.subset_span (Set.mem_image_of_mem Φ hitc)) hv_orth
      simp [inner_add_left, inner_sub_left, hvi])
  rw [Real.norm_eq_abs, abs_eq (zero_le_one' ℝ)] at hc
  rcases hc with rfl | rfl
  · rw [one_smul, sub_eq_add_neg] at hfg
    have : v = -v := add_left_cancel hfg
    have : (2 : ℝ) • v = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr this
    exact hv0 ((smul_eq_zero.mp this).resolve_left two_ne_zero)
  · rw [neg_one_smul, neg_sub] at hfg
    have : u = -u := by
      have h1 := congrArg (fun w ↦ w - v) hfg
      simpa [add_sub_cancel_right, sub_sub_cancel_left] using h1
    have : (2 : ℝ) • u = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr this
    exact hu0 ((smul_eq_zero.mp this).resolve_left two_ne_zero)

end FullSpark

/-! ### Complement property in real Hilbert spaces (Cahill–Casazza–Daubechies) -/

section ComplementProperty

variable {H : Type*} {ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A family of vectors $\{\phi_i\}_{i \in I}$ in a Hilbert space $\mathcal{H}$ has the
*complement property* if for every subset $\sigma \subseteq I$, either
$\overline{\mathrm{span}}\{\phi_i\}_{i \in \sigma} = \mathcal{H}$ or
$\overline{\mathrm{span}}\{\phi_i\}_{i \in \sigma^c} = \mathcal{H}$. -/
def HasComplementProperty (Φ : ι → H) : Prop :=
  ∀ σ : Set ι,
    (Submodule.span ℝ (Φ '' σ)).topologicalClosure = ⊤ ∨
    (Submodule.span ℝ (Φ '' σᶜ)).topologicalClosure = ⊤

/-- Cahill–Casazza–Daubechies characterization: in a real Hilbert space $\mathcal{H}$, a family
$\Phi = \{\phi_i\}_{i \in I}$ does phase retrieval if and only if it has the complement property. -/
theorem doesPhaseRetrieval_iff_hasComplementProperty (Φ : ι → H) :
    DoesPhaseRetrieval ℝ Φ ↔ HasComplementProperty Φ := by
  constructor
  · intro hPR σ
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨h1, h2⟩
    have horth1 : (Submodule.span ℝ (Φ '' σ))ᗮ ≠ ⊥ := by
      intro hb
      rw [← Submodule.orthogonal_closure] at hb
      exact h1 (Submodule.orthogonal_eq_bot_iff.mp hb)
    have horth2 : (Submodule.span ℝ (Φ '' σᶜ))ᗮ ≠ ⊥ := by
      intro hb
      rw [← Submodule.orthogonal_closure] at hb
      exact h2 (Submodule.orthogonal_eq_bot_iff.mp hb)
    obtain ⟨u, hu_mem, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth1
    obtain ⟨v, hv_mem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth2
    obtain ⟨c, hc, hfg⟩ := hPR (u + v) (u - v) (fun i ↦ by
      by_cases hi : i ∈ σ
      · have hui : ⟪u, Φ i⟫_ℝ = 0 := by
          rw [real_inner_comm]
          exact Submodule.inner_right_of_mem_orthogonal
            (Submodule.subset_span (Set.mem_image_of_mem Φ hi)) hu_mem
        simp [inner_add_left, inner_sub_left, hui, norm_neg]
      · have hvi : ⟪v, Φ i⟫_ℝ = 0 := by
          rw [real_inner_comm]
          exact Submodule.inner_right_of_mem_orthogonal
            (Submodule.subset_span (Set.mem_image_of_mem Φ hi)) hv_mem
        simp [inner_add_left, inner_sub_left, hvi])
    rw [Real.norm_eq_abs, abs_eq (zero_le_one' ℝ)] at hc
    rcases hc with rfl | rfl
    · rw [one_smul, sub_eq_add_neg] at hfg
      have : v = -v := add_left_cancel hfg
      have : (2 : ℝ) • v = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr this
      exact hv0 ((smul_eq_zero.mp this).resolve_left two_ne_zero)
    · rw [neg_one_smul, neg_sub] at hfg
      have : u = -u := by
        have h1' := congrArg (fun w ↦ w - v) hfg
        simpa [add_sub_cancel_right, sub_sub_cancel_left] using h1'
      have : (2 : ℝ) • u = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr this
      exact hu0 ((smul_eq_zero.mp this).resolve_left two_ne_zero)
  · intro hcomp f g hfg
    let σ : Set ι := {i : ι | ⟪f - g, Φ i⟫_ℝ = 0}
    rcases hcomp σ with h1 | h2
    · have horth : f - g ∈ (Submodule.span ℝ (Φ '' σ))ᗮ := by
        rw [Submodule.mem_orthogonal]
        intro y hy
        induction hy using Submodule.span_induction with
        | mem x hx =>
          rcases hx with ⟨i, hi, rfl⟩
          rw [real_inner_comm]
          exact hi
        | zero => exact inner_zero_left (f - g)
        | add x₁ x₂ _ _ ih₁ ih₂ => rw [inner_add_left, ih₁, ih₂, add_zero]
        | smul a x _ ih => rw [inner_smul_left, ih, mul_zero]
      have horth_cl : f - g ∈ ((Submodule.span ℝ (Φ '' σ)).topologicalClosure)ᗮ := by
        rwa [Submodule.orthogonal_closure]
      rw [h1, Submodule.top_orthogonal_eq_bot] at horth_cl
      exact ⟨1, norm_one, by
        rw [one_smul]
        exact sub_eq_zero.mp ((Submodule.mem_bot ℝ).mp horth_cl)⟩
    · have horth : f + g ∈ (Submodule.span ℝ (Φ '' σᶜ))ᗮ := by
        rw [Submodule.mem_orthogonal]
        intro y hy
        induction hy using Submodule.span_induction with
        | mem x hx =>
          rcases hx with ⟨i, hi, rfl⟩
          rw [real_inner_comm]
          have hi' := hfg i
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_eq_abs] at hi'
          rcases hi' with hEq | hNeg
          · exfalso
            apply hi
            rw [mem_ofPred_eq, inner_sub_left, sub_eq_zero]
            exact hEq
          · rw [inner_add_left, add_eq_zero_iff_eq_neg]
            exact hNeg
        | zero => exact inner_zero_left (f + g)
        | add x₁ x₂ _ _ ih₁ ih₂ =>
          rw [inner_add_left, ih₁, ih₂, add_zero]
        | smul a x _ ih => rw [inner_smul_left, ih, mul_zero]
      have horth_cl : f + g ∈ ((Submodule.span ℝ (Φ '' σᶜ)).topologicalClosure)ᗮ := by
        rwa [Submodule.orthogonal_closure]
      rw [h2, Submodule.top_orthogonal_eq_bot] at horth_cl
      exact ⟨-1, by norm_num, by
        rw [neg_one_smul]
        exact add_eq_zero_iff_eq_neg.mp ((Submodule.mem_bot ℝ).mp horth_cl)⟩

end ComplementProperty

end Papers.arxiv_2408_05317
