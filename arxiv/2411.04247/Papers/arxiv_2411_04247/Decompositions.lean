module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Bagarello, Sergiusz Kuzel, "On
   Positive Vectors in Indefinite Inner Product Spaces", arXiv:2411.04247,
   https://arxiv.org/abs/2411.04247. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2411_04247/README.md.
-/

public import Papers.arxiv_2411_04247.Defs
public import PaperLib.Analysis.InnerProductSpace.KreinSpace
public import PaperLib.Analysis.InnerProductSpace.MetricAmended
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
public import TauCeti.LinearAlgebra.Matrix.Pauli
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Basic.Real.Sign
public import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Hilbert Completions, Norm Equivalence, Polar Form, and Pauli Example

Formalization of Section 3.1 (lines 629--777) of Bagarello--Kużel, *"On Positive Vectors in
Indefinite Inner Product Spaces"* (`arXiv:2411.04247v1`), under standard Lean axioms.

## Main declarations

- `DecompExt`, `decompCoe`, `decompEmbed`, `symmExt`, `symmExtCLM`,
  `isFundamentalSymmetry_symmExtCLM`: Hilbert completion $\mathcal{H}_{\mathcal{L}}$ of
  `DecompSpace hB L` and its Krein space structure with fundamental symmetry $J_{\mathcal{L}}$.
- `EquivalentDecompNorms`, `symmExtOther`, `metricOp`, `isStrictlyPositive_metricOp`,
  `ups131b_tfae`, `decompExtEquiv`, `metricAmendedEquivDecompExt`: Theorem `ups131b` and the
  metric-amended realization of $(\mathcal{H}_{ext}, \langle\cdot,\cdot\rangle_{\mathcal{M}})$.
- `polarLogOp`, `ups1`: Proposition `ups1` ($Q = \ln(J_{\mathcal{L}} J_{\mathcal{M}})$).
- `pauliForm`, `pauliDecomp`, `disproof_uuu1_polar_param`, `disproof_uuu1_JM_formula`,
  `pauli_polar_param`, `pauliRotatedSymm_eq`, `pauliRotatedDecomp`: Example `uuu1` on
  $\mathbb{C}^2$, counterexamples to the two literal errors in `main.tex`, and repaired formulas.

## Source correspondence

From `main.tex` (`arXiv:2411.04247v1`, Section 3.1, L629--777):
- Theorem `ups131b` (L629--683) and Hilbert completion / metric identification (L649--650,
  L685--692).
- Proposition `ups1` (L693--716).
- Example `uuu1` (L720--776).

## Formalization Notes

1. `main.tex:650` writes $|[f, f]| \le \|f\|_{\mathcal{X}}$ without the square; the true
   Cauchy--Schwarz bound is `‖B f f‖ ≤ L.decompNorm f ^ 2` (`norm_form_self_le_decompNorm_sq`).
2. `main.tex:757-759` defines $\rho = (\mathrm{sgn}\,q_3)\sqrt{q_2^2 + q_3^2}$ while setting
   $\cos\xi = q_2/\sqrt{q_2^2+q_3^2}$, failing for $q_3 < 0$ and $q_3 = 0$
   (`disproof_uuu1_polar_param`); repaired in `pauli_polar_param`.
3. `main.tex:765` prints `- i \sigma_1 \sinh\rho \sin\xi` instead of
   `- i \sigma_2 \sinh\rho \sin\xi` (`disproof_uuu1_JM_formula`); repaired in
   `pauliRotatedSymm_eq`.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_04247

open Complex InnerProductSpace

open scoped ComplexConjugate InnerProductSpace

section CompletionAndKrein

variable {H : Type*} [AddCommGroup H] [Module ℂ H]
  {B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ} (hB : B.IsSymm) (L : FundamentalDecomp B)

/-- The Hilbert space completion $\mathcal{H}_{\mathcal{L}}$ of `(H, ⟨·, ·⟩_L)`. -/
abbrev DecompExt : Type _ :=
  UniformSpace.Completion (DecompSpace hB L)

/-- Canonical linear isometric embedding of `DecompSpace hB L` into `DecompExt hB L`. -/
def decompCoe : DecompSpace hB L →ₗᵢ[ℂ] DecompExt hB L :=
  UniformSpace.Completion.toComplₗᵢ

theorem decompCoe_def :
    (decompCoe hB L : DecompSpace hB L → DecompExt hB L) =
      ((↑) : DecompSpace hB L → DecompExt hB L) := by
  rw [decompCoe]; rfl

theorem decompCoe_apply (u : DecompSpace hB L) :
    decompCoe hB L u = (u : DecompExt hB L) := by
  rw [decompCoe_def]

theorem denseRange_decompCoe : DenseRange (decompCoe hB L) := by
  simpa only [decompCoe_def] using
    (UniformSpace.Completion.denseRange_coe (α := DecompSpace hB L))

/-- Canonical `ℂ`-linear embedding of `H` into the completion `DecompExt hB L`. -/
def decompEmbed : H →ₗ[ℂ] DecompExt hB L :=
  (decompCoe hB L).toLinearMap.comp (DecompSpace.equiv (hB := hB) (L := L)).toLinearMap

theorem decompEmbed_def :
    decompEmbed hB L =
      (decompCoe hB L).toLinearMap.comp (DecompSpace.equiv (hB := hB) (L := L)).toLinearMap := by
  rw [decompEmbed]

theorem decompEmbed_apply (f : H) :
    decompEmbed hB L f = ((⟨f⟩ : DecompSpace hB L) : DecompExt hB L) := by
  rw [decompEmbed_def]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, DecompSpace.equiv_apply,
    LinearIsometry.coe_toLinearMap, decompCoe_apply]

theorem denseRange_decompEmbed : DenseRange (decompEmbed hB L) := by
  have hrange : Set.range (decompEmbed hB L) = Set.range (decompCoe hB L) := by
    ext x
    simp only [Set.mem_range, decompEmbed_apply, decompCoe_apply]
    exact ⟨fun ⟨f, h⟩ ↦ ⟨⟨f⟩, h⟩, fun ⟨⟨f⟩, h⟩ ↦ ⟨f, h⟩⟩
  rw [DenseRange, hrange]
  exact denseRange_decompCoe hB L

private theorem decompExt_clm_inner_eq {K₁ K₂ : Type*} [NormedAddCommGroup K₁]
    [InnerProductSpace ℂ K₁] [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂]
    (A C : DecompExt hB L →L[ℂ] K₁) (D E : DecompExt hB L →L[ℂ] K₂)
    (hfg : ∀ f g : H,
      ⟪A (decompEmbed hB L f), C (decompEmbed hB L g)⟫_ℂ =
        ⟪D (decompEmbed hB L f), E (decompEmbed hB L g)⟫_ℂ)
    (u v : DecompExt hB L) : ⟪A u, C v⟫_ℂ = ⟪D u, E v⟫_ℂ := by
  refine (denseRange_decompEmbed hB L).induction ?_ (isClosed_eq (by fun_prop) (by fun_prop)) u
  rintro _ ⟨f, rfl⟩
  refine (denseRange_decompEmbed hB L).induction ?_ (isClosed_eq (by fun_prop) (by fun_prop)) v
  rintro _ ⟨g, rfl⟩
  exact hfg f g

@[simp]
theorem norm_decompEmbed (f : H) : ‖decompEmbed hB L f‖ = L.decompNorm f := by
  rw [decompEmbed_apply, UniformSpace.Completion.norm_coe, DecompSpace.norm_eq]

@[simp]
theorem inner_decompEmbed (f g : H) :
    ⟪decompEmbed hB L f, decompEmbed hB L g⟫_ℂ = L.decompInner f g := by
  rw [decompEmbed_apply, decompEmbed_apply, UniformSpace.Completion.inner_coe,
    DecompSpace.inner_eq]

private theorem symmExt_inv_aux (u : DecompExt hB L) :
    let f := (DecompSpace.symmLIE (hB := hB) (L := L)).toLinearIsometry.completion
    f (f u) = u := by
  intro f
  refine UniformSpace.Completion.induction_on u
    (isClosed_eq (f.continuous.comp f.continuous) continuous_id) fun v ↦ ?_
  rw [LinearIsometry.completion_apply_coe, LinearIsometry.completion_apply_coe]
  change (((DecompSpace.symmLIE (hB := hB) (L := L)
      (DecompSpace.symmLIE (hB := hB) (L := L) v) : DecompSpace hB L) : DecompExt hB L)) =
    (v : DecompExt hB L)
  simp only [DecompSpace.symmLIE_apply, L.toSymm_involutive]

/-- Extension of `DecompSpace.symmLIE` to a unitary involution on `DecompExt hB L`. -/
def symmExt : DecompExt hB L ≃ₗᵢ[ℂ] DecompExt hB L :=
  let f := (DecompSpace.symmLIE (hB := hB) (L := L)).toLinearIsometry.completion
  { __ := f
    invFun := f
    left_inv := fun u ↦ symmExt_inv_aux hB L u
    right_inv := fun u ↦ symmExt_inv_aux hB L u }

theorem symmExt_def :
    (symmExt hB L : DecompExt hB L → DecompExt hB L) =
      (DecompSpace.symmLIE (hB := hB) (L := L)).toLinearIsometry.completion := by
  rw [symmExt]; rfl

@[simp]
theorem symmExt_symm : (symmExt hB L).symm = symmExt hB L := by
  ext u; rw [symmExt]; rfl

@[simp]
theorem symmExt_decompCoe (u : DecompSpace hB L) :
    symmExt hB L (decompCoe hB L u) = decompCoe hB L (DecompSpace.symmLIE u) := by
  rw [symmExt_def, decompCoe_apply, decompCoe_apply]
  exact LinearIsometry.completion_apply_coe
    (DecompSpace.symmLIE (hB := hB) (L := L)).toLinearIsometry u

@[simp]
theorem symmExt_decompEmbed (f : H) :
    symmExt hB L (decompEmbed hB L f) = decompEmbed hB L (L.toSymm f) := by
  rw [decompEmbed_apply, decompEmbed_apply, ← decompCoe_apply hB L ⟨f⟩,
    ← decompCoe_apply hB L ⟨L.toSymm f⟩, symmExt_decompCoe, DecompSpace.symmLIE_apply]

@[simp]
theorem symmExt_involutive (u : DecompExt hB L) :
    symmExt hB L (symmExt hB L u) = u :=
  (symmExt hB L).left_inv u

/-- The extended fundamental symmetry $J_{\mathcal{L}}$ as a bounded linear operator on
`DecompExt hB L`. -/
def symmExtCLM : DecompExt hB L →L[ℂ] DecompExt hB L :=
  (symmExt hB L : DecompExt hB L →L[ℂ] DecompExt hB L)

theorem symmExtCLM_def :
    symmExtCLM hB L = (symmExt hB L : DecompExt hB L →L[ℂ] DecompExt hB L) := by
  rw [symmExtCLM]

theorem symmExtCLM_apply (u : DecompExt hB L) :
    symmExtCLM hB L u = symmExt hB L u := by
  rw [symmExtCLM_def]; rfl

@[simp]
theorem symmExtCLM_decompEmbed (f : H) :
    symmExtCLM hB L (decompEmbed hB L f) = decompEmbed hB L (L.toSymm f) := by
  rw [symmExtCLM_apply, symmExt_decompEmbed]

@[simp]
theorem symmExtCLM_involutive (u : DecompExt hB L) :
    symmExtCLM hB L (symmExtCLM hB L u) = u := by
  rw [symmExtCLM_apply, symmExtCLM_apply, symmExt_involutive]

@[simp]
theorem symmExtCLM_comp_self :
    (symmExtCLM hB L).comp (symmExtCLM hB L) = ContinuousLinearMap.id ℂ (DecompExt hB L) := by
  ext u
  rw [ContinuousLinearMap.comp_apply, symmExtCLM_involutive, ContinuousLinearMap.id_apply]

theorem isFundamentalSymmetry_symmExtCLM :
    IsFundamentalSymmetry (symmExtCLM hB L) := by
  refine ⟨?_, symmExtCLM_comp_self hB L⟩
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  change ⟪symmExtCLM hB L u, v⟫_ℂ = ⟪u, symmExtCLM hB L v⟫_ℂ
  refine decompExt_clm_inner_eq hB L (symmExtCLM hB L) (.id ℂ _) (.id ℂ _)
    (symmExtCLM hB L) (fun f g ↦ ?_) u v
  simp only [ContinuousLinearMap.id_apply, symmExtCLM_decompEmbed, inner_decompEmbed]
  exact L.decompInner_toSymm_left hB f g

theorem kreinInner_symmExtCLM_decompEmbed (f g : H) :
    kreinInner (symmExtCLM hB L) (decompEmbed hB L f) (decompEmbed hB L g) = B g f := by
  rw [kreinInner_apply, symmExtCLM_decompEmbed, inner_decompEmbed]
  exact (L.form_eq_decompInner_toSymm g f).symm

theorem form_eq_kreinInner_symmExtCLM (f g : H) :
    B f g = kreinInner (symmExtCLM hB L) (decompEmbed hB L g) (decompEmbed hB L f) :=
  (kreinInner_symmExtCLM_decompEmbed hB L g f).symm

theorem form_eq_inner_symmExtCLM (f g : H) :
    B f g = ⟪symmExtCLM hB L (decompEmbed hB L f), decompEmbed hB L g⟫_ℂ := by
  rw [form_eq_kreinInner_symmExtCLM hB L, kreinInner_apply]

include hB in
theorem norm_form_le_decompNorm_mul (f g : H) :
    ‖B f g‖ ≤ L.decompNorm f * L.decompNorm g := by
  rw [form_eq_inner_symmExtCLM hB L f g]
  have h1 := norm_inner_le_norm (𝕜 := ℂ) (symmExtCLM hB L (decompEmbed hB L f))
    (decompEmbed hB L g)
  rwa [(isFundamentalSymmetry_symmExtCLM hB L).norm_map (decompEmbed hB L f),
    norm_decompEmbed, norm_decompEmbed] at h1

include hB in
theorem norm_form_self_le_decompNorm_sq (f : H) :
    ‖B f f‖ ≤ L.decompNorm f ^ 2 := by
  simpa only [sq] using norm_form_le_decompNorm_mul hB L f f

include hB in
theorem not_forall_norm_form_self_le_decompNorm (hf : ∃ f : H, B f f ≠ 0) :
    ¬ ∀ f : H, ‖B f f‖ ≤ L.decompNorm f := by
  obtain ⟨f, hff⟩ := hf
  intro hle
  have hnf_pos : 0 < L.decompNorm f := by
    have hsq := (norm_pos_iff.mpr hff).trans_le (norm_form_self_le_decompNorm_sq hB L f)
    exact lt_of_le_of_ne (L.decompNorm_nonneg f) (sq_pos_iff.mp hsq).symm
  set t : ℝ := 2 * L.decompNorm f / ‖B f f‖
  have ht_pos : 0 < t := by positivity
  have hspec := hle ((t : ℂ) • f)
  have hnorm_smul : L.decompNorm ((t : ℂ) • f) = t * L.decompNorm f := by
    rw [← norm_decompEmbed hB L, map_smul, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg ht_pos.le, norm_decompEmbed]
  have hB_smul : ‖B ((t : ℂ) • f) ((t : ℂ) • f)‖ = t ^ 2 * ‖B f f‖ := by
    have h1 : B ((t : ℂ) • f) ((t : ℂ) • f) = ((t ^ 2 : ℝ) : ℂ) * B f f := by
      rw [map_smul, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
        Complex.conj_ofReal]
      push_cast; ring
    rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg t)]
  rw [hB_smul, hnorm_smul] at hspec
  have hmul : t ^ 2 * ‖B f f‖ = 2 * (t * L.decompNorm f) := by
    simp only [t]; field_simp
  linarith [mul_pos ht_pos hnf_pos]

end CompletionAndKrein

section TheoremUps131b

variable {H : Type*} [AddCommGroup H] [Module ℂ H] {B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ}

/-- Two fundamental decompositions `L` and `M` of `(H, B)` induce equivalent norms when each
`decompNorm` is bounded by a positive constant multiple of the other (`main.tex:631, 640`). -/
def EquivalentDecompNorms (L M : FundamentalDecomp B) : Prop :=
  (∃ α₁ : ℝ, 0 < α₁ ∧ ∀ f : H, L.decompNorm f ≤ α₁ * M.decompNorm f) ∧
    (∃ α₂ : ℝ, 0 < α₂ ∧ ∀ f : H, M.decompNorm f ≤ α₂ * L.decompNorm f)

theorem equivalentDecompNorms_def (L M : FundamentalDecomp B) :
    EquivalentDecompNorms L M =
      ((∃ α₁ : ℝ, 0 < α₁ ∧ ∀ f : H, L.decompNorm f ≤ α₁ * M.decompNorm f) ∧
        (∃ α₂ : ℝ, 0 < α₂ ∧ ∀ f : H, M.decompNorm f ≤ α₂ * L.decompNorm f)) := by
  rw [EquivalentDecompNorms]

theorem equivalentDecompNorms_iff {L M : FundamentalDecomp B} :
    EquivalentDecompNorms L M ↔
      (∃ α₁ : ℝ, 0 < α₁ ∧ ∀ f : H, L.decompNorm f ≤ α₁ * M.decompNorm f) ∧
        (∃ α₂ : ℝ, 0 < α₂ ∧ ∀ f : H, M.decompNorm f ≤ α₂ * L.decompNorm f) := by
  rw [equivalentDecompNorms_def]

theorem EquivalentDecompNorms.refl (L : FundamentalDecomp B) : EquivalentDecompNorms L L :=
  ⟨⟨1, zero_lt_one, fun f ↦ by rw [one_mul]⟩, ⟨1, zero_lt_one, fun f ↦ by rw [one_mul]⟩⟩

theorem EquivalentDecompNorms.symm {L M : FundamentalDecomp B}
    (h : EquivalentDecompNorms L M) : EquivalentDecompNorms M L :=
  ⟨h.2, h.1⟩

theorem EquivalentDecompNorms.trans {L M N : FundamentalDecomp B}
    (hLM : EquivalentDecompNorms L M) (hMN : EquivalentDecompNorms M N) :
    EquivalentDecompNorms L N := by
  obtain ⟨⟨α₁, hα₁, h₁⟩, ⟨α₂, hα₂, h₂⟩⟩ := hLM
  obtain ⟨⟨β₁, hβ₁, h₃⟩, ⟨β₂, hβ₂, h₄⟩⟩ := hMN
  refine ⟨⟨α₁ * β₁, mul_pos hα₁ hβ₁, fun f ↦ ?_⟩, ⟨β₂ * α₂, mul_pos hβ₂ hα₂, fun f ↦ ?_⟩⟩
  · exact (h₁ f).trans ((mul_le_mul_of_nonneg_left (h₃ f) hα₁.le).trans_eq (mul_assoc _ _ _).symm)
  · exact (h₄ f).trans ((mul_le_mul_of_nonneg_left (h₂ f) hβ₂.le).trans_eq (mul_assoc _ _ _).symm)

theorem EquivalentDecompNorms.bounded_symm_left (hB : B.IsSymm)
    {L M : FundamentalDecomp B} (h : EquivalentDecompNorms L M) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : H, L.decompNorm (M.toSymm f) ≤ C * L.decompNorm f := by
  obtain ⟨⟨α₁, hα₁, h₁⟩, ⟨α₂, hα₂, h₂⟩⟩ := h
  refine ⟨α₁ * α₂, mul_pos hα₁ hα₂, fun f ↦ ?_⟩
  calc L.decompNorm (M.toSymm f) ≤ α₁ * M.decompNorm (M.toSymm f) := h₁ _
    _ = α₁ * M.decompNorm f := by rw [M.decompNorm_toSymm hB]
    _ ≤ α₁ * (α₂ * L.decompNorm f) := mul_le_mul_of_nonneg_left (h₂ f) hα₁.le
    _ = (α₁ * α₂) * L.decompNorm f := (mul_assoc _ _ _).symm

theorem EquivalentDecompNorms.bounded_symm_right (hB : B.IsSymm)
    {L M : FundamentalDecomp B} (h : EquivalentDecompNorms L M) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : H, M.decompNorm (L.toSymm f) ≤ C * M.decompNorm f :=
  h.symm.bounded_symm_left hB

/-- Continuous extension of `M.toSymm` to `DecompExt hB L` assuming `M.toSymm` is bounded in
`(H, ⟨·, ·⟩_L)`. -/
def symmExtOther (hB : B.IsSymm) (L M : FundamentalDecomp B)
    (hC : ∃ C : ℝ, 0 < C ∧ ∀ f : H, L.decompNorm (M.toSymm f) ≤ C * L.decompNorm f) :
    DecompExt hB L →L[ℂ] DecompExt hB L :=
  let T : DecompSpace hB L →ₗ[ℂ] DecompExt hB L :=
    (decompEmbed hB L).comp
      (M.toSymm.comp (DecompSpace.equiv (hB := hB) (L := L)).symm.toLinearMap)
  (T.mkContinuous (Classical.choose hC) fun u ↦ by
    have hspec := (Classical.choose_spec hC).2 u.val
    simpa only [T, LinearMap.comp_apply, LinearEquiv.coe_coe, DecompSpace.equiv_symm_apply,
      norm_decompEmbed, DecompSpace.norm_eq] using hspec).fromCompletion

@[simp]
theorem symmExtOther_decompEmbed (hB : B.IsSymm) (L M : FundamentalDecomp B)
    (hC : ∃ C : ℝ, 0 < C ∧ ∀ f : H, L.decompNorm (M.toSymm f) ≤ C * L.decompNorm f) (f : H) :
    symmExtOther hB L M hC (decompEmbed hB L f) = decompEmbed hB L (M.toSymm f) := by
  rw [symmExtOther, decompEmbed_apply, ContinuousLinearMap.fromCompletion_apply_coe,
    LinearMap.mkContinuous_apply]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, DecompSpace.equiv_symm_apply]

@[simp]
theorem symmExtOther_involutive (hB : B.IsSymm) (L M : FundamentalDecomp B)
    (hC : ∃ C : ℝ, 0 < C ∧ ∀ f : H, L.decompNorm (M.toSymm f) ≤ C * L.decompNorm f)
    (u : DecompExt hB L) :
    symmExtOther hB L M hC (symmExtOther hB L M hC u) = u := by
  refine (denseRange_decompEmbed hB L).induction ?_ (isClosed_eq (by fun_prop) continuous_id) u
  rintro _ ⟨f, rfl⟩
  simp only [symmExtOther_decompEmbed, M.toSymm_involutive]

@[simp]
theorem symmExtOther_comp_self (hB : B.IsSymm) (L M : FundamentalDecomp B)
    (hC : ∃ C : ℝ, 0 < C ∧ ∀ f : H, L.decompNorm (M.toSymm f) ≤ C * L.decompNorm f) :
    (symmExtOther hB L M hC).comp (symmExtOther hB L M hC) =
      ContinuousLinearMap.id ℂ (DecompExt hB L) := by
  ext u
  rw [ContinuousLinearMap.comp_apply, symmExtOther_involutive, ContinuousLinearMap.id_apply]

theorem symmExtOther_proof_irrel (hB : B.IsSymm) (L M : FundamentalDecomp B)
    (hC₁ hC₂ : ∃ C : ℝ, 0 < C ∧ ∀ f : H, L.decompNorm (M.toSymm f) ≤ C * L.decompNorm f) :
    symmExtOther hB L M hC₁ = symmExtOther hB L M hC₂ := by
  ext u
  refine (denseRange_decompEmbed hB L).induction ?_ (isClosed_eq (by fun_prop) (by fun_prop)) u
  rintro _ ⟨f, rfl⟩
  simp

/-- The metric operator $\Theta = J_{\mathcal{L}} J_{\mathcal{M}}$ on `DecompExt hB L`. -/
def metricOp (hB : B.IsSymm) (L M : FundamentalDecomp B)
    (hC : ∃ C : ℝ, 0 < C ∧ ∀ f : H, L.decompNorm (M.toSymm f) ≤ C * L.decompNorm f) :
    DecompExt hB L →L[ℂ] DecompExt hB L :=
  (symmExtCLM hB L).comp (symmExtOther hB L M hC)

theorem metricOp_def (hB : B.IsSymm) (L M : FundamentalDecomp B)
    (hC : ∃ C : ℝ, 0 < C ∧ ∀ f : H, L.decompNorm (M.toSymm f) ≤ C * L.decompNorm f) :
    metricOp hB L M hC = (symmExtCLM hB L).comp (symmExtOther hB L M hC) := by
  rw [metricOp]

theorem metricOp_apply (hB : B.IsSymm) (L M : FundamentalDecomp B)
    (hC : ∃ C : ℝ, 0 < C ∧ ∀ f : H, L.decompNorm (M.toSymm f) ≤ C * L.decompNorm f)
    (u : DecompExt hB L) :
    metricOp hB L M hC u = symmExtCLM hB L (symmExtOther hB L M hC u) := by
  rw [metricOp_def, ContinuousLinearMap.comp_apply]

@[simp]
theorem inner_metricOp_decompEmbed (hB : B.IsSymm) (L M : FundamentalDecomp B)
    (hC : ∃ C : ℝ, 0 < C ∧ ∀ f : H, L.decompNorm (M.toSymm f) ≤ C * L.decompNorm f)
    (f g : H) :
    ⟪decompEmbed hB L f, metricOp hB L M hC (decompEmbed hB L g)⟫_ℂ = M.decompInner f g := by
  rw [metricOp_apply, symmExtOther_decompEmbed,
    ← (isFundamentalSymmetry_symmExtCLM hB L).inner_left, symmExtCLM_decompEmbed,
    inner_decompEmbed, L.decompInner_def, L.toSymm_involutive, ← M.toSymm_symm hB,
    ← M.decompInner_def]

theorem isStrictlyPositive_metricOp (hB : B.IsSymm) (L M : FundamentalDecomp B)
    (hC : ∃ C : ℝ, 0 < C ∧ ∀ f : H, L.decompNorm (M.toSymm f) ≤ C * L.decompNorm f) :
    IsStrictlyPositive (metricOp hB L M hC) := by
  rw [ContinuousLinearMap.isStrictlyPositive_iff_isSymmetric_and_re_inner_nonneg_and_isUnit]
  refine ⟨?_, ?_, ?_⟩
  · intro u v
    change ⟪metricOp hB L M hC u, v⟫_ℂ = ⟪u, metricOp hB L M hC v⟫_ℂ
    refine decompExt_clm_inner_eq hB L (metricOp hB L M hC) (.id ℂ _) (.id ℂ _)
      (metricOp hB L M hC) (fun f g ↦ ?_) u v
    simp only [ContinuousLinearMap.id_apply]
    rw [← inner_conj_symm (𝕜 := ℂ) (metricOp hB L M hC (decompEmbed hB L f))
        (decompEmbed hB L g),
      inner_metricOp_decompEmbed, inner_metricOp_decompEmbed, M.decompInner_conj hB]
  · intro u
    refine (denseRange_decompEmbed hB L).induction ?_
      (isClosed_le continuous_const (RCLike.continuous_re.comp (by fun_prop))) u
    rintro _ ⟨f, rfl⟩
    rw [inner_metricOp_decompEmbed, RCLike.re_to_complex]
    exact M.decompInner_self_re_nonneg hB f
  · refine ⟨⟨metricOp hB L M hC, (symmExtOther hB L M hC).comp (symmExtCLM hB L), ?_, ?_⟩, rfl⟩
    · ext u
      simp only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply, one_apply_eq_self,
        metricOp_apply, symmExtOther_involutive, symmExtCLM_involutive]
    · ext u
      simp only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply, one_apply_eq_self,
        metricOp_apply, symmExtCLM_involutive, symmExtOther_involutive]

private theorem ups131b_ii_to_i (hB : B.IsSymm) (L M : FundamentalDecomp B)
    (hC : ∃ C : ℝ, 0 < C ∧ ∀ f : H, L.decompNorm (M.toSymm f) ≤ C * L.decompNorm f) :
    EquivalentDecompNorms L M := by
  have hΘ := isStrictlyPositive_metricOp hB L M hC
  obtain ⟨c, hc, hcoer⟩ := InnerProductSpace.exists_coercive_bound hΘ
  refine ⟨⟨(Real.sqrt c)⁻¹, inv_pos.mpr (Real.sqrt_pos.mpr hc), fun f ↦ ?_⟩,
    ⟨Real.sqrt (‖metricOp hB L M hC‖ + 1), Real.sqrt_pos.mpr (by positivity), fun f ↦ ?_⟩⟩
  · have h1 : c * L.decompNorm f ^ 2 ≤ M.decompNorm f ^ 2 := by
      have hu := hcoer (decompEmbed hB L f)
      rwa [norm_decompEmbed, inner_metricOp_decompEmbed, RCLike.re_to_complex,
        ← M.decompNorm_sq hB] at hu
    have h2 : (Real.sqrt c * L.decompNorm f) ^ 2 ≤ M.decompNorm f ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hc.le]; exact h1
    rw [inv_mul_eq_div, le_div_iff₀' (Real.sqrt_pos.mpr hc)]
    exact le_of_sq_le_sq h2 (M.decompNorm_nonneg f)
  · have h1 : M.decompNorm f ^ 2 ≤ (‖metricOp hB L M hC‖ + 1) * L.decompNorm f ^ 2 := by
      have hu := InnerProductSpace.re_inner_le_opNorm_mul_norm_sq
        (metricOp hB L M hC) (decompEmbed hB L f)
      rw [norm_decompEmbed, inner_metricOp_decompEmbed, RCLike.re_to_complex,
        ← M.decompNorm_sq hB] at hu
      exact hu.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
    have h2 : M.decompNorm f ^ 2 ≤
        (Real.sqrt (‖metricOp hB L M hC‖ + 1) * L.decompNorm f) ^ 2 := by
      rwa [mul_pow, Real.sq_sqrt (by positivity)]
    exact le_of_sq_le_sq h2 (mul_nonneg (Real.sqrt_nonneg _) (L.decompNorm_nonneg f))

/-- Theorem `ups131b` (`main.tex:629-683`): equivalence of `L.decompNorm` and `M.decompNorm` is
equivalent to boundedness of `M.toSymm` in `(H, ⟨·,·⟩_L)` and to boundedness of `L.toSymm` in
`(H, ⟨·,·⟩_M)`. -/
theorem ups131b_tfae (hB : B.IsSymm) (L M : FundamentalDecomp B) :
    List.TFAE
      [EquivalentDecompNorms L M,
       ∃ C : ℝ, 0 < C ∧ ∀ f : H, L.decompNorm (M.toSymm f) ≤ C * L.decompNorm f,
       ∃ C : ℝ, 0 < C ∧ ∀ f : H, M.decompNorm (L.toSymm f) ≤ C * M.decompNorm f] := by
  tfae_have 1 → 2 := fun h ↦ h.bounded_symm_left hB
  tfae_have 2 → 1 := fun h ↦ ups131b_ii_to_i hB L M h
  tfae_have 1 → 3 := fun h ↦ h.bounded_symm_right hB
  tfae_have 3 → 1 := fun h ↦ (ups131b_ii_to_i hB M L h).symm
  tfae_finish

theorem metricAmended_inner_decompEmbed (hB : B.IsSymm) (L M : FundamentalDecomp B)
    (hC : ∃ C : ℝ, 0 < C ∧ ∀ f : H, L.decompNorm (M.toSymm f) ≤ C * L.decompNorm f) (f g : H) :
    ⟪(⟨decompEmbed hB L f⟩ :
        MetricAmended (metricOp hB L M hC) (isStrictlyPositive_metricOp hB L M hC)),
      (⟨decompEmbed hB L g⟩ :
        MetricAmended (metricOp hB L M hC) (isStrictlyPositive_metricOp hB L M hC))⟫_ℂ =
      M.decompInner f g := by
  rw [MetricAmended.inner_def, inner_metricOp_decompEmbed]

theorem metricAmended_norm_decompEmbed (hB : B.IsSymm) (L M : FundamentalDecomp B)
    (hC : ∃ C : ℝ, 0 < C ∧ ∀ f : H, L.decompNorm (M.toSymm f) ≤ C * L.decompNorm f) (f : H) :
    ‖(⟨decompEmbed hB L f⟩ :
        MetricAmended (metricOp hB L M hC) (isStrictlyPositive_metricOp hB L M hC))‖ =
      M.decompNorm f := by
  rw [MetricAmended.norm_eq, inner_metricOp_decompEmbed, RCLike.re_to_complex, M.decompNorm_def]

/-- Canonical topological linear isomorphism `DecompExt hB L ≃L[ℂ] DecompExt hB M` extending
the identity on `H` when `EquivalentDecompNorms L M`. -/
def decompExtEquiv (hB : B.IsSymm) (L M : FundamentalDecomp B)
    (hLM : EquivalentDecompNorms L M) :
    DecompExt hB L ≃L[ℂ] DecompExt hB M :=
  let e₀ : DecompSpace hB L ≃ₗ[ℂ] DecompSpace hB M :=
    (DecompSpace.equiv (hB := hB) (L := L)).symm.trans (DecompSpace.equiv (hB := hB) (L := M))
  e₀.extend (decompCoe hB L).toLinearMap (decompCoe hB M).toLinearMap
    (denseRange_decompCoe hB L)
    (by
      obtain ⟨_, ⟨α₂, _, h₂⟩⟩ := hLM
      refine ⟨α₂, fun u ↦ ?_⟩
      simpa only [e₀, LinearEquiv.trans_apply, DecompSpace.equiv_symm_apply,
        DecompSpace.equiv_apply, LinearIsometry.coe_toLinearMap, decompCoe_apply,
        UniformSpace.Completion.norm_coe, DecompSpace.norm_eq] using h₂ u.val)
    (denseRange_decompCoe hB M)
    (by
      obtain ⟨⟨α₁, _, h₁⟩, _⟩ := hLM
      refine ⟨α₁, fun u ↦ ?_⟩
      simpa only [e₀, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm,
        DecompSpace.equiv_symm_apply, DecompSpace.equiv_apply, LinearIsometry.coe_toLinearMap,
        decompCoe_apply, UniformSpace.Completion.norm_coe, DecompSpace.norm_eq] using h₁ u.val)

@[simp]
theorem decompExtEquiv_decompEmbed (hB : B.IsSymm) (L M : FundamentalDecomp B)
    (hLM : EquivalentDecompNorms L M) (f : H) :
    decompExtEquiv hB L M hLM (decompEmbed hB L f) = decompEmbed hB M f := by
  let e₀ : DecompSpace hB L ≃ₗ[ℂ] DecompSpace hB M :=
    (DecompSpace.equiv (hB := hB) (L := L)).symm.trans (DecompSpace.equiv (hB := hB) (L := M))
  rw [decompExtEquiv, decompEmbed_apply, decompEmbed_apply, ← decompCoe_apply hB L ⟨f⟩,
    ← decompCoe_apply hB M ⟨f⟩]
  simpa only [e₀, LinearEquiv.trans_apply, DecompSpace.equiv_symm_apply,
    DecompSpace.equiv_apply, LinearIsometry.coe_toLinearMap] using
    LinearEquiv.extend_eq e₀ (decompCoe hB L).toLinearMap (decompCoe hB M).toLinearMap _ _ _ _
      (⟨f⟩ : DecompSpace hB L)

@[simp]
theorem decompExtEquiv_symm_decompEmbed (hB : B.IsSymm) (L M : FundamentalDecomp B)
    (hLM : EquivalentDecompNorms L M) (f : H) :
    (decompExtEquiv hB L M hLM).symm (decompEmbed hB M f) = decompEmbed hB L f := by
  let e₀ : DecompSpace hB L ≃ₗ[ℂ] DecompSpace hB M :=
    (DecompSpace.equiv (hB := hB) (L := L)).symm.trans (DecompSpace.equiv (hB := hB) (L := M))
  rw [decompExtEquiv, decompEmbed_apply, decompEmbed_apply, ← decompCoe_apply hB L ⟨f⟩,
    ← decompCoe_apply hB M ⟨f⟩]
  simpa only [e₀, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm,
    DecompSpace.equiv_symm_apply, DecompSpace.equiv_apply, LinearIsometry.coe_toLinearMap] using
    LinearEquiv.extend_symm_eq e₀ (decompCoe hB L).toLinearMap (decompCoe hB M).toLinearMap
      _ _ _ _ (⟨f⟩ : DecompSpace hB M)

theorem dysonMetric_decompExtEquiv (hB : B.IsSymm) (L M : FundamentalDecomp B)
    (hLM : EquivalentDecompNorms L M) :
    dysonMetric (decompExtEquiv hB L M hLM) = metricOp hB L M (hLM.bounded_symm_left hB) := by
  ext v
  refine ext_inner_left ℂ fun u ↦ ?_
  rw [inner_dysonMetric_apply]
  refine decompExt_clm_inner_eq hB L
    (decompExtEquiv hB L M hLM : DecompExt hB L →L[ℂ] DecompExt hB M)
    (decompExtEquiv hB L M hLM : DecompExt hB L →L[ℂ] DecompExt hB M)
    (.id ℂ _) (metricOp hB L M (hLM.bounded_symm_left hB)) (fun f g ↦ ?_) u v
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.id_apply,
    decompExtEquiv_decompEmbed, inner_decompEmbed, inner_metricOp_decompEmbed]

/-- Unitary identification between `MetricAmended (metricOp hB L M _) _` and
`DecompExt hB M`. -/
def metricAmendedEquivDecompExt (hB : B.IsSymm) (L M : FundamentalDecomp B)
    (hLM : EquivalentDecompNorms L M) :
    MetricAmended (metricOp hB L M (hLM.bounded_symm_left hB))
        (isStrictlyPositive_metricOp hB L M (hLM.bounded_symm_left hB)) ≃ₗᵢ[ℂ]
      DecompExt hB M :=
  (MetricAmended.congr (dysonMetric_decompExtEquiv hB L M hLM).symm).trans
    (MetricAmended.dysonUnitary (decompExtEquiv hB L M hLM))

@[simp]
theorem metricAmendedEquivDecompExt_apply (hB : B.IsSymm) (L M : FundamentalDecomp B)
    (hLM : EquivalentDecompNorms L M) (u : DecompExt hB L) :
    metricAmendedEquivDecompExt hB L M hLM ⟨u⟩ = decompExtEquiv hB L M hLM u := by
  rw [metricAmendedEquivDecompExt, LinearIsometryEquiv.trans_apply, MetricAmended.congr_apply,
    MetricAmended.dysonUnitary_apply]

theorem decompExtEquiv_comp_symmExtOther (hB : B.IsSymm) (L M : FundamentalDecomp B)
    (hLM : EquivalentDecompNorms L M) :
    (decompExtEquiv hB L M hLM : DecompExt hB L →L[ℂ] DecompExt hB M).comp
        (symmExtOther hB L M (hLM.bounded_symm_left hB)) =
      (symmExtCLM hB M).comp
        (decompExtEquiv hB L M hLM : DecompExt hB L →L[ℂ] DecompExt hB M) := by
  ext u
  refine (denseRange_decompEmbed hB L).induction ?_ (isClosed_eq (by fun_prop) (by fun_prop)) u
  rintro _ ⟨f, rfl⟩
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    symmExtOther_decompEmbed, decompExtEquiv_decompEmbed, symmExtCLM_decompEmbed]

theorem isFundamentalSymmetry_conjIota_symmExtOther (hB : B.IsSymm) (L M : FundamentalDecomp B)
    (hC : ∃ C : ℝ, 0 < C ∧ ∀ f : H, L.decompNorm (M.toSymm f) ≤ C * L.decompNorm f) :
    IsFundamentalSymmetry
      (MetricAmended.conjIota (metricOp hB L M hC) (isStrictlyPositive_metricOp hB L M hC)
        (symmExtOther hB L M hC)) := by
  refine ⟨?_, ?_⟩
  · rw [MetricAmended.isSelfAdjoint_conjIota_iff_forall]
    intro u v
    refine decompExt_clm_inner_eq hB L (symmExtOther hB L M hC) (metricOp hB L M hC)
      (.id ℂ _) ((metricOp hB L M hC).comp (symmExtOther hB L M hC)) (fun f g ↦ ?_) u v
    simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
      symmExtOther_decompEmbed, inner_metricOp_decompEmbed]
    exact M.decompInner_toSymm_left hB f g
  · rw [← MetricAmended.conjIota_comp, symmExtOther_comp_self, MetricAmended.conjIota_id]

end TheoremUps131b

section PropositionUps1

variable {H : Type*} [AddCommGroup H] [Module ℂ H] {B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ}

/-- The bounded self-adjoint generator $Q = \ln(J_{\mathcal{L}} J_{\mathcal{M}})$ on
`DecompExt hB L` from Proposition `ups1` (`main.tex:693-716`). -/
def polarLogOp (hB : B.IsSymm) (L M : FundamentalDecomp B)
    (hLM : EquivalentDecompNorms L M) : DecompExt hB L →L[ℂ] DecompExt hB L :=
  CFC.log (metricOp hB L M (hLM.bounded_symm_left hB))

theorem polarLogOp_def (hB : B.IsSymm) (L M : FundamentalDecomp B)
    (hLM : EquivalentDecompNorms L M) :
    polarLogOp hB L M hLM = CFC.log (metricOp hB L M (hLM.bounded_symm_left hB)) := by
  rw [polarLogOp]

theorem isSelfAdjoint_polarLogOp (hB : B.IsSymm) (L M : FundamentalDecomp B)
    (hLM : EquivalentDecompNorms L M) :
    IsSelfAdjoint (polarLogOp hB L M hLM) := by
  rw [polarLogOp_def]
  exact IsSelfAdjoint.log

theorem commute_metricOp_polarLogOp (hB : B.IsSymm) (L M : FundamentalDecomp B)
    (hLM : EquivalentDecompNorms L M) :
    Commute (metricOp hB L M (hLM.bounded_symm_left hB)) (polarLogOp hB L M hLM) := by
  set Θ := metricOp hB L M (hLM.bounded_symm_left hB)
  have hΘ := isStrictlyPositive_metricOp hB L M (hLM.bounded_symm_left hB)
  have hcont : ContinuousOn Real.log (spectrum ℝ Θ) :=
    Real.continuousOn_log.mono fun x hx ↦ ne_of_gt (hΘ.spectrum_pos hx)
  rw [polarLogOp_def, CFC.log, Commute, SemiconjBy]
  conv_lhs => lhs; rw [← cfc_id ℝ Θ hΘ.isSelfAdjoint]
  conv_rhs => rhs; rw [← cfc_id ℝ Θ hΘ.isSelfAdjoint]
  rw [← cfc_mul id Real.log Θ continuousOn_id hcont,
    ← cfc_mul Real.log id Θ hcont continuousOn_id]
  exact cfc_congr fun x _ ↦ mul_comm x (Real.log x)

theorem isSelfAdjoint_conjIota_polarLogOp (hB : B.IsSymm) (L M : FundamentalDecomp B)
    (hLM : EquivalentDecompNorms L M) :
    IsSelfAdjoint
      (MetricAmended.conjIota (metricOp hB L M (hLM.bounded_symm_left hB))
        (isStrictlyPositive_metricOp hB L M (hLM.bounded_symm_left hB))
        (polarLogOp hB L M hLM)) := by
  rw [MetricAmended.isSelfAdjoint_conjIota_iff,
    (ContinuousLinearMap.isSelfAdjoint_iff').mp (isSelfAdjoint_polarLogOp hB L M hLM)]
  exact (commute_metricOp_polarLogOp hB L M hLM).symm.eq

theorem exp_polarLogOp (hB : B.IsSymm) (L M : FundamentalDecomp B)
    (hLM : EquivalentDecompNorms L M) :
    NormedSpace.exp (polarLogOp hB L M hLM) =
      (symmExtCLM hB L).comp (symmExtOther hB L M (hLM.bounded_symm_left hB)) := by
  rw [polarLogOp_def, ← metricOp_def hB L M (hLM.bounded_symm_left hB)]
  exact CFC.exp_log (metricOp hB L M (hLM.bounded_symm_left hB))
    (isStrictlyPositive_metricOp hB L M (hLM.bounded_symm_left hB))

theorem exp_neg_polarLogOp (hB : B.IsSymm) (L M : FundamentalDecomp B)
    (hLM : EquivalentDecompNorms L M) :
    NormedSpace.exp (-polarLogOp hB L M hLM) =
      (symmExtOther hB L M (hLM.bounded_symm_left hB)).comp (symmExtCLM hB L) := by
  let +nondep : NormedAlgebra ℚ (DecompExt hB L →L[ℂ] DecompExt hB L) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  have hadd : NormedSpace.exp (-polarLogOp hB L M hLM) *
      NormedSpace.exp (polarLogOp hB L M hLM) = 1 := by
    rw [← NormedSpace.exp_add_of_commute (Commute.neg_left rfl), neg_add_cancel,
      NormedSpace.exp_zero]
  rw [exp_polarLogOp] at hadd
  calc NormedSpace.exp (-polarLogOp hB L M hLM)
      = NormedSpace.exp (-polarLogOp hB L M hLM) *
          (((symmExtCLM hB L).comp (symmExtOther hB L M (hLM.bounded_symm_left hB))).comp
            ((symmExtOther hB L M (hLM.bounded_symm_left hB)).comp (symmExtCLM hB L))) := by
        rw [ContinuousLinearMap.comp_assoc,
          ← ContinuousLinearMap.comp_assoc (symmExtOther hB L M _), symmExtOther_comp_self,
          ContinuousLinearMap.id_comp, symmExtCLM_comp_self,
          ← ContinuousLinearMap.one_def, mul_one]
    _ = (NormedSpace.exp (-polarLogOp hB L M hLM) *
          ((symmExtCLM hB L).comp (symmExtOther hB L M (hLM.bounded_symm_left hB)))) *
          ((symmExtOther hB L M (hLM.bounded_symm_left hB)).comp (symmExtCLM hB L)) := by
        rw [← ContinuousLinearMap.mul_def, mul_assoc]
    _ = (symmExtOther hB L M (hLM.bounded_symm_left hB)).comp (symmExtCLM hB L) := by
        rw [hadd, one_mul]

theorem symmExtCLM_comp_polarLogOp (hB : B.IsSymm) (L M : FundamentalDecomp B)
    (hLM : EquivalentDecompNorms L M) :
    (symmExtCLM hB L).comp (polarLogOp hB L M hLM) =
      -((polarLogOp hB L M hLM).comp (symmExtCLM hB L)) := by
  let +nondep : NormedAlgebra ℚ (DecompExt hB L →L[ℂ] DecompExt hB L) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  set e := symmExt hB L
  set Q := polarLogOp hB L M hLM
  set Θ := metricOp hB L M (hLM.bounded_symm_left hB)
  have hQ_sa : IsSelfAdjoint Q := isSelfAdjoint_polarLogOp hB L M hLM
  have heQ_sa : IsSelfAdjoint (e.conjStarAlgEquiv Q) := hQ_sa.map e.conjStarAlgEquiv
  have he_exp : NormedSpace.exp (e.conjStarAlgEquiv Q) = e.conjStarAlgEquiv (NormedSpace.exp Q) :=
    (NormedSpace.map_exp e.conjStarAlgEquiv e.continuous_conjStarAlgEquiv Q).symm
  have heΘ : e.conjStarAlgEquiv Θ =
      (symmExtOther hB L M (hLM.bounded_symm_left hB)).comp (symmExtCLM hB L) := by
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply, symmExt_symm]
    ext u
    dsimp only [e]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, symmExtCLM_apply, Θ, metricOp_apply,
      symmExt_involutive]
  have hexp_eq : NormedSpace.exp (e.conjStarAlgEquiv Q) = NormedSpace.exp (-Q) := by
    rw [he_exp, exp_polarLogOp, ← metricOp_def, heΘ, exp_neg_polarLogOp]
  have hconj_eq : e.conjStarAlgEquiv Q = -Q := by
    have hlog := congrArg CFC.log hexp_eq
    rwa [CFC.log_exp _ heQ_sa, CFC.log_exp _ hQ_sa.neg] at hlog
  have hmul_right : (e.conjStarAlgEquiv Q).comp (symmExtCLM hB L) =
      (-Q).comp (symmExtCLM hB L) := congrArg (·.comp (symmExtCLM hB L)) hconj_eq
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply, symmExt_symm] at hmul_right
  change ((symmExtCLM hB L).comp (Q.comp (symmExtCLM hB L))).comp (symmExtCLM hB L) =
    (-Q).comp (symmExtCLM hB L) at hmul_right
  rwa [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, symmExtCLM_comp_self,
    ContinuousLinearMap.comp_id, ContinuousLinearMap.neg_comp] at hmul_right

theorem symmExtOther_comp_polarLogOp (hB : B.IsSymm) (L M : FundamentalDecomp B)
    (hLM : EquivalentDecompNorms L M) :
    (symmExtOther hB L M (hLM.bounded_symm_left hB)).comp (polarLogOp hB L M hLM) =
      -((polarLogOp hB L M hLM).comp (symmExtOther hB L M (hLM.bounded_symm_left hB))) := by
  set J_L := symmExtCLM hB L
  set J_M := symmExtOther hB L M (hLM.bounded_symm_left hB)
  set Θ := metricOp hB L M (hLM.bounded_symm_left hB)
  set Q := polarLogOp hB L M hLM
  have hΘ_def : Θ = J_L.comp J_M := metricOp_def hB L M _
  have hJM_eq : J_M = J_L.comp Θ := by
    rw [hΘ_def, ← ContinuousLinearMap.comp_assoc, symmExtCLM_comp_self,
      ContinuousLinearMap.id_comp]
  calc J_M.comp Q = (J_L.comp Θ).comp Q := by rw [hJM_eq]
    _ = J_L.comp (Θ.comp Q) := ContinuousLinearMap.comp_assoc _ _ _
    _ = J_L.comp (Q.comp Θ) := by
        rw [show Θ.comp Q = Q.comp Θ from (commute_metricOp_polarLogOp hB L M hLM).eq]
    _ = (J_L.comp Q).comp Θ := (ContinuousLinearMap.comp_assoc _ _ _).symm
    _ = (-(Q.comp J_L)).comp (J_L.comp J_M) := by rw [symmExtCLM_comp_polarLogOp, hΘ_def]
    _ = -(Q.comp ((J_L.comp J_L).comp J_M)) := by
        rw [ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_assoc,
          ContinuousLinearMap.comp_assoc]
    _ = -(Q.comp J_M) := by rw [symmExtCLM_comp_self, ContinuousLinearMap.id_comp]

/-- Proposition `ups1` (`main.tex:693-716`): when `L` and `M` have equivalent norms, there
exists a bounded operator `Q` on `DecompExt hB L` that is self-adjoint in both `DecompExt hB L`
and `MetricAmended (metricOp ...) _`, anticommutes with both `J_L` and `J_M`, and satisfies
`J_L ∘L J_M = exp Q` and `J_M ∘L J_L = exp (-Q)`. -/
theorem ups1 (hB : B.IsSymm) (L M : FundamentalDecomp B) (hLM : EquivalentDecompNorms L M) :
    ∃ Q : DecompExt hB L →L[ℂ] DecompExt hB L,
      IsSelfAdjoint Q ∧
      IsSelfAdjoint
        (MetricAmended.conjIota (metricOp hB L M (hLM.bounded_symm_left hB))
          (isStrictlyPositive_metricOp hB L M (hLM.bounded_symm_left hB)) Q) ∧
      (symmExtCLM hB L).comp Q = -(Q.comp (symmExtCLM hB L)) ∧
      (symmExtOther hB L M (hLM.bounded_symm_left hB)).comp Q =
        -(Q.comp (symmExtOther hB L M (hLM.bounded_symm_left hB))) ∧
      (symmExtCLM hB L).comp (symmExtOther hB L M (hLM.bounded_symm_left hB)) =
        NormedSpace.exp Q ∧
      (symmExtOther hB L M (hLM.bounded_symm_left hB)).comp (symmExtCLM hB L) =
        NormedSpace.exp (-Q) :=
  ⟨polarLogOp hB L M hLM, isSelfAdjoint_polarLogOp hB L M hLM,
    isSelfAdjoint_conjIota_polarLogOp hB L M hLM, symmExtCLM_comp_polarLogOp hB L M hLM,
    symmExtOther_comp_polarLogOp hB L M hLM, (exp_polarLogOp hB L M hLM).symm,
    (exp_neg_polarLogOp hB L M hLM).symm⟩

end PropositionUps1

section ExampleUuu1

open Matrix

/-- Indefinite Hermitian sesquilinear form `[f, g] = star (f 0) * g 1 + star (f 1) * g 0` on
`EuclideanSpace ℂ (Fin 2)` (`main.tex:722`). -/
def pauliForm :
    EuclideanSpace ℂ (Fin 2) →ₗ⋆[ℂ] EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] ℂ where
  toFun f :=
    { toFun := fun g ↦ starRingEnd ℂ (f 0) * g 1 + starRingEnd ℂ (f 1) * g 0
      map_add' := fun g₁ g₂ ↦ by simp only [PiLp.add_apply]; ring
      map_smul' := fun c g ↦ by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  map_add' f₁ f₂ := by
    ext g
    simp only [LinearMap.coe_mk, AddHom.coe_mk, PiLp.add_apply, map_add, LinearMap.add_apply]
    ring
  map_smul' c f := by
    ext g
    simp only [LinearMap.coe_mk, AddHom.coe_mk, PiLp.smul_apply, smul_eq_mul, map_mul,
      LinearMap.smul_apply]
    ring

@[simp]
theorem pauliForm_apply (f g : EuclideanSpace ℂ (Fin 2)) :
    pauliForm f g = starRingEnd ℂ (f 0) * g 1 + starRingEnd ℂ (f 1) * g 0 := by
  rw [pauliForm]; rfl

theorem pauliForm_isSymm : pauliForm.IsSymm := by
  refine ⟨fun f g ↦ ?_⟩
  simp only [pauliForm_apply, map_add, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  ring

theorem pauliForm_isIndefinite : IsIndefiniteForm pauliForm := by
  rw [isIndefiniteForm_iff]
  refine ⟨⟨!₂[(1 : ℂ), 1], ?_⟩, ⟨!₂[(1 : ℂ), -1], ?_⟩⟩ <;> simp [pauliForm_apply]

theorem pauliForm_isNondegenerate : IsNondegenerateForm pauliForm := by
  rw [isNondegenerateForm_def]
  intro f hf
  ext i
  fin_cases i
  · have h := congrArg (starRingEnd ℂ) (hf !₂[(0 : ℂ), 1])
    simpa [pauliForm_apply] using h
  · have h := congrArg (starRingEnd ℂ) (hf !₂[(1 : ℂ), 0])
    simpa [pauliForm_apply] using h

/-- The identity matrix $\sigma_0$ on $\mathbb{C}^2$. -/
def pauliSigma0 : Matrix (Fin 2) (Fin 2) ℂ := 1
/-- The first Pauli matrix $\sigma_1 = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$. -/
def pauliSigma1 : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![1, 0, 0]
/-- The second Pauli matrix $\sigma_2 = \begin{pmatrix} 0 & -i \\ i & 0 \end{pmatrix}$. -/
def pauliSigma2 : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![0, 1, 0]
/-- The third Pauli matrix $\sigma_3 = \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$. -/
def pauliSigma3 : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![0, 0, 1]

theorem pauliSigma0_def : pauliSigma0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by rw [pauliSigma0]
theorem pauliSigma1_def : pauliSigma1 = TauCeti.pauli ![1, 0, 0] := by rw [pauliSigma1]
theorem pauliSigma2_def : pauliSigma2 = TauCeti.pauli ![0, 1, 0] := by rw [pauliSigma2]
theorem pauliSigma3_def : pauliSigma3 = TauCeti.pauli ![0, 0, 1] := by rw [pauliSigma3]

theorem pauliSigma1_eq : pauliSigma1 = !![(0 : ℂ), 1; 1, 0] := by
  rw [pauliSigma1_def, TauCeti.pauli_apply]; ext i j; fin_cases i <;> fin_cases j <;> simp
theorem pauliSigma2_eq : pauliSigma2 = !![(0 : ℂ), -I; I, 0] := by
  rw [pauliSigma2_def, TauCeti.pauli_apply]; ext i j; fin_cases i <;> fin_cases j <;> simp
theorem pauliSigma3_eq : pauliSigma3 = !![(1 : ℂ), 0; 0, -1] := by
  rw [pauliSigma3_def, TauCeti.pauli_apply]; ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem pauliSigma1_mul_self : pauliSigma1 * pauliSigma1 = 1 := by
  rw [pauliSigma1_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp]
theorem pauliSigma2_mul_self : pauliSigma2 * pauliSigma2 = 1 := by
  rw [pauliSigma2_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp]
theorem pauliSigma3_mul_self : pauliSigma3 * pauliSigma3 = 1 := by
  rw [pauliSigma3_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp

theorem pauliSigma1_mul_pauliSigma2 : pauliSigma1 * pauliSigma2 = I • pauliSigma3 := by
  rw [pauliSigma1_eq, pauliSigma2_eq, pauliSigma3_eq]
  ext i j; fin_cases i <;> fin_cases j <;> simp
theorem pauliSigma2_mul_pauliSigma1 : pauliSigma2 * pauliSigma1 = -I • pauliSigma3 := by
  rw [pauliSigma2_eq, pauliSigma1_eq, pauliSigma3_eq]
  ext i j; fin_cases i <;> fin_cases j <;> simp
theorem pauliSigma1_mul_pauliSigma3 : pauliSigma1 * pauliSigma3 = -I • pauliSigma2 := by
  rw [pauliSigma1_eq, pauliSigma3_eq, pauliSigma2_eq]
  ext i j; fin_cases i <;> fin_cases j <;> simp
theorem pauliSigma3_mul_pauliSigma1 : pauliSigma3 * pauliSigma1 = I • pauliSigma2 := by
  rw [pauliSigma3_eq, pauliSigma1_eq, pauliSigma2_eq]
  ext i j; fin_cases i <;> fin_cases j <;> simp
theorem pauliSigma2_mul_pauliSigma3 : pauliSigma2 * pauliSigma3 = I • pauliSigma1 := by
  rw [pauliSigma2_eq, pauliSigma3_eq, pauliSigma1_eq]
  ext i j; fin_cases i <;> fin_cases j <;> simp
theorem pauliSigma3_mul_pauliSigma2 : pauliSigma3 * pauliSigma2 = -I • pauliSigma1 := by
  rw [pauliSigma3_eq, pauliSigma2_eq, pauliSigma1_eq]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The positive subspace $\mathcal{L}_+ = \mathrm{span}\{(1, 1)\}$ for `pauliForm`. -/
def pauliPosSub : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) :=
  Submodule.span ℂ {!₂[(1 : ℂ), 1]}

/-- The negative subspace $\mathcal{L}_- = \mathrm{span}\{(1, -1)\}$ for `pauliForm`. -/
def pauliNegSub : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) :=
  Submodule.span ℂ {!₂[(1 : ℂ), -1]}

theorem pauliPosSub_def : pauliPosSub = Submodule.span ℂ {!₂[(1 : ℂ), 1]} := by rw [pauliPosSub]
theorem pauliNegSub_def : pauliNegSub = Submodule.span ℂ {!₂[(1 : ℂ), -1]} := by rw [pauliNegSub]

private theorem mem_pauliPosSub_iff {f : EuclideanSpace ℂ (Fin 2)} :
    f ∈ pauliPosSub ↔ ∃ c : ℂ, c • !₂[(1 : ℂ), 1] = f := by
  rw [pauliPosSub_def, Submodule.mem_span_singleton]
private theorem mem_pauliNegSub_iff {f : EuclideanSpace ℂ (Fin 2)} :
    f ∈ pauliNegSub ↔ ∃ c : ℂ, c • !₂[(1 : ℂ), -1] = f := by
  rw [pauliNegSub_def, Submodule.mem_span_singleton]

/-- Standard fundamental decomposition $\mathbb{C}^2 = \mathcal{L}_+ [\dot{+}] \mathcal{L}_-$
(`main.tex:725-727`) with $J_{\mathcal{L}} = \sigma_1$. -/
def pauliDecomp : FundamentalDecomp pauliForm where
  posSub := pauliPosSub
  negSub := pauliNegSub
  pos_pos := by
    rw [isPositiveSubspace_iff]
    intro f hf hne
    obtain ⟨c, rfl⟩ := mem_pauliPosSub_iff.mp hf
    have hc : c ≠ 0 := fun h0 ↦ hne (by simp [h0])
    have hre : (pauliForm (c • !₂[(1 : ℂ), 1]) (c • !₂[(1 : ℂ), 1])).re = 2 * ‖c‖ ^ 2 := by
      simp only [pauliForm_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_one, Complex.conj_mul']
      norm_cast; ring
    rw [hre]
    exact mul_pos two_pos (sq_pos_of_pos (norm_pos_iff.mpr hc))
  neg_neg := by
    rw [isNegativeSubspace_iff]
    intro f hf hne
    obtain ⟨c, rfl⟩ := mem_pauliNegSub_iff.mp hf
    have hc : c ≠ 0 := fun h0 ↦ hne (by simp [h0])
    have hre : (pauliForm (c • !₂[(1 : ℂ), -1]) (c • !₂[(1 : ℂ), -1])).re = -2 * ‖c‖ ^ 2 := by
      simp only [pauliForm_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_one, mul_neg, map_neg, neg_mul, Complex.conj_mul',
        Complex.add_re, Complex.neg_re]
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
      ring
    rw [hre]
    nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hc)]
  ortho := by
    intro f hf g hg
    obtain ⟨c, rfl⟩ := mem_pauliPosSub_iff.mp hf
    obtain ⟨d, rfl⟩ := mem_pauliNegSub_iff.mp hg
    simp only [pauliForm_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one, mul_neg]
    ring
  compl := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    constructor
    · rw [eq_bot_iff]
      rintro f ⟨hf, hg⟩
      obtain ⟨c, rfl⟩ := mem_pauliPosSub_iff.mp (SetLike.mem_coe.mp hf)
      obtain ⟨d, hd⟩ := mem_pauliNegSub_iff.mp (SetLike.mem_coe.mp hg)
      have h0 : d = c := by simpa using congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) hd
      have h1 : -d = c := by simpa using congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) hd
      have hc0 : c = 0 := by linear_combination (h0 + h1) * (-1 / 2)
      simp [hc0]
    · rw [eq_top_iff]
      intro f _
      rw [Submodule.mem_sup]
      refine ⟨((f 0 + f 1) / 2) • !₂[(1 : ℂ), 1], mem_pauliPosSub_iff.mpr ⟨_, rfl⟩,
        ((f 0 - f 1) / 2) • !₂[(1 : ℂ), -1], mem_pauliNegSub_iff.mpr ⟨_, rfl⟩, ?_⟩
      ext i; fin_cases i <;> simp <;> ring

theorem pauliDecomp_posSub : pauliDecomp.posSub = pauliPosSub := by rw [pauliDecomp]
theorem pauliDecomp_negSub : pauliDecomp.negSub = pauliNegSub := by rw [pauliDecomp]

theorem pauliDecomp_toSymm : pauliDecomp.toSymm = pauliSigma1.toEuclideanLin := by
  ext f i
  have hdecomp : f = ((f 0 + f 1) / 2) • !₂[(1 : ℂ), 1] +
      ((f 0 - f 1) / 2) • !₂[(1 : ℂ), -1] := by
    ext j; fin_cases j <;> simp <;> ring
  have hpos_mem : ((f 0 + f 1) / 2) • !₂[(1 : ℂ), 1] ∈ pauliDecomp.posSub :=
    pauliDecomp_posSub ▸ mem_pauliPosSub_iff.mpr ⟨_, rfl⟩
  have hneg_mem : ((f 0 - f 1) / 2) • !₂[(1 : ℂ), -1] ∈ pauliDecomp.negSub :=
    pauliDecomp_negSub ▸ mem_pauliNegSub_iff.mpr ⟨_, rfl⟩
  have hpos : pauliDecomp.posProj f = ((f 0 + f 1) / 2) • !₂[(1 : ℂ), 1] := by
    conv_lhs => rw [hdecomp]
    rw [map_add, pauliDecomp.posProj_eq_self_of_mem hpos_mem,
      pauliDecomp.posProj_eq_zero_of_mem_neg hneg_mem, add_zero]
  have hneg : pauliDecomp.negProj f = ((f 0 - f 1) / 2) • !₂[(1 : ℂ), -1] := by
    conv_lhs => rw [hdecomp]
    rw [map_add, pauliDecomp.negProj_eq_zero_of_mem_pos hpos_mem,
      pauliDecomp.negProj_eq_self_of_mem hneg_mem, zero_add]
  rw [pauliDecomp.toSymm_apply, hpos, hneg, Matrix.toLpLin_apply, pauliSigma1_eq]
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two] <;> ring

theorem pauliDecomp_decompInner (f g : EuclideanSpace ℂ (Fin 2)) :
    pauliDecomp.decompInner f g = ⟪f, g⟫_ℂ := by
  rw [pauliDecomp.decompInner_def, pauliDecomp_toSymm, Matrix.toLpLin_apply, pauliSigma1_eq,
    pauliForm_apply, PiLp.inner_apply, Fin.sum_univ_two]
  simp [mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
  ring

theorem pauliDecomp_decompNorm (f : EuclideanSpace ℂ (Fin 2)) :
    pauliDecomp.decompNorm f = ‖f‖ := by
  rw [pauliDecomp.decompNorm_def, pauliDecomp_decompInner, ← RCLike.re_to_complex,
    ← norm_sq_eq_re_inner (𝕜 := ℂ) f, Real.sqrt_sq (norm_nonneg f)]

theorem matrix_eq_pauli_combo (Q : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ q₀ q₁ q₂ q₃ : ℂ,
      Q = q₀ • pauliSigma0 + q₁ • pauliSigma1 + q₂ • pauliSigma2 + q₃ • pauliSigma3 := by
  refine ⟨(Q 0 0 + Q 1 1) / 2, (Q 0 1 + Q 1 0) / 2,
    I * (Q 0 1 - Q 1 0) / 2, (Q 0 0 - Q 1 1) / 2, ?_⟩
  rw [pauliSigma0_def, pauliSigma1_eq, pauliSigma2_eq, pauliSigma3_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring_nf <;> simp [I_sq] <;> ring

theorem isHermitian_pauli_combo_iff (q₀ q₁ q₂ q₃ : ℂ) :
    (q₀ • pauliSigma0 + q₁ • pauliSigma1 + q₂ • pauliSigma2 + q₃ • pauliSigma3).IsHermitian ↔
      q₀.im = 0 ∧ q₁.im = 0 ∧ q₂.im = 0 ∧ q₃.im = 0 := by
  rw [pauliSigma0_def, pauliSigma1_eq, pauliSigma2_eq, pauliSigma3_eq]
  constructor
  · intro h
    have h00 := congrArg Complex.im (congrFun₂ h 0 0)
    have h11 := congrArg Complex.im (congrFun₂ h 1 1)
    have h01 := congrFun₂ h 0 1
    simp only [smul_of, smul_cons, smul_eq_mul, mul_zero, mul_one, smul_empty, mul_neg,
      Fin.isValue, conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply, one_apply_eq,
      of_apply, cons_val', cons_val_zero, cons_val_fin_one, add_zero, star_add, RCLike.star_def,
      add_im, conj_im, cons_val_one, star_neg, neg_im, neg_neg, ne_eq, one_ne_zero,
      not_false_eq_true, one_apply_ne, zero_add, star_mul', conj_I, zero_ne_one, Complex.ext_iff,
      add_re, conj_re, neg_re, mul_re, I_re, I_im, sub_neg_eq_add, zero_sub, add_right_inj,
      mul_im, add_left_inj] at h00 h11 h01
    exact ⟨by linarith, by linarith [h01.2], by linarith [h01.1], by linarith⟩
  · rintro ⟨h0, h1, h2, h3⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.ext_iff, h0, h1, h2, h3]

theorem isHermitian_and_anticommute_pauliSigma1_iff (Q : Matrix (Fin 2) (Fin 2) ℂ) :
    Q.IsHermitian ∧ pauliSigma1 * Q = -Q * pauliSigma1 ↔
      ∃ q₂ q₃ : ℝ, Q = (q₂ : ℂ) • pauliSigma2 + (q₃ : ℂ) • pauliSigma3 := by
  constructor
  · rintro ⟨hQ, hanti⟩
    obtain ⟨q₀, q₁, q₂, q₃, rfl⟩ := matrix_eq_pauli_combo Q
    have him := (isHermitian_pauli_combo_iff q₀ q₁ q₂ q₃).mp hQ
    have hsum : pauliSigma1 * (q₀ • pauliSigma0 + q₁ • pauliSigma1 + q₂ • pauliSigma2 +
        q₃ • pauliSigma3) + (q₀ • pauliSigma0 + q₁ • pauliSigma1 + q₂ • pauliSigma2 +
        q₃ • pauliSigma3) * pauliSigma1 = 0 := by
      rw [hanti, neg_mul, neg_add_cancel]
    rw [mul_add, mul_add, mul_add, add_mul, add_mul, add_mul] at hsum
    simp only [mul_smul_comm, smul_mul_assoc, pauliSigma0_def, mul_one, one_mul,
      pauliSigma1_mul_self, pauliSigma1_mul_pauliSigma2, pauliSigma2_mul_pauliSigma1,
      pauliSigma1_mul_pauliSigma3, pauliSigma3_mul_pauliSigma1] at hsum
    have h00 := congrFun₂ hsum 0 0
    have h01 := congrFun₂ hsum 0 1
    simp only [pauliSigma1_eq, smul_of, smul_cons, smul_eq_mul, mul_zero, mul_one, smul_empty,
      pauliSigma3_eq, mul_neg, pauliSigma2_eq, neg_smul, I_mul_I, neg_neg, neg_of, neg_cons,
      neg_zero, neg_empty, Fin.isValue, Matrix.add_apply, of_apply, cons_val', cons_val_zero,
      cons_val_fin_one, Matrix.smul_apply, one_apply_eq, zero_add, add_zero, Matrix.zero_apply,
      cons_val_one, ne_eq, zero_ne_one, not_false_eq_true, one_apply_ne] at h00 h01
    have hq1 : q₁ = 0 := by linear_combination h00 / 2
    have hq0 : q₀ = 0 := by linear_combination h01 / 2
    refine ⟨q₂.re, q₃.re, ?_⟩
    have h2 : ((q₂.re : ℝ) : ℂ) = q₂ := Complex.ext rfl him.2.2.1.symm
    have h3 : ((q₃.re : ℝ) : ℂ) = q₃ := Complex.ext rfl him.2.2.2.symm
    rw [hq0, hq1, h2, h3, zero_smul, zero_smul, zero_add, zero_add]
  · rintro ⟨q₂, q₃, rfl⟩
    constructor
    · have hp : TauCeti.pauli ![0, q₂, q₃] = (q₂ : ℂ) • pauliSigma2 + (q₃ : ℂ) • pauliSigma3 := by
        rw [pauliSigma2_eq, pauliSigma3_eq, TauCeti.pauli_apply]
        ext i j; fin_cases i <;> fin_cases j <;> simp
      exact hp ▸ TauCeti.isHermitian_pauli ![0, q₂, q₃]
    · rw [mul_add, neg_add, add_mul, mul_smul_comm, mul_smul_comm, neg_mul, smul_mul_assoc,
        neg_mul, smul_mul_assoc, pauliSigma1_mul_pauliSigma2, pauliSigma2_mul_pauliSigma1,
        pauliSigma1_mul_pauliSigma3, pauliSigma3_mul_pauliSigma1]
      simp [smul_neg, neg_smul]

/-- Formal disproof of the literal polar parameterization in `main.tex:757-759`: taking
$\rho = (\mathrm{sgn}\,q_3)\sqrt{q_2^2 + q_3^2}$ with $\cos\xi = q_2/\sqrt{q_2^2+q_3^2}$ flips the
sign of $q_2$ when $q_3 < 0$ (and gives $\rho = 0$ when $q_3 = 0$). -/
theorem disproof_uuu1_polar_param :
    ¬ (∀ q₂ q₃ : ℝ, (q₂, q₃) ≠ (0, 0) →
      let r := Real.sqrt (q₂ ^ 2 + q₃ ^ 2)
      let ρ := Real.sign q₃ * r
      let cosξ := q₂ / r
      let sinξ := |q₃| / r
      (q₂ : ℂ) • pauliSigma2 + (q₃ : ℂ) • pauliSigma3 =
        (ρ : ℂ) • ((cosξ : ℂ) • pauliSigma2 + (sinξ : ℂ) • pauliSigma3)) := by
  intro hall
  have hspec := hall 1 (-1) (by norm_num)
  dsimp only at hspec
  have hsign : Real.sign (-1 : ℝ) = -1 := Real.sign_of_neg (by norm_num)
  have hr_ne : (Real.sqrt ((1 : ℝ) ^ 2 + (-1 : ℝ) ^ 2) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; positivity
  have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 0) hspec
  rw [pauliSigma2_eq, pauliSigma3_eq, hsign] at h10
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_one,
    Matrix.cons_val_zero, smul_eq_mul, Complex.ofReal_one, one_mul, mul_zero, add_zero,
    Complex.ofReal_neg, neg_mul, abs_neg, abs_one, one_div, Complex.ofReal_inv] at h10
  have hmul : (Real.sqrt ((1 : ℝ) ^ 2 + (-1 : ℝ) ^ 2) : ℂ) *
      ((Real.sqrt ((1 : ℝ) ^ 2 + (-1 : ℝ) ^ 2) : ℂ)⁻¹ * Complex.I) = Complex.I := by
    rw [← mul_assoc, mul_inv_cancel₀ hr_ne, one_mul]
  rw [hmul] at h10
  have him := congrArg Complex.im h10
  norm_num at him

/-- Repaired polar parameterization for `main.tex:757-759`: for every `(q₂, q₃) ≠ (0, 0)`, there
exist `ρ : ℝ` and `ξ ∈ Set.Icc 0 Real.pi` such that
`q₂ • σ₂ + q₃ • σ₃ = ρ • (cos ξ • σ₂ + sin ξ • σ₃)`. -/
theorem pauli_polar_param (q₂ q₃ : ℝ) (hq : q₂ ≠ 0 ∨ q₃ ≠ 0) :
    ∃ ρ ξ : ℝ, ξ ∈ Set.Icc 0 Real.pi ∧
      (q₂ : ℂ) • pauliSigma2 + (q₃ : ℂ) • pauliSigma3 =
        (ρ : ℂ) • ((Real.cos ξ : ℂ) • pauliSigma2 + (Real.sin ξ : ℂ) • pauliSigma3) := by
  set r : ℝ := Real.sqrt (q₂ ^ 2 + q₃ ^ 2)
  have hr_sq_pos : 0 < q₂ ^ 2 + q₃ ^ 2 := by rcases hq with h2 | h3 <;> positivity
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hr_sq_pos
  have hr_sq : r ^ 2 = q₂ ^ 2 + q₃ ^ 2 := Real.sq_sqrt hr_sq_pos.le
  set s : ℝ := if 0 ≤ q₃ then 1 else -1
  have hs_sq : s ^ 2 = 1 := by by_cases h3 : 0 ≤ q₃ <;> simp [s, h3]
  have hs_q3 : s * q₃ = |q₃| := by
    by_cases h3 : 0 ≤ q₃
    · simp [s, h3, abs_of_nonneg h3]
    · simp [s, h3, abs_of_neg (lt_of_not_ge h3)]
  set x : ℝ := s * q₂ / r
  have hx_sq : x ^ 2 + (|q₃| / r) ^ 2 = 1 := by
    calc x ^ 2 + (|q₃| / r) ^ 2 = (s ^ 2 * q₂ ^ 2 + |q₃| ^ 2) / r ^ 2 := by simp only [x]; ring
      _ = (q₂ ^ 2 + q₃ ^ 2) / (q₂ ^ 2 + q₃ ^ 2) := by rw [hs_sq, one_mul, sq_abs, hr_sq]
      _ = 1 := div_self hr_sq_pos.ne'
  have hx_bd : -1 ≤ x ∧ x ≤ 1 := by
    have hle : x ^ 2 ≤ 1 := by linarith [sq_nonneg (|q₃| / r)]
    exact ⟨by nlinarith, by nlinarith⟩
  refine ⟨s * r, Real.arccos x, ⟨Real.arccos_nonneg x, Real.arccos_le_pi x⟩, ?_⟩
  have hcos : Real.cos (Real.arccos x) = x := Real.cos_arccos hx_bd.1 hx_bd.2
  have hsin : Real.sin (Real.arccos x) = |q₃| / r := by
    rw [Real.sin_arccos, show 1 - x ^ 2 = (|q₃| / r) ^ 2 by linarith,
      Real.sqrt_sq (div_nonneg (abs_nonneg q₃) hr_pos.le)]
  have hrho_cos : (s * r) * Real.cos (Real.arccos x) = q₂ := by
    rw [hcos]; simp only [x]
    have hr_ne : r ≠ 0 := hr_pos.ne'
    calc (s * r) * (s * q₂ / r) = s ^ 2 * q₂ * (r / r) := by ring
      _ = q₂ := by rw [hs_sq, div_self hr_ne]; ring
  have hrho_sin : (s * r) * Real.sin (Real.arccos x) = q₃ := by
    rw [hsin]
    have hr_ne : r ≠ 0 := hr_pos.ne'
    calc (s * r) * (|q₃| / r) = (s * (s * q₃)) * (r / r) := by rw [hs_q3]; ring
      _ = q₃ := by rw [div_self hr_ne]; linear_combination q₃ * hs_sq
  rw [smul_add, smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, hrho_cos,
    hrho_sin]

/-- The unit traceless Hermitian generator $Z = \cos\xi\,\sigma_2 + \sin\xi\,\sigma_3$
(`main.tex:761`). -/
def pauliUnitAxis (ξ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.cos ξ : ℂ) • pauliSigma2 + (Real.sin ξ : ℂ) • pauliSigma3

theorem pauliUnitAxis_def (ξ : ℝ) :
    pauliUnitAxis ξ = (Real.cos ξ : ℂ) • pauliSigma2 + (Real.sin ξ : ℂ) • pauliSigma3 := by
  rw [pauliUnitAxis]

theorem isHermitian_pauliUnitAxis (ξ : ℝ) : (pauliUnitAxis ξ).IsHermitian := by
  rw [pauliUnitAxis_def]
  exact ((isHermitian_and_anticommute_pauliSigma1_iff _).mpr ⟨Real.cos ξ, Real.sin ξ, rfl⟩).1

theorem pauliUnitAxis_sq (ξ : ℝ) : pauliUnitAxis ξ * pauliUnitAxis ξ = 1 := by
  rw [pauliUnitAxis_def]
  have hp : TauCeti.pauli ![0, Real.cos ξ, Real.sin ξ] =
      (Real.cos ξ : ℂ) • pauliSigma2 + (Real.sin ξ : ℂ) • pauliSigma3 := by
    rw [pauliSigma2_eq, pauliSigma3_eq, TauCeti.pauli_apply]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [← hp, TauCeti.pauli_mul_self]
  have hd : (![0, Real.cos ξ, Real.sin ξ] : Fin 3 → ℝ) ⬝ᵥ ![0, Real.cos ξ, Real.sin ξ] = 1 := by
    simp [dotProduct, Fin.sum_univ_three]
    nlinarith [Real.cos_sq_add_sin_sq ξ]
  rw [hd]; simp

private theorem exp_smul_idempotent (a : ℂ) {P : Matrix (Fin 2) (Fin 2) ℂ} (hP : P * P = P) :
    NormedSpace.exp (a • P) = 1 + (Complex.exp a - 1) • P := by
  have hpow : ∀ n : ℕ, (a • P) ^ (n + 1) = a ^ (n + 1) • P := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [pow_succ _ (n + 1), ih, smul_mul_smul_comm, hP, ← pow_succ]
  have hexp_mat := congrFun (NormedSpace.exp_eq_tsum ℂ (𝔸 := Matrix (Fin 2) (Fin 2) ℂ)) (a • P)
  have hsum_c : Summable (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ * a ^ n) := by
    simpa only [smul_eq_mul] using NormedSpace.expSeries_summable' (𝕂 := ℂ) (𝔸 := ℂ) a
  have hsum_term : Summable (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ • (a • P) ^ n)) := by
    refine (summable_nat_add_iff 1).mp ?_
    simpa only [hpow, smul_smul] using (summable_nat_add_iff 1).mpr (hsum_c.smul_const P)
  rw [hexp_mat, hsum_term.tsum_eq_zero_add]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul]
  have htail : (∑' n : ℕ, ((n + 1).factorial : ℂ)⁻¹ • (a • P) ^ (n + 1)) =
      (∑' n : ℕ, ((n + 1).factorial : ℂ)⁻¹ * a ^ (n + 1)) • P := by
    have h1 : (fun n : ℕ ↦ ((n + 1).factorial : ℂ)⁻¹ • (a • P) ^ (n + 1)) =
        fun n : ℕ ↦ (((n + 1).factorial : ℂ)⁻¹ * a ^ (n + 1)) • P := by
      ext1 n; rw [hpow, smul_smul]
    rw [h1, ((summable_nat_add_iff 1).mpr hsum_c).tsum_smul_const P]
  have hcomplex : Complex.exp a = 1 + ∑' n : ℕ, ((n + 1).factorial : ℂ)⁻¹ * a ^ (n + 1) := by
    have hc := congrFun (NormedSpace.exp_eq_tsum ℂ (𝔸 := ℂ)) a
    rw [Complex.exp_eq_exp_ℂ]
    change NormedSpace.exp a = _
    rw [hc]
    simp_rw [smul_eq_mul]
    rw [hsum_c.tsum_eq_zero_add]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_mul]
  rw [htail, hcomplex, add_sub_cancel_left]

theorem exp_pauliUnitAxis (ρ ξ : ℝ) :
    NormedSpace.exp ((ρ : ℂ) • pauliUnitAxis ξ) =
      (Real.cosh ρ : ℂ) • pauliSigma0 + (Real.sinh ρ : ℂ) • pauliUnitAxis ξ := by
  set Z := pauliUnitAxis ξ
  set P_pos : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • (1 + Z)
  set P_neg : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • (1 - Z)
  have hZ2 : Z * Z = 1 := pauliUnitAxis_sq ξ
  have hPp_sq : P_pos * P_pos = P_pos := by
    simp only [P_pos, smul_mul_smul_comm, mul_add, add_mul, one_mul, mul_one, hZ2]
    ext i j; simp; ring
  have hPn_sq : P_neg * P_neg = P_neg := by
    simp only [P_neg, smul_mul_smul_comm, mul_sub, sub_mul, one_mul, mul_one, hZ2]
    ext i j; simp; ring
  have hPpPn : P_pos * P_neg = 0 := by
    simp only [P_pos, P_neg, smul_mul_smul_comm, mul_sub, add_mul, one_mul, mul_one, hZ2]
    ext i j; simp; ring
  have hPnPp : P_neg * P_pos = 0 := by
    simp only [P_pos, P_neg, smul_mul_smul_comm, mul_add, sub_mul, one_mul, mul_one, hZ2]
    ext i j; simp
  have hcomm : Commute ((ρ : ℂ) • P_pos) ((-ρ : ℂ) • P_neg) := by
    rw [Commute, SemiconjBy, mul_smul_comm, smul_mul_assoc, hPpPn, mul_smul_comm,
      smul_mul_assoc, hPnPp]
    simp only [smul_zero]
  have hdecomp : (ρ : ℂ) • Z = (ρ : ℂ) • P_pos + (-ρ : ℂ) • P_neg := by
    simp only [P_pos, P_neg]; ext i j; simp; ring
  rw [hdecomp, Matrix.exp_add_of_commute _ _ hcomm, exp_smul_idempotent _ hPp_sq,
    exp_smul_idempotent _ hPn_sq]
  have hmul : (1 + (Complex.exp (ρ : ℂ) - 1) • P_pos) *
      (1 + (Complex.exp (-ρ : ℂ) - 1) • P_neg) =
      (Complex.exp (ρ : ℂ)) • P_pos + (Complex.exp (-ρ : ℂ)) • P_neg := by
    have hAB : ((Complex.exp (ρ : ℂ) - 1) • P_pos) *
        ((Complex.exp (-ρ : ℂ) - 1) • P_neg) = 0 := by
      rw [smul_mul_smul_comm, hPpPn, smul_zero]
    have hp1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) = P_pos + P_neg := by
      simp only [P_pos, P_neg]; ext i j; simp; ring
    calc (1 + (Complex.exp (ρ : ℂ) - 1) • P_pos) *
          (1 + (Complex.exp (-ρ : ℂ) - 1) • P_neg)
        = (1 * 1 + ((Complex.exp (ρ : ℂ) - 1) • P_pos) * 1) +
            (1 * ((Complex.exp (-ρ : ℂ) - 1) • P_neg) +
              ((Complex.exp (ρ : ℂ) - 1) • P_pos) * ((Complex.exp (-ρ : ℂ) - 1) • P_neg)) := by
            rw [mul_add, add_mul, add_mul]
      _ = (P_pos + P_neg) + (Complex.exp (ρ : ℂ) - 1) • P_pos +
            (Complex.exp (-ρ : ℂ) - 1) • P_neg := by
            rw [one_mul, mul_one, one_mul, hAB, add_zero, hp1, add_assoc]
      _ = (Complex.exp (ρ : ℂ)) • P_pos + (Complex.exp (-ρ : ℂ)) • P_neg := by
            rw [sub_smul, sub_smul, one_smul, one_smul]; abel
  rw [hmul, pauliSigma0_def, Real.cosh_eq, Real.sinh_eq]
  simp only [P_pos, P_neg, ← Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_add,
    Complex.ofReal_sub, Complex.ofReal_ofNat]
  ext i j; simp; ring

/-- Repaired polar formula for $J_{\mathcal{M}} = \sigma_1 e^{\rho Z}$ (`main.tex:765` replaces
$-i \sigma_1 \sinh\rho \sin\xi$ by $-i \sigma_2 \sinh\rho \sin\xi$). -/
def pauliRotatedSymm (ρ ξ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  pauliSigma1 * NormedSpace.exp ((ρ : ℂ) • pauliUnitAxis ξ)

theorem pauliRotatedSymm_def (ρ ξ : ℝ) :
    pauliRotatedSymm ρ ξ = pauliSigma1 * NormedSpace.exp ((ρ : ℂ) • pauliUnitAxis ξ) := by
  rw [pauliRotatedSymm]

theorem pauliRotatedSymm_eq (ρ ξ : ℝ) :
    pauliRotatedSymm ρ ξ =
      (Real.cosh ρ : ℂ) • pauliSigma1 -
        (Complex.I * Real.sinh ρ * Real.sin ξ) • pauliSigma2 +
        (Complex.I * Real.sinh ρ * Real.cos ξ) • pauliSigma3 := by
  rw [pauliRotatedSymm_def, exp_pauliUnitAxis, pauliUnitAxis_def, pauliSigma0_def, mul_add,
    mul_smul_comm, mul_one, mul_smul_comm, mul_add, mul_smul_comm, mul_smul_comm,
    pauliSigma1_mul_pauliSigma2, pauliSigma1_mul_pauliSigma3]
  simp only [smul_add, smul_smul, sub_eq_add_neg, add_assoc]
  rw [add_left_cancel_iff, add_comm]
  congr 1
  · rw [← neg_smul]; congr 1; ring
  · congr 1; ring

/-- Formal disproof of the literal formula in `main.tex:765` for $J_{\mathcal{M}}$: the middle
term has $\sigma_1$ instead of $\sigma_2$. -/
theorem disproof_uuu1_JM_formula :
    ∃ ρ ξ : ℝ,
      pauliSigma1 *
          NormedSpace.exp ((ρ : ℂ) • ((Real.cos ξ : ℂ) • pauliSigma2 +
            (Real.sin ξ : ℂ) • pauliSigma3)) ≠
        (Real.cosh ρ : ℂ) • pauliSigma1 -
          (Complex.I * Real.sinh ρ * Real.sin ξ) • pauliSigma1 +
          (Complex.I * Real.sinh ρ * Real.cos ξ) • pauliSigma3 := by
  refine ⟨1, Real.pi / 2, fun heq ↦ ?_⟩
  rw [← pauliUnitAxis_def, ← pauliRotatedSymm_def, pauliRotatedSymm_eq] at heq
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) heq
  rw [pauliSigma1_eq, pauliSigma2_eq, pauliSigma3_eq, Real.sin_pi_div_two, Real.cos_pi_div_two]
    at h01
  simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, zero_smul,
    Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.zero_apply, smul_eq_mul, mul_neg, sub_neg_eq_add] at h01
  have him := congrArg Complex.im h01
  simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add] at him
  have hpos : 0 < Real.sinh 1 := by
    rw [Real.sinh_eq]; linarith [Real.exp_lt_exp.mpr (show (-1 : ℝ) < 1 by norm_num)]
  linarith

theorem pauliRotatedSymm_mul_pauliSigma1 (ρ ξ : ℝ) :
    pauliRotatedSymm ρ ξ * pauliSigma1 = NormedSpace.exp (-((ρ : ℂ) • pauliUnitAxis ξ)) := by
  rw [pauliRotatedSymm_def, mul_assoc]
  have hconj : pauliSigma1 * ((ρ : ℂ) • pauliUnitAxis ξ) * pauliSigma1 =
      -((ρ : ℂ) • pauliUnitAxis ξ) := by
    have hanti := ((isHermitian_and_anticommute_pauliSigma1_iff ((ρ : ℂ) • pauliUnitAxis ξ)).mpr
      ⟨ρ * Real.cos ξ, ρ * Real.sin ξ, by
        rw [pauliUnitAxis_def, smul_add, smul_smul, smul_smul]; push_cast; rfl⟩).2
    rw [hanti, neg_mul, neg_mul, mul_assoc, pauliSigma1_mul_self, mul_one]
  have hu : IsUnit pauliSigma1 := ⟨⟨pauliSigma1, pauliSigma1, pauliSigma1_mul_self,
    pauliSigma1_mul_self⟩, rfl⟩
  have hinv : pauliSigma1⁻¹ = pauliSigma1 := Matrix.inv_eq_right_inv pauliSigma1_mul_self
  calc pauliSigma1 * (NormedSpace.exp ((ρ : ℂ) • pauliUnitAxis ξ) * pauliSigma1)
      = pauliSigma1 * NormedSpace.exp ((ρ : ℂ) • pauliUnitAxis ξ) * pauliSigma1⁻¹ := by
          rw [hinv, mul_assoc]
    _ = NormedSpace.exp (pauliSigma1 * ((ρ : ℂ) • pauliUnitAxis ξ) * pauliSigma1⁻¹) :=
          (Matrix.exp_conj pauliSigma1 _ hu).symm
    _ = NormedSpace.exp (-((ρ : ℂ) • pauliUnitAxis ξ)) := by rw [hinv, hconj]

theorem pauliSigma1_mul_pauliRotatedSymm (ρ ξ : ℝ) :
    pauliSigma1 * pauliRotatedSymm ρ ξ = NormedSpace.exp ((ρ : ℂ) • pauliUnitAxis ξ) := by
  rw [pauliRotatedSymm_def, ← mul_assoc, pauliSigma1_mul_self, one_mul]

@[simp]
theorem pauliRotatedSymm_mul_self (ρ ξ : ℝ) :
    pauliRotatedSymm ρ ξ * pauliRotatedSymm ρ ξ = 1 := by
  calc pauliRotatedSymm ρ ξ * pauliRotatedSymm ρ ξ
      = (pauliRotatedSymm ρ ξ * pauliSigma1) *
          NormedSpace.exp ((ρ : ℂ) • pauliUnitAxis ξ) := by
          rw [pauliRotatedSymm_def, ← mul_assoc]
    _ = NormedSpace.exp (-((ρ : ℂ) • pauliUnitAxis ξ)) *
          NormedSpace.exp ((ρ : ℂ) • pauliUnitAxis ξ) := by
          rw [pauliRotatedSymm_mul_pauliSigma1]
    _ = 1 := by
          rw [← Matrix.exp_add_of_commute _ _
            (Commute.neg_left (Commute.refl ((ρ : ℂ) • pauliUnitAxis ξ))),
            neg_add_cancel, NormedSpace.exp_zero]

theorem pauliRotatedSymm_anticommute (ρ ξ : ℝ) :
    pauliRotatedSymm ρ ξ * ((ρ : ℂ) • pauliUnitAxis ξ) =
      -(((ρ : ℂ) • pauliUnitAxis ξ) * pauliRotatedSymm ρ ξ) := by
  set Q := (ρ : ℂ) • pauliUnitAxis ξ
  have hanti : pauliSigma1 * Q = -Q * pauliSigma1 :=
    ((isHermitian_and_anticommute_pauliSigma1_iff Q).mpr ⟨ρ * Real.cos ξ, ρ * Real.sin ξ, by
      simp only [Q, pauliUnitAxis_def, smul_add, smul_smul]; push_cast; rfl⟩).2
  have hcomm_exp : NormedSpace.exp Q * Q = Q * NormedSpace.exp Q := by
    have hexp : NormedSpace.exp Q =
        (Real.cosh ρ : ℂ) • 1 + (Real.sinh ρ : ℂ) • pauliUnitAxis ξ := by
      simpa only [Q, pauliSigma0_def] using exp_pauliUnitAxis ρ ξ
    rw [hexp]
    simp only [Q, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      smul_add, smul_smul, mul_comm]
  calc pauliRotatedSymm ρ ξ * Q = pauliSigma1 * (NormedSpace.exp Q * Q) := by
          rw [pauliRotatedSymm_def, mul_assoc]
    _ = (pauliSigma1 * Q) * NormedSpace.exp Q := by rw [hcomm_exp, mul_assoc]
    _ = -(Q * pauliRotatedSymm ρ ξ) := by
        rw [hanti, pauliRotatedSymm_def, neg_mul, neg_mul, mul_assoc]

private theorem pauliForm_eq_inner_sigma1 (f g : EuclideanSpace ℂ (Fin 2)) :
    pauliForm f g = ⟪pauliSigma1.toEuclideanLin f, g⟫_ℂ := by
  rw [← pauliDecomp_toSymm, form_eq_inner_symmExtCLM pauliForm_isSymm pauliDecomp,
    symmExtCLM_decompEmbed, inner_decompEmbed, pauliDecomp_decompInner]

private theorem pauliRotated_fix (ρ ξ : ℝ) (x : EuclideanSpace ℂ (Fin 2)) :
    (pauliRotatedSymm ρ ξ).toEuclideanLin ((1 + (pauliRotatedSymm ρ ξ).toEuclideanLin) x) =
      (1 + (pauliRotatedSymm ρ ξ).toEuclideanLin) x := by
  simp only [LinearMap.add_apply, one_apply_eq_self, map_add, ← LinearMap.comp_apply,
    ← Matrix.toLpLin_mul 2 2 2, pauliRotatedSymm_mul_self, Matrix.toLpLin_one,
    LinearMap.id_apply, add_comm]

private theorem pauliRotated_neg (ρ ξ : ℝ) (x : EuclideanSpace ℂ (Fin 2)) :
    (pauliRotatedSymm ρ ξ).toEuclideanLin ((1 - (pauliRotatedSymm ρ ξ).toEuclideanLin) x) =
      -((1 - (pauliRotatedSymm ρ ξ).toEuclideanLin) x) := by
  simp only [LinearMap.sub_apply, one_apply_eq_self, map_sub, ← LinearMap.comp_apply,
    ← Matrix.toLpLin_mul 2 2 2, pauliRotatedSymm_mul_self, Matrix.toLpLin_one,
    LinearMap.id_apply]
  abel

private theorem pauliRotated_quad_pos (ρ ξ : ℝ) {y : EuclideanSpace ℂ (Fin 2)} (hy : y ≠ 0) :
    0 < (⟪(pauliSigma1 * pauliRotatedSymm ρ ξ).toEuclideanLin y, y⟫_ℂ).re := by
  set Q2 : Matrix (Fin 2) (Fin 2) ℂ := ((ρ / 2 : ℝ) : ℂ) • pauliUnitAxis ξ
  have hQ2_herm : Q2.IsHermitian :=
    ((isHermitian_and_anticommute_pauliSigma1_iff Q2).mpr
      ⟨(ρ / 2) * Real.cos ξ, (ρ / 2) * Real.sin ξ, by
        simp only [Q2, pauliUnitAxis_def, smul_add, smul_smul]; push_cast; rfl⟩).1
  have hE2 : NormedSpace.exp Q2 * NormedSpace.exp Q2 = pauliSigma1 * pauliRotatedSymm ρ ξ := by
    rw [← Matrix.exp_add_of_commute _ _ rfl, pauliSigma1_mul_pauliRotatedSymm]
    congr 1; rw [← two_smul ℂ Q2, smul_smul]; push_cast; ring_nf
  have hquad : ⟪(pauliSigma1 * pauliRotatedSymm ρ ξ).toEuclideanLin y, y⟫_ℂ =
      ⟪(NormedSpace.exp Q2).toEuclideanLin y, (NormedSpace.exp Q2).toEuclideanLin y⟫_ℂ := by
    rw [← hE2, Matrix.toLpLin_mul 2 2 2, LinearMap.comp_apply, ← LinearMap.adjoint_inner_right,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hQ2_herm.exp.eq]
  rw [hquad, ← RCLike.re_to_complex, inner_self_eq_norm_sq]
  have hne : (NormedSpace.exp Q2).toEuclideanLin y ≠ 0 := by
    intro h0
    have hinv := congrArg (NormedSpace.exp (-Q2)).toEuclideanLin h0
    rw [map_zero, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul 2 2 2,
      ← Matrix.exp_add_of_commute _ _ (Commute.neg_left (Commute.refl Q2)), neg_add_cancel,
      NormedSpace.exp_zero, Matrix.toLpLin_one, LinearMap.id_apply] at hinv
    exact hy hinv
  exact sq_pos_of_pos (norm_pos_iff.mpr hne)

/-- The fundamental decomposition $\mathbb{C}^2 = \mathcal{M}_+ [\dot{+}] \mathcal{M}_-$
associated with $J_{\mathcal{M}} = \sigma_1 e^{\rho Z}$ via
$\mathcal{M}_\pm = \mathrm{range}(I \pm J_{\mathcal{M}})$ (`main.tex:767-773`). -/
def pauliRotatedDecomp (ρ ξ : ℝ) : FundamentalDecomp pauliForm where
  posSub := LinearMap.range (1 + (pauliRotatedSymm ρ ξ).toEuclideanLin)
  negSub := LinearMap.range (1 - (pauliRotatedSymm ρ ξ).toEuclideanLin)
  pos_pos := by
    rw [isPositiveSubspace_iff]
    rintro _ ⟨x, rfl⟩ hne
    rw [pauliForm_eq_inner_sigma1]
    nth_rw 1 [← pauliRotated_fix ρ ξ x]
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul 2 2 2]
    exact pauliRotated_quad_pos ρ ξ hne
  neg_neg := by
    rw [isNegativeSubspace_iff]
    rintro _ ⟨x, rfl⟩ hne
    rw [pauliForm_eq_inner_sigma1]
    have h1 : (1 - (pauliRotatedSymm ρ ξ).toEuclideanLin) x =
        -((pauliRotatedSymm ρ ξ).toEuclideanLin
          ((1 - (pauliRotatedSymm ρ ξ).toEuclideanLin) x)) := by
      rw [pauliRotated_neg, neg_neg]
    nth_rw 1 [h1]
    rw [map_neg, inner_neg_left, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul 2 2 2,
      Complex.neg_re]
    linarith [pauliRotated_quad_pos ρ ξ hne]
  ortho := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    set J := pauliRotatedSymm ρ ξ
    have hJ_symm : ∀ u v : EuclideanSpace ℂ (Fin 2),
        pauliForm (J.toEuclideanLin u) v = pauliForm u (J.toEuclideanLin v) := by
      intro u v
      have hherm : (pauliSigma1 * J).IsHermitian := by
        rw [pauliSigma1_mul_pauliRotatedSymm]
        exact Matrix.IsHermitian.exp ((isHermitian_and_anticommute_pauliSigma1_iff _).mpr
          ⟨ρ * Real.cos ξ, ρ * Real.sin ξ, by
            rw [pauliUnitAxis_def, smul_add, smul_smul, smul_smul]; push_cast; rfl⟩).1
      have hsigma1_herm : pauliSigma1.IsHermitian :=
        pauliSigma1_def ▸ TauCeti.isHermitian_pauli ![1, 0, 0]
      have hmat : Jᴴ * pauliSigma1 = pauliSigma1 * J := by
        calc Jᴴ * pauliSigma1 = Jᴴ * pauliSigma1ᴴ := by rw [hsigma1_herm.eq]
          _ = (pauliSigma1 * J)ᴴ := (Matrix.conjTranspose_mul pauliSigma1 J).symm
          _ = pauliSigma1 * J := hherm.eq
      rw [pauliForm_eq_inner_sigma1, pauliForm_eq_inner_sigma1, ← LinearMap.comp_apply,
        ← Matrix.toLpLin_mul 2 2 2, ← hmat, Matrix.toLpLin_mul 2 2 2, LinearMap.comp_apply,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
    have heq : pauliForm ((1 + J.toEuclideanLin) x) ((1 - J.toEuclideanLin) y) =
        -pauliForm ((1 + J.toEuclideanLin) x) ((1 - J.toEuclideanLin) y) := by
      calc pauliForm ((1 + J.toEuclideanLin) x) ((1 - J.toEuclideanLin) y)
          = pauliForm (J.toEuclideanLin ((1 + J.toEuclideanLin) x)) ((1 - J.toEuclideanLin) y) :=
            by rw [pauliRotated_fix]
        _ = pauliForm ((1 + J.toEuclideanLin) x) (J.toEuclideanLin ((1 - J.toEuclideanLin) y)) :=
            hJ_symm _ _
        _ = -pauliForm ((1 + J.toEuclideanLin) x) ((1 - J.toEuclideanLin) y) := by
            rw [pauliRotated_neg, map_neg]
    have h2 : (2 : ℂ) * pauliForm ((1 + J.toEuclideanLin) x) ((1 - J.toEuclideanLin) y) = 0 := by
      linear_combination heq
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  compl := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    set J := pauliRotatedSymm ρ ξ
    constructor
    · rw [eq_bot_iff]
      rintro f ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
      have h1 : (1 + J.toEuclideanLin) x = -(1 + J.toEuclideanLin) x := by
        calc (1 + J.toEuclideanLin) x = J.toEuclideanLin ((1 + J.toEuclideanLin) x) :=
              (pauliRotated_fix ρ ξ x).symm
          _ = J.toEuclideanLin ((1 - J.toEuclideanLin) y) := by rw [hy]
          _ = -((1 - J.toEuclideanLin) y) := pauliRotated_neg ρ ξ y
          _ = -((1 + J.toEuclideanLin) x) := by rw [hy]
      have h2 : (2 : ℂ) • (1 + J.toEuclideanLin) x = 0 := by
        rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr h1
      exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
    · rw [eq_top_iff]
      intro f _
      rw [Submodule.mem_sup]
      refine ⟨(1 / 2 : ℂ) • (1 + J.toEuclideanLin) f, ⟨(1 / 2 : ℂ) • f, by simp⟩,
        (1 / 2 : ℂ) • (1 - J.toEuclideanLin) f, ⟨(1 / 2 : ℂ) • f, by simp⟩, ?_⟩
      simp only [LinearMap.add_apply, LinearMap.sub_apply, one_apply_eq_self]
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring

theorem pauliRotatedDecomp_posSub (ρ ξ : ℝ) : (pauliRotatedDecomp ρ ξ).posSub =
    LinearMap.range (1 + (pauliRotatedSymm ρ ξ).toEuclideanLin) := by rw [pauliRotatedDecomp]
theorem pauliRotatedDecomp_negSub (ρ ξ : ℝ) : (pauliRotatedDecomp ρ ξ).negSub =
    LinearMap.range (1 - (pauliRotatedSymm ρ ξ).toEuclideanLin) := by rw [pauliRotatedDecomp]

theorem pauliRotatedDecomp_toSymm (ρ ξ : ℝ) :
    (pauliRotatedDecomp ρ ξ).toSymm = (pauliRotatedSymm ρ ξ).toEuclideanLin := by
  ext f i
  set J := pauliRotatedSymm ρ ξ
  have hdecomp : f = (1 / 2 : ℂ) • (1 + J.toEuclideanLin) f +
      (1 / 2 : ℂ) • (1 - J.toEuclideanLin) f := by
    simp only [LinearMap.add_apply, LinearMap.sub_apply, one_apply_eq_self]
    ext j; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
  have hpos_mem : (1 / 2 : ℂ) • (1 + J.toEuclideanLin) f ∈ (pauliRotatedDecomp ρ ξ).posSub := by
    rw [pauliRotatedDecomp_posSub]; exact ⟨(1 / 2 : ℂ) • f, by simp [J]⟩
  have hneg_mem : (1 / 2 : ℂ) • (1 - J.toEuclideanLin) f ∈ (pauliRotatedDecomp ρ ξ).negSub := by
    rw [pauliRotatedDecomp_negSub]; exact ⟨(1 / 2 : ℂ) • f, by simp [J]⟩
  have hpos : (pauliRotatedDecomp ρ ξ).posProj f = (1 / 2 : ℂ) • (1 + J.toEuclideanLin) f := by
    conv_lhs => rw [hdecomp]
    rw [map_add, (pauliRotatedDecomp ρ ξ).posProj_eq_self_of_mem hpos_mem,
      (pauliRotatedDecomp ρ ξ).posProj_eq_zero_of_mem_neg hneg_mem, add_zero]
  have hneg : (pauliRotatedDecomp ρ ξ).negProj f = (1 / 2 : ℂ) • (1 - J.toEuclideanLin) f := by
    conv_lhs => rw [hdecomp]
    rw [map_add, (pauliRotatedDecomp ρ ξ).negProj_eq_zero_of_mem_pos hpos_mem,
      (pauliRotatedDecomp ρ ξ).negProj_eq_self_of_mem hneg_mem, zero_add]
  rw [(pauliRotatedDecomp ρ ξ).toSymm_apply, hpos, hneg]
  simp only [PiLp.sub_apply, PiLp.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
    PiLp.add_apply, one_apply_eq_self, smul_eq_mul]
  ring

end ExampleUuu1

end Papers.arxiv_2411_04247
