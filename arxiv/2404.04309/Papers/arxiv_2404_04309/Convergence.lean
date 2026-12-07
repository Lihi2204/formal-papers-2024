module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasile Berinde, "An inertial self-adaptive
   algorithm for solving split feasibility problems and fixed point problems in the class of
   demicontractive mappings", arXiv:2404.04309v1, https://arxiv.org/abs/2404.04309. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_04309.Boundedness

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

/-!
# Subsequence Limit Lemma and Strong Convergence Theorem (Section 3, Lemma 7 & Theorem 1)

This module proves Lemma 7 and Theorem 1 of `arXiv:2404.04309v1`:

- **Auxiliary convergence sequences**: `hybridInertialPsi` (Eq. (31)), `hybridInertialLambda`,
  `hybridInertialPhi`, and `hybridInertialGamma`.
- **Subsequence limit lemma (Lemma 7)**: `limsup_hybridInertialLambda_le_zero`, proving
  that $\lim_{k\to\infty} \Psi_{n_k} = 0$ implies $\limsup_{k\to\infty} \Lambda_{n_k} \le 0$ via
  weak sequential compactness in Hilbert spaces and demiclosedness of $I - S_\lambda$ at $0$.
- **Variational inequality & strong convergence (Theorem 1)**:
  `existsUnique_variationalInequality_sfp_fixedPoints`,
  `tendsto_hybridInertialSeq_of_isDemicontractiveMap`, and
  `existsUnique_tendsto_hybridInertialSeq_of_isDemicontractiveMap`, proving that Algorithm 1
  converges strongly to the unique $x^* \in \mathrm{Fix}(S) \cap \mathrm{SFP}(C, Q)$ solving the
  variational inequality $\langle x - x^*, g(x^*) - x^*\rangle \le 0$ for all
  $x \in \mathrm{Fix}(S) \cap \mathrm{SFP}(C, Q)$.

## Main declarations

- `hybridInertialPsi`, `hybridInertialPsi_def`, `hybridInertialPsi_nonneg`
- `hybridInertialGamma`, `hybridInertialGamma_def`, `hybridInertialGamma_pos`,
  `eventually_hybridInertialGamma_lt_one`, `not_summable_hybridInertialGamma`
- `hybridInertialPhi`, `hybridInertialPhi_def`
- `hybridInertialLambda`, `hybridInertialLambda_def`
- `limsup_hybridInertialLambda_le_zero`
- `existsUnique_variationalInequality_sfp_fixedPoints`
- `tendsto_hybridInertialSeq_of_isDemicontractiveMap`,
  `existsUnique_tendsto_hybridInertialSeq_of_isDemicontractiveMap`

## Source correspondence

Anchored to `main.tex` (`arXiv:2404.04309v1`):
- Eq. (31), Eq. (32)–Eq. (42), Lemma 7: `hybridInertialPsi`,
  `hybridInertialLambda`, `limsup_hybridInertialLambda_le_zero`
- Eq. (44)–Eq. (48), Theorem 1:
  `existsUnique_variationalInequality_sfp_fixedPoints`,
  `tendsto_hybridInertialSeq_of_isDemicontractiveMap`,
  `existsUnique_tendsto_hybridInertialSeq_of_isDemicontractiveMap`
-/

public section

namespace Papers.arxiv_2404_04309

open Filter Set
open scoped Topology NNReal

section SubsequenceLemma

variable {H₁ H₂ : Type*}
variable [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

private lemma surjective_inclusionInDoubleDual_hilbert :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H₁) := by
  intro Φ
  let e := InnerProductSpace.toDual ℝ H₁
  let ψ : StrongDual ℝ H₁ :=
    { toLinearMap :=
        { toFun := fun y ↦ Φ (e y)
          map_add' := fun x y ↦ by simp [map_add]
          map_smul' := fun r x ↦ by simp }
      cont := Φ.cont.comp e.continuous }
  refine ⟨e.symm ψ, ?_⟩
  ext f
  have h1 : f (e.symm ψ) = inner ℝ (e.symm f) (e.symm ψ) := by
    rw [← InnerProductSpace.toDual_apply_apply, e.apply_symm_apply]
  have h2 : inner ℝ (e.symm f) (e.symm ψ) = inner ℝ (e.symm ψ) (e.symm f) :=
    real_inner_comm _ _
  have h3 : inner ℝ (e.symm ψ) (e.symm f) = ψ (e.symm f) := by
    rw [← InnerProductSpace.toDual_apply_apply, e.apply_symm_apply]
  have h4 : ψ (e.symm f) = Φ f := by
    dsimp only [ψ, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
    rw [e.apply_symm_apply]
  exact h1.trans (h2.trans (h3.trans h4))

private lemma exists_weak_subseq_of_bounded (u : ℕ → H₁) (hbdd : ∃ B : ℝ, ∀ n, ‖u n‖ ≤ B) :
    ∃ (u' : H₁) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun j ↦ toWeakSpace ℝ H₁ (u (φ j))) atTop (𝓝 (toWeakSpace ℝ H₁ u')) := by
  obtain ⟨B, hB⟩ := hbdd
  have hrange : Bornology.IsBounded (Set.range u) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨B, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hB n
  have hcomp : IsCompact (closure (toWeakSpace ℝ H₁ '' Set.range u)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded
      surjective_inclusionInDoubleDual_hilbert hrange
  exact TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp (fun n ↦ mem_range_self n)

private lemma mem_of_tendsto_toWeakSpace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Set E) (hclS : IsClosed S) (hconvS : Convex ℝ S) (w : ℕ → E) (hw : ∀ n, w n ∈ S)
    (x : E) (hlim : Tendsto (fun n ↦ toWeakSpace ℝ E (w n)) atTop (𝓝 (toWeakSpace ℝ E x))) :
    x ∈ S := by
  have hclosed : IsClosed (toWeakSpace ℝ E '' S) := by
    have h1 := hconvS.toWeakSpace_closure ℝ
    rw [hclS.closure_eq] at h1
    rw [h1]
    exact isClosed_closure
  have hmem : toWeakSpace ℝ E x ∈ toWeakSpace ℝ E '' S :=
    hclosed.mem_of_tendsto hlim (Eventually.of_forall fun n ↦ mem_image_of_mem _ (hw n))
  obtain ⟨y, hyS, hyx⟩ := hmem
  rwa [← (toWeakSpace ℝ E).injective hyx]

omit [CompleteSpace H₁] [CompleteSpace H₂] in
private lemma tendsto_toWeakSpace_clm (A : H₁ →L[ℝ] H₂) (w : ℕ → H₁) (x : H₁)
    (hlim : Tendsto (fun n ↦ toWeakSpace ℝ H₁ (w n)) atTop (𝓝 (toWeakSpace ℝ H₁ x))) :
    Tendsto (fun n ↦ toWeakSpace ℝ H₂ (A (w n))) atTop (𝓝 (toWeakSpace ℝ H₂ (A x))) := by
  let g : WeakSpace ℝ H₁ → WeakSpace ℝ H₂ :=
    fun z ↦ toWeakSpace ℝ H₂ (A ((toWeakSpace ℝ H₁).symm z))
  have hg : Continuous g := by
    refine WeakBilin.continuous_of_continuous_eval _ fun f ↦ ?_
    exact WeakBilin.eval_continuous _ (f.comp A)
  exact (hg.tendsto (toWeakSpace ℝ H₁ x)).comp hlim

private lemma tendsto_inner_of_tendsto_toWeakSpace (v : H₁) (w : ℕ → H₁) (x : H₁)
    (hlim : Tendsto (fun n ↦ toWeakSpace ℝ H₁ (w n)) atTop (𝓝 (toWeakSpace ℝ H₁ x))) :
    Tendsto (fun n ↦ inner ℝ v (w n)) atTop (𝓝 (inner ℝ v x)) := by
  let f : StrongDual ℝ H₁ := InnerProductSpace.toDual ℝ H₁ v
  have hev : Continuous (WeakBilin.eval (topDualPairing ℝ H₁).flip f) :=
    WeakBilin.eval_continuous _ f
  exact (hev.tendsto (toWeakSpace ℝ H₁ x)).comp hlim

private lemma tendsto_toWeakSpace_of_norm_sub_tendsto_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (w u : ℕ → E) (x : E)
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x)))
    (hdiff : Tendsto (fun n ↦ ‖w n - u n‖) atTop (𝓝 0)) :
    Tendsto (fun n ↦ toWeakSpace ℝ E (w n)) atTop (𝓝 (toWeakSpace ℝ E x)) := by
  have h0 : Tendsto (fun n ↦ w n - u n) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hdiff
  have hw0 : Tendsto (fun n ↦ toWeakSpace ℝ E (w n - u n)) atTop (𝓝 0) := by
    have hc := ((map_continuous (toWeakSpaceCLM ℝ E)).tendsto 0).comp h0
    simpa only [Function.comp_def, toWeakSpaceCLM_eq_toWeakSpace, map_zero] using hc
  have heq : (fun n ↦ toWeakSpace ℝ E (w n)) =
      fun n ↦ toWeakSpace ℝ E (u n) + toWeakSpace ℝ E (w n - u n) := by
    ext n
    rw [← map_add, add_sub_cancel]
  rw [heq]
  simpa only [add_zero] using hu.add hw0

/-- The auxiliary descent sequence $\Psi_n$ defined in Eq. (31). -/
noncomputable def hybridInertialPsi {C : Set H₁} (hneC : C.Nonempty) (hclC : IsClosed C)
    (hconvC : Convex ℝ C) {Q : Set H₂} (hneQ : Q.Nonempty) (hclQ : IsClosed Q)
    (hconvQ : Convex ℝ Q) (A : H₁ →L[ℝ] H₂) (S : H₁ → H₁) (lam : ℝ)
    (ρ α γ δ : ℕ → ℝ) (u : ℕ → H₁) (n : ℕ) : ℝ :=
  let T := krasnoselskiiAvg lam S
  let f := sfpObjective Q hneQ hclQ hconvQ A
  let gradF := sfpGrad Q hneQ hclQ hconvQ A
  let τ := adaptiveStepsize Q hneQ hclQ hconvQ A ρ u
  let z := (1 - δ n) • (u n - τ n • gradF (u n)) + δ n • T (u n)
  let y := hybridInertialStepY C hneC hclC hconvC Q hneQ hclQ hconvQ A S lam ρ δ u
  (1 - δ n) * (γ n / (1 - α n)) * ρ n * (4 - ρ n) * (f (u n) ^ 2 / ‖gradF (u n)‖ ^ 2) +
    δ n * (1 - δ n) * (γ n / (1 - α n)) * ‖T (u n) - u n + τ n • gradF (u n)‖ ^ 2 +
    (γ n / (1 - α n)) * ‖z - y n‖ ^ 2

/-- Definitional equality for `hybridInertialPsi`. -/
theorem hybridInertialPsi_def {C : Set H₁} (hneC : C.Nonempty) (hclC : IsClosed C)
    (hconvC : Convex ℝ C) {Q : Set H₂} (hneQ : Q.Nonempty) (hclQ : IsClosed Q)
    (hconvQ : Convex ℝ Q) (A : H₁ →L[ℝ] H₂) (S : H₁ → H₁) (lam : ℝ)
    (ρ α γ δ : ℕ → ℝ) (u : ℕ → H₁) (n : ℕ) :
    hybridInertialPsi hneC hclC hconvC hneQ hclQ hconvQ A S lam ρ α γ δ u n =
      (1 - δ n) * (γ n / (1 - α n)) * ρ n * (4 - ρ n) *
          (sfpObjective Q hneQ hclQ hconvQ A (u n) ^ 2 /
            ‖sfpGrad Q hneQ hclQ hconvQ A (u n)‖ ^ 2) +
        δ n * (1 - δ n) * (γ n / (1 - α n)) *
          ‖krasnoselskiiAvg lam S (u n) - u n +
            adaptiveStepsize Q hneQ hclQ hconvQ A ρ u n •
              sfpGrad Q hneQ hclQ hconvQ A (u n)‖ ^ 2 +
        (γ n / (1 - α n)) *
          ‖(1 - δ n) • (u n - adaptiveStepsize Q hneQ hclQ hconvQ A ρ u n •
              sfpGrad Q hneQ hclQ hconvQ A (u n)) +
            δ n • krasnoselskiiAvg lam S (u n) -
            hybridInertialStepY C hneC hclC hconvC Q hneQ hclQ hconvQ A S lam ρ δ u n‖ ^ 2 := by
  unfold hybridInertialPsi
  rfl

/-- Nonnegativity of `hybridInertialPsi`. -/
theorem hybridInertialPsi_nonneg {C : Set H₁} (hneC : C.Nonempty) (hclC : IsClosed C)
    (hconvC : Convex ℝ C) {Q : Set H₂} (hneQ : Q.Nonempty) (hclQ : IsClosed Q)
    (hconvQ : Convex ℝ Q) (A : H₁ →L[ℝ] H₂) (S : H₁ → H₁) (lam : ℝ)
    {ρ α γ δ : ℕ → ℝ} (hρ₀ : ∀ n, 0 ≤ ρ n) (hρ₄ : ∀ n, ρ n ≤ 4) (hα₁ : ∀ n, α n < 1)
    (hγ₀ : ∀ n, 0 ≤ γ n) (hδ₀ : ∀ n, 0 ≤ δ n) (hδ₁ : ∀ n, δ n ≤ 1) (u : ℕ → H₁)
    (n : ℕ) :
    0 ≤ hybridInertialPsi hneC hclC hconvC hneQ hclQ hconvQ A S lam ρ α γ δ u n := by
  rw [hybridInertialPsi_def]
  have h1α : 0 ≤ 1 - α n := sub_nonneg.mpr (hα₁ n).le
  have h4ρ : 0 ≤ 4 - ρ n := sub_nonneg.mpr (hρ₄ n)
  have h1δ : 0 ≤ 1 - δ n := sub_nonneg.mpr (hδ₁ n)
  have hg : 0 ≤ γ n / (1 - α n) := div_nonneg (hγ₀ n) h1α
  positivity [hρ₀ n, hδ₀ n]

/-- The auxiliary contraction rate sequence $\Gamma_n = 2(1 - c)\alpha_n$. -/
def hybridInertialGamma (c : ℝ) (α : ℕ → ℝ) (n : ℕ) : ℝ :=
  2 * (1 - c) * α n

/-- Definitional equality for `hybridInertialGamma`. -/
theorem hybridInertialGamma_def (c : ℝ) (α : ℕ → ℝ) (n : ℕ) :
    hybridInertialGamma c α n = 2 * (1 - c) * α n := by
  unfold hybridInertialGamma
  rfl

/-- Positivity of `hybridInertialGamma` when $c < 1$ and $0 < \alpha_n$. -/
theorem hybridInertialGamma_pos {c : ℝ} (hc₁ : c < 1) {α : ℕ → ℝ} (hα₀ : ∀ n, 0 < α n)
    (n : ℕ) : 0 < hybridInertialGamma c α n := by
  rw [hybridInertialGamma_def]
  have h1c : 0 < 1 - c := sub_pos.mpr hc₁
  positivity [hα₀ n]

/-- Eventually `hybridInertialGamma c α n < 1` when $\alpha_n \to 0$. -/
theorem eventually_hybridInertialGamma_lt_one {c : ℝ} (hc₁ : c < 1)
    {α : ℕ → ℝ} (hα_zero : Tendsto α atTop (𝓝 0)) :
    ∀ᶠ n in atTop, hybridInertialGamma c α n < 1 := by
  have h1c : 0 < 1 - c := sub_pos.mpr hc₁
  have hpos : 0 < 1 / (2 * (1 - c)) := by positivity
  filter_upwards [hα_zero.eventually (gt_mem_nhds hpos)] with n hn
  rw [hybridInertialGamma_def]
  have hmul : 2 * (1 - c) * α n < 2 * (1 - c) * (1 / (2 * (1 - c))) :=
    mul_lt_mul_of_pos_left hn (by positivity)
  have heq : 2 * (1 - c) * (1 / (2 * (1 - c))) = 1 := by
    field_simp
  linarith

/-- Non-summability of `hybridInertialGamma` when $\sum \alpha_n = \infty$. -/
theorem not_summable_hybridInertialGamma {c : ℝ} (hc₁ : c < 1) {α : ℕ → ℝ}
    (hα_sum : ¬ Summable α) : ¬ Summable (hybridInertialGamma c α) := by
  intro hsum
  have hne : 2 * (1 - c) ≠ 0 := by linarith
  have hα' : Summable α := by
    have h := hsum.mul_left (2 * (1 - c))⁻¹
    convert h using 1
    ext n
    rw [hybridInertialGamma_def]
    field_simp
  exact hα_sum hα'

/-- The auxiliary perturbation sequence
$\Phi_n = 2\varepsilon_n \|u_n - x^*\| + 2\alpha_n \langle g(x_n) - x^*, x_{n+1} - x^*\rangle$
in Eq. (48). -/
noncomputable def hybridInertialPhi (g : H₁ → H₁) (x u : ℕ → H₁) (ε α : ℕ → ℝ) (xStar : H₁)
    (n : ℕ) : ℝ :=
  2 * ε n * ‖u n - xStar‖ + 2 * α n * inner ℝ (g (x n) - xStar) (x (n + 1) - xStar)

omit [CompleteSpace H₁] in
/-- Definitional equality for `hybridInertialPhi`. -/
theorem hybridInertialPhi_def (g : H₁ → H₁) (x u : ℕ → H₁) (ε α : ℕ → ℝ) (xStar : H₁)
    (n : ℕ) :
    hybridInertialPhi g x u ε α xStar n =
      2 * ε n * ‖u n - xStar‖ + 2 * α n * inner ℝ (g (x n) - xStar) (x (n + 1) - xStar) := by
  unfold hybridInertialPhi
  rfl

/-- The auxiliary sequence $\Lambda_n$ in Eq. (46) and Lemma 7. -/
noncomputable def hybridInertialLambda (c : ℝ) (g : H₁ → H₁) (x u v : ℕ → H₁)
    (ε α : ℕ → ℝ) (xStar : H₁) (n : ℕ) : ℝ :=
  (1 / (2 * (1 - c))) *
    (α n * ‖g (x n) - xStar‖ ^ 2 +
      2 * α n * ‖g (x n) - xStar‖ * ‖v n - xStar‖ +
      α n * ‖x n - xStar‖ ^ 2 +
      (2 * ε n / α n) * ‖u n - xStar‖ +
      2 * inner ℝ (g xStar - xStar) (v n - xStar))

omit [CompleteSpace H₁] in
/-- Definitional equality for `hybridInertialLambda`. -/
theorem hybridInertialLambda_def (c : ℝ) (g : H₁ → H₁) (x u v : ℕ → H₁)
    (ε α : ℕ → ℝ) (xStar : H₁) (n : ℕ) :
    hybridInertialLambda c g x u v ε α xStar n =
      (1 / (2 * (1 - c))) *
        (α n * ‖g (x n) - xStar‖ ^ 2 +
          2 * α n * ‖g (x n) - xStar‖ * ‖v n - xStar‖ +
          α n * ‖x n - xStar‖ ^ 2 +
          (2 * ε n / α n) * ‖u n - xStar‖ +
          2 * inner ℝ (g xStar - xStar) (v n - xStar)) := by
  unfold hybridInertialLambda
  rfl

omit [CompleteSpace H₁] in
private lemma hybridInertialLambda_bdd_below {c : ℝ} (hc₁ : c < 1) (g : H₁ → H₁)
    (x u v : ℕ → H₁) {ε α : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n) (hα₀ : ∀ n, 0 < α n)
    (xStar : H₁) {Bu : ℝ} (hBv : ∀ n, ‖v n - xStar‖ ≤ Bu) :
    ∃ mΛ : ℝ, ∀ n, mΛ ≤ hybridInertialLambda c g x u v ε α xStar n := by
  refine ⟨-(1 / (2 * (1 - c))) * (2 * (‖g xStar - xStar‖ * Bu)), fun n ↦ ?_⟩
  rw [hybridInertialLambda_def]
  have h1c : 0 < 1 / (2 * (1 - c)) := by
    have : 0 < 1 - c := sub_pos.mpr hc₁
    positivity
  have hinner : -(‖g xStar - xStar‖ * Bu) ≤ inner ℝ (g xStar - xStar) (v n - xStar) := by
    have habs : |inner ℝ (g xStar - xStar) (v n - xStar)| ≤ ‖g xStar - xStar‖ * Bu :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hBv n) (norm_nonneg _))
    linarith [(neg_abs_le (inner ℝ (g xStar - xStar) (v n - xStar)))]
  have ht1 : 0 ≤ α n * ‖g (x n) - xStar‖ ^ 2 := mul_nonneg (hα₀ n).le (sq_nonneg _)
  have ht2 : 0 ≤ 2 * α n * ‖g (x n) - xStar‖ * ‖v n - xStar‖ := by positivity [hα₀ n]
  have ht3 : 0 ≤ α n * ‖x n - xStar‖ ^ 2 := mul_nonneg (hα₀ n).le (sq_nonneg _)
  have ht4 : 0 ≤ (2 * ε n / α n) * ‖u n - xStar‖ := by positivity [hε n, hα₀ n]
  have hsum_ge :
      -(2 * (‖g xStar - xStar‖ * Bu)) ≤
        α n * ‖g (x n) - xStar‖ ^ 2 +
          2 * α n * ‖g (x n) - xStar‖ * ‖v n - xStar‖ +
          α n * ‖x n - xStar‖ ^ 2 +
          (2 * ε n / α n) * ‖u n - xStar‖ +
          2 * inner ℝ (g xStar - xStar) (v n - xStar) := by
    linarith
  calc -(1 / (2 * (1 - c))) * (2 * (‖g xStar - xStar‖ * Bu))
      = (1 / (2 * (1 - c))) * (-(2 * (‖g xStar - xStar‖ * Bu))) := by ring
    _ ≤ (1 / (2 * (1 - c))) *
          (α n * ‖g (x n) - xStar‖ ^ 2 +
            2 * α n * ‖g (x n) - xStar‖ * ‖v n - xStar‖ +
            α n * ‖x n - xStar‖ ^ 2 +
            (2 * ε n / α n) * ‖u n - xStar‖ +
            2 * inner ℝ (g xStar - xStar) (v n - xStar)) :=
        mul_le_mul_of_nonneg_left hsum_ge h1c.le

omit [CompleteSpace H₁] in
private lemma hybridInertialLambda_bdd_above {c : ℝ} (hc₁ : c < 1) (g : H₁ → H₁)
    (x u v : ℕ → H₁) {ε α : ℕ → ℝ} (hα₀ : ∀ n, 0 < α n)
    (hα₁ : ∀ n, α n < 1) (xStar : H₁) {Bx Bu Bg Bε : ℝ} (hBx0 : 0 ≤ Bx)
    (hBg0 : 0 ≤ Bg) (hBε1 : 1 ≤ Bε) (hBx : ∀ n, ‖x n - xStar‖ ≤ Bx)
    (hBu : ∀ n, ‖u n - xStar‖ ≤ Bu) (hBv : ∀ n, ‖v n - xStar‖ ≤ Bu)
    (hBg : ∀ n, ‖g (x n) - xStar‖ ≤ Bg) (hratio : ∀ n, ε n / α n ≤ Bε) :
    ∃ MΛ : ℝ, ∀ n, hybridInertialLambda c g x u v ε α xStar n ≤ MΛ := by
  refine ⟨(1 / (2 * (1 - c))) *
    (1 * Bg ^ 2 + (2 * 1) * (Bg * Bu) + 1 * Bx ^ 2 + (2 * Bε) * Bu +
      2 * (‖g xStar - xStar‖ * Bu)), fun n ↦ ?_⟩
  rw [hybridInertialLambda_def]
  have h1c : 0 < 1 / (2 * (1 - c)) := by
    have : 0 < 1 - c := sub_pos.mpr hc₁
    positivity
  have hinner : inner ℝ (g xStar - xStar) (v n - xStar) ≤ ‖g xStar - xStar‖ * Bu :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hBv n) (norm_nonneg _))
  have ht1 : α n * ‖g (x n) - xStar‖ ^ 2 ≤ 1 * Bg ^ 2 := by
    nlinarith [hα₀ n, hα₁ n, hBg n, norm_nonneg (g (x n) - xStar)]
  have ht2 : 2 * α n * ‖g (x n) - xStar‖ * ‖v n - xStar‖ ≤ (2 * 1) * (Bg * Bu) := by
    have h1 : ‖g (x n) - xStar‖ * ‖v n - xStar‖ ≤ Bg * Bu :=
      mul_le_mul (hBg n) (hBv n) (norm_nonneg _) (by positivity)
    calc 2 * α n * ‖g (x n) - xStar‖ * ‖v n - xStar‖
        = (2 * α n) * (‖g (x n) - xStar‖ * ‖v n - xStar‖) := by ring
      _ ≤ (2 * 1) * (Bg * Bu) :=
          mul_le_mul (by linarith [hα₁ n]) h1 (by positivity) (by norm_num)
  have ht3 : α n * ‖x n - xStar‖ ^ 2 ≤ 1 * Bx ^ 2 := by
    nlinarith [hα₀ n, hα₁ n, hBx n, norm_nonneg (x n - xStar)]
  have ht4 : (2 * ε n / α n) * ‖u n - xStar‖ ≤ (2 * Bε) * Bu := by
    have h1 : 2 * ε n / α n ≤ 2 * Bε := by
      rw [mul_div_assoc]
      linarith [hratio n]
    exact mul_le_mul h1 (hBu n) (norm_nonneg _) (by positivity)
  exact mul_le_mul_of_nonneg_left (by linarith) h1c.le

omit [CompleteSpace H₁] in
private lemma tendsto_hybridInertialPhi_zero (g : H₁ → H₁) (x u : ℕ → H₁) {ε α : ℕ → ℝ}
    (hε : ∀ n, 0 ≤ ε n) (hc2 : Tendsto (fun n ↦ ε n / α n) atTop (𝓝 0))
    (hc3 : Tendsto α atTop (𝓝 0)) (hα₀ : ∀ n, 0 < α n) (xStar : H₁) {Bx Bu Bg : ℝ}
    (hBg0 : 0 ≤ Bg) (hBx : ∀ n, ‖x n - xStar‖ ≤ Bx)
    (hBu : ∀ n, ‖u n - xStar‖ ≤ Bu) (hBg : ∀ n, ‖g (x n) - xStar‖ ≤ Bg) :
    Tendsto (hybridInertialPhi g x u ε α xStar) atTop (𝓝 0) := by
  have hε_zero : Tendsto ε atTop (𝓝 0) := by
    have hprod := hc3.mul hc2
    simp only [zero_mul] at hprod
    refine hprod.congr fun n ↦ ?_
    exact mul_div_cancel₀ _ (hα₀ n).ne'
  have ht1 : Tendsto (fun n ↦ 2 * ε n * ‖u n - xStar‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (hε_zero.const_mul 2).mul_const Bu)
      (Eventually.of_forall fun n ↦ by positivity [hε n])
      (Eventually.of_forall fun n ↦ mul_le_mul_of_nonneg_left (hBu n) (by positivity [hε n]))
  have ht2 : Tendsto (fun n ↦ 2 * α n * inner ℝ (g (x n) - xStar) (x (n + 1) - xStar))
      atTop (𝓝 0) := by
    have hbound : Tendsto (fun n ↦ 2 * α n * (Bg * Bx)) atTop (𝓝 0) := by
      simpa using (hc3.const_mul 2).mul_const (Bg * Bx)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall fun n ↦ ?_))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity [hα₀ n])]
    have hcs : |inner ℝ (g (x n) - xStar) (x (n + 1) - xStar)| ≤ Bg * Bx :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul (hBg n) (hBx (n + 1)) (norm_nonneg _) (by positivity))
    exact mul_le_mul_of_nonneg_left hcs (by positivity [hα₀ n])
  have hsum : Tendsto (fun n ↦ hybridInertialPhi g x u ε α xStar n) atTop (𝓝 (0 + 0)) := by
    simpa only [hybridInertialPhi_def] using ht1.add ht2
  simpa only [add_zero] using hsum

/-- **Lemma 7 (Eq. (32)–Eq. (42))**: For any subsequence $\{n_k\}$
along which $\Psi_{n_k} \to 0$, we have $\limsup_{k \to \infty} \Lambda_{n_k} \le 0$. -/
theorem limsup_hybridInertialLambda_le_zero {C : Set H₁} (hneC : C.Nonempty) (hclC : IsClosed C)
    (hconvC : Convex ℝ C) {Q : Set H₂} (hneQ : Q.Nonempty) (hclQ : IsClosed Q)
    (hconvQ : Convex ℝ Q) (A : H₁ →L[ℝ] H₂) {k : ℝ} {S : H₁ → H₁}
    (hS : IsDemicontractiveMap Set.univ k S)
    (hdemi : IsDemiclosedAtZero Set.univ (fun x ↦ x - S x)) {c : ℝ} {g : H₁ → H₁} (hc₀ : 0 ≤ c)
    (hc₁ : c < 1) (hg : ∀ x y, ‖g x - g y‖ ≤ c * ‖x - y‖) (x₀ x₁ : H₁) {θ lam : ℝ}
    (hθ : 0 ≤ θ) (hlam : lam ∈ Set.Ioo 0 (1 - k)) {ε ρ α β γ δ : ℕ → ℝ}
    (hε : ∀ n, 0 ≤ ε n) (hc1 : Filter.limsup β atTop < 1)
    (hc2 : Tendsto (fun n ↦ ε n / α n) atTop (𝓝 0)) (hc3 : Tendsto α atTop (𝓝 0))
    (hc4_inf : 0 < Filter.liminf δ atTop) (hc4_sup : Filter.limsup δ atTop < 1)
    (hsum : ∀ n, α n + β n + γ n = 1) (hρ₀ : ∀ n, 0 < ρ n) (hρ₄ : ∀ n, ρ n < 4)
    (hρ_inf : 0 < Filter.liminf ρ atTop) (hρ_sup : Filter.limsup ρ atTop < 4)
    (hα₀ : ∀ n, 0 < α n) (hα₁ : ∀ n, α n < 1) (hβ₀ : ∀ n, 0 < β n) (hβ₁ : ∀ n, β n < 1)
    (hγ₀ : ∀ n, 0 < γ n) (hδ₀ : ∀ n, 0 < δ n) (hδ₁ : ∀ n, δ n < 1) {xStar : H₁}
    (hxStar : xStar ∈ fixedPointsOn Set.univ S ∩ sfpSet C Q A)
    (hvi : ∀ w ∈ fixedPointsOn Set.univ S ∩ sfpSet C Q A,
      inner ℝ (g xStar - xStar) (w - xStar) ≤ 0)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hΨ_lim : Tendsto
      (hybridInertialPsi hneC hclC hconvC hneQ hclQ hconvQ A S lam ρ α γ δ
        (inertialExtrapolate θ ε
          (hybridInertialSeq C hneC hclC hconvC Q hneQ hclQ hconvQ A S g x₀ x₁
            θ lam ε ρ α β γ δ)) ∘ φ)
      atTop (𝓝 0)) :
    Filter.limsup
      (hybridInertialLambda c g
        (hybridInertialSeq C hneC hclC hconvC Q hneQ hclQ hconvQ A S g x₀ x₁
          θ lam ε ρ α β γ δ)
        (inertialExtrapolate θ ε
          (hybridInertialSeq C hneC hclC hconvC Q hneQ hclQ hconvQ A S g x₀ x₁
            θ lam ε ρ α β γ δ))
        (hybridInertialAuxV α β γ
          (inertialExtrapolate θ ε
            (hybridInertialSeq C hneC hclC hconvC Q hneQ hclQ hconvQ A S g x₀ x₁
              θ lam ε ρ α β γ δ))
          (hybridInertialStepY C hneC hclC hconvC Q hneQ hclQ hconvQ A S lam ρ δ
            (inertialExtrapolate θ ε
              (hybridInertialSeq C hneC hclC hconvC Q hneQ hclQ hconvQ A S g x₀ x₁
                θ lam ε ρ α β γ δ))))
        ε α xStar ∘ φ)
      atTop ≤ 0 := by
  set x := hybridInertialSeq C hneC hclC hconvC Q hneQ hclQ hconvQ A S g x₀ x₁
    θ lam ε ρ α β γ δ
  set u := inertialExtrapolate θ ε x
  set y := hybridInertialStepY C hneC hclC hconvC Q hneQ hclQ hconvQ A S lam ρ δ u
  set v := hybridInertialAuxV α β γ u y
  set T := krasnoselskiiAvg lam S
  set f := sfpObjective Q hneQ hclQ hconvQ A
  set gradF := sfpGrad Q hneQ hclQ hconvQ A
  set τ := adaptiveStepsize Q hneQ hclQ hconvQ A ρ u
  set z := fun n ↦ (1 - δ n) • (u n - τ n • gradF (u n)) + δ n • T (u n)
  have hxQ : A xStar ∈ Q := (mem_sfpSet_iff.mp hxStar.2).2
  obtain ⟨Bx, Bu, Bg, Bε, hBx0, hBu0, hBg0, hBε1, hBx, hBu, hBv, hBg, _⟩ :=
    bounded_sequences_of_hybridInertialSeq hneC hclC hconvC hneQ hclQ hconvQ
      A hS hc₀ hc₁ hg x₀ x₁ hθ hlam hε hc2 (fun n ↦ (hρ₀ n).le) (fun n ↦ (hρ₄ n).le)
      hα₀ hα₁ (fun n ↦ (hβ₀ n).le) (fun n ↦ (hγ₀ n).le) hsum (fun n ↦ (hδ₀ n).le)
      (fun n ↦ (hδ₁ n).le) hxStar
  obtain ⟨b_hi, hb_hi_lt, hb_ev⟩ : ∃ b < 1, ∀ᶠ n in atTop, β n ≤ b := by
    refine ⟨(Filter.limsup β atTop + 1) / 2, by linarith, ?_⟩
    exact eventually_lt_of_limsup_lt (by linarith)
      (isBoundedUnder_of_eventually_le (a := 1) (Eventually.of_forall fun n ↦ (hβ₁ n).le)) |>.mono
      fun _ h ↦ h.le
  obtain ⟨d_lo, hd_lo_pos, hd_lo_ev⟩ : ∃ d > 0, ∀ᶠ n in atTop, d ≤ δ n := by
    refine ⟨Filter.liminf δ atTop / 2, by linarith, ?_⟩
    exact eventually_lt_of_lt_liminf (by linarith)
      (isBoundedUnder_of_eventually_ge (a := 0) (Eventually.of_forall fun n ↦ (hδ₀ n).le)) |>.mono
      fun _ h ↦ h.le
  obtain ⟨d_hi, hd_hi_lt, hd_hi_ev⟩ : ∃ d < 1, ∀ᶠ n in atTop, δ n ≤ d := by
    refine ⟨(Filter.limsup δ atTop + 1) / 2, by linarith, ?_⟩
    exact eventually_lt_of_limsup_lt (by linarith)
      (isBoundedUnder_of_eventually_le (a := 1) (Eventually.of_forall fun n ↦ (hδ₁ n).le)) |>.mono
      fun _ h ↦ h.le
  obtain ⟨r_lo, hr_lo_pos, hr_lo_ev⟩ : ∃ r > 0, ∀ᶠ n in atTop, r ≤ ρ n := by
    refine ⟨Filter.liminf ρ atTop / 2, by linarith, ?_⟩
    exact eventually_lt_of_lt_liminf (by linarith)
      (isBoundedUnder_of_eventually_ge (a := 0) (Eventually.of_forall fun n ↦ (hρ₀ n).le)) |>.mono
      fun _ h ↦ h.le
  obtain ⟨r_hi, hr_hi_lt, hr_hi_ev⟩ : ∃ r < 4, ∀ᶠ n in atTop, ρ n ≤ r := by
    refine ⟨(Filter.limsup ρ atTop + 4) / 2, by linarith, ?_⟩
    exact eventually_lt_of_limsup_lt (by linarith)
      (isBoundedUnder_of_eventually_le (a := 4) (Eventually.of_forall fun n ↦ (hρ₄ n).le)) |>.mono
      fun _ h ↦ h.le
  have hα_ev : ∀ᶠ n in atTop, α n ≤ (1 - b_hi) / 2 :=
    (hc3.eventually (gt_mem_nhds (by linarith))).mono fun _ h ↦ h.le
  have hγ_lower : ∀ᶠ n in atTop, (1 - b_hi) / 2 ≤ γ n / (1 - α n) := by
    filter_upwards [hb_ev, hα_ev] with n hb ha
    have h1α_pos : 0 < 1 - α n := sub_pos.mpr (hα₁ n)
    have h1α_le : 1 - α n ≤ 1 := sub_le_self 1 (hα₀ n).le
    have hγ_ge : (1 - b_hi) / 2 ≤ γ n := by linarith [hsum n]
    calc (1 - b_hi) / 2
        ≤ γ n := hγ_ge
      _ ≤ γ n / (1 - α n) := le_div_self (hγ₀ n).le h1α_pos h1α_le
  set T1 : ℕ → ℝ := fun n ↦
    (1 - δ n) * (γ n / (1 - α n)) * ρ n * (4 - ρ n) * (f (u n) ^ 2 / ‖gradF (u n)‖ ^ 2)
  set T2 : ℕ → ℝ := fun n ↦
    δ n * (1 - δ n) * (γ n / (1 - α n)) * ‖T (u n) - u n + τ n • gradF (u n)‖ ^ 2
  set T3 : ℕ → ℝ := fun n ↦ (γ n / (1 - α n)) * ‖z n - y n‖ ^ 2
  have hT1_nonneg : ∀ n, 0 ≤ T1 n := fun n ↦ by
    have h1α : 0 ≤ 1 - α n := sub_nonneg.mpr (hα₁ n).le
    have h4ρ : 0 ≤ 4 - ρ n := sub_nonneg.mpr (hρ₄ n).le
    have h1δ : 0 ≤ 1 - δ n := sub_nonneg.mpr (hδ₁ n).le
    positivity [hρ₀ n, hγ₀ n]
  have hT2_nonneg : ∀ n, 0 ≤ T2 n := fun n ↦ by
    have h1α : 0 ≤ 1 - α n := sub_nonneg.mpr (hα₁ n).le
    have h1δ : 0 ≤ 1 - δ n := sub_nonneg.mpr (hδ₁ n).le
    positivity [hδ₀ n, hγ₀ n]
  have hT3_nonneg : ∀ n, 0 ≤ T3 n := fun n ↦ by
    have h1α : 0 ≤ 1 - α n := sub_nonneg.mpr (hα₁ n).le
    positivity [hγ₀ n]
  have hΨ_eq : ∀ n,
      hybridInertialPsi hneC hclC hconvC hneQ hclQ hconvQ A S lam ρ α γ δ u n =
        T1 n + T2 n + T3 n := fun _ ↦ rfl
  have hT1_lim : Tendsto (fun j ↦ T1 (φ j)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hΨ_lim
      (Eventually.of_forall fun j ↦ hT1_nonneg (φ j))
      (Eventually.of_forall fun j ↦ by
        dsimp only [Function.comp_def]
        rw [hΨ_eq]
        linarith [hT2_nonneg (φ j), hT3_nonneg (φ j)])
  have hT2_lim : Tendsto (fun j ↦ T2 (φ j)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hΨ_lim
      (Eventually.of_forall fun j ↦ hT2_nonneg (φ j))
      (Eventually.of_forall fun j ↦ by
        dsimp only [Function.comp_def]
        rw [hΨ_eq]
        linarith [hT1_nonneg (φ j), hT3_nonneg (φ j)])
  have hT3_lim : Tendsto (fun j ↦ T3 (φ j)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hΨ_lim
      (Eventually.of_forall fun j ↦ hT3_nonneg (φ j))
      (Eventually.of_forall fun j ↦ by
        dsimp only [Function.comp_def]
        rw [hΨ_eq]
        linarith [hT1_nonneg (φ j), hT2_nonneg (φ j)])
  set c₁ : ℝ := (1 - d_hi) * ((1 - b_hi) / 2) * r_lo * (4 - r_hi)
  have hc₁_pos : 0 < c₁ := by
    have : 0 < 1 - d_hi := sub_pos.mpr hd_hi_lt
    have : 0 < 1 - b_hi := sub_pos.mpr hb_hi_lt
    have : 0 < 4 - r_hi := sub_pos.mpr hr_hi_lt
    positivity
  have hratio_lim :
      Tendsto (fun j ↦ f (u (φ j)) ^ 2 / ‖gradF (u (φ j))‖ ^ 2) atTop (𝓝 0) := by
    have hev : ∀ᶠ j in atTop,
        f (u (φ j)) ^ 2 / ‖gradF (u (φ j))‖ ^ 2 ≤ c₁⁻¹ * T1 (φ j) := by
      filter_upwards [hφ.tendsto_atTop.eventually
        (hd_hi_ev.and (hγ_lower.and (hr_lo_ev.and hr_hi_ev)))] with j ⟨hdh, hgl, hrl, hrh⟩
      have h1δ : 1 - d_hi ≤ 1 - δ (φ j) := by linarith
      have h4ρ : 4 - r_hi ≤ 4 - ρ (φ j) := by linarith
      have hcoeff : c₁ ≤ (1 - δ (φ j)) * (γ (φ j) / (1 - α (φ j))) * ρ (φ j) * (4 - ρ (φ j)) := by
        dsimp only [c₁]
        have h1 : 0 < 1 - d_hi := sub_pos.mpr hd_hi_lt
        have h2 : 0 < (1 - b_hi) / 2 := by linarith
        have h3 : 0 < 4 - r_hi := sub_pos.mpr hr_hi_lt
        have hp1 : (1 - d_hi) * ((1 - b_hi) / 2) ≤ (1 - δ (φ j)) * (γ (φ j) / (1 - α (φ j))) :=
          mul_le_mul h1δ hgl h2.le (by linarith)
        have h1δ0 : 0 ≤ 1 - δ (φ j) := sub_nonneg.mpr (hδ₁ (φ j)).le
        have hg0 : 0 ≤ γ (φ j) / (1 - α (φ j)) := h2.le.trans hgl
        have hp2 : (1 - d_hi) * ((1 - b_hi) / 2) * r_lo ≤
            (1 - δ (φ j)) * (γ (φ j) / (1 - α (φ j))) * ρ (φ j) :=
          mul_le_mul hp1 hrl hr_lo_pos.le (mul_nonneg h1δ0 hg0)
        exact mul_le_mul hp2 h4ρ h3.le (mul_nonneg (mul_nonneg h1δ0 hg0) (hρ₀ (φ j)).le)
      have hrat0 : 0 ≤ f (u (φ j)) ^ 2 / ‖gradF (u (φ j))‖ ^ 2 := by positivity
      have hprod : c₁ * (f (u (φ j)) ^ 2 / ‖gradF (u (φ j))‖ ^ 2) ≤ T1 (φ j) := by
        dsimp only [T1]
        exact mul_le_mul_of_nonneg_right hcoeff hrat0
      calc f (u (φ j)) ^ 2 / ‖gradF (u (φ j))‖ ^ 2
          = c₁⁻¹ * (c₁ * (f (u (φ j)) ^ 2 / ‖gradF (u (φ j))‖ ^ 2)) := by field_simp
        _ ≤ c₁⁻¹ * T1 (φ j) := mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr hc₁_pos.le)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hT1_lim.const_mul c₁⁻¹)
      (Eventually.of_forall fun _ ↦ by positivity) hev
  have hgradF_bdd : ∀ n, ‖gradF (u n)‖ ≤ ‖A‖ ^ 2 * Bu := fun n ↦ by
    have h0 : gradF xStar = 0 := by
      dsimp only [gradF]
      rw [sfpGrad_def, GameTheory.hilbertProjection_eq_self hneQ hclQ.isComplete hconvQ hxQ,
        sub_self, map_zero]
    calc ‖gradF (u n)‖
        = ‖gradF (u n) - gradF xStar‖ := by rw [h0, sub_zero]
      _ ≤ ‖A‖ ^ 2 * ‖u n - xStar‖ := norm_sfpGrad_sub_le Q hneQ hclQ hconvQ A (u n) xStar
      _ ≤ ‖A‖ ^ 2 * Bu := mul_le_mul_of_nonneg_left (hBu n) (sq_nonneg _)
  have hf_sq_lim : Tendsto (fun j ↦ f (u (φ j)) ^ 2) atTop (𝓝 0) := by
    have hev : ∀ᶠ j in atTop,
        f (u (φ j)) ^ 2 ≤ (‖A‖ ^ 2 * Bu) ^ 2 * (f (u (φ j)) ^ 2 / ‖gradF (u (φ j))‖ ^ 2) := by
      refine Eventually.of_forall fun j ↦ ?_
      by_cases hgr : gradF (u (φ j)) = 0
      · have hf0 : f (u (φ j)) = 0 :=
          sfpObjective_eq_zero_of_sfpGrad_eq_zero hneQ hclQ hconvQ A ⟨xStar, hxQ⟩ hgr
        simp [hf0, hgr]
      · have hnorm0 : ‖gradF (u (φ j))‖ ^ 2 ≠ 0 :=
          pow_ne_zero 2 (norm_ne_zero_iff.mpr hgr)
        have hsq_eq :
            f (u (φ j)) ^ 2 =
              ‖gradF (u (φ j))‖ ^ 2 * (f (u (φ j)) ^ 2 / ‖gradF (u (φ j))‖ ^ 2) := by
          field_simp
        conv_lhs => rw [hsq_eq]
        refine mul_le_mul_of_nonneg_right ?_
          (div_nonneg (sq_nonneg (f (u (φ j)))) (sq_nonneg ‖gradF (u (φ j))‖))
        exact pow_le_pow_left₀ (norm_nonneg _) (hgradF_bdd (φ j)) 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hratio_lim.const_mul ((‖A‖ ^ 2 * Bu) ^ 2))
      (Eventually.of_forall fun _ ↦ sq_nonneg _) hev
  have hf_lim : Tendsto (fun j ↦ f (u (φ j))) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hf_sq_lim
    simp only [Real.sqrt_zero, Function.comp_def] at hsqrt
    refine hsqrt.congr fun j ↦ ?_
    exact Real.sqrt_sq (sfpObjective_nonneg Q hneQ hclQ hconvQ A (u (φ j)))
  have hprojQ_lim :
      Tendsto
        (fun j ↦ ‖A (u (φ j)) -
          GameTheory.hilbertProjection Q hneQ hclQ.isComplete hconvQ (A (u (φ j)))‖)
        atTop (𝓝 0) := by
    have h2f : Tendsto (fun j ↦ 2 * f (u (φ j))) atTop (𝓝 0) := by
      simpa using hf_lim.const_mul 2
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp h2f
    simp only [Real.sqrt_zero, Function.comp_def] at hsqrt
    refine hsqrt.congr fun j ↦ ?_
    have heq : 2 * f (u (φ j)) =
        ‖A (u (φ j)) -
          GameTheory.hilbertProjection Q hneQ hclQ.isComplete hconvQ (A (u (φ j)))‖ ^ 2 := by
      dsimp only [f]
      rw [sfpObjective_def]
      ring
    rw [heq]
    exact Real.sqrt_sq (norm_nonneg _)
  have hτ_grad_sq_lim :
      Tendsto (fun j ↦ (τ (φ j) * ‖gradF (u (φ j))‖) ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hratio_lim.const_mul 16)
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun j ↦ ?_)
    by_cases hgr : gradF (u (φ j)) = 0
    · simp [τ, hgr]
    · have hnorm0 : ‖gradF (u (φ j))‖ ^ 2 ≠ 0 :=
        pow_ne_zero 2 (norm_ne_zero_iff.mpr hgr)
      have heq : (τ (φ j) * ‖gradF (u (φ j))‖) ^ 2 =
          ρ (φ j) ^ 2 * (f (u (φ j)) ^ 2 / ‖gradF (u (φ j))‖ ^ 2) := by
        dsimp only [τ]
        rw [adaptiveStepsize_eq_div]
        change (ρ (φ j) * f (u (φ j)) / ‖gradF (u (φ j))‖ ^ 2 * ‖gradF (u (φ j))‖) ^ 2 = _
        field_simp
      rw [heq]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      nlinarith [hρ₀ (φ j), hρ₄ (φ j)]
  have hτ_grad_lim : Tendsto (fun j ↦ τ (φ j) * ‖gradF (u (φ j))‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hτ_grad_sq_lim
    simp only [Real.sqrt_zero, Function.comp_def] at hsqrt
    refine hsqrt.congr fun j ↦ Real.sqrt_sq (mul_nonneg
      (adaptiveStepsize_nonneg Q hneQ hclQ hconvQ A (fun m ↦ (hρ₀ m).le) u (φ j))
      (norm_nonneg _))
  set c₂ : ℝ := d_lo * (1 - d_hi) * ((1 - b_hi) / 2)
  have hc₂_pos : 0 < c₂ := by
    have : 0 < 1 - d_hi := sub_pos.mpr hd_hi_lt
    have : 0 < 1 - b_hi := sub_pos.mpr hb_hi_lt
    positivity
  have hT_shift_sq_lim :
      Tendsto (fun j ↦ ‖T (u (φ j)) - u (φ j) + τ (φ j) • gradF (u (φ j))‖ ^ 2) atTop (𝓝 0) := by
    have hev : ∀ᶠ j in atTop,
        ‖T (u (φ j)) - u (φ j) + τ (φ j) • gradF (u (φ j))‖ ^ 2 ≤ c₂⁻¹ * T2 (φ j) := by
      filter_upwards [hφ.tendsto_atTop.eventually
        (hd_lo_ev.and (hd_hi_ev.and hγ_lower))] with j ⟨hdl, hdh, hgl⟩
      have h1δ : 1 - d_hi ≤ 1 - δ (φ j) := by linarith
      have hcoeff : c₂ ≤ δ (φ j) * (1 - δ (φ j)) * (γ (φ j) / (1 - α (φ j))) := by
        dsimp only [c₂]
        have h1 : 0 < 1 - d_hi := sub_pos.mpr hd_hi_lt
        have h2 : 0 < (1 - b_hi) / 2 := by linarith
        have hp1 : d_lo * (1 - d_hi) ≤ δ (φ j) * (1 - δ (φ j)) :=
          mul_le_mul hdl h1δ h1.le (by linarith)
        exact mul_le_mul hp1 hgl h2.le
          (mul_nonneg (hδ₀ (φ j)).le (sub_nonneg.mpr (hδ₁ (φ j)).le))
      have hprod : c₂ * ‖T (u (φ j)) - u (φ j) + τ (φ j) • gradF (u (φ j))‖ ^ 2 ≤ T2 (φ j) := by
        dsimp only [T2]
        exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
      calc ‖T (u (φ j)) - u (φ j) + τ (φ j) • gradF (u (φ j))‖ ^ 2
          = c₂⁻¹ * (c₂ * ‖T (u (φ j)) - u (φ j) + τ (φ j) • gradF (u (φ j))‖ ^ 2) := by field_simp
        _ ≤ c₂⁻¹ * T2 (φ j) := mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr hc₂_pos.le)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hT2_lim.const_mul c₂⁻¹)
      (Eventually.of_forall fun _ ↦ sq_nonneg _) hev
  have hT_shift_lim :
      Tendsto (fun j ↦ ‖T (u (φ j)) - u (φ j) + τ (φ j) • gradF (u (φ j))‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hT_shift_sq_lim
    simp only [Real.sqrt_zero, Function.comp_def] at hsqrt
    refine hsqrt.congr fun j ↦ Real.sqrt_sq (norm_nonneg _)
  have hTu_sub_lim : Tendsto (fun j ↦ ‖T (u (φ j)) - u (φ j)‖) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hT_shift_lim.add hτ_grad_lim)
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun j ↦ ?_)
    have hsplit : T (u (φ j)) - u (φ j) =
        (T (u (φ j)) - u (φ j) + τ (φ j) • gradF (u (φ j))) - τ (φ j) • gradF (u (φ j)) := by
      abel
    have hsub := norm_sub_le (T (u (φ j)) - u (φ j) + τ (φ j) • gradF (u (φ j)))
      (τ (φ j) • gradF (u (φ j)))
    rw [← hsplit] at hsub
    calc ‖T (u (φ j)) - u (φ j)‖
        ≤ ‖T (u (φ j)) - u (φ j) + τ (φ j) • gradF (u (φ j))‖ +
            ‖τ (φ j) • gradF (u (φ j))‖ := hsub
      _ = ‖T (u (φ j)) - u (φ j) + τ (φ j) • gradF (u (φ j))‖ +
            τ (φ j) * ‖gradF (u (φ j))‖ := by
          rw [norm_smul, Real.norm_of_nonneg
            (adaptiveStepsize_nonneg Q hneQ hclQ hconvQ A (fun m ↦ (hρ₀ m).le) u (φ j))]
  set c₃ : ℝ := (1 - b_hi) / 2
  have hc₃_pos : 0 < c₃ := by dsimp only [c₃]; linarith
  have hzy_sq_lim : Tendsto (fun j ↦ ‖z (φ j) - y (φ j)‖ ^ 2) atTop (𝓝 0) := by
    have hev : ∀ᶠ j in atTop, ‖z (φ j) - y (φ j)‖ ^ 2 ≤ c₃⁻¹ * T3 (φ j) := by
      filter_upwards [hφ.tendsto_atTop.eventually hγ_lower] with j hgl
      have hprod : c₃ * ‖z (φ j) - y (φ j)‖ ^ 2 ≤ T3 (φ j) := by
        dsimp only [T3]
        exact mul_le_mul_of_nonneg_right hgl (sq_nonneg _)
      calc ‖z (φ j) - y (φ j)‖ ^ 2
          = c₃⁻¹ * (c₃ * ‖z (φ j) - y (φ j)‖ ^ 2) := by field_simp
        _ ≤ c₃⁻¹ * T3 (φ j) := mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr hc₃_pos.le)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hT3_lim.const_mul c₃⁻¹)
      (Eventually.of_forall fun _ ↦ sq_nonneg _) hev
  have hzy_lim : Tendsto (fun j ↦ ‖z (φ j) - y (φ j)‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hzy_sq_lim
    simp only [Real.sqrt_zero, Function.comp_def] at hsqrt
    refine hsqrt.congr fun j ↦ Real.sqrt_sq (norm_nonneg _)
  have huy_lim : Tendsto (fun j ↦ ‖u (φ j) - y (φ j)‖) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (hzy_lim.add hTu_sub_lim).add hτ_grad_lim)
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun j ↦ ?_)
    have hsplit : u (φ j) - y (φ j) =
        (z (φ j) - y (φ j)) - δ (φ j) • (T (u (φ j)) - u (φ j)) +
          (1 - δ (φ j)) • (τ (φ j) • gradF (u (φ j))) := by
      dsimp only [z]
      rw [smul_sub, smul_sub, sub_smul, one_smul]
      abel
    have htri1 := norm_add_le
      ((z (φ j) - y (φ j)) - δ (φ j) • (T (u (φ j)) - u (φ j)))
      ((1 - δ (φ j)) • (τ (φ j) • gradF (u (φ j))))
    have htri2 := norm_sub_le (z (φ j) - y (φ j)) (δ (φ j) • (T (u (φ j)) - u (φ j)))
    have hτ0 : 0 ≤ τ (φ j) :=
      adaptiveStepsize_nonneg Q hneQ hclQ hconvQ A (fun m ↦ (hρ₀ m).le) u (φ j)
    change ‖z (φ j) - y (φ j) - δ (φ j) • (T (u (φ j)) - u (φ j)) +
        (1 - δ (φ j)) • (τ (φ j) • gradF (u (φ j)))‖ ≤
      ‖z (φ j) - y (φ j) - δ (φ j) • (T (u (φ j)) - u (φ j))‖ +
        ‖(1 - δ (φ j)) • (τ (φ j) • gradF (u (φ j)))‖ at htri1
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (hδ₁ (φ j)).le),
      Real.norm_of_nonneg hτ0] at htri1
    change ‖z (φ j) - y (φ j) - δ (φ j) • (T (u (φ j)) - u (φ j)) +
        (1 - δ (φ j)) • (τ (φ j) • gradF (u (φ j)))‖ ≤
      ‖z (φ j) - y (φ j) - δ (φ j) • (T (u (φ j)) - u (φ j))‖ +
        (1 - δ (φ j)) * (τ (φ j) * ‖gradF (u (φ j))‖) at htri1
    rw [norm_smul, Real.norm_of_nonneg (hδ₀ (φ j)).le] at htri2
    have h1 : (1 - δ (φ j)) * (τ (φ j) * ‖gradF (u (φ j))‖) ≤ τ (φ j) * ‖gradF (u (φ j))‖ :=
      mul_le_of_le_one_left (mul_nonneg hτ0 (norm_nonneg _)) (sub_le_self 1 (hδ₀ (φ j)).le)
    have h2 : δ (φ j) * ‖T (u (φ j)) - u (φ j)‖ ≤ ‖T (u (φ j)) - u (φ j)‖ :=
      mul_le_of_le_one_left (norm_nonneg _) (hδ₁ (φ j)).le
    rw [hsplit]
    linarith
  have hvu_lim : Tendsto (fun j ↦ ‖v (φ j) - u (φ j)‖) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds huy_lim
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun j ↦ ?_)
    have h1α_pos : 0 < 1 - α (φ j) := sub_pos.mpr (hα₁ (φ j))
    have hcoeff_sum : β (φ j) / (1 - α (φ j)) + γ (φ j) / (1 - α (φ j)) = 1 := by
      rw [← add_div, div_eq_one_iff_eq h1α_pos.ne']
      linarith [hsum (φ j)]
    have hsplit : v (φ j) - u (φ j) = (γ (φ j) / (1 - α (φ j))) • (y (φ j) - u (φ j)) := by
      dsimp only [v]
      rw [hybridInertialAuxV_apply, smul_add, smul_smul, smul_smul,
        ← div_eq_inv_mul, ← div_eq_inv_mul, smul_sub]
      have hcu : (β (φ j) / (1 - α (φ j))) • u (φ j) +
          (γ (φ j) / (1 - α (φ j))) • u (φ j) = u (φ j) := by
        rw [← add_smul, hcoeff_sum, one_smul]
      calc (β (φ j) / (1 - α (φ j))) • u (φ j) + (γ (φ j) / (1 - α (φ j))) • y (φ j) - u (φ j)
          = (β (φ j) / (1 - α (φ j))) • u (φ j) + (γ (φ j) / (1 - α (φ j))) • y (φ j) -
              ((β (φ j) / (1 - α (φ j))) • u (φ j) +
                (γ (φ j) / (1 - α (φ j))) • u (φ j)) := by rw [hcu]
        _ = (γ (φ j) / (1 - α (φ j))) • y (φ j) - (γ (φ j) / (1 - α (φ j))) • u (φ j) := by
            abel
    have hle1 : γ (φ j) / (1 - α (φ j)) ≤ 1 := by
      rw [div_le_one h1α_pos]
      linarith [hsum (φ j), hβ₀ (φ j)]
    rw [hsplit, norm_smul, Real.norm_of_nonneg (div_nonneg (hγ₀ (φ j)).le h1α_pos.le),
      norm_sub_rev]
    nlinarith [norm_nonneg (u (φ j) - y (φ j))]
  by_contra hpos
  push Not at hpos
  set L : ℝ := Filter.limsup (hybridInertialLambda c g x u v ε α xStar ∘ φ) atTop
  have hfreq : ∃ᶠ j in atTop, L / 2 < hybridInertialLambda c g x u v ε α xStar (φ j) := by
    by_contra hnot
    rw [Filter.not_frequently] at hnot
    push Not at hnot
    obtain ⟨mΛ, hmΛ⟩ := hybridInertialLambda_bdd_below hc₁ g x u v hε hα₀ xStar hBv
    have hcobdd : IsCoboundedUnder (· ≤ ·) atTop
        (hybridInertialLambda c g x u v ε α xStar ∘ φ) :=
      isCoboundedUnder_le_of_eventually_le atTop
        (Eventually.of_forall fun j ↦ by dsimp only [Function.comp_def]; exact hmΛ (φ j))
    have hle : L ≤ L / 2 := limsup_le_of_le hcobdd hnot
    linarith
  have hex_step : ∀ B : ℕ, ∃ j ≥ B, L / 2 < hybridInertialLambda c g x u v ε α xStar (φ j) :=
    fun B ↦ frequently_atTop.mp hfreq B
  let ψ : ℕ → ℕ := Nat.rec (hex_step 0).choose (fun _ prev ↦ (hex_step (prev + 1)).choose)
  have hψ_strict : StrictMono ψ := strictMono_nat_of_lt_succ fun m ↦
    Nat.lt_of_succ_le (hex_step (ψ m + 1)).choose_spec.1
  have hψ_val : ∀ m, L / 2 < hybridInertialLambda c g x u v ε α xStar (φ (ψ m)) := by
    intro m
    induction m with
    | zero => exact (hex_step 0).choose_spec.2
    | succ m _ => exact (hex_step (ψ m + 1)).choose_spec.2
  obtain ⟨u', η, hη_strict, hu'_weak⟩ :=
    exists_weak_subseq_of_bounded (fun m ↦ u (φ (ψ m))) ⟨Bu + ‖xStar‖, fun m ↦ by
      have htri : ‖u (φ (ψ m))‖ ≤ ‖u (φ (ψ m)) - xStar‖ + ‖xStar‖ := by
        simpa using norm_add_le (u (φ (ψ m)) - xStar) xStar
      linarith [hBu (φ (ψ m))]⟩
  set σ : ℕ → ℕ := φ ∘ ψ ∘ η
  have hσ_strict : StrictMono σ := hφ.comp (hψ_strict.comp hη_strict)
  have hu'_fixS : u' ∈ fixedPointsOn Set.univ S := by
    have hdemiT : IsDemiclosedAtZero Set.univ (fun w ↦ w - T w) :=
      (isDemiclosedAtZero_sub_krasnoselskiiAvg_iff hlam.1.ne').mpr hdemi
    have hsub_zero : Tendsto (fun j ↦ u (σ j) - T (u (σ j))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnorm : (fun j ↦ ‖u (σ j) - T (u (σ j))‖) =
          (fun j ↦ ‖T (u (σ j)) - u (σ j)‖) := by
        ext j
        exact norm_sub_rev _ _
      rw [hnorm]
      exact hTu_sub_lim.comp (hψ_strict.comp hη_strict).tendsto_atTop
    have hu'_fixT : u' ∈ fixedPointsOn Set.univ T :=
      hdemiT.mem_fixedPointsOn (fun _ ↦ Set.mem_univ _) hu'_weak hsub_zero
    rwa [fixedPointsOn_krasnoselskiiAvg hlam.1.ne' Set.univ S] at hu'_fixT
  have hu'_C : u' ∈ C := by
    have hy_diff : Tendsto (fun j ↦ ‖y (σ j) - u (σ j)‖) atTop (𝓝 0) := by
      have hnorm : (fun j ↦ ‖y (σ j) - u (σ j)‖) = (fun j ↦ ‖u (σ j) - y (σ j)‖) := by
        ext j
        exact norm_sub_rev _ _
      rw [hnorm]
      exact huy_lim.comp (hψ_strict.comp hη_strict).tendsto_atTop
    exact mem_of_tendsto_toWeakSpace C hclC hconvC (fun j ↦ y (σ j))
      (fun j ↦ hybridInertialStepY_mem C hneC hclC hconvC Q hneQ hclQ hconvQ A S lam ρ δ u (σ j))
      u' (tendsto_toWeakSpace_of_norm_sub_tendsto_zero (fun j ↦ y (σ j)) (fun j ↦ u (σ j)) u'
        hu'_weak hy_diff)
  have hu'_Q : A u' ∈ Q := by
    have hAu_weak : Tendsto (fun j ↦ toWeakSpace ℝ H₂ (A (u (σ j)))) atTop
        (𝓝 (toWeakSpace ℝ H₂ (A u'))) :=
      tendsto_toWeakSpace_clm A (fun j ↦ u (σ j)) u' hu'_weak
    set q : ℕ → H₂ := fun j ↦
      GameTheory.hilbertProjection Q hneQ hclQ.isComplete hconvQ (A (u (σ j)))
    have hq_diff : Tendsto (fun j ↦ ‖q j - A (u (σ j))‖) atTop (𝓝 0) := by
      have hnorm : (fun j ↦ ‖q j - A (u (σ j))‖) = (fun j ↦ ‖A (u (σ j)) - q j‖) := by
        ext j
        exact norm_sub_rev _ _
      rw [hnorm]
      exact hprojQ_lim.comp (hψ_strict.comp hη_strict).tendsto_atTop
    exact mem_of_tendsto_toWeakSpace Q hclQ hconvQ q
      (fun j ↦ GameTheory.hilbertProjection_mem Q hneQ hclQ.isComplete hconvQ (A (u (σ j))))
      (A u') (tendsto_toWeakSpace_of_norm_sub_tendsto_zero q (fun j ↦ A (u (σ j))) (A u')
        hAu_weak hq_diff)
  have hvi_u' : inner ℝ (g xStar - xStar) (u' - xStar) ≤ 0 :=
    hvi u' ⟨hu'_fixS, mem_sfpSet_iff.mpr ⟨hu'_C, hu'_Q⟩⟩
  have hinner_u : Tendsto (fun j ↦ inner ℝ (g xStar - xStar) (u (σ j) - xStar)) atTop
      (𝓝 (inner ℝ (g xStar - xStar) (u' - xStar))) := by
    have hlim := tendsto_inner_of_tendsto_toWeakSpace (g xStar - xStar) (fun j ↦ u (σ j)) u'
      hu'_weak
    have heq : ∀ w : H₁,
        inner ℝ (g xStar - xStar) (w - xStar) =
          inner ℝ (g xStar - xStar) w - inner ℝ (g xStar - xStar) xStar :=
      fun w ↦ inner_sub_right _ _ _
    simp_rw [heq]
    exact hlim.sub_const _
  have hinner_vu :
      Tendsto (fun j ↦ inner ℝ (g xStar - xStar) (v (σ j) - u (σ j))) atTop (𝓝 0) := by
    have hnorm0 :
        Tendsto (fun j ↦ ‖g xStar - xStar‖ * ‖v (σ j) - u (σ j)‖) atTop (𝓝 0) := by
      dsimp only [σ, Function.comp_def]
      simpa using (hvu_lim.comp (hψ_strict.comp hη_strict).tendsto_atTop).const_mul
        ‖g xStar - xStar‖
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hnorm0
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall fun j ↦ ?_))
    rw [Real.norm_eq_abs]
    exact abs_real_inner_le_norm _ _
  have hinner_v : Tendsto (fun j ↦ inner ℝ (g xStar - xStar) (v (σ j) - xStar)) atTop
      (𝓝 (inner ℝ (g xStar - xStar) (u' - xStar))) := by
    have heq : (fun j ↦ inner ℝ (g xStar - xStar) (v (σ j) - xStar)) =
        fun j ↦ inner ℝ (g xStar - xStar) (u (σ j) - xStar) +
          inner ℝ (g xStar - xStar) (v (σ j) - u (σ j)) := by
      ext j
      rw [← inner_add_right]
      congr 1
      abel
    rw [heq]
    simpa using hinner_u.add hinner_vu
  have hα_σ : Tendsto (fun j ↦ α (σ j)) atTop (𝓝 0) := hc3.comp hσ_strict.tendsto_atTop
  have hratio_σ : Tendsto (fun j ↦ ε (σ j) / α (σ j)) atTop (𝓝 0) :=
    hc2.comp hσ_strict.tendsto_atTop
  have ht1_lim : Tendsto (fun j ↦ α (σ j) * ‖g (x (σ j)) - xStar‖ ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hα_σ.mul_const (Bg ^ 2))
      (Eventually.of_forall fun j ↦ mul_nonneg (hα₀ (σ j)).le (sq_nonneg _))
      (Eventually.of_forall fun j ↦ mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hBg (σ j)) 2) (hα₀ (σ j)).le)
  have ht2_lim :
      Tendsto (fun j ↦ 2 * α (σ j) * ‖g (x (σ j)) - xStar‖ * ‖v (σ j) - xStar‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (hα_σ.const_mul 2).mul_const (Bg * Bu))
      (Eventually.of_forall fun j ↦ by positivity [hα₀ (σ j)])
      (Eventually.of_forall fun j ↦ by
        have h1 : ‖g (x (σ j)) - xStar‖ * ‖v (σ j) - xStar‖ ≤ Bg * Bu :=
          mul_le_mul (hBg (σ j)) (hBv (σ j)) (norm_nonneg _) (by positivity)
        calc 2 * α (σ j) * ‖g (x (σ j)) - xStar‖ * ‖v (σ j) - xStar‖
            = (2 * α (σ j)) * (‖g (x (σ j)) - xStar‖ * ‖v (σ j) - xStar‖) := by ring
          _ ≤ (2 * α (σ j)) * (Bg * Bu) :=
              mul_le_mul_of_nonneg_left h1 (by positivity [hα₀ (σ j)]))
  have ht3_lim : Tendsto (fun j ↦ α (σ j) * ‖x (σ j) - xStar‖ ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hα_σ.mul_const (Bx ^ 2))
      (Eventually.of_forall fun j ↦ mul_nonneg (hα₀ (σ j)).le (sq_nonneg _))
      (Eventually.of_forall fun j ↦ mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hBx (σ j)) 2) (hα₀ (σ j)).le)
  have ht4_lim : Tendsto (fun j ↦ (2 * ε (σ j) / α (σ j)) * ‖u (σ j) - xStar‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (hratio_σ.const_mul 2).mul_const Bu)
      (Eventually.of_forall fun j ↦ by positivity [hε (σ j), hα₀ (σ j)])
      (Eventually.of_forall fun j ↦ by
        have h1 : 2 * ε (σ j) / α (σ j) = 2 * (ε (σ j) / α (σ j)) := mul_div_assoc _ _ _
        rw [h1]
        exact mul_le_mul_of_nonneg_left (hBu (σ j)) (by positivity [hε (σ j), hα₀ (σ j)]))
  have hΛ_σ_lim :
      Tendsto (fun j ↦ hybridInertialLambda c g x u v ε α xStar (σ j)) atTop
        (𝓝 ((1 / (2 * (1 - c))) * (2 * inner ℝ (g xStar - xStar) (u' - xStar)))) := by
    have hsum_lim := (((ht1_lim.add ht2_lim).add ht3_lim).add ht4_lim).add (hinner_v.const_mul 2)
    simp only [zero_add] at hsum_lim
    simpa only [hybridInertialLambda_def] using hsum_lim.const_mul (1 / (2 * (1 - c)))
  have hlim_le :
      (1 / (2 * (1 - c))) * (2 * inner ℝ (g xStar - xStar) (u' - xStar)) ≤ 0 := by
    have h1c : 0 < 1 / (2 * (1 - c)) := by
      have : 0 < 1 - c := sub_pos.mpr hc₁
      positivity
    nlinarith
  have hL2_le :
      L / 2 ≤ (1 / (2 * (1 - c))) * (2 * inner ℝ (g xStar - xStar) (u' - xStar)) :=
    ge_of_tendsto hΛ_σ_lim (Eventually.of_forall fun j ↦ (hψ_val (η j)).le)
  linarith

end SubsequenceLemma

section MainConvergenceTheorem

variable {H₁ H₂ : Type*}
variable [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

omit [CompleteSpace H₂] in
/-- **Existence and uniqueness of the variational inequality solution (Eq. (12))**:
When $C \subseteq H_1$, $Q \subseteq H_2$ are nonempty closed convex sets, $S : H_1 \to H_1$ is
$k$-demicontractive with $I - S$ demiclosed at $0$, $g : H_1 \to H_1$ is a $c$-contraction
($0 \le c < 1$), and $K = \mathrm{Fix}(S) \cap \mathrm{SFP}(C, Q) \ne \emptyset$, the
contraction $P_K \circ g$ has a unique fixed point $x^* \in K$, which uniquely solves
$\langle x - x^*, g(x^*) - x^*\rangle \le 0$ for all $x \in K$. -/
theorem existsUnique_variationalInequality_sfp_fixedPoints {C : Set H₁}
    (hclC : IsClosed C) (hconvC : Convex ℝ C) {Q : Set H₂}
    (hclQ : IsClosed Q) (hconvQ : Convex ℝ Q) (A : H₁ →L[ℝ] H₂) {k : ℝ} {S : H₁ → H₁}
    (hS : IsDemicontractiveMap Set.univ k S)
    (hdemi : IsDemiclosedAtZero Set.univ (fun x ↦ x - S x)) {c : ℝ} {g : H₁ → H₁}
    (hc₀ : 0 ≤ c) (hc₁ : c < 1) (hg : ∀ x y, ‖g x - g y‖ ≤ c * ‖x - y‖)
    (hneK : (fixedPointsOn Set.univ S ∩ sfpSet C Q A).Nonempty) :
    ∃! xStar : H₁,
      xStar ∈ fixedPointsOn Set.univ S ∩ sfpSet C Q A ∧
        ∀ x ∈ fixedPointsOn Set.univ S ∩ sfpSet C Q A,
          inner ℝ (x - xStar) (g xStar - xStar) ≤ 0 := by
  set K : Set H₁ := fixedPointsOn Set.univ S ∩ sfpSet C Q A
  have hclK : IsClosed K :=
    (isClosed_fixedPointsOn_of_isDemiclosedAtZero hdemi).inter (isClosed_sfpSet hclC hclQ A)
  have hconvK : Convex ℝ K :=
    (convex_fixedPointsOn_of_isDemicontractiveMap convex_univ hS).inter
      (convex_sfpSet hconvC hconvQ A)
  let F : H₁ → H₁ := fun x ↦ GameTheory.hilbertProjection K hneK hclK.isComplete hconvK (g x)
  let Kc : ℝ≥0 := ⟨c, hc₀⟩
  have hF_lip : LipschitzWith Kc F := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simp only [dist_eq_norm, Kc]
    have hp := (GameTheory.lipschitzWith_one_hilbertProjection K hneK hclK.isComplete
      hconvK).dist_le_mul (g x) (g y)
    simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hp
    exact hp.trans (hg x y)
  have hF_contr : ContractingWith Kc F := ⟨hc₁, hF_lip⟩
  have ⟨w₀, _⟩ := hneK
  obtain ⟨xStar, hfixF, _, _⟩ := hF_contr.exists_fixedPoint w₀ (edist_ne_top w₀ (F w₀))
  have hvi_iff : ∀ z : H₁,
      (z ∈ K ∧ ∀ x ∈ K, inner ℝ (x - z) (g z - z) ≤ 0) ↔ F z = z := by
    intro z
    rw [eq_comm, eq_hilbertProjection_iff_inner_le_zero hneK hclK hconvK]
    refine and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ ?_
    rw [real_inner_comm (g z - z) (x - z)]
  refine ⟨xStar, (hvi_iff xStar).mpr hfixF, fun yStar hyStar ↦ ?_⟩
  exact (hF_contr.fixedPoint_unique ((hvi_iff yStar).mp hyStar)).trans
    (hF_contr.fixedPoint_unique hfixF).symm

/-- **Theorem 1 (Eq. (44)–Eq. (48))**: Under the assumptions of
Algorithm 1 with $\mathrm{Fix}(S) \cap \mathrm{SFP}(C, Q) \ne \emptyset$, the sequence $\{x_n\}$
generated by Algorithm 1 converges strongly in $H_1$ to the unique element
$x^* \in \mathrm{Fix}(S) \cap \mathrm{SFP}(C, Q)$ solving the variational inequality
$\langle x - x^*, g(x^*) - x^*\rangle \le 0$ for all
$x \in \mathrm{Fix}(S) \cap \mathrm{SFP}(C, Q)$. -/
theorem tendsto_hybridInertialSeq_of_isDemicontractiveMap {C : Set H₁} (hneC : C.Nonempty)
    (hclC : IsClosed C) (hconvC : Convex ℝ C) {Q : Set H₂} (hneQ : Q.Nonempty)
    (hclQ : IsClosed Q) (hconvQ : Convex ℝ Q) (A : H₁ →L[ℝ] H₂) {k : ℝ} {S : H₁ → H₁}
    (hS : IsDemicontractiveMap Set.univ k S)
    (hdemi : IsDemiclosedAtZero Set.univ (fun x ↦ x - S x)) {c : ℝ} {g : H₁ → H₁}
    (hc₀ : 0 ≤ c) (hc₁ : c < 1) (hg : ∀ x y, ‖g x - g y‖ ≤ c * ‖x - y‖) (x₀ x₁ : H₁)
    {θ lam : ℝ} (hθ : 0 ≤ θ) (hlam : lam ∈ Set.Ioo 0 (1 - k)) {ε ρ α β γ δ : ℕ → ℝ}
    (hε : ∀ n, 0 ≤ ε n) (hc1 : Filter.limsup β atTop < 1)
    (hc2 : Tendsto (fun n ↦ ε n / α n) atTop (𝓝 0)) (hc3 : Tendsto α atTop (𝓝 0))
    (hc3_sum : ¬ Summable α) (hc4_inf : 0 < Filter.liminf δ atTop)
    (hc4_sup : Filter.limsup δ atTop < 1) (hsum : ∀ n, α n + β n + γ n = 1)
    (hρ₀ : ∀ n, 0 < ρ n) (hρ₄ : ∀ n, ρ n < 4) (hρ_inf : 0 < Filter.liminf ρ atTop)
    (hρ_sup : Filter.limsup ρ atTop < 4) (hα₀ : ∀ n, 0 < α n) (hα₁ : ∀ n, α n < 1)
    (hβ₀ : ∀ n, 0 < β n) (hβ₁ : ∀ n, β n < 1) (hγ₀ : ∀ n, 0 < γ n) (hδ₀ : ∀ n, 0 < δ n)
    (hδ₁ : ∀ n, δ n < 1)
    (hneK : (fixedPointsOn Set.univ S ∩ sfpSet C Q A).Nonempty) :
    ∃ xStar : H₁,
      (xStar ∈ fixedPointsOn Set.univ S ∩ sfpSet C Q A ∧
        ∀ x ∈ fixedPointsOn Set.univ S ∩ sfpSet C Q A,
          inner ℝ (x - xStar) (g xStar - xStar) ≤ 0) ∧
      Tendsto
        (hybridInertialSeq C hneC hclC hconvC Q hneQ hclQ hconvQ A S g x₀ x₁
          θ lam ε ρ α β γ δ)
        atTop (𝓝 xStar) := by
  obtain ⟨xStar, hxStar_vi, _⟩ := existsUnique_variationalInequality_sfp_fixedPoints
    hclC hconvC hclQ hconvQ A hS hdemi hc₀ hc₁ hg hneK
  refine ⟨xStar, hxStar_vi, ?_⟩
  obtain ⟨hxStar_mem, hxStar_sol⟩ := hxStar_vi
  set x := hybridInertialSeq C hneC hclC hconvC Q hneQ hclQ hconvQ A S g x₀ x₁
    θ lam ε ρ α β γ δ
  set u := inertialExtrapolate θ ε x
  set y := hybridInertialStepY C hneC hclC hconvC Q hneQ hclQ hconvQ A S lam ρ δ u
  set v := hybridInertialAuxV α β γ u y
  obtain ⟨Bx, Bu, Bg, Bε, hBx0, hBu0, hBg0, hBε1, hBx, hBu, hBv, hBg, hratio_bdd⟩ :=
    bounded_sequences_of_hybridInertialSeq hneC hclC hconvC hneQ hclQ hconvQ
      A hS hc₀ hc₁ hg x₀ x₁ hθ hlam hε hc2 (fun n ↦ (hρ₀ n).le) (fun n ↦ (hρ₄ n).le)
      hα₀ hα₁ (fun n ↦ (hβ₀ n).le) (fun n ↦ (hγ₀ n).le) hsum (fun n ↦ (hδ₀ n).le)
      (fun n ↦ (hδ₁ n).le) hxStar_mem
  have hineq1 : ∀ m : ℕ,
      ‖x (m + 2) - xStar‖ ^ 2 ≤
        (1 - hybridInertialGamma c α (m + 1)) * ‖x (m + 1) - xStar‖ ^ 2 +
          hybridInertialGamma c α (m + 1) * hybridInertialLambda c g x u v ε α xStar (m + 1) := by
    intro m
    set n := m + 1
    have hrec : x (n + 1) = α n • g (x n) + (1 - α n) • v n :=
      hybridInertialSeq_add_two_eq_auxV C hneC hclC hconvC Q hneQ hclQ hconvQ A S g x₀ x₁
        θ lam ε ρ α β γ δ (hα₁ n).ne
    have h1α : 0 ≤ 1 - α n := sub_nonneg.mpr (hα₁ n).le
    have hαp : 0 ≤ α n := (hα₀ n).le
    have hsplit : x (n + 1) - xStar = α n • (g (x n) - xStar) + (1 - α n) • (v n - xStar) := by
      rw [hrec, smul_sub, smul_sub]
      have hcx : α n • xStar + (1 - α n) • xStar = xStar := by
        rw [← add_smul, add_sub_cancel, one_smul]
      calc α n • g (x n) + (1 - α n) • v n - xStar
          = α n • g (x n) + (1 - α n) • v n - (α n • xStar + (1 - α n) • xStar) := by rw [hcx]
        _ = α n • g (x n) - α n • xStar + ((1 - α n) • v n - (1 - α n) • xStar) := by abel
    have hexp :
        ‖x (n + 1) - xStar‖ ^ 2 =
          α n ^ 2 * ‖g (x n) - xStar‖ ^ 2 + (1 - α n) ^ 2 * ‖v n - xStar‖ ^ 2 +
            2 * α n * inner ℝ (g (x n) - xStar) (v n - xStar) -
            2 * α n ^ 2 * inner ℝ (g (x n) - xStar) (v n - xStar) := by
      rw [hsplit, norm_add_sq_real, norm_smul, norm_smul,
        Real.norm_of_nonneg hαp, Real.norm_of_nonneg h1α, mul_pow, mul_pow,
        inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      ring
    have hneg_inner :
        -inner ℝ (g (x n) - xStar) (v n - xStar) ≤ ‖g (x n) - xStar‖ * ‖v n - xStar‖ :=
      (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    have hsplit_g :
        inner ℝ (g (x n) - xStar) (v n - xStar) =
          inner ℝ (g (x n) - g xStar) (v n - xStar) + inner ℝ (g xStar - xStar) (v n - xStar) := by
      have : g (x n) - xStar = (g (x n) - g xStar) + (g xStar - xStar) := by abel
      rw [this, inner_add_left]
    have hg_inner :
        2 * inner ℝ (g (x n) - g xStar) (v n - xStar) ≤
          c * (‖x n - xStar‖ ^ 2 + ‖v n - xStar‖ ^ 2) := by
      have h1 : inner ℝ (g (x n) - g xStar) (v n - xStar) ≤
          ‖g (x n) - g xStar‖ * ‖v n - xStar‖ := real_inner_le_norm _ _
      have h2 : ‖g (x n) - g xStar‖ * ‖v n - xStar‖ ≤ c * ‖x n - xStar‖ * ‖v n - xStar‖ :=
        mul_le_mul_of_nonneg_right (hg _ _) (norm_nonneg _)
      have h3 : 2 * ‖x n - xStar‖ * ‖v n - xStar‖ ≤ ‖x n - xStar‖ ^ 2 + ‖v n - xStar‖ ^ 2 := by
        nlinarith [sq_nonneg (‖x n - xStar‖ - ‖v n - xStar‖)]
      nlinarith
    have heq18 :
        ‖x (n + 1) - xStar‖ ^ 2 ≤
          α n ^ 2 * ‖g (x n) - xStar‖ ^ 2 +
            2 * α n ^ 2 * ‖g (x n) - xStar‖ * ‖v n - xStar‖ +
            ((1 - α n) ^ 2 + α n * c) * ‖v n - xStar‖ ^ 2 +
            α n * c * ‖x n - xStar‖ ^ 2 +
            2 * α n * inner ℝ (g xStar - xStar) (v n - xStar) := by
      nlinarith [sq_nonneg (α n)]
    have hv_sq : ‖v n - xStar‖ ^ 2 ≤ ‖x n - xStar‖ ^ 2 + 2 * ε n * ‖u n - xStar‖ := by
      have hv_u := norm_hybridInertialAuxV_sub_le hneC hclC hconvC hneQ hclQ hconvQ A hS hlam
        (fun j ↦ (hρ₀ j).le) (fun j ↦ (hρ₄ j).le) hα₁ (fun j ↦ (hβ₀ j).le)
        (fun j ↦ (hγ₀ j).le) hsum (fun j ↦ (hδ₀ j).le) (fun j ↦ (hδ₁ j).le) u hxStar_mem n
      have hu_x := norm_inertialExtrapolate_sub_sq_le hθ hε x xStar n
      have hv_u2 : ‖v n - xStar‖ ^ 2 ≤ ‖u n - xStar‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hv_u 2
      linarith
    have hcoeff_nonneg : 0 ≤ (1 - α n) ^ 2 + α n * c := by positivity
    have hcoeff_le1 : (1 - α n) ^ 2 + α n * c ≤ 1 := by nlinarith [hα₁ n]
    have hΓΛ :
        hybridInertialGamma c α n * hybridInertialLambda c g x u v ε α xStar n =
          α n ^ 2 * ‖g (x n) - xStar‖ ^ 2 +
            2 * α n ^ 2 * ‖g (x n) - xStar‖ * ‖v n - xStar‖ +
            α n ^ 2 * ‖x n - xStar‖ ^ 2 +
            2 * ε n * ‖u n - xStar‖ +
            2 * α n * inner ℝ (g xStar - xStar) (v n - xStar) := by
      rw [hybridInertialGamma_def, hybridInertialLambda_def]
      have h1c : 1 - c ≠ 0 := (sub_pos.mpr hc₁).ne'
      have hαne : α n ≠ 0 := (hα₀ n).ne'
      field_simp
    have hΓ_id :
        (1 - hybridInertialGamma c α n) * ‖x n - xStar‖ ^ 2 + α n ^ 2 * ‖x n - xStar‖ ^ 2 =
          ((1 - α n) ^ 2 + 2 * α n * c) * ‖x n - xStar‖ ^ 2 := by
      rw [hybridInertialGamma_def]
      ring
    have hstep1 :
        ((1 - α n) ^ 2 + α n * c) * ‖v n - xStar‖ ^ 2 ≤
          ((1 - α n) ^ 2 + α n * c) * ‖x n - xStar‖ ^ 2 + 2 * ε n * ‖u n - xStar‖ := by
      have hm1 := mul_le_mul_of_nonneg_left hv_sq hcoeff_nonneg
      have hm2 : ((1 - α n) ^ 2 + α n * c) * (2 * ε n * ‖u n - xStar‖) ≤
          1 * (2 * ε n * ‖u n - xStar‖) :=
        mul_le_mul_of_nonneg_right hcoeff_le1 (by positivity [hε n])
      linarith
    change ‖x (n + 1) - xStar‖ ^ 2 ≤
      (1 - hybridInertialGamma c α n) * ‖x n - xStar‖ ^ 2 +
        hybridInertialGamma c α n * hybridInertialLambda c g x u v ε α xStar n
    linarith [heq18, hstep1, hΓΛ, hΓ_id]
  have hineq2 : ∀ m : ℕ,
      ‖x (m + 2) - xStar‖ ^ 2 ≤
        ‖x (m + 1) - xStar‖ ^ 2 -
          hybridInertialPsi hneC hclC hconvC hneQ hclQ hconvQ A S lam ρ α γ δ u (m + 1) +
          hybridInertialPhi g x u ε α xStar (m + 1) := by
    intro m
    set n := m + 1
    have hrec : x (n + 1) = α n • g (x n) + (1 - α n) • v n :=
      hybridInertialSeq_add_two_eq_auxV C hneC hclC hconvC Q hneQ hclQ hconvQ A S g x₀ x₁
        θ lam ε ρ α β γ δ (hα₁ n).ne
    have hsplit : x (n + 1) - xStar = (1 - α n) • (v n - xStar) + α n • (g (x n) - xStar) := by
      rw [hrec, smul_sub, smul_sub]
      have hcx : α n • xStar + (1 - α n) • xStar = xStar := by
        rw [← add_smul, add_sub_cancel, one_smul]
      calc α n • g (x n) + (1 - α n) • v n - xStar
          = α n • g (x n) + (1 - α n) • v n - (α n • xStar + (1 - α n) • xStar) := by rw [hcx]
        _ = (1 - α n) • v n - (1 - α n) • xStar + (α n • g (x n) - α n • xStar) := by abel
    have hlem1 := norm_add_sq_le_add_two_inner ((1 - α n) • (v n - xStar))
      (α n • (g (x n) - xStar))
    rw [← hsplit, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (hα₁ n).le), mul_pow,
      inner_smul_left, RCLike.conj_to_real] at hlem1
    have hv_sq := norm_hybridInertialAuxV_sub_sq_le hneC hclC hconvC hneQ hclQ hconvQ A hS hlam
      (fun j ↦ (hρ₀ j).le) hα₁ (fun j ↦ (hβ₀ j).le) (fun j ↦ (hγ₀ j).le) hsum
      (fun j ↦ (hδ₀ j).le) (fun j ↦ (hδ₁ j).le) u hxStar_mem n
    dsimp only at hv_sq
    have hu_sq := norm_inertialExtrapolate_sub_sq_le hθ hε x xStar n
    have h1α_sq : (1 - α n) ^ 2 ≤ 1 := by nlinarith [hα₀ n, hα₁ n]
    change ‖x (n + 1) - xStar‖ ^ 2 ≤
      ‖x n - xStar‖ ^ 2 -
        hybridInertialPsi hneC hclC hconvC hneQ hclQ hconvQ A S lam ρ α γ δ u n +
        hybridInertialPhi g x u ε α xStar n
    rw [hybridInertialPsi_def, hybridInertialPhi_def]
    nlinarith [sq_nonneg ‖v n - xStar‖]
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (eventually_hybridInertialGamma_lt_one hc₁ hc3)
  obtain ⟨MΛ, hMΛ⟩ := hybridInertialLambda_bdd_above hc₁ g x u v hα₀ hα₁ xStar
    hBx0 hBg0 hBε1 hBx hBu hBv hBg hratio_bdd
  have hvi_comm : ∀ w ∈ fixedPointsOn Set.univ S ∩ sfpSet C Q A,
      inner ℝ (g xStar - xStar) (w - xStar) ≤ 0 := fun w hw ↦ by
    rw [real_inner_comm]
    exact hxStar_sol w hw
  have hsq_lim : Tendsto (fun n ↦ ‖x n - xStar‖ ^ 2) atTop (𝓝 0) :=
    tendsto_zero_of_two_ineq (N₀ := max 1 N₀)
      (fun _ _ ↦ sq_nonneg _)
      (fun n _ ↦ hybridInertialGamma_pos hc₁ hα₀ n)
      (fun n hn ↦ hN₀ n ((le_max_right 1 N₀).trans hn))
      (fun n _ ↦ hybridInertialPsi_nonneg hneC hclC hconvC hneQ hclQ hconvQ A S lam
        (fun m ↦ (hρ₀ m).le) (fun m ↦ (hρ₄ m).le) hα₁ (fun m ↦ (hγ₀ m).le)
        (fun m ↦ (hδ₀ m).le) (fun m ↦ (hδ₁ m).le) u n)
      (fun n hn ↦ by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        exact hineq1 m)
      (fun n hn ↦ by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        exact hineq2 m)
      (not_summable_hybridInertialGamma hc₁ hc3_sum)
      (tendsto_hybridInertialPhi_zero g x u hε hc2 hc3 hα₀ xStar hBg0 hBx hBu hBg)
      (fun φ hφ hΨ_lim ↦ by
        have hlim_real := limsup_hybridInertialLambda_le_zero hneC hclC hconvC hneQ hclQ hconvQ
          A hS hdemi hc₀ hc₁ hg x₀ x₁ hθ hlam hε hc1 hc2 hc3 hc4_inf hc4_sup hsum
          hρ₀ hρ₄ hρ_inf hρ_sup hα₀ hα₁ hβ₀ hβ₁ hγ₀ hδ₀ hδ₁ hxStar_mem hvi_comm φ hφ hΨ_lim
        have hbdd : IsBoundedUnder (· ≤ ·) atTop
            (hybridInertialLambda c g x u v ε α xStar ∘ φ) :=
          isBoundedUnder_of_eventually_le (a := MΛ)
            (Eventually.of_forall fun k ↦ hMΛ (φ k))
        refine (Filter.limsup_le_iff).mpr fun y hy ↦ ?_
        cases y with
        | bot => exact absurd hy (not_lt_of_ge bot_le)
        | top => exact Eventually.of_forall fun _ ↦ EReal.coe_lt_top _
        | coe r =>
          have hr : 0 < r := EReal.coe_pos.mp hy
          exact (eventually_lt_of_limsup_lt (lt_of_le_of_lt hlim_real hr) hbdd).mono
            fun _ hk ↦ EReal.coe_lt_coe_iff.mpr hk)
  have hnorm_lim : Tendsto (fun n ↦ ‖x n - xStar‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
    simp only [Real.sqrt_zero, Function.comp_def] at hsqrt
    refine hsqrt.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_lim

/-- **Theorem 1 (unique-solution form)**: Combines
`tendsto_hybridInertialSeq_of_isDemicontractiveMap` and
`existsUnique_variationalInequality_sfp_fixedPoints` into a single `∃!` statement matching
`main.tex:643`: there is a unique $x^* \in \mathrm{Fix}(S) \cap \mathrm{SFP}(C, Q)$ solving
$\langle x - x^*, g(x^*) - x^*\rangle \le 0$ for all
$x \in \mathrm{Fix}(S) \cap \mathrm{SFP}(C, Q)$, and the sequence $\{x_n\}$ generated by Algorithm 1
converges strongly to $x^*$. -/
theorem existsUnique_tendsto_hybridInertialSeq_of_isDemicontractiveMap {C : Set H₁}
    (hneC : C.Nonempty) (hclC : IsClosed C) (hconvC : Convex ℝ C) {Q : Set H₂} (hneQ : Q.Nonempty)
    (hclQ : IsClosed Q) (hconvQ : Convex ℝ Q) (A : H₁ →L[ℝ] H₂) {k : ℝ} {S : H₁ → H₁}
    (hS : IsDemicontractiveMap Set.univ k S)
    (hdemi : IsDemiclosedAtZero Set.univ (fun x ↦ x - S x)) {c : ℝ} {g : H₁ → H₁}
    (hc₀ : 0 ≤ c) (hc₁ : c < 1) (hg : ∀ x y, ‖g x - g y‖ ≤ c * ‖x - y‖) (x₀ x₁ : H₁)
    {θ lam : ℝ} (hθ : 0 ≤ θ) (hlam : lam ∈ Set.Ioo 0 (1 - k)) {ε ρ α β γ δ : ℕ → ℝ}
    (hε : ∀ n, 0 ≤ ε n) (hc1 : Filter.limsup β atTop < 1)
    (hc2 : Tendsto (fun n ↦ ε n / α n) atTop (𝓝 0)) (hc3 : Tendsto α atTop (𝓝 0))
    (hc3_sum : ¬ Summable α) (hc4_inf : 0 < Filter.liminf δ atTop)
    (hc4_sup : Filter.limsup δ atTop < 1) (hsum : ∀ n, α n + β n + γ n = 1)
    (hρ₀ : ∀ n, 0 < ρ n) (hρ₄ : ∀ n, ρ n < 4) (hρ_inf : 0 < Filter.liminf ρ atTop)
    (hρ_sup : Filter.limsup ρ atTop < 4) (hα₀ : ∀ n, 0 < α n) (hα₁ : ∀ n, α n < 1)
    (hβ₀ : ∀ n, 0 < β n) (hβ₁ : ∀ n, β n < 1) (hγ₀ : ∀ n, 0 < γ n) (hδ₀ : ∀ n, 0 < δ n)
    (hδ₁ : ∀ n, δ n < 1)
    (hneK : (fixedPointsOn Set.univ S ∩ sfpSet C Q A).Nonempty) :
    ∃! xStar : H₁,
      (xStar ∈ fixedPointsOn Set.univ S ∩ sfpSet C Q A ∧
        ∀ x ∈ fixedPointsOn Set.univ S ∩ sfpSet C Q A,
          inner ℝ (x - xStar) (g xStar - xStar) ≤ 0) ∧
      Tendsto
        (hybridInertialSeq C hneC hclC hconvC Q hneQ hclQ hconvQ A S g x₀ x₁
          θ lam ε ρ α β γ δ)
        atTop (𝓝 xStar) := by
  obtain ⟨xStar, hxVi, huniq⟩ := existsUnique_variationalInequality_sfp_fixedPoints
    hclC hconvC hclQ hconvQ A hS hdemi hc₀ hc₁ hg hneK
  obtain ⟨yStar, hyVi, hyLim⟩ := tendsto_hybridInertialSeq_of_isDemicontractiveMap
    hneC hclC hconvC hneQ hclQ hconvQ A hS hdemi hc₀ hc₁ hg x₀ x₁ hθ hlam hε hc1 hc2 hc3
    hc3_sum hc4_inf hc4_sup hsum hρ₀ hρ₄ hρ_inf hρ_sup hα₀ hα₁ hβ₀ hβ₁ hγ₀ hδ₀ hδ₁ hneK
  have hxy : yStar = xStar := huniq yStar hyVi
  rw [hxy] at hyLim
  exact ⟨xStar, ⟨hxVi, hyLim⟩, fun z ⟨hzVi, _⟩ ↦ huniq z hzVi⟩

end MainConvergenceTheorem

end Papers.arxiv_2404_04309
