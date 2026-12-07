module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minh-Thang Do, Hoang-Long Ngo, Dai Taguchi,
   "Strong solution and approximation of time-dependent radial Dunkl processes with
   multiplicative noise", arXiv:2410.10457 (v1), https://arxiv.org/abs/2410.10457. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.RootSystem.EuclideanHarmonic
public import PaperLib.Probability.StochasticDifferentialEquation.LipschitzSDE

/-!
# Core Definitions and Deterministic Estimates for `arXiv:2410.10457`

This module introduces the core mathematical definitions and deterministic coefficient estimates
from Section 2 and Section 4 of Do, Ngo, and Taguchi,
*Strong solution and approximation of time-dependent radial Dunkl processes with multiplicative
noise* (`arXiv:2410.10457`).

## Main Definitions

- `fK`: the singular Dunkl repulsion drift
  $f_k(t, x) = \sum_{\alpha \in R_+} \frac{k(t, \alpha)}{\langle \alpha, x \rangle} \alpha$.
- `sigmaBar`: the effective diffusion magnitude $\overline{\sigma}(t, x)$, equal to
  $\max_i |\sigma_{i,i}(t, x)|$ when $\sigma(t, x)$ is a square diagonal matrix and the Frobenius
  norm $|\sigma(t, x)|$ otherwise.
- `Assump1`: Assumption 1 (`Ass_1`) of the paper.
- `IsRadialDunklSolution`: strong $\mathbb{W}$-valued solution of SDE (1) (`SDE_1`).
- `gEps`, `fKEps`, `LK`: the $\varepsilon$-truncated repulsion map
  $g_\varepsilon(x) = (\varepsilon \vee x)^{-1}$, truncated drift $f_{k,\varepsilon}$, and
  constant $L_k = \sum_{\alpha \in R_+} \|k(\cdot, \alpha)\|_\infty |\alpha|^2$.
- `pStar`: the critical negative-moment exponent $p_* \in [0, \infty]$.
- `HolderHalf`: the $1/2$-Hölder regularity hypothesis in time for Section 4.

## Main Results

- Deterministic estimates Eqs. (8)–(10) for $g_\varepsilon$ and
  Eqs. (12)–(15) for $f_{k,\varepsilon}$, together with the one-sided Lipschitz property
  of $f_k$ on the open Weyl chamber $\mathbb{W}$.
- Quadratic-form bounds for `sigmaBar` and `pStar`.
-/

open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
open MeasureTheory ProbabilityTheory EuclideanRootSystem TauCeti TauCeti.Probability

namespace Papers.arxiv_2410_10457

public section

variable {d r : ℕ}

/-- Column `j` of a real `d × r` matrix viewed as a vector in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def matrixCol (A : Matrix (Fin d) (Fin r) ℝ) (j : Fin r) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦ A i j)

/-- Unfolding lemma for `matrixCol`. -/
lemma matrixCol_apply (A : Matrix (Fin d) (Fin r) ℝ) (j : Fin r) (i : Fin d) :
    (matrixCol A j).ofLp i = A i j := by rfl

/-- Sum of squared column norms equals the squared Frobenius norm. -/
lemma sum_norm_sq_matrixCol (A : Matrix (Fin d) (Fin r) ℝ) :
    ∑ j : Fin r, ‖matrixCol A j‖ ^ 2 = frobNorm A ^ 2 := by
  rw [frobNorm_sq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  simp [matrixCol]

/-- Clip a time-dependent diffusion coefficient to `0` outside `[0, T]`. -/
noncomputable def clipTime (T : ℝ≥0)
    (σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ) :
    ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ :=
  fun t x ↦ if t ≤ T then σ t x else 0

/-- Evaluation of `clipTime` inside `[0, T]`. -/
@[simp]
lemma clipTime_of_le {T t : ℝ≥0} (ht : t ≤ T)
    (σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : clipTime T σ t x = σ t x := by
  simp [clipTime, ht]

/-- Evaluation of `clipTime` strictly past `T`. -/
@[simp]
lemma clipTime_of_gt {T t : ℝ≥0} (ht : T < t)
    (σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : clipTime T σ t x = 0 := by
  simp [clipTime, not_le.mpr ht]

/-- Predicate asserting that a real `d × r` matrix is square (`d = r`) and diagonal. -/
def IsDiagSquare (A : Matrix (Fin d) (Fin r) ℝ) : Prop :=
  ∃ h : d = r, ∀ i j : Fin d, i ≠ j → A i (h ▸ j) = 0

/-- Unfolding characterization of `IsDiagSquare`. -/
lemma isDiagSquare_iff (A : Matrix (Fin d) (Fin r) ℝ) :
    IsDiagSquare A ↔ ∃ h : d = r, ∀ i j : Fin d, i ≠ j → A i (h ▸ j) = 0 := by rfl

/-- Effective diffusion norm $\overline{\sigma}(t, x)$ from Section 2.2:
$\max_i |\sigma_{i,i}(t, x)|$ when $\sigma(t, x)$ is a square diagonal matrix, and the Frobenius
norm $|\sigma(t, x)|$ otherwise. -/
noncomputable def sigmaBar
    (σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  @dite _ (IsDiagSquare (σ t x)) (Classical.propDecidable _)
    (fun h ↦ ((Finset.univ.sup fun i : Fin d ↦ ‖σ t x i (h.choose ▸ i)‖₊ : ℝ≥0) : ℝ))
    (fun _ ↦ frobNorm (σ t x))

/-- Nonnegativity of `sigmaBar`. -/
lemma sigmaBar_nonneg (σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ sigmaBar σ t x := by
  unfold sigmaBar
  split_ifs with h
  · exact NNReal.coe_nonneg _
  · exact frobNorm_nonneg _

/-- Value of `sigmaBar` on a square diagonal matrix. -/
lemma sigmaBar_of_isDiagSquare {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {t : ℝ≥0} {x : EuclideanSpace ℝ (Fin d)} (h : d = r)
    (hdiag : ∀ i j : Fin d, i ≠ j → σ t x i (h ▸ j) = 0) :
    sigmaBar σ t x = ((Finset.univ.sup fun i : Fin d ↦ ‖σ t x i (h ▸ i)‖₊ : ℝ≥0) : ℝ) := by
  have hex : IsDiagSquare (σ t x) := ⟨h, hdiag⟩
  unfold sigmaBar
  rw [dite_eq_left_of_eq_true (eq_true hex)]

/-- Value of `sigmaBar` on a non-diagonal or non-square matrix. -/
lemma sigmaBar_of_not_isDiagSquare {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {t : ℝ≥0} {x : EuclideanSpace ℝ (Fin d)} (h : ¬ IsDiagSquare (σ t x)) :
    sigmaBar σ t x = frobNorm (σ t x) := by
  unfold sigmaBar
  rw [dite_eq_right_of_eq_false (eq_false h)]

/-- `sigmaBar` depends only on the matrix value `σ t x`. -/
lemma sigmaBar_congr_matrix
    {σ₁ σ₂ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {t₁ t₂ : ℝ≥0} {x₁ x₂ : EuclideanSpace ℝ (Fin d)} (h : σ₁ t₁ x₁ = σ₂ t₂ x₂) :
    sigmaBar σ₁ t₁ x₁ = sigmaBar σ₂ t₂ x₂ := by
  by_cases hd : IsDiagSquare (σ₁ t₁ x₁)
  · rcases hd with ⟨hdr, hdiag⟩
    have hdiag2 : ∀ i j : Fin d, i ≠ j → σ₂ t₂ x₂ i (hdr ▸ j) = 0 := fun i j hij ↦ by
      rw [← h]; exact hdiag i j hij
    rw [sigmaBar_of_isDiagSquare hdr hdiag, sigmaBar_of_isDiagSquare hdr hdiag2, h]
  · have hd2 : ¬ IsDiagSquare (σ₂ t₂ x₂) := fun h2 ↦ hd (h.symm ▸ h2)
    rw [sigmaBar_of_not_isDiagSquare hd, sigmaBar_of_not_isDiagSquare hd2, h]

/-- `sigmaBar` is bounded above by the Frobenius norm. -/
lemma sigmaBar_le_frobNorm (σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) : sigmaBar σ t x ≤ frobNorm (σ t x) := by
  unfold sigmaBar
  split_ifs with h
  · rw [← NNReal.coe_mk (frobNorm (σ t x)) (frobNorm_nonneg _)]
    exact_mod_cast Finset.sup_le fun i _ ↦ by
      change (‖σ t x i (h.choose ▸ i)‖₊ : ℝ) ≤ frobNorm (σ t x)
      simpa [Real.norm_eq_abs] using abs_entry_le_frobNorm (σ t x) i (h.choose ▸ i)
  · exact le_rfl

/-- Squared Frobenius norm is controlled by `max 1 d * sigmaBar ^ 2`. -/
lemma frobNorm_sq_le_mul_sigmaBar_sq
    (σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    frobNorm (σ t x) ^ 2 ≤ max (1 : ℝ) (d : ℝ) * sigmaBar σ t x ^ 2 := by
  unfold sigmaBar
  split_ifs with h
  · rcases h with ⟨hdr, hdiag⟩
    subst hdr
    rw [frobNorm_sq]
    set M : ℝ := ((Finset.univ.sup fun i : Fin d ↦ ‖σ t x i i‖₊ : ℝ≥0) : ℝ)
    have hM_nn : 0 ≤ M := NNReal.coe_nonneg _
    have hdiag_le : ∀ i : Fin d, |σ t x i i| ≤ M := fun i ↦ by
      have hi : ‖σ t x i i‖₊ ≤ Finset.univ.sup (fun k : Fin d ↦ ‖σ t x k k‖₊) :=
        Finset.le_sup (f := fun k : Fin d ↦ ‖σ t x k k‖₊) (Finset.mem_univ i)
      exact_mod_cast hi
    have hsum : ∑ i : Fin d, ∑ j : Fin d, (σ t x i j) ^ 2 ≤ (d : ℝ) * M ^ 2 := by
      calc ∑ i : Fin d, ∑ j : Fin d, (σ t x i j) ^ 2
          = ∑ i : Fin d, (σ t x i i) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_eq_single i ?_ (by simp)
            intro j _ hji; rw [hdiag i j hji.symm, zero_pow two_ne_zero]
        _ ≤ ∑ _i : Fin d, M ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hdiag_le i) 2
        _ = (d : ℝ) * M ^ 2 := by simp
    exact hsum.trans (mul_le_mul_of_nonneg_right (le_max_right 1 (d : ℝ)) (sq_nonneg M))
  · exact le_mul_of_one_le_left (sq_nonneg _) (le_max_left 1 (d : ℝ))

/-- Key quadratic-form bound for `sigmaBar`:
$\sum_{j=1}^r \langle v, \sigma_{\cdot,j}(t, x) \rangle^2 \le \overline{\sigma}(t, x)^2 |v|^2$. -/
theorem sum_inner_matrixCol_sq_le_sigmaBar_sq
    (σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (t : ℝ≥0) (x v : EuclideanSpace ℝ (Fin d)) :
    ∑ j : Fin r, ⟪v, matrixCol (σ t x) j⟫_ℝ ^ 2 ≤ sigmaBar σ t x ^ 2 * ‖v‖ ^ 2 := by
  by_cases h : IsDiagSquare (σ t x)
  · rcases h with ⟨hdr, hdiag⟩
    subst hdr
    rw [sigmaBar_of_isDiagSquare rfl hdiag]
    set M : ℝ := ((Finset.univ.sup fun i : Fin d ↦ ‖σ t x i i‖₊ : ℝ≥0) : ℝ)
    have hM_le : ∀ i : Fin d, |σ t x i i| ≤ M := fun i ↦ by
      have hi : ‖σ t x i i‖₊ ≤ Finset.univ.sup (fun k : Fin d ↦ ‖σ t x k k‖₊) :=
        Finset.le_sup (f := fun k : Fin d ↦ ‖σ t x k k‖₊) (Finset.mem_univ i)
      exact_mod_cast hi
    have hcol (j : Fin d) : ⟪v, matrixCol (σ t x) j⟫_ℝ = σ t x j j * v.ofLp j := by
      rw [PiLp.inner_apply]
      refine (Finset.sum_eq_single j ?_ (by simp)).trans ?_
      · intro i _ hij; simp [matrixCol, hdiag i j hij]
      · simp [matrixCol]
    rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [hcol j, mul_pow, Real.norm_eq_abs, sq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hM_le j) 2
  · rw [sigmaBar_of_not_isDiagSquare h]
    calc ∑ j : Fin r, ⟪v, matrixCol (σ t x) j⟫_ℝ ^ 2
        ≤ ∑ j : Fin r, ‖v‖ ^ 2 * ‖matrixCol (σ t x) j‖ ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          rw [← mul_pow]
          have habs : |⟪v, matrixCol (σ t x) j⟫_ℝ| ≤ ‖v‖ * ‖matrixCol (σ t x) j‖ :=
            abs_real_inner_le_norm v (matrixCol (σ t x) j)
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = ‖v‖ ^ 2 * ∑ j : Fin r, ‖matrixCol (σ t x) j‖ ^ 2 := (Finset.mul_sum ..).symm
      _ = frobNorm (σ t x) ^ 2 * ‖v‖ ^ 2 := by rw [sum_norm_sq_matrixCol, mul_comm]

/-- Spatial supremum $\|\overline{\sigma}(t, \cdot)\|_\infty$ at time `t`. -/
noncomputable def sigmaBarSup
    (σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ) (t : ℝ≥0) : ℝ :=
  ⨆ x : EuclideanSpace ℝ (Fin d), sigmaBar σ t x

/-- Definitional unfolding of `sigmaBarSup`. -/
lemma sigmaBarSup_def
    (σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ) (t : ℝ≥0) :
    sigmaBarSup σ t = ⨆ x : EuclideanSpace ℝ (Fin d), sigmaBar σ t x := by rfl

/-- Upper bound for `sigmaBarSup` from a uniform spatial bound. -/
lemma sigmaBarSup_le_of_forall
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ} {t : ℝ≥0} {M : ℝ}
    (h : ∀ x : EuclideanSpace ℝ (Fin d), sigmaBar σ t x ≤ M) :
    sigmaBarSup σ t ≤ M :=
  ciSup_le h

/-- Nonnegativity of `sigmaBarSup`. -/
lemma sigmaBarSup_nonneg
    (σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ) (t : ℝ≥0) :
    0 ≤ sigmaBarSup σ t :=
  Real.iSup_nonneg (sigmaBar_nonneg σ t)

/-- Pointwise bound `sigmaBar σ t x ≤ sigmaBarSup σ t` when bounded above. -/
lemma sigmaBar_le_sigmaBarSup
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ} {t : ℝ≥0}
    (hbdd : BddAbove (Set.range (sigmaBar σ t))) (x : EuclideanSpace ℝ (Fin d)) :
    sigmaBar σ t x ≤ sigmaBarSup σ t :=
  le_ciSup hbdd x

/-- Temporal supremum $\|k(\cdot, \alpha)\|_\infty = \sup_{t \in [0, T]} |k(t, \alpha)|$. -/
noncomputable def kSup (T : ℝ≥0)
    (k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ) (α : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup ((fun t ↦ |k t α|) '' Set.Icc 0 T)

/-- Nonnegativity of `kSup`. -/
lemma kSup_nonneg (T : ℝ≥0) (k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ)
    (α : EuclideanSpace ℝ (Fin d)) : 0 ≤ kSup T k α :=
  Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ abs_nonneg _

/-- Pointwise bound `|k t α| ≤ kSup T k α` when bounded above on `[0, T]`. -/
lemma abs_k_le_kSup {T : ℝ≥0} {k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    {α : EuclideanSpace ℝ (Fin d)} (hbdd : BddAbove ((fun t ↦ |k t α|) '' Set.Icc 0 T))
    {t : ℝ≥0} (ht : t ≤ T) : |k t α| ≤ kSup T k α :=
  le_csSup hbdd ⟨t, ⟨zero_le, ht⟩, rfl⟩

/-- The singular Dunkl repulsion drift
$f_k(t, x) = \sum_{\alpha \in R_+} \frac{k(t, \alpha)}{\langle \alpha, x \rangle} \alpha$. -/
noncomputable def fK (Rpos : Finset (EuclideanSpace ℝ (Fin d)))
    (k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ α ∈ Rpos, (k t α / ⟪α, x⟫_ℝ) • α

/-- Unfolding lemma for `fK`. -/
lemma fK_def (Rpos : Finset (EuclideanSpace ℝ (Fin d)))
    (k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    fK Rpos k t x = ∑ α ∈ Rpos, (k t α / ⟪α, x⟫_ℝ) • α := by rfl

/-- The radial pairing $\langle x, f_k(t, x) \rangle = \sum_{\alpha \in R_+} k(t, \alpha)$
on the open Weyl chamber $\mathbb{W}$. -/
lemma inner_self_fK {Rpos : Finset (EuclideanSpace ℝ (Fin d))}
    {k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ≥0} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ openWeylChamber Rpos) :
    ⟪x, fK Rpos k t x⟫_ℝ = ∑ α ∈ Rpos, k t α := by
  rw [fK_def, inner_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [real_inner_smul_right, real_inner_comm α x]
  exact div_mul_cancel₀ _ ((mem_openWeylChamber_iff.mp hx) α hα).ne'

/-- One-sided Lipschitz (dissipativity) property of $f_k$ on $\mathbb{W}$:
$\langle x - y, f_k(t, x) - f_k(t, y) \rangle \le 0$. -/
theorem inner_sub_fK_nonpos {Rpos : Finset (EuclideanSpace ℝ (Fin d))}
    {k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ≥0}
    (hk : ∀ α ∈ Rpos, 0 ≤ k t α)
    {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ openWeylChamber Rpos) (hy : y ∈ openWeylChamber Rpos) :
    ⟪x - y, fK Rpos k t x - fK Rpos k t y⟫_ℝ ≤ 0 := by
  rw [fK_def, fK_def, ← Finset.sum_sub_distrib, inner_sum]
  refine Finset.sum_nonpos fun α hα ↦ ?_
  rw [← sub_smul, real_inner_smul_right, real_inner_comm α (x - y), inner_sub_right]
  have hax := (mem_openWeylChamber_iff.mp hx) α hα
  have hay := (mem_openWeylChamber_iff.mp hy) α hα
  have heq : (k t α / ⟪α, x⟫_ℝ - k t α / ⟪α, y⟫_ℝ) * (⟪α, x⟫_ℝ - ⟪α, y⟫_ℝ) =
      -(k t α * (⟪α, x⟫_ℝ - ⟪α, y⟫_ℝ) ^ 2 / (⟪α, x⟫_ℝ * ⟪α, y⟫_ℝ)) := by
    field_simp [hax.ne', hay.ne']; ring
  rw [heq]
  exact neg_nonpos.mpr (div_nonneg (mul_nonneg (hk α hα) (sq_nonneg _)) (mul_pos hax hay).le)

/-- Assumption 1 (`Ass_1`) of Do, Ngo, and Taguchi (`arXiv:2410.10457`, Section 2.2),
together with the standing measurability and positivity conditions of Section 1. -/
structure Assump1 (Rpos : Finset (EuclideanSpace ℝ (Fin d))) (T : ℝ≥0)
    (b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  /-- Joint measurability of the drift coefficient `b`. -/
  b_meas : Measurable (Function.uncurry b)
  /-- Joint measurability of each entry of the diffusion matrix `σ`. -/
  sigma_meas : ∀ i j, Measurable (fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) ↦ σ p.1 p.2 i j)
  /-- Measurability of `t ↦ k(t, α)` for each positive root `α`. -/
  k_meas : ∀ α ∈ Rpos, Measurable (fun t ↦ k t α)
  /-- Positivity `k(t, α) > 0` for all `(t, α) ∈ [0, T] × R_+`. -/
  k_pos : ∀ t ≤ T, ∀ α ∈ Rpos, 0 < k t α
  /-- Assumption 1(i): uniform-in-time spatial Lipschitz continuity of `b`. -/
  b_lip : ∃ Lb ≥ 0, ∀ t ≤ T, ∀ x y, ‖b t x - b t y‖ ≤ Lb * ‖x - y‖
  /-- Assumption 1(i): boundedness of `b(·, 0)` on `[0, T]`. -/
  b_zero_bdd : ∃ M ≥ 0, ∀ t ≤ T, ‖b t 0‖ ≤ M
  /-- Assumption 1(ii): uniform-in-time spatial Lipschitz continuity of `σ` in Frobenius norm. -/
  sigma_lip : ∃ Lσ ≥ 0, ∀ t ≤ T, ∀ x y, frobNorm (σ t x - σ t y) ≤ Lσ * ‖x - y‖
  /-- Assumption 1(iii): $\|\overline{\sigma}(t, \cdot)\|_\infty^2 \le 2 k(t, \alpha)$. -/
  sigmaBar_sq_le : ∀ t ≤ T, ∀ α ∈ Rpos, ∀ x, sigmaBar σ t x ^ 2 ≤ 2 * k t α
  /-- Assumption 1(iii): $\|k(\cdot, \alpha)\|_\infty < \infty$ for all `α ∈ R_+`. -/
  k_bdd : ∀ α ∈ Rpos, ∃ M ≥ 0, ∀ t ≤ T, k t α ≤ M
  /-- Assumption 1(iv): integrable chamber-boundary drift control $K \in L^1([0, T])$. -/
  drift_chamber : ∃ K : ℝ≥0 → ℝ, (∀ t ≤ T, 0 ≤ K t) ∧ IntegrableOn K (Set.Iic T) nnvolume ∧
    ∀ t ≤ T, ∀ α ∈ Rpos, ∀ x ∈ openWeylChamber Rpos, ⟪α, -b t x⟫_ℝ / ⟪α, x⟫_ℝ ≤ K t
  /-- Assumption 1(v): weighted harmonicity identity on the open Weyl chamber $\mathbb{W}$. -/
  weighted_harmonic : ∀ t ≤ T, ∀ x ∈ openWeylChamber Rpos,
    ∑ α ∈ Rpos, k t α * ‖α‖ ^ 2 / ⟪α, x⟫_ℝ ^ 2 =
      ∑ α ∈ Rpos, ∑ β ∈ Rpos, k t β * ⟪α, β⟫_ℝ / (⟪α, x⟫_ℝ * ⟪β, x⟫_ℝ)

/-- Under Assumption 1, `|k(·, α)|` is bounded above on `[0, T]`. -/
lemma Assump1.bddAbove_abs_k {Rpos : Finset (EuclideanSpace ℝ (Fin d))} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : Assump1 Rpos T b σ k) {α : EuclideanSpace ℝ (Fin d)} (hα : α ∈ Rpos) :
    BddAbove ((fun t ↦ |k t α|) '' Set.Icc 0 T) := by
  rcases hA.k_bdd α hα with ⟨M, _, hM⟩
  refine ⟨M, ?_⟩
  rintro _ ⟨t, ⟨_, ht⟩, rfl⟩
  dsimp only
  rw [abs_of_pos (hA.k_pos t ht α hα)]
  exact hM t ht

/-- Under Assumption 1, `k(t, α) ≤ kSup T k α` for `t ≤ T` and `α ∈ R_+`. -/
lemma Assump1.k_le_kSup {Rpos : Finset (EuclideanSpace ℝ (Fin d))} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : Assump1 Rpos T b σ k) {t : ℝ≥0} (ht : t ≤ T)
    {α : EuclideanSpace ℝ (Fin d)} (hα : α ∈ Rpos) :
    k t α ≤ kSup T k α := by
  have h1 := abs_k_le_kSup (hA.bddAbove_abs_k hα) ht
  rwa [abs_of_pos (hA.k_pos t ht α hα)] at h1

/-- Under Assumption 1, `sigmaBar σ t` is bounded above in `x` whenever `R_+` is nonempty. -/
lemma Assump1.bddAbove_sigmaBar {Rpos : Finset (EuclideanSpace ℝ (Fin d))} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : Assump1 Rpos T b σ k) (hne : Rpos.Nonempty) {t : ℝ≥0} (ht : t ≤ T) :
    BddAbove (Set.range (sigmaBar σ t)) := by
  rcases hne with ⟨α, hα⟩
  refine ⟨Real.sqrt (2 * k t α), ?_⟩
  rintro _ ⟨x, rfl⟩
  exact Real.le_sqrt_of_sq_le (hA.sigmaBar_sq_le t ht α hα x)

/-- Under Assumption 1 with nonempty `R_+`, `sigmaBarSup σ t ^ 2 ≤ 2 * k t α`. -/
lemma Assump1.sigmaBarSup_sq_le {Rpos : Finset (EuclideanSpace ℝ (Fin d))} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : Assump1 Rpos T b σ k) {t : ℝ≥0} (ht : t ≤ T)
    {α : EuclideanSpace ℝ (Fin d)} (hα : α ∈ Rpos) :
    sigmaBarSup σ t ^ 2 ≤ 2 * k t α := by
  have hle : sigmaBarSup σ t ≤ Real.sqrt (2 * k t α) :=
    ciSup_le fun x ↦ Real.le_sqrt_of_sq_le (hA.sigmaBar_sq_le t ht α hα x)
  calc sigmaBarSup σ t ^ 2
      ≤ Real.sqrt (2 * k t α) ^ 2 := pow_le_pow_left₀ (sigmaBarSup_nonneg σ t) hle 2
    _ = 2 * k t α := Real.sq_sqrt (by linarith [hA.k_pos t ht α hα])

/-- Under Assumption 1 with nonempty `R_+`, the Frobenius norm of `σ` is uniformly bounded on
`[0, T] × ℝ^d`. -/
lemma Assump1.frobNorm_sigma_bdd {Rpos : Finset (EuclideanSpace ℝ (Fin d))} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : Assump1 Rpos T b σ k) (hne : Rpos.Nonempty) :
    ∃ Mσ ≥ 0, ∀ t ≤ T, ∀ x, frobNorm (σ t x) ≤ Mσ := by
  rcases hne with ⟨α, hα⟩
  rcases hA.k_bdd α hα with ⟨Mk, hMk_nn, hMk⟩
  refine ⟨Real.sqrt (max (1 : ℝ) (d : ℝ) * (2 * Mk)), Real.sqrt_nonneg _, fun t ht x ↦ ?_⟩
  refine Real.le_sqrt_of_sq_le ?_
  calc frobNorm (σ t x) ^ 2
      ≤ max (1 : ℝ) (d : ℝ) * sigmaBar σ t x ^ 2 := frobNorm_sq_le_mul_sigmaBar_sq σ t x
    _ ≤ max (1 : ℝ) (d : ℝ) * (2 * k t α) :=
        mul_le_mul_of_nonneg_left (hA.sigmaBar_sq_le t ht α hα x) (by positivity)
    _ ≤ max (1 : ℝ) (d : ℝ) * (2 * Mk) :=
        mul_le_mul_of_nonneg_left (by linarith [hMk t ht]) (by positivity)

/-- Under Assumption 1, `b` has linear growth uniformly on `[0, T]`. -/
lemma Assump1.b_linear_growth {Rpos : Finset (EuclideanSpace ℝ (Fin d))} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : Assump1 Rpos T b σ k) :
    ∃ C ≥ 0, ∀ t ≤ T, ∀ x, ‖b t x‖ ≤ C * (1 + ‖x‖) := by
  rcases hA.b_lip with ⟨Lb, hLb_nn, hLb⟩
  rcases hA.b_zero_bdd with ⟨Mb0, hMb0_nn, hMb0⟩
  refine ⟨max Mb0 Lb, le_max_of_le_left hMb0_nn, fun t ht x ↦ ?_⟩
  have htri : ‖b t x‖ ≤ ‖b t 0‖ + ‖b t x - b t 0‖ := by
    simpa [add_sub_cancel] using norm_add_le (b t 0) (b t x - b t 0)
  have hlip : ‖b t x - b t 0‖ ≤ Lb * ‖x‖ := by simpa using hLb t ht x 0
  have h1 : ‖b t 0‖ ≤ max Mb0 Lb := (hMb0 t ht).trans (le_max_left _ _)
  have h2 : Lb * ‖x‖ ≤ max Mb0 Lb * ‖x‖ :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg x)
  linarith

/-- Definition of a strong $\mathbb{W}$-valued solution of the radial Dunkl SDE Eq. (1)
on `[0, T]` with deterministic initial condition `ξ ∈ openWeylChamber Rpos`. -/
def IsRadialDunklSolution {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {P : Measure Ω}
    {B : Fin r → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (Rpos : Finset (EuclideanSpace ℝ (Fin d))) (T : ℝ≥0)
    (b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ᵐ ω ∂P, ∀ t ≤ T, X t ω ∈ openWeylChamber Rpos) ∧
    IsMultiBrownianSDESolution hB T (fun t x ↦ b t x + fK Rpos k t x) (clipTime T σ)
      (fun _ ↦ ξ) X

/-- Unfolding characterization of `IsRadialDunklSolution`. -/
lemma isRadialDunklSolution_iff {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {P : Measure Ω}
    {B : Fin r → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (Rpos : Finset (EuclideanSpace ℝ (Fin d))) (T : ℝ≥0)
    (b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) :
    IsRadialDunklSolution hB Rpos T b σ k ξ X ↔
      (∀ᵐ ω ∂P, ∀ t ≤ T, X t ω ∈ openWeylChamber Rpos) ∧
        IsMultiBrownianSDESolution hB T (fun t x ↦ b t x + fK Rpos k t x) (clipTime T σ)
          (fun _ ↦ ξ) X := by rfl

/-- Truncated reciprocal $g_\varepsilon(x) = (\varepsilon \vee x)^{-1}$ (Section 2.3). -/
noncomputable def gEps (ε x : ℝ) : ℝ :=
  (max ε x)⁻¹

/-- Unfolding lemma for `gEps`. -/
lemma gEps_def (ε x : ℝ) : gEps ε x = (max ε x)⁻¹ := by rfl

/-- Positivity of `gEps ε x` for `ε > 0`. -/
lemma gEps_pos {ε : ℝ} (hε : 0 < ε) (x : ℝ) : 0 < gEps ε x :=
  inv_pos.mpr (lt_of_lt_of_le hε (le_max_left ε x))

/-- Upper bound `gEps ε x ≤ ε⁻¹` for `ε > 0`. -/
lemma gEps_le_inv {ε : ℝ} (hε : 0 < ε) (x : ℝ) : gEps ε x ≤ ε⁻¹ :=
  inv_anti₀ hε (le_max_left ε x)

/-- Exact identity `gEps ε x = x⁻¹` whenever `ε ≤ x`. -/
lemma gEps_eq_inv_of_le {ε x : ℝ} (h : ε ≤ x) : gEps ε x = x⁻¹ := by
  simp [gEps, max_eq_right h]

/-- Lipschitz bound Eq. (8):
$|g_\varepsilon(x) - g_\varepsilon(y)| \le \varepsilon^{-2} |x - y|$. -/
theorem abs_gEps_sub_le {ε : ℝ} (hε : 0 < ε) (x y : ℝ) :
    |gEps ε x - gEps ε y| ≤ ε ^ (-2 : ℤ) * |x - y| := by
  have hx : 0 < max ε x := lt_of_lt_of_le hε (le_max_left ε x)
  have hy : 0 < max ε y := lt_of_lt_of_le hε (le_max_left ε y)
  have hdiff : gEps ε x - gEps ε y = (max ε y - max ε x) / (max ε x * max ε y) := by
    rw [gEps_def, gEps_def]; field_simp [hx.ne', hy.ne']
  rw [hdiff, abs_div, abs_of_pos (mul_pos hx hy), zpow_neg, zpow_two, ← div_eq_inv_mul]
  have hnum : |max ε y - max ε x| ≤ |x - y| := by
    rw [abs_sub_comm (max ε y), max_comm ε x, max_comm ε y]
    exact abs_max_sub_max_le_abs x y ε
  have hden : ε * ε ≤ max ε x * max ε y :=
    mul_le_mul (le_max_left ε x) (le_max_left ε y) hε.le hx.le
  calc |max ε y - max ε x| / (max ε x * max ε y)
      ≤ |x - y| / (max ε x * max ε y) := div_le_div_of_nonneg_right hnum (mul_pos hx hy).le
    _ ≤ |x - y| / (ε * ε) :=
        div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hε hε) hden

/-- Monotonicity Eq. (9): $(x - y)(g_\varepsilon(x) - g_\varepsilon(y)) \le 0$. -/
theorem mul_sub_gEps_nonpos {ε : ℝ} (hε : 0 < ε) (x y : ℝ) :
    (x - y) * (gEps ε x - gEps ε y) ≤ 0 := by
  rcases le_total x y with hxy | hyx
  · have hg : gEps ε y ≤ gEps ε x :=
      inv_anti₀ (lt_of_lt_of_le hε (le_max_left ε x)) (max_le_max_left ε hxy)
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hxy) (sub_nonneg.mpr hg)
  · have hg : gEps ε x ≤ gEps ε y :=
      inv_anti₀ (lt_of_lt_of_le hε (le_max_left ε y)) (max_le_max_left ε hyx)
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hyx) (sub_nonpos.mpr hg)

/-- Truncation error bound Eq. (10): $0 \le x^{-1} - g_\varepsilon(x) \le \varepsilon x^{-2}$
for $x > 0$. -/
theorem inv_sub_gEps_bounds {ε x : ℝ} (hε : 0 < ε) (hx : 0 < x) :
    0 ≤ x⁻¹ - gEps ε x ∧ x⁻¹ - gEps ε x ≤ ε * x⁻¹ ^ 2 := by
  constructor
  · exact sub_nonneg.mpr (inv_anti₀ hx (le_max_right ε x))
  · rcases le_total ε x with hle | hlt
    · rw [gEps_eq_inv_of_le hle, sub_self]; positivity
    · have hmax : max ε x = ε := max_eq_left hlt
      rw [gEps_def, hmax]
      have h1 : x⁻¹ - ε⁻¹ ≤ x⁻¹ := by linarith [inv_pos.mpr hε]
      have h2 : x⁻¹ ≤ ε * x⁻¹ ^ 2 := by
        rw [sq, ← mul_assoc]
        exact le_mul_of_one_le_left (inv_nonneg.mpr hx.le)
          ((le_mul_inv_iff₀ hx).mpr (by simpa using hlt))
      exact h1.trans h2

/-- Product bound $x \cdot g_\varepsilon(x) \le 1$ for all $x \in \mathbb{R}$ and
$\varepsilon > 0$. -/
lemma mul_gEps_le_one {ε : ℝ} (hε : 0 < ε) (x : ℝ) : x * gEps ε x ≤ 1 := by
  rw [gEps_def]
  have hm : 0 < max ε x := lt_of_lt_of_le hε (le_max_left ε x)
  rw [← div_eq_mul_inv, div_le_one hm]
  exact le_max_right ε x

/-- The $\varepsilon$-truncated repulsion drift
$f_{k,\varepsilon}(t, x) = \sum_{\alpha \in R_+}
  k(t, \alpha) g_\varepsilon(\langle \alpha, x \rangle) \alpha$. -/
noncomputable def fKEps (Rpos : Finset (EuclideanSpace ℝ (Fin d)))
    (k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ)
    (ε : ℝ) (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ α ∈ Rpos, (k t α * gEps ε ⟪α, x⟫_ℝ) • α

/-- Unfolding lemma for `fKEps`. -/
lemma fKEps_def (Rpos : Finset (EuclideanSpace ℝ (Fin d)))
    (k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ)
    (ε : ℝ) (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    fKEps Rpos k ε t x = ∑ α ∈ Rpos, (k t α * gEps ε ⟪α, x⟫_ℝ) • α := by rfl

/-- Exact agreement $f_{k,\varepsilon}(t, x) = f_k(t, x)$ whenever
$\langle \alpha, x \rangle \ge \varepsilon$ for all $\alpha \in R_+$. -/
lemma fKEps_eq_fK_of_le {Rpos : Finset (EuclideanSpace ℝ (Fin d))}
    {k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ} {ε : ℝ} {t : ℝ≥0}
    {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ α ∈ Rpos, ε ≤ ⟪α, x⟫_ℝ) :
    fKEps Rpos k ε t x = fK Rpos k t x := by
  rw [fKEps_def, fK_def]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [gEps_eq_inv_of_le (hx α hα), div_eq_mul_inv]

/-- Joint measurability of `fKEps` under measurability of `k`. -/
lemma measurable_fKEps {Rpos : Finset (EuclideanSpace ℝ (Fin d))}
    {k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hk : ∀ α ∈ Rpos, Measurable (fun t ↦ k t α)) (ε : ℝ) :
    Measurable (Function.uncurry (fKEps Rpos k ε)) := by
  change Measurable (fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) ↦
    ∑ α ∈ Rpos, (k p.1 α * gEps ε ⟪α, p.2⟫_ℝ) • α)
  refine Finset.measurable_sum Rpos fun α hα ↦ ?_
  have h1 : Measurable (fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) ↦ k p.1 α) :=
    (hk α hα).comp measurable_fst
  have h2 : Measurable (fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) ↦ gEps ε ⟪α, p.2⟫_ℝ) :=
    ((continuous_const.max (continuous_const.inner continuous_id)).measurable.inv).comp
      measurable_snd
  exact (h1.mul h2).smul measurable_const

/-- The Lipschitz constant $L_k = \sum_{\alpha \in R_+} \|k(\cdot, \alpha)\|_\infty |\alpha|^2$
from Eq. (11). -/
noncomputable def LK (Rpos : Finset (EuclideanSpace ℝ (Fin d))) (T : ℝ≥0)
    (k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∑ α ∈ Rpos, kSup T k α * ‖α‖ ^ 2

/-- Nonnegativity of `LK`. -/
lemma LK_nonneg (Rpos : Finset (EuclideanSpace ℝ (Fin d))) (T : ℝ≥0)
    (k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ) : 0 ≤ LK Rpos T k :=
  Finset.sum_nonneg fun α _ ↦ mul_nonneg (kSup_nonneg T k α) (sq_nonneg _)

/-- Positivity of `LK` when `R_+` contains at least one nonzero root and Assumption 1 holds. -/
lemma Assump1.LK_pos {Rpos : Finset (EuclideanSpace ℝ (Fin d))} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : Assump1 Rpos T b σ k) (hα : ∃ α ∈ Rpos, α ≠ 0) :
    0 < LK Rpos T k := by
  rcases hα with ⟨α, hα_mem, hα_ne⟩
  have hterm : 0 < kSup T k α * ‖α‖ ^ 2 := by
    have hk0 : 0 < kSup T k α :=
      lt_of_lt_of_le (hA.k_pos 0 zero_le α hα_mem) (hA.k_le_kSup zero_le hα_mem)
    exact mul_pos hk0 (sq_pos_of_pos (norm_pos_iff.mpr hα_ne))
  exact lt_of_lt_of_le hterm (Finset.single_le_sum (fun β _ ↦
    mul_nonneg (kSup_nonneg T k β) (sq_nonneg _)) hα_mem)

/-- Global spatial Lipschitz bound Eq. (12):
$|f_{k,\varepsilon}(t, x) - f_{k,\varepsilon}(t, y)| \le L_k \varepsilon^{-2} |x - y|$. -/
theorem norm_fKEps_sub_le {Rpos : Finset (EuclideanSpace ℝ (Fin d))} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : Assump1 Rpos T b σ k) {ε : ℝ} (hε : 0 < ε)
    {t : ℝ≥0} (ht : t ≤ T) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖fKEps Rpos k ε t x - fKEps Rpos k ε t y‖ ≤ LK Rpos T k * ε ^ (-2 : ℤ) * ‖x - y‖ := by
  rw [fKEps_def, fKEps_def, ← Finset.sum_sub_distrib]
  calc ‖∑ α ∈ Rpos, ((k t α * gEps ε ⟪α, x⟫_ℝ) • α - (k t α * gEps ε ⟪α, y⟫_ℝ) • α)‖
      ≤ ∑ α ∈ Rpos, ‖(k t α * gEps ε ⟪α, x⟫_ℝ) • α - (k t α * gEps ε ⟪α, y⟫_ℝ) • α‖ :=
        norm_sum_le _ _
    _ ≤ ∑ α ∈ Rpos, (kSup T k α * ‖α‖ ^ 2) * (ε ^ (-2 : ℤ) * ‖x - y‖) := by
        refine Finset.sum_le_sum fun α hα ↦ ?_
        rw [← sub_smul, norm_smul, Real.norm_eq_abs, ← mul_sub, abs_mul,
          abs_of_pos (hA.k_pos t ht α hα)]
        have hg := abs_gEps_sub_le hε ⟪α, x⟫_ℝ ⟪α, y⟫_ℝ
        have hin : |⟪α, x⟫_ℝ - ⟪α, y⟫_ℝ| ≤ ‖α‖ * ‖x - y‖ := by
          rw [← inner_sub_right]; exact abs_real_inner_le_norm α (x - y)
        have hstep : |gEps ε ⟪α, x⟫_ℝ - gEps ε ⟪α, y⟫_ℝ| ≤ ε ^ (-2 : ℤ) * (‖α‖ * ‖x - y‖) :=
          hg.trans (mul_le_mul_of_nonneg_left hin (by positivity))
        calc k t α * |gEps ε ⟪α, x⟫_ℝ - gEps ε ⟪α, y⟫_ℝ| * ‖α‖
            ≤ kSup T k α * (ε ^ (-2 : ℤ) * (‖α‖ * ‖x - y‖)) * ‖α‖ := by
              refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg α)
              exact mul_le_mul (hA.k_le_kSup ht hα) hstep (abs_nonneg _) (kSup_nonneg T k α)
          _ = (kSup T k α * ‖α‖ ^ 2) * (ε ^ (-2 : ℤ) * ‖x - y‖) := by ring
    _ = LK Rpos T k * ε ^ (-2 : ℤ) * ‖x - y‖ := by
        rw [← Finset.sum_mul, LK, mul_assoc]

/-- Radial pairing upper bound Eq. (13):
$\langle x, f_{k,\varepsilon}(t, x) \rangle \le
  \sum_{\alpha \in R_+} \|k(\cdot, \alpha)\|_\infty$. -/
theorem inner_self_fKEps_le {Rpos : Finset (EuclideanSpace ℝ (Fin d))} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : Assump1 Rpos T b σ k) {ε : ℝ} (hε : 0 < ε)
    {t : ℝ≥0} (ht : t ≤ T) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪x, fKEps Rpos k ε t x⟫_ℝ ≤ ∑ α ∈ Rpos, kSup T k α := by
  rw [fKEps_def, inner_sum]
  refine Finset.sum_le_sum fun α hα ↦ ?_
  rw [real_inner_smul_right, real_inner_comm α x]
  calc k t α * gEps ε ⟪α, x⟫_ℝ * ⟪α, x⟫_ℝ
      = k t α * (⟪α, x⟫_ℝ * gEps ε ⟪α, x⟫_ℝ) := by ring
    _ ≤ k t α * 1 := mul_le_mul_of_nonneg_left (mul_gEps_le_one hε _) (hA.k_pos t ht α hα).le
    _ = k t α := mul_one _
    _ ≤ kSup T k α := hA.k_le_kSup ht hα

/-- Global one-sided Lipschitz (dissipativity) property Eq. (14) of $f_{k,\varepsilon}$:
$\langle x - y, f_{k,\varepsilon}(t, x) - f_{k,\varepsilon}(t, y) \rangle \le 0$. -/
theorem inner_sub_fKEps_nonpos {Rpos : Finset (EuclideanSpace ℝ (Fin d))} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : Assump1 Rpos T b σ k) {ε : ℝ} (hε : 0 < ε)
    {t : ℝ≥0} (ht : t ≤ T) (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪x - y, fKEps Rpos k ε t x - fKEps Rpos k ε t y⟫_ℝ ≤ 0 := by
  rw [fKEps_def, fKEps_def, ← Finset.sum_sub_distrib, inner_sum]
  refine Finset.sum_nonpos fun α hα ↦ ?_
  rw [← sub_smul, real_inner_smul_right, real_inner_comm α (x - y), inner_sub_right, ← mul_sub]
  have hterm : k t α * (gEps ε ⟪α, x⟫_ℝ - gEps ε ⟪α, y⟫_ℝ) * (⟪α, x⟫_ℝ - ⟪α, y⟫_ℝ) =
      k t α * ((⟪α, x⟫_ℝ - ⟪α, y⟫_ℝ) * (gEps ε ⟪α, x⟫_ℝ - gEps ε ⟪α, y⟫_ℝ)) := by ring
  rw [hterm]
  exact mul_nonpos_of_nonneg_of_nonpos (hA.k_pos t ht α hα).le (mul_sub_gEps_nonpos hε _ _)

/-- Approximation error bound Eq. (15) on $\mathbb{W}$:
$|f_k(t, x) - f_{k,\varepsilon}(t, x)| \le \varepsilon \sum_{\alpha \in R_+}
\frac{\|k(\cdot, \alpha)\|_\infty |\alpha|}{\langle \alpha, x \rangle^2}$. -/
theorem norm_fK_sub_fKEps_le {Rpos : Finset (EuclideanSpace ℝ (Fin d))} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : Assump1 Rpos T b σ k) {ε : ℝ} (hε : 0 < ε)
    {t : ℝ≥0} (ht : t ≤ T) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ openWeylChamber Rpos) :
    ‖fK Rpos k t x - fKEps Rpos k ε t x‖ ≤
      ε * ∑ α ∈ Rpos, kSup T k α * ‖α‖ / ⟪α, x⟫_ℝ ^ 2 := by
  rw [fK_def, fKEps_def, ← Finset.sum_sub_distrib, Finset.mul_sum]
  calc ‖∑ α ∈ Rpos, ((k t α / ⟪α, x⟫_ℝ) • α - (k t α * gEps ε ⟪α, x⟫_ℝ) • α)‖
      ≤ ∑ α ∈ Rpos, ‖(k t α / ⟪α, x⟫_ℝ) • α - (k t α * gEps ε ⟪α, x⟫_ℝ) • α‖ :=
        norm_sum_le _ _
    _ ≤ ∑ α ∈ Rpos, ε * (kSup T k α * ‖α‖ / ⟪α, x⟫_ℝ ^ 2) := by
        refine Finset.sum_le_sum fun α hα ↦ ?_
        rw [← sub_smul, norm_smul, Real.norm_eq_abs, div_eq_mul_inv, ← mul_sub, abs_mul,
          abs_of_pos (hA.k_pos t ht α hα)]
        have hb := inv_sub_gEps_bounds hε ((mem_openWeylChamber_iff.mp hx) α hα)
        rw [abs_of_nonneg hb.1]
        calc k t α * ((⟪α, x⟫_ℝ)⁻¹ - gEps ε ⟪α, x⟫_ℝ) * ‖α‖
            ≤ kSup T k α * (ε * (⟪α, x⟫_ℝ)⁻¹ ^ 2) * ‖α‖ := by
              refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg α)
              exact mul_le_mul (hA.k_le_kSup ht hα) hb.2 hb.1 (kSup_nonneg T k α)
          _ = ε * (kSup T k α * ‖α‖ / ⟪α, x⟫_ℝ ^ 2) := by
              rw [inv_pow, div_eq_mul_inv]; ring

/-- Uniform norm bound on $f_{k,\varepsilon}$:
$|f_{k,\varepsilon}(t, x)| \le \varepsilon^{-1}
  \sum_{\alpha \in R_+} \|k(\cdot, \alpha)\|_\infty |\alpha|$. -/
lemma norm_fKEps_le {Rpos : Finset (EuclideanSpace ℝ (Fin d))} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : Assump1 Rpos T b σ k) {ε : ℝ} (hε : 0 < ε)
    {t : ℝ≥0} (ht : t ≤ T) (x : EuclideanSpace ℝ (Fin d)) :
    ‖fKEps Rpos k ε t x‖ ≤ ε⁻¹ * ∑ α ∈ Rpos, kSup T k α * ‖α‖ := by
  rw [fKEps_def, Finset.mul_sum]
  calc ‖∑ α ∈ Rpos, (k t α * gEps ε ⟪α, x⟫_ℝ) • α‖
      ≤ ∑ α ∈ Rpos, ‖(k t α * gEps ε ⟪α, x⟫_ℝ) • α‖ := norm_sum_le _ _
    _ ≤ ∑ α ∈ Rpos, ε⁻¹ * (kSup T k α * ‖α‖) := by
        refine Finset.sum_le_sum fun α hα ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos (hA.k_pos t ht α hα) (gEps_pos hε _))]
        have h1 : k t α * gEps ε ⟪α, x⟫_ℝ ≤ kSup T k α * ε⁻¹ :=
          mul_le_mul (hA.k_le_kSup ht hα) (gEps_le_inv hε _) (gEps_pos hε _).le (kSup_nonneg T k α)
        calc k t α * gEps ε ⟪α, x⟫_ℝ * ‖α‖
            ≤ (kSup T k α * ε⁻¹) * ‖α‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg α)
          _ = ε⁻¹ * (kSup T k α * ‖α‖) := by ring

/-- The critical negative-moment exponent
$p_* = \inf_{t \in [0, T], \alpha \in R_+}
  \frac{2 k(t, \alpha)}{\|\overline{\sigma}(t, \cdot)\|_\infty^2} - 1$
in $[0, \infty]$ (Section 2.4). -/
noncomputable def pStar (Rpos : Finset (EuclideanSpace ℝ (Fin d))) (T : ℝ≥0)
    (σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ :=
  ⨅ (t : {t : ℝ≥0 // t ≤ T}) (α : {α : EuclideanSpace ℝ (Fin d) // α ∈ Rpos}),
    ENNReal.ofReal (2 * k t.1 α.1) / ENNReal.ofReal (sigmaBarSup σ t.1 ^ 2) - 1

/-- Definitional unfolding of `pStar`. -/
lemma pStar_def (Rpos : Finset (EuclideanSpace ℝ (Fin d))) (T : ℝ≥0)
    (σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ) :
    pStar Rpos T σ k =
      ⨅ (t : {t : ℝ≥0 // t ≤ T}) (α : {α : EuclideanSpace ℝ (Fin d) // α ∈ Rpos}),
        ENNReal.ofReal (2 * k t.1 α.1) / ENNReal.ofReal (sigmaBarSup σ t.1 ^ 2) - 1 := by rfl

/-- Lower bound criterion for `pStar`. -/
lemma le_pStar_of_forall {Rpos : Finset (EuclideanSpace ℝ (Fin d))} {T : ℝ≥0}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ} {c : ℝ≥0∞}
    (h : ∀ t ≤ T, ∀ α ∈ Rpos,
      c ≤ ENNReal.ofReal (2 * k t α) / ENNReal.ofReal (sigmaBarSup σ t ^ 2) - 1) :
    c ≤ pStar Rpos T σ k := by
  rw [pStar_def]
  exact le_iInf fun t ↦ le_iInf fun α ↦ h t.1 t.2 α.1 α.2

/-- Key inequality characterizing `pStar`: if `ENNReal.ofReal q ≤ pStar Rpos T σ k` with `0 ≤ q`,
then `(q + 1) * sigmaBar σ t x ^ 2 ≤ 2 * k t α` for all `t ≤ T`, `α ∈ R_+`, and `x`. -/
theorem mul_sigmaBar_sq_le_of_le_pStar {Rpos : Finset (EuclideanSpace ℝ (Fin d))} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : Assump1 Rpos T b σ k) {q : ℝ} (hq : 0 ≤ q)
    (hqp : ENNReal.ofReal q ≤ pStar Rpos T σ k)
    {t : ℝ≥0} (ht : t ≤ T) {α : EuclideanSpace ℝ (Fin d)} (hα : α ∈ Rpos)
    (x : EuclideanSpace ℝ (Fin d)) :
    (q + 1) * sigmaBar σ t x ^ 2 ≤ 2 * k t α := by
  have hle_i : ENNReal.ofReal q ≤
      ENNReal.ofReal (2 * k t α) / ENNReal.ofReal (sigmaBarSup σ t ^ 2) - 1 := by
    refine hqp.trans ?_
    unfold pStar
    exact (iInf_le _ (⟨t, ht⟩ : {t : ℝ≥0 // t ≤ T})).trans
      (iInf_le _ (⟨α, hα⟩ : {α : EuclideanSpace ℝ (Fin d) // α ∈ Rpos}))
  have hle_sup : sigmaBar σ t x ≤ sigmaBarSup σ t :=
    sigmaBar_le_sigmaBarSup (hA.bddAbove_sigmaBar ⟨α, hα⟩ ht) x
  by_cases hs0 : sigmaBarSup σ t = 0
  · have hbar0 : sigmaBar σ t x = 0 :=
      le_antisymm (hle_sup.trans hs0.le) (sigmaBar_nonneg σ t x)
    rw [hbar0]; linarith [hA.k_pos t ht α hα]
  · have hs_pos : 0 < sigmaBarSup σ t ^ 2 :=
      sq_pos_of_pos (lt_of_le_of_ne (sigmaBarSup_nonneg σ t) (Ne.symm hs0))
    have h1 : ENNReal.ofReal (q + 1) ≤
        ENNReal.ofReal (2 * k t α) / ENNReal.ofReal (sigmaBarSup σ t ^ 2) := by
      rw [ENNReal.ofReal_add hq zero_le_one, ENNReal.ofReal_one]
      exact add_le_of_le_tsub_right_of_le (by
        have hsup_le := hA.sigmaBarSup_sq_le ht hα
        rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hs_pos).ne')
          (Or.inl ENNReal.ofReal_ne_top), one_mul]
        exact ENNReal.ofReal_le_ofReal hsup_le) hle_i
    have h2 : ENNReal.ofReal ((q + 1) * sigmaBarSup σ t ^ 2) ≤ ENNReal.ofReal (2 * k t α) := by
      rw [ENNReal.ofReal_mul (by linarith)]
      exact (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hs_pos).ne')
        (Or.inl ENNReal.ofReal_ne_top)).mp h1
    have h3 : (q + 1) * sigmaBarSup σ t ^ 2 ≤ 2 * k t α :=
      (ENNReal.ofReal_le_ofReal_iff (by linarith [hA.k_pos t ht α hα])).mp h2
    have hsq : sigmaBar σ t x ^ 2 ≤ sigmaBarSup σ t ^ 2 :=
      pow_le_pow_left₀ (sigmaBar_nonneg σ t x) hle_sup 2
    exact (mul_le_mul_of_nonneg_left hsq (by linarith)).trans h3

/-- If `ENNReal.ofReal p < pStar Rpos T σ k`, then there exists a finite real `q > p` with
`ENNReal.ofReal q ≤ pStar Rpos T σ k`. -/
lemma exists_real_gt_le_pStar {Rpos : Finset (EuclideanSpace ℝ (Fin d))} {T : ℝ≥0}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ} (hlt : ENNReal.ofReal p < pStar Rpos T σ k) :
    ∃ q : ℝ, p < q ∧ ENNReal.ofReal q ≤ pStar Rpos T σ k := by
  cases hps : pStar Rpos T σ k with
  | top => exact ⟨p + 1, by linarith, le_top⟩
  | coe c =>
    refine ⟨(c : ℝ), ?_, by simp⟩
    rw [hps] at hlt
    have hc_pos : (0 : ℝ≥0∞) < (c : ℝ≥0∞) := lt_of_le_of_lt zero_le hlt
    have hc_rpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (ENNReal.coe_pos.mp hc_pos)
    have hcoe : ENNReal.ofReal p < ENNReal.ofReal (c : ℝ) := by simpa using hlt
    exact (ENNReal.ofReal_lt_ofReal_iff hc_rpos).mp hcoe

/-- The $1/2$-Hölder continuity in time hypothesis Eq. (37) for Section 4. -/
structure HolderHalf (Rpos : Finset (EuclideanSpace ℝ (Fin d))) (T : ℝ≥0)
    (b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  /-- Uniform $1/2$-Hölder continuity in time for `b` on $\mathbb{W}$. -/
  b_holder : ∃ Cb ≥ 0, ∀ s ≤ T, ∀ t ≤ T, ∀ x ∈ openWeylChamber Rpos,
    ‖b t x - b s x‖ ≤ Cb * Real.sqrt |(t : ℝ) - (s : ℝ)|
  /-- Uniform $1/2$-Hölder continuity in time for `σ` in Frobenius norm on $\mathbb{W}$. -/
  sigma_holder : ∃ Cσ ≥ 0, ∀ s ≤ T, ∀ t ≤ T, ∀ x ∈ openWeylChamber Rpos,
    frobNorm (σ t x - σ s x) ≤ Cσ * Real.sqrt |(t : ℝ) - (s : ℝ)|
  /-- Uniform $1/2$-Hölder continuity in time for `k(·, α)`. -/
  k_holder : ∃ Ck ≥ 0, ∀ s ≤ T, ∀ t ≤ T, ∀ α ∈ Rpos,
    |k t α - k s α| ≤ Ck * Real.sqrt |(t : ℝ) - (s : ℝ)|

end

end Papers.arxiv_2410_10457
