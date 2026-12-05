module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toghrul Karimov, "Verification of Linear
   Dynamical Systems via O-Minimality of the Real Numbers", arXiv:2410.13053,
   https://arxiv.org/abs/2410.13053. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_13053.SafetyMargins

import Mathlib.Data.Rat.Cast.Order

/-!
# Theorem 1: Robust Safety Problem and Safety Margins `μ₁`, `μ₂`

This module completes Section 1 and Section 4 of Karimov (`arXiv:2410.13053`), formalizing
**Theorem 1** (`thm:main`, `main.tex:228–238`):

Given a real algebraic matrix `M ∈ (ℝ ∩ ℚ̄)^{d × d}` (represented by `φM`), a nonempty bounded
semialgebraic initial set `S ⊆ ℝ^d` (represented by `φS`), and a semialgebraic target set
`T ⊆ ℝ^d` (represented by `φT`):

1. **Asymptotic safety margin `μ₂`** (`computeMu2`, `thm_main_mu2`): decides whether `μ₂ = ∞`
   and, when finite, effectively computes a `langOR` formula representing `μ₂ ∈ ℝ ∩ ℚ̄`.
2. **Effective avoidance threshold** (`computeAvoidThreshold`, `thm_main_avoid`): for every
   rational `ε ∈ (0, μ₂) ∩ ℚ`, effectively computes `N : ℕ` such that
   `Disjoint (matImage (M ^ n) (Metric.thickening ε S)) T` for all `n ≥ N`.
3. **Algebraicity of `μ₁`** (`thm_main_mu1_algebraic`): assuming `T.Nonempty` (necessary by
   `thm_main_mu1_infinite_of_empty_target`), `μ₁` is finite and algebraic
   (`IsAlgebraic ℚ μ₁.toReal`).
4. **Deciding `μ₁ = 0`** (`decideMu1EqZero`, `decideMu1EqZero_spec`): effectively decides whether
   `μ₁ = 0`, thereby deciding the Robust Safety Problem (`μ₁ > 0`).
5. **Arbitrary-precision sandwiching approximation of `μ₁`** (`computeApproxMu1`,
   `computeApproxMu1_spec`): for `T.Nonempty` and every rational precision `η > 0`, effectively
   computes rational bounds `(lo, hi)` with `lo ≤ μ₁.toReal ≤ hi` and `hi - lo < η`.
6. **Bundled Theorem 1** (`thm_main`) and an unconditional non-degenerate 2D joint-hypothesis
   witness (`thm_main_nondegenerate_witness`).

## Main definitions

* `Papers.arxiv_2410_13053.computeMu2`: computable representation of `μ₂ ∈ (ℝ ∩ ℚ̄) ∪ {∞}`.
* `Papers.arxiv_2410_13053.computeAvoidThreshold`: computable threshold `N` for `ε ∈ (0, μ₂) ∩ ℚ`.
* `Papers.arxiv_2410_13053.decideMu1EqZero`: computable decision procedure for `μ₁ = 0`.
* `Papers.arxiv_2410_13053.computeApproxMu1`: computable sandwiching approximation `(lo, hi)` of
  `μ₁`.

## Main results

* `Papers.arxiv_2410_13053.thm_main_mu2`: soundness of `computeMu2`.
* `Papers.arxiv_2410_13053.thm_main_avoid`: soundness of `computeAvoidThreshold`.
* `Papers.arxiv_2410_13053.thm_main_mu1_algebraic`: finiteness and algebraicity of `μ₁`.
* `Papers.arxiv_2410_13053.decideMu1EqZero_spec`: soundness of `decideMu1EqZero`.
* `Papers.arxiv_2410_13053.computeApproxMu1_spec`: soundness of `computeApproxMu1`.
* `Papers.arxiv_2410_13053.thm_main`: bundled statement of Theorem 1.
-/

namespace Papers.arxiv_2410_13053

open Filter FirstOrder FirstOrder.Language Set
open scoped Topology ENNReal Matrix

public section

/-! ### Auxiliary `langOR` combinators for finite prefixes and reciprocals -/

/-- `langOR` sentence testing whether the unique real number represented by `φ` equals `0`. -/
def isZeroRealAlgSentence (φ : langOR.Formula (Fin 1)) : langOR.Sentence :=
  formula0ToSentence (orExists0 (orAnd φ (orEq (orFreeVar 0) orZero)))

private theorem realizeORSentence_isZeroRealAlgSentence {φ : langOR.Formula (Fin 1)} {a : ℝ}
    (hφ : RepresentsRealAlg φ a) :
    RealizeORSentence (isZeroRealAlgSentence φ) ↔ a = 0 := by
  simp only [isZeroRealAlgSentence, realizeORSentence_formula0ToSentence, realizeOR_orExists0,
    realizeOR_orAnd, realizeOR_orEq, realizeTermOR_orFreeVar, realizeTermOR_orZero, Fin.cons_zero]
  constructor
  · rintro ⟨x, hxφ, hx0⟩
    have hcons : Fin.cons x (Fin.elim0 : Fin 0 → ℝ) = ![x] := by ext i; fin_cases i; rfl
    rw [hcons, hφ (![x])] at hxφ
    exact hxφ.symm.trans hx0
  · intro ha0
    refine ⟨0, ?_, rfl⟩
    have hcons : Fin.cons (0 : ℝ) (Fin.elim0 : Fin 0 → ℝ) = ![0] := by ext i; fin_cases i; rfl
    rw [hcons, hφ (![0])]
    exact ha0.symm

/-- `langOR` formula representing `a⁻¹` when `φ` represents a nonzero real algebraic number `a`. -/
def invRealAlgFormula (φ : langOR.Formula (Fin 1)) : langOR.Formula (Fin 1) :=
  let φ0 : langOR.Formula (Fin 2) := orRelabel (fun _ : Fin 1 ↦ (0 : Fin 2)) φ
  orExists0 (orAnd φ0 (orEq (orMul (orFreeVar 0) (orFreeVar 1)) orOne))

private theorem representsRealAlg_invRealAlgFormula {φ : langOR.Formula (Fin 1)} {a : ℝ}
    (hφ : RepresentsRealAlg φ a) (ha : a ≠ 0) :
    RepresentsRealAlg (invRealAlgFormula φ) a⁻¹ := by
  intro v
  simp only [invRealAlgFormula, realizeOR_orExists0, realizeOR_orAnd, realizeOR_orRelabel,
    realizeOR_orEq, realizeTermOR_orMul, realizeTermOR_orFreeVar, realizeTermOR_orOne,
    Fin.cons_zero, Fin.cons_one]
  constructor
  · rintro ⟨y, hyφ, hmul⟩
    have harg : (Fin.cons y v ∘ fun _ : Fin 1 ↦ (0 : Fin 2)) = ![y] := by
      ext i; fin_cases i; rfl
    rw [harg, hφ (![y])] at hyφ
    simp only [Matrix.cons_val_zero] at hyφ
    rw [hyφ] at hmul
    exact eq_inv_of_mul_eq_one_right hmul
  · intro hv
    refine ⟨a, ?_, ?_⟩
    · have harg : (Fin.cons a v ∘ fun _ : Fin 1 ↦ (0 : Fin 2)) = ![a] := by
        ext i; fin_cases i; rfl
      rw [harg, hφ (![a])]
      rfl
    · rw [hv, mul_inv_cancel₀ ha]

/-- Computable positive rational strictly below `a` when `φ` represents `a > 0`. -/
def posRatBelow (φ : langOR.Formula (Fin 1)) : ℚ :=
  (1 : ℚ) / ((cauchyBound (annihilatingPoly (invRealAlgFormula φ)) + 1 : ℕ) : ℚ)

private theorem posRatBelow_pos (φ : langOR.Formula (Fin 1)) : 0 < posRatBelow φ := by
  unfold posRatBelow
  positivity

private theorem posRatBelow_lt {φ : langOR.Formula (Fin 1)} {a : ℝ}
    (hφ : RepresentsRealAlg φ a) (ha : 0 < a) :
    (posRatBelow φ : ℝ) < a := by
  have hinv := representsRealAlg_invRealAlgFormula hφ ha.ne'
  set M := cauchyBound (annihilatingPoly (invRealAlgFormula φ))
  have hbound : |a⁻¹| ≤ (M : ℝ) :=
    abs_le_cauchyBound (annihilatingPoly_ne_zero _) (annihilatingPoly_eval_eq_zero hinv)
  have hlt : a⁻¹ < (M : ℝ) + 1 := by
    have : a⁻¹ ≤ |a⁻¹| := le_abs_self _
    linarith
  have hposM : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hcast : (posRatBelow φ : ℝ) = 1 / ((M : ℝ) + 1) := by
    simp [posRatBelow, M]
  rw [hcast, div_lt_iff₀ hposM]
  have hmul : 1 < ((M : ℝ) + 1) * a := by
    have h1 := mul_lt_mul_of_pos_right hlt ha
    rwa [inv_mul_cancel₀ ha.ne'] at h1
  linarith

/-- `langOR` formula on `Fin 1` asserting `r ≤ ε ∧ ∀ k < N, Disjoint (M^k · B(S, r)) T`. -/
def cappedPrefixAvoidFormula {d : ℕ} (φM : Fin d → Fin d → langOR.Formula (Fin 1))
    (φS φT : langOR.Formula (Fin d)) (N : ℕ) (ε : ℚ) : langOR.Formula (Fin 1) :=
  orAnd (orLeRat (orFreeVar 0) ε)
    (orAndList ((List.finRange N).map fun k ↦ stepAvoidFormula φM φS φT k.val))

private theorem realizeOR_cappedPrefixAvoidFormula {d : ℕ}
    {φM : Fin d → Fin d → langOR.Formula (Fin 1)} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : RepresentsMatrix φM M)
    {φS : langOR.Formula (Fin d)} {S : Set (EuclideanSpace ℝ (Fin d))} (hS : RepresentsSet φS S)
    {φT : langOR.Formula (Fin d)} {T : Set (EuclideanSpace ℝ (Fin d))} (hT : RepresentsSet φT T)
    (N : ℕ) (ε : ℚ) (v : Fin 1 → ℝ) :
    RealizeOR (cappedPrefixAvoidFormula φM φS φT N ε) v ↔
      v 0 ≤ (ε : ℝ) ∧
        ∀ k : Fin N, Disjoint (matImage (M ^ k.val) (Metric.thickening (v 0) S)) T := by
  simp only [cappedPrefixAvoidFormula, realizeOR_orAnd, realizeOR_orLeRat, realizeTermOR_orFreeVar,
    realizeOR_orAndList, List.mem_map, List.mem_finRange, true_and, forall_exists_index,
    forall_apply_eq_imp_iff, realizeOR_stepAvoidFormula hM hS hT]

/-- The supremum of nonnegative `r` satisfying `r ≤ ε` and `∀ k < N, Disjoint (M^k · B(S, r)) T`
equals `min (ENNReal.ofReal ε) (⨅ k : Fin N, stepMargin M S T k.val)`. -/
private theorem sSup_cappedPrefixAvoid_eq {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (S T : Set (EuclideanSpace ℝ (Fin d))) (N : ℕ) (ε : ℝ) :
    sSup { c : ℝ≥0∞ | ∃ r : ℝ, 0 ≤ r ∧ c = ENNReal.ofReal r ∧
        (r ≤ ε ∧ ∀ k : Fin N, Disjoint (matImage (M ^ k.val) (Metric.thickening r S)) T) } =
      min (ENNReal.ofReal ε) (⨅ k : Fin N, stepMargin M S T k.val) := by
  apply le_antisymm
  · refine sSup_le ?_
    rintro _ ⟨r, hr, rfl, hrε, hall⟩
    refine le_min (ENNReal.ofReal_le_ofReal hrε) (le_iInf fun k ↦ ?_)
    exact le_sSup ⟨r, hr, rfl, hall k⟩
  · refine le_of_forall_lt fun c hc ↦ ?_
    have hc_ne : c ≠ ⊤ := ne_top_of_lt hc
    have hmin_ne : min (ENNReal.ofReal ε) (⨅ k : Fin N, stepMargin M S T k.val) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_left _ _)
    have hlt_real : c.toReal <
        (min (ENNReal.ofReal ε) (⨅ k : Fin N, stepMargin M S T k.val)).toReal :=
      (ENNReal.toReal_lt_toReal hc_ne hmin_ne).mpr hc
    set r : ℝ := (c.toReal +
      (min (ENNReal.ofReal ε) (⨅ k : Fin N, stepMargin M S T k.val)).toReal) / 2 with hr_def
    have hr_pos : 0 < r := by
      have : 0 ≤ c.toReal := ENNReal.toReal_nonneg; linarith [hr_def]
    have hr_lt_min : ENNReal.ofReal r <
        min (ENNReal.ofReal ε) (⨅ k : Fin N, stepMargin M S T k.val) := by
      have h1 : ENNReal.ofReal r <
          ENNReal.ofReal (min (ENNReal.ofReal ε) (⨅ k : Fin N, stepMargin M S T k.val)).toReal :=
        (ENNReal.ofReal_lt_ofReal_iff (by linarith [hr_def])).mpr (by linarith [hr_def])
      rwa [ENNReal.ofReal_toReal hmin_ne] at h1
    have hrε : r ≤ ε := by
      have h1 : ENNReal.ofReal r < ENNReal.ofReal ε := lt_of_lt_of_le hr_lt_min (min_le_left _ _)
      exact ((ENNReal.ofReal_lt_ofReal_iff (lt_of_lt_of_le hr_pos (by
        by_contra hle; push Not at hle
        exact h1.not_ge (ENNReal.ofReal_le_ofReal hle.le)))).mp h1).le
    have hall : ∀ k : Fin N, Disjoint (matImage (M ^ k.val) (Metric.thickening r S)) T := fun k ↦
      disjoint_of_lt_stepMargin hr_pos.le
        (lt_of_lt_of_le (lt_of_lt_of_le hr_lt_min (min_le_right _ _)) (iInf_le _ k))
    have hc_lt_r : c < ENNReal.ofReal r := by
      have h1 : ENNReal.ofReal c.toReal < ENNReal.ofReal r :=
        (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr (by linarith [hr_def])
      rwa [ENNReal.ofReal_toReal hc_ne] at h1
    have hle : ENNReal.ofReal r ≤ sSup { c : ℝ≥0∞ | ∃ r : ℝ, 0 ≤ r ∧ c = ENNReal.ofReal r ∧
        (r ≤ ε ∧ ∀ k : Fin N, Disjoint (matImage (M ^ k.val) (Metric.thickening r S)) T) } :=
      le_sSup ⟨r, hr_pos.le, rfl, hrε, hall⟩
    exact lt_of_lt_of_le hc_lt_r hle

/-- `supAvoidFormula (cappedPrefixAvoidFormula φM φS φT N ε)` represents the finite real value
`min (ENNReal.ofReal ε) (⨅ k : Fin N, stepMargin M S T k.val)`. -/
private theorem representsRealAlg_cappedPrefixMargin {d : ℕ}
    {φM : Fin d → Fin d → langOR.Formula (Fin 1)} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : RepresentsMatrix φM M)
    {φS : langOR.Formula (Fin d)} {S : Set (EuclideanSpace ℝ (Fin d))} (hS : RepresentsSet φS S)
    {φT : langOR.Formula (Fin d)} {T : Set (EuclideanSpace ℝ (Fin d))} (hT : RepresentsSet φT T)
    (N : ℕ) (ε : ℚ) :
    RepresentsRealAlg (supAvoidFormula (cappedPrefixAvoidFormula φM φS φT N ε))
      (min (ENNReal.ofReal (ε : ℝ)) (⨅ k : Fin N, stepMargin M S T k.val)).toReal := by
  have hanti : ∀ ⦃a b : ℝ⦄, 0 ≤ a → a ≤ b →
      (b ≤ (ε : ℝ) ∧ ∀ k : Fin N, Disjoint (matImage (M ^ k.val) (Metric.thickening b S)) T) →
      (a ≤ (ε : ℝ) ∧ ∀ k : Fin N, Disjoint (matImage (M ^ k.val) (Metric.thickening a S)) T) :=
    fun a b _ hab ⟨hbε, hall⟩ ↦
      ⟨le_trans hab hbε, fun k ↦ (hall k).mono_left fun y hy ↦ by
        rw [mem_matImage] at hy ⊢
        obtain ⟨x, hx, rfl⟩ := hy
        exact ⟨x, Metric.thickening_mono hab S hx, rfl⟩⟩
  have hfin : sSup { c : ℝ≥0∞ | ∃ r : ℝ, 0 ≤ r ∧ c = ENNReal.ofReal r ∧
      (r ≤ (ε : ℝ) ∧ ∀ k : Fin N, Disjoint (matImage (M ^ k.val) (Metric.thickening r S)) T) } ≠
      ⊤ := by
    rw [sSup_cappedPrefixAvoid_eq M S T N (ε : ℝ)]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_left _ _)
  have hrep := representsRealAlg_supAvoidFormula
    (realizeOR_cappedPrefixAvoidFormula hM hS hT N ε) hanti hfin
  rwa [sSup_cappedPrefixAvoid_eq M S T N (ε : ℝ)] at hrep

/-! ### Part 1: Effective computation of `μ₂` and avoidance threshold `N` -/

/-- **Theorem 1 (computing `μ₂`)**: Computably decides whether `μ₂ = ∞` (`none`) or returns a
`langOR` formula representing `μ₂ ∈ ℝ ∩ ℚ̄` (`some φ`). -/
def computeMu2 {d : ℕ} (φM : Fin d → Fin d → langOR.Formula (Fin 1))
    (φS φT : langOR.Formula (Fin d)) : Option (langOR.Formula (Fin 1)) :=
  let φC := (computeDecomposition φM).1
  let φD := (computeDecomposition φM).2
  let φ𝒟 := computeRotationClosure φD
  let φL := computeScalingLimitShape φC φT
  if decideThR0 (isEmptySetSentence φL) then none
  else some (supAvoidFormula (rotClosureAvoidFormula φ𝒟 φS φL))

/-- **Theorem 1 (`μ₂ ∈ (ℝ ∩ ℚ̄) ∪ {∞}` and effective computability)**: `computeMu2` returns `none`
iff `mu2 M S T = ⊤`, and otherwise returns `some φ` representing `(mu2 M S T).toReal` (which is
therefore algebraic over `ℚ`). -/
theorem thm_main_mu2 {d : ℕ} {φM : Fin d → Fin d → langOR.Formula (Fin 1)}
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : RepresentsMatrix φM M)
    {φS : langOR.Formula (Fin d)} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : RepresentsSet φS S) (hS_ne : S.Nonempty) (hS_bdd : Bornology.IsBounded S)
    {φT : langOR.Formula (Fin d)} {T : Set (EuclideanSpace ℝ (Fin d))} (hT : RepresentsSet φT T) :
    (computeMu2 φM φS φT = none ↔ mu2 M S T = ⊤) ∧
    (∀ φ : langOR.Formula (Fin 1), computeMu2 φM φS φT = some φ →
      mu2 M S T ≠ ⊤ ∧ RepresentsRealAlg φ (mu2 M S T).toReal ∧
        IsAlgebraic ℚ (mu2 M S T).toReal) := by
  obtain ⟨C, D, hCD, hC, hD, _, _⟩ := computeDecomposition_spec hM
  have h𝒟 := computeRotationClosure_spec hD hCD.1.2.1
  obtain ⟨hL_lim, hL_rep⟩ := computeScalingLimitShape_spec hC hCD.1.1 hT
  set L := kuratowskiLimsup (fun n ↦ matPreimage (C ^ n) T)
  have hmu23 : mu2 M S T = mu3 D S L := claim_mu2_eq_mu3 hCD.1 hS_bdd hL_lim
  have hdec_iff : decideThR0 (isEmptySetSentence (computeScalingLimitShape
      (computeDecomposition φM).1 φT)) = true ↔ L = ∅ := by
    rw [decideThR0_eq_true_iff, realizeORSentence_isEmptySetSentence hL_rep]
  have htop_iff : mu2 M S T = ⊤ ↔ L = ∅ := by
    rw [hmu23, mu3_eq_top_iff D hS_ne]
  constructor
  · unfold computeMu2
    dsimp only
    split_ifs with hdec
    · simp only [true_iff, htop_iff]
      exact hdec_iff.mp hdec
    · simp only [false_iff, htop_iff]
      intro hL0
      exact hdec (hdec_iff.mpr hL0)
  · intro φ hsome
    unfold computeMu2 at hsome
    dsimp only at hsome
    split_ifs at hsome with hdec
    injection hsome with hφ_eq
    subst hφ_eq
    have hL_ne : L ≠ ∅ := fun hL0 ↦ hdec (hdec_iff.mpr hL0)
    have hfin : mu2 M S T ≠ ⊤ := by rwa [ne_eq, htop_iff]
    have hanti : ∀ ⦃a b : ℝ⦄, 0 ≤ a → a ≤ b →
        Disjoint (matSetImage (rotClosure D) (Metric.thickening b S)) L →
        Disjoint (matSetImage (rotClosure D) (Metric.thickening a S)) L := fun a b _ hab hd ↦
      hd.mono_left fun y hy ↦ by
        rw [mem_matSetImage] at hy ⊢
        obtain ⟨A, hA, x, hx, rfl⟩ := hy
        exact ⟨A, hA, x, Metric.thickening_mono hab S hx, rfl⟩
    have hrep3 : RepresentsRealAlg
        (supAvoidFormula (rotClosureAvoidFormula
          (computeRotationClosure (computeDecomposition φM).2)
          φS (computeScalingLimitShape (computeDecomposition φM).1 φT)))
        (mu3 D S L).toReal :=
      representsRealAlg_supAvoidFormula (realizeOR_rotClosureAvoidFormula h𝒟 hS hL_rep) hanti
        (by change mu3 D S L ≠ ⊤; rwa [← hmu23])
    rw [← hmu23] at hrep3
    exact ⟨hfin, hrep3, isAlgebraic_of_representsRealAlg hrep3⟩

/-- **Theorem 1 (computing the avoidance threshold `N`)**: Given `φM`, `φS`, `φT`, and a rational
radius `ε`, computably produces `N : ℕ` via Lemma 12 and Lemma 10(c). -/
def computeAvoidThreshold {d : ℕ} (φM : Fin d → Fin d → langOR.Formula (Fin 1))
    (φS φT : langOR.Formula (Fin d)) (ε : ℚ) : ℕ :=
  let (φC, φD) := computeDecomposition φM
  let φ𝒟 := computeRotationClosure φD
  let φZn := computeScalingPreimageFormula φC φT
  let φρ := extractScalingPosEigInv φC (scalingPosEigCount φC)
  computeEventualThreshold (intersectsRotPreimageFormula φ𝒟 φS φZn) φρ ![ε]

/-- Helper: for every `ε ∈ [0, μ₂) ∩ ℚ`, `computeAvoidThreshold` guarantees
`Disjoint (M^n · B(S, ε)) T` and `ENNReal.ofReal ε ≤ stepMargin M S T n` for all `n ≥ N`. -/
private theorem computeAvoidThreshold_spec {d : ℕ} {φM : Fin d → Fin d → langOR.Formula (Fin 1)}
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : RepresentsMatrix φM M)
    {φS : langOR.Formula (Fin d)} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : RepresentsSet φS S) (hS_bdd : Bornology.IsBounded S)
    {φT : langOR.Formula (Fin d)} {T : Set (EuclideanSpace ℝ (Fin d))} (hT : RepresentsSet φT T)
    {ε : ℚ} (hε0 : (0 : ℚ) ≤ ε) (hε_lt : ENNReal.ofReal (ε : ℝ) < mu2 M S T) :
    ∀ n ≥ computeAvoidThreshold φM φS φT ε,
      Disjoint (matImage (M ^ n) (Metric.thickening (ε : ℝ) S)) T ∧
        ENNReal.ofReal (ε : ℝ) ≤ stepMargin M S T n := by
  obtain ⟨C, D, hCD, hC, hD, _, _⟩ := computeDecomposition_spec hM
  have h𝒟 := computeRotationClosure_spec hD hCD.1.2.1
  obtain ⟨ρ, _, hρ_pos, _, hrep_inv, hZn⟩ := computeScalingPreimageFormula_spec hC hCD.1.1 hT
  obtain ⟨hL_lim, _⟩ := computeScalingLimitShape_spec hC hCD.1.1 hT
  have hmu23 : mu2 M S T = mu3 D S (kuratowskiLimsup (fun n ↦ matPreimage (C ^ n) T)) :=
    claim_mu2_eq_mu3 hCD.1 hS_bdd hL_lim
  have hεR : (0 : ℝ) ≤ (ε : ℝ) := by exact_mod_cast hε0
  rw [hmu23] at hε_lt
  obtain ⟨N₀, hN₀⟩ := eventually_disjoint_rotClosure_thickening hCD.1.2.1 hS_bdd hL_lim hεR hε_lt
  have hcast : (fun i : Fin 1 ↦ ((![ε] i : ℚ) : ℝ)) = ![(ε : ℝ)] := by
    ext i; fin_cases i; rfl
  have hxB : ∃ N₀ : ℕ, ∀ n ≥ N₀, ¬ RealizeOR
      (intersectsRotPreimageFormula (computeRotationClosure (computeDecomposition φM).2) φS
        (computeScalingPreimageFormula (computeDecomposition φM).1 φT))
      (evalExpArg (fun i : Fin 1 ↦ ((![ε] i : ℚ) : ℝ)) n (fun j ↦ (ρ j)⁻¹)) := by
    refine ⟨N₀, fun n hn ↦ ?_⟩
    rw [hcast, realizeOR_intersectsRotPreimageFormula h𝒟 hS hZn]
    rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty]
    exact hN₀ n hn
  intro n hn
  have hnot := computeEventualThreshold_spec
    (intersectsRotPreimageFormula (computeRotationClosure (computeDecomposition φM).2) φS
      (computeScalingPreimageFormula (computeDecomposition φM).1 φT))
    hrep_inv (fun j ↦ inv_pos.mpr (hρ_pos j)) hxB n hn
  rw [hcast, realizeOR_intersectsRotPreimageFormula h𝒟 hS hZn, Set.not_nonempty_iff_eq_empty,
    ← Set.disjoint_iff_inter_eq_empty] at hnot
  have hdisj : Disjoint (matImage (M ^ n) (Metric.thickening (ε : ℝ) S)) T := by
    rw [disjoint_matImage_pow_iff hCD.1.2.2.1 hCD.1.2.2.2]
    exact hnot.mono_left (rotation_with_open_sets_subset D (Metric.thickening (ε : ℝ) S) n)
  exact ⟨hdisj, le_sSup ⟨(ε : ℝ), hεR, rfl, hdisj⟩⟩

/-- **Theorem 1 (`thm:main`, effective avoidance threshold)**: For every `ε ∈ (0, μ₂) ∩ ℚ`,
`N = computeAvoidThreshold φM φS φT ε` satisfies `Disjoint (M^n · B(S, ε)) T` for all `n ≥ N`. -/
theorem thm_main_avoid {d : ℕ} {φM : Fin d → Fin d → langOR.Formula (Fin 1)}
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : RepresentsMatrix φM M)
    {φS : langOR.Formula (Fin d)} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : RepresentsSet φS S) (hS_bdd : Bornology.IsBounded S)
    {φT : langOR.Formula (Fin d)} {T : Set (EuclideanSpace ℝ (Fin d))} (hT : RepresentsSet φT T)
    {ε : ℚ} (hε_pos : (0 : ℚ) < ε) (hε_lt : ENNReal.ofReal (ε : ℝ) < mu2 M S T) :
    ∀ n ≥ computeAvoidThreshold φM φS φT ε,
      Disjoint (matImage (M ^ n) (Metric.thickening (ε : ℝ) S)) T :=
  fun n hn ↦ (computeAvoidThreshold_spec hM hS hS_bdd hT hε_pos.le hε_lt n hn).1

/-! ### Part 2: Exact Case I formula, algebraicity of `μ₁`, deciding `μ₁ = 0`, and approximation -/

/-- Exact `langOR` representation of `μ₁` in Case I (`μ₂ = ∞`, `T.Nonempty`): takes a computable
rational upper bound `B > ε₀ = stepMargin M S T 0`, sets `N = max 1 (computeAvoidThreshold ... B)`,
and forms the finite prefix infimum `min (B, ⨅ k < N, ε_k) = μ₁`. -/
def caseIMu1Formula {d : ℕ} (φM : Fin d → Fin d → langOR.Formula (Fin 1))
    (φS φT : langOR.Formula (Fin d)) : langOR.Formula (Fin 1) :=
  let φ0 := supAvoidFormula (stepAvoidFormula φM φS φT 0)
  let B : ℚ := ((cauchyBound (annihilatingPoly φ0) + 1 : ℕ) : ℚ)
  let N := max 1 (computeAvoidThreshold φM φS φT B)
  supAvoidFormula (cappedPrefixAvoidFormula φM φS φT N B)

/-- Soundness of `caseIMu1Formula` when `μ₂ = ⊤` and `T.Nonempty`. -/
theorem representsRealAlg_caseIMu1Formula {d : ℕ} {φM : Fin d → Fin d → langOR.Formula (Fin 1)}
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : RepresentsMatrix φM M)
    {φS : langOR.Formula (Fin d)} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : RepresentsSet φS S) (hS_ne : S.Nonempty) (hS_bdd : Bornology.IsBounded S)
    {φT : langOR.Formula (Fin d)} {T : Set (EuclideanSpace ℝ (Fin d))}
    (hT : RepresentsSet φT T) (hT_ne : T.Nonempty) (hmu2_top : mu2 M S T = ⊤) :
    RepresentsRealAlg (caseIMu1Formula φM φS φT) (mu1 M S T).toReal := by
  have hstep0_ne : stepMargin M S T 0 ≠ ⊤ := by
    rw [ne_eq, stepMargin_zero_eq_top_iff M hS_ne]
    exact hT_ne.ne_empty
  have hanti_avoid : ∀ ⦃a b : ℝ⦄, 0 ≤ a → a ≤ b →
      Disjoint (matImage (M ^ 0) (Metric.thickening b S)) T →
      Disjoint (matImage (M ^ 0) (Metric.thickening a S)) T := fun a b _ hab hd ↦
    hd.mono_left fun y hy ↦ by
      rw [mem_matImage] at hy ⊢
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨x, Metric.thickening_mono hab S hx, rfl⟩
  set φ0 := supAvoidFormula (stepAvoidFormula φM φS φT 0)
  have hrep0 : RepresentsRealAlg φ0 (stepMargin M S T 0).toReal :=
    representsRealAlg_supAvoidFormula (realizeOR_stepAvoidFormula hM hS hT 0) hanti_avoid
      hstep0_ne
  set B : ℚ := ((cauchyBound (annihilatingPoly φ0) + 1 : ℕ) : ℚ)
  have hB_pos : (0 : ℚ) < B := by positivity
  have hB_gt_real : (stepMargin M S T 0).toReal < (B : ℝ) := by
    have habs : |(stepMargin M S T 0).toReal| ≤ (cauchyBound (annihilatingPoly φ0) : ℝ) :=
      abs_le_cauchyBound (annihilatingPoly_ne_zero _) (annihilatingPoly_eval_eq_zero hrep0)
    have hle := le_abs_self (stepMargin M S T 0).toReal
    have hcast : (B : ℝ) = (cauchyBound (annihilatingPoly φ0) : ℝ) + 1 := by simp [B]
    linarith
  have hstep0_lt_B : stepMargin M S T 0 < ENNReal.ofReal (B : ℝ) := by
    rw [← ENNReal.ofReal_toReal hstep0_ne]
    exact (ENNReal.ofReal_lt_ofReal_iff (by exact_mod_cast hB_pos)).mpr hB_gt_real
  set N := max 1 (computeAvoidThreshold φM φS φT B)
  have htail : ∀ n ≥ N, ENNReal.ofReal (B : ℝ) ≤ stepMargin M S T n := fun n hn ↦
    (computeAvoidThreshold_spec hM hS hS_bdd hT hB_pos.le
      (by rw [hmu2_top]; exact ENNReal.ofReal_lt_top) n (le_trans (le_max_right _ _) hn)).2
  have hmin_eq : min (ENNReal.ofReal (B : ℝ)) (⨅ k : Fin N, stepMargin M S T k.val) =
      mu1 M S T := by
    rw [mu1_eq_iInf_stepMargin]
    apply le_antisymm
    · refine le_iInf fun n ↦ ?_
      by_cases hlt : n < N
      · exact (min_le_right _ _).trans (iInf_le (fun k : Fin N ↦ stepMargin M S T k.val) ⟨n, hlt⟩)
      · exact (min_le_left _ _).trans (htail n (by omega))
    · have h0lt : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
      refine le_min ((iInf_le _ 0).trans hstep0_lt_B.le) (le_iInf fun k ↦ iInf_le _ k.val)
  have hrep := representsRealAlg_cappedPrefixMargin hM hS hT N B
  rwa [hmin_eq] at hrep

/-- **Theorem 1 (`μ₁ ∈ ℝ ∩ ℚ̄`, under `T.Nonempty`)**: For any real algebraic `M`, nonempty bounded
semialgebraic `S`, and nonempty semialgebraic `T`, `mu1 M S T` is finite and its real value is
algebraic over `ℚ`. -/
theorem thm_main_mu1_algebraic {d : ℕ} {φM : Fin d → Fin d → langOR.Formula (Fin 1)}
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : RepresentsMatrix φM M)
    {φS : langOR.Formula (Fin d)} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : RepresentsSet φS S) (hS_ne : S.Nonempty) (hS_bdd : Bornology.IsBounded S)
    {φT : langOR.Formula (Fin d)} {T : Set (EuclideanSpace ℝ (Fin d))}
    (hT : RepresentsSet φT T) (hT_ne : T.Nonempty) :
    mu1 M S T ≠ ⊤ ∧ IsAlgebraic ℚ (mu1 M S T).toReal := by
  have hfin : mu1 M S T ≠ ⊤ := by
    rw [ne_eq, mu1_eq_top_iff M hS_ne]
    exact hT_ne.ne_empty
  refine ⟨hfin, ?_⟩
  have hmu2 := thm_main_mu2 hM hS hS_ne hS_bdd hT
  cases hopt : computeMu2 φM φS φT with
  | none =>
    have htop : mu2 M S T = ⊤ := hmu2.1.mp hopt
    exact isAlgebraic_of_representsRealAlg
      (representsRealAlg_caseIMu1Formula hM hS hS_ne hS_bdd hT hT_ne htop)
  | some φμ₂ =>
    obtain ⟨hmu2_ne, _, hmu2_alg⟩ := hmu2.2 φμ₂ hopt
    rcases eq_or_lt_of_le (mu1_le_mu2 M S T) with heq | hlt
    · rwa [heq]
    · have hlt_real : (mu1 M S T).toReal < (mu2 M S T).toReal :=
        (ENNReal.toReal_lt_toReal hfin hmu2_ne).mpr hlt
      obtain ⟨ε, hε1, hε2⟩ := exists_rat_btwn hlt_real
      have hε_pos : (0 : ℚ) < ε := by
        have hnn : 0 ≤ (mu1 M S T).toReal := ENNReal.toReal_nonneg
        exact_mod_cast lt_of_le_of_lt hnn hε1
      have hε_lt_mu2 : ENNReal.ofReal (ε : ℝ) < mu2 M S T := by
        have hmu2_pos : 0 < (mu2 M S T).toReal := lt_trans (by exact_mod_cast hε_pos) hε2
        rw [← ENNReal.ofReal_toReal hmu2_ne]
        exact (ENNReal.ofReal_lt_ofReal_iff hmu2_pos).mpr hε2
      have hmu1_lt_ε : mu1 M S T < ENNReal.ofReal (ε : ℝ) := by
        rw [← ENNReal.ofReal_toReal hfin]
        exact (ENNReal.ofReal_lt_ofReal_iff (by exact_mod_cast hε_pos)).mpr hε1
      set N := max 1 (computeAvoidThreshold φM φS φT ε)
      have htail : ∀ n ≥ N, ENNReal.ofReal (ε : ℝ) ≤ stepMargin M S T n := fun n hn ↦
        (computeAvoidThreshold_spec hM hS hS_bdd hT hε_pos.le hε_lt_mu2 n
          (le_trans (le_max_right _ _) hn)).2
      have hmin_eq : min (ENNReal.ofReal (ε : ℝ)) (⨅ k : Fin N, stepMargin M S T k.val) =
          mu1 M S T := by
        rw [mu1_eq_iInf_stepMargin]
        apply le_antisymm
        · refine le_iInf fun n ↦ ?_
          by_cases hn : n < N
          · exact (min_le_right _ _).trans
              (iInf_le (fun k : Fin N ↦ stepMargin M S T k.val) ⟨n, hn⟩)
          · exact (min_le_left _ _).trans (htail n (by omega))
        · refine le_min ?_ (le_iInf fun k ↦ iInf_le _ k.val)
          rw [← mu1_eq_iInf_stepMargin]
          exact hmu1_lt_ε.le
      have hrep := representsRealAlg_cappedPrefixMargin hM hS hT N ε
      rw [hmin_eq] at hrep
      exact isAlgebraic_of_representsRealAlg hrep

/-- **Theorem 1 (deciding `μ₁ = 0`)**: Computably decides whether `mu1 M S T = 0` (so `false`
characterizes positive instances of the Robust Safety Problem). -/
def decideMu1EqZero {d : ℕ} (φM : Fin d → Fin d → langOR.Formula (Fin 1))
    (φS φT : langOR.Formula (Fin d)) : Bool :=
  if decideThR0 (isEmptySetSentence φT) then false
  else
    match computeMu2 φM φS φT with
    | none => decideThR0 (isZeroRealAlgSentence (caseIMu1Formula φM φS φT))
    | some φμ₂ =>
      if decideThR0 (isZeroRealAlgSentence φμ₂) then true
      else
        let q₀ := posRatBelow φμ₂
        let N := computeAvoidThreshold φM φS φT q₀
        let φξ := supAvoidFormula (cappedPrefixAvoidFormula φM φS φT N q₀)
        decideThR0 (isZeroRealAlgSentence φξ)

/-- **Theorem 1 (`thm:main`, decidability of `μ₁ = 0`)**: `decideMu1EqZero φM φS φT = true` iff
`mu1 M S T = 0`. -/
theorem decideMu1EqZero_spec {d : ℕ} {φM : Fin d → Fin d → langOR.Formula (Fin 1)}
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : RepresentsMatrix φM M)
    {φS : langOR.Formula (Fin d)} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : RepresentsSet φS S) (hS_ne : S.Nonempty) (hS_bdd : Bornology.IsBounded S)
    {φT : langOR.Formula (Fin d)} {T : Set (EuclideanSpace ℝ (Fin d))} (hT : RepresentsSet φT T) :
    decideMu1EqZero φM φS φT = true ↔ mu1 M S T = 0 := by
  unfold decideMu1EqZero
  have hT_dec : decideThR0 (isEmptySetSentence φT) = true ↔ T = ∅ := by
    rw [decideThR0_eq_true_iff, realizeORSentence_isEmptySetSentence hT]
  split_ifs with hT0
  · have hTeq : T = ∅ := hT_dec.mp hT0
    have htop : mu1 M S T = ⊤ := (mu1_eq_top_iff M hS_ne).mpr hTeq
    simp [htop]
  · have hT_ne : T.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h ↦ hT0 (hT_dec.mpr h)
    have hmu1_fin : mu1 M S T ≠ ⊤ := by rw [ne_eq, mu1_eq_top_iff M hS_ne]; exact hT_ne.ne_empty
    have hmu2 := thm_main_mu2 hM hS hS_ne hS_bdd hT
    cases hopt : computeMu2 φM φS φT with
    | none =>
      have htop : mu2 M S T = ⊤ := hmu2.1.mp hopt
      have hrep := representsRealAlg_caseIMu1Formula hM hS hS_ne hS_bdd hT hT_ne htop
      rw [decideThR0_eq_true_iff, realizeORSentence_isZeroRealAlgSentence hrep,
        ENNReal.toReal_eq_zero_iff]
      simp [hmu1_fin]
    | some φμ₂ =>
      obtain ⟨hmu2_ne, hrep2, _⟩ := hmu2.2 φμ₂ hopt
      have hmu2_zero : decideThR0 (isZeroRealAlgSentence φμ₂) = true ↔ mu2 M S T = 0 := by
        rw [decideThR0_eq_true_iff, realizeORSentence_isZeroRealAlgSentence hrep2,
          ENNReal.toReal_eq_zero_iff]
        simp [hmu2_ne]
      dsimp only
      split_ifs with h0
      · have hm2 : mu2 M S T = 0 := hmu2_zero.mp h0
        have hm1 : mu1 M S T = 0 := le_antisymm ((mu1_le_mu2 M S T).trans hm2.le) bot_le
        simp [hm1]
      · have hmu2_pos_enn : 0 < mu2 M S T := pos_iff_ne_zero.mpr fun h ↦ h0 (hmu2_zero.mpr h)
        have hmu2_pos : 0 < (mu2 M S T).toReal := ENNReal.toReal_pos hmu2_pos_enn.ne' hmu2_ne
        set q₀ := posRatBelow φμ₂
        have hq0_pos : (0 : ℚ) < q₀ := posRatBelow_pos φμ₂
        have hq0_lt : (q₀ : ℝ) < (mu2 M S T).toReal := posRatBelow_lt hrep2 hmu2_pos
        have hq0_enn_lt : ENNReal.ofReal (q₀ : ℝ) < mu2 M S T := by
          rw [← ENNReal.ofReal_toReal hmu2_ne]
          exact (ENNReal.ofReal_lt_ofReal_iff hmu2_pos).mpr hq0_lt
        set N := computeAvoidThreshold φM φS φT q₀
        have htail : ∀ n ≥ N, ENNReal.ofReal (q₀ : ℝ) ≤ stepMargin M S T n := fun n hn ↦
          (computeAvoidThreshold_spec hM hS hS_bdd hT hq0_pos.le hq0_enn_lt n hn).2
        set ξ := min (ENNReal.ofReal (q₀ : ℝ)) (⨅ k : Fin N, stepMargin M S T k.val)
        have hξ_ne : ξ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_left _ _)
        have hrepξ := representsRealAlg_cappedPrefixMargin hM hS hT N q₀
        rw [decideThR0_eq_true_iff, realizeORSentence_isZeroRealAlgSentence hrepξ,
          ENNReal.toReal_eq_zero_iff]
        change ξ = 0 ∨ ξ = ⊤ ↔ mu1 M S T = 0
        simp only [hξ_ne, or_false]
        have hξ_le : ξ ≤ mu1 M S T := by
          rw [mu1_eq_iInf_stepMargin]
          refine le_iInf fun n ↦ ?_
          by_cases hn : n < N
          · exact (min_le_right _ _).trans
              (iInf_le (fun k : Fin N ↦ stepMargin M S T k.val) ⟨n, hn⟩)
          · exact (min_le_left _ _).trans (htail n (by omega))
        constructor
        · intro hξ0
          have hq0_ne : ENNReal.ofReal (q₀ : ℝ) ≠ 0 := by
            rw [ne_eq, ENNReal.ofReal_eq_zero]
            have : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq0_pos
            linarith
          have hinf0 : (⨅ k : Fin N, stepMargin M S T k.val) = 0 := by
            rcases min_cases (ENNReal.ofReal (q₀ : ℝ)) (⨅ k : Fin N, stepMargin M S T k.val) with
              ⟨h, _⟩ | ⟨h, _⟩
            · exact absurd (h.symm.trans hξ0) hq0_ne
            · exact h.symm.trans hξ0
          have hle : mu1 M S T ≤ ⨅ k : Fin N, stepMargin M S T k.val := by
            rw [mu1_eq_iInf_stepMargin]
            exact le_iInf fun k ↦ iInf_le _ k.val
          exact le_antisymm (hle.trans hinf0.le) bot_le
        · intro hm10
          exact le_antisymm (hξ_le.trans hm10.le) bot_le

/-- **Theorem 1 (arbitrary-precision sandwiching approximation of `μ₁`)**: Given `φM`, `φS`, `φT`,
and rational precision `η > 0`, computably produces rational bounds `(lo, hi)` sandwiching `μ₁`
with `hi - lo < η`. -/
def computeApproxMu1 {d : ℕ} (φM : Fin d → Fin d → langOR.Formula (Fin 1))
    (φS φT : langOR.Formula (Fin d)) (η : ℚ) : ℚ × ℚ :=
  match computeMu2 φM φS φT with
  | none =>
    let φμ₁ := caseIMu1Formula φM φS φT
    let a := approxRealAlg φμ₁ (η / 3)
    (a - η / 3, a + η / 3)
  | some φμ₂ =>
    if decideThR0 (isZeroRealAlgSentence φμ₂) then (0, η / 2)
    else
      let q₀ := posRatBelow φμ₂
      let δ := min (η / 4) (q₀ / 2)
      let a := approxRealAlg φμ₂ (δ / 2)
      let ε := a - δ / 2
      let N := computeAvoidThreshold φM φS φT ε
      let φξ := supAvoidFormula (cappedPrefixAvoidFormula φM φS φT N ε)
      let b := approxRealAlg φξ (η / 4)
      (b - η / 4, b + η / 4 + δ)

/-- **Theorem 1 (`thm:main`, sandwiching approximation of `μ₁`)**: Assuming `T.Nonempty` and
`0 < η`, `computeApproxMu1 φM φS φT η = (lo, hi)` satisfies
`lo ≤ (mu1 M S T).toReal ≤ hi` and `hi - lo < η`. -/
theorem computeApproxMu1_spec {d : ℕ} {φM : Fin d → Fin d → langOR.Formula (Fin 1)}
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : RepresentsMatrix φM M)
    {φS : langOR.Formula (Fin d)} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : RepresentsSet φS S) (hS_ne : S.Nonempty) (hS_bdd : Bornology.IsBounded S)
    {φT : langOR.Formula (Fin d)} {T : Set (EuclideanSpace ℝ (Fin d))}
    (hT : RepresentsSet φT T) (hT_ne : T.Nonempty) {η : ℚ} (hη : 0 < η) :
    let (lo, hi) := computeApproxMu1 φM φS φT η
    (lo : ℝ) ≤ (mu1 M S T).toReal ∧ (mu1 M S T).toReal ≤ (hi : ℝ) ∧
      ((hi - lo : ℚ) : ℝ) < (η : ℝ) := by
  have hmu1_fin : mu1 M S T ≠ ⊤ := by rw [ne_eq, mu1_eq_top_iff M hS_ne]; exact hT_ne.ne_empty
  have hmu2 := thm_main_mu2 hM hS hS_ne hS_bdd hT
  have hηR : (0 : ℝ) < (η : ℝ) := by exact_mod_cast hη
  unfold computeApproxMu1
  cases hopt : computeMu2 φM φS φT with
  | none =>
    have htop : mu2 M S T = ⊤ := hmu2.1.mp hopt
    have hrep := representsRealAlg_caseIMu1Formula hM hS hS_ne hS_bdd hT hT_ne htop
    have habs := abs_sub_approxRealAlg_lt hrep (η := η / 3) (by linarith)
    rw [abs_lt] at habs
    push_cast at habs
    dsimp only
    refine ⟨?_, ?_, ?_⟩ <;> push_cast <;> linarith
  | some φμ₂ =>
    obtain ⟨hmu2_ne, hrep2, _⟩ := hmu2.2 φμ₂ hopt
    have hmu2_zero : decideThR0 (isZeroRealAlgSentence φμ₂) = true ↔ mu2 M S T = 0 := by
      rw [decideThR0_eq_true_iff, realizeORSentence_isZeroRealAlgSentence hrep2,
        ENNReal.toReal_eq_zero_iff]
      simp [hmu2_ne]
    dsimp only
    split_ifs with h0
    · have hm2 : mu2 M S T = 0 := hmu2_zero.mp h0
      have hm1 : mu1 M S T = 0 := le_antisymm ((mu1_le_mu2 M S T).trans hm2.le) bot_le
      simp only [hm1, ENNReal.toReal_zero, Rat.cast_zero, sub_zero, Rat.cast_div, Rat.cast_ofNat]
      exact ⟨le_rfl, by linarith, by linarith⟩
    · have hmu2_pos_enn : 0 < mu2 M S T := pos_iff_ne_zero.mpr fun h ↦ h0 (hmu2_zero.mpr h)
      have hmu2_pos : 0 < (mu2 M S T).toReal := ENNReal.toReal_pos hmu2_pos_enn.ne' hmu2_ne
      set q₀ := posRatBelow φμ₂
      have hq0_pos : (0 : ℚ) < q₀ := posRatBelow_pos φμ₂
      have hq0_lt : (q₀ : ℝ) < (mu2 M S T).toReal := posRatBelow_lt hrep2 hmu2_pos
      set δ : ℚ := min (η / 4) (q₀ / 2)
      have hδ_pos : (0 : ℚ) < δ := lt_min (by linarith) (by linarith)
      have hδ_le_η : (δ : ℝ) ≤ (η : ℝ) / 4 := by
        have : δ ≤ η / 4 := min_le_left _ _
        exact_mod_cast this
      have hδ_le_q0 : (δ : ℝ) ≤ (q₀ : ℝ) / 2 := by
        have : δ ≤ q₀ / 2 := min_le_right _ _
        exact_mod_cast this
      set a := approxRealAlg φμ₂ (δ / 2)
      have ha_abs := abs_sub_approxRealAlg_lt hrep2 (η := δ / 2) (by linarith)
      rw [abs_lt] at ha_abs
      set ε : ℚ := a - δ / 2
      have hε_cast : (ε : ℝ) = (a : ℝ) - (δ : ℝ) / 2 := by push_cast [ε]; ring
      have hδR_pos : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ_pos
      have hε_pos_R : (0 : ℝ) < (ε : ℝ) := by
        have h1 : (mu2 M S T).toReal - (δ : ℝ) < (ε : ℝ) := by
          have : (a : ℝ) > (mu2 M S T).toReal - (δ : ℝ) / 2 := by
            have := ha_abs.2; push_cast at this; linarith
          linarith
        linarith
      have hε_pos : (0 : ℚ) < ε := by exact_mod_cast hε_pos_R
      have hε_lt_mu2_R : (ε : ℝ) < (mu2 M S T).toReal := by
        have := ha_abs.1; push_cast at this; linarith
      have hmu2_sub_ε : (mu2 M S T).toReal - (ε : ℝ) < (δ : ℝ) := by
        have := ha_abs.2; push_cast at this; linarith
      have hε_lt_mu2 : ENNReal.ofReal (ε : ℝ) < mu2 M S T := by
        rw [← ENNReal.ofReal_toReal hmu2_ne]
        exact (ENNReal.ofReal_lt_ofReal_iff hmu2_pos).mpr hε_lt_mu2_R
      set N := computeAvoidThreshold φM φS φT ε
      have htail : ∀ n ≥ N, ENNReal.ofReal (ε : ℝ) ≤ stepMargin M S T n := fun n hn ↦
        (computeAvoidThreshold_spec hM hS hS_bdd hT hε_pos.le hε_lt_mu2 n hn).2
      set ξ := min (ENNReal.ofReal (ε : ℝ)) (⨅ k : Fin N, stepMargin M S T k.val)
      have hξ_ne : ξ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_left _ _)
      have hrepξ := representsRealAlg_cappedPrefixMargin hM hS hT N ε
      have hξ_le_mu1 : ξ ≤ mu1 M S T := by
        rw [mu1_eq_iInf_stepMargin]
        refine le_iInf fun n ↦ ?_
        by_cases hn : n < N
        · exact (min_le_right _ _).trans
            (iInf_le (fun k : Fin N ↦ stepMargin M S T k.val) ⟨n, hn⟩)
        · exact (min_le_left _ _).trans (htail n (by omega))
      have hξ_le_mu1_R : ξ.toReal ≤ (mu1 M S T).toReal :=
        (ENNReal.toReal_le_toReal hξ_ne hmu1_fin).mpr hξ_le_mu1
      have hmu1_le_ξ_plus : (mu1 M S T).toReal ≤ ξ.toReal + (δ : ℝ) := by
        rcases le_or_gt (ENNReal.ofReal (ε : ℝ)) (⨅ k : Fin N, stepMargin M S T k.val) with
          hmin | hmin
        · have hξ_eq : ξ = ENNReal.ofReal (ε : ℝ) := min_eq_left hmin
          have hξ_R : ξ.toReal = (ε : ℝ) := by rw [hξ_eq, ENNReal.toReal_ofReal hε_pos_R.le]
          have h12 : (mu1 M S T).toReal ≤ (mu2 M S T).toReal :=
            (ENNReal.toReal_le_toReal hmu1_fin hmu2_ne).mpr (mu1_le_mu2 M S T)
          linarith
        · have hξ_eq : ξ = ⨅ k : Fin N, stepMargin M S T k.val := min_eq_right hmin.le
          have hmu1_le_ξ : mu1 M S T ≤ ξ := by
            rw [hξ_eq, mu1_eq_iInf_stepMargin]
            exact le_iInf fun k ↦ iInf_le _ k.val
          have h1 : (mu1 M S T).toReal ≤ ξ.toReal :=
            (ENNReal.toReal_le_toReal hmu1_fin hξ_ne).mpr hmu1_le_ξ
          linarith
      set b := approxRealAlg (supAvoidFormula (cappedPrefixAvoidFormula φM φS φT N ε)) (η / 4)
      have hb_abs := abs_sub_approxRealAlg_lt hrepξ (η := η / 4) (by linarith)
      rw [abs_lt] at hb_abs
      refine ⟨?_, ?_, ?_⟩
      · push_cast; push_cast at hb_abs; linarith
      · push_cast; push_cast at hb_abs; linarith
      · push_cast; linarith

/-! ### Bundled Theorem 1 (`thm:main`) and non-degenerate 2D witness -/

/-- **Theorem 1 (`thm:main`, bundled)**: For every real algebraic matrix `M ∈ (ℝ ∩ ℚ̄)^{d × d}`,
nonempty bounded semialgebraic initial set `S ⊆ ℝ^d`, and nonempty semialgebraic target set
`T ⊆ ℝ^d` (represented by `φM`, `φS`, `φT`):
1. `μ₁` is finite and algebraic over `ℚ`;
2. `computeMu2` decides whether `μ₂ = ∞` and, when finite, computes a `langOR` representation of
   `μ₂ ∈ ℝ ∩ ℚ̄`;
3. `computeApproxMu1` sandwiches `μ₁` from below and above to any rational precision `η > 0`;
4. `decideMu1EqZero` decides whether `μ₁ = 0` (and hence decides the Robust Safety Problem);
5. for every rational `ε ∈ (0, μ₂) ∩ ℚ`, `computeAvoidThreshold` computes `N` such that
   `M^n · B(S, ε)` avoids `T` for all `n ≥ N`.

(See `thm_main_mu1_infinite_of_empty_target` for why `T.Nonempty` is necessary for `μ₁ < ∞`;
parts (2), (4), and (5) hold unconditionally even for `T = ∅` via `thm_main_mu2`,
`decideMu1EqZero_spec`, and `thm_main_avoid`.) -/
theorem thm_main {d : ℕ} {φM : Fin d → Fin d → langOR.Formula (Fin 1)}
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : RepresentsMatrix φM M)
    {φS : langOR.Formula (Fin d)} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : RepresentsSet φS S) (hS_ne : S.Nonempty) (hS_bdd : Bornology.IsBounded S)
    {φT : langOR.Formula (Fin d)} {T : Set (EuclideanSpace ℝ (Fin d))}
    (hT : RepresentsSet φT T) (hT_ne : T.Nonempty) :
    (mu1 M S T ≠ ⊤ ∧ IsAlgebraic ℚ (mu1 M S T).toReal) ∧
    ((computeMu2 φM φS φT = none ↔ mu2 M S T = ⊤) ∧
      ∀ φ, computeMu2 φM φS φT = some φ →
        mu2 M S T ≠ ⊤ ∧ RepresentsRealAlg φ (mu2 M S T).toReal ∧
          IsAlgebraic ℚ (mu2 M S T).toReal) ∧
    (∀ η : ℚ, 0 < η →
      let (lo, hi) := computeApproxMu1 φM φS φT η
      (lo : ℝ) ≤ (mu1 M S T).toReal ∧ (mu1 M S T).toReal ≤ (hi : ℝ) ∧
        ((hi - lo : ℚ) : ℝ) < (η : ℝ)) ∧
    (decideMu1EqZero φM φS φT = true ↔ mu1 M S T = 0) ∧
    (∀ ε : ℚ, 0 < ε → ENNReal.ofReal (ε : ℝ) < mu2 M S T →
      ∀ n ≥ computeAvoidThreshold φM φS φT ε,
        Disjoint (matImage (M ^ n) (Metric.thickening (ε : ℝ) S)) T) :=
  ⟨thm_main_mu1_algebraic hM hS hS_ne hS_bdd hT hT_ne,
   thm_main_mu2 hM hS hS_ne hS_bdd hT,
   fun _ hη ↦ computeApproxMu1_spec hM hS hS_ne hS_bdd hT hT_ne hη,
   decideMu1EqZero_spec hM hS hS_ne hS_bdd hT,
   fun _ hε hlt ↦ thm_main_avoid hM hS hS_bdd hT hε hlt⟩

/-- Unconditional non-degenerate 2D joint-hypothesis witness for `thm_main`:
`M = !![0, -1; 1, 0]` (`90°` rotation), `S = { x | (x 0 - 1)^2 + x 1 ^ 2 ≤ 1/4 }` (closed disk of
radius `1/2` centered at `(1, 0)`), and `T = { x | 3 ≤ x 0 }` (half-plane), with nontrivial
finite positive safety margins `0 < μ₁ ≤ μ₂ < ∞`. -/
theorem thm_main_nondegenerate_witness :
    ∃ (φM : Fin 2 → Fin 2 → langOR.Formula (Fin 1)) (M : Matrix (Fin 2) (Fin 2) ℝ)
      (φS φT : langOR.Formula (Fin 2)) (S T : Set (EuclideanSpace ℝ (Fin 2))),
      RepresentsMatrix φM M ∧ RepresentsSet φS S ∧ S.Nonempty ∧ Bornology.IsBounded S ∧
      RepresentsSet φT T ∧ T.Nonempty ∧ M ≠ 1 ∧ 0 < mu1 M S T ∧ mu2 M S T < ⊤ := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
  let φM : Fin 2 → Fin 2 → langOR.Formula (Fin 1) := fun i j ↦
    match i.val, j.val with
    | 0, 1 => orEq (orFreeVar 0) (orNeg orOne)
    | 1, 0 => orEq (orFreeVar 0) orOne
    | _, _ => orEq (orFreeVar 0) orZero
  let S : Set (EuclideanSpace ℝ (Fin 2)) :=
    { x | (x.ofLp 0 - 1) ^ 2 + (x.ofLp 1) ^ 2 ≤ (1 / 4 : ℝ) }
  let φS : langOR.Formula (Fin 2) :=
    orLe (orMul (orNatCast 4)
      (orAdd (orPow (orSub (orFreeVar 0) orOne) 2) (orPow (orFreeVar 1) 2))) orOne
  let T : Set (EuclideanSpace ℝ (Fin 2)) := { x | (3 : ℝ) ≤ x.ofLp 0 }
  let φT : langOR.Formula (Fin 2) := orLe (orNatCast 3) (orFreeVar 0)
  have hM : RepresentsMatrix φM M := by
    intro i j v
    fin_cases i <;> fin_cases j <;>
      simp [φM, M, realizeOR_orEq, realizeTermOR_orFreeVar, realizeTermOR_orZero,
        realizeTermOR_orOne, realizeTermOR_orNeg]
  have hS : RepresentsSet φS S := by
    intro x
    simp only [φS, S, Set.mem_ofPred_eq, realizeOR_orLe, realizeTermOR_orMul,
      realizeTermOR_orNatCast, realizeTermOR_orAdd, realizeTermOR_orPow, realizeTermOR_orSub,
      realizeTermOR_orFreeVar, realizeTermOR_orOne]
    constructor <;> intro h <;> (push_cast at h ⊢; linarith)
  have hT : RepresentsSet φT T := by
    intro x
    simp only [φT, T, Set.mem_ofPred_eq, realizeOR_orLe, realizeTermOR_orNatCast,
      realizeTermOR_orFreeVar]
    norm_num
  have hS_ne : S.Nonempty := ⟨WithLp.toLp 2 ![1, 0], by simp [S]⟩
  have hT_ne : T.Nonempty := ⟨WithLp.toLp 2 ![3, 0], by simp [T]⟩
  have hS_bdd : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))]
    refine ⟨2, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 ≤ 4 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      have hx' : (x.ofLp 0 - 1) ^ 2 + (x.ofLp 1) ^ 2 ≤ 1 / 4 := hx
      have h0 : (x.ofLp 0 - 1) ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (x.ofLp 1)]
      have h1 : x.ofLp 0 ≤ 3 / 2 := by nlinarith
      have h2 : -(1 / 2 : ℝ) ≤ x.ofLp 0 := by nlinarith
      nlinarith
    have hnn : 0 ≤ ‖x‖ := norm_nonneg x
    nlinarith
  have hM_norm : ∀ x : EuclideanSpace ℝ (Fin 2), ‖Matrix.toEuclideanLin M x‖ = ‖x‖ := by
    intro x
    have hsq : ‖Matrix.toEuclideanLin M x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [toEuclideanLin_apply_ofLp, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        M, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
      ring
    have h1 : 0 ≤ ‖Matrix.toEuclideanLin M x‖ := norm_nonneg _
    have h2 : 0 ≤ ‖x‖ := norm_nonneg _
    nlinarith
  have hM_pow_norm : ∀ (n : ℕ) (x : EuclideanSpace ℝ (Fin 2)),
      ‖Matrix.toEuclideanLin (M ^ n) x‖ = ‖x‖ := by
    intro n
    induction n with
    | zero =>
      intro x
      have : Matrix.toEuclideanLin (M ^ 0) x = x := by
        ext i; simp [pow_zero]
      rw [this]
    | succ n ih =>
      intro x
      have : Matrix.toEuclideanLin (M ^ (n + 1)) x =
          Matrix.toEuclideanLin M (Matrix.toEuclideanLin (M ^ n) x) := by
        rw [pow_succ']
        ext i; simp
      rw [this, hM_norm, ih]
  have hmu1_pos : 0 < mu1 M S T := by
    have hle : ENNReal.ofReal (1 / 2 : ℝ) ≤ mu1 M S T := by
      refine le_sSup ⟨1 / 2, by norm_num, rfl, fun n ↦ Set.disjoint_left.mpr fun y hy hyT ↦ ?_⟩
      rw [mem_matImage] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      obtain ⟨s, hs, hxs⟩ := Metric.mem_thickening_iff.mp hx
      have hs_norm : ‖s‖ ≤ 3 / 2 := by
        have hsq : ‖s‖ ^ 2 ≤ (3 / 2) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [Real.norm_eq_abs, sq_abs]
          have hs' : (s.ofLp 0 - 1) ^ 2 + (s.ofLp 1) ^ 2 ≤ 1 / 4 := hs
          have h1 : s.ofLp 0 ≤ 3 / 2 := by nlinarith [sq_nonneg (s.ofLp 1)]
          nlinarith
        have hnn : 0 ≤ ‖s‖ := norm_nonneg s
        nlinarith
      have hx_norm : ‖x‖ < 2 := by
        calc ‖x‖ = ‖(x - s) + s‖ := by abel_nf
          _ ≤ ‖x - s‖ + ‖s‖ := norm_add_le _ _
          _ = dist x s + ‖s‖ := by rw [dist_eq_norm]
          _ < 1 / 2 + 3 / 2 := add_lt_add_of_lt_of_le hxs hs_norm
          _ = 2 := by norm_num
      have hy_norm : ‖Matrix.toEuclideanLin (M ^ n) x‖ < 2 := by rwa [hM_pow_norm]
      have hy0 : (3 : ℝ) ≤ (Matrix.toEuclideanLin (M ^ n) x).ofLp 0 := hyT
      have hcoord : |(Matrix.toEuclideanLin (M ^ n) x).ofLp 0| ≤
          ‖Matrix.toEuclideanLin (M ^ n) x‖ := by
        have hsq : ((Matrix.toEuclideanLin (M ^ n) x).ofLp 0) ^ 2 ≤
            ‖Matrix.toEuclideanLin (M ^ n) x‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [Real.norm_eq_abs, sq_abs]
          nlinarith [sq_nonneg ((Matrix.toEuclideanLin (M ^ n) x).ofLp 1)]
        have hnn : 0 ≤ ‖Matrix.toEuclideanLin (M ^ n) x‖ := norm_nonneg _
        rw [abs_le]; constructor <;> nlinarith
      have : (3 : ℝ) ≤ |(Matrix.toEuclideanLin (M ^ n) x).ofLp 0| :=
        le_trans hy0 (le_abs_self _)
      linarith
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by norm_num)) hle
  have hM4 : M ^ 4 = 1 := by
    have h2 : M ^ 2 = -1 := by
      rw [sq]
      ext i j; fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply]
    calc M ^ 4 = M ^ (2 * 2) := rfl
      _ = (M ^ 2) ^ 2 := pow_mul M 2 2
      _ = (-1 : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 := by rw [h2]
      _ = 1 := by simp
  have hmu2_lt : mu2 M S T < ⊤ := by
    refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := 5))
    refine sSup_le ?_
    rintro _ ⟨r, hr, rfl, hev⟩
    by_contra hgt
    push Not at hgt
    have hr5 : (5 : ℝ) < r := (ENNReal.ofReal_lt_ofReal_iff (by
      by_contra hle; push Not at hle
      exact hgt.not_ge (ENNReal.ofReal_le_ofReal (by linarith)))).mp hgt
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    have hdisj := hN (4 * N) (by omega)
    have hpow : M ^ (4 * N) = 1 := by rw [pow_mul, hM4, one_pow]
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 0]
    have hp_th : p ∈ Metric.thickening r S := by
      refine Metric.mem_thickening_iff.mpr ⟨WithLp.toLp 2 ![1, 0], by simp [S], ?_⟩
      have hd : dist p (WithLp.toLp 2 ![1, 0]) = 2 := by
        rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp only [p, WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
        norm_num
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    have hp_img : p ∈ matImage (M ^ (4 * N)) (Metric.thickening r S) := by
      rw [mem_matImage]
      refine ⟨p, hp_th, ?_⟩
      rw [hpow]
      ext i; simp
    exact Set.disjoint_left.mp hdisj hp_img (by simp [p, T])
  have hM_ne : M ≠ 1 := by
    intro h
    have := congrFun (congrFun h 0) 0
    simp [M] at this
  exact ⟨φM, M, φS, φT, S, T, hM, hS, hS_ne, hS_bdd, hT, hT_ne, hM_ne, hmu1_pos, hmu2_lt⟩

end

end Papers.arxiv_2410_13053
