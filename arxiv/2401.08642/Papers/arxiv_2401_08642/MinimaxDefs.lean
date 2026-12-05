module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksym Luz, Mikhail Moklyachuk, "Prediction
   problem for continuous time stochastic processes with periodically correlated increments
   observed with noise", arXiv:2401.08642v1, https://arxiv.org/abs/2401.08642. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Order.SaddlePoint
public import Papers.arxiv_2401_08642.HilbertProjection

/-!
# Minimax-Robust Prediction Foundations, Saddle Points, and Linear Error Functionals

Formalizes the foundational minimax-robust prediction framework (Section 5 introduction) of Maksym
Luz and Mikhail Moklyachuk, *Prediction problem for continuous time stochastic processes with
periodically correlated increments observed with noise*, `arXiv:2401.08642v1`
(`main.tex`, L1180–1425), under standard Lean axioms.

## Main declarations

- **Admissible spectral characteristics, least favorability, minimax robustness & saddle points**:
  `admissibleCharSet`, `IsLeastFavorable`, `IsMinimaxRobust`, `isSaddlePointOn_iff_min_max`,
  `isLeastFavorable_and_isMinimaxRobust_of_isSaddlePointOn`,
  `isSaddlePointOn_of_isLeastFavorable_convex`.
- **Subdifferentials & Lagrange multiplier sufficiency**:
  `inSubdifferentialOn`, `zero_mem_subdifferential_neg_iff`,
  `subdifferential_lagrange_sufficient`.
- **Operator-form least-favorable characterization (Lemma 5.1)**:
  `operatorObjective`, `lemma_5_1_leastFavorable_operator`,
  `saddlePoint_and_minimaxRobust_of_optimalSpectralChar`,
  `lemma_5_1_saddlePoint_and_minimaxRobust`.
- **Linear spectral error functionals & concrete bridge to `predictionMSE`**:
  `linearErrorF`, `linearErrorG`, `unfactoredUF`, `unfactoredUG`, `unfactored_minimax_helper`,
  `linearErrorF_unfactored_eq`, `linearErrorG_unfactored_eq`, `linearErrorF_factored_eq`,
  `linearErrorG_factored_eq`, `unfactored_eq_factored_u`, `mseIntegrand_optimal_eq_linearError_ae`,
  `predictionMSE_optimal_eq_linearError_add`, `spectralPairing_eq_opInner_rankOne_conjVec`,
  `linearErrorF_eq_integral_opInner`, `linearErrorG_eq_integral_opInner`.

## Source correspondence

Cites `main.tex` (`arXiv:2401.08642v1`):
Definitions 5.1–5.2 (L1187–1208); `\label{minimax1_e_n_c}` (Lemma 5.1, L1213–1240);
`\label{cond-extr1_e_n_c}`, `\label{uncond-extr}` (saddle-point & subdifferential reduction,
L1319–1420).
-/

public section

noncomputable section

namespace Papers.arxiv_2401_08642

open MeasureTheory Complex Filter InnerProductSpace
open scoped ComplexConjugate Topology

/-! ### 1. Definitions 5.1 & 5.2, Saddle Points (`IsSaddlePointOn`), and Convex Envelope -/

/-- Class `H_D` of admissible past spectral characteristics with integrable MSE integrand across
all density pairs `(f, g) ∈ Dset`. -/
def admissibleCharSet {ι : Type*} (d τ : ℕ) (B A : ℝ → HVec ι)
    (Dset : Set ((ℝ → HOp ι) × (ℝ → HOp ι))) : Set (ℝ → HVec ι) :=
  {h | IsPastAdmissible d τ h ∧
    ∀ fg ∈ Dset, IntervalIntegrable (mseIntegrand d τ fg.1 fg.2 B A h) volume (-Real.pi) Real.pi}

theorem admissibleCharSet_def {ι : Type*} (d τ : ℕ) (B A : ℝ → HVec ι)
    (Dset : Set ((ℝ → HOp ι) × (ℝ → HOp ι))) :
    admissibleCharSet d τ B A Dset =
      {h | IsPastAdmissible d τ h ∧
        ∀ fg ∈ Dset,
          IntervalIntegrable (mseIntegrand d τ fg.1 fg.2 B A h) volume (-Real.pi) Real.pi} := by
  rfl

@[simp] theorem mem_admissibleCharSet_iff {ι : Type*} {d τ : ℕ} {B A : ℝ → HVec ι}
    {Dset : Set ((ℝ → HOp ι) × (ℝ → HOp ι))} {h : ℝ → HVec ι} :
    h ∈ admissibleCharSet d τ B A Dset ↔
      IsPastAdmissible d τ h ∧
        ∀ fg ∈ Dset,
          IntervalIntegrable (mseIntegrand d τ fg.1 fg.2 B A h) volume (-Real.pi) Real.pi := by
  rfl

theorem mem_admissibleCharSet_prod_iff {ι : Type*} {d τ : ℕ} {B A : ℝ → HVec ι}
    {Df Dg : Set (ℝ → HOp ι)} {h : ℝ → HVec ι} :
    h ∈ admissibleCharSet d τ B A (Df ×ˢ Dg) ↔
      IsPastAdmissible d τ h ∧
        ∀ f ∈ Df, ∀ g ∈ Dg,
          IntervalIntegrable (mseIntegrand d τ f g B A h) volume (-Real.pi) Real.pi := by
  rw [mem_admissibleCharSet_iff]
  exact and_congr_right' ⟨fun hint f hf g hg ↦ hint (f, g) ⟨hf, hg⟩,
    fun hint ⟨f, g⟩ ⟨hf, hg⟩ ↦ hint f hf g hg⟩

section MinimaxGameTheory

variable {H D : Type*}

/-- A spectral density `d0 ∈ Dset` is least favorable for optimal-characteristic assignment `hOpt`
if it maximizes `d ↦ Δ (hOpt d) d` over `Dset`. -/
def IsLeastFavorable (Δ : H → D → ℝ) (hOpt : D → H) (Dset : Set D) (d0 : D) : Prop :=
  d0 ∈ Dset ∧ ∀ d ∈ Dset, Δ (hOpt d) d ≤ Δ (hOpt d0) d0

theorem isLeastFavorable_iff (Δ : H → D → ℝ) (hOpt : D → H) (Dset : Set D) (d0 : D) :
    IsLeastFavorable Δ hOpt Dset d0 ↔
      d0 ∈ Dset ∧ ∀ d ∈ Dset, Δ (hOpt d) d ≤ Δ (hOpt d0) d0 := by rfl

/-- Equivalent formulation of `IsLeastFavorable` via `IsGreatest`. -/
theorem isLeastFavorable_iff_isGreatest (Δ : H → D → ℝ) (hOpt : D → H) (Dset : Set D) (d0 : D) :
    IsLeastFavorable Δ hOpt Dset d0 ↔
      d0 ∈ Dset ∧ IsGreatest ((fun d ↦ Δ (hOpt d) d) '' Dset) (Δ (hOpt d0) d0) :=
  ⟨fun ⟨h0, hm⟩ ↦ ⟨h0, ⟨d0, h0, rfl⟩, by rintro _ ⟨d, hd, rfl⟩; exact hm d hd⟩,
    fun ⟨h0, _, hu⟩ ↦ ⟨h0, fun d hd ↦ hu ⟨d, hd, rfl⟩⟩⟩

/-- `sSup` characterization of `IsLeastFavorable` when bounded above on `Dset`. -/
theorem isLeastFavorable_iff_sSup (Δ : H → D → ℝ) (hOpt : D → H) (Dset : Set D) (d0 : D)
    (hd0 : d0 ∈ Dset) (hbdd : BddAbove ((fun d ↦ Δ (hOpt d) d) '' Dset)) :
    IsLeastFavorable Δ hOpt Dset d0 ↔
      sSup ((fun d ↦ Δ (hOpt d) d) '' Dset) = Δ (hOpt d0) d0 :=
  ⟨fun h ↦ ((isLeastFavorable_iff_isGreatest Δ hOpt Dset d0).mp h).2.csSup_eq,
    fun hsup ↦ ⟨hd0, fun d hd ↦ hsup ▸ le_csSup hbdd ⟨d, hd, rfl⟩⟩⟩

/-- A spectral characteristic `h0 ∈ Hset` is minimax-robust on `Hset × Dset` if its worst-case
error `M0` over `Dset` is attained (`IsGreatest`) and lower-bounds every least upper bound (`IsLUB`)
of worst-case errors over `Hset`, avoiding totalized `sSup` defaults. -/
def IsMinimaxRobust (Δ : H → D → ℝ) (Hset : Set H) (Dset : Set D) (h0 : H) : Prop :=
  h0 ∈ Hset ∧ ∃ M0 : ℝ, IsGreatest ((fun d ↦ Δ h0 d) '' Dset) M0 ∧
    ∀ h ∈ Hset, ∀ M : ℝ, IsLUB ((fun d ↦ Δ h d) '' Dset) M → M0 ≤ M

theorem isMinimaxRobust_iff (Δ : H → D → ℝ) (Hset : Set H) (Dset : Set D) (h0 : H) :
    IsMinimaxRobust Δ Hset Dset h0 ↔
      h0 ∈ Hset ∧ ∃ M0 : ℝ, IsGreatest ((fun d ↦ Δ h0 d) '' Dset) M0 ∧
        ∀ h ∈ Hset, ∀ M : ℝ, IsLUB ((fun d ↦ Δ h d) '' Dset) M → M0 ≤ M := by rfl

/-- Equivalence between `IsMinimaxRobust` and `sSup` minimax optimality when `Dset` is nonempty,
`Δ h0` attains its maximum on `Dset`, and every `h ∈ Hset` has bounded error over `Dset`. -/
theorem isMinimaxRobust_iff_sSup (Δ : H → D → ℝ) (Hset : Set H) (Dset : Set D) (h0 : H)
    (hne : Dset.Nonempty) (hmax0 : ∃ d0 ∈ Dset, ∀ d ∈ Dset, Δ h0 d ≤ Δ h0 d0)
    (hbdd : ∀ h ∈ Hset, BddAbove ((fun d ↦ Δ h d) '' Dset)) :
    IsMinimaxRobust Δ Hset Dset h0 ↔
      h0 ∈ Hset ∧ ∀ h ∈ Hset,
        sSup ((fun d ↦ Δ h0 d) '' Dset) ≤ sSup ((fun d ↦ Δ h d) '' Dset) := by
  refine ⟨fun ⟨hh0, M0, hM0, hle⟩ ↦ ⟨hh0, fun k hk ↦ ?_⟩, fun ⟨hh0, hle⟩ ↦ ⟨hh0, ?_⟩⟩
  · rw [hM0.csSup_eq]
    exact hle k hk _ (isLUB_csSup (hne.image _) (hbdd k hk))
  · obtain ⟨d0, hd0, hmax⟩ := hmax0
    have hG : IsGreatest ((fun d ↦ Δ h0 d) '' Dset) (Δ h0 d0) :=
      ⟨⟨d0, hd0, rfl⟩, by rintro _ ⟨d, hd, rfl⟩; exact hmax d hd⟩
    refine ⟨Δ h0 d0, hG, fun k hk M hM ↦ ?_⟩
    rw [← hG.csSup_eq, ← hM.csSup_eq (hne.image _)]
    exact hle k hk

/-- For `h0 ∈ Hset` and `d0 ∈ Dset`, Mathlib's `IsSaddlePointOn Hset Dset Δ h0 d0` is equivalent to
the two-sided saddle-point inequalities `Δ h0 d ≤ Δ h0 d0 ≤ Δ h d0`. -/
theorem isSaddlePointOn_iff_min_max {Δ : H → D → ℝ} {Hset : Set H} {Dset : Set D}
    {h0 : H} {d0 : D} (hh0 : h0 ∈ Hset) (hd0 : d0 ∈ Dset) :
    IsSaddlePointOn Hset Dset Δ h0 d0 ↔
      (∀ h ∈ Hset, Δ h0 d0 ≤ Δ h d0) ∧ (∀ d ∈ Dset, Δ h0 d ≤ Δ h0 d0) :=
  ⟨fun hs ↦ ⟨fun h hh ↦ hs h hh d0 hd0, fun d hd ↦ hs h0 hh0 d hd⟩,
    fun ⟨hmin, hmax⟩ h hh d hd ↦ (hmax d hd).trans (hmin h hh)⟩

/-- A saddle point `(h0, d0) ∈ Hset × Dset` yields minimax-robustness of `h0`, and least
favorability of `d0` whenever `hOpt` achieves error `≤ Δ h0 d` across `Dset` with
`Δ (hOpt d0) d0 = Δ h0 d0`. -/
theorem isLeastFavorable_and_isMinimaxRobust_of_isSaddlePointOn {Δ : H → D → ℝ}
    {Hset : Set H} {Dset : Set D} {hOpt : D → H} {h0 : H} {d0 : D}
    (hh0 : h0 ∈ Hset) (hd0 : d0 ∈ Dset) (hsaddle : IsSaddlePointOn Hset Dset Δ h0 d0)
    (heq : Δ (hOpt d0) d0 = Δ h0 d0) (hopt : ∀ d ∈ Dset, Δ (hOpt d) d ≤ Δ h0 d) :
    IsLeastFavorable Δ hOpt Dset d0 ∧ IsMinimaxRobust Δ Hset Dset h0 := by
  obtain ⟨hmin, hmax⟩ := (isSaddlePointOn_iff_min_max hh0 hd0).mp hsaddle
  exact ⟨⟨hd0, fun d hd ↦ (hopt d hd).trans ((hmax d hd).trans_eq heq.symm)⟩, hh0, Δ h0 d0,
    ⟨⟨d0, hd0, rfl⟩, by rintro _ ⟨d, hd, rfl⟩; exact hmax d hd⟩,
    fun h hh M hM ↦ (hmin h hh).trans (hM.1 ⟨d0, hd0, rfl⟩)⟩

/-- Convex-class directional-limit envelope theorem: on a convex class `Dset`, a least-favorable
`d0` with affine fixed-characteristic error along `(1 - t) • d0 + t • d` and right-continuous
optimal-characteristic error yields `IsSaddlePointOn` and `IsMinimaxRobust` for `hOpt d0`. -/
theorem isSaddlePointOn_of_isLeastFavorable_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Δ : H → E → ℝ) (Hset : Set H) (Dset : Set E) (hOpt : E → H) {d0 : E}
    (hconv : Convex ℝ Dset) (hlf : IsLeastFavorable Δ hOpt Dset d0)
    (hh0 : hOpt d0 ∈ Hset) (hmin0 : ∀ h ∈ Hset, Δ (hOpt d0) d0 ≤ Δ h d0)
    (haff : ∀ d ∈ Dset, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      Δ (hOpt ((1 - t) • d0 + t • d)) ((1 - t) • d0 + t • d) =
        (1 - t) * Δ (hOpt ((1 - t) • d0 + t • d)) d0 +
          t * Δ (hOpt ((1 - t) • d0 + t • d)) d)
    (hlow : ∀ d ∈ Dset, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      Δ (hOpt d0) d0 ≤ Δ (hOpt ((1 - t) • d0 + t • d)) d0)
    (hcont : ∀ d ∈ Dset,
      Tendsto (fun t : ℝ ↦ Δ (hOpt ((1 - t) • d0 + t • d)) d) (𝓝[>] 0)
        (𝓝 (Δ (hOpt d0) d))) :
    IsSaddlePointOn Hset Dset Δ (hOpt d0) d0 ∧ IsMinimaxRobust Δ Hset Dset (hOpt d0) := by
  have hmax : ∀ d ∈ Dset, Δ (hOpt d0) d ≤ Δ (hOpt d0) d0 := fun d hd ↦ by
    refine le_of_tendsto (hcont d hd) ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    have hmem := hconv hlf.1 hd (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have h1 := hlf.2 _ hmem
    rw [haff d hd t ht] at h1
    nlinarith [hlow d hd t ht, ht.1, ht.2]
  exact ⟨(isSaddlePointOn_iff_min_max hh0 hlf.1).mpr ⟨hmin0, hmax⟩, hh0, Δ (hOpt d0) d0,
    ⟨⟨d0, hlf.1, rfl⟩, by rintro _ ⟨d, hd, rfl⟩; exact hmax d hd⟩,
    fun h hh M hM ↦ (hmin0 h hh).trans (hM.1 ⟨d0, hlf.1, rfl⟩)⟩

end MinimaxGameTheory

/-! ### 2. Subdifferential and Lagrange Multiplier Sufficiency -/

section Subdifferential

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Membership of a linear functional `Λ` in the subdifferential of `F + δ(· | Dset)` at `d0`. -/
def inSubdifferentialOn (F : E → ℝ) (Dset : Set E) (d0 : E) (Λ : E →ₗ[ℝ] ℝ) : Prop :=
  d0 ∈ Dset ∧ ∀ d ∈ Dset, Λ (d - d0) ≤ F d - F d0

theorem inSubdifferentialOn_iff (F : E → ℝ) (Dset : Set E) (d0 : E) (Λ : E →ₗ[ℝ] ℝ) :
    inSubdifferentialOn F Dset d0 Λ ↔
      d0 ∈ Dset ∧ ∀ d ∈ Dset, Λ (d - d0) ≤ F d - F d0 := by rfl

/-- Constrained maximization of `L` over `Dset` is equivalent to `0` lying in the subdifferential of
`-L + δ(· | Dset)` at `d0`. -/
theorem zero_mem_subdifferential_neg_iff (L : E → ℝ) (Dset : Set E) (d0 : E) :
    inSubdifferentialOn (fun d ↦ -L d) Dset d0 0 ↔ d0 ∈ Dset ∧ ∀ d ∈ Dset, L d ≤ L d0 := by
  simp only [inSubdifferentialOn_iff, LinearMap.zero_apply, sub_neg_eq_add]
  exact and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Lagrange multiplier sufficient condition for subdifferential optimality: if `L d - L d0` is
majorized on `Dset` by `M d - M d0` and `d0` maximizes `M` on `Dset`, then `0` lies in the
subdifferential of `-L + δ(· | Dset)` at `d0` and `d0` maximizes `L` on `Dset`. -/
theorem subdifferential_lagrange_sufficient (L M : E → ℝ) (Dset : Set E) {d0 : E}
    (hd0 : d0 ∈ Dset) (hLM : ∀ d ∈ Dset, L d - L d0 ≤ M d - M d0)
    (hM : ∀ d ∈ Dset, M d ≤ M d0) :
    inSubdifferentialOn (fun d ↦ -L d) Dset d0 0 ∧ ∀ d ∈ Dset, L d ≤ L d0 := by
  have hmax : ∀ d ∈ Dset, L d ≤ L d0 := fun d hd ↦ by linarith [hLM d hd, hM d hd]
  exact ⟨(zero_mem_subdifferential_neg_iff L Dset d0).mpr ⟨hd0, hmax⟩, hmax⟩

end Subdifferential

/-! ### 3. Concrete Lemma 5.1: Operator-Form Least-Favorable Characterization -/

/-- Operator-form infinite-horizon prediction MSE objective
`Re (⟨b - T_τ a^τ, c⟩ + ⟨Q a, a⟩)` of Lemma 5.1. -/
def operatorObjective {ι : Type*} (d τ : ℕ) (b_seq a_seq a_tau : ℕ → HVec ι)
    (f g pInv : ℝ → HOp ι) (c_seq : ℕ → HVec ι) : ℝ :=
  (seqPairing (fun l ↦ b_seq l - ∑' j : ℕ, tBlock d τ g pInv l j (a_tau j)) c_seq +
    seqPairing (fun l ↦ ∑' j : ℕ, qBlock d f g pInv l j (a_seq j)) a_seq).re

theorem operatorObjective_def {ι : Type*} (d τ : ℕ) (b_seq a_seq a_tau : ℕ → HVec ι)
    (f g pInv : ℝ → HOp ι) (c_seq : ℕ → HVec ι) :
    operatorObjective d τ b_seq a_seq a_tau f g pInv c_seq =
      (seqPairing (fun l ↦ b_seq l - ∑' j : ℕ, tBlock d τ g pInv l j (a_tau j)) c_seq +
        seqPairing (fun l ↦ ∑' j : ℕ, qBlock d f g pInv l j (a_seq j)) a_seq).re := by rfl

/-- Concrete Lemma 5.1: over a product class `Df ×ˢ Dg`, `(f0, g0)` is least favorable for the
infinite-horizon optimal spectral characteristic assignment `hOpt` if and only if `(f0, g0)`
maximizes the Fourier-block `operatorObjective` over `Df ×ˢ Dg`. -/
theorem lemma_5_1_leastFavorable_operator {ι : Type*} {d τ : ℕ} (hτ : 0 < τ)
    {B A A_tau : ℝ → HVec ι} {b_seq a_seq a_tau : ℕ → HVec ι}
    {Df Dg : Set (ℝ → HOp ι)}
    {pInvOf : (ℝ → HOp ι) × (ℝ → HOp ι) → ℝ → HOp ι}
    {cSeqOf : (ℝ → HOp ι) × (ℝ → HOp ι) → ℕ → HVec ι}
    (ha_sum : Summable fun j ↦ ‖a_seq j‖)
    (hc_sum : ∀ fg ∈ Df ×ˢ Dg, Summable fun j ↦ ‖cSeqOf fg j‖)
    (hA_ser : A = trigSeries a_seq)
    (hspec : ∀ fg ∈ Df ×ˢ Dg, ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (fg.1 ω).IsPositive ∧ (fg.2 ω).IsPositive ∧
      pInvOf fg ω ∘L combinedDensity d fg.1 fg.2 ω = 1 ∧
      combinedDensity d fg.1 fg.2 ω ∘L pInvOf fg ω = 1)
    (hA : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      A_tau ω = (1 - cexp (I * ω * τ)) ^ d • A ω)
    (hP_int : ∀ fg ∈ Df ×ˢ Dg,
      IntervalIntegrable (fun ω ↦ ((incWeight d τ ω)⁻¹ : ℂ) • pInvOf fg ω)
        volume (-Real.pi) Real.pi)
    (hQ_int : ∀ fg ∈ Df ×ˢ Dg,
      IntervalIntegrable (fun ω ↦ fg.1 ω ∘L pInvOf fg ω ∘L fg.2 ω) volume (-Real.pi) Real.pi)
    (hsolve : ∀ fg ∈ Df ×ˢ Dg, ∀ l : ℕ,
      b_seq l - ∑' j : ℕ, tBlock d τ fg.2 (pInvOf fg) l j (a_tau j) =
        ∑' j : ℕ, pBlock d τ (pInvOf fg) l j (cSeqOf fg j))
    (f0 g0 : ℝ → HOp ι) :
    let hOpt := fun fg : (ℝ → HOp ι) × (ℝ → HOp ι) ↦
      optimalSpectralChar d τ fg.2 (pInvOf fg) B A_tau (trigSeries (cSeqOf fg))
    IsLeastFavorable (fun h fg ↦ predictionMSE d τ fg.1 fg.2 B A h) hOpt (Df ×ˢ Dg) (f0, g0) ↔
      (f0, g0) ∈ Df ×ˢ Dg ∧ ∀ fg ∈ Df ×ˢ Dg,
        operatorObjective d τ b_seq a_seq a_tau fg.1 fg.2 (pInvOf fg) (cSeqOf fg) ≤
          operatorObjective d τ b_seq a_seq a_tau f0 g0 (pInvOf (f0, g0)) (cSeqOf (f0, g0)) := by
  intro hOpt
  have herr : ∀ fg ∈ Df ×ˢ Dg,
      predictionMSE d τ fg.1 fg.2 B A (hOpt fg) =
        operatorObjective d τ b_seq a_seq a_tau fg.1 fg.2 (pInvOf fg) (cSeqOf fg) :=
    fun fg hfg ↦ theorem_3_1_mse_operator_eq hτ ha_sum (hc_sum fg hfg) hA_ser rfl
      (hspec fg hfg) hA (hP_int fg hfg) (hQ_int fg hfg) (hsolve fg hfg)
  rw [isLeastFavorable_iff]
  exact ⟨fun ⟨hm, hle⟩ ↦ ⟨hm, fun fg hfg ↦ by simpa only [herr fg hfg, herr _ hm] using hle fg hfg⟩,
    fun ⟨hm, hle⟩ ↦ ⟨hm, fun fg hfg ↦ by simpa only [herr fg hfg, herr _ hm] using hle fg hfg⟩⟩

/-- Saddle-point and minimax-robustness criterion for `optimalSpectralChar` on any density class
`Dset`: if `(f0, g0) ∈ Dset` satisfies the infinite-horizon optimality conditions, `h0` lies in
`admissibleCharSet d τ B A Dset`, and `(f0, g0)` maximizes `fg ↦ predictionMSE d τ fg.1 fg.2 B A h0`
on `Dset`, then `(h0, (f0, g0))` is a saddle point and `h0` is minimax-robust. -/
theorem saddlePoint_and_minimaxRobust_of_optimalSpectralChar {ι : Type*} {d τ : ℕ} (hτ : 0 < τ)
    {f0 g0 p0Inv : ℝ → HOp ι} {B A A_tau C_tau : ℝ → HVec ι}
    {a_seq b_seq a_tau c0_seq : ℕ → HVec ι}
    {Dset : Set ((ℝ → HOp ι) × (ℝ → HOp ι))}
    (hd0 : (f0, g0) ∈ Dset)
    (ha_sum : Summable fun j ↦ ‖a_seq j‖) (hb_sum : Summable fun j ↦ ‖b_seq j‖)
    (hat_sum : Summable fun j ↦ ‖a_tau j‖) (hc0_sum : Summable fun j ↦ ‖c0_seq j‖)
    (hA_ser : A = trigSeries a_seq) (hB_ser : B = trigSeries b_seq)
    (hAtau_ser : A_tau = trigSeries a_tau) (hC_ser : C_tau = trigSeries c0_seq)
    (hspec0 : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (f0 ω).IsPositive ∧ (g0 ω).IsPositive ∧
      p0Inv ω ∘L combinedDensity d f0 g0 ω = 1 ∧ combinedDensity d f0 g0 ω ∘L p0Inv ω = 1)
    (hA : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      A_tau ω = (1 - cexp (I * ω * τ)) ^ d • A ω)
    (hP0_int : IntervalIntegrable (fun ω ↦ ((incWeight d τ ω)⁻¹ : ℂ) • p0Inv ω)
      volume (-Real.pi) Real.pi)
    (hT0_int : IntervalIntegrable (fun ω ↦ ((incWeight d τ ω)⁻¹ : ℂ) • (g0 ω ∘L p0Inv ω))
      volume (-Real.pi) Real.pi)
    (hQ0_int : IntervalIntegrable (fun ω ↦ f0 ω ∘L p0Inv ω ∘L g0 ω) volume (-Real.pi) Real.pi)
    (hsolve0 : ∀ l : ℕ, b_seq l - ∑' j : ℕ, tBlock d τ g0 p0Inv l j (a_tau j) =
      ∑' j : ℕ, pBlock d τ p0Inv l j (c0_seq j))
    (hh0_adm : optimalSpectralChar d τ g0 p0Inv B A_tau C_tau ∈ admissibleCharSet d τ B A Dset)
    (hmax : ∀ fg ∈ Dset,
      predictionMSE d τ fg.1 fg.2 B A (optimalSpectralChar d τ g0 p0Inv B A_tau C_tau) ≤
        predictionMSE d τ f0 g0 B A (optimalSpectralChar d τ g0 p0Inv B A_tau C_tau)) :
    let h0 := optimalSpectralChar d τ g0 p0Inv B A_tau C_tau
    let Δ := fun (h : ℝ → HVec ι) (fg : (ℝ → HOp ι) × (ℝ → HOp ι)) ↦
      predictionMSE d τ fg.1 fg.2 B A h
    IsSaddlePointOn (admissibleCharSet d τ B A Dset) Dset Δ h0 (f0, g0) ∧
      IsMinimaxRobust Δ (admissibleCharSet d τ B A Dset) Dset h0 := by
  intro h0 Δ
  have hmin : ∀ h ∈ admissibleCharSet d τ B A Dset, Δ h0 (f0, g0) ≤ Δ h (f0, g0) := by
    intro h hh
    rw [mem_admissibleCharSet_iff] at hh
    exact theorem_3_1_pythagorean_optimality hτ ha_sum hb_sum hat_sum hc0_sum
      hA_ser hB_ser hAtau_ser hC_ser hspec0 hA hP0_int hT0_int hQ0_int hsolve0
      hh.1 (hh.2 (f0, g0) hd0)
  have hsaddle : IsSaddlePointOn (admissibleCharSet d τ B A Dset) Dset Δ h0 (f0, g0) :=
    (isSaddlePointOn_iff_min_max hh0_adm hd0).mpr ⟨hmin, hmax⟩
  refine ⟨hsaddle, hh0_adm, Δ h0 (f0, g0),
    ⟨⟨(f0, g0), hd0, rfl⟩, by rintro _ ⟨fg, hfg, rfl⟩; exact hmax fg hfg⟩,
    fun h hh M hM ↦ (hmin h hh).trans (hM.1 ⟨(f0, g0), hd0, rfl⟩)⟩

/-- Companion to Lemma 5.1: when every `fg ∈ Df ×ˢ Dg` admits a Wiener-Hopf solution, admissibility
of `hOpt (f0, g0)` in `admissibleCharSet d τ B A (Df ×ˢ Dg)` and maximization of the
fixed-characteristic `predictionMSE` at `hOpt (f0, g0)` yield `IsSaddlePointOn`, `IsLeastFavorable`,
and `IsMinimaxRobust`. -/
theorem lemma_5_1_saddlePoint_and_minimaxRobust {ι : Type*} {d τ : ℕ} (hτ : 0 < τ)
    {B A A_tau : ℝ → HVec ι} {b_seq a_seq a_tau : ℕ → HVec ι}
    {Df Dg : Set (ℝ → HOp ι)}
    {pInvOf : (ℝ → HOp ι) × (ℝ → HOp ι) → ℝ → HOp ι}
    {cSeqOf : (ℝ → HOp ι) × (ℝ → HOp ι) → ℕ → HVec ι}
    {f0 g0 : ℝ → HOp ι} (hfg0 : (f0, g0) ∈ Df ×ˢ Dg)
    (ha_sum : Summable fun j ↦ ‖a_seq j‖) (hb_sum : Summable fun j ↦ ‖b_seq j‖)
    (hat_sum : Summable fun j ↦ ‖a_tau j‖)
    (hc_sum : ∀ fg ∈ Df ×ˢ Dg, Summable fun j ↦ ‖cSeqOf fg j‖)
    (hA_ser : A = trigSeries a_seq) (hB_ser : B = trigSeries b_seq)
    (hAtau_ser : A_tau = trigSeries a_tau)
    (hspec : ∀ fg ∈ Df ×ˢ Dg, ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (fg.1 ω).IsPositive ∧ (fg.2 ω).IsPositive ∧
      pInvOf fg ω ∘L combinedDensity d fg.1 fg.2 ω = 1 ∧
      combinedDensity d fg.1 fg.2 ω ∘L pInvOf fg ω = 1)
    (hA : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      A_tau ω = (1 - cexp (I * ω * τ)) ^ d • A ω)
    (hP_int : ∀ fg ∈ Df ×ˢ Dg,
      IntervalIntegrable (fun ω ↦ ((incWeight d τ ω)⁻¹ : ℂ) • pInvOf fg ω)
        volume (-Real.pi) Real.pi)
    (hT_int : ∀ fg ∈ Df ×ˢ Dg,
      IntervalIntegrable (fun ω ↦ ((incWeight d τ ω)⁻¹ : ℂ) • (fg.2 ω ∘L pInvOf fg ω))
        volume (-Real.pi) Real.pi)
    (hQ_int : ∀ fg ∈ Df ×ˢ Dg,
      IntervalIntegrable (fun ω ↦ fg.1 ω ∘L pInvOf fg ω ∘L fg.2 ω) volume (-Real.pi) Real.pi)
    (hsolve : ∀ fg ∈ Df ×ˢ Dg, ∀ l : ℕ,
      b_seq l - ∑' j : ℕ, tBlock d τ fg.2 (pInvOf fg) l j (a_tau j) =
        ∑' j : ℕ, pBlock d τ (pInvOf fg) l j (cSeqOf fg j))
    (hh0_adm : optimalSpectralChar d τ g0 (pInvOf (f0, g0)) B A_tau
      (trigSeries (cSeqOf (f0, g0))) ∈ admissibleCharSet d τ B A (Df ×ˢ Dg))
    (hmax : ∀ fg ∈ Df ×ˢ Dg,
      predictionMSE d τ fg.1 fg.2 B A
        (optimalSpectralChar d τ g0 (pInvOf (f0, g0)) B A_tau (trigSeries (cSeqOf (f0, g0)))) ≤
      predictionMSE d τ f0 g0 B A
        (optimalSpectralChar d τ g0 (pInvOf (f0, g0)) B A_tau (trigSeries (cSeqOf (f0, g0))))) :
    let hOpt := fun fg : (ℝ → HOp ι) × (ℝ → HOp ι) ↦
      optimalSpectralChar d τ fg.2 (pInvOf fg) B A_tau (trigSeries (cSeqOf fg))
    let Δ := fun (h : ℝ → HVec ι) (fg : (ℝ → HOp ι) × (ℝ → HOp ι)) ↦
      predictionMSE d τ fg.1 fg.2 B A h
    IsSaddlePointOn (admissibleCharSet d τ B A (Df ×ˢ Dg)) (Df ×ˢ Dg) Δ (hOpt (f0, g0)) (f0, g0) ∧
      IsLeastFavorable Δ hOpt (Df ×ˢ Dg) (f0, g0) ∧
      IsMinimaxRobust Δ (admissibleCharSet d τ B A (Df ×ˢ Dg)) (Df ×ˢ Dg) (hOpt (f0, g0)) := by
  intro hOpt Δ
  obtain ⟨hsaddle, hrob⟩ := saddlePoint_and_minimaxRobust_of_optimalSpectralChar hτ hfg0
    ha_sum hb_sum hat_sum (hc_sum (f0, g0) hfg0) hA_ser hB_ser hAtau_ser rfl
    (hspec (f0, g0) hfg0) hA (hP_int (f0, g0) hfg0) (hT_int (f0, g0) hfg0)
    (hQ_int (f0, g0) hfg0) (hsolve (f0, g0) hfg0) hh0_adm hmax
  have hh0_mem := mem_admissibleCharSet_iff.mp hh0_adm
  have hopt_le : ∀ fg ∈ Df ×ˢ Dg, Δ (hOpt fg) fg ≤ Δ (hOpt (f0, g0)) fg :=
    fun fg hfg ↦ theorem_3_1_pythagorean_optimality hτ ha_sum hb_sum hat_sum (hc_sum fg hfg)
      hA_ser hB_ser hAtau_ser rfl (hspec fg hfg) hA (hP_int fg hfg) (hT_int fg hfg)
      (hQ_int fg hfg) (hsolve fg hfg) hh0_mem.1 (hh0_mem.2 fg hfg)
  have hlf := (isLeastFavorable_and_isMinimaxRobust_of_isSaddlePointOn
    hh0_adm hfg0 hsaddle rfl hopt_le).1
  exact ⟨hsaddle, hlf, hrob⟩

/-! ### 4. Linear Spectral Error Functionals and Concrete Bridge to `predictionMSE` -/

/-- Weighted linear spectral error functional for the signal density `f`. -/
def linearErrorF {ι : Type*} (w : ℝ → ℝ) (u_f : ℝ → HVec ι) (f : ℝ → HOp ι) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
    w lam * (spectralPairing (f lam) (u_f lam) (u_f lam)).re

theorem linearErrorF_def {ι : Type*} (w : ℝ → ℝ) (u_f : ℝ → HVec ι) (f : ℝ → HOp ι) :
    linearErrorF w u_f f =
      (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
        w lam * (spectralPairing (f lam) (u_f lam) (u_f lam)).re := by rfl

/-- Linear spectral error functional for the noise density `g`. -/
def linearErrorG {ι : Type*} (u_g : ℝ → HVec ι) (g : ℝ → HOp ι) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
    (spectralPairing (g lam) (u_g lam) (u_g lam)).re

theorem linearErrorG_def {ι : Type*} (u_g : ℝ → HVec ι) (g : ℝ → HOp ι) :
    linearErrorG u_g g =
      (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
        (spectralPairing (g lam) (u_g lam) (u_g lam)).re := by rfl

private lemma neg_pi_le_pi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]

private lemma clm_comp_one {ι : Type*} (M : HOp ι) : M ∘L 1 = M := by ext1 v; simp
private lemma clm_one_comp {ι : Type*} (M : HOp ι) : 1 ∘L M = M := by ext1 v; simp

theorem linearErrorF_congr_ae {ι : Type*} (w : ℝ → ℝ) {u₁ u₂ : ℝ → HVec ι} (f : ℝ → HOp ι)
    (hu : ∀ᵐ lam ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), u₁ lam = u₂ lam) :
    linearErrorF w u₁ f = linearErrorF w u₂ f := by
  rw [linearErrorF_def, linearErrorF_def]; congr 1
  refine intervalIntegral.integral_congr_ae_restrict ?_
  rw [Set.uIoc_of_le neg_pi_le_pi]
  filter_upwards [hu] with lam hlam
  rw [hlam]

theorem linearErrorG_congr_ae {ι : Type*} {u₁ u₂ : ℝ → HVec ι} (g : ℝ → HOp ι)
    (hu : ∀ᵐ lam ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), u₁ lam = u₂ lam) :
    linearErrorG u₁ g = linearErrorG u₂ g := by
  rw [linearErrorG_def, linearErrorG_def]; congr 1
  refine intervalIntegral.integral_congr_ae_restrict ?_
  rw [Set.uIoc_of_le neg_pi_le_pi]
  filter_upwards [hu] with lam hlam
  rw [hlam]

@[simp] theorem linearErrorG_neg {ι : Type*} (u_g : ℝ → HVec ι) (g : ℝ → HOp ι) :
    linearErrorG (fun lam ↦ -u_g lam) g = linearErrorG u_g g := by
  rw [linearErrorG_def, linearErrorG_def]; congr 1
  refine intervalIntegral.integral_congr fun lam _ ↦ ?_
  rw [← neg_one_smul ℂ (u_g lam), spectralPairing_smul_left, spectralPairing_smul_right]
  simp

/-- Any left inverse `pInv ω` of `combinedDensity d f g ω` at positive `f ω, g ω` is
self-adjoint. -/
theorem isSelfAdjoint_of_left_inv_combinedDensity {ι : Type*} {d : ℕ} {f g pInv : ℝ → HOp ι}
    {ω : ℝ} (hf : (f ω).IsPositive) (hg : (g ω).IsPositive)
    (hpL : pInv ω ∘L combinedDensity d f g ω = 1) : IsSelfAdjoint (pInv ω) := by
  have hp_sa : (combinedDensity d f g ω).adjoint = combinedDensity d f g ω := by
    rw [combinedDensity_def, map_add, map_smulₛₗ,
      ContinuousLinearMap.isSelfAdjoint_iff'.mp hf.isSelfAdjoint,
      ContinuousLinearMap.isSelfAdjoint_iff'.mp hg.isSelfAdjoint,
      show (starRingEnd ℂ) ((ω : ℂ) ^ (2 * d)) = (ω : ℂ) ^ (2 * d) by
        rw [← ofReal_pow, conj_ofReal]]
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  calc (pInv ω).adjoint = 1 ∘L (pInv ω).adjoint := (clm_one_comp _).symm
    _ = (pInv ω ∘L combinedDensity d f g ω) ∘L (pInv ω).adjoint := by rw [hpL]
    _ = pInv ω ∘L (pInv ω ∘L combinedDensity d f g ω).adjoint := by
        rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.adjoint_comp, hp_sa]
    _ = pInv ω := by rw [hpL, ContinuousLinearMap.adjoint_one, clm_comp_one]

private lemma spectralPairing_unfactored_re {ι : Type*} (w : ℝ) (p0Inv M : HOp ι)
    (C : HVec ι) (hsa : IsSelfAdjoint p0Inv) :
    (spectralPairing M ((w⁻¹ : ℂ) • transposeOp p0Inv C) ((w⁻¹ : ℂ) • transposeOp p0Inv C)).re =
      w⁻¹ ^ 2 * (spectralPairing (p0Inv ∘L M ∘L p0Inv) C C).re := by
  rw [spectralPairing_smul_left, spectralPairing_smul_right, ← mul_assoc,
    spectralPairing_transposeOp_left, spectralPairing_transposeOp_right_of_isSelfAdjoint hsa,
    ContinuousLinearMap.comp_assoc,
    show (w⁻¹ : ℂ) * star (w⁻¹ : ℂ) = ((w⁻¹ ^ 2 : ℝ) : ℂ) by simp [sq],
    re_ofReal_mul]

/-- Unfactored realization of `linearErrorF` via `u_f(λ) = w(λ)⁻¹ p⁰(λ)⁻¹ᵀ C^{f0}(λ)`. -/
theorem linearErrorF_unfactored_eq {ι : Type*} (w : ℝ → ℝ) (p0Inv : ℝ → HOp ι)
    (C_f0 : ℝ → HVec ι) (f : ℝ → HOp ι)
    (hsa : ∀ᵐ lam ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), IsSelfAdjoint (p0Inv lam)) :
    linearErrorF w (fun lam ↦ ((w lam)⁻¹ : ℂ) • transposeOp (p0Inv lam) (C_f0 lam)) f =
      (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, (w lam)⁻¹ *
        (spectralPairing (p0Inv lam ∘L f lam ∘L p0Inv lam) (C_f0 lam) (C_f0 lam)).re := by
  rw [linearErrorF_def]; congr 1
  refine intervalIntegral.integral_congr_ae_restrict ?_
  rw [Set.uIoc_of_le neg_pi_le_pi]
  filter_upwards [hsa] with lam hlam
  rw [spectralPairing_unfactored_re (w lam) (p0Inv lam) (f lam) (C_f0 lam) hlam]
  by_cases hw : w lam = 0
  · simp [hw]
  · field_simp [hw]

/-- Unfactored realization of `linearErrorG` via `u_g(λ) = w(λ)⁻¹ p⁰(λ)⁻¹ᵀ C^{g0}(λ)`. -/
theorem linearErrorG_unfactored_eq {ι : Type*} (w : ℝ → ℝ) (p0Inv : ℝ → HOp ι)
    (C_g0 : ℝ → HVec ι) (g : ℝ → HOp ι)
    (hsa : ∀ᵐ lam ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), IsSelfAdjoint (p0Inv lam)) :
    linearErrorG (fun lam ↦ ((w lam)⁻¹ : ℂ) • transposeOp (p0Inv lam) (C_g0 lam)) g =
      (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, (w lam)⁻¹ ^ 2 *
        (spectralPairing (p0Inv lam ∘L g lam ∘L p0Inv lam) (C_g0 lam) (C_g0 lam)).re := by
  rw [linearErrorG_def]; congr 1
  refine intervalIntegral.integral_congr_ae_restrict ?_
  rw [Set.uIoc_of_le neg_pi_le_pi]
  filter_upwards [hsa] with lam hlam
  exact spectralPairing_unfactored_re (w lam) (p0Inv lam) (g lam) (C_g0 lam) hlam

/-- Factored realization of `linearErrorF` via `u_f(λ) = Ψ⁰(λ)ᵀ r⁰_{τ,f}(λ)`. -/
theorem linearErrorF_factored_eq {ι : Type*} (w : ℝ → ℝ) (Psi0 : ℝ → HOp ι)
    (r_f0 : ℝ → HVec ι) (f : ℝ → HOp ι) :
    linearErrorF w (fun lam ↦ transposeOp (Psi0 lam) (r_f0 lam)) f =
      (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, w lam *
        (spectralPairing (Psi0 lam ∘L f lam ∘L (Psi0 lam).adjoint) (r_f0 lam) (r_f0 lam)).re := by
  rw [linearErrorF_def]; congr 1
  refine intervalIntegral.integral_congr fun lam _ ↦ ?_
  rw [spectralPairing_def, spectralPairing_def, transposeOp_apply, conjVec_conjVec,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_left]

/-- Factored realization of `linearErrorG` via `u_g(λ) = Ψ⁰(λ)ᵀ r⁰_{τ,g}(λ)`. -/
theorem linearErrorG_factored_eq {ι : Type*} (Psi0 : ℝ → HOp ι)
    (r_g0 : ℝ → HVec ι) (g : ℝ → HOp ι) :
    linearErrorG (fun lam ↦ transposeOp (Psi0 lam) (r_g0 lam)) g =
      (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
        (spectralPairing (Psi0 lam ∘L g lam ∘L (Psi0 lam).adjoint) (r_g0 lam) (r_g0 lam)).re := by
  rw [linearErrorG_def]; congr 1
  refine intervalIntegral.integral_congr fun lam _ ↦ ?_
  rw [spectralPairing_def, spectralPairing_def, transposeOp_apply, conjVec_conjVec,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_left]

/-- Exact match between unfactored `w⁻¹ p⁰⁻¹ᵀ (\overline{Θ⁰} r⁰)` and factored `Ψ⁰ᵀ r⁰` under
canonical factorization `w⁻¹ p⁰⁻¹ = Ψ⁰* Ψ⁰` and `Ψ⁰ Θ⁰ = 1`. -/
theorem unfactored_eq_factored_u {ι : Type*} (w : ℝ) (p0Inv Psi0 Theta0 : HOp ι)
    (r0 : HVec ι) (hfact : (w⁻¹ : ℂ) • p0Inv = Psi0.adjoint ∘L Psi0)
    (hinv : Psi0 ∘L Theta0 = 1) :
    (w⁻¹ : ℂ) • transposeOp p0Inv (conjOp Theta0 r0) = transposeOp Psi0 r0 := by
  rw [← smul_apply, ← transposeOp_smul, hfact, transposeOp_comp,
    ContinuousLinearMap.comp_apply, transposeOp_adjoint,
    ← ContinuousLinearMap.comp_apply (conjOp Psi0), ← conjOp_comp, hinv, conjOp_one,
    one_apply_eq_self]

section OptimalLinearErrorBridge

private lemma sub_cexp_ne_zero {τ : ℕ} {ω : ℝ} (h : cexp (I * ω * τ) ≠ 1) :
    (1 : ℂ) - cexp (I * ω * τ) ≠ 0 := sub_ne_zero.mpr h.symm

private lemma sub_cexp_neg_ne_zero {τ : ℕ} {ω : ℝ} (h : cexp (I * ω * τ) ≠ 1) :
    (1 : ℂ) - cexp (-I * ω * τ) ≠ 0 := by
  rw [show (1 : ℂ) - cexp (-I * ω * τ) = starRingEnd ℂ ((1 : ℂ) - cexp (I * ω * τ)) by
    simp [← exp_conj]]
  exact star_ne_zero.mpr (sub_cexp_ne_zero h)

private lemma mul_I_neg_I_pow (d : ℕ) (ω : ℝ) :
    (I * ω) ^ d * (-I * ω) ^ d = (ω : ℂ) ^ (2 * d) := by
  rw [← mul_pow, show (I * (ω : ℂ)) * (-I * (ω : ℂ)) = (ω : ℂ) ^ 2 by
    calc (I * (ω : ℂ)) * (-I * (ω : ℂ)) = -(I * I) * ((ω : ℂ) * ω) := by ring
      _ = (ω : ℂ) ^ 2 := by simp [sq], ← pow_mul]

private lemma incWeight_inv_coe (d τ : ℕ) (ω : ℝ) :
    ((incWeight d τ ω)⁻¹ : ℂ) = ((I * ω) ^ d * (-I * ω) ^ d) /
      (((1 : ℂ) - cexp (I * ω * τ)) ^ d * (1 - cexp (-I * ω * τ)) ^ d) := by
  rw [incWeight_def, ofReal_div, inv_div, ofReal_pow, ofReal_pow, mul_I_neg_I_pow, ← mul_pow,
    mul_sub_cexp_conj, ← pow_mul]

private lemma invIncFactor_mul_star {d τ : ℕ} {ω : ℝ} (hω : ω ≠ 0) (hexp : cexp (I * ω * τ) ≠ 1) :
    invIncFactor d τ ω * star (invIncFactor d τ ω) = ((incWeight d τ ω)⁻¹ : ℂ) := by
  rw [incWeight_inv_coe, invIncFactor_def]
  simp only [star_def, map_div₀, map_pow, map_mul, map_neg, conj_I, conj_ofReal, neg_neg,
    map_sub, map_one, ← exp_conj, map_natCast, neg_mul]
  have h4 : ((1 : ℂ) - cexp (-(I * ω * τ))) ^ d ≠ 0 := by
    simpa [neg_mul] using pow_ne_zero d (sub_cexp_neg_ne_zero hexp)
  field_simp [pow_ne_zero d (by simp [hω] : -(I * (ω : ℂ)) ≠ 0),
    pow_ne_zero d (by simp [hω] : I * (ω : ℂ) ≠ 0), pow_ne_zero d (sub_cexp_ne_zero hexp), h4]

private lemma invIncFactor_mul_sub {d τ : ℕ} {ω : ℝ} (hexp : cexp (I * ω * τ) ≠ 1) :
    invIncFactor d τ ω * (1 - cexp (I * ω * τ)) ^ d = (-I * ω) ^ d := by
  rw [invIncFactor_def]; exact div_mul_cancel₀ _ (pow_ne_zero _ (sub_cexp_ne_zero hexp))

private lemma pow_I_mul_invIncFactor {d τ : ℕ} {ω : ℝ} (hexp : cexp (I * ω * τ) ≠ 1) :
    (I * ω) ^ d * invIncFactor d τ ω = ((incWeight d τ ω)⁻¹ : ℂ) * (1 - cexp (-I * ω * τ)) ^ d := by
  rw [invIncFactor_def, incWeight_inv_coe, mul_div_assoc', div_mul_eq_mul_div,
    div_eq_div_iff (pow_ne_zero _ (sub_cexp_ne_zero hexp)) (mul_ne_zero
      (pow_ne_zero _ (sub_cexp_ne_zero hexp)) (pow_ne_zero _ (sub_cexp_neg_ne_zero hexp)))]; ring

/-- Pointwise a.e. decomposition on `(-π, π]` of `mseIntegrand` at `optimalSpectralChar` into the
signal and noise quadratic forms defining `linearErrorF` and `linearErrorG`. -/
theorem mseIntegrand_optimal_eq_linearError_ae {ι : Type*} {d τ : ℕ} (hτ : 0 < τ)
    {f0 g0 p0Inv : ℝ → HOp ι} {B A A_tau C_tau : ℝ → HVec ι}
    (hp0InvR : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      combinedDensity d f0 g0 ω ∘L p0Inv ω = 1)
    (hA : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      A_tau ω = (1 - cexp (I * ω * τ)) ^ d • A ω)
    (f g : ℝ → HOp ι) :
    let h0 := optimalSpectralChar d τ g0 p0Inv B A_tau C_tau
    let u_f := fun ω ↦ ((incWeight d τ ω)⁻¹ : ℂ) • transposeOp (p0Inv ω) (cFRes g0 A_tau C_tau ω)
    let u_g := fun ω ↦ ((incWeight d τ ω)⁻¹ : ℂ) • transposeOp (p0Inv ω) (cGRes d τ f0 A C_tau ω)
    ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      mseIntegrand d τ f g B A h0 ω =
        incWeight d τ ω * (spectralPairing (f ω) (u_f ω) (u_f ω)).re +
          (spectralPairing (g ω) (u_g ω) (u_g ω)).re := by
  intro h0 u_f u_g
  filter_upwards [ae_ne_zero_and_cexp_ne_one hτ, hp0InvR, hA] with ω ⟨hω, hexp⟩ hpR hAω
  let v_f := transposeOp (p0Inv ω) (cFRes g0 A_tau C_tau ω)
  have hv1 : incFactor d τ ω • B ω - h0 ω = invIncFactor d τ ω • v_f := by
    simp only [h0, v_f, optimalSpectralChar_def, cFRes_def, sub_sub_cancel]
  have hv2 : (I * ω) ^ d • (incFactor d τ ω • B ω - h0 ω) - A ω = -(u_g ω) := by
    have hA_eq : A ω = transposeOp (p0Inv ω) (transposeOp (combinedDensity d f0 g0 ω) (A ω)) := by
      rw [← ContinuousLinearMap.comp_apply (transposeOp (p0Inv ω)), ← transposeOp_comp, hpR,
        transposeOp_one, one_apply_eq_self]
    have hw : (incWeight d τ ω : ℂ) ≠ 0 := ofReal_ne_zero.mpr (incWeight_ne_zero hω hexp)
    rw [hv1, hA_eq, smul_smul, ← map_smul, ← map_sub]
    dsimp only [u_g, v_f]
    rw [← neg_smul, ← map_smul]; congr 1
    simp only [combinedDensity_def, transposeOp_add, transposeOp_smul,
      add_apply, smul_apply, cFRes_def, cGRes_def,
      smul_add, smul_sub, smul_smul, hAω, map_smul]
    rw [mul_assoc, invIncFactor_mul_sub hexp, mul_I_neg_I_pow, pow_I_mul_invIncFactor hexp,
      show (-((incWeight d τ ω)⁻¹ : ℂ)) * (incWeight d τ ω : ℂ) = -1 by field_simp [hw]]
    module
  have hw_real : incWeight d τ ω ≠ 0 := incWeight_ne_zero hω hexp
  have hf_term : (spectralPairing (f ω) (invIncFactor d τ ω • v_f) (invIncFactor d τ ω • v_f)).re =
      incWeight d τ ω * (spectralPairing (f ω) (u_f ω) (u_f ω)).re := by
    dsimp only [u_f]
    rw [spectralPairing_smul_left, spectralPairing_smul_right, ← mul_assoc,
      invIncFactor_mul_star hω hexp, ← ofReal_inv,
      spectralPairing_smul_left, spectralPairing_smul_right, ← mul_assoc,
      show ((((incWeight d τ ω)⁻¹ : ℝ) : ℂ) * star (((incWeight d τ ω)⁻¹ : ℝ) : ℂ)) =
        (((incWeight d τ ω)⁻¹ ^ 2 : ℝ) : ℂ) by simp [sq],
      re_ofReal_mul, re_ofReal_mul]
    change (incWeight d τ ω)⁻¹ * (spectralPairing (f ω) v_f v_f).re =
      incWeight d τ ω * ((incWeight d τ ω)⁻¹ ^ 2 * (spectralPairing (f ω) v_f v_f).re)
    field_simp [hw_real]
  have hg_term : (spectralPairing (g ω) (-(u_g ω)) (-(u_g ω))).re =
      (spectralPairing (g ω) (u_g ω) (u_g ω)).re := by
    rw [← neg_one_smul ℂ (u_g ω), spectralPairing_smul_left, spectralPairing_smul_right]
    simp
  rw [mseIntegrand_def, hv2, hv1, add_re, hf_term, hg_term]

/-- Integrability of the signal and noise quadratic forms implies `IntervalIntegrable` of
`mseIntegrand` at `optimalSpectralChar`. -/
theorem intervalIntegrable_mseIntegrand_optimal_of_linearError {ι : Type*} {d τ : ℕ} (hτ : 0 < τ)
    {f0 g0 p0Inv : ℝ → HOp ι} {B A A_tau C_tau : ℝ → HVec ι}
    (hp0InvR : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      combinedDensity d f0 g0 ω ∘L p0Inv ω = 1)
    (hA : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      A_tau ω = (1 - cexp (I * ω * τ)) ^ d • A ω)
    {f g : ℝ → HOp ι}
    (hf_int : IntervalIntegrable (fun ω ↦ incWeight d τ ω *
      (spectralPairing (f ω)
        (((incWeight d τ ω)⁻¹ : ℂ) • transposeOp (p0Inv ω) (cFRes g0 A_tau C_tau ω))
        (((incWeight d τ ω)⁻¹ : ℂ) • transposeOp (p0Inv ω) (cFRes g0 A_tau C_tau ω))).re)
      volume (-Real.pi) Real.pi)
    (hg_int : IntervalIntegrable (fun ω ↦
      (spectralPairing (g ω)
        (((incWeight d τ ω)⁻¹ : ℂ) • transposeOp (p0Inv ω) (cGRes d τ f0 A C_tau ω))
        (((incWeight d τ ω)⁻¹ : ℂ) • transposeOp (p0Inv ω) (cGRes d τ f0 A C_tau ω))).re)
      volume (-Real.pi) Real.pi) :
    IntervalIntegrable
      (mseIntegrand d τ f g B A (optimalSpectralChar d τ g0 p0Inv B A_tau C_tau))
      volume (-Real.pi) Real.pi := by
  refine (hf_int.add hg_int).congr_ae ?_
  rw [Set.uIoc_of_le neg_pi_le_pi]
  exact (mseIntegrand_optimal_eq_linearError_ae (B := B) (C_tau := C_tau)
    hτ hp0InvR hA f g).mono fun _ hω ↦ hω.symm

/-- Concrete bridge from `predictionMSE` at `optimalSpectralChar` to `linearErrorF + linearErrorG`
for arbitrary spectral densities `(f, g)`. -/
theorem predictionMSE_optimal_eq_linearError_add {ι : Type*} {d τ : ℕ} (hτ : 0 < τ)
    {f0 g0 p0Inv : ℝ → HOp ι} {B A A_tau C_tau : ℝ → HVec ι}
    (hp0InvR : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      combinedDensity d f0 g0 ω ∘L p0Inv ω = 1)
    (hA : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      A_tau ω = (1 - cexp (I * ω * τ)) ^ d • A ω)
    {f g : ℝ → HOp ι}
    (hf_int : IntervalIntegrable (fun ω ↦ incWeight d τ ω *
      (spectralPairing (f ω)
        (((incWeight d τ ω)⁻¹ : ℂ) • transposeOp (p0Inv ω) (cFRes g0 A_tau C_tau ω))
        (((incWeight d τ ω)⁻¹ : ℂ) • transposeOp (p0Inv ω) (cFRes g0 A_tau C_tau ω))).re)
      volume (-Real.pi) Real.pi)
    (hg_int : IntervalIntegrable (fun ω ↦
      (spectralPairing (g ω)
        (((incWeight d τ ω)⁻¹ : ℂ) • transposeOp (p0Inv ω) (cGRes d τ f0 A C_tau ω))
        (((incWeight d τ ω)⁻¹ : ℂ) • transposeOp (p0Inv ω) (cGRes d τ f0 A C_tau ω))).re)
      volume (-Real.pi) Real.pi) :
    predictionMSE d τ f g B A (optimalSpectralChar d τ g0 p0Inv B A_tau C_tau) =
      linearErrorF (incWeight d τ)
        (fun ω ↦ ((incWeight d τ ω)⁻¹ : ℂ) • transposeOp (p0Inv ω) (cFRes g0 A_tau C_tau ω)) f +
      linearErrorG
        (fun ω ↦ ((incWeight d τ ω)⁻¹ : ℂ) • transposeOp (p0Inv ω) (cGRes d τ f0 A C_tau ω)) g := by
  rw [predictionMSE_def, linearErrorF_def, linearErrorG_def, ← mul_add,
    ← intervalIntegral.integral_add hf_int hg_int]
  congr 1
  refine intervalIntegral.integral_congr_ae_restrict ?_
  rw [Set.uIoc_of_le neg_pi_le_pi]
  exact mseIntegrand_optimal_eq_linearError_ae hτ hp0InvR hA f g

end OptimalLinearErrorBridge

/-! ### 5. Rank-One Operator Positivity and Trace-Pairing Rewrites for KKT Conditions -/

/-- A rank-one outer product `rankOne ℂ u u` on `HVec ι` is self-adjoint. -/
theorem rankOne_self_isSelfAdjoint {ι : Type*} (u : HVec ι) :
    IsSelfAdjoint (rankOne ℂ u u) :=
  ContinuousLinearMap.isSelfAdjoint_iff'.mpr (adjoint_rankOne u u)

/-- A rank-one outer product `rankOne ℂ u u` on `HVec ι` is positive in the Loewner order. -/
theorem rankOne_self_isPositive {ι : Type*} (u : HVec ι) :
    (rankOne ℂ u u).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff_complex]
  intro x
  have hinner : inner ℂ (rankOne ℂ u u x) x = ((‖inner ℂ u x‖ ^ 2 : ℝ) : ℂ) := by
    rw [rankOne_apply, inner_smul_left, mul_comm, mul_conj, normSq_eq_norm_sq]
  rw [hinner, RCLike.re_to_complex, ofReal_re]
  exact ⟨rfl, sq_nonneg _⟩

/-- Trace-pairing representation of `(spectralPairing M u u).re` via `rankOne ℂ (conjVec u)` for
self-adjoint `M`. -/
theorem spectralPairing_eq_opInner_rankOne_conjVec {ι : Type*} (u : HVec ι) {M : HOp ι}
    (hM : IsSelfAdjoint M) :
    (spectralPairing M u u).re = opInner (rankOne ℂ (conjVec u) (conjVec u)) M :=
  (opInner_rankOne_conjVec u hM).symm

/-- Trace-pairing integral representation of `linearErrorF` for a.e. self-adjoint `f`. -/
theorem linearErrorF_eq_integral_opInner {ι : Type*} (w : ℝ → ℝ) (u_f : ℝ → HVec ι)
    {f : ℝ → HOp ι}
    (hf_sa : ∀ᵐ lam ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), IsSelfAdjoint (f lam)) :
    linearErrorF w u_f f =
      (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
        w lam * opInner (rankOne ℂ (conjVec (u_f lam)) (conjVec (u_f lam))) (f lam) := by
  rw [linearErrorF_def]; congr 1
  refine intervalIntegral.integral_congr_ae_restrict ?_
  rw [Set.uIoc_of_le neg_pi_le_pi]
  filter_upwards [hf_sa] with lam hlam
  rw [spectralPairing_eq_opInner_rankOne_conjVec (u_f lam) hlam]

/-- Trace-pairing integral representation of `linearErrorG` for a.e. self-adjoint `g`. -/
theorem linearErrorG_eq_integral_opInner {ι : Type*} (u_g : ℝ → HVec ι) {g : ℝ → HOp ι}
    (hg_sa : ∀ᵐ lam ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), IsSelfAdjoint (g lam)) :
    linearErrorG u_g g =
      (2 * Real.pi)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
        opInner (rankOne ℂ (conjVec (u_g lam)) (conjVec (u_g lam))) (g lam) := by
  rw [linearErrorG_def]; congr 1
  refine intervalIntegral.integral_congr_ae_restrict ?_
  rw [Set.uIoc_of_le neg_pi_le_pi]
  filter_upwards [hg_sa] with lam hlam
  rw [spectralPairing_eq_opInner_rankOne_conjVec (u_g lam) hlam]

/-- Unfactored dual signal vector `u_f(ω) = w(ω)⁻¹ p⁰(ω)⁻¹ᵀ C^{f0}(ω)`. -/
def unfactoredUF {ι : Type*} (d τ : ℕ) (g₀ p0Inv : ℝ → HOp ι) (A_tau C_tau : ℝ → HVec ι)
    (ω : ℝ) : HVec ι :=
  ((incWeight d τ ω)⁻¹ : ℂ) • transposeOp (p0Inv ω) (cFRes g₀ A_tau C_tau ω)

theorem unfactoredUF_def {ι : Type*} (d τ : ℕ) (g₀ p0Inv : ℝ → HOp ι)
    (A_tau C_tau : ℝ → HVec ι) (ω : ℝ) :
    unfactoredUF d τ g₀ p0Inv A_tau C_tau ω =
      ((incWeight d τ ω)⁻¹ : ℂ) • transposeOp (p0Inv ω) (cFRes g₀ A_tau C_tau ω) := by rfl

/-- Unfactored dual noise vector `u_g(ω) = w(ω)⁻¹ p⁰(ω)⁻¹ᵀ C^{g0}(ω)`. -/
def unfactoredUG {ι : Type*} (d τ : ℕ) (f₀ p0Inv : ℝ → HOp ι) (A C_tau : ℝ → HVec ι)
    (ω : ℝ) : HVec ι :=
  ((incWeight d τ ω)⁻¹ : ℂ) • transposeOp (p0Inv ω) (cGRes d τ f₀ A C_tau ω)

theorem unfactoredUG_def {ι : Type*} (d τ : ℕ) (f₀ p0Inv : ℝ → HOp ι)
    (A C_tau : ℝ → HVec ι) (ω : ℝ) :
    unfactoredUG d τ f₀ p0Inv A C_tau ω =
      ((incWeight d τ ω)⁻¹ : ℂ) • transposeOp (p0Inv ω) (cGRes d τ f₀ A C_tau ω) := by rfl

/-- Unfactored product-class minimax-robustness bridge: given `f₀ ∈ Df` and `g₀ ∈ Dg` maximizing
the unfactored `linearErrorF` and `linearErrorG` functionals at `(u_f, u_g)`, yields a saddle
point, least favorability, and minimax robustness on `Df ×ˢ Dg`. -/
theorem unfactored_minimax_helper {ι : Type*} {d τ : ℕ} (hτ : 0 < τ)
    {B A A_tau : ℝ → HVec ι} {b_seq a_seq a_tau : ℕ → HVec ι} {Df Dg : Set (ℝ → HOp ι)}
    {pInvOf : (ℝ → HOp ι) × (ℝ → HOp ι) → ℝ → HOp ι}
    {cSeqOf : (ℝ → HOp ι) × (ℝ → HOp ι) → ℕ → HVec ι}
    {f₀ g₀ : ℝ → HOp ι} (hf₀ : f₀ ∈ Df) (hg₀ : g₀ ∈ Dg)
    (ha_sum : Summable fun j ↦ ‖a_seq j‖) (hb_sum : Summable fun j ↦ ‖b_seq j‖)
    (hat_sum : Summable fun j ↦ ‖a_tau j‖)
    (hc_sum : ∀ fg ∈ Df ×ˢ Dg, Summable fun j ↦ ‖cSeqOf fg j‖)
    (hA_ser : A = trigSeries a_seq) (hB_ser : B = trigSeries b_seq)
    (hAtau_ser : A_tau = trigSeries a_tau)
    (hspec : ∀ fg ∈ Df ×ˢ Dg, ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (fg.1 ω).IsPositive ∧ (fg.2 ω).IsPositive ∧
      pInvOf fg ω ∘L combinedDensity d fg.1 fg.2 ω = 1 ∧
      combinedDensity d fg.1 fg.2 ω ∘L pInvOf fg ω = 1)
    (hA : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      A_tau ω = (1 - cexp (I * ω * τ)) ^ d • A ω)
    (hP_int : ∀ fg ∈ Df ×ˢ Dg, IntervalIntegrable
      (fun ω ↦ ((incWeight d τ ω)⁻¹ : ℂ) • pInvOf fg ω) volume (-Real.pi) Real.pi)
    (hT_int : ∀ fg ∈ Df ×ˢ Dg, IntervalIntegrable
      (fun ω ↦ ((incWeight d τ ω)⁻¹ : ℂ) • (fg.2 ω ∘L pInvOf fg ω)) volume (-Real.pi) Real.pi)
    (hQ_int : ∀ fg ∈ Df ×ˢ Dg, IntervalIntegrable
      (fun ω ↦ fg.1 ω ∘L pInvOf fg ω ∘L fg.2 ω) volume (-Real.pi) Real.pi)
    (hsolve : ∀ fg ∈ Df ×ˢ Dg, ∀ l : ℕ,
      b_seq l - ∑' j : ℕ, tBlock d τ fg.2 (pInvOf fg) l j (a_tau j) =
        ∑' j : ℕ, pBlock d τ (pInvOf fg) l j (cSeqOf fg j))
    (hf_int : ∀ f ∈ Df, IntervalIntegrable (fun ω ↦ incWeight d τ ω * (spectralPairing (f ω)
      (unfactoredUF d τ g₀ (pInvOf (f₀, g₀)) A_tau (trigSeries (cSeqOf (f₀, g₀))) ω)
      (unfactoredUF d τ g₀ (pInvOf (f₀, g₀)) A_tau (trigSeries (cSeqOf (f₀, g₀))) ω)).re)
      volume (-Real.pi) Real.pi)
    (hg_int : ∀ g ∈ Dg, IntervalIntegrable (fun ω ↦ (spectralPairing (g ω)
      (unfactoredUG d τ f₀ (pInvOf (f₀, g₀)) A (trigSeries (cSeqOf (f₀, g₀))) ω)
      (unfactoredUG d τ f₀ (pInvOf (f₀, g₀)) A (trigSeries (cSeqOf (f₀, g₀))) ω)).re)
      volume (-Real.pi) Real.pi)
    (hf_opt : ∀ f ∈ Df, linearErrorF (incWeight d τ) (unfactoredUF d τ g₀ (pInvOf (f₀, g₀)) A_tau
      (trigSeries (cSeqOf (f₀, g₀)))) f ≤ linearErrorF (incWeight d τ) (unfactoredUF d τ g₀
      (pInvOf (f₀, g₀)) A_tau (trigSeries (cSeqOf (f₀, g₀)))) f₀)
    (hg_opt : ∀ g ∈ Dg, linearErrorG (unfactoredUG d τ f₀ (pInvOf (f₀, g₀)) A
      (trigSeries (cSeqOf (f₀, g₀)))) g ≤ linearErrorG (unfactoredUG d τ f₀ (pInvOf (f₀, g₀)) A
      (trigSeries (cSeqOf (f₀, g₀)))) g₀) :
    let hOpt := fun fg : (ℝ → HOp ι) × (ℝ → HOp ι) ↦
      optimalSpectralChar d τ fg.2 (pInvOf fg) B A_tau (trigSeries (cSeqOf fg))
    let Δ := fun (h : ℝ → HVec ι) (fg : (ℝ → HOp ι) × (ℝ → HOp ι)) ↦
      predictionMSE d τ fg.1 fg.2 B A h
    IsSaddlePointOn (admissibleCharSet d τ B A (Df ×ˢ Dg)) (Df ×ˢ Dg) Δ (hOpt (f₀, g₀)) (f₀, g₀) ∧
      IsLeastFavorable Δ hOpt (Df ×ˢ Dg) (f₀, g₀) ∧
      IsMinimaxRobust Δ (admissibleCharSet d τ B A (Df ×ˢ Dg)) (Df ×ˢ Dg) (hOpt (f₀, g₀)) := by
  have hp0R : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      combinedDensity d f₀ g₀ ω ∘L pInvOf (f₀, g₀) ω = 1 :=
    (hspec (f₀, g₀) ⟨hf₀, hg₀⟩).mono fun _ h ↦ h.2.2.2
  have hh0_adm : optimalSpectralChar d τ g₀ (pInvOf (f₀, g₀)) B A_tau
      (trigSeries (cSeqOf (f₀, g₀))) ∈ admissibleCharSet d τ B A (Df ×ˢ Dg) := by
    rw [mem_admissibleCharSet_prod_iff]
    exact ⟨theorem_3_1_isPastAdmissible hτ hb_sum hat_sum (hc_sum (f₀, g₀) ⟨hf₀, hg₀⟩)
      hB_ser hAtau_ser rfl (hP_int (f₀, g₀) ⟨hf₀, hg₀⟩) (hT_int (f₀, g₀) ⟨hf₀, hg₀⟩)
      (hsolve (f₀, g₀) ⟨hf₀, hg₀⟩), fun f hf g hg ↦
      intervalIntegrable_mseIntegrand_optimal_of_linearError hτ hp0R hA (hf_int f hf) (hg_int g hg)⟩
  have hmax : ∀ fg ∈ Df ×ˢ Dg, predictionMSE d τ fg.1 fg.2 B A (optimalSpectralChar d τ g₀
      (pInvOf (f₀, g₀)) B A_tau (trigSeries (cSeqOf (f₀, g₀)))) ≤ predictionMSE d τ f₀ g₀ B A
      (optimalSpectralChar d τ g₀ (pInvOf (f₀, g₀)) B A_tau (trigSeries (cSeqOf (f₀, g₀)))) := by
    rintro ⟨f, g⟩ ⟨hf, hg⟩
    rw [predictionMSE_optimal_eq_linearError_add hτ hp0R hA (hf_int f hf) (hg_int g hg),
      predictionMSE_optimal_eq_linearError_add hτ hp0R hA (hf_int f₀ hf₀) (hg_int g₀ hg₀)]
    exact add_le_add (hf_opt f hf) (hg_opt g hg)
  exact lemma_5_1_saddlePoint_and_minimaxRobust hτ ⟨hf₀, hg₀⟩ ha_sum hb_sum hat_sum hc_sum
    hA_ser hB_ser hAtau_ser hspec hA hP_int hT_int hQ_int hsolve hh0_adm hmax

end Papers.arxiv_2401_08642
