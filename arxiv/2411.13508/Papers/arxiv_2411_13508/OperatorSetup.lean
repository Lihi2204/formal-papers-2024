module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan P. Creedon, "Existence of All Wilton
   Ripples of the Kawahara Equation", arXiv:2411.13508 (arXiv:2411.13508v2),
   https://arxiv.org/abs/2411.13508, DOI: https://doi.org/10.1007/s00021-026-01014-9. Original
   paper copyright (c) 2026 Ryan P. Creedon, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import PaperLib.Analysis.Bifurcation.Analytic
public import Papers.arxiv_2411_13508.LinearOperator

/-!
# Kawahara Equation: Lyapunov--Schmidt Splitting and Nonlinear Operator Setup

Orthogonal kernel complement and cokernel complement subspaces, nonlinear traveling-wave operator
$F(c, u) = (c + \mathcal{L}) u + u^2$, its real-analyticity and Fréchet derivatives, canonical
Lyapunov--Schmidt splitting, and auxiliary/bifurcation maps $\mathcal{A}$ and $\mathcal{B}$ for
$1 : K$ Wilton ripples of the Kawahara equation. All results are proved under standard Lean axioms.

## Main declarations

- **Complementary subspaces and direct sums**: `Papers.arxiv_2411_13508.nullCompl`,
  `Papers.arxiv_2411_13508.instCompleteSpaceNullCompl`,
  `Papers.arxiv_2411_13508.inner_eq_zero_of_mem_ker_of_mem_nullCompl`,
  `Papers.arxiv_2411_13508.inner_inclusion_eq_zero_of_mem_ker_of_mem_nullCompl`,
  `Papers.arxiv_2411_13508.mem_nullCompl_iff_inner_inclusion_eq_zero`,
  `Papers.arxiv_2411_13508.isCompl_ker_nullCompl`, `Papers.arxiv_2411_13508.cokerSpan`,
  `Papers.arxiv_2411_13508.finrank_cokerSpan`,
  `Papers.arxiv_2411_13508.isCompl_cokerSpan_range`.
- **Nonlinear operator and Lyapunov--Schmidt splitting**: `Papers.arxiv_2411_13508.kawaharaOp`,
  `Papers.arxiv_2411_13508.analyticOnNhd_kawaharaOp`,
  `Papers.arxiv_2411_13508.contDiff_kawaharaOp`,
  `Papers.arxiv_2411_13508.fderiv_kawaharaOp`,
  `Papers.arxiv_2411_13508.spatialFDeriv_kawaharaOp`,
  `Papers.arxiv_2411_13508.fderiv_fderiv_kawaharaOp`,
  `Papers.arxiv_2411_13508.kawaharaSplitting`, `Papers.arxiv_2411_13508.kawaharaAuxG`,
  `Papers.arxiv_2411_13508.kawaharaAuxA`, `Papers.arxiv_2411_13508.kawaharaBifB`,
  `Papers.arxiv_2411_13508.kawaharaBifB_eq_zero_iff`.

## Source correspondence

In `Kawahara_Wilton_Ripples_v2.tex` (`arXiv:2411.13508v2`,
Section 2.1):
- `\label{opEqn}`: `Papers.arxiv_2411_13508.kawaharaOp`,
  `Papers.arxiv_2411_13508.analyticOnNhd_kawaharaOp`,
  `Papers.arxiv_2411_13508.spatialFDeriv_kawaharaOp`.
- `\label{cDecomp}`--`\label{u0}`, `\label{Gdefn}`: `Papers.arxiv_2411_13508.nullCompl`,
  `Papers.arxiv_2411_13508.cokerSpan`, `Papers.arxiv_2411_13508.isCompl_ker_nullCompl`,
  `Papers.arxiv_2411_13508.isCompl_cokerSpan_range`,
  `Papers.arxiv_2411_13508.kawaharaSplitting`, `Papers.arxiv_2411_13508.kawaharaAuxG`.
- `\label{Aeqn}`--`\label{Adefn}`, `\label{Beqn}`--`\label{tildeBeqn}`:
  `Papers.arxiv_2411_13508.kawaharaAuxA`, `Papers.arxiv_2411_13508.kawaharaBifB`,
  `Papers.arxiv_2411_13508.kawaharaAuxG_eq_zero_iff`,
  `Papers.arxiv_2411_13508.kawaharaBifB_eq_zero_iff`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bifurcation Filter MeasureTheory Set Topology
open TauCeti (CircleSobolev)
open AddCircle (EvenCircleSobolev)
open scoped ContDiff InnerProductSpace Real Nat

namespace Papers.arxiv_2411_13508

local instance instFactTwoPiPosSetup : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
local instance instFactHalfLtFourSetup : Fact ((1 / 2 : ℝ) < 4) := ⟨by norm_num⟩

/-! ### 1. Orthogonal Complement, Cokernel Span, Nonlinear Operator, and Splitting -/

section LyapunovSchmidtSplittingSetup

/-- Orthogonal complement $\mathrm{Null}\{c_0 + \mathcal{L}\}^\perp \subset H^4_{\mathrm{even}}$
defined as `(projP 4 K).ker`. -/
@[expose] def nullCompl (K : ℕ) : Submodule ℝ (EvenCircleSobolev 4) := (projP 4 K).ker

/-- Definitional unfolding of `nullCompl`. -/
theorem nullCompl_def (K : ℕ) : nullCompl K = (projP 4 K).ker := rfl

@[simp] theorem mem_nullCompl_iff (K : ℕ) (u : EvenCircleSobolev 4) :
    u ∈ nullCompl K ↔ projP 4 K u = 0 := Iff.rfl

/-- Cosine-coefficient characterization of membership in `nullCompl K` for `2 ≤ K`. -/
theorem mem_nullCompl_iff_cosCoeff {K : ℕ} (hK : 2 ≤ K) (u : EvenCircleSobolev 4) :
    u ∈ nullCompl K ↔
      EvenCircleSobolev.cosCoeffCLM 4 1 u = 0 ∧ EvenCircleSobolev.cosCoeffCLM 4 K u = 0 := by
  rw [mem_nullCompl_iff]
  refine ⟨fun hp ↦ ?_, fun ⟨h1, hK'⟩ ↦ by simp [projP_apply, h1, hK']⟩
  · have ha := congrArg (EvenCircleSobolev.cosCoeffCLM 4 1) hp
    have hb := congrArg (EvenCircleSobolev.cosCoeffCLM 4 K) hp
    rw [cosCoeffCLM_projP_one 4 hK, map_zero] at ha
    rw [cosCoeffCLM_projP_K 4 hK, map_zero] at hb
    exact ⟨ha, hb⟩

/-- `nullCompl K` is closed in `EvenCircleSobolev 4`. -/
theorem isClosed_nullCompl (K : ℕ) : IsClosed (nullCompl K : Set (EvenCircleSobolev 4)) :=
  (projP 4 K).isClosed_ker

/-- Completeness of the closed subspace `nullCompl K`. -/
instance instCompleteSpaceNullCompl (K : ℕ) : CompleteSpace (nullCompl K) :=
  (isClosed_nullCompl K).completeSpace_coe

private lemma inner_eq_zero_of_cosCoeff_pair {s : ℝ} {K : ℕ} (hK : 2 ≤ K)
    {u v : EvenCircleSobolev s} (a b : ℝ)
    (hu : u = a • EvenCircleSobolev.cosMode s 1 + b • EvenCircleSobolev.cosMode s K)
    (hv1 : EvenCircleSobolev.cosCoeffCLM s 1 v = 0)
    (hvK : EvenCircleSobolev.cosCoeffCLM s K v = 0) : ⟪u, v⟫_ℝ = 0 := by
  subst hu
  have h1 : v.realCoeff 1 = 0 := by
    rw [EvenCircleSobolev.cosCoeffCLM_of_pos _ one_pos, Nat.cast_one] at hv1; linarith
  have hK' : v.realCoeff K = 0 := by
    rw [EvenCircleSobolev.cosCoeffCLM_of_pos _ (by omega : 0 < K)] at hvK; linarith
  rw [EvenCircleSobolev.inner_eq_tsum, ← tsum_zero (α := ℝ) (β := ℤ)]
  congr 1 with n
  by_cases hn1 : n = 1 <;> by_cases hn1' : n = -1 <;>
    by_cases hnK : n = (K : ℤ) <;> by_cases hnK' : n = -(K : ℤ) <;>
    simp [h1, hK', hn1, hn1', hnK, hnK']

/-- Orthogonality between `(shiftedLin K).ker` and `nullCompl K` in `H^4`. -/
theorem inner_eq_zero_of_mem_ker_of_mem_nullCompl {K : ℕ} (hK : 2 ≤ K)
    {u v : EvenCircleSobolev 4} (hu : u ∈ (shiftedLin K).ker) (hv : v ∈ nullCompl K) :
    ⟪u, v⟫_ℝ = 0 := by
  obtain ⟨a, b, rfl⟩ := (mem_ker_shiftedLin_iff hK u).mp hu
  obtain ⟨hv1, hvK⟩ := (mem_nullCompl_iff_cosCoeff hK v).mp hv
  exact inner_eq_zero_of_cosCoeff_pair hK a b rfl hv1 hvK

/-- Orthogonality between `(shiftedLin K).ker` and `nullCompl K` in `L^2`
(`EvenCircleSobolev 0`). -/
theorem inner_inclusion_eq_zero_of_mem_ker_of_mem_nullCompl {K : ℕ} (hK : 2 ≤ K)
    {u v : EvenCircleSobolev 4} (hu : u ∈ (shiftedLin K).ker) (hv : v ∈ nullCompl K) :
    ⟪EvenCircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 4) u,
      EvenCircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 4) v⟫_ℝ = 0 := by
  obtain ⟨a, b, rfl⟩ := (mem_ker_shiftedLin_iff hK u).mp hu
  obtain ⟨hv1, hvK⟩ := (mem_nullCompl_iff_cosCoeff hK v).mp hv
  exact inner_eq_zero_of_cosCoeff_pair hK a b (by simp) (by simpa using hv1) (by simpa using hvK)

/-- `L^2`-orthogonality characterization of `nullCompl K` (`2 ≤ K`). -/
theorem mem_nullCompl_iff_inner_inclusion_eq_zero {K : ℕ} (hK : 2 ≤ K)
    (v : EvenCircleSobolev 4) :
    v ∈ nullCompl K ↔ ∀ u ∈ (shiftedLin K).ker,
      ⟪EvenCircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 4) u,
        EvenCircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 4) v⟫_ℝ = 0 := by
  refine ⟨fun hv u hu ↦ inner_inclusion_eq_zero_of_mem_ker_of_mem_nullCompl hK hu hv, fun h ↦ ?_⟩
  have hmode (k : ℕ) (hk : k = 1 ∨ k = K) (hkpos : 0 < k) :
      EvenCircleSobolev.cosCoeffCLM 4 k v = 0 := by
    have hmem : EvenCircleSobolev.cosMode 4 k ∈ (shiftedLin K).ker := by
      rcases hk with rfl | rfl <;> simp [LinearMap.mem_ker]
    have hzero := h (EvenCircleSobolev.cosMode 4 k) hmem
    have hval : ⟪EvenCircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 4)
          (EvenCircleSobolev.cosMode 4 k),
        EvenCircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 4) v⟫_ℝ = v.realCoeff k := by
      rw [EvenCircleSobolev.inner_eq_tsum]
      have hne : (k : ℤ) ≠ -(k : ℤ) := by omega
      rw [tsum_eq_sum (s := {(k : ℤ), -(k : ℤ)}) (fun n hn ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        simp [hn.1, hn.2]), Finset.sum_pair hne]
      simp [hne]; ring
    rw [hval] at hzero
    rw [EvenCircleSobolev.cosCoeffCLM_of_pos _ hkpos, hzero, mul_zero]
  rw [mem_nullCompl_iff_cosCoeff hK]
  exact ⟨hmode 1 (Or.inl rfl) one_pos, hmode K (Or.inr rfl) (by omega)⟩

/-- Direct-sum decomposition `IsCompl (shiftedLin K).ker (nullCompl K)` (`2 ≤ K`). -/
theorem isCompl_ker_nullCompl {K : ℕ} (hK : 2 ≤ K) :
    IsCompl (shiftedLin K).ker (nullCompl K) := by
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro u huk hun
    obtain ⟨a, b, rfl⟩ := (mem_ker_shiftedLin_iff hK u).mp huk
    rw [mem_nullCompl_iff_cosCoeff hK] at hun
    have h1K : (1 : ℕ) ≠ K := by omega
    simp only [map_add, map_smul, smul_eq_mul, EvenCircleSobolev.cosCoeffCLM_cosMode,
      ↓reduceIte, mul_one, h1K, h1K.symm, mul_zero, add_zero, zero_add] at hun
    simp [hun.1, hun.2]
  · rw [codisjoint_iff, Submodule.eq_top_iff']
    intro u
    rw [← projP_add_projQ 4 K u]
    refine Submodule.add_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
    · rw [mem_ker_shiftedLin_iff hK]
      exact ⟨EvenCircleSobolev.cosCoeffCLM 4 1 u, EvenCircleSobolev.cosCoeffCLM 4 K u, rfl⟩
    · rw [mem_nullCompl_iff, projP_projQ 4 hK]

/-- Cokernel complement `cokerSpan K = span {cosMode 0 1, cosMode 0 K}` in `L^2`. -/
@[expose] def cokerSpan (K : ℕ) : Submodule ℝ (EvenCircleSobolev 0) :=
  Submodule.span ℝ {EvenCircleSobolev.cosMode 0 1, EvenCircleSobolev.cosMode 0 K}

/-- Definitional unfolding of `cokerSpan`. -/
theorem cokerSpan_def (K : ℕ) :
    cokerSpan K = Submodule.span ℝ
      {EvenCircleSobolev.cosMode 0 1, EvenCircleSobolev.cosMode 0 K} := rfl

/-- Explicit linear-combination characterization of `cokerSpan K`. -/
theorem mem_cokerSpan_iff (K : ℕ) (y : EvenCircleSobolev 0) :
    y ∈ cokerSpan K ↔ ∃ a b : ℝ,
      y = a • EvenCircleSobolev.cosMode 0 1 + b • EvenCircleSobolev.cosMode 0 K := by
  rw [cokerSpan_def, Submodule.mem_span_pair]
  constructor <;> rintro ⟨a, b, h⟩ <;> exact ⟨a, b, h.symm⟩

/-- `cokerSpan K` is closed in `EvenCircleSobolev 0`. -/
theorem isClosed_cokerSpan (K : ℕ) : IsClosed (cokerSpan K : Set (EvenCircleSobolev 0)) := by
  have : FiniteDimensional ℝ (cokerSpan K) :=
    FiniteDimensional.span_of_finite ℝ (Set.Finite.insert _ (Set.finite_singleton _))
  exact Submodule.isClosed_of_finiteDimensional _

/-- Dimension of `cokerSpan K` (`2 ≤ K`) is `2`. -/
theorem finrank_cokerSpan {K : ℕ} (hK : 2 ≤ K) : Module.finrank ℝ (cokerSpan K) = 2 := by
  have hli := linearIndependent_cosMode_pair 0 hK
  have hsp : Submodule.span ℝ (Set.range fun i : Fin 2 ↦
      if i = 0 then EvenCircleSobolev.cosMode 0 1 else EvenCircleSobolev.cosMode 0 K) =
      cokerSpan K := by
    rw [cokerSpan_def]; congr 1; ext x; simp [Fin.exists_fin_two, eq_comm]
  rw [← hsp, finrank_span_eq_card hli, Fintype.card_fin]

/-- Direct-sum decomposition `IsCompl (cokerSpan K) (shiftedLin K).range` (`2 ≤ K`). -/
theorem isCompl_cokerSpan_range {K : ℕ} (hK : 2 ≤ K) :
    IsCompl (cokerSpan K) (shiftedLin K).range := by
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro y hyc hyr
    obtain ⟨a, b, rfl⟩ := (mem_cokerSpan_iff K y).mp hyc
    rw [mem_range_shiftedLin_iff hK] at hyr
    have h1K : (1 : ℕ) ≠ K := by omega
    simp only [map_add, map_smul, smul_eq_mul, EvenCircleSobolev.cosCoeffCLM_cosMode,
      ↓reduceIte, mul_one, h1K, h1K.symm, mul_zero, add_zero, zero_add] at hyr
    simp [hyr.1, hyr.2]
  · rw [codisjoint_iff, Submodule.eq_top_iff']
    intro y
    rw [← projP_add_projQ 0 K y]
    refine Submodule.add_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
    · rw [mem_cokerSpan_iff]
      exact ⟨EvenCircleSobolev.cosCoeffCLM 0 1 y, EvenCircleSobolev.cosCoeffCLM 0 K y, rfl⟩
    · rw [range_shiftedLin hK, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, projP_projQ 0 hK]

/-- The nonlinear Kawahara traveling-wave operator $F(c, u) = (c + \mathcal{L}) u + u^2$ from
$\mathbb{R} \times H^4_{\mathrm{even}}$ to $L^2_{\mathrm{even}}$. -/
@[expose] def kawaharaOp (K : ℕ) (p : ℝ × EvenCircleSobolev 4) : EvenCircleSobolev 0 :=
  p.1 • EvenCircleSobolev.inclusion (by norm_num) p.2 + kawaharaLin K p.2 +
    EvenCircleSobolev.inclusion (by norm_num) (p.2 * p.2)

/-- Definitional unfolding of `kawaharaOp`. -/
theorem kawaharaOp_def (K : ℕ) (p : ℝ × EvenCircleSobolev 4) :
    kawaharaOp K p =
      p.1 • EvenCircleSobolev.inclusion (by norm_num) p.2 + kawaharaLin K p.2 +
        EvenCircleSobolev.inclusion (by norm_num) (p.2 * p.2) := rfl

theorem kawaharaOp_apply (K : ℕ) (c : ℝ) (u : EvenCircleSobolev 4) :
    kawaharaOp K (c, u) =
      c • EvenCircleSobolev.inclusion (by norm_num) u + kawaharaLin K u +
        EvenCircleSobolev.inclusion (by norm_num) (u * u) := rfl

@[simp] theorem kawaharaOp_zero_snd (K : ℕ) (c : ℝ) : kawaharaOp K (c, 0) = 0 := by
  simp [kawaharaOp_apply]

/-- Pointwise real-analyticity of `kawaharaOp K`. -/
theorem analyticAt_kawaharaOp (K : ℕ) (p : ℝ × EvenCircleSobolev 4) :
    AnalyticAt ℝ (kawaharaOp K) p := by
  have h1 : AnalyticAt ℝ (fun q : ℝ × EvenCircleSobolev 4 ↦
      q.1 • EvenCircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 4) q.2) p :=
    analyticAt_fst.smul (((EvenCircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 4)).analyticAt
      p.2).comp analyticAt_snd)
  have h2 : AnalyticAt ℝ (fun q : ℝ × EvenCircleSobolev 4 ↦ kawaharaLin K q.2) p :=
    ((kawaharaLin K).analyticAt p.2).comp analyticAt_snd
  have h3 : AnalyticAt ℝ (fun q : ℝ × EvenCircleSobolev 4 ↦
      EvenCircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 4) (q.2 * q.2)) p :=
    ((EvenCircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 4)).analyticAt _).comp_of_eq
      ((EvenCircleSobolev.analyticAt_mul (p.2, p.2)).comp_of_eq
        (analyticAt_snd.prod analyticAt_snd) rfl) rfl
  exact (h1.add h2).add h3

/-- Global real-analyticity of `kawaharaOp K` on `Set.univ`. -/
theorem analyticOnNhd_kawaharaOp (K : ℕ) : AnalyticOnNhd ℝ (kawaharaOp K) Set.univ :=
  fun p _ ↦ analyticAt_kawaharaOp K p

/-- Global $C^\omega$ smoothness of `kawaharaOp K`. -/
theorem contDiff_kawaharaOp (K : ℕ) : ContDiff ℝ ω (kawaharaOp K) :=
  (analyticOnNhd_kawaharaOp K).contDiff

private def kawaharaQuadBilin :
    (ℝ × EvenCircleSobolev 4) →L[ℝ] (ℝ × EvenCircleSobolev 4) →L[ℝ] EvenCircleSobolev 0 :=
  let ι := EvenCircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 4)
  let C : ℝ := 2 + 2 * ‖EvenCircleSobolev.mulCLM (s := 4)‖
  LinearMap.mkContinuous₂
    { toFun p :=
        { toFun q := q.1 • ι p.2 + p.1 • ι q.2 + (2 : ℝ) • ι (p.2 * q.2)
          map_add' q₁ q₂ := by
            simp only [Prod.fst_add, Prod.snd_add, add_smul, map_add, smul_add, mul_add]; abel
          map_smul' r q := by
            simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply, smul_add,
              smul_smul, map_smul, mul_smul_comm]
            rw [mul_comm p.1 r, mul_comm (2 : ℝ) r] }
      map_add' p₁ p₂ := by
        refine LinearMap.ext fun q ↦ ?_
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Prod.fst_add,
          Prod.snd_add, map_add, smul_add, add_smul, add_mul]
        abel
      map_smul' r p := by
        refine LinearMap.ext fun q ↦ ?_
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Prod.smul_fst,
          Prod.smul_snd, map_smul, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul,
          smul_mul_assoc]
        rw [mul_comm q.1 r, mul_comm (2 : ℝ) r] }
    C fun p q ↦ by
      have hι : ∀ w : EvenCircleSobolev 4, ‖ι w‖ ≤ ‖w‖ := EvenCircleSobolev.norm_inclusion_le _
      have hp1 : ‖p.1‖ ≤ ‖p‖ := le_max_left _ _
      have hp2 : ‖p.2‖ ≤ ‖p‖ := le_max_right _ _
      have hq1 : ‖q.1‖ ≤ ‖q‖ := le_max_left _ _
      have hq2 : ‖q.2‖ ≤ ‖q‖ := le_max_right _ _
      have h1 : ‖q.1 • ι p.2‖ ≤ ‖p‖ * ‖q‖ := by
        rw [norm_smul]
        calc ‖q.1‖ * ‖ι p.2‖ ≤ ‖q‖ * ‖p.2‖ :=
              mul_le_mul hq1 (hι p.2) (norm_nonneg _) (norm_nonneg _)
          _ ≤ ‖q‖ * ‖p‖ := mul_le_mul_of_nonneg_left hp2 (norm_nonneg _)
          _ = ‖p‖ * ‖q‖ := mul_comm _ _
      have h2 : ‖p.1 • ι q.2‖ ≤ ‖p‖ * ‖q‖ := by
        rw [norm_smul]
        exact mul_le_mul hp1 ((hι q.2).trans hq2) (norm_nonneg _) (norm_nonneg _)
      have h3 : ‖(2 : ℝ) • ι (p.2 * q.2)‖ ≤
          2 * ‖EvenCircleSobolev.mulCLM (s := 4)‖ * ‖p‖ * ‖q‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        have hm : ‖p.2 * q.2‖ ≤ ‖EvenCircleSobolev.mulCLM (s := 4)‖ * ‖p.2‖ * ‖q.2‖ := by
          simpa only [EvenCircleSobolev.mulCLM_apply] using
            (EvenCircleSobolev.mulCLM (s := 4)).le_opNorm₂ p.2 q.2
        calc 2 * ‖ι (p.2 * q.2)‖ ≤ 2 * ‖p.2 * q.2‖ := mul_le_mul_of_nonneg_left (hι _) (by norm_num)
          _ ≤ 2 * (‖EvenCircleSobolev.mulCLM (s := 4)‖ * ‖p.2‖ * ‖q.2‖) :=
              mul_le_mul_of_nonneg_left hm (by norm_num)
          _ ≤ 2 * (‖EvenCircleSobolev.mulCLM (s := 4)‖ * ‖p‖ * ‖q‖) := by gcongr
          _ = 2 * ‖EvenCircleSobolev.mulCLM (s := 4)‖ * ‖p‖ * ‖q‖ := by ring
      calc ‖q.1 • ι p.2 + p.1 • ι q.2 + (2 : ℝ) • ι (p.2 * q.2)‖
          ≤ ‖q.1 • ι p.2‖ + ‖p.1 • ι q.2‖ + ‖(2 : ℝ) • ι (p.2 * q.2)‖ := by
            linarith [norm_add_le (q.1 • ι p.2 + p.1 • ι q.2) ((2 : ℝ) • ι (p.2 * q.2)),
              norm_add_le (q.1 • ι p.2) (p.1 • ι q.2)]
        _ ≤ ‖p‖ * ‖q‖ + ‖p‖ * ‖q‖ + 2 * ‖EvenCircleSobolev.mulCLM (s := 4)‖ * ‖p‖ * ‖q‖ :=
            add_le_add (add_le_add h1 h2) h3
        _ = C * ‖p‖ * ‖q‖ := by simp only [C]; ring

@[simp] private lemma kawaharaQuadBilin_apply (p q : ℝ × EvenCircleSobolev 4) :
    kawaharaQuadBilin p q =
      q.1 • EvenCircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 4) p.2 +
        p.1 • EvenCircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 4) q.2 +
        (2 : ℝ) • EvenCircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 4) (p.2 * q.2) := rfl

private lemma hasFDerivAt_kawaharaOp (K : ℕ) (p : ℝ × EvenCircleSobolev 4) :
    HasFDerivAt (kawaharaOp K)
      ((kawaharaLin K).comp (ContinuousLinearMap.snd ℝ ℝ _) + kawaharaQuadBilin p) p := by
  let ι := EvenCircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 4)
  have h1 : HasFDerivAt (fun q : ℝ × EvenCircleSobolev 4 ↦ q.1 • ι q.2)
      ((ContinuousLinearMap.fst ℝ ℝ (EvenCircleSobolev 4)).smulRight (ι p.2) +
        p.1 • (ι.comp (ContinuousLinearMap.snd ℝ ℝ _))) p := by
    have hs := hasFDerivAt_fst.smul (ι.hasFDerivAt.comp p hasFDerivAt_snd)
    refine hs.congr_fderiv (ContinuousLinearMap.ext fun q ↦ ?_)
    simp [add_comm]
  have h2 : HasFDerivAt (fun q : ℝ × EvenCircleSobolev 4 ↦ kawaharaLin K q.2)
      ((kawaharaLin K).comp (ContinuousLinearMap.snd ℝ ℝ _)) p :=
    (kawaharaLin K).hasFDerivAt.comp p hasFDerivAt_snd
  have hmul : HasFDerivAt (fun u : EvenCircleSobolev 4 ↦ u * u)
      ((2 : ℝ) • EvenCircleSobolev.mulCLM (s := 4) p.2) p.2 := by
    have hp := (EvenCircleSobolev.mulCLM (s := 4)).hasFDerivAt_of_bilinear
      (hasFDerivAt_id p.2) (hasFDerivAt_id p.2)
    have hp' : HasFDerivAt (fun u : EvenCircleSobolev 4 ↦ u * u)
        ((EvenCircleSobolev.mulCLM (s := 4)).precompR _ p.2 (ContinuousLinearMap.id ℝ _) +
          (EvenCircleSobolev.mulCLM (s := 4)).precompL _ (ContinuousLinearMap.id ℝ _) p.2) p.2 := by
      simpa only [EvenCircleSobolev.mulCLM_apply, id_eq] using hp
    refine hp'.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
    simp [mul_comm, two_smul]
  have h3 : HasFDerivAt (fun q : ℝ × EvenCircleSobolev 4 ↦ ι (q.2 * q.2))
      (ι.comp (((2 : ℝ) • EvenCircleSobolev.mulCLM (s := 4) p.2).comp
        (ContinuousLinearMap.snd ℝ ℝ _))) p :=
    ι.hasFDerivAt.comp p (hmul.comp p hasFDerivAt_snd)
  refine ((h1.add h2).add h3).congr_fderiv (ContinuousLinearMap.ext fun q ↦ ?_)
  simp [ι]; abel

/-- First Fréchet derivative of `kawaharaOp K` at `p = (c, u)`. -/
theorem fderiv_kawaharaOp (K : ℕ) (p q : ℝ × EvenCircleSobolev 4) :
    fderiv ℝ (kawaharaOp K) p q =
      kawaharaLin K q.2 + q.1 • EvenCircleSobolev.inclusion (by norm_num) p.2 +
        p.1 • EvenCircleSobolev.inclusion (by norm_num) q.2 +
        (2 : ℝ) • EvenCircleSobolev.inclusion (by norm_num) (p.2 * q.2) := by
  rw [(hasFDerivAt_kawaharaOp K p).fderiv]
  simp [add_assoc]

/-- The spatial Fréchet derivative of `kawaharaOp K` at `(baseSpeed K, 0)` is `shiftedLin K`. -/
@[simp] theorem spatialFDeriv_kawaharaOp (K : ℕ) :
    spatialFDeriv (𝕜 := ℝ) (kawaharaOp K) 0 (baseSpeed K) = shiftedLin K := by
  ext u
  rw [spatialFDeriv_apply, fderiv_kawaharaOp]
  simp [shiftedLin_apply, add_comm]

/-- Second Fréchet derivative of `kawaharaOp K` at `(c₀, 0)`. -/
theorem fderiv_fderiv_kawaharaOp (K : ℕ) (c₀ : ℝ) (dp₁ dp₂ : ℝ × EvenCircleSobolev 4) :
    fderiv ℝ (fderiv ℝ (kawaharaOp K)) (c₀, 0) dp₁ dp₂ =
      dp₂.1 • EvenCircleSobolev.inclusion (by norm_num) dp₁.2 +
        dp₁.1 • EvenCircleSobolev.inclusion (by norm_num) dp₂.2 +
        (2 : ℝ) • EvenCircleSobolev.inclusion (by norm_num) (dp₁.2 * dp₂.2) := by
  have hf1 : fderiv ℝ (kawaharaOp K) =
      fun p ↦ (kawaharaLin K).comp (ContinuousLinearMap.snd ℝ ℝ _) + kawaharaQuadBilin p :=
    funext fun p ↦ (hasFDerivAt_kawaharaOp K p).fderiv
  have hd2 : HasFDerivAt (fderiv ℝ (kawaharaOp K)) kawaharaQuadBilin (c₀, 0) := by
    rw [hf1]; exact kawaharaQuadBilin.hasFDerivAt.const_add _
  rw [hd2.fderiv, kawaharaQuadBilin_apply]

/-- Canonical Lyapunov--Schmidt splitting of `spatialFDeriv (kawaharaOp K) 0 (baseSpeed K)` for
`2 ≤ K` with `domCompl = nullCompl K` and `codomCompl = cokerSpan K`. -/
@[expose] def kawaharaSplitting (K : ℕ) (hK : 2 ≤ K) :
    Bifurcation.LyapunovSchmidtSplitting
      (spatialFDeriv (𝕜 := ℝ) (kawaharaOp K) 0 (baseSpeed K)) :=
  have hsp : spatialFDeriv (𝕜 := ℝ) (kawaharaOp K) 0 (baseSpeed K) = shiftedLin K :=
    spatialFDeriv_kawaharaOp K
  Bifurcation.LyapunovSchmidtSplitting.ofClosedIsCompl
    (spatialFDeriv (𝕜 := ℝ) (kawaharaOp K) 0 (baseSpeed K))
    (nullCompl K) (cokerSpan K) (isClosed_nullCompl K) (isClosed_cokerSpan K)
    (hsp ▸ isClosed_range_shiftedLin hK)
    (hsp ▸ isCompl_ker_nullCompl hK)
    (hsp ▸ isCompl_cokerSpan_range hK)

@[simp] theorem domCompl_kawaharaSplitting (K : ℕ) (hK : 2 ≤ K) :
    (kawaharaSplitting K hK).domCompl = nullCompl K := by
  rw [kawaharaSplitting, LyapunovSchmidtSplitting.domCompl_ofClosedIsCompl]

@[simp] theorem codomCompl_kawaharaSplitting (K : ℕ) (hK : 2 ≤ K) :
    (kawaharaSplitting K hK).codomCompl = cokerSpan K := by
  rw [kawaharaSplitting, LyapunovSchmidtSplitting.codomCompl_ofClosedIsCompl]

@[simp] theorem coe_projKer_kawaharaSplitting (K : ℕ) (hK : 2 ≤ K) (u : EvenCircleSobolev 4) :
    ((kawaharaSplitting K hK).projKer u : EvenCircleSobolev 4) = projP 4 K u := by
  let S := kawaharaSplitting K hK
  have hP : projP 4 K u ∈ (spatialFDeriv (𝕜 := ℝ) (kawaharaOp K) 0 (baseSpeed K)).ker := by
    rw [spatialFDeriv_kawaharaOp, mem_ker_shiftedLin_iff hK]
    exact ⟨EvenCircleSobolev.cosCoeffCLM 4 1 u, EvenCircleSobolev.cosCoeffCLM 4 K u, rfl⟩
  have hQ : projQ 4 K u ∈ S.domCompl := by
    rw [domCompl_kawaharaSplitting, mem_nullCompl_iff, projP_projQ 4 hK]
  calc (S.projKer u : EvenCircleSobolev 4)
      = (S.projKer (projP 4 K u + projQ 4 K u) : EvenCircleSobolev 4) := by rw [projP_add_projQ]
    _ = (S.projKer (projP 4 K u) : EvenCircleSobolev 4) +
          (S.projKer (projQ 4 K u) : EvenCircleSobolev 4) := by rw [map_add, Submodule.coe_add]
    _ = projP 4 K u := by
          rw [S.projKer_apply_ker ⟨projP 4 K u, hP⟩,
            S.projKer_apply_domCompl ⟨projQ 4 K u, hQ⟩, Submodule.coe_zero, add_zero]

@[simp] theorem coe_projDomCompl_kawaharaSplitting (K : ℕ) (hK : 2 ≤ K)
    (u : EvenCircleSobolev 4) :
    ((kawaharaSplitting K hK).projDomCompl u : EvenCircleSobolev 4) = projQ 4 K u := by
  have h := (kawaharaSplitting K hK).projKer_add_projDomCompl u
  rw [coe_projKer_kawaharaSplitting] at h
  exact add_left_cancel (h.trans (projP_add_projQ 4 K u).symm)

@[simp] theorem coe_projCoker_kawaharaSplitting (K : ℕ) (hK : 2 ≤ K) (y : EvenCircleSobolev 0) :
    ((kawaharaSplitting K hK).projCoker y : EvenCircleSobolev 0) = projP 0 K y := by
  let S := kawaharaSplitting K hK
  have hP : projP 0 K y ∈ S.codomCompl := by
    rw [codomCompl_kawaharaSplitting, mem_cokerSpan_iff]
    exact ⟨EvenCircleSobolev.cosCoeffCLM 0 1 y, EvenCircleSobolev.cosCoeffCLM 0 K y, rfl⟩
  have hQ : projQ 0 K y ∈ (spatialFDeriv (𝕜 := ℝ) (kawaharaOp K) 0 (baseSpeed K)).range := by
    rw [spatialFDeriv_kawaharaOp, range_shiftedLin hK, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe, projP_projQ 0 hK]
  calc (S.projCoker y : EvenCircleSobolev 0)
      = (S.projCoker (projP 0 K y + projQ 0 K y) : EvenCircleSobolev 0) := by rw [projP_add_projQ]
    _ = (S.projCoker (projP 0 K y) : EvenCircleSobolev 0) +
          (S.projCoker (projQ 0 K y) : EvenCircleSobolev 0) := by
          rw [map_add, Submodule.coe_add]
    _ = projP 0 K y := by
          rw [S.projCoker_apply_codomCompl ⟨projP 0 K y, hP⟩]
          obtain ⟨w, hw⟩ := hQ
          have hw' : projQ 0 K y = (spatialFDeriv (𝕜 := ℝ) (kawaharaOp K) 0 (baseSpeed K)) w :=
            hw.symm
          rw [hw', S.projCoker_comp_apply, Submodule.coe_zero, add_zero]

@[simp] theorem coe_projRange_kawaharaSplitting (K : ℕ) (hK : 2 ≤ K) (y : EvenCircleSobolev 0) :
    ((kawaharaSplitting K hK).projRange y : EvenCircleSobolev 0) = projQ 0 K y := by
  have h := (kawaharaSplitting K hK).projCoker_add_projRange y
  rw [coe_projCoker_kawaharaSplitting] at h
  exact add_left_cancel (h.trans (projP_add_projQ 0 K y).symm)

@[simp] theorem coe_equivRange_symm_projRange_kawaharaSplitting (K : ℕ) (hK : 2 ≤ K)
    (y : EvenCircleSobolev 0) :
    (((kawaharaSplitting K hK).equivRange.symm
      ((kawaharaSplitting K hK).projRange y) : _) : EvenCircleSobolev 4) =
      shiftedLinPseudoInv K hK y := by
  let S := kawaharaSplitting K hK
  have hw_mem : shiftedLinPseudoInv K hK y ∈ S.domCompl := by
    rw [domCompl_kawaharaSplitting, mem_nullCompl_iff, projP_shiftedLinPseudoInv]
  let w : S.domCompl := ⟨shiftedLinPseudoInv K hK y, hw_mem⟩
  have h1 : (S.equivRange w : EvenCircleSobolev 0) = shiftedLin K (w : EvenCircleSobolev 4) := by
    have hsp := congrArg (fun T : EvenCircleSobolev 4 →L[ℝ] EvenCircleSobolev 0 ↦
      T (w : EvenCircleSobolev 4)) (spatialFDeriv_kawaharaOp K)
    exact (S.coe_equivRange w).trans hsp
  have h2 : (S.projRange y : EvenCircleSobolev 0) = projQ 0 K y :=
    coe_projRange_kawaharaSplitting K hK y
  have heq : S.equivRange w = S.projRange y :=
    Subtype.ext (h1.trans ((shiftedLin_shiftedLinPseudoInv_apply K hK y).trans h2.symm))
  rw [← heq, S.equivRange.symm_apply_apply w]

/-- Decomposed Kawahara operator $G(u_r, a, b, c_r) = F(c_0 + c_r, a\cos(x) + b\cos(Kx) + u_r)$. -/
@[expose] def kawaharaAuxG (K : ℕ) (u_r : nullCompl K) (a b c_r : ℝ) : EvenCircleSobolev 0 :=
  kawaharaOp K (baseSpeed K + c_r,
    a • EvenCircleSobolev.cosMode 4 1 + b • EvenCircleSobolev.cosMode 4 K +
      (u_r : EvenCircleSobolev 4))

/-- Definitional unfolding of `kawaharaAuxG`. -/
theorem kawaharaAuxG_def (K : ℕ) (u_r : nullCompl K) (a b c_r : ℝ) :
    kawaharaAuxG K u_r a b c_r =
      kawaharaOp K (baseSpeed K + c_r,
        a • EvenCircleSobolev.cosMode 4 1 + b • EvenCircleSobolev.cosMode 4 K +
          (u_r : EvenCircleSobolev 4)) := rfl

/-- Expanded decomposition of `kawaharaAuxG` into shifted linear, speed-perturbation, and quadratic
terms. -/
theorem kawaharaAuxG_eq (K : ℕ) (u_r : nullCompl K) (a b c_r : ℝ) :
    kawaharaAuxG K u_r a b c_r =
      shiftedLin K (u_r : EvenCircleSobolev 4) +
        c_r • EvenCircleSobolev.inclusion (by norm_num)
          (a • EvenCircleSobolev.cosMode 4 1 + b • EvenCircleSobolev.cosMode 4 K +
            (u_r : EvenCircleSobolev 4)) +
        EvenCircleSobolev.inclusion (by norm_num)
          ((a • EvenCircleSobolev.cosMode 4 1 + b • EvenCircleSobolev.cosMode 4 K +
            (u_r : EvenCircleSobolev 4)) ^ 2) := by
  let u0 := a • EvenCircleSobolev.cosMode 4 1 + b • EvenCircleSobolev.cosMode 4 K
  have hker : shiftedLin K u0 = 0 := by
    simp [u0]
  rw [kawaharaAuxG_def, kawaharaOp_apply, add_smul, ← sq]
  change (baseSpeed K • EvenCircleSobolev.inclusion (by norm_num)
        (u0 + (u_r : EvenCircleSobolev 4)) +
      c_r • EvenCircleSobolev.inclusion (by norm_num) (u0 + (u_r : EvenCircleSobolev 4))) +
      kawaharaLin K (u0 + (u_r : EvenCircleSobolev 4)) + _ = _
  have hsh : (baseSpeed K • EvenCircleSobolev.inclusion (by norm_num)
        (u0 + (u_r : EvenCircleSobolev 4)) +
      c_r • EvenCircleSobolev.inclusion (by norm_num) (u0 + (u_r : EvenCircleSobolev 4))) +
      kawaharaLin K (u0 + (u_r : EvenCircleSobolev 4)) =
      shiftedLin K (u_r : EvenCircleSobolev 4) +
        c_r • EvenCircleSobolev.inclusion (by norm_num) (u0 + (u_r : EvenCircleSobolev 4)) := by
    rw [add_right_comm (baseSpeed K • _), ← shiftedLin_apply, map_add, hker, zero_add]
  rw [hsh]

/-- Auxiliary equation map $\mathcal{A}(u_r, a, b, c_r) = \mathcal{Q} G(u_r, a, b, c_r)$. -/
@[expose] def kawaharaAuxA (K : ℕ) (u_r : nullCompl K) (a b c_r : ℝ) : EvenCircleSobolev 0 :=
  projQ 0 K (kawaharaAuxG K u_r a b c_r)

/-- Definitional unfolding of `kawaharaAuxA`. -/
theorem kawaharaAuxA_def (K : ℕ) (u_r : nullCompl K) (a b c_r : ℝ) :
    kawaharaAuxA K u_r a b c_r = projQ 0 K (kawaharaAuxG K u_r a b c_r) := rfl

@[simp] theorem kawaharaAuxA_zero (K : ℕ) : kawaharaAuxA K 0 0 0 0 = 0 := by
  simp [kawaharaAuxA_def, kawaharaAuxG_def]

/-- Expanded form of `kawaharaAuxA` for `2 ≤ K`. -/
theorem kawaharaAuxA_eq {K : ℕ} (hK : 2 ≤ K) (u_r : nullCompl K) (a b c_r : ℝ) :
    kawaharaAuxA K u_r a b c_r =
      c_r • EvenCircleSobolev.inclusion (by norm_num) (u_r : EvenCircleSobolev 4) +
        projQ 0 K (shiftedLin K (u_r : EvenCircleSobolev 4)) +
        projQ 0 K (EvenCircleSobolev.inclusion (by norm_num)
          ((a • EvenCircleSobolev.cosMode 4 1 + b • EvenCircleSobolev.cosMode 4 K +
            (u_r : EvenCircleSobolev 4)) ^ 2)) := by
  have h_inc : projQ 0 K (EvenCircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 4)
      (a • EvenCircleSobolev.cosMode 4 1 + b • EvenCircleSobolev.cosMode 4 K +
        (u_r : EvenCircleSobolev 4))) =
      EvenCircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 4) (u_r : EvenCircleSobolev 4) := by
    simp only [map_add, map_smul, EvenCircleSobolev.inclusion_cosMode,
      projQ_cosMode_one 0 hK, projQ_cosMode_K 0 hK, smul_zero, add_zero, zero_add,
      projQ_apply, projP_inclusion, (mem_nullCompl_iff K _).mp u_r.2, map_zero, sub_zero]
  rw [kawaharaAuxA_def, kawaharaAuxG_eq, map_add, map_add, map_smul, h_inc]
  abel_nf

/-- For `2 ≤ K`, `kawaharaAuxA K u_r a b c_r` lies in `(shiftedLin K).range`. -/
theorem kawaharaAuxA_mem_range {K : ℕ} (hK : 2 ≤ K) (u_r : nullCompl K) (a b c_r : ℝ) :
    kawaharaAuxA K u_r a b c_r ∈ (shiftedLin K).range := by
  rw [range_shiftedLin hK, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    kawaharaAuxA_def, projP_projQ 0 hK]

/-- Bifurcation equation map $\mathcal{B}(u_r, a, b, c_r) = \mathcal{P} G(u_r, a, b, c_r)$. -/
@[expose] def kawaharaBifB (K : ℕ) (u_r : nullCompl K) (a b c_r : ℝ) : EvenCircleSobolev 0 :=
  projP 0 K (kawaharaAuxG K u_r a b c_r)

/-- Definitional unfolding of `kawaharaBifB`. -/
theorem kawaharaBifB_def (K : ℕ) (u_r : nullCompl K) (a b c_r : ℝ) :
    kawaharaBifB K u_r a b c_r = projP 0 K (kawaharaAuxG K u_r a b c_r) := rfl

@[simp] theorem kawaharaBifB_zero (K : ℕ) : kawaharaBifB K 0 0 0 0 = 0 := by
  simp [kawaharaBifB_def, kawaharaAuxG_def]

/-- Expanded form of `kawaharaBifB` for `2 ≤ K`. -/
theorem kawaharaBifB_eq {K : ℕ} (hK : 2 ≤ K) (u_r : nullCompl K) (a b c_r : ℝ) :
    kawaharaBifB K u_r a b c_r =
      c_r • (a • EvenCircleSobolev.cosMode 0 1 + b • EvenCircleSobolev.cosMode 0 K) +
        projP 0 K (EvenCircleSobolev.inclusion (by norm_num)
          ((a • EvenCircleSobolev.cosMode 4 1 + b • EvenCircleSobolev.cosMode 4 K +
            (u_r : EvenCircleSobolev 4)) ^ 2)) := by
  have h_inc : projP 0 K (EvenCircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 4)
      (a • EvenCircleSobolev.cosMode 4 1 + b • EvenCircleSobolev.cosMode 4 K +
        (u_r : EvenCircleSobolev 4))) =
      a • EvenCircleSobolev.cosMode 0 1 + b • EvenCircleSobolev.cosMode 0 K := by
    simp only [map_add, map_smul, EvenCircleSobolev.inclusion_cosMode,
      projP_cosMode_one 0 hK, projP_cosMode_K 0 hK,
      projP_inclusion, (mem_nullCompl_iff K _).mp u_r.2, map_zero, add_zero]
  rw [kawaharaBifB_def, kawaharaAuxG_eq, map_add, map_add, projP_shiftedLin, zero_add,
    map_smul, h_inc]

/-- Every value of `kawaharaBifB K` lies in `cokerSpan K`. -/
theorem kawaharaBifB_mem_cokerSpan (K : ℕ) (u_r : nullCompl K) (a b c_r : ℝ) :
    kawaharaBifB K u_r a b c_r ∈ cokerSpan K := by
  rw [kawaharaBifB_def, mem_cokerSpan_iff]
  exact ⟨_, _, rfl⟩

/-- Decomposition `G = 0 ↔ 𝒜 = 0 ∧ ℬ = 0`. -/
theorem kawaharaAuxG_eq_zero_iff (K : ℕ) (u_r : nullCompl K) (a b c_r : ℝ) :
    kawaharaAuxG K u_r a b c_r = 0 ↔
      kawaharaAuxA K u_r a b c_r = 0 ∧ kawaharaBifB K u_r a b c_r = 0 := by
  constructor
  · intro h; simp [kawaharaAuxA_def, kawaharaBifB_def, h]
  · rintro ⟨hA, hB⟩
    rw [← projP_add_projQ 0 K (kawaharaAuxG K u_r a b c_r), ← kawaharaBifB_def,
      ← kawaharaAuxA_def, hB, hA, add_zero]

/-- Equivalence between `kawaharaAuxA = 0` and vanishing of `rangeEquationMap` on
`kawaharaSplitting K hK`. -/
theorem kawaharaAuxA_eq_zero_iff_rangeEquationMap {K : ℕ} (hK : 2 ≤ K)
    (u_r : nullCompl K) (a b c_r : ℝ) :
    kawaharaAuxA K u_r a b c_r = 0 ↔
      (kawaharaSplitting K hK).rangeEquationMap
        ((baseSpeed K + c_r,
          ⟨a • EvenCircleSobolev.cosMode 4 1 + b • EvenCircleSobolev.cosMode 4 K, by
            rw [spatialFDeriv_kawaharaOp, mem_ker_shiftedLin_iff hK]
            exact ⟨a, b, rfl⟩⟩),
          ⟨(u_r : EvenCircleSobolev 4), by
            rw [domCompl_kawaharaSplitting]; exact u_r.2⟩) = 0 := by
  let S := kawaharaSplitting K hK
  rw [S.rangeEquationMap_def, S.equivRange.symm.map_eq_zero_iff, Subtype.ext_iff,
    ZeroMemClass.coe_zero, coe_projRange_kawaharaSplitting, zero_add]
  rfl

/-- Scalar cosine-coefficient characterization of `kawaharaBifB K u_r a b c_r = 0` for `2 ≤ K`. -/
theorem kawaharaBifB_eq_zero_iff {K : ℕ} (hK : 2 ≤ K) (u_r : nullCompl K) (a b c_r : ℝ) :
    kawaharaBifB K u_r a b c_r = 0 ↔
      EvenCircleSobolev.cosCoeffCLM 4 1
          ((a • EvenCircleSobolev.cosMode 4 1 + b • EvenCircleSobolev.cosMode 4 K +
            (u_r : EvenCircleSobolev 4)) ^ 2) + a * c_r = 0 ∧
        EvenCircleSobolev.cosCoeffCLM 4 K
          ((a • EvenCircleSobolev.cosMode 4 1 + b • EvenCircleSobolev.cosMode 4 K +
            (u_r : EvenCircleSobolev 4)) ^ 2) + b * c_r = 0 := by
  rw [kawaharaBifB_eq hK]
  have h1K : (1 : ℕ) ≠ K := by omega
  constructor
  · intro h
    have h1 := congrArg (EvenCircleSobolev.cosCoeffCLM 0 1) h
    have hK' := congrArg (EvenCircleSobolev.cosCoeffCLM 0 K) h
    simp only [map_add, map_smul, smul_eq_mul, EvenCircleSobolev.cosCoeffCLM_cosMode,
      ↓reduceIte, mul_one, h1K, h1K.symm, mul_zero, add_zero, zero_add,
      cosCoeffCLM_projP_one 0 hK, cosCoeffCLM_projP_K 0 hK,
      EvenCircleSobolev.cosCoeffCLM_inclusion, map_zero] at h1 hK'
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, hK'⟩
    have hp1 : EvenCircleSobolev.cosCoeffCLM 0 1
        (EvenCircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 4)
          ((a • EvenCircleSobolev.cosMode 4 1 + b • EvenCircleSobolev.cosMode 4 K +
            (u_r : EvenCircleSobolev 4)) ^ 2)) = -(a * c_r) := by
      rw [EvenCircleSobolev.cosCoeffCLM_inclusion]; linarith
    have hpK : EvenCircleSobolev.cosCoeffCLM 0 K
        (EvenCircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 4)
          ((a • EvenCircleSobolev.cosMode 4 1 + b • EvenCircleSobolev.cosMode 4 K +
            (u_r : EvenCircleSobolev 4)) ^ 2)) = -(b * c_r) := by
      rw [EvenCircleSobolev.cosCoeffCLM_inclusion]; linarith
    rw [projP_apply, hp1, hpK]
    simp only [smul_add, smul_smul, neg_smul]
    rw [mul_comm c_r a, mul_comm c_r b]
    abel

/-- Analyticity of `kawaharaAuxG` on `nullCompl K × ℝ × ℝ × ℝ`. -/
theorem analyticOnNhd_kawaharaAuxG (K : ℕ) :
    AnalyticOnNhd ℝ (fun p : nullCompl K × ℝ × ℝ × ℝ ↦
      kawaharaAuxG K p.1 p.2.1 p.2.2.1 p.2.2.2) Set.univ := by
  intro p _
  let q : nullCompl K × ℝ × ℝ × ℝ → ℝ × EvenCircleSobolev 4 := fun x ↦
    (baseSpeed K + x.2.2.2,
      x.2.1 • EvenCircleSobolev.cosMode 4 1 + x.2.2.1 • EvenCircleSobolev.cosMode 4 K +
        (x.1 : EvenCircleSobolev 4))
  have hq : AnalyticAt ℝ q p := by
    have h21 : AnalyticAt ℝ (fun x : nullCompl K × ℝ × ℝ × ℝ ↦ x.2.1) p :=
      analyticAt_fst.comp analyticAt_snd
    have h221 : AnalyticAt ℝ (fun x : nullCompl K × ℝ × ℝ × ℝ ↦ x.2.2.1) p :=
      analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)
    have h222 : AnalyticAt ℝ (fun x : nullCompl K × ℝ × ℝ × ℝ ↦ x.2.2.2) p :=
      analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd)
    have hfst : AnalyticAt ℝ (fun x : nullCompl K × ℝ × ℝ × ℝ ↦ baseSpeed K + x.2.2.2) p :=
      analyticAt_const.add h222
    have hsnd : AnalyticAt ℝ (fun x : nullCompl K × ℝ × ℝ × ℝ ↦
        x.2.1 • EvenCircleSobolev.cosMode 4 1 + x.2.2.1 • EvenCircleSobolev.cosMode 4 K +
          (x.1 : EvenCircleSobolev 4)) p :=
      ((h21.smul analyticAt_const).add (h221.smul analyticAt_const)).add
        (((nullCompl K).subtypeL.analyticAt p.1).comp analyticAt_fst)
    exact hfst.prod hsnd
  exact (analyticAt_kawaharaOp K (q p)).comp hq

/-- Global real-analyticity of `kawaharaAuxA K` on `nullCompl K × ℝ × ℝ × ℝ`. -/
theorem analyticOnNhd_kawaharaAuxA (K : ℕ) :
    AnalyticOnNhd ℝ (fun p : nullCompl K × ℝ × ℝ × ℝ ↦
      kawaharaAuxA K p.1 p.2.1 p.2.2.1 p.2.2.2) Set.univ :=
  fun p hp ↦ ((projQ 0 K).analyticAt _).comp (analyticOnNhd_kawaharaAuxG K p hp)

/-- Global real-analyticity of `kawaharaBifB K` on `nullCompl K × ℝ × ℝ × ℝ`. -/
theorem analyticOnNhd_kawaharaBifB (K : ℕ) :
    AnalyticOnNhd ℝ (fun p : nullCompl K × ℝ × ℝ × ℝ ↦
      kawaharaBifB K p.1 p.2.1 p.2.2.1 p.2.2.2) Set.univ :=
  fun p hp ↦ ((projP 0 K).analyticAt _).comp (analyticOnNhd_kawaharaAuxG K p hp)

end LyapunovSchmidtSplittingSetup

end Papers.arxiv_2411_13508

end
