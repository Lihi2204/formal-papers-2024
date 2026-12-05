module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Mateljević, N. Mutavdžić, B. Purtić,
   "Green function for $T_\alpha$-Laplacian in higher dimensions", arXiv:2410.01271,
   https://arxiv.org/abs/2410.01271. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Papers.arxiv_2410_01271.BoundaryRegularity
public import Papers.arxiv_2410_01271.OperatorsAndGreenIdentity
public import Papers.arxiv_2410_01271.SphericalHarmonicDecay
public import TauCeti.RingTheory.MvPolynomial.Harmonic

import PaperLib.Analysis.MvPolynomial.SphericalHarmonic
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Connection
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Contiguous
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.MvPolynomial.Jacobian
import TauCeti.Analysis.MvPolynomial.Sphere

/-!
# Sharp Liu–Peng Boundary-Regularity Characterization

This module formalizes under standard Lean axioms the sharp boundary-regularity characterization
for the Liu–Peng operator $\Delta_\gamma$ on $\mathbb{B}^n$ ($n \ge 2$, $\gamma > -1/2$) quoted
as Theorem 1.1 in the introduction of M. Mateljević, N. Mutavdžić, and B. Purtić, *"Green
function for $T_\alpha$-Laplacian in higher dimensions"* (`arXiv:2410.01271v1`).

As certified by `liu_peng_printed_H2_counterexample` in `BoundaryRegularity.lean`, the printed
condition `(H2)` in the introduction (stating merely that the boundary datum $f$ has a finite
spherical-harmonic expansion) is false for $n = 3$, $\gamma = 1/2$, $f(x) = x_0$. The sharp
second condition `(H2_sharp)` requires $\gamma = m + n/2 - 1$ for some $m \in \mathbb{N}$
together with vanishing of all spherical-harmonic modes of $f$ of degree strictly exceeding $m$.

## Main declarations

* `Papers.«arxiv-2410.01271».liu_peng_smooth_dirichlet_iff`: sharp two-way characterization of
  $C^\infty(\overline{\mathbb{B}^n})$ regularity for nonzero smooth Dirichlet data and
  $\gamma > -1/2$: either $\gamma \in \mathbb{N}$ `(H1)` or $\gamma = m + n/2 - 1$ with
  `HasFiniteHarmonicExpansionLe n m f` `(H2_sharp)`.
* `Papers.«arxiv-2410.01271».liu_peng_smooth_dirichlet_witness_H1`,
  `Papers.«arxiv-2410.01271».liu_peng_smooth_dirichlet_witness_H2_sharp`: non-vacuity witnesses
  instantiating both branches of `liu_peng_smooth_dirichlet_iff`.

## Source correspondence

* Introduction, Theorem 1.1 (Liu–Peng 2004, `main.tex` lines 267–275): sharp characterization
  `liu_peng_smooth_dirichlet_iff` (using `HasFiniteHarmonicExpansionLe` from
  `SphericalHarmonicDecay.lean`).

## Formalization notes

* The printed condition `(H2)` in the introduction (`main.tex` lines 273–275) omits both the
  parameter quantization $\gamma = m + n/2 - 1$ ($m \in \mathbb{N}$) and the degree cap
  $\deg \le m$; see `liu_peng_printed_H2_counterexample` in `BoundaryRegularity.lean` and the
  sharp characterization `liu_peng_smooth_dirichlet_iff`.
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient MvPolynomial RealInnerProductSpace

namespace Papers.arxiv_2410_01271

private lemma continuous_sphere_eval_poly {n : ℕ} (q : MvPolynomial (Fin n) ℝ) :
    Continuous (fun ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ MvPolynomial.eval ζ.1 q) := by
  have heq : (fun ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ MvPolynomial.eval ζ.1 q) =
      ⇑(MvPolynomial.sphereEval q) := by
    ext ζ
    exact (MvPolynomial.sphereEval_apply q ζ).symm
  rw [heq]
  exact (MvPolynomial.sphereEval q).continuous

/-! ### 1. Necessity (`→`): Hypergeometric Derivative Blow-up -/

section Necessity

private lemma ascPochhammer_eval_ne_zero_of_forall_add_ne_zero {a : ℝ}
    (ha : ∀ r : ℕ, a + (r : ℝ) ≠ 0) (M : ℕ) :
    (ascPochhammer ℝ M).eval a ≠ 0 := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_ne_zero ih (ha m)

private lemma uniqueDiffOn_closedBall_unit {n : ℕ} :
    UniqueDiffOn ℝ (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  uniqueDiffOn_convex (convex_closedBall 0 1)
    ⟨0, mem_interior.mpr ⟨ball 0 1, ball_subset_closedBall, isOpen_ball, mem_ball_self zero_lt_one⟩⟩

private lemma exists_neg_nat_of_contDiffOn_of_integral_ne_zero {n : ℕ} (hn : 2 ≤ n)
    {γ : ℝ} (hγ : -(1 / 2 : ℝ) < γ) (hγ_not_nat : ¬ ∃ N : ℕ, γ = (N : ℝ))
    {f u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_harm : IsLiuPengHarmonic γ u) (hu_smooth : ContDiffOn ℝ ∞ u (closedBall 0 1))
    (hu_bdry : ∀ ζ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, u ζ = f ζ)
    {k : ℕ} {p : MvPolynomial (Fin n) ℝ} (hp : p ∈ MvPolynomial.harmonicSubmodule (Fin n) ℝ k)
    (hproj_ne : ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      f ζ.1 * MvPolynomial.eval ζ.1 p
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere ≠ 0) :
    ∃ j : ℕ, (n : ℝ) / 2 - 1 - γ + k = -(j : ℝ) := by
  let X := EuclideanSpace ℝ (Fin n)
  let μS := (volume : Measure X).toSphere
  have hn_r : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  by_contra hno
  push Not at hno
  let a : ℝ := -γ
  let b : ℝ := (n : ℝ) / 2 - 1 - γ + k
  let c₀ : ℝ := (n : ℝ) / 2 + k
  have ha_ne : ∀ r : ℕ, a + (r : ℝ) ≠ 0 := fun r hr ↦
    hγ_not_nat ⟨r, by dsimp [a] at hr; linarith⟩
  have hb_ne : ∀ r : ℕ, b + (r : ℝ) ≠ 0 := fun r hr ↦
    hno r (by dsimp [b] at hr; linarith)
  have hc_ne : ∀ r : ℕ, c₀ + (r : ℝ) ≠ 0 := fun r ↦ by dsimp [c₀]; positivity
  let M : ℕ := Nat.ceil (max (2 * γ + 1) (γ + 1))
  have hM_ge1 : 2 * γ + 1 ≤ (M : ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
  have hM_ge2 : γ + 1 ≤ (M : ℝ) := (le_max_right _ _).trans (Nat.le_ceil _)
  have haM : 0 < a + (M : ℝ) := by dsimp [a]; linarith
  have hbM : 0 < b + (M : ℝ) := by dsimp [b]; linarith
  have hcM : 0 < c₀ + (M : ℝ) := by dsimp [c₀]; positivity
  have hcabM : c₀ + (M : ℝ) ≤ (a + (M : ℝ)) + (b + (M : ℝ)) := by dsimp [a, b, c₀]; linarith
  let W : Set (ℝ × X) := Icc (1 / 4 : ℝ) 1 ×ˢ closedBall (0 : X) 1
  have hW_ud : UniqueDiffOn ℝ W :=
    (uniqueDiffOn_Icc (by norm_num)).prod uniqueDiffOn_closedBall_unit
  have hrpow_pos : ContDiffOn ℝ ∞ (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) (Icc (1 / 4 : ℝ) 1) :=
    fun t ht ↦ (contDiffAt_id.rpow_const_of_ne (by linarith [ht.1] : t ≠ 0)).contDiffWithinAt
  have hrpow_neg : ContDiffOn ℝ ∞ (fun t : ℝ ↦ t ^ (-(k : ℝ) / 2)) (Icc (1 / 4 : ℝ) 1) :=
    fun t ht ↦ (contDiffAt_id.rpow_const_of_ne (by linarith [ht.1] : t ≠ 0)).contDiffWithinAt
  have hF_cd : ContDiffOn ℝ ∞ (fun q : ℝ × X ↦ u ((q.1 ^ (1 / 2 : ℝ)) • q.2)) W := by
    have hmap1 : ContDiffOn ℝ ∞ (fun q : ℝ × X ↦ q.1 ^ (1 / 2 : ℝ)) W :=
      hrpow_pos.comp contDiff_fst.contDiffOn fun q hq ↦ hq.1
    have hmap : ContDiffOn ℝ ∞ (fun q : ℝ × X ↦ (q.1 ^ (1 / 2 : ℝ)) • q.2) W :=
      hmap1.smul contDiff_snd.contDiffOn
    refine hu_smooth.comp hmap fun q hq ↦ ?_
    have ht0 : 0 ≤ q.1 := by linarith [hq.1.1]
    have htp : 0 ≤ q.1 ^ (1 / 2 : ℝ) := Real.rpow_nonneg ht0 _
    have htp1 : q.1 ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one ht0 hq.1.2 (by norm_num)
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg htp]
    calc q.1 ^ (1 / 2 : ℝ) * ‖q.2‖ ≤ 1 * 1 :=
          mul_le_mul htp1 (mem_closedBall_zero_iff.mp hq.2) (norm_nonneg q.2) zero_le_one
      _ = 1 := one_mul 1
  have hp_int : Integrable (fun ζ : sphere (0 : X) 1 ↦ MvPolynomial.eval ζ.1 p) μS :=
    (continuous_sphere_eval_poly p).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_cd : ContDiffOn ℝ ∞
      (fun t : ℝ ↦ ∫ ζ : sphere (0 : X) 1,
        u ((t ^ (1 / 2 : ℝ)) • ζ.1) * MvPolynomial.eval ζ.1 p ∂μS) (Icc (1 / 4 : ℝ) 1) := by
    have hraw := Convex.contDiffOn_integral_smul_of_contDiffOn (μ := μS) (n := (⊤ : ℕ∞))
      (g := fun ζ : sphere (0 : X) 1 ↦ MvPolynomial.eval ζ.1 p) (ι := Subtype.val)
      hp_int continuous_subtype_val (convex_Icc _ _) (uniqueDiffOn_Icc (by norm_num)) hW_ud hF_cd
      (fun t ht ζ ↦ ⟨ht, sphere_subset_closedBall ζ.2⟩)
    refine hraw.congr fun t _ ↦ integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ ?_)
    simp [smul_eq_mul, mul_comm]
  let h : ℝ → ℝ := fun t ↦ t ^ (-(k : ℝ) / 2) *
    ∫ ζ : sphere (0 : X) 1, u ((t ^ (1 / 2 : ℝ)) • ζ.1) * MvPolynomial.eval ζ.1 p ∂μS
  have hh_cd : ContDiffOn ℝ ∞ h (Icc (1 / 4 : ℝ) 1) := hrpow_neg.mul hint_cd
  have hh_cdM : ContDiffOn ℝ M h (Icc (1 / 4 : ℝ) 1) := hh_cd.of_le (by simp)
  have hcont_dM : ContinuousOn (iteratedDerivWithin M h (Icc (1 / 4 : ℝ) 1)) (Icc (1 / 4 : ℝ) 1) :=
    hh_cdM.continuousOn_iteratedDerivWithin (by simp) (uniqueDiffOn_Icc (by norm_num))
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_dM
  let c : ℝ := ∫ ζ : sphere (0 : X) 1, f ζ.1 * MvPolynomial.eval ζ.1 p ∂μS
  let K : ℝ := (c / liuPengModeBoundary n γ k) *
    ((ascPochhammer ℝ M).eval a * (ascPochhammer ℝ M).eval b / (ascPochhammer ℝ M).eval c₀)
  have hK_ne : K ≠ 0 := mul_ne_zero
    (div_ne_zero hproj_ne (liuPengModeBoundary_pos hn hγ k).ne')
    (div_ne_zero (mul_ne_zero (ascPochhammer_eval_ne_zero_of_forall_add_ne_zero ha_ne M)
      (ascPochhammer_eval_ne_zero_of_forall_add_ne_zero hb_ne M))
      (ascPochhammer_eval_ne_zero_of_forall_add_ne_zero hc_ne M))
  have huf : ∫ ζ : sphere (0 : X) 1, u ζ.1 * MvPolynomial.eval ζ.1 p ∂μS = c :=
    integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ by dsimp only; rw [hu_bdry ζ.1 ζ.2])
  have hdM_eq : ∀ t ∈ Ioo (1 / 4 : ℝ) 1,
      iteratedDerivWithin M h (Icc (1 / 4 : ℝ) 1) t =
        K * ordinaryHypergeometric (a + M) (b + M) (c₀ + M) t := by
    intro t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hh_ev : h =ᶠ[𝓝 t] fun s : ℝ ↦
        (c / liuPengModeBoundary n γ k) * ordinaryHypergeometric a b c₀ s := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      have hs_pos : 0 < s := by linarith [hs.1]
      have hsr_pos : 0 < s ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hs_pos _
      have hsr_lt : s ^ (1 / 2 : ℝ) < 1 := Real.rpow_lt_one hs_pos.le hs.2 (by norm_num)
      have hsq : (s ^ (1 / 2 : ℝ)) ^ 2 = s := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hs_pos.le]; norm_num
      have hpow_cancel : s ^ (-(k : ℝ) / 2) * (s ^ (1 / 2 : ℝ)) ^ k = 1 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hs_pos.le, ← Real.rpow_add hs_pos]
        have hexp : -(k : ℝ) / 2 + 1 / 2 * (k : ℝ) = 0 := by ring
        rw [hexp, Real.rpow_zero]
      have hmode := integral_sphere_mul_harmonic_of_isLiuPengHarmonic hn hγ hu_harm
        hu_smooth.continuousOn hp ⟨hsr_pos.le, hsr_lt⟩
      dsimp only [h]
      rw [hmode, hsq, huf, liuPengModeProfile_apply]
      calc s ^ (-(k : ℝ) / 2) *
            ((s ^ (1 / 2 : ℝ)) ^ k * ordinaryHypergeometric a b c₀ s /
              liuPengModeBoundary n γ k * c)
          = (s ^ (-(k : ℝ) / 2) * (s ^ (1 / 2 : ℝ)) ^ k) *
              ((c / liuPengModeBoundary n γ k) * ordinaryHypergeometric a b c₀ s) := by ring
        _ = (c / liuPengModeBoundary n γ k) * ordinaryHypergeometric a b c₀ s := by
            rw [hpow_cancel, one_mul]
    have ht_norm : ‖t‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos ht_pos]; exact ht.2
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num))
      (hh_cdM.contDiffAt (Icc_mem_nhds ht.1 ht.2)) ⟨ht.1.le, ht.2.le⟩,
      hh_ev.iteratedDeriv_eq M, iteratedDeriv_const_mul_field,
      Hypergeometric.iteratedDeriv_ordinaryHypergeometric a b hc_ne M ht_norm]
    dsimp only [K]; ring
  have hF_top : Tendsto (ordinaryHypergeometric (a + M) (b + M) (c₀ + M) : ℝ → ℝ)
      (𝓝[<] 1) atTop :=
    tendsto_ordinaryHypergeometric_atTop_of_le_add haM hbM hcM hcabM
  have habs_top : Tendsto (fun t : ℝ ↦ |iteratedDerivWithin M h (Icc (1 / 4 : ℝ) 1) t|)
      (𝓝[<] 1) atTop := by
    have hmul : Tendsto (fun t : ℝ ↦ |K| * ordinaryHypergeometric (a + M) (b + M) (c₀ + M) t)
        (𝓝[<] 1) atTop :=
      Tendsto.const_mul_atTop (abs_pos.mpr hK_ne) hF_top
    refine hmul.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (1 / 4 : ℝ) < 1 by norm_num),
      (Filter.tendsto_atTop.mp hF_top 0)] with t ht hF0
    conv_rhs => rw [hdM_eq t ht, abs_mul, abs_of_nonneg hF0]
  obtain ⟨t, ht_gt, ht_mem⟩ :=
    ((Filter.tendsto_atTop.mp habs_top (|B| + 1)).and
      (Ioo_mem_nhdsLT (show (1 / 4 : ℝ) < 1 by norm_num))).exists
  have hle : |iteratedDerivWithin M h (Icc (1 / 4 : ℝ) 1) t| ≤ B := by
    simpa [Real.norm_eq_abs] using hB t ⟨ht_mem.1.le, ht_mem.2.le⟩
  linarith [le_abs_self B]

private lemma liu_peng_smooth_dirichlet_mp {n : ℕ} (hn : 2 ≤ n) {γ : ℝ} (hγ : -(1 / 2 : ℝ) < γ)
    {f u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_smooth : ∀ ζ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ContDiffAt ℝ ∞ f ζ)
    (hf_ne : ∃ ζ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f ζ ≠ 0)
    (hu_harm : IsLiuPengHarmonic γ u) (hu_smooth : ContDiffOn ℝ ∞ u (closedBall 0 1))
    (hu_bdry : ∀ ζ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, u ζ = f ζ) :
    (∃ N : ℕ, γ = (N : ℝ)) ∨
      (∃ m : ℕ, γ = (m : ℝ) + (n : ℝ) / 2 - 1 ∧ HasFiniteHarmonicExpansionLe n m f) := by
  by_cases hnat : ∃ N : ℕ, γ = (N : ℝ)
  · exact Or.inl hnat
  · right
    let X := EuclideanSpace ℝ (Fin n)
    let μS := (volume : Measure X).toSphere
    have hf_cont : ContinuousOn f (sphere 0 1) := fun ζ hζ ↦
      (hf_smooth ζ hζ).continuousAt.continuousWithinAt
    let g : C(sphere (0 : X) 1, ℝ) :=
      ⟨fun ζ ↦ f ζ.1, hf_cont.comp_continuous continuous_subtype_val fun ζ ↦ ζ.2⟩
    have hg_ne : g ≠ 0 := by
      obtain ⟨ζ, hζ, hne⟩ := hf_ne
      intro hg0
      exact hne (by simpa [g] using congrArg (fun φ : C(sphere (0 : X) 1, ℝ) ↦ φ ⟨ζ, hζ⟩) hg0)
    have hex_mode : ∃ k : ℕ, ∃ p ∈ MvPolynomial.harmonicSubmodule (Fin n) ℝ k,
        ∫ ζ : sphere (0 : X) 1, f ζ.1 * MvPolynomial.eval ζ.1 p ∂μS ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hg_ne (continuousMap_eq_zero_of_forall_integral_harmonic_eq_zero (by omega) g hall)
    obtain ⟨k₀, p₀, hp₀, hproj₀⟩ := hex_mode
    obtain ⟨j₀, hj₀⟩ := exists_neg_nat_of_contDiffOn_of_integral_ne_zero hn hγ hnat
      hu_harm hu_smooth hu_bdry hp₀ hproj₀
    refine ⟨k₀ + j₀, by push_cast; linarith, ?_⟩
    rw [hasFiniteHarmonicExpansionLe_iff]
    intro k hkm p hp
    by_contra hne
    obtain ⟨j, hj⟩ := exists_neg_nat_of_contDiffOn_of_integral_ne_zero hn hγ hnat
      hu_harm hu_smooth hu_bdry hp hne
    have hgt : (k₀ + j₀ : ℝ) < (k : ℝ) := by exact_mod_cast hkm
    have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith

end Necessity

/-! ### 2. Sufficiency (`←`), Case `(H2_sharp)`: Terminating Finite-Mode Solutions -/

section SufficiencyH2

private lemma liuPengModeProfile_eq_sum_of_neg_nat_left (n N k : ℕ) (t : ℝ) :
    liuPengModeProfile n (N : ℝ) k t =
      ∑ j ∈ Finset.range (N + 1),
        ordinaryHypergeometricCoefficient (-(N : ℝ))
          ((n : ℝ) / 2 - 1 - (N : ℝ) + k) ((n : ℝ) / 2 + k) j * t ^ j := by
  rw [liuPengModeProfile_apply]
  exact Hypergeometric.ordinaryHypergeometric_neg_natCast_eq_sum N _ _ t

private lemma liuPengModeProfile_eq_sum_of_neg_nat_right (n m k : ℕ) (hkm : k ≤ m) (t : ℝ) :
    liuPengModeProfile n ((m : ℝ) + (n : ℝ) / 2 - 1) k t =
      ∑ j ∈ Finset.range (m - k + 1),
        ordinaryHypergeometricCoefficient (-((m - k : ℕ) : ℝ))
          (-((m : ℝ) + (n : ℝ) / 2 - 1)) ((n : ℝ) / 2 + k) j * t ^ j := by
  rw [liuPengModeProfile_apply, ordinaryHypergeometric_symm]
  have hb : (n : ℝ) / 2 - 1 - ((m : ℝ) + (n : ℝ) / 2 - 1) + (k : ℝ) = -((m - k : ℕ) : ℝ) := by
    rw [Nat.cast_sub hkm]; ring
  rw [hb]
  exact Hypergeometric.ordinaryHypergeometric_neg_natCast_eq_sum (m - k) _ _ t

private lemma liuPengModeProfile_at_one_of_continuous {n : ℕ} (hn : 2 ≤ n)
    {γ : ℝ} (hγ : -(1 / 2 : ℝ) < γ) (k : ℕ)
    (hcont : Continuous (liuPengModeProfile n γ k)) :
    liuPengModeProfile n γ k 1 = liuPengModeBoundary n γ k :=
  tendsto_nhds_unique (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_liuPengModeProfile_at_one hn hγ k)

private lemma isLiuPengHarmonic_finset_sum {n : ℕ} {ι : Type*} {γ : ℝ}
    (s : Finset ι) (u : ι → EuclideanSpace ℝ (Fin n) → ℝ)
    (hu : ∀ i ∈ s, IsLiuPengHarmonic γ (u i)) :
    IsLiuPengHarmonic γ (fun x ↦ ∑ i ∈ s, u i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [isLiuPengHarmonic_iff]
    refine ⟨contDiffOn_const, fun x _ ↦ ?_⟩
    simp
  | insert a s ha ih =>
    have hua := hu a (Finset.mem_insert_self a s)
    have hus := ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)
    have hsum : (fun x ↦ ∑ i ∈ insert a s, u i x) = u a + fun x ↦ ∑ i ∈ s, u i x := by
      ext x; simp [Finset.sum_insert ha]
    rw [hsum, isLiuPengHarmonic_iff]
    rw [isLiuPengHarmonic_iff] at hua hus
    refine ⟨hua.1.add hus.1, fun x hx ↦ ?_⟩
    rw [liuPengOp_add γ (hua.1.contDiffAt (isOpen_ball.mem_nhds hx))
      (hus.1.contDiffAt (isOpen_ball.mem_nhds hx)), hua.2 x hx, hus.2 x hx, add_zero]

private lemma liu_peng_smooth_dirichlet_mpr_H2 {n m : ℕ} (hn : 2 ≤ n)
    {γ : ℝ} (hγ : -(1 / 2 : ℝ) < γ) (hγm : γ = (m : ℝ) + (n : ℝ) / 2 - 1)
    {f u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_smooth : ∀ ζ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ContDiffAt ℝ ∞ f ζ)
    (hu_harm : IsLiuPengHarmonic γ u) (hu_cont : ContinuousOn u (closedBall 0 1))
    (hu_bdry : ∀ ζ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, u ζ = f ζ)
    (hfin : HasFiniteHarmonicExpansionLe n m f) :
    ContDiffOn ℝ ∞ u (closedBall 0 1) := by
  let X := EuclideanSpace ℝ (Fin n)
  have hf_cont : ContinuousOn f (sphere 0 1) := fun ζ hζ ↦
    (hf_smooth ζ hζ).continuousAt.continuousWithinAt
  obtain ⟨p, hp, hsum⟩ :=
    (hasFiniteHarmonicExpansionLe_iff_exists_sum_harmonic (by omega) hf_cont).mp hfin
  let w : X → ℝ := fun x ↦ ∑ k : Fin (m + 1),
    (liuPengModeProfile n γ k.1 (‖x‖ ^ 2) / liuPengModeBoundary n γ k.1) *
      MvPolynomial.eval x (p k)
  have hg_cd : ∀ k : Fin (m + 1), ContDiff ℝ ∞ (liuPengModeProfile n γ k.1) := by
    intro k
    have heq : liuPengModeProfile n γ k.1 = fun t : ℝ ↦
        ∑ j ∈ Finset.range (m - k.1 + 1),
          ordinaryHypergeometricCoefficient (-((m - k.1 : ℕ) : ℝ))
            (-((m : ℝ) + (n : ℝ) / 2 - 1)) ((n : ℝ) / 2 + k.1) j * t ^ j := by
      ext t; rw [hγm, liuPengModeProfile_eq_sum_of_neg_nat_right n m k.1 (Nat.lt_succ_iff.mp k.2)]
    rw [heq]
    exact ContDiff.sum fun j _ ↦ contDiff_const.mul (contDiff_id.pow j)
  have hw_cd : ContDiff ℝ ∞ w := by
    refine ContDiff.sum fun k _ ↦ ?_
    have hp_cd : ContDiff ℝ ∞ (fun x : X ↦ MvPolynomial.eval x (p k)) :=
      (AnalyticOnNhd.eval_continuousLinearMap
        (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap (p k)).contDiff
    exact (((hg_cd k).comp (contDiff_norm_sq ℝ)).div_const _).mul hp_cd
  have hw_harm : IsLiuPengHarmonic γ w := by
    refine isLiuPengHarmonic_finset_sum Finset.univ _ fun k _ ↦ ?_
    have hmode := isLiuPengHarmonic_mode_mul_harmonic hn γ (hp k)
    rw [isLiuPengHarmonic_iff_isTAlphaHarmonic] at hmode ⊢
    have hsmul := hmode.smul (liuPengModeBoundary n γ k.1)⁻¹
    have heq : ((liuPengModeBoundary n γ k.1)⁻¹ •
        fun x : X ↦ liuPengModeProfile n γ k.1 (‖x‖ ^ 2) * MvPolynomial.eval x (p k)) =
        fun x : X ↦ (liuPengModeProfile n γ k.1 (‖x‖ ^ 2) / liuPengModeBoundary n γ k.1) *
          MvPolynomial.eval x (p k) := by
      ext x; simp only [Pi.smul_apply, smul_eq_mul]; ring
    rwa [heq] at hsmul
  have hw_bdry : ∀ ζ ∈ sphere (0 : X) 1, w ζ = f ζ := by
    intro ζ hζ
    rw [hsum ζ hζ]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hnorm1 : ‖ζ‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp hζ, one_pow]
    have hg1 : liuPengModeProfile n γ k.1 1 = liuPengModeBoundary n γ k.1 :=
      liuPengModeProfile_at_one_of_continuous hn hγ k.1 (hg_cd k).continuous
    rw [hnorm1, hg1, div_self (liuPengModeBoundary_pos hn hγ k.1).ne', one_mul]
  have hsub_harm : IsLiuPengHarmonic γ (u - w) := by
    rw [isLiuPengHarmonic_iff] at hu_harm hw_harm ⊢
    refine ⟨hu_harm.1.sub hw_harm.1, fun x hx ↦ ?_⟩
    rw [liuPengOp_sub γ (hu_harm.1.contDiffAt (isOpen_ball.mem_nhds hx))
      (hw_harm.1.contDiffAt (isOpen_ball.mem_nhds hx)), hu_harm.2 x hx, hw_harm.2 x hx, sub_self]
  have hu_eq_w : EqOn u w (closedBall 0 1) := fun x hx ↦ sub_eq_zero.mp <|
    eq_zero_of_isLiuPengHarmonic_eq_zero_sphere hn hγ hsub_harm
      (hu_cont.sub hw_cd.continuous.continuousOn)
      (fun ζ hζ ↦ by simp [hu_bdry ζ hζ, hw_bdry ζ hζ]) x hx
  exact hw_cd.contDiffOn.congr hu_eq_w

end SufficiencyH2

/-! ### 3. Sufficiency (`←`), Case `(H1)` ($\gamma = N \in \mathbb{N}$): Smooth Mode Series -/

section SufficiencyH1

/-! #### 3a. Mode Polynomial Bounds for $\gamma = N \in \mathbb{N}$ -/

private lemma gamma_add_nat_eq_ascPochhammer {x : ℝ} (hx : 0 < x) (N : ℕ) :
    Real.Gamma (x + (N : ℝ)) = (ascPochhammer ℝ N).eval x * Real.Gamma x := by
  induction N with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Real.Gamma_add_one (by positivity), ih,
      ascPochhammer_succ_eval]
    ring

private lemma ascPochhammer_abs_le {x M : ℝ} (hM : 0 ≤ M) (hx : |x| ≤ M) (d : ℕ) :
    |(ascPochhammer ℝ d).eval x| ≤ (M + (d : ℝ)) ^ d := by
  induction d with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval, abs_mul, pow_succ]
    have h1 : |(ascPochhammer ℝ m).eval x| ≤ (M + (m + 1 : ℕ)) ^ m :=
      ih.trans (pow_le_pow_left₀ (by positivity) (by push_cast; linarith) m)
    have h2 : |x + (m : ℝ)| ≤ M + (m + 1 : ℕ) := by
      have habs : |x + (m : ℝ)| ≤ |x| + |(m : ℝ)| := abs_add_le x (m : ℝ)
      have hm : |(m : ℝ)| = (m : ℝ) := abs_of_nonneg (Nat.cast_nonneg m)
      push_cast; linarith
    exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)

private lemma liuPengModeCoeff_div_boundary_bound {n : ℕ} (hn : 2 ≤ n) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ∀ j ∈ Finset.range (N + 1),
      |ordinaryHypergeometricCoefficient (-(N : ℝ))
          ((n : ℝ) / 2 - 1 - (N : ℝ) + k) ((n : ℝ) / 2 + k) j /
        liuPengModeBoundary n (N : ℝ) k| ≤ C * ((k : ℝ) + 1) ^ N := by
  let A : ℝ := (n : ℝ) + 2 * (N : ℝ) + 1
  have hA_pos : 0 < A := by dsimp [A]; positivity
  refine ⟨((N : ℝ) + (N : ℝ)) ^ N * A ^ N, by positivity, fun k j hj ↦ ?_⟩
  have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hn_r : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  set c : ℝ := (n : ℝ) / 2 + k
  set b : ℝ := (n : ℝ) / 2 - 1 - (N : ℝ) + k
  have hc_pos : 0 < c := by dsimp [c]; linarith
  have hcj_pos : 0 < (ascPochhammer ℝ j).eval c := ascPochhammer_pos j c hc_pos
  have hGamma_c : Real.Gamma (c + (N : ℝ)) = (ascPochhammer ℝ N).eval c * Real.Gamma c :=
    gamma_add_nat_eq_ascPochhammer hc_pos N
  have hGamma_2N : Real.Gamma (2 * (N : ℝ) + 1) = ((2 * N).factorial : ℝ) := by
    simpa [Nat.cast_mul, Nat.cast_ofNat] using Real.Gamma_nat_eq_factorial (2 * N)
  have hGamma_N : Real.Gamma ((N : ℝ) + 1) = (N.factorial : ℝ) := Real.Gamma_nat_eq_factorial N
  have hbdry : liuPengModeBoundary n (N : ℝ) k =
      ((2 * N).factorial : ℝ) / ((ascPochhammer ℝ N).eval c * (N.factorial : ℝ)) := by
    rw [liuPengModeBoundary_def, show (n : ℝ) / 2 + (k : ℝ) = c from rfl, hGamma_c,
      hGamma_2N, hGamma_N]
    have hGc_ne : Real.Gamma c ≠ 0 := (Real.Gamma_pos_of_pos hc_pos).ne'
    field_simp [hGc_ne]
  have hc_split : (ascPochhammer ℝ N).eval c =
      (ascPochhammer ℝ j).eval c * (ascPochhammer ℝ (N - j)).eval (c + (j : ℝ)) := by
    conv_lhs => rw [← Nat.add_sub_of_le hjN, Hypergeometric.ascPochhammer_eval_add]
  have hfac_le : (N.factorial : ℝ) ≤ ((2 * N).factorial : ℝ) :=
    Nat.cast_le.mpr (Nat.factorial_le (by omega))
  have hfac_ratio : (N.factorial : ℝ) / (((2 * N).factorial : ℝ) * (j.factorial : ℝ)) ≤ 1 := by
    have h1 : (1 : ℝ) ≤ (j.factorial : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos j)
    have h2 : (0 : ℝ) < ((2 * N).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    rw [div_le_one (by positivity)]
    nlinarith
  have hratio_eq : ordinaryHypergeometricCoefficient (-(N : ℝ)) b c j /
        liuPengModeBoundary n (N : ℝ) k =
      ((N.factorial : ℝ) / (((2 * N).factorial : ℝ) * (j.factorial : ℝ))) *
        ((ascPochhammer ℝ j).eval (-(N : ℝ)) * (ascPochhammer ℝ j).eval b *
          (ascPochhammer ℝ (N - j)).eval (c + (j : ℝ))) := by
    rw [hbdry, ordinaryHypergeometricCoefficient, hc_split]
    have h2N : ((2 * N).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hN : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hc_ne : (ascPochhammer ℝ j).eval c ≠ 0 := hcj_pos.ne'
    have hcnj_ne : (ascPochhammer ℝ (N - j)).eval (c + (j : ℝ)) ≠ 0 :=
      (ascPochhammer_pos (N - j) (c + j) (by positivity)).ne'
    field_simp [h2N, hN, hjf, hc_ne, hcnj_ne]
  rw [hratio_eq, abs_mul, abs_mul, abs_mul]
  have hfac_abs : |(N.factorial : ℝ) / (((2 * N).factorial : ℝ) * (j.factorial : ℝ))| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]; exact hfac_ratio
  have hN_abs : |(ascPochhammer ℝ j).eval (-(N : ℝ))| ≤ ((N : ℝ) + (N : ℝ)) ^ N := by
    have h1 := ascPochhammer_abs_le (x := -(N : ℝ)) (M := (N : ℝ)) (Nat.cast_nonneg N)
      (by rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg N)]) j
    have h2 : ((N : ℝ) + (j : ℝ)) ^ j ≤ ((N : ℝ) + (N : ℝ)) ^ j :=
      pow_le_pow_left₀ (by positivity) (by gcongr) j
    by_cases hN0 : N = 0
    · subst hN0; have : j = 0 := by omega
      subst this; simp
    · have hge1 : (1 : ℝ) ≤ (N : ℝ) + (N : ℝ) := by
        have : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hN0); linarith
      exact h1.trans (h2.trans (pow_le_pow_right₀ hge1 hjN))
  have hb_abs : |(ascPochhammer ℝ j).eval b| ≤ (A * ((k : ℝ) + 1)) ^ j := by
    have hble : |b| ≤ ((n : ℝ) / 2 + (N : ℝ) + (k : ℝ)) := by
      rw [abs_le]; dsimp [b]; constructor <;> linarith
    have h1 := ascPochhammer_abs_le (by positivity) hble j
    refine h1.trans (pow_le_pow_left₀ (by positivity) ?_ j)
    have hj_r : (j : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hjN
    dsimp [A]; nlinarith
  have hcnj_abs : |(ascPochhammer ℝ (N - j)).eval (c + (j : ℝ))| ≤
      (A * ((k : ℝ) + 1)) ^ (N - j) := by
    have hcle : |c + (j : ℝ)| ≤ (n : ℝ) / 2 + (k : ℝ) + (j : ℝ) := by
      rw [abs_of_nonneg (by positivity)]
    have h1 := ascPochhammer_abs_le (by positivity) hcle (N - j)
    refine h1.trans (pow_le_pow_left₀ (by positivity) ?_ (N - j))
    have hadd : (j : ℝ) + ((N - j : ℕ) : ℝ) = (N : ℝ) := by
      rw [← Nat.cast_add, Nat.add_sub_of_le hjN]
    dsimp [A]; nlinarith
  have hprod_bc : |(ascPochhammer ℝ j).eval b| *
        |(ascPochhammer ℝ (N - j)).eval (c + (j : ℝ))| ≤
      (A * ((k : ℝ) + 1)) ^ N := by
    calc |(ascPochhammer ℝ j).eval b| * |(ascPochhammer ℝ (N - j)).eval (c + (j : ℝ))|
        ≤ (A * ((k : ℝ) + 1)) ^ j * (A * ((k : ℝ) + 1)) ^ (N - j) :=
          mul_le_mul hb_abs hcnj_abs (abs_nonneg _) (by positivity)
      _ = (A * ((k : ℝ) + 1)) ^ (j + (N - j)) := (pow_add _ _ _).symm
      _ = (A * ((k : ℝ) + 1)) ^ N := by rw [Nat.add_sub_of_le hjN]
  have hmain : |(ascPochhammer ℝ j).eval (-(N : ℝ))| * |(ascPochhammer ℝ j).eval b| *
        |(ascPochhammer ℝ (N - j)).eval (c + (j : ℝ))| ≤
      ((N : ℝ) + (N : ℝ)) ^ N * (A * ((k : ℝ) + 1)) ^ N := by
    rw [mul_assoc]
    exact mul_le_mul hN_abs hprod_bc (by positivity) (by positivity)
  calc |(N.factorial : ℝ) / (((2 * N).factorial : ℝ) * (j.factorial : ℝ))| *
        (|(ascPochhammer ℝ j).eval (-(N : ℝ))| * |(ascPochhammer ℝ j).eval b| *
          |(ascPochhammer ℝ (N - j)).eval (c + (j : ℝ))|)
      ≤ 1 * (((N : ℝ) + (N : ℝ)) ^ N * (A * ((k : ℝ) + 1)) ^ N) :=
        mul_le_mul hfac_abs hmain (by positivity) zero_le_one
    _ = ((N : ℝ) + (N : ℝ)) ^ N * A ^ N * ((k : ℝ) + 1) ^ N := by rw [one_mul, mul_pow, mul_assoc]

private lemma modeProfile_div_boundary_iteratedFDeriv_bound {n : ℕ} (hn : 2 ≤ n) (N d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
      ‖iteratedFDeriv ℝ d
        (fun y : EuclideanSpace ℝ (Fin n) ↦
          liuPengModeProfile n (N : ℝ) k (‖y‖ ^ 2) / liuPengModeBoundary n (N : ℝ) k) x‖ ≤
        C * ((k : ℝ) + 1) ^ N := by
  let X := EuclideanSpace ℝ (Fin n)
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := liuPengModeCoeff_div_boundary_bound hn N
  have hex_B : ∀ j : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ closedBall (0 : X) 1,
      ‖iteratedFDeriv ℝ d (fun y : X ↦ (‖y‖ ^ 2) ^ j) x‖ ≤ B := by
    intro j
    have hcd : ContDiff ℝ ∞ (fun y : X ↦ (‖y‖ ^ 2) ^ j) := (contDiff_norm_sq ℝ).pow j
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : X) 1).exists_bound_of_continuousOn
      (hcd.continuous_iteratedFDeriv (by simp)).continuousOn
    exact ⟨max B 0, le_max_right _ _, fun x hx ↦ (hB x hx).trans (le_max_left _ _)⟩
  choose B hB_nn hB using hex_B
  refine ⟨C₀ * ∑ j ∈ Finset.range (N + 1), B j,
    mul_nonneg hC₀_nn (Finset.sum_nonneg fun j _ ↦ hB_nn j), fun k x hx ↦ ?_⟩
  let coeff : ℕ → ℝ := fun j ↦
    ordinaryHypergeometricCoefficient (-(N : ℝ)) ((n : ℝ) / 2 - 1 - (N : ℝ) + k)
      ((n : ℝ) / 2 + k) j / liuPengModeBoundary n (N : ℝ) k
  have heq : (fun y : X ↦ liuPengModeProfile n (N : ℝ) k (‖y‖ ^ 2) /
        liuPengModeBoundary n (N : ℝ) k) =
      fun y : X ↦ ∑ j ∈ Finset.range (N + 1), coeff j • (‖y‖ ^ 2) ^ j := by
    ext y
    rw [liuPengModeProfile_eq_sum_of_neg_nat_left n N k, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ by dsimp [coeff]; ring
  rw [heq]
  have hd_le : (d : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hcd_term : ∀ j ∈ Finset.range (N + 1),
      ContDiff ℝ d (fun y : X ↦ coeff j • (‖y‖ ^ 2) ^ j) := fun j _ ↦
    (((contDiff_norm_sq ℝ).pow j).const_smul (coeff j)).of_le hd_le
  rw [iteratedFDeriv_sum hcd_term, Finset.sum_apply]
  calc ‖∑ j ∈ Finset.range (N + 1),
          iteratedFDeriv ℝ d (fun y : X ↦ coeff j • (‖y‖ ^ 2) ^ j) x‖
      ≤ ∑ j ∈ Finset.range (N + 1),
          ‖iteratedFDeriv ℝ d (fun y : X ↦ coeff j • (‖y‖ ^ 2) ^ j) x‖ := norm_sum_le _ _
    _ = ∑ j ∈ Finset.range (N + 1),
          |coeff j| * ‖iteratedFDeriv ℝ d (fun y : X ↦ (‖y‖ ^ 2) ^ j) x‖ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        change ‖iteratedFDeriv ℝ d (coeff j • fun y : X ↦ (‖y‖ ^ 2) ^ j) x‖ = _
        rw [iteratedFDeriv_const_smul_apply (((contDiff_norm_sq ℝ).pow j).contDiffAt.of_le hd_le),
          norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ j ∈ Finset.range (N + 1), (C₀ * ((k : ℝ) + 1) ^ N) * B j :=
        Finset.sum_le_sum fun j hj ↦ mul_le_mul (hC₀ k j hj) (hB j x hx) (norm_nonneg _)
          (by positivity)
    _ = C₀ * (∑ j ∈ Finset.range (N + 1), B j) * ((k : ℝ) + 1) ^ N := by
        rw [← Finset.mul_sum]; ring

/-! #### 3b. Smoothness of Uniformly Convergent Series on `closedBall 0 1` -/

private lemma hasFDerivWithinAt_tsum_of_convex {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {s : Set E} (hs : Convex ℝ s) {g : ℕ → E → F}
    {g' : ℕ → E → E →L[ℝ] F} {u : ℕ → ℝ} (hu : Summable u)
    (hg : ∀ k, ∀ y ∈ s, HasFDerivAt (g k) (g' k y) y)
    (hg' : ∀ k, ∀ y ∈ s, ‖g' k y‖ ≤ u k)
    (hsum_g : ∀ y ∈ s, Summable (fun k ↦ g k y)) {x : E} (hx : x ∈ s) :
    HasFDerivWithinAt (fun y ↦ ∑' k, g k y) (∑' k, g' k x) s x := by
  have hsum_g' : Summable (fun k ↦ g' k x) := .of_norm_bounded hu fun k ↦ hg' k x hx
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨I, hI⟩ := (hu.hasSum.tendsto_sum_nat.eventually
    (Metric.ball_mem_nhds _ (show (0 : ℝ) < ε / 4 by positivity))).exists
  let sI : Finset ℕ := Finset.range I
  have hu_nn : ∀ k, 0 ≤ u k := fun k ↦ (norm_nonneg (g' k x)).trans (hg' k x hx)
  have htail_u : ∑' k : {k // k ∉ sI}, u k < ε / 4 := by
    have hsplit := hu.sum_add_tsum_subtype_compl sI
    have hdist : |∑ k ∈ sI, u k - ∑' k, u k| < ε / 4 := by
      simpa [Real.dist_eq, sI] using hI
    have hge : 0 ≤ ∑' k : {k // k ∉ sI}, u k := tsum_nonneg fun k ↦ hu_nn k.1
    rw [← hsplit, sub_add_cancel_left, abs_neg, abs_of_nonneg hge] at hdist
    exact hdist
  have hfin_fd : HasFDerivAt (fun y ↦ ∑ k ∈ sI, g k y) (∑ k ∈ sI, g' k x) x := by
    simpa [FunLike.coe_sum] using HasFDerivAt.fun_sum fun k _ ↦ hg k x hx
  have hfin_ev := (Asymptotics.isLittleO_iff.mp hfin_fd.isLittleO)
    (show (0 : ℝ) < ε / 2 by positivity)
  filter_upwards [nhdsWithin_le_nhds hfin_ev, self_mem_nhdsWithin] with y hy_fin hy_s
  have hsum_app : Summable (fun k ↦ g' k x (y - x)) :=
    (ContinuousLinearMap.apply ℝ F (y - x)).summable hsum_g'
  have hsum_diff : Summable (fun k ↦ g k y - g k x - g' k x (y - x)) :=
    ((hsum_g y hy_s).sub (hsum_g x hx)).sub hsum_app
  have htsum_eq : (∑' k, g k y) - (∑' k, g k x) - (∑' k, g' k x) (y - x) =
      ∑' k, (g k y - g k x - g' k x (y - x)) := by
    have happly : (∑' k, g' k x) (y - x) = ∑' k, g' k x (y - x) :=
      (ContinuousLinearMap.apply ℝ F (y - x)).map_tsum hsum_g'
    rw [happly, ← (hsum_g y hy_s).tsum_sub (hsum_g x hx),
      ← ((hsum_g y hy_s).sub (hsum_g x hx)).tsum_sub hsum_app]
  rw [htsum_eq, ← hsum_diff.sum_add_tsum_subtype_compl sI]
  have hfin_part : ‖∑ k ∈ sI, (g k y - g k x - g' k x (y - x))‖ ≤ (ε / 2) * ‖y - x‖ := by
    have heq : ∑ k ∈ sI, (g k y - g k x - g' k x (y - x)) =
        (∑ k ∈ sI, g k y) - (∑ k ∈ sI, g k x) - (∑ k ∈ sI, g' k x) (y - x) := by
      simp [Finset.sum_sub_distrib]
    rw [heq]; exact hy_fin
  have htail_bound : ∀ k : {k // k ∉ sI},
      ‖g k.1 y - g k.1 x - g' k.1 x (y - x)‖ ≤ (2 * u k.1) * ‖y - x‖ := by
    intro k
    have hmvt : ‖g k.1 y - g k.1 x‖ ≤ u k.1 * ‖y - x‖ :=
      hs.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun z hz ↦ (hg k.1 z hz).hasFDerivWithinAt) (hg' k.1) hx hy_s
    have hlin : ‖g' k.1 x (y - x)‖ ≤ u k.1 * ‖y - x‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hg' k.1 x hx) (norm_nonneg _))
    calc ‖g k.1 y - g k.1 x - g' k.1 x (y - x)‖
        ≤ ‖g k.1 y - g k.1 x‖ + ‖g' k.1 x (y - x)‖ := norm_sub_le _ _
      _ ≤ u k.1 * ‖y - x‖ + u k.1 * ‖y - x‖ := add_le_add hmvt hlin
      _ = (2 * u k.1) * ‖y - x‖ := by ring
  have htail_sum : Summable (fun k : {k // k ∉ sI} ↦ (2 * u k.1) * ‖y - x‖) :=
    ((hu.subtype _).mul_left 2).mul_right ‖y - x‖
  have htail_norm : Summable (fun k : {k // k ∉ sI} ↦ ‖g k.1 y - g k.1 x - g' k.1 x (y - x)‖) :=
    .of_nonneg_of_le (fun _ ↦ norm_nonneg _) htail_bound htail_sum
  have htail_part : ‖∑' k : {k // k ∉ sI}, (g k.1 y - g k.1 x - g' k.1 x (y - x))‖ ≤
      (ε / 2) * ‖y - x‖ := by
    calc ‖∑' k : {k // k ∉ sI}, (g k.1 y - g k.1 x - g' k.1 x (y - x))‖
        ≤ ∑' k : {k // k ∉ sI}, ‖g k.1 y - g k.1 x - g' k.1 x (y - x)‖ :=
          norm_tsum_le_tsum_norm htail_norm
      _ ≤ ∑' k : {k // k ∉ sI}, (2 * u k.1) * ‖y - x‖ :=
          htail_norm.tsum_le_tsum htail_bound htail_sum
      _ = (2 * ∑' k : {k // k ∉ sI}, u k.1) * ‖y - x‖ := by rw [tsum_mul_right, tsum_mul_left]
      _ ≤ (ε / 2) * ‖y - x‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  calc ‖(∑ k ∈ sI, (g k y - g k x - g' k x (y - x))) +
          ∑' k : {k // k ∉ sI}, (g k.1 y - g k.1 x - g' k.1 x (y - x))‖
      ≤ ‖∑ k ∈ sI, (g k y - g k x - g' k x (y - x))‖ +
          ‖∑' k : {k // k ∉ sI}, (g k.1 y - g k.1 x - g' k.1 x (y - x))‖ := norm_add_le _ _
    _ ≤ (ε / 2) * ‖y - x‖ + (ε / 2) * ‖y - x‖ := add_le_add hfin_part htail_part
    _ = ε * ‖y - x‖ := by ring

private lemma hasFTaylorSeriesUpToOn_tsum_of_convex {n : ℕ}
    {w : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} (hw : ∀ k, ContDiff ℝ ∞ (w k))
    {v : ℕ → ℕ → ℝ} (hv : ∀ d, Summable (v d))
    (hbound : ∀ d k, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
      ‖iteratedFDeriv ℝ d (w k) x‖ ≤ v d k) :
    HasFTaylorSeriesUpToOn ∞ (fun x ↦ ∑' k, w k x)
      (fun x d ↦ ∑' k, iteratedFDeriv ℝ d (w k) x)
      (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  let X := EuclideanSpace ℝ (Fin n)
  let s : Set X := closedBall 0 1
  have hsum_d : ∀ d, ∀ x ∈ s, Summable (fun k ↦ iteratedFDeriv ℝ d (w k) x) :=
    fun d x hx ↦ .of_norm_bounded (hv d) fun k ↦ hbound d k x hx
  refine ⟨?_, ?_, ?_⟩
  · intro x _
    have h0 := (continuousMultilinearCurryFin0 ℝ X ℝ).toContinuousLinearEquiv.map_tsum
      (L := .unconditional _) (f := fun k ↦ iteratedFDeriv ℝ 0 (w k) x)
    simpa [iteratedFDeriv_zero_eq_comp] using h0
  · intro m _ x hx
    have hm_lt : (m : WithTop ℕ∞) < (∞ : WithTop ℕ∞) :=
      WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top m)
    have hcurry := hasFDerivWithinAt_tsum_of_convex (convex_closedBall (0 : X) 1) (hv (m + 1))
      (g := fun k y ↦ iteratedFDeriv ℝ m (w k) y)
      (g' := fun k y ↦ fderiv ℝ (iteratedFDeriv ℝ m (w k)) y)
      (fun k y _ ↦ ((hw k).differentiable_iteratedFDeriv hm_lt y).hasFDerivAt)
      (fun k y hy ↦ by
        rw [fderiv_iteratedFDeriv, Function.comp_apply, LinearIsometryEquiv.norm_map]
        exact hbound (m + 1) k y hy)
      (hsum_d m) hx
    have heq : ∑' k, fderiv ℝ (iteratedFDeriv ℝ m (w k)) x =
        (∑' k, iteratedFDeriv ℝ m.succ (w k) x).curryLeft := by
      have hmap := (continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (m + 1) ↦ X) ℝ).toContinuousLinearEquiv.map_tsum
          (L := .unconditional _) (f := fun k ↦ iteratedFDeriv ℝ (m + 1) (w k) x)
      change _ = (continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (m + 1) ↦ X) ℝ).toContinuousLinearEquiv
          (∑' k, iteratedFDeriv ℝ (m + 1) (w k) x)
      rw [hmap]
      refine tsum_congr fun k ↦ ?_
      rw [fderiv_iteratedFDeriv]; rfl
    rwa [← heq]
  · intro m _
    exact continuousOn_tsum (fun k ↦ ((hw k).continuous_iteratedFDeriv (by simp)).continuousOn)
      (hv m) (fun k x hx ↦ hbound m k x hx)

/-! #### 3c. Assembly of Case `(H1)` ($\gamma = N \in \mathbb{N}$) -/

private lemma liu_peng_smooth_dirichlet_mpr_H1 {n N : ℕ} (hn : 2 ≤ n)
    {f u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_smooth : ∀ ζ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ContDiffAt ℝ ∞ f ζ)
    (hu_harm : IsLiuPengHarmonic (N : ℝ) u) (hu_cont : ContinuousOn u (closedBall 0 1))
    (hu_bdry : ∀ ζ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, u ζ = f ζ) :
    ContDiffOn ℝ ∞ u (closedBall 0 1) := by
  let X := EuclideanSpace ℝ (Fin n)
  let μS := (volume : Measure X).toSphere
  have hγ : -(1 / 2 : ℝ) < (N : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hf_cont : ContinuousOn f (sphere 0 1) := fun ζ hζ ↦
    (hf_smooth ζ hζ).continuousAt.continuousWithinAt
  let g_f : C(sphere (0 : X) 1, ℝ) :=
    ⟨fun ζ ↦ f ζ.1, hf_cont.comp_continuous continuous_subtype_val fun ζ ↦ ζ.2⟩
  choose p hp hproj using fun k : ℕ ↦ exists_harmonic_orthogonalProjection g_f k
  let Q : ℕ → X → ℝ := fun k x ↦
    liuPengModeProfile n (N : ℝ) k (‖x‖ ^ 2) / liuPengModeBoundary n (N : ℝ) k
  let w_term : ℕ → X → ℝ := fun k x ↦ Q k x * MvPolynomial.eval x (p k)
  have hQ_cd : ∀ k, ContDiff ℝ ∞ (Q k) := fun k ↦ by
    have heq : Q k = fun x : X ↦ (∑ j ∈ Finset.range (N + 1),
        ordinaryHypergeometricCoefficient (-(N : ℝ)) ((n : ℝ) / 2 - 1 - (N : ℝ) + k)
          ((n : ℝ) / 2 + k) j * (‖x‖ ^ 2) ^ j) / liuPengModeBoundary n (N : ℝ) k := by
      ext x; dsimp only [Q]; rw [liuPengModeProfile_eq_sum_of_neg_nat_left]
    rw [heq]
    exact (ContDiff.sum fun j _ ↦ contDiff_const.mul ((contDiff_norm_sq ℝ).pow j)).div_const _
  have hp_cd : ∀ k, ContDiff ℝ ∞ (fun x : X ↦ MvPolynomial.eval x (p k)) := fun k ↦
    (AnalyticOnNhd.eval_continuousLinearMap
      (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap (p k)).contDiff
  have hw_cd : ∀ k, ContDiff ℝ ∞ (w_term k) := fun k ↦ (hQ_cd k).mul (hp_cd k)
  have hex_bound : ∀ d : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ k : ℕ, ∀ x ∈ closedBall (0 : X) 1,
      ‖iteratedFDeriv ℝ d (w_term k) x‖ ≤ A / ((k : ℝ) + 1) ^ 2 := by
    intro d
    choose CQ hCQ_nn hCQ using fun i : ℕ ↦ modeProfile_div_boundary_iteratedFDeriv_bound hn N i
    choose CP hCP_nn hCP using fun i : ℕ ↦ norm_iteratedFDeriv_eval_harmonic_le hn i
    let M : ℕ := N + n + d + 1
    obtain ⟨Cf, hCf_nn, hCf⟩ := harmonic_projection_rapid_decay hn hf_smooth p hp hproj M
    have hsum_nn : 0 ≤ ∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ) * CQ i * CP (d - i) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCQ_nn i))
        (hCP_nn (d - i))
    let A : ℝ := (∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ) * CQ i * CP (d - i)) * Cf
    refine ⟨A, mul_nonneg hsum_nn hCf_nn, fun k x hx ↦ ?_⟩
    have hleib := norm_iteratedFDeriv_mul_le (hQ_cd k) (hp_cd k) x (n := d) (by simp)
    have hk1_ge1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hsum_le : ∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i (Q k) x‖ *
          ‖iteratedFDeriv ℝ (d - i) (fun y : X ↦ MvPolynomial.eval y (p k)) x‖ ≤
        (∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ) * CQ i * CP (d - i)) *
          ((k : ℝ) + 1) ^ (N + n + d) *
          ‖ContinuousMap.toLp 2 μS ℝ (MvPolynomial.sphereEval (p k))‖ := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have h1 := hCQ i k x hx
      have h2 := hCP (d - i) k (p k) (hp k) x hx
      have hpow_le : ((k : ℝ) + 1) ^ (N + (n + (d - i))) ≤ ((k : ℝ) + 1) ^ (N + n + d) :=
        pow_le_pow_right₀ hk1_ge1 (by omega)
      have hCQ_i := hCQ_nn i
      have hCP_i := hCP_nn (d - i)
      calc (d.choose i : ℝ) * ‖iteratedFDeriv ℝ i (Q k) x‖ *
              ‖iteratedFDeriv ℝ (d - i) (fun y : X ↦ MvPolynomial.eval y (p k)) x‖
          ≤ (d.choose i : ℝ) * (CQ i * ((k : ℝ) + 1) ^ N) *
              (CP (d - i) * ((k : ℝ) + 1) ^ (n + (d - i)) *
                ‖ContinuousMap.toLp 2 μS ℝ (MvPolynomial.sphereEval (p k))‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _)
              (by positivity)
        _ = (d.choose i : ℝ) * CQ i * CP (d - i) *
              ((k : ℝ) + 1) ^ (N + (n + (d - i))) *
              ‖ContinuousMap.toLp 2 μS ℝ (MvPolynomial.sphereEval (p k))‖ := by
            rw [pow_add]; ring
        _ ≤ (d.choose i : ℝ) * CQ i * CP (d - i) *
              ((k : ℝ) + 1) ^ (N + n + d) *
              ‖ContinuousMap.toLp 2 μS ℝ (MvPolynomial.sphereEval (p k))‖ := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow_le (by positivity)) (norm_nonneg _)
    refine hleib.trans (hsum_le.trans ?_)
    have hdecay := hCf k
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hpow_div : ((k : ℝ) + 1) ^ (N + n + d) * (Cf / ((k : ℝ) + 1) ^ (2 * M)) ≤
        Cf / ((k : ℝ) + 1) ^ 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have hexp : (N + n + d) + 2 ≤ 2 * M := by dsimp [M]; omega
      have hpow : ((k : ℝ) + 1) ^ ((N + n + d) + 2) ≤ ((k : ℝ) + 1) ^ (2 * M) :=
        pow_le_pow_right₀ hk1_ge1 hexp
      calc ((k : ℝ) + 1) ^ (N + n + d) * Cf * ((k : ℝ) + 1) ^ 2
          = Cf * ((k : ℝ) + 1) ^ ((N + n + d) + 2) := by rw [pow_add]; ring
        _ ≤ Cf * ((k : ℝ) + 1) ^ (2 * M) := mul_le_mul_of_nonneg_left hpow hCf_nn
    calc (∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ) * CQ i * CP (d - i)) *
            ((k : ℝ) + 1) ^ (N + n + d) *
            ‖ContinuousMap.toLp 2 μS ℝ (MvPolynomial.sphereEval (p k))‖
        ≤ (∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ) * CQ i * CP (d - i)) *
            (((k : ℝ) + 1) ^ (N + n + d) * (Cf / ((k : ℝ) + 1) ^ (2 * M))) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hdecay (by positivity)) hsum_nn
      _ ≤ (∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ) * CQ i * CP (d - i)) *
            (Cf / ((k : ℝ) + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left hpow_div hsum_nn
      _ = A / ((k : ℝ) + 1) ^ 2 := by dsimp [A]; ring
  choose A hA_nn hA using hex_bound
  have hv_sum : ∀ d : ℕ, Summable (fun k : ℕ ↦ A d / ((k : ℝ) + 1) ^ 2) := fun d ↦ by
    have h1 : Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-(2 : ℝ))) := by
      have h0 := (Real.summable_nat_rpow_inv.mpr (show (1 : ℝ) < 2 by norm_num)).comp_injective
        Nat.succ_injective
      refine h0.congr fun k ↦ ?_
      simp [Function.comp_apply, Real.rpow_neg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
    have h2 : (fun k : ℕ ↦ A d / ((k : ℝ) + 1) ^ 2) =
        fun k : ℕ ↦ A d * ((k : ℝ) + 1) ^ (-(2 : ℝ)) := by
      ext k; rw [Real.rpow_neg (by positivity), div_eq_mul_inv]; norm_cast
    rw [h2]; exact h1.mul_left (A d)
  let w : X → ℝ := fun x ↦ ∑' k : ℕ, w_term k x
  have hFT : HasFTaylorSeriesUpToOn ∞ w (fun x d ↦ ∑' k, iteratedFDeriv ℝ d (w_term k) x)
      (closedBall 0 1) :=
    hasFTaylorSeriesUpToOn_tsum_of_convex hw_cd hv_sum hA
  have hw_smooth : ContDiffOn ℝ ∞ w (closedBall 0 1) := hFT.contDiffOn
  have hw_harm : IsLiuPengHarmonic (N : ℝ) w := by
    rw [isLiuPengHarmonic_iff]
    refine ⟨(hw_smooth.mono ball_subset_closedBall).of_le (by simp), fun x hx ↦ ?_⟩
    have hx_cb : x ∈ closedBall (0 : X) 1 := ball_subset_closedBall hx
    have hcb_nhds : closedBall (0 : X) 1 ∈ 𝓝 x :=
      Filter.mem_of_superset (isOpen_ball.mem_nhds hx) ball_subset_closedBall
    have hiter_eq : ∀ d : ℕ, iteratedFDeriv ℝ d w x = ∑' k, iteratedFDeriv ℝ d (w_term k) x := by
      intro d
      rw [← iteratedFDerivWithin_eq_iteratedFDeriv uniqueDiffOn_closedBall_unit
        (hw_smooth.contDiffAt hcb_nhds |>.of_le (by simp)) hx_cb]
      exact (hFT.eq_iteratedFDerivWithin_of_uniqueDiffOn (by simp) uniqueDiffOn_closedBall_unit
        hx_cb).symm
    have hsum_d : ∀ d : ℕ, Summable (fun k ↦ iteratedFDeriv ℝ d (w_term k) x) := fun d ↦
      .of_norm_bounded (hv_sum d) fun k ↦ hA d k x hx_cb
    have hsum0 : Summable (fun k ↦ w_term k x) :=
      .of_norm_bounded (hv_sum 0) fun k ↦ by
        simpa [norm_iteratedFDeriv_zero] using hA 0 k x hx_cb
    have hΔ_w : Δ w x = ∑' k, Δ (w_term k) x := by
      let L : (ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ X) ℝ) →L[ℝ] ℝ :=
        ∑ i, ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ X) ℝ
          ![stdOrthonormalBasis ℝ X i, stdOrthonormalBasis ℝ X i]
      have h1 : Δ w x = L (iteratedFDeriv ℝ 2 w x) :=
        TauCeti.laplacian_eq_traceL_iteratedFDeriv w x
      rw [h1, hiter_eq 2, L.map_tsum (hsum_d 2)]
      exact tsum_congr fun k ↦ (TauCeti.laplacian_eq_traceL_iteratedFDeriv (w_term k) x).symm
    have hR_w : radialDeriv w x = ∑' k, radialDeriv (w_term k) x := by
      let L : (ContinuousMultilinearMap ℝ (fun _ : Fin 1 ↦ X) ℝ) →L[ℝ] ℝ :=
        ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ X) ℝ ![x]
      have h1 : radialDeriv w x = L (iteratedFDeriv ℝ 1 w x) := by
        rw [radialDeriv_eq_fderiv_self]
        simp [L, iteratedFDeriv_one_apply]
      rw [h1, hiter_eq 1, L.map_tsum (hsum_d 1)]
      exact tsum_congr fun k ↦ by
        rw [radialDeriv_eq_fderiv_self]; simp [L, iteratedFDeriv_one_apply]
    have hsum_Δ : Summable (fun k ↦ Δ (w_term k) x) := by
      let L : (ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ X) ℝ) →L[ℝ] ℝ :=
        ∑ i, ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ X) ℝ
          ![stdOrthonormalBasis ℝ X i, stdOrthonormalBasis ℝ X i]
      have heq : (fun k ↦ Δ (w_term k) x) = fun k ↦ L (iteratedFDeriv ℝ 2 (w_term k) x) :=
        funext fun k ↦ TauCeti.laplacian_eq_traceL_iteratedFDeriv (w_term k) x
      rw [heq]; exact L.summable (hsum_d 2)
    have hsum_R : Summable (fun k ↦ radialDeriv (w_term k) x) := by
      let L : (ContinuousMultilinearMap ℝ (fun _ : Fin 1 ↦ X) ℝ) →L[ℝ] ℝ :=
        ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ X) ℝ ![x]
      have heq : (fun k ↦ radialDeriv (w_term k) x) =
          fun k ↦ L (iteratedFDeriv ℝ 1 (w_term k) x) :=
        funext fun k ↦ by rw [radialDeriv_eq_fderiv_self]; simp [L, iteratedFDeriv_one_apply]
      rw [heq]; exact L.summable (hsum_d 1)
    have hterm_0 : ∀ k, liuPengOp (N : ℝ) (w_term k) x = 0 := fun k ↦ by
      have hmode := isLiuPengHarmonic_mode_mul_harmonic hn (N : ℝ) (hp k)
      rw [isLiuPengHarmonic_iff_isTAlphaHarmonic] at hmode
      have hsmul := (isLiuPengHarmonic_iff_isTAlphaHarmonic (N : ℝ) _).mpr
        (hmode.smul (liuPengModeBoundary n (N : ℝ) k)⁻¹)
      have heq : ((liuPengModeBoundary n (N : ℝ) k)⁻¹ •
          fun y : X ↦ liuPengModeProfile n (N : ℝ) k (‖y‖ ^ 2) * MvPolynomial.eval y (p k)) =
          w_term k := by ext y; simp only [Pi.smul_apply, smul_eq_mul, w_term, Q]; ring
      rw [heq, isLiuPengHarmonic_iff] at hsmul
      exact hsmul.2 x hx
    rw [liuPengOp_apply, hΔ_w, hR_w]
    calc (1 - ‖x‖ ^ 2) * ((1 - ‖x‖ ^ 2) / 4 * (∑' k, Δ (w_term k) x) +
            (N : ℝ) * (∑' k, radialDeriv (w_term k) x) +
            (N : ℝ) * ((n : ℝ) / 2 - 1 - (N : ℝ)) * (∑' k, w_term k x))
        = ∑' k, liuPengOp (N : ℝ) (w_term k) x := by
          simp_rw [liuPengOp_apply]
          rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
            ← (hsum_Δ.mul_left _).tsum_add (hsum_R.mul_left _),
            ← ((hsum_Δ.mul_left _).add (hsum_R.mul_left _)).tsum_add (hsum0.mul_left _),
            ← tsum_mul_left]
      _ = 0 := by simp [hterm_0]
  have hw_bdry : ∀ ζ ∈ sphere (0 : X) 1, w ζ = f ζ := by
    let g_diff : C(sphere (0 : X) 1, ℝ) :=
      ⟨fun ζ ↦ w ζ.1 - f ζ.1,
        ((hw_smooth.continuousOn.mono sphere_subset_closedBall).sub hf_cont).comp_continuous
          continuous_subtype_val fun ζ ↦ ζ.2⟩
    have hg_zero : g_diff = 0 := by
      refine continuousMap_eq_zero_of_forall_integral_harmonic_eq_zero (by omega) g_diff
        fun d q hq ↦ ?_
      have hwk_sph : ∀ k : ℕ, ∀ ζ : sphere (0 : X) 1,
          w_term k ζ.1 = MvPolynomial.eval ζ.1 (p k) := by
        intro k ζ
        have hnorm1 : ‖ζ.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp ζ.2, one_pow]
        have hg_cont : Continuous (liuPengModeProfile n (N : ℝ) k) := by
          have heq : liuPengModeProfile n (N : ℝ) k = fun t : ℝ ↦
              ∑ j ∈ Finset.range (N + 1),
                ordinaryHypergeometricCoefficient (-(N : ℝ)) ((n : ℝ) / 2 - 1 - (N : ℝ) + k)
                  ((n : ℝ) / 2 + k) j * t ^ j := by
            ext t; exact liuPengModeProfile_eq_sum_of_neg_nat_left n N k t
          rw [heq]; exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_pow j)
        have hg1 := liuPengModeProfile_at_one_of_continuous hn hγ k hg_cont
        dsimp only [w_term, Q]
        rw [hnorm1, hg1, div_self (liuPengModeBoundary_pos hn hγ k).ne', one_mul]
      have hterm_int : ∀ k : ℕ,
          Integrable (fun ζ : sphere (0 : X) 1 ↦ w_term k ζ.1 * MvPolynomial.eval ζ.1 q) μS :=
        fun k ↦ (((hw_cd k).continuous.comp continuous_subtype_val).mul
          (continuous_sphere_eval_poly q)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
      have hterm_norm_sum : Summable fun k : ℕ ↦
          ∫ ζ : sphere (0 : X) 1, ‖w_term k ζ.1 * MvPolynomial.eval ζ.1 q‖ ∂μS := by
        refine .of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
          (((hv_sum 0).mul_right ‖MvPolynomial.sphereEval q‖).mul_right (μS.real univ))
        have hpt : ∀ ζ : sphere (0 : X) 1,
            ‖w_term k ζ.1 * MvPolynomial.eval ζ.1 q‖ ≤
              (A 0 / ((k : ℝ) + 1) ^ 2) * ‖MvPolynomial.sphereEval q‖ := fun ζ ↦ by
          rw [norm_mul, ← MvPolynomial.sphereEval_apply]
          refine mul_le_mul ?_ (ContinuousMap.norm_coe_le_norm (MvPolynomial.sphereEval q) ζ)
            (norm_nonneg _) (div_nonneg (hA_nn 0) (by positivity))
          simpa [norm_iteratedFDeriv_zero] using hA 0 k ζ.1 (sphere_subset_closedBall ζ.2)
        calc ∫ ζ : sphere (0 : X) 1, ‖w_term k ζ.1 * MvPolynomial.eval ζ.1 q‖ ∂μS
            ≤ ∫ _ : sphere (0 : X) 1,
                (A 0 / ((k : ℝ) + 1) ^ 2) * ‖MvPolynomial.sphereEval q‖ ∂μS :=
              integral_mono (hterm_int k).norm (integrable_const _) hpt
          _ = (A 0 / ((k : ℝ) + 1) ^ 2) * ‖MvPolynomial.sphereEval q‖ * μS.real univ := by
              rw [integral_const, smul_eq_mul, mul_comm]
      have hw_int : ∫ ζ : sphere (0 : X) 1, w ζ.1 * MvPolynomial.eval ζ.1 q ∂μS =
          ∫ ζ : sphere (0 : X) 1, f ζ.1 * MvPolynomial.eval ζ.1 q ∂μS := by
        have htsum_pt : ∀ ζ : sphere (0 : X) 1, w ζ.1 * MvPolynomial.eval ζ.1 q =
            ∑' k : ℕ, w_term k ζ.1 * MvPolynomial.eval ζ.1 q := fun ζ ↦ by
          dsimp only [w]; rw [tsum_mul_right]
        simp_rw [htsum_pt]
        rw [← integral_tsum_of_summable_integral_norm hterm_int hterm_norm_sum]
        have htsum_eq : ∑' k : ℕ, ∫ ζ : sphere (0 : X) 1,
              w_term k ζ.1 * MvPolynomial.eval ζ.1 q ∂μS =
            ∫ ζ : sphere (0 : X) 1, w_term d ζ.1 * MvPolynomial.eval ζ.1 q ∂μS := by
          refine tsum_eq_single d fun k hkd ↦ ?_
          simp_rw [hwk_sph k]
          simpa [MvPolynomial.sphereEval_apply] using
            MvPolynomial.integral_sphereEval_mul_toSphere_eq_zero_of_ne (hp k) hq hkd
        rw [htsum_eq]
        simp_rw [hwk_sph d]
        simpa [g_f] using hproj d q hq
      have hcont_w : Integrable (fun ζ : sphere (0 : X) 1 ↦ w ζ.1 * MvPolynomial.eval ζ.1 q) μS :=
        (((hw_smooth.continuousOn.mono sphere_subset_closedBall).comp_continuous
          continuous_subtype_val fun ζ ↦ ζ.2).mul
          (continuous_sphere_eval_poly q)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
      have hcont_f : Integrable (fun ζ : sphere (0 : X) 1 ↦ f ζ.1 * MvPolynomial.eval ζ.1 q) μS :=
        (g_f.continuous.mul (continuous_sphere_eval_poly q)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      change ∫ ζ : sphere (0 : X) 1, (w ζ.1 - f ζ.1) * MvPolynomial.eval ζ.1 q ∂μS = 0
      simp_rw [sub_mul]
      rw [integral_sub hcont_w hcont_f, hw_int, sub_self]
    intro ζ hζ
    have hval := congrArg (fun φ : C(sphere (0 : X) 1, ℝ) ↦ φ ⟨ζ, hζ⟩) hg_zero
    simp only [g_diff, ContinuousMap.coe_mk, ContinuousMap.zero_apply, sub_eq_zero] at hval
    exact hval
  have hsub_harm : IsLiuPengHarmonic (N : ℝ) (u - w) := by
    rw [isLiuPengHarmonic_iff] at hu_harm hw_harm ⊢
    refine ⟨hu_harm.1.sub hw_harm.1, fun x hx ↦ ?_⟩
    rw [liuPengOp_sub (N : ℝ) (hu_harm.1.contDiffAt (isOpen_ball.mem_nhds hx))
      (hw_harm.1.contDiffAt (isOpen_ball.mem_nhds hx)), hu_harm.2 x hx, hw_harm.2 x hx, sub_self]
  have hu_eq_w : EqOn u w (closedBall 0 1) := fun x hx ↦ sub_eq_zero.mp <|
    eq_zero_of_isLiuPengHarmonic_eq_zero_sphere hn hγ hsub_harm
      (hu_cont.sub hw_smooth.continuousOn)
      (fun ζ hζ ↦ by simp [hu_bdry ζ hζ, hw_bdry ζ hζ]) x hx
  exact hw_smooth.congr hu_eq_w

end SufficiencyH1

/-! ### 4. Main Theorem and Non-Vacuity Witnesses -/

section MainTheorem

/-- **Sharp Liu–Peng Boundary-Regularity Characterization (Theorem 1.1).**
For $n \ge 2$, $\gamma > -1/2$, nonzero smooth boundary data $f \in C^\infty(\mathbb{S}^{n-1})$,
and a $\Delta_\gamma$-harmonic Dirichlet solution $u \in C(\overline{\mathbb{B}^n})$ with
$u|_{\mathbb{S}^{n-1}} = f$, we have $u \in C^\infty(\overline{\mathbb{B}^n})$ if and only if
either:
1. `(H1)` $\gamma = N \in \mathbb{N}$ is a nonnegative integer; or
2. `(H2_sharp)` $\gamma = m + \frac{n}{2} - 1$ for some $m \in \mathbb{N}$ and all
   spherical-harmonic projections of $f$ of degree strictly exceeding $m$ vanish. -/
theorem liu_peng_smooth_dirichlet_iff {n : ℕ} (hn : 2 ≤ n) {γ : ℝ} (hγ : -(1 / 2 : ℝ) < γ)
    {f u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_smooth : ∀ ζ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ContDiffAt ℝ ∞ f ζ)
    (hf_ne : ∃ ζ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f ζ ≠ 0)
    (hu_harm : IsLiuPengHarmonic γ u)
    (hu_cont : ContinuousOn u (closedBall 0 1))
    (hu_bdry : ∀ ζ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, u ζ = f ζ) :
    ContDiffOn ℝ ∞ u (closedBall 0 1) ↔
      (∃ N : ℕ, γ = (N : ℝ)) ∨
      (∃ m : ℕ, γ = (m : ℝ) + (n : ℝ) / 2 - 1 ∧ HasFiniteHarmonicExpansionLe n m f) := by
  constructor
  · intro hu_smooth
    exact liu_peng_smooth_dirichlet_mp hn hγ hf_smooth hf_ne hu_harm hu_smooth hu_bdry
  · rintro (⟨N, rfl⟩ | ⟨m, hγm, hfin⟩)
    · exact liu_peng_smooth_dirichlet_mpr_H1 hn hf_smooth hu_harm hu_cont hu_bdry
    · exact liu_peng_smooth_dirichlet_mpr_H2 hn hγ hγm hf_smooth hu_harm hu_cont hu_bdry hfin

/-- Non-vacuity witness for branch `(H1)` of `liu_peng_smooth_dirichlet_iff` with $n = 3$,
$\gamma = 1 \in \mathbb{N}$, boundary datum $f(x) = x_0$, and polynomial Dirichlet solution
$u(x) = \frac{5 - \|x\|^2}{4} x_0$. -/
theorem liu_peng_smooth_dirichlet_witness_H1 :
    let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ x 0
    let u : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦
      (liuPengModeProfile 3 1 1 (‖x‖ ^ 2) / liuPengModeBoundary 3 1 1) * x 0
    (∀ ζ ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ContDiffAt ℝ ∞ f ζ) ∧
      (∃ ζ ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, f ζ ≠ 0) ∧
      IsLiuPengHarmonic 1 u ∧
      ContinuousOn u (closedBall 0 1) ∧
      (∀ ζ ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, u ζ = f ζ) ∧
      ContDiffOn ℝ ∞ u (closedBall 0 1) := by
  dsimp only
  let X := EuclideanSpace ℝ (Fin 3)
  let f : X → ℝ := fun x ↦ x 0
  let u : X → ℝ := fun x ↦ (liuPengModeProfile 3 1 1 (‖x‖ ^ 2) / liuPengModeBoundary 3 1 1) * x 0
  have hf_smooth : ∀ ζ ∈ sphere (0 : X) 1, ContDiffAt ℝ ∞ f ζ := fun ζ _ ↦
    (EuclideanSpace.proj (0 : Fin 3) : X →L[ℝ] ℝ).contDiff.contDiffAt
  have hf_ne : ∃ ζ ∈ sphere (0 : X) 1, f ζ ≠ 0 := by
    refine ⟨EuclideanSpace.basisFun (Fin 3) ℝ 0,
      mem_sphere_zero_iff_norm.mpr ((EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 0), ?_⟩
    simp [f, EuclideanSpace.basisFun_apply]
  have hX0_harm : (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) ℝ) ∈
      MvPolynomial.harmonicSubmodule (Fin 3) ℝ 1 := by
    rw [MvPolynomial.mem_harmonicSubmodule_iff]
    refine ⟨MvPolynomial.isHomogeneous_X ℝ 0, MvPolynomial.laplacian_X 0⟩
  have hu_harm : IsLiuPengHarmonic 1 u := by
    have hmode := isLiuPengHarmonic_mode_mul_harmonic (by decide) (1 : ℝ) hX0_harm
    rw [isLiuPengHarmonic_iff_isTAlphaHarmonic] at hmode ⊢
    have hsmul := hmode.smul (liuPengModeBoundary 3 1 1)⁻¹
    have heq : ((liuPengModeBoundary 3 1 1)⁻¹ •
        fun x : X ↦ liuPengModeProfile 3 1 1 (‖x‖ ^ 2) *
          MvPolynomial.eval x (MvPolynomial.X 0)) = u := by
      ext x; simp only [Pi.smul_apply, smul_eq_mul, MvPolynomial.eval_X, u]; ring
    rwa [heq] at hsmul
  have hg_cont : Continuous (liuPengModeProfile 3 1 1) := by
    have heq : liuPengModeProfile 3 1 1 = fun t : ℝ ↦
        ∑ j ∈ Finset.range 2,
          ordinaryHypergeometricCoefficient (-(1 : ℝ)) ((3 : ℝ) / 2 - 1 - 1 + 1)
            ((3 : ℝ) / 2 + 1) j * t ^ j := by
      ext t; simpa using liuPengModeProfile_eq_sum_of_neg_nat_left 3 1 1 t
    rw [heq]
    exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_pow j)
  have hu_cont : ContinuousOn u (closedBall 0 1) :=
    ((hg_cont.comp (contDiff_norm_sq (n := 0) ℝ).continuous).div_const _ |>.mul
      (EuclideanSpace.proj (0 : Fin 3)).continuous).continuousOn
  have hu_bdry : ∀ ζ ∈ sphere (0 : X) 1, u ζ = f ζ := fun ζ hζ ↦ by
    have hnorm1 : ‖ζ‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp hζ, one_pow]
    have hg1 : liuPengModeProfile 3 1 1 1 = liuPengModeBoundary 3 1 1 :=
      liuPengModeProfile_at_one_of_continuous (by decide) (by norm_num) 1 hg_cont
    dsimp only [u, f]
    rw [hnorm1, hg1, div_self (liuPengModeBoundary_pos (by decide) (by norm_num) 1).ne', one_mul]
  have hu_smooth : ContDiffOn ℝ ∞ u (closedBall 0 1) :=
    (liu_peng_smooth_dirichlet_iff (by decide) (by norm_num) hf_smooth hf_ne hu_harm hu_cont
      hu_bdry).mpr (Or.inl ⟨1, by norm_num⟩)
  exact ⟨hf_smooth, hf_ne, hu_harm, hu_cont, hu_bdry, hu_smooth⟩

/-- Non-vacuity witness for branch `(H2_sharp)` of `liu_peng_smooth_dirichlet_iff` with $n = 3$,
$\gamma = 1/2 = 0 + 3/2 - 1 \notin \mathbb{N}$, and constant nonzero datum $f \equiv 1$,
$u \equiv 1$. -/
theorem liu_peng_smooth_dirichlet_witness_H2_sharp :
    let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 1
    let u : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 1
    (∀ ζ ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ContDiffAt ℝ ∞ f ζ) ∧
      (∃ ζ ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, f ζ ≠ 0) ∧
      IsLiuPengHarmonic (1 / 2) u ∧
      ContinuousOn u (closedBall 0 1) ∧
      (∀ ζ ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, u ζ = f ζ) ∧
      (¬ ∃ N : ℕ, (1 / 2 : ℝ) = (N : ℝ)) ∧
      HasFiniteHarmonicExpansionLe 3 0 f ∧
      ContDiffOn ℝ ∞ u (closedBall 0 1) := by
  dsimp only
  let X := EuclideanSpace ℝ (Fin 3)
  let f : X → ℝ := fun _ ↦ 1
  have hf_smooth : ∀ ζ ∈ sphere (0 : X) 1, ContDiffAt ℝ ∞ f ζ := fun _ _ ↦ contDiffAt_const
  have hf_ne : ∃ ζ ∈ sphere (0 : X) 1, f ζ ≠ 0 :=
    ⟨EuclideanSpace.basisFun (Fin 3) ℝ 0,
      mem_sphere_zero_iff_norm.mpr ((EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 0),
      one_ne_zero⟩
  have hu_harm : IsLiuPengHarmonic (1 / 2) f := by
    rw [isLiuPengHarmonic_iff]
    refine ⟨contDiffOn_const, fun x _ ↦ ?_⟩
    dsimp only [f]
    rw [liuPengOp_const]
    norm_num
  have hu_cont : ContinuousOn f (closedBall 0 1) := continuousOn_const
  have hu_bdry : ∀ ζ ∈ sphere (0 : X) 1, f ζ = f ζ := fun _ _ ↦ rfl
  have hnot_nat : ¬ ∃ N : ℕ, (1 / 2 : ℝ) = (N : ℝ) := by
    rintro ⟨N, hN⟩
    have h2 : (1 : ℝ) = (2 * N : ℕ) := by push_cast; linarith
    have hnat : 1 = 2 * N := by exact_mod_cast h2
    omega
  have hfin : HasFiniteHarmonicExpansionLe 3 0 f := by
    rw [hasFiniteHarmonicExpansionLe_iff_exists_sum_harmonic (by decide) continuousOn_const]
    refine ⟨fun _ ↦ (1 : MvPolynomial (Fin 3) ℝ), fun k ↦ ?_, fun ζ _ ↦ ?_⟩
    · have hk0 : k.1 = 0 := by omega
      rw [hk0, MvPolynomial.mem_harmonicSubmodule_iff]
      exact ⟨MvPolynomial.isHomogeneous_one (Fin 3) ℝ, by simp [MvPolynomial.laplacian_apply]⟩
    · simp
  have hu_smooth : ContDiffOn ℝ ∞ f (closedBall 0 1) :=
    (liu_peng_smooth_dirichlet_iff (by decide) (by norm_num) hf_smooth hf_ne hu_harm hu_cont
      hu_bdry).mpr (Or.inr ⟨0, by norm_num, hfin⟩)
  exact ⟨hf_smooth, hf_ne, hu_harm, hu_cont, hu_bdry, hnot_nat, hfin, hu_smooth⟩

end MainTheorem

end Papers.arxiv_2410_01271
