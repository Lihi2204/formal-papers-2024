module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaïs Ammari, Vilmos Komornik, Mauricio
   Sepúlveda, Octavio Vera, "Stability of the Rao-Nakra sandwich beam with a dissipation of
   fractional derivative type: theoretical and numerical study", arXiv:2405.18619v1,
   https://arxiv.org/abs/2405.18619, DOI: https://doi.org/10.1002/mma.10707. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18619.AbstractSystem.Generator
public import TauCeti.Analysis.Semigroups.Generator.ComplexLinear

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.LaxMilgram

/-!
# Contraction Semigroup Generation and Energy Law for the Abstract Fractional System

Proves `m`-dissipativity, domain density, contraction semigroup generation via Lumer–Phillips,
and the exact energy dissipation law for the abstract fractional damped system `\eqref{abstract}`
(abstract form of Proposition 3.2 and `\eqref{607bis}`–`\eqref{608bis}`) of Ammari, Komornik,
Sepúlveda, and Vera (`arXiv:2405.18619v1`).

## Main declarations

- `Papers.arxiv_2405_18619.isMDissipative_fractionalDampedGenerator`,
  `Papers.arxiv_2405_18619.dense_fractionalDampedGenerator_domain`: `m`-dissipativity and density.
- `Papers.arxiv_2405_18619.fractionalDampedSemigroup` (`_generator`, `_isComplexLinear`,
  `_complexGenerator`, `_unique`): unique contraction semigroup generation.
- `Papers.arxiv_2405_18619.hasDerivAt_half_norm_sq_fractionalDampedSemigroup`,
  `Papers.arxiv_2405_18619.antitoneOn_half_norm_sq_fractionalDampedSemigroup`: exact energy
  dissipation derivative law and energy monotonicity.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped NNReal Topology InnerProductSpace

namespace Papers.arxiv_2405_18619

open TauCeti.Semigroups

/-! ### Section 3: `m`-dissipativity, domain density, semigroup generation, and energy law -/

section SemigroupGeneration

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma exists_stiffness_add_smul_eq {j : V →L[ℂ] H} {L : V →ₗ.[ℂ] H}
    (hL_symm : ∀ (u : L.domain) (w : V), ⟪j w, L u⟫_ℂ = ⟪w, (u : V)⟫_ℂ)
    (hL_surj : Function.Surjective L) {c : ℝ} (hc : 0 ≤ c) (y : H) :
    ∃ u : L.domain, L u + (c : ℝ) • j (u : V) = y := by
  let _ : InnerProductSpace ℝ V := InnerProductSpace.rclikeToReal ℂ V
  let _ : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  let jR : V →L[ℝ] H := j.restrictScalars ℝ
  let B : V →L[ℝ] V →L[ℝ] ℝ := LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun u w : V ↦ ⟪u, w⟫_ℝ + c * ⟪jR u, jR w⟫_ℝ)
      (fun _ _ _ ↦ by rw [map_add, inner_add_left, inner_add_left]; ring)
      (fun _ _ _ ↦ by rw [map_smul, real_inner_smul_left, real_inner_smul_left]; ring)
      (fun _ _ _ ↦ by rw [map_add, inner_add_right, inner_add_right]; ring)
      (fun _ _ _ ↦ by rw [map_smul, real_inner_smul_right, real_inner_smul_right]; ring))
    (1 + c * ‖j‖ ^ 2) (fun u w ↦ by
      have h1 := abs_real_inner_le_norm u w
      have h2 : |⟪jR u, jR w⟫_ℝ| ≤ ‖j‖ ^ 2 * ‖u‖ * ‖w‖ :=
        (abs_real_inner_le_norm _ _).trans <|
          (mul_le_mul (j.le_opNorm u) (j.le_opNorm w) (norm_nonneg _) (by positivity)).trans_eq
            (by ring)
      calc ‖⟪u, w⟫_ℝ + c * ⟪jR u, jR w⟫_ℝ‖ = |⟪u, w⟫_ℝ + c * ⟪jR u, jR w⟫_ℝ| := Real.norm_eq_abs _
        _ ≤ |⟪u, w⟫_ℝ| + c * |⟪jR u, jR w⟫_ℝ| :=
            (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_nonneg hc])
        _ ≤ ‖u‖ * ‖w‖ + c * (‖j‖ ^ 2 * ‖u‖ * ‖w‖) := by gcongr
        _ = (1 + c * ‖j‖ ^ 2) * ‖u‖ * ‖w‖ := by ring)
  have hcoerc : IsCoercive B := ⟨1, zero_lt_one, fun u ↦ by
    change 1 * ‖u‖ * ‖u‖ ≤ ⟪u, u⟫_ℝ + c * ⟪jR u, jR u⟫_ℝ
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; nlinarith [sq_nonneg ‖jR u‖]⟩
  let fV : V := (InnerProductSpace.toDual ℝ V).symm ((innerSL ℝ y).comp jR)
  let uV : V := hcoerc.continuousLinearEquivOfBilin.symm fV
  have hreal_eq : ∀ w : V, ⟪uV, w⟫_ℝ + c * ⟪j uV, j w⟫_ℝ = ⟪y, j w⟫_ℝ := fun w ↦ by
    have h1 := hcoerc.continuousLinearEquivOfBilin_apply uV w
    rw [ContinuousLinearEquiv.apply_symm_apply] at h1
    change ⟪fV, w⟫_ℝ = ⟪uV, w⟫_ℝ + c * ⟪j uV, j w⟫_ℝ at h1
    rw [← h1]; change ((InnerProductSpace.toDual ℝ V) fV) w = _
    rw [LinearIsometryEquiv.apply_symm_apply]; rfl
  have hcomplex_eq : ∀ w : V, ⟪w, uV⟫_ℂ + (c : ℂ) * ⟪j w, j uV⟫_ℂ = ⟪j w, y⟫_ℂ := fun w ↦ by
    apply Complex.ext
    · have hr := hreal_eq w; simp only [Complex.add_re, Complex.re_ofReal_mul]
      rw [show (⟪w, uV⟫_ℂ).re = ⟪uV, w⟫_ℝ by
            rw [real_inner_eq_re_inner, RCLike.re_to_complex, ← inner_conj_symm w uV,
              Complex.conj_re],
        show (⟪j w, j uV⟫_ℂ).re = ⟪j uV, j w⟫_ℝ by
            rw [real_inner_eq_re_inner, RCLike.re_to_complex, ← inner_conj_symm (j w) (j uV),
              Complex.conj_re],
        show (⟪j w, y⟫_ℂ).re = ⟪y, j w⟫_ℝ by
            rw [real_inner_eq_re_inner, RCLike.re_to_complex, ← inner_conj_symm (j w) y,
              Complex.conj_re], hr]
    · have hi := hreal_eq (Complex.I • w)
      rw [show ⟪uV, Complex.I • w⟫_ℝ = (⟪w, uV⟫_ℂ).im by
            rw [real_inner_eq_re_inner, RCLike.re_to_complex, inner_smul_right, Complex.I_mul,
              ← inner_conj_symm w uV, Complex.conj_im],
        show ⟪j uV, j (Complex.I • w)⟫_ℝ = (⟪j w, j uV⟫_ℂ).im by
            rw [map_smul, real_inner_eq_re_inner, RCLike.re_to_complex, inner_smul_right,
              Complex.I_mul, ← inner_conj_symm (j w) (j uV), Complex.conj_im],
        show ⟪y, j (Complex.I • w)⟫_ℝ = (⟪j w, y⟫_ℂ).im by
            rw [map_smul, real_inner_eq_re_inner, RCLike.re_to_complex, inner_smul_right,
              Complex.I_mul, ← inner_conj_symm (j w) y, Complex.conj_im]] at hi
      simp only [Complex.add_im, Complex.im_ofReal_mul, hi]
  obtain ⟨u₀, hu₀⟩ := hL_surj (y - (c : ℝ) • j uV)
  have hu_eq : (u₀ : V) = uV := ext_inner_left ℂ fun w ↦ by
    rw [← hL_symm u₀ w, hu₀, inner_sub_right, ← Complex.coe_smul, inner_smul_right]
    linear_combination -(hcomplex_eq w)
  exact ⟨u₀, by rw [hu₀, hu_eq, sub_add_cancel]⟩

/-- The real restriction of `fractionalDampedGenerator` is `m`-dissipative for all `η ≥ 0`. -/
theorem isMDissipative_fractionalDampedGenerator {j : V →L[ℂ] H} (hj : Function.Injective j)
    {L : V →ₗ.[ℂ] H} (hL_symm : ∀ (u : L.domain) (w : V), ⟪j w, L u⟫_ℂ = ⟪w, (u : V)⟫_ℂ)
    (hL_surj : Function.Surjective L) {α η : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hη : 0 ≤ η) :
    IsMDissipative ((fractionalDampedGenerator hj L hα0 hα1 η).restrictScalars ℝ) := by
  refine (isDissipative_fractionalDampedGenerator hj hL_symm hα0 hα1 hη).isMDissipative
    zero_lt_one fun F ↦ ?_
  set c : ℝ := 1 + (1 + η) ^ (α - 1); have hc_pos : 0 ≤ c := by positivity
  have hz1 : 0 < (1 : ℂ).re + η ∨ (1 : ℂ).im ≠ 0 := Or.inl (by simp; linarith)
  have hΦh_mem := memLp_div_one_add_sq_add_eta hη F.diff
  set Φh : Lp H 2 (volume : Measure ℝ) := hΦh_mem.1.toLp _
  have hξΦh : MemLp (fun ξ : ℝ ↦ ξ • Φh ξ) 2 volume :=
    hΦh_mem.2.ae_eq (hΦh_mem.1.coeFn_toLp.mono fun ξ hξ ↦ by dsimp only; rw [hξ])
  have hint_Φh := integrable_mbodjeWeight_smul_of_memLp_mul hα0 hα1 hξΦh
  set y : H := F.vel + c • j F.pos - (mbodjeConstant α : ℝ) • ∫ ξ : ℝ, mbodjeWeight α ξ • Φh ξ
  obtain ⟨u, hu⟩ := exists_stiffness_add_smul_eq hL_symm hL_surj hc_pos y
  set v : V := (u : V) - F.pos
  have hΦv_mem := memLp_mbodjeResolvent_smul (η := η) (z := (1 : ℂ)) hα0 hα1 hz1 (j v)
  set Φv : Lp H 2 (volume : Measure ℝ) := hΦv_mem.toLp _
  have hξΦv : MemLp (fun ξ : ℝ ↦ ξ • Φv ξ) 2 volume :=
    (memLp_mul_mbodjeResolvent_one hα0 hα1 hη (j v)).ae_eq
      (hΦv_mem.coeFn_toLp.mono fun ξ hξ ↦ by dsimp only; rw [hξ])
  have hint_Φv := integrable_mbodjeWeight_smul_of_memLp_mul hα0 hα1 hξΦv
  set Φ : Lp H 2 (volume : Measure ℝ) := Φh + Φv
  have hξΦ : MemLp (fun ξ : ℝ ↦ ξ • Φ ξ) 2 volume :=
    (hξΦh.add hξΦv).ae_eq ((Lp.coeFn_add Φh Φv).mono fun ξ hξ ↦ by
      change ξ • Φh ξ + ξ • Φv ξ = ξ • (Φh + Φv) ξ; rw [hξ, Pi.add_apply, smul_add])
  have hdiff_ae : ∀ᵐ ξ ∂volume,
      -((ξ ^ 2 + η : ℝ) : ℂ) • Φ ξ + (mbodjeWeight α ξ : ℝ) • j v = Φ ξ - F.diff ξ := by
    filter_upwards [Lp.coeFn_add Φh Φv, hΦh_mem.1.coeFn_toLp,
      memLp_mbodjeResolvent_toLp_ae_eq hα0 hα1 hz1 (j v)] with ξ hadd h1 h2
    have h1' : ((1 : ℂ) + ((ξ ^ 2 + η : ℝ) : ℂ)) • Φh ξ = F.diff ξ := by
      have hne : ((1 + ξ ^ 2 + η : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      rw [h1, show ((1 : ℂ) + ((ξ ^ 2 + η : ℝ) : ℂ)) = ((1 + ξ ^ 2 + η : ℝ) : ℂ) by
        push_cast; ring, smul_smul, mul_inv_cancel₀ hne, one_smul]
    have hsum : Φ ξ + ((ξ ^ 2 + η : ℝ) : ℂ) • Φ ξ = F.diff ξ + (mbodjeWeight α ξ : ℝ) • j v := by
      have h0 : ((1 : ℂ) + ((ξ ^ 2 + η : ℝ) : ℂ)) • Φ ξ =
          F.diff ξ + (mbodjeWeight α ξ : ℝ) • j v := by
        rw [hadd, Pi.add_apply, smul_add, h1', h2]
      rwa [add_smul, one_smul] at h0
    rw [neg_smul]
    calc -(((ξ ^ 2 + η : ℝ) : ℂ) • Φ ξ) + (mbodjeWeight α ξ : ℝ) • j v
        = (Φ ξ + ((ξ ^ 2 + η : ℝ) : ℂ) • Φ ξ) - F.diff ξ - ((ξ ^ 2 + η : ℝ) : ℂ) • Φ ξ := by
          rw [hsum]; abel
      _ = Φ ξ - F.diff ξ := by abel
  have hdiff_mem : MemLp (fun ξ : ℝ ↦
      -((ξ ^ 2 + η : ℝ) : ℂ) • Φ ξ + (mbodjeWeight α ξ : ℝ) • j v) 2 volume :=
    ((Lp.memLp Φ).sub (Lp.memLp F.diff)).ae_eq (hdiff_ae.mono fun _ hξ ↦ hξ.symm)
  let X_val : FractionalDampedSpace V H α hα0 hα1 := ⟨(u : V), j v, Φ⟩
  have hX_mem := mk_mem_fractionalDampedGenerator_domain hj L hα0 hα1 η u v Φ hξΦ hdiff_mem
  refine ⟨⟨X_val, (LinearPMap.mem_restrictScalars_domain ℝ _).mpr hX_mem⟩, ?_⟩
  dsimp only; rw [(fractionalDampedGenerator hj L hα0 hα1 η).restrictScalars_apply ℝ, one_smul]
  change X_val - fractionalDampedGenerator hj L hα0 hα1 η ⟨X_val, hX_mem⟩ = F
  rw [fractionalDampedGenerator_apply_mk hj L hα0 hα1 η u v Φ hξΦ hdiff_mem]
  have hout_v : (mbodjeConstant α : ℝ) • ∫ ξ : ℝ, mbodjeWeight α ξ • Φv ξ =
      ((1 + η) ^ (α - 1) : ℝ) • j v := by
    have h := mbodjeResolvent_output_integral hα0 hα1 hz1
      (memLp_mbodjeResolvent_toLp_ae_eq hα0 hα1 hz1 (j v))
    change (mbodjeConstant α : ℝ) • ∫ ξ : ℝ, mbodjeWeight α ξ • Φv ξ =
      (((η : ℂ) + (1 : ℂ)) ^ ((α - 1 : ℝ) : ℂ)) • j v at h
    rw [h, show (η : ℂ) + (1 : ℂ) = ((1 + η : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (by linarith : 0 ≤ 1 + η), Complex.coe_smul]
  have hout_tot : (mbodjeConstant α : ℝ) • ∫ ξ : ℝ, mbodjeWeight α ξ • Φ ξ =
      (mbodjeConstant α : ℝ) • (∫ ξ : ℝ, mbodjeWeight α ξ • Φh ξ) +
        ((1 + η) ^ (α - 1) : ℝ) • j v := by
    rw [show (∫ ξ : ℝ, mbodjeWeight α ξ • Φ ξ) =
      (∫ ξ : ℝ, mbodjeWeight α ξ • Φh ξ) + ∫ ξ : ℝ, mbodjeWeight α ξ • Φv ξ by
        rw [← integral_add hint_Φh hint_Φv]
        exact integral_congr_ae ((Lp.coeFn_add Φh Φv).mono fun ξ hξ ↦ by
          change mbodjeWeight α ξ • (Φh + Φv) ξ = _; rw [hξ, Pi.add_apply, smul_add]),
      smul_add, hout_v]
  refine FractionalDampedSpace.ext (by change (u : V) - ((u : V) - F.pos) = F.pos; abel) ?_ ?_
  · change j v - (-L u - (mbodjeConstant α : ℝ) • ∫ ξ : ℝ, mbodjeWeight α ξ • Φ ξ) = F.vel
    rw [hout_tot]
    have hcomb : j v + L u + ((1 + η) ^ (α - 1) : ℝ) • j v =
        (L u + c • j (u : V)) - c • j F.pos := by
      rw [map_sub j (u : V) F.pos, smul_sub, show c = 1 + (1 + η) ^ (α - 1) from rfl,
        add_smul, one_smul, add_smul, one_smul]; abel
    calc j v - (-L u - ((mbodjeConstant α : ℝ) • (∫ ξ : ℝ, mbodjeWeight α ξ • Φh ξ) +
            ((1 + η) ^ (α - 1) : ℝ) • j v))
        = (j v + L u + ((1 + η) ^ (α - 1) : ℝ) • j v) +
            (mbodjeConstant α : ℝ) • ∫ ξ : ℝ, mbodjeWeight α ξ • Φh ξ := by abel
      _ = (y - c • j F.pos) + (mbodjeConstant α : ℝ) • ∫ ξ : ℝ, mbodjeWeight α ξ • Φh ξ := by
            rw [hcomb, hu]
      _ = F.vel := by dsimp [y]; abel
  · apply Lp.ext
    filter_upwards [Lp.coeFn_sub Φ (hdiff_mem.toLp _), hdiff_mem.coeFn_toLp, hdiff_ae]
      with ξ hsub hto hae
    change (Φ - hdiff_mem.toLp _) ξ = F.diff ξ; rw [hsub, Pi.sub_apply, hto, hae]; abel

omit [CompleteSpace V] [CompleteSpace H] in
/-- Density of the domain of `fractionalDampedGenerator` when `L.domain` is dense in `V` and `j`
has dense range in `H`. -/
theorem dense_fractionalDampedGenerator_domain {j : V →L[ℂ] H} (hj : Function.Injective j)
    (L : V →ₗ.[ℂ] H) {α η : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hη : 0 ≤ η)
    (hdenseL : Dense (L.domain : Set V)) (hdensej : DenseRange j) :
    Dense ((fractionalDampedGenerator hj L hα0 hα1 η).domain :
      Set (FractionalDampedSpace V H α hα0 hα1)) := by
  rw [Metric.dense_iff]; intro X ε hε
  have hμ_pos : 0 < mbodjeConstant α := mbodjeConstant_pos hα0 hα1
  have hsqrt_pos : 0 < Real.sqrt (mbodjeConstant α) := Real.sqrt_pos.mpr hμ_pos
  obtain ⟨u₀, hu₀_ball, hu₀_mem⟩ := Metric.dense_iff.mp hdenseL X.pos (ε / 3) (by positivity)
  obtain ⟨y₀, hy₀_ball, v, hv_eq⟩ := Metric.dense_iff.mp hdensej X.vel (ε / 3) (by positivity)
  have hz1 : 0 < (1 : ℂ).re + η ∨ (1 : ℂ).im ≠ 0 := Or.inl (by simp; linarith)
  have hΦv_mem := memLp_mbodjeResolvent_smul (η := η) (z := (1 : ℂ)) hα0 hα1 hz1 (j v)
  set Φv : Lp H 2 (volume : Measure ℝ) := hΦv_mem.toLp _
  set Ψ₀ : Lp H 2 (volume : Measure ℝ) := X.diff - Φv
  let trunc (n : ℕ) : ℝ → H := Set.indicator (Icc (-(n : ℝ)) (n : ℝ)) Ψ₀
  have htrunc_mem : ∀ n : ℕ, MemLp (trunc n) 2 volume := fun n ↦
    (Lp.memLp Ψ₀).indicator measurableSet_Icc.nullMeasurableSet
  have htail_tendsto : Tendsto (fun n : ℕ ↦ ∫ ξ : ℝ, ‖Ψ₀ ξ - trunc n ξ‖ ^ 2) atTop (𝓝 0) := by
    have hdom := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable Ψ₀)).mp (Lp.memLp Ψ₀)
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence (fun ξ ↦ ‖Ψ₀ ξ‖ ^ 2)
      (F := fun n ξ ↦ ‖Ψ₀ ξ - trunc n ξ‖ ^ 2) (f := fun _ ↦ (0 : ℝ))
      (fun n ↦ (((Lp.aestronglyMeasurable Ψ₀).sub (htrunc_mem n).aestronglyMeasurable).norm.pow 2))
      hdom (fun n ↦ ae_of_all _ fun ξ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        by_cases hξ : ξ ∈ Icc (-(n : ℝ)) (n : ℝ) <;> simp [trunc, hξ])
      (ae_of_all _ fun ξ ↦ by
        obtain ⟨N, hN⟩ := exists_nat_gt |ξ|
        exact tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ by
          have hξ : ξ ∈ Icc (-(n : ℝ)) (n : ℝ) :=
            ⟨by linarith [neg_abs_le ξ, hN.le.trans (Nat.cast_le.mpr hn)],
              (le_abs_self ξ).trans (hN.le.trans (Nat.cast_le.mpr hn))⟩
          simp [trunc, hξ])
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htail_tendsto)
    ((ε / (3 * Real.sqrt (mbodjeConstant α))) ^ 2) (by positivity)
  have htail_lt : ∫ ξ : ℝ, ‖Ψ₀ ξ - trunc N ξ‖ ^ 2 <
      (ε / (3 * Real.sqrt (mbodjeConstant α))) ^ 2 := by
    have h1 := hN N le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at h1
  set ΨN : Lp H 2 (volume : Measure ℝ) := (htrunc_mem N).toLp _
  set ΦN : Lp H 2 (volume : Measure ℝ) := ΨN + Φv
  have hΨN_norm : ‖Ψ₀ - ΨN‖ < ε / (3 * Real.sqrt (mbodjeConstant α)) := by
    have hsq_eq : ‖Ψ₀ - ΨN‖ ^ 2 = ∫ ξ : ℝ, ‖Ψ₀ ξ - trunc N ξ‖ ^ 2 := by
      rw [show ‖Ψ₀ - ΨN‖ ^ 2 = (⟪Ψ₀ - ΨN, Ψ₀ - ΨN⟫_ℂ).re by
          simpa using (inner_self_eq_norm_sq (𝕜 := ℂ) (Ψ₀ - ΨN)).symm, L2.inner_def,
        show (∫ ξ : ℝ, ⟪(Ψ₀ - ΨN) ξ, (Ψ₀ - ΨN) ξ⟫_ℂ) =
          ((∫ ξ : ℝ, ‖(Ψ₀ - ΨN) ξ‖ ^ 2 : ℝ) : ℂ) by
            rw [← integral_complex_ofReal]
            exact integral_congr_ae (ae_of_all _ fun ξ ↦ by
              dsimp only; rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl),
        Complex.ofReal_re]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub Ψ₀ ΨN, (htrunc_mem N).coeFn_toLp] with ξ hsub hto
      rw [hsub, Pi.sub_apply, hto]
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) (hsq_eq ▸ htail_lt)
  have hξΨN : MemLp (fun ξ : ℝ ↦ ξ • ΨN ξ) 2 volume :=
    ((Lp.memLp Ψ₀).const_smul (N : ℝ)).mono
      (measurable_id.aestronglyMeasurable.smul (Lp.aestronglyMeasurable ΨN))
      ((htrunc_mem N).coeFn_toLp.mono fun ξ hξ ↦ by
        rw [hξ, norm_smul, Real.norm_eq_abs, Pi.smul_apply, norm_smul,
          Real.norm_of_nonneg (Nat.cast_nonneg N)]; dsimp only [trunc]
        by_cases hmem : ξ ∈ Icc (-(N : ℝ)) (N : ℝ)
        · rw [Set.indicator_of_mem hmem]
          exact mul_le_mul_of_nonneg_right (abs_le.mpr hmem) (norm_nonneg _)
        · rw [Set.indicator_of_notMem hmem, norm_zero, mul_zero]; positivity)
  have hsqΨN : MemLp (fun ξ : ℝ ↦ -((ξ ^ 2 + η : ℝ) : ℂ) • ΨN ξ) 2 volume :=
    ((Lp.memLp Ψ₀).const_smul ((N : ℝ) ^ 2 + η)).mono
      ((((Complex.continuous_ofReal.measurable.comp
        ((measurable_id.pow_const 2).add_const η)).neg).aestronglyMeasurable).smul
        (Lp.aestronglyMeasurable ΨN))
      ((htrunc_mem N).coeFn_toLp.mono fun ξ hξ ↦ by
        rw [hξ, norm_smul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by positivity)]; dsimp only [trunc]
        by_cases hmem : ξ ∈ Icc (-(N : ℝ)) (N : ℝ)
        · rw [Set.indicator_of_mem hmem]
          have : ξ ^ 2 ≤ (N : ℝ) ^ 2 := by
            simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg ξ) (abs_le.mpr hmem) 2
          exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        · rw [Set.indicator_of_notMem hmem, norm_zero, mul_zero]; positivity)
  have hξΦv : MemLp (fun ξ : ℝ ↦ ξ • Φv ξ) 2 volume :=
    (memLp_mul_mbodjeResolvent_one hα0 hα1 hη (j v)).ae_eq
      (hΦv_mem.coeFn_toLp.mono fun ξ hξ ↦ by dsimp only; rw [hξ])
  have hξΦN : MemLp (fun ξ : ℝ ↦ ξ • ΦN ξ) 2 volume :=
    (hξΨN.add hξΦv).ae_eq ((Lp.coeFn_add ΨN Φv).mono fun ξ hξ ↦ by
      change ξ • ΨN ξ + ξ • Φv ξ = ξ • (ΨN + Φv) ξ; rw [hξ, Pi.add_apply, smul_add])
  have hdiffΦN : MemLp (fun ξ : ℝ ↦
      -((ξ ^ 2 + η : ℝ) : ℂ) • ΦN ξ + (mbodjeWeight α ξ : ℝ) • j v) 2 volume := by
    refine (hsqΨN.add (Lp.memLp Φv)).ae_eq ?_
    filter_upwards [Lp.coeFn_add ΨN Φv,
      memLp_mbodjeResolvent_toLp_ae_eq hα0 hα1 hz1 (j v)] with ξ hadd h2
    change -((ξ ^ 2 + η : ℝ) : ℂ) • ΨN ξ + Φv ξ =
      -((ξ ^ 2 + η : ℝ) : ℂ) • ΦN ξ + (mbodjeWeight α ξ : ℝ) • j v
    rw [hadd, Pi.add_apply, smul_add]; rw [add_smul, one_smul] at h2; rw [neg_smul, neg_smul]
    calc -(((ξ ^ 2 + η : ℝ) : ℂ) • ΨN ξ) + Φv ξ
        = -(((ξ ^ 2 + η : ℝ) : ℂ) • ΨN ξ) +
            ((Φv ξ + ((ξ ^ 2 + η : ℝ) : ℂ) • Φv ξ) - ((ξ ^ 2 + η : ℝ) : ℂ) • Φv ξ) := by abel
      _ = -(((ξ ^ 2 + η : ℝ) : ℂ) • ΨN ξ) +
            -(((ξ ^ 2 + η : ℝ) : ℂ) • Φv ξ) + (mbodjeWeight α ξ : ℝ) • j v := by rw [h2]; abel
  let Y : FractionalDampedSpace V H α hα0 hα1 := ⟨u₀, j v, ΦN⟩
  refine ⟨Y, ?_, mk_mem_fractionalDampedGenerator_domain hj L hα0 hα1 η ⟨u₀, hu₀_mem⟩ v ΦN
    hξΦN hdiffΦN⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have h1 : ‖u₀ - X.pos‖ < ε / 3 := by simpa [Metric.mem_ball, dist_eq_norm] using hu₀_ball
  have h2 : ‖j v - X.vel‖ < ε / 3 := by simpa [Metric.mem_ball, dist_eq_norm, hv_eq] using hy₀_ball
  have h3 : ‖ΦN - X.diff‖ < ε / (3 * Real.sqrt (mbodjeConstant α)) := by
    rwa [show ΦN - X.diff = -(Ψ₀ - ΨN) by dsimp [ΦN, Ψ₀]; abel, norm_neg]
  have hsq : ‖Y - X‖ ^ 2 < ε ^ 2 := by
    rw [FractionalDampedSpace.norm_sq_eq]
    change ‖u₀ - X.pos‖ ^ 2 + ‖j v - X.vel‖ ^ 2 + mbodjeConstant α * ‖ΦN - X.diff‖ ^ 2 < ε ^ 2
    have h1sq := pow_lt_pow_left₀ h1 (norm_nonneg _) two_ne_zero
    have h2sq := pow_lt_pow_left₀ h2 (norm_nonneg _) two_ne_zero
    have h3sq : mbodjeConstant α * ‖ΦN - X.diff‖ ^ 2 < (ε / 3) ^ 2 :=
      (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h3 (norm_nonneg _) two_ne_zero) hμ_pos).trans_eq
        (by rw [div_pow, mul_pow, Real.sq_sqrt hμ_pos.le]; field_simp [hμ_pos.ne'])
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq

section ContractionSemigroup

variable {j : V →L[ℂ] H} (hj : Function.Injective j) {L : V →ₗ.[ℂ] H}
  (hL_symm : ∀ (u : L.domain) (w : V), ⟪j w, L u⟫_ℂ = ⟪w, (u : V)⟫_ℂ)
  (hL_surj : Function.Surjective L) {α η : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hη : 0 ≤ η)
  (hdenseL : Dense (L.domain : Set V)) (hdensej : DenseRange j)
include hL_symm hL_surj hα0 hα1 hη hdenseL hdensej

/-- The unique complex-linear contraction semigroup on `FractionalDampedSpace V H α hα0 hα1`
generated by `fractionalDampedGenerator hj L hα0 hα1 η` via the Lumer–Phillips theorem. -/
def fractionalDampedSemigroup : ContractionSemigroup (FractionalDampedSpace V H α hα0 hα1) :=
  (isMDissipative_fractionalDampedGenerator hj hL_symm hL_surj hα0 hα1 hη).yosidaLimitSemigroup
    (by
      have hdom : ((((fractionalDampedGenerator hj L hα0 hα1 η).restrictScalars ℝ).domain :
          Submodule ℝ _) : Set (FractionalDampedSpace V H α hα0 hα1)) =
          ((fractionalDampedGenerator hj L hα0 hα1 η).domain :
            Set (FractionalDampedSpace V H α hα0 hα1)) := by ext X; simp
      rw [hdom]
      exact dense_fractionalDampedGenerator_domain hj L hα0 hα1 hη hdenseL hdensej)

/-- The real infinitesimal generator of `fractionalDampedSemigroup` is the real restriction of
`fractionalDampedGenerator`. -/
@[simp]
theorem fractionalDampedSemigroup_generator :
    (fractionalDampedSemigroup hj hL_symm hL_surj hα0 hα1 hη hdenseL
        hdensej).toStronglyContinuousSemigroup.generator =
      (fractionalDampedGenerator hj L hα0 hα1 η).restrictScalars ℝ :=
  (isMDissipative_fractionalDampedGenerator hj hL_symm hL_surj hα0 hα1
    hη).yosidaLimitSemigroup_generator _

/-- `fractionalDampedSemigroup` is complex linear. -/
theorem fractionalDampedSemigroup_isComplexLinear :
    (fractionalDampedSemigroup hj hL_symm hL_surj hα0 hα1 hη hdenseL
      hdensej).toStronglyContinuousSemigroup.IsComplexLinear :=
  StronglyContinuousSemigroup.isComplexLinear_of_generator_eq_restrictScalars _
    (fractionalDampedSemigroup_generator hj hL_symm hL_surj hα0 hα1 hη hdenseL hdensej)

/-- The complex generator of `fractionalDampedSemigroup` equals `fractionalDampedGenerator`. -/
@[simp]
theorem fractionalDampedSemigroup_complexGenerator :
    (fractionalDampedSemigroup hj hL_symm hL_surj hα0 hα1 hη hdenseL
        hdensej).toStronglyContinuousSemigroup.complexGenerator
        (fractionalDampedSemigroup_isComplexLinear hj hL_symm hL_surj hα0 hα1 hη hdenseL hdensej) =
      fractionalDampedGenerator hj L hα0 hα1 η :=
  StronglyContinuousSemigroup.complexGenerator_eq_of_generator_eq_restrictScalars _
    (fractionalDampedSemigroup_isComplexLinear hj hL_symm hL_surj hα0 hα1 hη hdenseL hdensej)
    (fractionalDampedSemigroup_generator hj hL_symm hL_surj hα0 hα1 hη hdenseL hdensej)

/-- Uniqueness of the contraction semigroup generated by `fractionalDampedGenerator`. -/
theorem fractionalDampedSemigroup_unique :
    ∃! S : ContractionSemigroup (FractionalDampedSpace V H α hα0 hα1),
      S.toStronglyContinuousSemigroup.generator =
        (fractionalDampedGenerator hj L hα0 hα1 η).restrictScalars ℝ :=
  ⟨fractionalDampedSemigroup hj hL_symm hL_surj hα0 hα1 hη hdenseL hdensej,
    fractionalDampedSemigroup_generator hj hL_symm hL_surj hα0 hα1 hη hdenseL hdensej,
    fun _ hS ↦ ContractionSemigroup.eq_of_generator_eq
      (hS.trans (fractionalDampedSemigroup_generator hj hL_symm hL_surj hα0 hα1 hη hdenseL
        hdensej).symm)⟩

/-- **Energy dissipation derivative law**: along any classical orbit `U(t) = S(t) U₀` starting in
`D(𝒜)` at `t > 0`, the energy `E(t) = (1 / 2) * ‖U(t)‖²` satisfies
`E'(t) = -μ(α) ∫ (ξ² + η) ‖U(t).diff ξ‖² dξ`. -/
theorem hasDerivAt_half_norm_sq_fractionalDampedSemigroup
    (U₀ : (fractionalDampedGenerator hj L hα0 hα1 η).domain) {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun s : ℝ ↦ (1 / 2 : ℝ) *
        ‖(fractionalDampedSemigroup hj hL_symm hL_surj hα0 hα1 hη hdenseL
          hdensej).toStronglyContinuousSemigroup.realOperator s
            (U₀ : FractionalDampedSpace V H α hα0 hα1)‖ ^ 2)
      (-mbodjeConstant α * ∫ ξ : ℝ, (ξ ^ 2 + η) *
        ‖((fractionalDampedSemigroup hj hL_symm hL_surj hα0 hα1 hη hdenseL
          hdensej).toStronglyContinuousSemigroup.realOperator t
            (U₀ : FractionalDampedSpace V H α hα0 hα1)).diff ξ‖ ^ 2)
      t := by
  set S := (fractionalDampedSemigroup hj hL_symm hL_surj hα0 hα1 hη hdenseL
    hdensej).toStronglyContinuousSemigroup
  have hgen := fractionalDampedSemigroup_generator hj hL_symm hL_surj hα0 hα1 hη hdenseL hdensej
  have hU₀_mem : (U₀ : FractionalDampedSpace V H α hα0 hα1) ∈ S.domain :=
    (S.mem_domain_iff_of_generator_eq_restrictScalars hgen).mpr U₀.2
  have hUt_A : S.realOperator t (U₀ : FractionalDampedSpace V H α hα0 hα1) ∈
      (fractionalDampedGenerator hj L hα0 hα1 η).domain :=
    (S.mem_domain_iff_of_generator_eq_restrictScalars hgen).mp (S.realOperator_mem_domain hU₀_mem)
  have horbit : HasDerivAt
      (fun s : ℝ ↦ S.realOperator s (U₀ : FractionalDampedSpace V H α hα0 hα1))
      (fractionalDampedGenerator hj L hα0 hα1 η ⟨_, hUt_A⟩) t := by
    have h1 := (S.realOperator_hasDerivWithinAt_Ici ⟨U₀, hU₀_mem⟩ ht.le).hasDerivAt
      (Ici_mem_nhds ht)
    rwa [LinearPMap.congr_fun_restrictScalars ℝ hgen _ hUt_A] at h1
  let _ : InnerProductSpace ℝ (FractionalDampedSpace V H α hα0 hα1) :=
    InnerProductSpace.rclikeToReal ℂ _
  have hhalf := (horbit.inner ℝ horbit).const_mul (1 / 2 : ℝ)
  have hfn : (fun s : ℝ ↦ (1 / 2 : ℝ) *
      ⟪S.realOperator s (U₀ : FractionalDampedSpace V H α hα0 hα1),
        S.realOperator s (U₀ : FractionalDampedSpace V H α hα0 hα1)⟫_ℝ) =
      fun s : ℝ ↦ (1 / 2 : ℝ) *
        ‖S.realOperator s (U₀ : FractionalDampedSpace V H α hα0 hα1)‖ ^ 2 := by
    ext s; rw [real_inner_self_eq_norm_sq]
  rw [hfn] at hhalf; refine hhalf.congr_deriv ?_
  rw [real_inner_comm (S.realOperator t (U₀ : FractionalDampedSpace V H α hα0 hα1)) _,
    ← two_mul, ← mul_assoc]; norm_num
  rw [real_inner_eq_re_inner, RCLike.re_to_complex, ← inner_conj_symm, Complex.conj_re,
    re_inner_fractionalDampedGenerator_self hj hL_symm hα0 hα1 η ⟨_, hUt_A⟩, neg_mul]

/-- The energy `E(t) = (1 / 2) * ‖S(t) U₀‖²` is antitone (nonincreasing) on `[0, ∞)` for every
initial state `U₀ ∈ FractionalDampedSpace V H α hα0 hα1`. -/
theorem antitoneOn_half_norm_sq_fractionalDampedSemigroup
    (U₀ : FractionalDampedSpace V H α hα0 hα1) :
    AntitoneOn
      (fun t : ℝ ↦ (1 / 2 : ℝ) *
        ‖(fractionalDampedSemigroup hj hL_symm hL_surj hα0 hα1 hη hdenseL
          hdensej).toStronglyContinuousSemigroup.realOperator t U₀‖ ^ 2)
      (Ici 0) := by
  intro s hs t ht hst
  set C := fractionalDampedSemigroup hj hL_symm hL_surj hα0 hα1 hη hdenseL hdensej
  have hsplit : C.toStronglyContinuousSemigroup.realOperator t U₀ =
      C.toStronglyContinuousSemigroup.realOperator (t - s)
        (C.toStronglyContinuousSemigroup.realOperator s U₀) := by
    rw [← ContinuousLinearMap.comp_apply,
      ← C.toStronglyContinuousSemigroup.realOperator_add _ _ (sub_nonneg.mpr hst) hs,
      sub_add_cancel]
  have hle : ‖C.toStronglyContinuousSemigroup.realOperator t U₀‖ ≤
      ‖C.toStronglyContinuousSemigroup.realOperator s U₀‖ := by
    rw [hsplit]
    exact ((C.toStronglyContinuousSemigroup.realOperator (t - s)).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (C.contracting_real (t - s)))
  linarith [pow_le_pow_left₀ (norm_nonneg _) hle 2]

end ContractionSemigroup

end SemigroupGeneration


end Papers.arxiv_2405_18619

end
