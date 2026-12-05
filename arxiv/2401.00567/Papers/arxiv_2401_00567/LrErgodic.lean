module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: el Houcein el Abdalaoui, Michael Lin, "Mean
   ergodic theorems in $L^r(\mu)$ and $H^r(\mathbb T)$, $0<r<1$", arXiv:2401.00567,
   https://arxiv.org/abs/2401.00567. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_00567.Defs
public import Mathlib.Dynamics.Ergodic.Ergodic
import Mathlib.Dynamics.Ergodic.Function
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Basic Mean Ergodic Theory in $L^r(\mu)$ ($0 < r < 1$) for `arXiv:2401.00567`

Formalizes the basic mean ergodic theorems and coboundary convergence results in Section 2 of el
Abdalaoui and Lin (`arXiv:2401.00567`): invariance and ergodicity of $L^r$-limits of Cesàro
averages, characterization of $\overline{(I - T)L^r(\mu)}$, and $\liminf$ / geometric
subsequence almost everywhere convergence for coboundaries.

## Main declarations
- `integral_norm_koopman_iterate_rpow`: Koopman iterates preserve $\int \|f\|^r\,d\mu$.
- `koopman_coboundary_iterate`: iterates of a coboundary $h - Th$ telescope $\mu$-a.e.
- `tendstoLr_cesaroAvg_invariant` and `tendstoLr_cesaroAvg_ae_const_of_ergodic`: invariance and
  ergodicity of $L^r$-limits of Cesàro averages (`Lemma \ref{limit}`).
- `tendstoLr_cesaroAvg_sub_limit_zero`: Cesàro averages of $f - g$ converge to $0$ (Corollary).
- `tendstoLr_cesaroAvg_zero_of_mem_coboundary` and
  `inCoboundaryClosure_of_tendstoLr_cesaroAvg_zero`: characterization of
  $\overline{(I - T)L^r(\mu)}$ (`Theorem \ref{main1}`).
- `ae_liminf_norm_cesaroAvg_eq_zero` and `ae_tendsto_cesaroAvg_geom_zero`: pointwise $\liminf$ and
  lacunary-subsequence a.e. convergence to $0$ for coboundaries.

## Source correspondence
Section 2 (`Lemma \ref{limit}`, Corollary, `Theorem \ref{main1}`, and a.e. coboundary convergence
remarks) of `main.tex`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2401_00567

section BasicMeanErgodic

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma memLr_cesaroAvg {μ : Measure X} {θ : X → X}
    (hθ : MeasurePreserving θ μ μ) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    {f : X → E} (hf : MemLr μ r f) (n : ℕ) :
    MemLr μ r (cesaroAvg θ n f) := by
  have hsum : MemLr μ r (fun x ↦ ∑ k ∈ Finset.range n, (koopman θ)^[k] f x) := by
    induction n with
    | zero => exact memLr_zero (E := E) μ hr0
    | succ n ih =>
      simp_rw [Finset.sum_range_succ]
      exact ih.add hr0 hr1 (memLr_koopman_iterate hθ hf n)
  exact hsum.smul ((n : ℝ)⁻¹)

omit [NormedSpace ℝ E] in
/-- Iterates of the Koopman operator induced by a measure-preserving map preserve the $L^r$-moment
$\int \|T^k f\|^r\,d\mu = \int \|f\|^r\,d\mu$. -/
theorem integral_norm_koopman_iterate_rpow {μ : Measure X} {θ : X → X}
    (hθ : MeasurePreserving θ μ μ) {r : ℝ} (hr0 : 0 ≤ r) {f : X → E}
    (hf : MemLr μ r f) (k : ℕ) :
    ∫ x, ‖(koopman θ)^[k] f x‖ ^ r ∂μ = ∫ x, ‖f x‖ ^ r ∂μ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h' := lrDist_koopman hθ hr0 (f := (koopman θ)^[k] f) (g := 0)
      (memLr_koopman_iterate hθ hf k).1 aestronglyMeasurable_const
    simp only [lrDist_apply, koopman_apply, Pi.zero_apply, sub_zero] at h'
    rw [Function.iterate_succ_apply']
    exact h'.trans ih

omit [NormedSpace ℝ E] in
/-- If $f = h - Th$ $\mu$-a.e., then $T^k f = T^k h - T^{k+1} h$ $\mu$-a.e. for every
$k \in \mathbb{N}$. -/
theorem koopman_coboundary_iterate {μ : Measure X} {θ : X → X}
    (hθ : MeasurePreserving θ μ μ) {f h : X → E}
    (hf_eq : ∀ᵐ x ∂μ, f x = h x - koopman θ h x) (k : ℕ) :
    (koopman θ)^[k] f =ᵐ[μ] (koopman θ)^[k] h - (koopman θ)^[k + 1] h := by
  induction k with
  | zero => filter_upwards [hf_eq] with x hx; simpa using hx
  | succ k ih =>
    filter_upwards [hθ.quasiMeasurePreserving.ae_eq_comp ih] with x hx
    simpa only [Function.iterate_succ_apply', Function.comp_apply, koopman_apply,
      Pi.sub_apply] using hx

private lemma tendsto_natCast_inv_rpow_mul {r : ℝ} (hr0 : 0 < r) (c : ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ r * c) atTop (nhds 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ r) atTop (nhds ((0 : ℝ) ^ r)) :=
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).rpow_const (Or.inr hr0.le)
  rw [Real.zero_rpow hr0.ne'] at h1
  simpa using h1.mul_const c

private lemma lrDist_cesaroAvg_sub_koopman_le {μ : Measure X} {θ : X → X}
    (hθ : MeasurePreserving θ μ μ) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    {f : X → E} (hf : MemLr μ r f) (n : ℕ) :
    lrDist μ r (cesaroAvg θ n f) (koopman θ (cesaroAvg θ n f)) ≤
      (n : ℝ)⁻¹ ^ r * (2 * ∫ x, ‖f x‖ ^ r ∂μ) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [Real.zero_rpow hr0.ne']
  · have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.one_le_iff_ne_zero.mpr hn0)
    have hpt : ∀ x, ‖cesaroAvg θ n f x - koopman θ (cesaroAvg θ n f) x‖ ^ r ≤
        (n : ℝ)⁻¹ ^ r * (‖f x‖ ^ r + ‖(koopman θ)^[n] f x‖ ^ r) := by
      intro x
      have hid := congr_arg (fun v : E ↦ (n : ℝ)⁻¹ • v) (nsmul_cesaroAvg_sub_koopman θ n f x)
      simp only [smul_smul, inv_mul_cancel₀ hnr.ne', one_smul,
        ite_eq_right_iff.mpr fun h ↦ absurd h hn0] at hid
      rw [hid, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnr.le),
        Real.mul_rpow (inv_nonneg.mpr hnr.le) (norm_nonneg _)]
      have hsub : ‖f x - (koopman θ)^[n] f x‖ ^ r ≤ ‖f x‖ ^ r + ‖(koopman θ)^[n] f x‖ ^ r := by
        simpa only [sub_zero, zero_sub, norm_neg] using
          norm_sub_rpow_le (u := f x) (v := (0 : E)) (w := (koopman θ)^[n] f x) hr0 hr1
      exact mul_le_mul_of_nonneg_left hsub (Real.rpow_nonneg (inv_nonneg.mpr hnr.le) r)
    calc lrDist μ r (cesaroAvg θ n f) (koopman θ (cesaroAvg θ n f))
        ≤ ∫ x, (n : ℝ)⁻¹ ^ r * (‖f x‖ ^ r + ‖(koopman θ)^[n] f x‖ ^ r) ∂μ :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
            ((hf.2.add (memLr_koopman_iterate hθ hf n).2).const_mul _) (ae_of_all _ hpt)
      _ = (n : ℝ)⁻¹ ^ r * (2 * ∫ x, ‖f x‖ ^ r ∂μ) := by
          rw [integral_const_mul, integral_add hf.2 (memLr_koopman_iterate hθ hf n).2,
            integral_norm_koopman_iterate_rpow hθ hr0.le hf n, two_mul]

/-- Any $L^r(\mu)$-limit $g \in L^r(\mu)$ of Cesàro averages of $f \in L^r(\mu)$ under a
measure-preserving transformation $\theta$ satisfies $g = g \circ \theta$ $\mu$-a.e. -/
theorem tendstoLr_cesaroAvg_invariant {μ : Measure X} {θ : X → X}
    (hθ : MeasurePreserving θ μ μ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {f g : X → E} (hf : MemLr μ r f) (hg : MemLr μ r g)
    (htend : TendstoLr μ r (cesaroAvg θ · f) g) :
    g =ᵐ[μ] koopman θ g := by
  have hdist0 : lrDist μ r g (koopman θ g) = 0 := by
    refine le_antisymm ?_ (lrDist_nonneg μ r g (koopman θ g))
    refine ge_of_tendsto' (x := atTop) (f := fun n ↦ lrDist μ r (cesaroAvg θ n f) g +
      (n : ℝ)⁻¹ ^ r * (2 * ∫ x, ‖f x‖ ^ r ∂μ) + lrDist μ r (cesaroAvg θ n f) g)
      (by simpa using (htend.tendsto_lrDist.add
        (tendsto_natCast_inv_rpow_mul hr0 _)).add htend.tendsto_lrDist) fun n ↦ ?_
    have hm := memLr_cesaroAvg hθ hr0 hr1.le hf n
    have htri1 := lrDist_triangle hr0 hr1.le (hg.sub hr0 hr1.le hm).2
      (hm.sub hr0 hr1.le (memLr_koopman hθ hg)).2
    have htri2 := lrDist_triangle hr0 hr1.le (hm.sub hr0 hr1.le (memLr_koopman hθ hm)).2
      ((memLr_koopman hθ hm).sub hr0 hr1.le (memLr_koopman hθ hg)).2
    rw [lrDist_comm μ r g (cesaroAvg θ n f)] at htri1
    rw [lrDist_koopman hθ hr0.le hm.1 hg.1] at htri2
    linarith [lrDist_cesaroAvg_sub_koopman_le hθ hr0 hr1.le hf n]
  have hae := (integral_eq_zero_iff_of_nonneg (f := fun x ↦ ‖g x - koopman θ g x‖ ^ r)
    (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    (hg.sub hr0 hr1.le (memLr_koopman hθ hg)).2).mp hdist0
  filter_upwards [hae] with x hx
  simp only [Pi.zero_apply] at hx
  have hnorm : ‖g x - koopman θ g x‖ = 0 := by
    by_contra hne
    have hpos := Real.rpow_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)) r
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

/-- When $\theta$ is ergodic, any $L^r(\mu)$-limit $g \in L^r(\mu)$ of Cesàro averages of
$f \in L^r(\mu)$ is $\mu$-a.e. equal to a constant. -/
theorem tendstoLr_cesaroAvg_ae_const_of_ergodic {μ : Measure X} {θ : X → X}
    (hθ : Ergodic θ μ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {f g : X → E} (hf : MemLr μ r f) (hg : MemLr μ r g)
    (htend : TendstoLr μ r (cesaroAvg θ · f) g) :
    ∃ c : E, g =ᵐ[μ] fun _ ↦ c :=
  hθ.ae_eq_const_of_ae_eq_comp_ae hg.1
    (tendstoLr_cesaroAvg_invariant hθ.toMeasurePreserving hr0 hr1 hf hg htend).symm

/-- If the Cesàro averages of $f \in L^r(\mu)$ converge in $L^r(\mu)$ to $g \in L^r(\mu)$, then
the Cesàro averages of $f - g$ converge in $L^r(\mu)$ to $0$. -/
theorem tendstoLr_cesaroAvg_sub_limit_zero {μ : Measure X} {θ : X → X}
    (hθ : MeasurePreserving θ μ μ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {f g : X → E} (hf : MemLr μ r f) (hg : MemLr μ r g)
    (htend : TendstoLr μ r (cesaroAvg θ · f) g) :
    TendstoLr μ r (cesaroAvg θ · (f - g)) 0 := by
  have hinv := tendstoLr_cesaroAvg_invariant hθ hr0 hr1 hf hg htend
  have hiter : ∀ k : ℕ, g =ᵐ[μ] (koopman θ)^[k] g := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hinv.trans (hθ.quasiMeasurePreserving.ae_eq_comp ih)
  have hfg : MemLr μ r (f - g) := hf.sub hr0 hr1.le hg
  rw [tendstoLr_iff]
  refine ⟨memLr_zero μ hr0,
    Filter.Eventually.of_forall fun n ↦ memLr_cesaroAvg hθ hr0 hr1.le hfg n,
    Filter.Eventually.of_forall fun n ↦ ?_,
    htend.tendsto_lrDist.congr' ?_⟩
  · simpa only [Pi.zero_apply, sub_zero] using (memLr_cesaroAvg hθ hr0 hr1.le hfg n).2
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hall : ∀ᵐ x ∂μ, ∀ k ∈ Finset.range n, g x = (koopman θ)^[k] g x :=
      ae_all_iff.mpr fun k ↦ by filter_upwards [hiter k] with x hx _ using hx
    have hsub : cesaroAvg θ n (f - g) =ᵐ[μ] cesaroAvg θ n f - g := by
      filter_upwards [hall] with x hx
      have hcongr : ∑ k ∈ Finset.range n, (koopman θ)^[k] g x = (n : ℝ) • g x := by
        rw [Finset.sum_congr rfl fun k hk ↦ (hx k hk).symm, Finset.sum_const,
          Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ]
      simp only [cesaroAvg_apply, Pi.sub_apply, koopman_iterate_apply, Finset.sum_sub_distrib,
        smul_sub] at hcongr ⊢
      rw [hcongr, smul_smul, inv_mul_cancel₀ hnr, one_smul]
    rw [lrDist_congr_ae hsub EventuallyEq.rfl, lrDist_sub_zero]

/-- Every coboundary $f \in (I - T)L^r(\mu)$ satisfies $M_n(T)f \to 0$ in $L^r(\mu)$. -/
theorem tendstoLr_cesaroAvg_zero_of_mem_coboundary {μ : Measure X} {θ : X → X}
    (hθ : MeasurePreserving θ μ μ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {f : X → E} (hcob : f ∈ coboundarySet θ μ r) :
    TendstoLr μ r (cesaroAvg θ · f) 0 := by
  rcases hcob with ⟨h, hh, hf_eq⟩
  have hsub_mem : MemLr μ r (h - koopman θ h) := hh.sub hr0 hr1.le (memLr_koopman hθ hh)
  have hf : MemLr μ r f := by
    refine ⟨hsub_mem.1.congr ?_, hsub_mem.2.congr ?_⟩
    · filter_upwards [hf_eq] with x hx using hx.symm
    · filter_upwards [hf_eq] with x hx using by simp only [Pi.sub_apply, hx]
  rw [tendstoLr_iff]
  refine ⟨memLr_zero μ hr0,
    Filter.Eventually.of_forall fun n ↦ memLr_cesaroAvg hθ hr0 hr1.le hf n,
    Filter.Eventually.of_forall fun n ↦ ?_, ?_⟩
  · simpa only [Pi.zero_apply, sub_zero] using (memLr_cesaroAvg hθ hr0 hr1.le hf n).2
  · refine squeeze_zero' (g := fun n : ℕ ↦ (n : ℝ)⁻¹ ^ r * (2 * ∫ x, ‖h x‖ ^ r ∂μ))
      (eventually_atTop.mpr ⟨0, fun n _ ↦ lrDist_nonneg μ r _ _⟩) ?_
      (tendsto_natCast_inv_rpow_mul hr0 _)
    filter_upwards [eventually_ge_atTop 1] with n _
    have hall : ∀ᵐ x ∂μ, ∀ k ∈ Finset.range n,
        (koopman θ)^[k] f x = (koopman θ)^[k] h x - (koopman θ)^[k + 1] h x :=
      ae_all_iff.mpr fun k ↦ by
        filter_upwards [koopman_coboundary_iterate hθ hf_eq k] with x hx _ using hx
    have havg : cesaroAvg θ n f =ᵐ[μ] cesaroAvg θ n h - koopman θ (cesaroAvg θ n h) := by
      filter_upwards [hall] with x hx
      simp only [cesaroAvg_apply, koopman_apply, Pi.sub_apply, ← smul_sub,
        ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [hx k hk, koopman_iterate_apply, koopman_iterate_apply, koopman_iterate_apply,
        Function.iterate_succ_apply]
    rw [lrDist_congr_ae havg EventuallyEq.rfl, lrDist_sub_zero]
    exact lrDist_cesaroAvg_sub_koopman_le hθ hr0 hr1.le hh n

/-- If $f \in L^r(\mu)$ satisfies $M_n(T)f \to 0$ in $L^r(\mu)$, then
$f \in \overline{(I - T)L^r(\mu)}$. -/
theorem inCoboundaryClosure_of_tendstoLr_cesaroAvg_zero {μ : Measure X} {θ : X → X}
    (hθ : MeasurePreserving θ μ μ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {f : X → E} (hf : MemLr μ r f) (htend : TendstoLr μ r (cesaroAvg θ · f) 0) :
    InCoboundaryClosure θ μ r f := by
  rw [inCoboundaryClosure_iff]
  refine ⟨hf, fun ε hε ↦ ?_⟩
  have htend_dist := htend.tendsto_lrDist
  rw [Metric.tendsto_atTop] at htend_dist
  rcases htend_dist ε hε with ⟨N, hN⟩
  set n := max N 1
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let h : X → E := fun x ↦
    (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range k, (koopman θ)^[j] f x
  have hh_mem : MemLr μ r h := by
    have hinner : ∀ k : ℕ, MemLr μ r (fun x ↦ ∑ j ∈ Finset.range k, (koopman θ)^[j] f x) := by
      intro k; induction k with
      | zero => exact memLr_zero (E := E) μ hr0
      | succ k ih =>
        simp_rw [Finset.sum_range_succ]
        exact ih.add hr0 hr1.le (memLr_koopman_iterate hθ hf k)
    have houter : MemLr μ r (fun x ↦
        ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range k, (koopman θ)^[j] f x) := by
      induction n with
      | zero => exact memLr_zero (E := E) μ hr0
      | succ m ih => simp_rw [Finset.sum_range_succ]; exact ih.add hr0 hr1.le (hinner m)
    exact houter.smul ((n : ℝ)⁻¹)
  refine ⟨f - cesaroAvg θ n f, ⟨h, hh_mem, ae_of_all _ fun x ↦ ?_⟩, ?_, ?_⟩
  · simp only [Pi.sub_apply, cesaroAvg_apply, koopman_apply, h, ← smul_sub,
      ← Finset.sum_sub_distrib]
    have hleft : f x = (n : ℝ)⁻¹ • ∑ _k ∈ Finset.range n, f x := by
      rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        inv_mul_cancel₀ hnr, one_smul]
    conv_lhs => rw [hleft, ← smul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hstep : ∀ j, (koopman θ)^[j] f x - (koopman θ)^[j] f (θ x) =
        (koopman θ)^[j] f x - (koopman θ)^[j + 1] f x := fun j ↦ by
      rw [koopman_iterate_apply, koopman_iterate_apply, koopman_iterate_apply,
        Function.iterate_succ_apply]
    simp_rw [hstep]
    rw [Finset.sum_range_sub' (fun j ↦ (koopman θ)^[j] f x) k, Function.iterate_zero_apply]
  · simpa only [Pi.sub_apply, sub_sub_cancel] using (memLr_cesaroAvg hθ hr0 hr1.le hf n).2
  · have hd := hN n (le_max_left N 1)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (lrDist_nonneg μ r _ _)] at hd
    simpa [lrDist_apply] using hd

/-- Every coboundary $f \in (I - T)L^r(\mu)$ satisfies $\liminf_{n \to \infty} \|M_n(T)f\| = 0$
$\mu$-a.e. -/
theorem ae_liminf_norm_cesaroAvg_eq_zero {μ : Measure X} {θ : X → X}
    (hθ : MeasurePreserving θ μ μ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {f : X → E} (hf : MemLr μ r f) (hcob : f ∈ coboundarySet θ μ r) :
    ∀ᵐ x ∂μ, Filter.liminf (fun n ↦ ‖cesaroAvg θ n f x‖) atTop = 0 ∧
      IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ ‖cesaroAvg θ n f x‖) := by
  have htend := (tendstoLr_cesaroAvg_zero_of_mem_coboundary hθ hr0 hr1 hcob).tendsto_lrDist
  let φ : ℕ → X → ℝ≥0∞ := fun n x ↦ ENNReal.ofReal (‖cesaroAvg θ n f x‖ ^ r)
  have hmeas : ∀ n, AEMeasurable (φ n) μ := fun n ↦
    ((Real.continuous_rpow_const hr0.le).comp_aestronglyMeasurable
      (memLr_cesaroAvg hθ hr0 hr1.le hf n).1.norm).aemeasurable.ennreal_ofReal
  have hint_eq : ∀ n, ∫⁻ x, φ n x ∂μ = ENNReal.ofReal (lrDist μ r (cesaroAvg θ n f) 0) :=
    fun n ↦ by
      simpa [φ, lrDist_apply] using
        (ofReal_integral_eq_lintegral_ofReal
          (by simpa using (memLr_cesaroAvg hθ hr0 hr1.le hf n).2)
          (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)).symm
  have hfatou := MeasureTheory.lintegral_liminf_le' (u := atTop) (μ := μ) hmeas
  have hlim0 : Filter.liminf (fun n ↦ ∫⁻ x, φ n x ∂μ) atTop = 0 := by
    simp_rw [hint_eq]
    exact (by simpa using ENNReal.tendsto_ofReal htend :
      Tendsto (fun n ↦ ENNReal.ofReal (lrDist μ r (cesaroAvg θ n f) 0))
        atTop (nhds 0)).liminf_eq
  rw [hlim0, nonpos_iff_eq_zero] at hfatou
  filter_upwards [(lintegral_eq_zero_iff' (AEMeasurable.liminf hmeas)).mp hfatou] with x hx
  change Filter.liminf (fun n ↦ φ n x) atTop = 0 at hx
  have hfreq_le : ∀ ε > 0, ∃ᶠ n in atTop, ‖cesaroAvg θ n f x‖ ≤ ε := fun ε hε ↦ by
    have hfreq : ∃ᶠ n in atTop, φ n x < ENNReal.ofReal (ε ^ r) :=
      frequently_lt_of_liminf_lt
        (h := by rw [hx]; exact ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hε r))
    refine hfreq.mono fun n hn ↦ ?_
    have hn' := (ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos hε r)).mp hn
    exact ((Real.rpow_lt_rpow_iff (norm_nonneg _) hε.le hr0).mp hn').le
  have hcob_x : IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ ‖cesaroAvg θ n f x‖) :=
    Filter.IsCoboundedUnder.of_frequently_le (a := (1 : ℝ)) (hfreq_le 1 zero_lt_one)
  refine ⟨le_antisymm ?_ ?_, hcob_x⟩
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    exact Filter.liminf_le_of_frequently_le (hfreq_le ε hε)
      ⟨0, eventually_atTop.mpr ⟨0, fun _ _ ↦ norm_nonneg _⟩⟩
  · exact Filter.le_liminf_of_le hcob_x
      (eventually_atTop.mpr ⟨0, fun _ _ ↦ norm_nonneg _⟩)

/-- For any $\rho > 1$ and $f \in (I - T)L^r(\mu)$, the subsequence $M_{\lfloor \rho^j \rfloor}(T)f$
converges to $0$ $\mu$-a.e. -/
theorem ae_tendsto_cesaroAvg_geom_zero {μ : Measure X} {θ : X → X}
    (hθ : MeasurePreserving θ μ μ) {r : ℝ} (hr0 : 0 < r)
    {ρ : ℝ} (hρ : 1 < ρ) {f : X → E} (hcob : f ∈ coboundarySet θ μ r) :
    ∀ᵐ x ∂μ, Tendsto (fun j ↦ cesaroAvg θ (Nat.floor (ρ ^ j)) f x) atTop (nhds 0) := by
  rcases hcob with ⟨g, hg, hf_eq⟩
  let n : ℕ → ℕ := fun j ↦ Nat.floor (ρ ^ j)
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ
  have hn_tend : Tendsto n atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt hρ)
  rcases eventually_atTop.mp (hn_tend (eventually_ge_atTop 1)) with ⟨J₀, hJ₀⟩
  let ψ : ℕ → X → ℝ≥0∞ := fun j x ↦
    if j < J₀ then 0 else ENNReal.ofReal (‖(n j : ℝ)⁻¹ • (koopman θ)^[n j] g x‖ ^ r)
  have hmeas : ∀ j, AEMeasurable (ψ j) μ := fun j ↦ by
    by_cases hj : j < J₀
    · simp [ψ, hj]
    · simp only [ψ, hj, ↓reduceIte]
      exact ((Real.continuous_rpow_const hr0.le).comp_aestronglyMeasurable
        ((memLr_koopman_iterate hθ hg (n j)).1.const_smul
          ((n j : ℝ)⁻¹)).norm).aemeasurable.ennreal_ofReal
  have hint_le : ∀ j, ∫⁻ x, ψ j x ∂μ ≤
      ENNReal.ofReal (2 ^ r * ∫ x, ‖g x‖ ^ r ∂μ) * ENNReal.ofReal ((ρ ^ (-r)) ^ j) := by
    intro j
    by_cases hj : j < J₀
    · simp [ψ, hj]
    · simp only [ψ, hj, ↓reduceIte]
      have hnj1 : 1 ≤ n j := hJ₀ j (Nat.not_lt.mp hj)
      have hnj_pos : (0 : ℝ) < n j := Nat.cast_pos.mpr hnj1
      rw [← ofReal_integral_eq_lintegral_ofReal
        (f := fun x ↦ ‖(n j : ℝ)⁻¹ • (koopman θ)^[n j] g x‖ ^ r)
        ((memLr_koopman_iterate hθ hg (n j)).smul ((n j : ℝ)⁻¹)).2
        (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpt : (fun x ↦ ‖(n j : ℝ)⁻¹ • (koopman θ)^[n j] g x‖ ^ r) =
          fun x ↦ (n j : ℝ)⁻¹ ^ r * ‖(koopman θ)^[n j] g x‖ ^ r := by
        ext x; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnj_pos.le),
          Real.mul_rpow (inv_nonneg.mpr hnj_pos.le) (norm_nonneg _)]
      rw [hpt, integral_const_mul, integral_norm_koopman_iterate_rpow hθ hr0.le hg (n j)]
      have hratio : (n j : ℝ)⁻¹ ^ r ≤ 2 ^ r * (ρ ^ (-r)) ^ j := by
        have hlt : ρ ^ j < (n j : ℝ) + 1 := Nat.lt_floor_add_one (ρ ^ j)
        have h2 : ((n j : ℝ) + 1) / (n j : ℝ) ≤ 2 := by
          rw [div_le_iff₀ hnj_pos]; have : (1 : ℝ) ≤ n j := Nat.one_le_cast.mpr hnj1; linarith
        have hinv : (n j : ℝ)⁻¹ ≤ 2 * (ρ ^ j)⁻¹ := by
          calc (n j : ℝ)⁻¹ = (((n j : ℝ) + 1) / (n j : ℝ)) * ((n j : ℝ) + 1)⁻¹ := by
                field_simp [hnj_pos.ne', (by linarith : (n j : ℝ) + 1 ≠ 0)]
            _ ≤ 2 * (ρ ^ j)⁻¹ := by gcongr
        calc (n j : ℝ)⁻¹ ^ r ≤ (2 * (ρ ^ j)⁻¹) ^ r :=
              Real.rpow_le_rpow (inv_nonneg.mpr hnj_pos.le) hinv hr0.le
          _ = 2 ^ r * ((ρ ^ j)⁻¹) ^ r :=
              Real.mul_rpow zero_le_two (inv_nonneg.mpr (pow_nonneg hρ_pos.le j))
          _ = 2 ^ r * (ρ ^ (-r)) ^ j := by
              congr 1
              rw [← Real.rpow_natCast ρ j, ← Real.rpow_neg hρ_pos.le,
                ← Real.rpow_mul hρ_pos.le, ← Real.rpow_natCast (ρ ^ (-r)) j,
                ← Real.rpow_mul hρ_pos.le (-r) (j : ℝ)]
              congr 1; ring
      have hint_nn : 0 ≤ ∫ x, ‖g x‖ ^ r ∂μ :=
        integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
      calc (n j : ℝ)⁻¹ ^ r * (∫ x, ‖g x‖ ^ r ∂μ)
          ≤ (2 ^ r * (ρ ^ (-r)) ^ j) * (∫ x, ‖g x‖ ^ r ∂μ) :=
            mul_le_mul_of_nonneg_right hratio hint_nn
        _ = 2 ^ r * (∫ x, ‖g x‖ ^ r ∂μ) * (ρ ^ (-r)) ^ j := by ring
  let S : ℕ → X → ℝ≥0∞ := fun N x ↦ ∑ j ∈ Finset.range N, ψ j x
  have hS_meas : ∀ N, AEMeasurable (S N) μ := fun N ↦ by
    have h1 := Finset.aemeasurable_sum (Finset.range N) fun j _ ↦ hmeas j
    convert h1 using 1; ext x; simp [S]
  have hS_bound : ∀ N, ∫⁻ x, S N x ∂μ ≤
      ENNReal.ofReal (2 ^ r * ∫ x, ‖g x‖ ^ r ∂μ) * ∑' j, ENNReal.ofReal ((ρ ^ (-r)) ^ j) := by
    intro N
    have hsum : ∫⁻ x, S N x ∂μ = ∑ j ∈ Finset.range N, ∫⁻ x, ψ j x ∂μ := by
      induction N with
      | zero => simp [S]
      | succ N ih => simp only [S, Finset.sum_range_succ]; rw [lintegral_add_left' (hS_meas N), ih]
    calc ∫⁻ x, S N x ∂μ = ∑ j ∈ Finset.range N, ∫⁻ x, ψ j x ∂μ := hsum
      _ ≤ ∑ j ∈ Finset.range N,
            ENNReal.ofReal (2 ^ r * ∫ x, ‖g x‖ ^ r ∂μ) * ENNReal.ofReal ((ρ ^ (-r)) ^ j) :=
          Finset.sum_le_sum fun j _ ↦ hint_le j
      _ = ENNReal.ofReal (2 ^ r * ∫ x, ‖g x‖ ^ r ∂μ) *
            ∑ j ∈ Finset.range N, ENNReal.ofReal ((ρ ^ (-r)) ^ j) := by rw [← Finset.mul_sum]
      _ ≤ ENNReal.ofReal (2 ^ r * ∫ x, ‖g x‖ ^ r ∂μ) * ∑' j, ENNReal.ofReal ((ρ ^ (-r)) ^ j) :=
          mul_le_mul_right (sum_le_tsum _) _
  have hsup_lt : (∫⁻ x, Filter.liminf (fun N ↦ S N x) atTop ∂μ) < ⊤ := by
    have hsumm : Summable (fun j : ℕ ↦ (ρ ^ (-r)) ^ j) :=
      summable_geometric_of_lt_one (Real.rpow_nonneg hρ_pos.le _)
        (Real.rpow_lt_one_of_one_lt_of_neg hρ (neg_lt_zero.mpr hr0))
    have hfin : ENNReal.ofReal (2 ^ r * ∫ x, ‖g x‖ ^ r ∂μ) *
        ∑' j, ENNReal.ofReal ((ρ ^ (-r)) ^ j) < ⊤ := by
      refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun j ↦ pow_nonneg (Real.rpow_nonneg hρ_pos.le _) j) hsumm]
      exact ENNReal.ofReal_lt_top
    refine lt_of_le_of_lt ((MeasureTheory.lintegral_liminf_le' (u := atTop) hS_meas).trans
      (Filter.liminf_le_of_frequently_le
        ((eventually_atTop.mpr ⟨0, fun N _ ↦ hS_bound N⟩).frequently)
        ⟨0, eventually_atTop.mpr ⟨0, fun _ _ ↦ (zero_le : (0 : ℝ≥0∞) ≤ _)⟩⟩)) hfin
  have hae_fin : ∀ᵐ x ∂μ, Filter.liminf (fun N ↦ S N x) atTop < ⊤ :=
    ae_lt_top' (AEMeasurable.liminf hS_meas) hsup_lt.ne
  have hall : ∀ᵐ x ∂μ, ∀ k : ℕ,
      (koopman θ)^[k] f x = (koopman θ)^[k] g x - (koopman θ)^[k + 1] g x :=
    ae_all_iff.mpr (koopman_coboundary_iterate hθ hf_eq)
  filter_upwards [hae_fin, hall] with x htx hx
  have hmono : Monotone (fun N ↦ S N x) := fun a b hab ↦
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) fun _ _ _ ↦ zero_le
  have hlim_eq : Filter.liminf (fun N ↦ S N x) atTop = ∑' j, ψ j x := by
    rw [(tendsto_atTop_iSup hmono).liminf_eq, ENNReal.tsum_eq_iSup_nat]
  rw [hlim_eq] at htx
  have hterm0 : Tendsto (fun j ↦ ψ j x) atTop (nhds 0) :=
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top htx.ne
  have htail : Tendsto (fun j ↦ (n j : ℝ)⁻¹ • (koopman θ)^[n j] g x) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hpow : Tendsto (fun j ↦ ‖(n j : ℝ)⁻¹ • (koopman θ)^[n j] g x‖ ^ r) atTop (nhds 0) := by
      have h1 := ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hterm0)
      have h1' : Tendsto (fun j ↦ (ψ j x).toReal) atTop (nhds 0) := by
        simpa [Function.comp_def] using h1
      refine h1'.congr' ?_
      filter_upwards [eventually_ge_atTop J₀] with j hj
      simp [ψ, Nat.not_lt.mpr hj, ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)]
    have h2 := hpow.rpow_const (Or.inr (inv_nonneg.mpr hr0.le))
    rw [Real.zero_rpow (inv_ne_zero hr0.ne')] at h2
    refine h2.congr fun j ↦ ?_
    rw [← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hr0.ne', Real.rpow_one]
  have hhead : Tendsto (fun j ↦ (n j : ℝ)⁻¹ • g x) atTop (nhds 0) := by
    have h1 := (tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hn_tend)).smul_const (g x)
    rwa [zero_smul] at h1
  have hdiff : Tendsto (fun j ↦ (n j : ℝ)⁻¹ • g x - (n j : ℝ)⁻¹ • (koopman θ)^[n j] g x)
      atTop (nhds 0) := by simpa using hhead.sub htail
  refine hdiff.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with j _
  simp only [cesaroAvg_apply, ← smul_sub]
  congr 1
  have htel : ∀ k, (koopman θ)^[k] f x = (koopman θ)^[k] g x - (koopman θ)^[k + 1] g x := hx
  simp_rw [htel]
  rw [Finset.sum_range_sub' (fun k ↦ (koopman θ)^[k] g x) (n j), Function.iterate_zero_apply]

end BasicMeanErgodic

end Papers.arxiv_2401_00567
