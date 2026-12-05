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

public import Papers.arxiv_2401_00567.LrErgodic
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-!
# Analytical Helpers for Sato's Coboundary Theorem (`arXiv:2401.00567`)

Provides the $L^2$ convex-combination convergence lemma, $\liminf$ translation, Birkhoff-sum
$L^r$-membership, shift-invariance, and Markov-type tail bounds used in the proof of Sato's
coboundary characterization (`Theorem \ref{sato}` in Section 2 of `arXiv:2401.00567`).

## Main declarations
- `liminf_const_add_ennreal`: adds a constant outside an `ℝ≥0∞`-valued `Filter.liminf`.
- `birkhoffSum_memLr`: Birkhoff partial sums of $f \in L^r(\mu)$ lie in $L^r(\mu)$.
- `integrable_sum_range`, `integral_sum_range`, `lintegral_sum_range`: finite-sum integrability
  and linearity helpers.
- `cauchySeq_of_midpoint_le` and `exists_convex_comb_tendsto_ae`: Mazur/Hilbert-projection
  extraction of an a.e.-convergent sequence of tail convex combinations on a probability space.
- `sato_shift_eq` and `sato_markov_comb`: shift-invariance and Markov level-set bounds for the
  limiting empirical CDF in Sato's construction.

## Source correspondence
Supporting analytic machinery for `Theorem \ref{sato}` (citing Sato's coboundary characterization)
in Section 2 of `main.tex`.

## Formalization Notes
None.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2401_00567

section SatoHelpers

/-- Adding a constant $c \in [0, \infty]$ commutes with `Filter.liminf` along `atTop`. -/
theorem liminf_const_add_ennreal (c : ℝ≥0∞) (u : ℕ → ℝ≥0∞) :
    c + Filter.liminf u atTop = Filter.liminf (fun N ↦ c + u N) atTop := by
  refine le_antisymm ?_ ?_
  · rcases eq_or_ne c ⊤ with rfl | hc
    · simp
    · rcases eq_or_ne (Filter.liminf u atTop) 0 with h0 | h0
      · rw [h0, add_zero]
        exact le_liminf_of_le (h := eventually_atTop.mpr ⟨0, fun _ _ ↦ self_le_add_right _ _⟩)
      · refine ENNReal.le_of_forall_pos_le_add fun ε hε htop ↦ ?_
        have hlt_u : Filter.liminf u atTop ≠ ⊤ := fun h ↦ lt_irrefl ⊤ (lt_of_le_of_lt
          (by simpa [h] using (Filter.liminf_le_liminf (u := fun N ↦ c + u N) (v := u)
            (h := eventually_atTop.mpr ⟨0, fun N _ ↦ le_add_self⟩))) htop)
        have hev : ∀ᶠ N in atTop, Filter.liminf u atTop - ε < u N :=
          Filter.eventually_lt_of_lt_liminf
            (ENNReal.sub_lt_self hlt_u (by positivity) (ENNReal.coe_ne_zero.mpr hε.ne'))
        have hev2 : ∀ᶠ N in atTop, c + Filter.liminf u atTop ≤ (c + u N) + ε :=
          hev.mono fun N hN ↦ (add_le_add_right (tsub_le_iff_right.mp hN.le) c).trans_eq
            (add_assoc c (u N) ε).symm
        have hlim_eps : Filter.liminf (fun N ↦ (c + u N) + ε) atTop ≤
            Filter.liminf (fun N ↦ c + u N) atTop + ε :=
          ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦
            Filter.liminf_le_of_frequently_le ((frequently_lt_of_liminf_lt (h :=
              ENNReal.lt_add_right htop.ne (ENNReal.coe_ne_zero.mpr hδ.ne'))).mono fun N hN ↦
              (add_le_add_left hN.le _).trans_eq (by ac_rfl))
        exact (le_liminf_of_le (h := hev2)).trans hlim_eps
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε htop ↦ ?_
    have hlt_u : Filter.liminf u atTop ≠ ⊤ := fun h ↦ by simp [h] at htop
    exact Filter.liminf_le_of_frequently_le ((frequently_lt_of_liminf_lt (h :=
      ENNReal.lt_add_right hlt_u (ENNReal.coe_ne_zero.mpr hε.ne'))).mono fun N hN ↦
      (add_le_add_right hN.le c).trans_eq (add_assoc c _ _).symm)

/-- Finite Birkhoff sums $\sum_{k=0}^n T^k f$ of $f \in L^r(\mu)$ ($0 < r \le 1$) belong to
$L^r(\mu)$. -/
theorem birkhoffSum_memLr {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {θ : X → X} (hθ : MeasurePreserving θ μ μ) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r ≤ 1) {f : X → E} (hf : MemLr μ r f) (n : ℕ) :
    MemLr μ r (fun x ↦ ∑ k ∈ Finset.range (n + 1), (koopman θ)^[k] f x) := by
  induction n with
  | zero => simpa using hf
  | succ m ih =>
    have hsplit : (fun x ↦ ∑ k ∈ Finset.range (m + 1 + 1), (koopman θ)^[k] f x) =
        (fun x ↦ ∑ k ∈ Finset.range (m + 1), (koopman θ)^[k] f x) + (koopman θ)^[m + 1] f := by
      ext x; exact Finset.sum_range_succ _ _
    rw [hsplit]
    exact ih.add hr0 hr1 (memLr_koopman_iterate hθ hf (m + 1))

/-- A finite sum over `Finset.range N` of integrable real-valued functions is integrable. -/
theorem integrable_sum_range {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {g : ℕ → X → ℝ} (hg : ∀ m, Integrable (g m) μ) (N : ℕ) :
    Integrable (fun x ↦ ∑ m ∈ Finset.range N, g m x) μ := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit : (fun x ↦ ∑ m ∈ Finset.range (N + 1), g m x) =
        (fun x ↦ ∑ m ∈ Finset.range N, g m x) + g N := by ext x; exact Finset.sum_range_succ _ _
    rw [hsplit]; exact ih.add (hg N)

/-- Linearity of the Bochner integral over `Finset.range N` for integrable real-valued functions. -/
theorem integral_sum_range {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {g : ℕ → X → ℝ} (hg : ∀ m, Integrable (g m) μ) (N : ℕ) :
    ∫ x, (∑ m ∈ Finset.range N, g m x) ∂μ = ∑ m ∈ Finset.range N, ∫ x, g m x ∂μ := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp_rw [Finset.sum_range_succ]
    rw [integral_add (integrable_sum_range hg N) (hg N), ih]

/-- Linearity of the Lebesgue integral over `Finset.range N` for measurable `ℝ≥0∞`-valued
functions. -/
theorem lintegral_sum_range {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {g : ℕ → X → ℝ≥0∞} (hg : ∀ m, Measurable (g m)) (N : ℕ) :
    ∫⁻ x, (∑ m ∈ Finset.range N, g m x) ∂μ = ∑ m ∈ Finset.range N, ∫⁻ x, g m x ∂μ := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp_rw [Finset.sum_range_succ]
    rw [lintegral_add_left (Finset.measurable_sum _ fun m _ ↦ hg m), ih]

/-- A sequence in a real inner product space whose squared norms are Cauchy and which satisfies the
midpoint norm-minimizing inequality $\|v_a\| \le \frac{1}{2}\|v_a + v_b\|$ for $a \le b$ is
Cauchy. -/
theorem cauchySeq_of_midpoint_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v : ℕ → H) (hsq : CauchySeq fun m ↦ ‖v m‖ ^ 2)
    (hmid : ∀ a b : ℕ, a ≤ b → ‖v a‖ ≤ (1 / 2 : ℝ) * ‖v a + v b‖) :
    CauchySeq v := by
  rw [Metric.cauchySeq_iff] at hsq ⊢
  intro ε hε
  rcases hsq (ε ^ 2 / 2) (by positivity) with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun m hm n hn ↦ ?_⟩
  have hpar : ∀ a b : ℕ, a ≤ b → ‖v a - v b‖ ^ 2 ≤ 2 * (‖v b‖ ^ 2 - ‖v a‖ ^ 2) := fun a b hab ↦ by
    have h1 := hmid a b hab
    have hpl := parallelogram_law_with_norm (𝕜 := ℝ) (x := v a) (y := v b)
    have h1' : 4 * ‖v a‖ ^ 2 ≤ ‖v a + v b‖ ^ 2 := by
      nlinarith [norm_nonneg (v a), norm_nonneg (v a + v b)]
    linarith
  have hdiff_sq : ‖v m - v n‖ ^ 2 < ε ^ 2 := by
    rcases le_total m n with hmn | hnm
    · have hle := abs_lt.mp (Real.dist_eq (‖v n‖ ^ 2) (‖v m‖ ^ 2) ▸ hN₀ n hn m hm)
      linarith [hpar m n hmn]
    · rw [norm_sub_rev]
      have hle := abs_lt.mp (Real.dist_eq (‖v m‖ ^ 2) (‖v n‖ ^ 2) ▸ hN₀ m hm n hn)
      linarith [hpar n m hnm]
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (v m - v n)]

/-- From any measurable sequence $f_N : Y \to [0, 1]$ on a probability space $(Y, \nu)$, one can
extract forward convex combinations $\sum_{N \ge m} c_{m,N} f_N$ converging $\nu$-a.e. to a
measurable function $\varphi : Y \to [0, 1]$. -/
theorem exists_convex_comb_tendsto_ae {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] (f : ℕ → Y → ℝ)
    (hf_meas : ∀ N, Measurable (f N)) (hf0 : ∀ N y, 0 ≤ f N y) (hf1 : ∀ N y, f N y ≤ 1) :
    ∃ (M : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (φ : Y → ℝ),
      Measurable φ ∧ (∀ y, 0 ≤ φ y ∧ φ y ≤ 1) ∧
      (∀ m N, 0 ≤ c m N) ∧ (∀ m N, N < m → c m N = 0) ∧
      (∀ m, ∑ N ∈ Finset.range (M m), c m N = 1) ∧
      ∀ᵐ y ∂ν, Tendsto (fun m ↦ ∑ N ∈ Finset.range (M m), c m N * f N y) atTop (nhds (φ y)) := by
  classical
  have hmem : ∀ N, MemLp (f N) 2 ν := fun N ↦
    MemLp.of_bound (hf_meas N).aestronglyMeasurable 1 (ae_of_all _ fun y ↦ by
      rw [Real.norm_of_nonneg (hf0 N y)]; exact hf1 N y)
  let u : ℕ → Lp ℝ 2 ν := fun N ↦ (hmem N).toLp (f N)
  have hu_norm : ∀ N, ‖u N‖ ≤ 1 := fun N ↦ by
    rw [Lp.norm_def]
    have h1 : eLpNorm (u N) 2 ν ≤ 1 :=
      (eLpNorm_congr_ae (hmem N).coeFn_toLp).le.trans
        ((eLpNorm_le_of_ae_bound (hf_meas N).aestronglyMeasurable (C := 1) (ae_of_all _ fun y ↦ by
          rw [Real.norm_of_nonneg (hf0 N y)]; exact hf1 N y)).trans_eq (by simp))
    exact (ENNReal.toReal_mono (by simp) h1).trans_eq ENNReal.toReal_one
  let K : ℕ → Set (Lp ℝ 2 ν) := fun m ↦ closure (convexHull ℝ (Set.range fun k ↦ u (m + k)))
  have hum : ∀ m, u m ∈ K m := fun m ↦
    subset_closure (subset_convexHull ℝ _ ⟨0, by simp⟩)
  have hK_bdd : ∀ m, BddBelow (Set.range fun w : K m ↦ ‖(w : Lp ℝ 2 ν)‖) := fun m ↦
    ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩
  have hex_v : ∀ m, ∃ v ∈ K m, ‖(0 : Lp ℝ 2 ν) - v‖ = ⨅ w : K m, ‖(0 : Lp ℝ 2 ν) - w‖ := fun m ↦
    exists_norm_eq_iInf_of_complete_convex ⟨u m, hum m⟩
      isClosed_closure.isComplete (convex_convexHull ℝ _).closure 0
  choose v hv_mem hv_min using hex_v
  have hK_anti : Antitone K := fun a b hab ↦
    closure_mono (convexHull_mono (by
      rintro _ ⟨k, rfl⟩; exact ⟨(b - a) + k, congr_arg u (by omega)⟩))
  have hv_norm_eq : ∀ m, ‖v m‖ = ⨅ w : K m, ‖(w : Lp ℝ 2 ν)‖ := fun m ↦ by
    have h := hv_min m; simpa only [zero_sub, norm_neg] using h
  have hv_mono : Monotone fun m ↦ ‖v m‖ := fun a b hab ↦ by
    dsimp only; rw [hv_norm_eq a]
    exact ciInf_le (hK_bdd a) ⟨v b, hK_anti hab (hv_mem b)⟩
  have hv_le1 : ∀ m, ‖v m‖ ≤ 1 := fun m ↦ by
    rw [hv_norm_eq m]
    exact (ciInf_le (hK_bdd m) ⟨u m, hum m⟩).trans (hu_norm m)
  have hv_sq_tend : Tendsto (fun m ↦ ‖v m‖ ^ 2) atTop (nhds (⨆ m, ‖v m‖ ^ 2)) :=
    tendsto_atTop_ciSup (fun a b hab ↦ by gcongr; exact hv_mono hab)
      ⟨1, by rintro _ ⟨m, rfl⟩
             have hm0 := norm_nonneg (v m); have hm1 := hv_le1 m
             calc ‖v m‖ ^ 2 ≤ (1 : ℝ) ^ 2 := by gcongr
               _ = 1 := one_pow 2⟩
  have hv_cauchy : CauchySeq v := by
    refine cauchySeq_of_midpoint_le v hv_sq_tend.cauchySeq fun a b hab ↦ ?_
    have hmid : (1 / 2 : ℝ) • (v a + v b) ∈ K a := by
      have hc := (convex_convexHull ℝ (Set.range fun k ↦ u (a + k))).closure
        (hv_mem a) (hK_anti hab (hv_mem b)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      rwa [← smul_add] at hc
    rw [hv_norm_eq a]
    calc ⨅ w : K a, ‖(w : Lp ℝ 2 ν)‖ ≤ ‖(1 / 2 : ℝ) • (v a + v b)‖ :=
          ciInf_le (hK_bdd a) ⟨_, hmid⟩
      _ = (1 / 2 : ℝ) * ‖v a + v b‖ := by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  rcases cauchySeq_tendsto_of_complete hv_cauchy with ⟨v_lim, hv_lim⟩
  have hex_j : ∀ j : ℕ, ∃ (M₀ : ℕ) (c₀ : ℕ → ℝ),
      (∀ N, 0 ≤ c₀ N) ∧ (∀ N, N < j → c₀ N = 0) ∧ (∑ N ∈ Finset.range M₀, c₀ N = 1) ∧
      ∃ (hmem_w : MemLp (fun y ↦ ∑ N ∈ Finset.range M₀, c₀ N * f N y) 2 ν),
        ‖hmem_w.toLp (fun y ↦ ∑ N ∈ Finset.range M₀, c₀ N * f N y) - v_lim‖ ≤ 2⁻¹ ^ j := by
    intro j
    rcases Metric.tendsto_atTop.mp hv_lim (2⁻¹ ^ (j + 1)) (by positivity) with ⟨N₀, hN₀⟩
    set m := max N₀ j
    rcases Metric.mem_closure_iff.mp (hv_mem m) (2⁻¹ ^ (j + 1)) (by positivity) with
      ⟨w, hw_mem, hw_dist⟩
    rcases mem_convexHull_iff_exists_fintype.mp hw_mem with ⟨ι, _, α, z, hα0, hα1, hz_mem, hz_sum⟩
    choose k hk using hz_mem
    let M₀ : ℕ := (Finset.univ.sup fun i : ι ↦ m + k i) + 1
    let c₀ : ℕ → ℝ := fun N ↦ ∑ i ∈ Finset.univ.filter (fun i : ι ↦ m + k i = N), α i
    have hmaps : ∀ i ∈ (Finset.univ : Finset ι), m + k i ∈ Finset.range M₀ := fun i _ ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := fun i : ι ↦ m + k i)
        (Finset.mem_univ i)))
    have hc₀_nn : ∀ N, 0 ≤ c₀ N := fun N ↦ Finset.sum_nonneg fun i _ ↦ hα0 i
    have hc₀_lt : ∀ N, N < j → c₀ N = 0 := fun N hNj ↦
      Finset.sum_eq_zero fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega
    have hc₀_sum : ∑ N ∈ Finset.range M₀, c₀ N = 1 :=
      (Finset.sum_fiberwise_of_maps_to hmaps α).trans hα1
    have hmem_w : MemLp (fun y ↦ ∑ N ∈ Finset.range M₀, c₀ N * f N y) 2 ν :=
      MemLp.of_bound ((Finset.measurable_sum _ fun N _ ↦
        measurable_const.mul (hf_meas N)).aestronglyMeasurable) 1 (ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg (Finset.sum_nonneg fun N _ ↦ mul_nonneg (hc₀_nn N) (hf0 N y))]
        calc ∑ N ∈ Finset.range M₀, c₀ N * f N y ≤ ∑ N ∈ Finset.range M₀, c₀ N * 1 :=
              Finset.sum_le_sum fun N _ ↦ mul_le_mul_of_nonneg_left (hf1 N y) (hc₀_nn N)
          _ = 1 := by simp [hc₀_sum])
    have htoLp_eq : hmem_w.toLp (fun y ↦ ∑ N ∈ Finset.range M₀, c₀ N * f N y) = w := by
      rw [← hz_sum]
      have h1 : ∑ i : ι, α i • z i =
          ∑ i : ι, ((hmem (m + k i)).const_smul (α i)).toLp (α i • f (m + k i)) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [MemLp.toLp_const_smul, ← hk i]
      have h2 : ∑ N ∈ Finset.range M₀, c₀ N • u N =
          ∑ i : ι, ((hmem (m + k i)).const_smul (α i)).toLp (α i • f (m + k i)) := by
        simp only [c₀, Finset.sum_smul]
        have hcongr : ∑ N ∈ Finset.range M₀,
            ∑ i ∈ Finset.univ.filter (fun i : ι ↦ m + k i = N), α i • u N =
            ∑ N ∈ Finset.range M₀,
            ∑ i ∈ Finset.univ.filter (fun i : ι ↦ m + k i = N), α i • u (m + k i) :=
          Finset.sum_congr rfl fun N _ ↦ Finset.sum_congr rfl fun i hi ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; rw [hi]
        rw [hcongr, Finset.sum_fiberwise_of_maps_to hmaps (fun i : ι ↦ α i • u (m + k i))]
        exact Finset.sum_congr rfl fun i _ ↦ (MemLp.toLp_const_smul (α i) (hmem (m + k i))).symm
      rw [h1, ← h2]
      ext1
      refine (hmem_w.coeFn_toLp).trans ?_
      have hsum_ae : ∀ S : Finset ℕ, (fun y ↦ ∑ N ∈ S, c₀ N * f N y) =ᵐ[ν]
          ((∑ N ∈ S, c₀ N • u N : Lp ℝ 2 ν) : Y → ℝ) := fun S ↦ by
        induction S using Finset.induction_on with
        | empty =>
          filter_upwards [Lp.coeFn_zero ℝ 2 ν] with y hy
          simp only [Finset.sum_empty, hy, Pi.zero_apply]
        | @insert a S ha ih =>
          simp only [Finset.sum_insert ha]
          filter_upwards [ih, Lp.coeFn_add (c₀ a • u a) (∑ N ∈ S, c₀ N • u N),
            Lp.coeFn_smul (c₀ a) (u a), (hmem a).coeFn_toLp] with y hy1 hy2 hy3 hy4
          dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hy2 hy3 ⊢
          rw [hy2, hy3, hy4, hy1, mul_comm]
      exact hsum_ae (Finset.range M₀)
    refine ⟨M₀, c₀, hc₀_nn, hc₀_lt, hc₀_sum, hmem_w, ?_⟩
    rw [htoLp_eq, ← dist_eq_norm]
    have hd1 : dist w (v m) < 2⁻¹ ^ (j + 1) := by rwa [dist_comm]
    have hd2 : dist (v m) v_lim < 2⁻¹ ^ (j + 1) := hN₀ m (le_max_left N₀ j)
    have h2 : (2⁻¹ : ℝ) ^ (j + 1) + 2⁻¹ ^ (j + 1) = 2⁻¹ ^ j := by ring
    linarith [dist_triangle w (v m) v_lim]
  choose M c hc_nn hc_lt hc_sum hmem_w hnorm_w using hex_j
  let v_rep : Y → ℝ := (Lp.aestronglyMeasurable v_lim).mk v_lim
  let φ : Y → ℝ := fun y ↦ max 0 (min 1 (v_rep y))
  have hφ_meas : Measurable φ :=
    measurable_const.max (measurable_const.min (Lp.aestronglyMeasurable v_lim).measurable_mk)
  let err : ℕ → Y → ℝ≥0∞ := fun j y ↦
    ENNReal.ofReal ((∑ N ∈ Finset.range (M j), c j N * f N y - v_rep y) ^ 2)
  have herr_meas : ∀ j, Measurable (err j) := fun j ↦
    (((Finset.measurable_sum _ fun N _ ↦ measurable_const.mul (hf_meas N)).sub
      (Lp.aestronglyMeasurable v_lim).measurable_mk).pow_const 2).ennreal_ofReal
  have herr_int : ∀ j, ∫⁻ y, err j y ∂ν ≤ ENNReal.ofReal (4⁻¹ ^ j) := by
    intro j
    let d_lp : Lp ℝ 2 ν :=
      (hmem_w j).toLp (fun y ↦ ∑ N ∈ Finset.range (M j), c j N * f N y) - v_lim
    have hae_eq : (fun y ↦ ∑ N ∈ Finset.range (M j), c j N * f N y - v_rep y) =ᵐ[ν]
        (d_lp : Y → ℝ) := by
      filter_upwards [(hmem_w j).coeFn_toLp,
        Lp.coeFn_sub ((hmem_w j).toLp (fun y ↦ ∑ N ∈ Finset.range (M j), c j N * f N y)) v_lim,
        (Lp.aestronglyMeasurable v_lim).ae_eq_mk] with y hy1 hy2 hy3
      rw [hy2, Pi.sub_apply, hy1, hy3]
    have hnorm2 : ∫⁻ y, err j y ∂ν = ENNReal.ofReal (‖d_lp‖ ^ 2) := by
      have hae2 : (fun y ↦ (∑ N ∈ Finset.range (M j), c j N * f N y - v_rep y) ^ 2) =ᵐ[ν]
          fun y ↦ Inner.inner ℝ (d_lp y) (d_lp y) := by
        filter_upwards [hae_eq] with y hy
        rw [hy, RCLike.inner_apply, conj_trivial, sq]
      have hint_sq : Integrable (fun y ↦ ‖d_lp y‖ ^ 2) ν := by
        simpa using (Lp.memLp d_lp).integrable_norm_rpow (by norm_num) (by norm_num)
      have hint_d : Integrable (fun y ↦ Inner.inner ℝ (d_lp y) (d_lp y)) ν := by
        simpa [RCLike.inner_apply, conj_trivial, sq] using hint_sq
      have h1 : (fun y ↦ err j y) =ᵐ[ν] fun y ↦ ENNReal.ofReal (Inner.inner ℝ (d_lp y) (d_lp y)) :=
        hae2.mono fun y hy ↦ by simp only [err, hy]
      rw [lintegral_congr_ae h1, ← ofReal_integral_eq_lintegral_ofReal hint_d
        (ae_of_all _ fun y ↦ real_inner_self_nonneg), ← MeasureTheory.L2.inner_def,
        real_inner_self_eq_norm_sq]
    rw [hnorm2]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ‖d_lp‖ ^ 2 ≤ (2⁻¹ ^ j) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hnorm_w j) 2
      _ = 4⁻¹ ^ j := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have htsum_lt : (∫⁻ y, ∑' j, err j y ∂ν) < ⊤ := by
    rw [lintegral_tsum fun j ↦ (herr_meas j).aemeasurable]
    refine lt_of_le_of_lt (tsum_le_tsum herr_int) ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
    exact ENNReal.ofReal_lt_top
  refine ⟨M, c, φ, hφ_meas, fun y ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩,
    hc_nn, hc_lt, hc_sum, ?_⟩
  filter_upwards [ae_lt_top' (AEMeasurable.tsum fun j ↦ (herr_meas j).aemeasurable) htsum_lt.ne]
    with y hy
  have herr0 : Tendsto (fun j ↦ err j y) atTop (nhds 0) :=
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top hy.ne
  have hsq0 : Tendsto (fun j ↦ (∑ N ∈ Finset.range (M j), c j N * f N y - v_rep y) ^ 2)
      atTop (nhds 0) := by
    have h1 : Tendsto (fun j ↦ (err j y).toReal) atTop (nhds 0) :=
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp herr0
    exact h1.congr fun j ↦ ENNReal.toReal_ofReal (sq_nonneg _)
  have hv_lim_y : Tendsto (fun j ↦ ∑ N ∈ Finset.range (M j), c j N * f N y)
      atTop (nhds (v_rep y)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa [Real.sqrt_sq_eq_abs] using hsq0.sqrt
  have hv_bounds : 0 ≤ v_rep y ∧ v_rep y ≤ 1 := by
    refine ⟨ge_of_tendsto' hv_lim_y fun j ↦ Finset.sum_nonneg fun N _ ↦
      mul_nonneg (hc_nn j N) (hf0 N y), le_of_tendsto' hv_lim_y fun j ↦ ?_⟩
    calc ∑ N ∈ Finset.range (M j), c j N * f N y ≤ ∑ N ∈ Finset.range (M j), c j N * 1 :=
          Finset.sum_le_sum fun N _ ↦ mul_le_mul_of_nonneg_left (hf1 N y) (hc_nn j N)
      _ = 1 := by simp [hc_sum j]
  have hφ_eq : φ y = v_rep y := by simp only [φ, min_eq_right hv_bounds.2, max_eq_right hv_bounds.1]
  rwa [hφ_eq]

/-- Shift invariance $\Phi(x, t) = \Phi(\theta x, t - f(x))$ for the left-continuous quantile-type
limit of empirical Birkhoff-sum CDFs along any point $x$ where $x$ and $\theta x$ both converge
at all rational levels. -/
theorem sato_shift_eq {X : Type*} (θ : X → X) (f : X → ℝ) (S : ℕ → X → ℝ)
    (hS_cocycle : ∀ n x, S (n + 1) x = f x + S n (θ x)) (F : ℕ → X → ℝ → ℝ)
    (hF_def : ∀ N x t,
      F N x t = (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, if S n x < t then (1 : ℝ) else 0)
    (M_c : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (hc_nn : ∀ m N, 0 ≤ c m N)
    (hc_lt : ∀ m N, N < m → c m N = 0) (hc_sum : ∀ m, ∑ N ∈ Finset.range (M_c m), c m N = 1)
    (Φ_rat : ℚ → X → ℝ) (hΦ_rat_bounds : ∀ q x, 0 ≤ Φ_rat q x ∧ Φ_rat q x ≤ 1) {x : X}
    (hx : ∀ q : ℚ, Tendsto (fun m ↦ ∑ N ∈ Finset.range (M_c m), c m N * F N x q)
      atTop (nhds (Φ_rat q x)))
    (hθx : ∀ q : ℚ, Tendsto (fun m ↦ ∑ N ∈ Finset.range (M_c m), c m N * F N (θ x) q)
      atTop (nhds (Φ_rat q (θ x))))
    (t : ℝ) :
    sSup ((fun q : ℚ ↦ Φ_rat q x) '' {q : ℚ | (q : ℝ) < t}) =
      sSup ((fun q : ℚ ↦ Φ_rat q (θ x)) '' {q : ℚ | (q : ℝ) < t - f x}) := by
  have hΦ_bdd : ∀ y s, BddAbove ((fun q : ℚ ↦ Φ_rat q y) '' {q : ℚ | (q : ℝ) < s}) :=
    fun y _ ↦ ⟨1, by rintro _ ⟨q, _, rfl⟩; exact (hΦ_rat_bounds q y).2⟩
  have hΦ_ne : ∀ y s, ((fun q : ℚ ↦ Φ_rat q y) '' {q : ℚ | (q : ℝ) < s}).Nonempty :=
    fun _ s ↦ Set.Nonempty.image _ (exists_rat_lt s)
  let err_m : ℕ → ℝ := fun m ↦ if m = 0 then 1 else (m : ℝ)⁻¹
  have herr_m_tend : Tendsto err_m atTop (nhds 0) :=
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr'
      ((eventually_ge_atTop 1).mono fun m hm ↦ by
        have : m ≠ 0 := by omega
        dsimp [err_m]; simp [this])
  have hshift_le : ∀ (a b : X) (q₁ q₂ : ℚ),
      Tendsto (fun m ↦ ∑ N ∈ Finset.range (M_c m), c m N * F N a q₁) atTop (nhds (Φ_rat q₁ a)) →
      Tendsto (fun m ↦ ∑ N ∈ Finset.range (M_c m), c m N * F N b q₂) atTop (nhds (Φ_rat q₂ b)) →
      (∀ K' : ℕ, ∑ n ∈ Finset.range (K' + 1), (if S n a < q₁ then (1 : ℝ) else 0) ≤
        (∑ n ∈ Finset.range (K' + 1), if S n b < q₂ then (1 : ℝ) else 0) + 1) →
      Φ_rat q₁ a ≤ Φ_rat q₂ b := by
    intro a b q₁ q₂ ha hb hsum_bd
    refine le_of_tendsto_of_tendsto' ha (by simpa using hb.add herr_m_tend) fun m ↦ ?_
    have hterm : ∀ N, m ≤ N → F N a q₁ ≤ F N b q₂ + err_m m := by
      intro N hNm
      rcases eq_or_ne N 0 with rfl | hN0
      · simp only [hF_def, Nat.cast_zero, inv_zero, zero_mul]
        have : 0 ≤ err_m m := by dsimp only [err_m]; split_ifs <;> positivity
        linarith
      · obtain ⟨K', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN0
        have hinv_le : ((K' + 1 : ℕ) : ℝ)⁻¹ ≤ err_m m := by
          rcases eq_or_ne m 0 with rfl | hm0
          · simp only [err_m, ↓reduceIte]
            exact inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ K' + 1))
          · simp only [err_m, hm0, ↓reduceIte]
            rw [inv_le_inv₀ (by positivity) (Nat.cast_pos.mpr (Nat.one_le_iff_ne_zero.mpr hm0))]
            exact_mod_cast hNm
        calc F (K' + 1) a q₁
            ≤ ((K' + 1 : ℕ) : ℝ)⁻¹ * ((∑ n ∈ Finset.range (K' + 1),
                if S n b < q₂ then (1 : ℝ) else 0) + 1) := by
              rw [hF_def]
              exact mul_le_mul_of_nonneg_left (hsum_bd K') (by positivity)
          _ = F (K' + 1) b q₂ + ((K' + 1 : ℕ) : ℝ)⁻¹ := by simp only [hF_def]; ring
          _ ≤ F (K' + 1) b q₂ + err_m m := add_le_add_right hinv_le _
    calc ∑ N ∈ Finset.range (M_c m), c m N * F N a q₁
        ≤ ∑ N ∈ Finset.range (M_c m), c m N * (F N b q₂ + err_m m) :=
          Finset.sum_le_sum fun N _ ↦ by
            by_cases hNm : m ≤ N
            · exact mul_le_mul_of_nonneg_left (hterm N hNm) (hc_nn m N)
            · simp [hc_lt m N (Nat.not_le.mp hNm)]
      _ = ∑ N ∈ Finset.range (M_c m), c m N * F N b q₂ + err_m m := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hc_sum m, one_mul]
  refine le_antisymm ?_ ?_
  · refine csSup_le (hΦ_ne x t) ?_; rintro _ ⟨q₁, hq₁, rfl⟩; simp only [mem_ofPred_eq] at hq₁
    rcases exists_rat_btwn (by linarith : (q₁ : ℝ) - f x < t - f x) with ⟨q₂, hq12, hq2t⟩
    refine (hshift_le x (θ x) q₁ q₂ (hx q₁) (hθx q₂) fun K' ↦ ?_).trans
      (le_csSup (hΦ_bdd (θ x) (t - f x)) ⟨q₂, show (q₂ : ℝ) < t - f x from hq2t, rfl⟩)
    rw [Finset.sum_range_succ', add_comm,
      Finset.sum_range_succ (fun n ↦ if S n (θ x) < q₂ then (1 : ℝ) else 0) K']
    have h0 : (if S 0 x < q₁ then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
    have hlast : (0 : ℝ) ≤ if S K' (θ x) < q₂ then 1 else 0 := by split_ifs <;> norm_num
    have hrest : ∑ n ∈ Finset.range K', (if S (n + 1) x < q₁ then (1 : ℝ) else 0) ≤
        ∑ n ∈ Finset.range K', if S n (θ x) < q₂ then (1 : ℝ) else 0 :=
      Finset.sum_le_sum fun n _ ↦ by
        by_cases h1 : S (n + 1) x < q₁
        · have h2 : S n (θ x) < q₂ := by rw [hS_cocycle] at h1; linarith
          simp [h1, h2]
        · by_cases h2 : S n (θ x) < q₂ <;> simp [h1, h2]
    linarith
  · refine csSup_le (hΦ_ne (θ x) (t - f x)) ?_; rintro _ ⟨q₂, hq₂, rfl⟩
    simp only [mem_ofPred_eq] at hq₂
    rcases exists_rat_btwn (by linarith : (q₂ : ℝ) + f x < t) with ⟨q₁, hq21, hq1t⟩
    refine (hshift_le (θ x) x q₂ q₁ (hθx q₂) (hx q₁) fun K' ↦ ?_).trans
      (le_csSup (hΦ_bdd x t) ⟨q₁, show (q₁ : ℝ) < t from hq1t, rfl⟩)
    have h1 : ∑ n ∈ Finset.range (K' + 1), (if S n (θ x) < q₂ then (1 : ℝ) else 0) ≤
        ∑ n ∈ Finset.range (K' + 1), if S (n + 1) x < q₁ then (1 : ℝ) else 0 :=
      Finset.sum_le_sum fun n _ ↦ by
        by_cases h2 : S n (θ x) < q₂
        · have h3 : S (n + 1) x < q₁ := by rw [hS_cocycle]; linarith
          simp [h2, h3]
        · by_cases h3 : S (n + 1) x < q₁ <;> simp [h2, h3]
    have h2a : (∑ n ∈ Finset.range (K' + 1), (if S (n + 1) x < q₁ then (1 : ℝ) else 0)) +
        (if S 0 x < q₁ then (1 : ℝ) else 0) =
        ∑ k ∈ Finset.range (K' + 2), if S k x < q₁ then (1 : ℝ) else 0 :=
      (Finset.sum_range_succ' (fun k ↦ if S k x < q₁ then (1 : ℝ) else 0) (K' + 1)).symm
    have h2b : ∑ k ∈ Finset.range (K' + 2), (if S k x < q₁ then (1 : ℝ) else 0) =
        (∑ k ∈ Finset.range (K' + 1), if S k x < q₁ then (1 : ℝ) else 0) +
          (if S (K' + 1) x < q₁ then (1 : ℝ) else 0) :=
      Finset.sum_range_succ (fun k ↦ if S k x < q₁ then (1 : ℝ) else 0) (K' + 1)
    linarith [show (0 : ℝ) ≤ if S 0 x < q₁ then 1 else 0 by split_ifs <;> norm_num,
      show (if S (K' + 1) x < q₁ then (1 : ℝ) else 0) ≤ 1 by split_ifs <;> norm_num]

/-- Markov level-set bound $\mu(\{x \mid \frac{1}{2} \le \varphi_{\lim}(x)\}) \le 2B$ for an
a.e.-limit $\varphi_{\lim}$ of convex combinations of nonnegative measurable functions with
integrals bounded by $B$. -/
theorem sato_markov_comb {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {M_c : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (hc_nn : ∀ m N, 0 ≤ c m N)
    (hc_lt : ∀ m N, N < m → c m N = 0) (hc_sum : ∀ m, ∑ N ∈ Finset.range (M_c m), c m N = 1)
    {B : ℝ} (hB_nn : 0 ≤ B) (g_N : ℕ → X → ℝ) (φ_lim : X → ℝ)
    (hg_m : ∀ N, Measurable (g_N N)) (hg_nn : ∀ N x, 0 ≤ g_N N x)
    (hg_int : ∀ N ≥ 1, ∫⁻ x, ENNReal.ofReal (g_N N x) ∂μ ≤ ENNReal.ofReal B)
    (hg_ae : ∀ᵐ x ∂μ, Tendsto (fun m ↦ ∑ N ∈ Finset.range (M_c m), c m N * g_N N x)
      atTop (nhds (φ_lim x)))
    (hφ_m : Measurable φ_lim) :
    μ.real {x | 1 / 2 ≤ φ_lim x} ≤ 2 * B := by
  let W : ℕ → X → ℝ≥0∞ := fun m x ↦
    ENNReal.ofReal (∑ N ∈ Finset.range (M_c m), c m N * g_N N x)
  have hW_m : ∀ m, Measurable (W m) := fun m ↦
    (Finset.measurable_sum _ fun N _ ↦ measurable_const.mul (hg_m N)).ennreal_ofReal
  have hW_int : ∀ m ≥ 1, ∫⁻ x, W m x ∂μ ≤ ENNReal.ofReal B := fun m _ ↦ by
    have hmul : (fun x ↦ W m x) = fun x ↦
        ∑ N ∈ Finset.range (M_c m), ENNReal.ofReal (c m N) * ENNReal.ofReal (g_N N x) := by
      ext x; simp only [W]
      rw [ENNReal.ofReal_sum_of_nonneg fun N _ ↦ mul_nonneg (hc_nn m N) (hg_nn N x)]
      exact Finset.sum_congr rfl fun N _ ↦ ENNReal.ofReal_mul (hc_nn m N)
    have hmt : ∀ N, Measurable (fun x ↦ ENNReal.ofReal (c m N) * ENNReal.ofReal (g_N N x)) :=
      fun N ↦ (hg_m N).ennreal_ofReal.const_mul _
    change ∫⁻ x, (fun x ↦ W m x) x ∂μ ≤ _
    rw [hmul, lintegral_sum_range hmt _]
    calc ∑ N ∈ Finset.range (M_c m), ∫⁻ x, ENNReal.ofReal (c m N) * ENNReal.ofReal (g_N N x) ∂μ
        = ∑ N ∈ Finset.range (M_c m),
            ENNReal.ofReal (c m N) * ∫⁻ x, ENNReal.ofReal (g_N N x) ∂μ :=
          Finset.sum_congr rfl fun N _ ↦ lintegral_const_mul _ (hg_m N).ennreal_ofReal
      _ ≤ ∑ N ∈ Finset.range (M_c m), ENNReal.ofReal (c m N) * ENNReal.ofReal B := by
          refine Finset.sum_le_sum fun N _ ↦ ?_
          rcases eq_or_ne N 0 with rfl | hN0
          · simp [hc_lt m 0 (by omega)]
          · exact mul_le_mul_right (hg_int N (Nat.one_le_iff_ne_zero.mpr hN0)) _
      _ = ENNReal.ofReal B := by
          rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun N _ ↦ hc_nn m N,
            hc_sum m, ENNReal.ofReal_one, one_mul]
  have hφ_int : ∫⁻ x, ENNReal.ofReal (φ_lim x) ∂μ ≤ ENNReal.ofReal B := by
    rw [lintegral_congr_ae (hg_ae.mono fun x hx ↦ (ENNReal.tendsto_ofReal hx).liminf_eq.symm)]
    exact (MeasureTheory.lintegral_liminf_le (μ := μ) (f := W) (u := atTop) hW_m).trans
      (Filter.liminf_le_of_frequently_le ((eventually_atTop.mpr ⟨1, hW_int⟩).frequently)
        ⟨0, eventually_atTop.mpr ⟨0, fun _ _ ↦ (zero_le : (0 : ℝ≥0∞) ≤ _)⟩⟩)
  have hsub : {x | (1 / 2 : ℝ) ≤ φ_lim x} ⊆
      {x | ENNReal.ofReal (1 / 2) ≤ ENNReal.ofReal (φ_lim x)} := fun _ hx ↦
    ENNReal.ofReal_le_ofReal hx
  have hmark :=
    mul_meas_ge_le_lintegral₀ (μ := μ) hφ_m.ennreal_ofReal.aemeasurable (ENNReal.ofReal (1 / 2))
  have h1 : ENNReal.ofReal (1 / 2) * μ {x | 1 / 2 ≤ φ_lim x} ≤ ENNReal.ofReal B :=
    (mul_le_mul_right (measure_mono hsub) _).trans (hmark.trans hφ_int)
  have hmeas_le : μ {x | 1 / 2 ≤ φ_lim x} ≤ ENNReal.ofReal (2 * B) := by
    have h2 := mul_le_mul_right h1 (ENNReal.ofReal 2)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num)] at h2
    have h12 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
    rwa [h12, ENNReal.ofReal_one, one_mul] at h2
  rw [Measure.real, ← ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * B)]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le

end SatoHelpers

end Papers.arxiv_2401_00567
