module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Jawecki, "On the restriction to
   unitarity for rational approximations to the exponential function", arXiv:2410.06903v1,
   https://arxiv.org/abs/2410.06903v1. Original paper copyright (c) 2024 Tobias Jawecki, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_06903.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-!
# Existence and Strict Positivity of Chebyshev and Unitary Best Rational Approximants

Compactness existence of Chebyshev and unitary best rational approximants of degree at most `n`
to $z \mapsto \mathrm{e}^{\omega z}$ on $\mathrm{i}[-1, 1]$, exactness at $\omega = 0$, and strict
positivity of $E_{n,\omega}^c$ and $E_{n,\omega}^u$ for $\omega > 0$, formalized under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2410_06903.exists_isChebyshevApproximant`: existence of a Chebyshev best
  rational approximant in $\mathcal{R}_n$ for every $n \in \mathbb{N}$ and $\omega \in \mathbb{R}$.
* `Papers.arxiv_2410_06903.exists_isUnitaryBestApproximant`: existence of a unitary best
  rational approximant in $\mathcal{U}_n$ for every $n \in \mathbb{N}$ and $\omega \in \mathbb{R}$.
* `Papers.arxiv_2410_06903.chebyshevError_zero`, `Papers.arxiv_2410_06903.unitaryError_zero`,
  `Papers.arxiv_2410_06903.isChebyshevApproximant_zero_iff`,
  `Papers.arxiv_2410_06903.isUnitaryBestApproximant_zero_iff`: zero error and unique constant
  best approximant $r = 1$ at $\omega = 0$.
* `Papers.arxiv_2410_06903.chebyshevError_pos_of_pos`,
  `Papers.arxiv_2410_06903.unitaryError_pos_of_pos`: strict positivity
  $0 < E_{n,\omega}^c \le E_{n,\omega}^u$ for all $\omega > 0$.

## Source correspondence

`unitarityrestriction.tex`:
* Section 1 (`\label{eq:bestrat}`, lines 75–84): `exists_isChebyshevApproximant`,
  `exists_isUnitaryBestApproximant`.
* Section 2 (`\label{thm:errinequals}` $\omega = 0$ case and $\omega > 0$ positivity, lines 90–97):
  `chebyshevError_zero`, `unitaryError_zero`, `isChebyshevApproximant_zero_iff`,
  `isUnitaryBestApproximant_zero_iff`, `chebyshevError_pos_of_pos`, `unitaryError_pos_of_pos`.
-/

public section

open scoped Polynomial Topology

namespace Papers.arxiv_2410_06903

private noncomputable def vecToPoly (n : ℕ) (v : Fin (n + 1) → ℂ) : ℂ[X] :=
  ∑ i : Fin (n + 1), Polynomial.C (v i) * Polynomial.X ^ (i : ℕ)

private lemma natDegree_vecToPoly_le (n : ℕ) (v : Fin (n + 1) → ℂ) :
    (vecToPoly n v).natDegree ≤ n := by
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  exact ⟨Nat.zero_le n, fun i _ ↦
    (Polynomial.natDegree_C_mul_X_pow_le (v i) (i : ℕ)).trans (Nat.lt_succ_iff.mp i.isLt)⟩

private lemma coeff_vecToPoly (n : ℕ) (v : Fin (n + 1) → ℂ) (i : Fin (n + 1)) :
    (vecToPoly n v).coeff (i : ℕ) = v i := by
  rw [vecToPoly, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; rw [ite_eq_right]; exact fun h ↦ hji (Fin.ext h.symm)
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma exists_vec_eq_poly {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) :
    ∃ v : Fin (n + 1) → ℂ, vecToPoly n v = p := by
  refine ⟨fun i ↦ p.coeff (i : ℕ), ?_⟩
  ext k
  by_cases hk : k < n + 1
  · let i : Fin (n + 1) := ⟨k, hk⟩
    change (vecToPoly n fun i ↦ p.coeff ↑i).coeff (i : ℕ) = p.coeff k
    rw [coeff_vecToPoly]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((natDegree_vecToPoly_le n _).trans_lt (by omega)),
      Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt (by omega))]

private lemma vecToPoly_eq_zero_iff (n : ℕ) (v : Fin (n + 1) → ℂ) :
    vecToPoly n v = 0 ↔ v = 0 := by
  constructor
  · intro h; ext i
    have := congrArg (fun f : ℂ[X] ↦ f.coeff (i : ℕ)) h; simpa [coeff_vecToPoly] using this
  · rintro rfl; simp [vecToPoly]

private lemma vecToPoly_smul (n : ℕ) (c : ℂ) (v : Fin (n + 1) → ℂ) :
    vecToPoly n (c • v) = Polynomial.C c * vecToPoly n v := by
  ext m
  by_cases hm : m < n + 1
  · let i : Fin (n + 1) := ⟨m, hm⟩
    change (vecToPoly n (c • v)).coeff (i : ℕ) = (Polynomial.C c * vecToPoly n v).coeff (i : ℕ)
    rw [Polynomial.coeff_C_mul, coeff_vecToPoly, coeff_vecToPoly, Pi.smul_apply, smul_eq_mul]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((natDegree_vecToPoly_le n _).trans_lt (by omega)),
      Polynomial.coeff_C_mul,
      Polynomial.coeff_eq_zero_of_natDegree_lt ((natDegree_vecToPoly_le n _).trans_lt (by omega)),
      mul_zero]

private lemma continuous_eval_vecToPoly (n : ℕ) (z : ℂ) :
    Continuous (fun v : Fin (n + 1) → ℂ ↦ (vecToPoly n v).eval z) := by
  have heq : (fun v : Fin (n + 1) → ℂ ↦ (vecToPoly n v).eval z) =
      fun v ↦ ∑ i : Fin (n + 1), v i * z ^ (i : ℕ) := by
    ext v; simp [vecToPoly, Polynomial.eval_finsetSum]
  rw [heq]; fun_prop

private lemma accPt_Icc_self {a b x : ℝ} (hab : a < b) (hx : x ∈ Set.Icc a b) :
    AccPt x (Filter.principal (Set.Icc a b)) := by
  rw [accPt_iff_nhds]; intro U hU
  rcases Metric.mem_nhds_iff.mp hU with ⟨ε, hε, hball⟩
  set δ := min (ε / 2) ((b - a) / 2)
  have hδ : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hab))
  by_cases hle : x ≤ a + (b - a) / 2
  · refine ⟨x + δ, ⟨hball ?_, by linarith [hx.1, min_le_right (ε / 2) ((b - a) / 2)],
      by linarith [hx.1, min_le_right (ε / 2) ((b - a) / 2)]⟩, by linarith⟩
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  · refine ⟨x - δ, ⟨hball ?_, by linarith [hx.2, min_le_right (ε / 2) ((b - a) / 2)],
      by linarith [hx.2, min_le_right (ε / 2) ((b - a) / 2)]⟩, by linarith⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)

private lemma continuousOn_imag_sub' {r : RatFunc ℂ} (hp : IsPoleFreeOn r imagUnitIcc) (ω : ℝ) :
    ContinuousOn (fun x : ℝ ↦ ratEval r (Complex.I * (x : ℂ)) - expScaled ω (Complex.I * (x : ℂ)))
      (Set.Icc (-1 : ℝ) 1) := by
  have hexp : ContinuousOn (expScaled ω) imagUnitIcc := by
    have hfun : expScaled ω = fun z : ℂ ↦ Complex.exp ((ω : ℂ) * z) := funext (expScaled_apply ω)
    rw [hfun]
    exact (Complex.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  exact (hp.continuousOn_ratEval.sub hexp).comp
    (continuous_const.mul Complex.continuous_ofReal).continuousOn
    (fun x hx ↦ mem_imagUnitIcc_iff.mpr ⟨x, hx, rfl⟩)

private lemma exists_rat_minimizing_seq {n : ℕ} {ω : ℝ} :
    ∃ (u : ℕ → (Fin (n + 1) → ℂ) × (Fin (n + 1) → ℂ)) (M : ℕ → ℝ),
      (∀ k, u k ∈ Metric.sphere (0 : (Fin (n + 1) → ℂ) × (Fin (n + 1) → ℂ)) 1) ∧
      Filter.Tendsto M Filter.atTop (𝓝 (chebyshevError n ω)) ∧
      (∀ k, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        ‖(vecToPoly n (u k).1).eval (Complex.I * (x : ℂ)) -
            (vecToPoly n (u k).2).eval (Complex.I * (x : ℂ)) *
              expScaled ω (Complex.I * (x : ℂ))‖ ≤
          M k * ‖(vecToPoly n (u k).2).eval (Complex.I * (x : ℂ))‖) := by
  have hex : ∀ k : ℕ, ∃ r ∈ ratApproxClass n, IsPoleFreeOn r imagUnitIcc ∧
      imagUniformNorm (fun z ↦ ratEval r z - expScaled ω z) <
        chebyshevError n ω + 1 / ((k : ℝ) + 1) := fun k ↦ by
    have hlt : sInf ((fun r ↦ imagUniformNorm (fun z ↦ ratEval r z - expScaled ω z)) ''
        {r ∈ ratApproxClass n | IsPoleFreeOn r imagUnitIcc}) <
        chebyshevError n ω + 1 / ((k : ℝ) + 1) := by
      rw [← chebyshevError_eq_sInf]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
    have hne : ((fun r ↦ imagUniformNorm (fun z ↦ ratEval r z - expScaled ω z)) ''
        {r ∈ ratApproxClass n | IsPoleFreeOn r imagUnitIcc}).Nonempty :=
      ⟨_, ⟨0, ⟨zero_mem_ratApproxClass n, isPoleFreeOn_zero imagUnitIcc⟩, rfl⟩⟩
    obtain ⟨_, ⟨r, ⟨hr, hp⟩, rfl⟩, hrl⟩ := exists_lt_of_csInf_lt hne hlt
    exact ⟨r, hr, hp, hrl⟩
  choose r_seq hr_mem hr_pf hr_lt using hex
  have hvecs : ∀ k : ℕ, ∃ w : (Fin (n + 1) → ℂ) × (Fin (n + 1) → ℂ),
      w ∈ Metric.sphere (0 : (Fin (n + 1) → ℂ) × (Fin (n + 1) → ℂ)) 1 ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1,
        ‖(vecToPoly n w.1).eval (Complex.I * (x : ℂ)) -
            (vecToPoly n w.2).eval (Complex.I * (x : ℂ)) *
              expScaled ω (Complex.I * (x : ℂ))‖ ≤
          (chebyshevError n ω + 1 / ((k : ℝ) + 1)) *
            ‖(vecToPoly n w.2).eval (Complex.I * (x : ℂ))‖) := fun k ↦ by
    obtain ⟨hnum, hden⟩ := mem_ratApproxClass_iff.mp (hr_mem k)
    obtain ⟨v₁, hv₁⟩ := exists_vec_eq_poly hnum
    obtain ⟨v₂, hv₂⟩ := exists_vec_eq_poly hden
    have hv₂0 : v₂ ≠ 0 := fun h0 ↦ (r_seq k).denom_ne_zero (by rw [← hv₂, h0]; simp [vecToPoly])
    have hnorm_pos : 0 < ‖(v₁, v₂)‖ := norm_pos_iff.mpr fun h0 ↦ hv₂0 (congrArg Prod.snd h0)
    set s : ℝ := ‖(v₁, v₂)‖⁻¹
    have hs_pos : 0 < s := inv_pos.mpr hnorm_pos
    set w : (Fin (n + 1) → ℂ) × (Fin (n + 1) → ℂ) := ((s : ℂ) • v₁, (s : ℂ) • v₂)
    refine ⟨w, ?_, fun x hx ↦ ?_⟩
    · rw [Metric.mem_sphere, dist_zero_right]
      change ‖(s : ℂ) • (v₁, v₂)‖ = 1
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le,
        inv_mul_cancel₀ hnorm_pos.ne']
    · have hp1 : (vecToPoly n w.1).eval (Complex.I * (x : ℂ)) =
          (s : ℂ) * (r_seq k).num.eval (Complex.I * (x : ℂ)) := by
        change (vecToPoly n ((s : ℂ) • v₁)).eval _ = _
        rw [vecToPoly_smul, hv₁, Polynomial.eval_mul, Polynomial.eval_C]
      have hp2 : (vecToPoly n w.2).eval (Complex.I * (x : ℂ)) =
          (s : ℂ) * (r_seq k).denom.eval (Complex.I * (x : ℂ)) := by
        change (vecToPoly n ((s : ℂ) • v₂)).eval _ = _
        rw [vecToPoly_smul, hv₂, Polynomial.eval_mul, Polynomial.eval_C]
      rw [hp1, hp2, mul_assoc, ← mul_sub, norm_mul, norm_mul, mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg (s : ℂ))
      have hden_ne : (r_seq k).denom.eval (Complex.I * (x : ℂ)) ≠ 0 :=
        isPoleFreeOn_iff.mp (hr_pf k) (Complex.I * (x : ℂ)) (mem_imagUnitIcc_iff.mpr ⟨x, hx, rfl⟩)
      have herr_le : ‖ratEval (r_seq k) (Complex.I * (x : ℂ)) -
          expScaled ω (Complex.I * (x : ℂ))‖ ≤ chebyshevError n ω + 1 / ((k : ℝ) + 1) :=
        (norm_le_imagUniformNorm (continuousOn_imag_sub' (hr_pf k) ω) hx).trans (hr_lt k).le
      rw [ratEval_eq_eval_div] at herr_le
      have hdiv_eq : (r_seq k).num.eval (Complex.I * (x : ℂ)) -
            (r_seq k).denom.eval (Complex.I * (x : ℂ)) * expScaled ω (Complex.I * (x : ℂ)) =
          (r_seq k).denom.eval (Complex.I * (x : ℂ)) *
            ((r_seq k).num.eval (Complex.I * (x : ℂ)) /
              (r_seq k).denom.eval (Complex.I * (x : ℂ)) -
                expScaled ω (Complex.I * (x : ℂ))) := by field_simp [hden_ne]
      rw [hdiv_eq, norm_mul, mul_comm (chebyshevError n ω + 1 / ((k : ℝ) + 1))]
      exact mul_le_mul_of_nonneg_left herr_le (norm_nonneg _)
  choose u hu_mem hu_le using hvecs
  refine ⟨u, fun k ↦ chebyshevError n ω + 1 / ((k : ℝ) + 1), hu_mem, ?_, hu_le⟩
  have h0 : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop)
  simpa using tendsto_const_nhds.add h0

/-- Existence of a Chebyshev best rational approximant in $\mathcal{R}_n$ to
$\mathrm{e}^{\omega z}$ on $\mathrm{i}[-1, 1]$. -/
theorem exists_isChebyshevApproximant (n : ℕ) (ω : ℝ) :
    ∃ r, IsChebyshevApproximant n ω r := by
  obtain ⟨u, M, hu_sph, hM_tend, hu_le⟩ := exists_rat_minimizing_seq (n := n) (ω := ω)
  have hproper : ProperSpace ((Fin (n + 1) → ℂ) × (Fin (n + 1) → ℂ)) := inferInstance
  obtain ⟨w, hw_sph, φ, hφ_mono, hφ_tend⟩ := (isCompact_sphere _ _).tendsto_subseq hu_sph
  set p := vecToPoly n w.1; set q := vecToPoly n w.2
  have hlim_le : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      ‖p.eval (Complex.I * (x : ℂ)) -
          q.eval (Complex.I * (x : ℂ)) * expScaled ω (Complex.I * (x : ℂ))‖ ≤
        chebyshevError n ω * ‖q.eval (Complex.I * (x : ℂ))‖ := fun x hx ↦ by
    have hlhs : Filter.Tendsto
        (fun k ↦ ‖(vecToPoly n (u (φ k)).1).eval (Complex.I * (x : ℂ)) -
          (vecToPoly n (u (φ k)).2).eval (Complex.I * (x : ℂ)) *
            expScaled ω (Complex.I * (x : ℂ))‖) Filter.atTop
        (𝓝 ‖p.eval (Complex.I * (x : ℂ)) -
          q.eval (Complex.I * (x : ℂ)) * expScaled ω (Complex.I * (x : ℂ))‖) :=
      (((continuous_eval_vecToPoly n (Complex.I * (x : ℂ))).comp continuous_fst |>.tendsto w |>.comp
        hφ_tend).sub (((continuous_eval_vecToPoly n (Complex.I * (x : ℂ))).comp
        continuous_snd |>.tendsto w |>.comp hφ_tend).mul tendsto_const_nhds)).norm
    have hrhs : Filter.Tendsto
        (fun k ↦ M (φ k) * ‖(vecToPoly n (u (φ k)).2).eval (Complex.I * (x : ℂ))‖)
        Filter.atTop (𝓝 (chebyshevError n ω * ‖q.eval (Complex.I * (x : ℂ))‖)) :=
      (hM_tend.comp hφ_mono.tendsto_atTop).mul
        ((continuous_eval_vecToPoly n (Complex.I * (x : ℂ))).comp continuous_snd |>.tendsto w
          |>.comp hφ_tend).norm
    exact le_of_tendsto_of_tendsto hlhs hrhs (Filter.Eventually.of_forall fun k ↦ hu_le (φ k) x hx)
  have hq0 : q ≠ 0 := fun hq_zero ↦ by
    have hp_imag : ∀ x ∈ Set.Icc (-1 : ℝ) 1, p.eval (Complex.I * (x : ℂ)) = 0 := fun x hx ↦ by
      have hxle := hlim_le x hx
      rw [hq_zero, Polynomial.eval_zero, zero_mul, sub_zero, norm_zero, mul_zero] at hxle
      exact norm_eq_zero.mp (le_antisymm hxle (norm_nonneg _))
    have hp0 : p = 0 := Polynomial.eq_zero_of_infinite_isRoot _ <| by
      have hinj : Set.InjOn (fun x : ℝ ↦ Complex.I * (x : ℂ)) (Set.Icc (-1 : ℝ) 1) :=
        fun x _ y _ hxy ↦ Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero hxy)
      refine ((Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1)).image hinj).mono ?_
      rintro _ ⟨x, hx, rfl⟩
      exact hp_imag x hx
    have hw0 : w = 0 := Prod.ext ((vecToPoly_eq_zero_iff n w.1).mp hp0)
      ((vecToPoly_eq_zero_iff n w.2).mp hq_zero)
    rw [Metric.mem_sphere, dist_zero_right, hw0, norm_zero] at hw_sph; norm_num at hw_sph
  set r : RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) q
  have hr_mem : r ∈ ratApproxClass n := by
    rw [ratApproxClass_def]
    exact ⟨p, q, natDegree_vecToPoly_le n w.1, natDegree_vecToPoly_le n w.2, hq0, rfl⟩
  have hrel : r.num * q = p * r.denom := (RatFunc.num_mul_eq_mul_denom_iff hq0).mpr rfl
  have hred_le : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      ‖r.num.eval (Complex.I * (x : ℂ)) -
          r.denom.eval (Complex.I * (x : ℂ)) * expScaled ω (Complex.I * (x : ℂ))‖ ≤
        chebyshevError n ω * ‖r.denom.eval (Complex.I * (x : ℂ))‖ := by
    have hdense_le : ∀ x ∈ Set.Icc (-1 : ℝ) 1, q.eval (Complex.I * (x : ℂ)) ≠ 0 →
        ‖r.num.eval (Complex.I * (x : ℂ)) -
            r.denom.eval (Complex.I * (x : ℂ)) * expScaled ω (Complex.I * (x : ℂ))‖ ≤
          chebyshevError n ω * ‖r.denom.eval (Complex.I * (x : ℂ))‖ := fun x hx hqx ↦ by
      have h1 := hlim_le x hx
      have hev : r.num.eval (Complex.I * (x : ℂ)) * q.eval (Complex.I * (x : ℂ)) =
          p.eval (Complex.I * (x : ℂ)) * r.denom.eval (Complex.I * (x : ℂ)) := by
        simpa [Polynomial.eval_mul] using congrArg (Polynomial.eval (Complex.I * (x : ℂ))) hrel
      have hmul_eq : (r.num.eval (Complex.I * (x : ℂ)) -
            r.denom.eval (Complex.I * (x : ℂ)) * expScaled ω (Complex.I * (x : ℂ))) *
            q.eval (Complex.I * (x : ℂ)) =
          (p.eval (Complex.I * (x : ℂ)) -
            q.eval (Complex.I * (x : ℂ)) * expScaled ω (Complex.I * (x : ℂ))) *
            r.denom.eval (Complex.I * (x : ℂ)) := by
        calc _ = r.num.eval (Complex.I * (x : ℂ)) * q.eval (Complex.I * (x : ℂ)) -
              q.eval (Complex.I * (x : ℂ)) * expScaled ω (Complex.I * (x : ℂ)) *
                r.denom.eval (Complex.I * (x : ℂ)) := by ring
          _ = _ := by rw [hev]; ring
      have hnorm_eq := congrArg norm hmul_eq; rw [norm_mul, norm_mul] at hnorm_eq
      refine le_of_mul_le_mul_right ?_ (norm_pos_iff.mpr hqx)
      calc _ = ‖p.eval (Complex.I * (x : ℂ)) -
              q.eval (Complex.I * (x : ℂ)) * expScaled ω (Complex.I * (x : ℂ))‖ *
              ‖r.denom.eval (Complex.I * (x : ℂ))‖ := hnorm_eq
        _ ≤ chebyshevError n ω * ‖q.eval (Complex.I * (x : ℂ))‖ *
              ‖r.denom.eval (Complex.I * (x : ℂ))‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ = _ := by ring
    intro x hx
    by_cases hqx : q.eval (Complex.I * (x : ℂ)) ≠ 0
    · exact hdense_le x hx hqx
    · have hroots_fin : {y : ℝ | q.eval (Complex.I * (y : ℂ)) = 0 ∧ y ≠ x}.Finite := by
        have hinj : Function.Injective (fun y : ℝ ↦ Complex.I * (y : ℂ)) := fun a b hab ↦
          Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero hab)
        have hsub : (fun y : ℝ ↦ Complex.I * (y : ℂ)) ''
            {y : ℝ | q.eval (Complex.I * (y : ℂ)) = 0 ∧ y ≠ x} ⊆ (q.roots.toFinset : Set ℂ) := by
          rintro _ ⟨y, ⟨hy0, _⟩, rfl⟩; simpa [Polynomial.mem_roots hq0] using hy0
        exact (Finset.finite_toSet q.roots.toFinset |>.subset hsub).of_finite_image hinj.injOn
      have hnebot : (𝓝[Set.Icc (-1 : ℝ) 1 \ {x}] x).NeBot :=
        (accPt_principal_iff_nhdsWithin).mp (accPt_Icc_self (by norm_num) hx)
      have hev_q_ne : ∀ᶠ y : ℝ in 𝓝[Set.Icc (-1 : ℝ) 1 \ {x}] x,
          q.eval (Complex.I * (y : ℂ)) ≠ 0 := by
        have hopen : IsOpen ({y : ℝ | q.eval (Complex.I * (y : ℂ)) = 0 ∧ y ≠ x}ᶜ) :=
          hroots_fin.isClosed.isOpen_compl
        filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds (by simp)), self_mem_nhdsWithin]
          with y hy_not hy_mem hzero
        exact hy_not ⟨hzero, hy_mem.2⟩
      have hev_le : ∀ᶠ y : ℝ in 𝓝[Set.Icc (-1 : ℝ) 1 \ {x}] x,
          ‖r.num.eval (Complex.I * (y : ℂ)) -
              r.denom.eval (Complex.I * (y : ℂ)) * expScaled ω (Complex.I * (y : ℂ))‖ ≤
            chebyshevError n ω * ‖r.denom.eval (Complex.I * (y : ℂ))‖ := by
        filter_upwards [self_mem_nhdsWithin, hev_q_ne] with y hy_mem hy_q
        exact hdense_le y hy_mem.1 hy_q
      have hcl : Continuous (fun y : ℝ ↦ ‖r.num.eval (Complex.I * (y : ℂ)) -
          r.denom.eval (Complex.I * (y : ℂ)) * expScaled ω (Complex.I * (y : ℂ))‖) := by
        have h1 : Continuous (fun y : ℝ ↦ Complex.I * (y : ℂ)) :=
          continuous_const.mul Complex.continuous_ofReal
        have h2 : Continuous (fun y : ℝ ↦ expScaled ω (Complex.I * (y : ℂ))) := by
          have hfun : (fun y : ℝ ↦ expScaled ω (Complex.I * (y : ℂ))) =
              fun y : ℝ ↦ Complex.exp ((ω : ℂ) * (Complex.I * (y : ℂ))) := by
            ext y; exact expScaled_apply ω _
          rw [hfun]; exact Complex.continuous_exp.comp (continuous_const.mul h1)
        exact ((r.num.continuous.comp h1).sub ((r.denom.continuous.comp h1).mul h2)).norm
      have hcr : Continuous (fun y : ℝ ↦ chebyshevError n ω *
          ‖r.denom.eval (Complex.I * (y : ℂ))‖) :=
        continuous_const.mul (r.denom.continuous.comp
          (continuous_const.mul Complex.continuous_ofReal)).norm
      exact le_of_tendsto_of_tendsto
        (hcl.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (hcr.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hev_le
  have hr_pf : IsPoleFreeOn r imagUnitIcc := by
    rw [isPoleFreeOn_iff]
    rintro _ hmem hden0
    obtain ⟨x, hx, rfl⟩ := mem_imagUnitIcc_iff.mp hmem
    have hxle := hred_le x hx
    rw [hden0, zero_mul, sub_zero, norm_zero, mul_zero] at hxle
    have hnum0 : r.num.eval (Complex.I * (x : ℂ)) = 0 :=
      norm_eq_zero.mp (le_antisymm hxle (norm_nonneg _))
    rcases RatFunc.isCoprime_num_denom r with ⟨a, b, hab⟩
    have hev := congrArg (Polynomial.eval (Complex.I * (x : ℂ))) hab; simp [hnum0, hden0] at hev
  refine ⟨r, isChebyshevApproximant_iff.mpr ⟨hr_mem, hr_pf,
    le_antisymm ?_ (chebyshevError_le_of_isPoleFreeOn hr_mem hr_pf)⟩⟩
  rw [imagUniformNorm_le_iff (continuousOn_imag_sub' hr_pf ω)]
  intro x hx
  have hden_ne := isPoleFreeOn_iff.mp hr_pf (Complex.I * (x : ℂ))
    (mem_imagUnitIcc_iff.mpr ⟨x, hx, rfl⟩)
  have hden_pos : 0 < ‖r.denom.eval (Complex.I * (x : ℂ))‖ := norm_pos_iff.mpr hden_ne
  have hdiv : ‖r.num.eval (Complex.I * (x : ℂ)) / r.denom.eval (Complex.I * (x : ℂ)) -
        expScaled ω (Complex.I * (x : ℂ))‖ =
      ‖r.num.eval (Complex.I * (x : ℂ)) -
        r.denom.eval (Complex.I * (x : ℂ)) * expScaled ω (Complex.I * (x : ℂ))‖ /
        ‖r.denom.eval (Complex.I * (x : ℂ))‖ := by
    rw [← norm_div]; congr 1; field_simp [hden_ne]
  rw [ratEval_eq_eval_div, hdiv, div_le_iff₀ hden_pos]; exact hred_le x hx

/-- Existence of a unitary best rational approximant in $\mathcal{U}_n$ to
$\mathrm{e}^{\omega z}$ on $\mathrm{i}[-1, 1]$. -/
theorem exists_isUnitaryBestApproximant (n : ℕ) (ω : ℝ) :
    ∃ r, IsUnitaryBestApproximant n ω r := by
  have hex : ∀ k : ℕ, ∃ r ∈ unitaryApproxClass n,
      imagUniformNorm (fun z ↦ ratEval r z - expScaled ω z) <
        unitaryError n ω + 1 / ((k : ℝ) + 1) := fun k ↦ by
    have hlt : sInf ((fun r ↦ imagUniformNorm (fun z ↦ ratEval r z - expScaled ω z)) ''
        unitaryApproxClass n) < unitaryError n ω + 1 / ((k : ℝ) + 1) := by
      rw [← unitaryError_def]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
    have hne : ((fun r ↦ imagUniformNorm (fun z ↦ ratEval r z - expScaled ω z)) ''
        unitaryApproxClass n).Nonempty := ⟨_, ⟨1, one_mem_unitaryApproxClass n, rfl⟩⟩
    obtain ⟨y, hy, hrl⟩ := exists_lt_of_csInf_lt hne hlt
    rcases hy with ⟨r, hr, rfl⟩
    exact ⟨r, hr, hrl⟩
  choose r_seq hr_mem hr_lt using hex
  have hvecs : ∀ k : ℕ, ∃ v : Fin (n + 1) → ℂ,
      v ∈ Metric.sphere (0 : Fin (n + 1) → ℂ) 1 ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1,
        ‖(paraConj (vecToPoly n v)).eval (Complex.I * (x : ℂ)) -
            (vecToPoly n v).eval (Complex.I * (x : ℂ)) * expScaled ω (Complex.I * (x : ℂ))‖ ≤
          (unitaryError n ω + 1 / ((k : ℝ) + 1)) *
            ‖(vecToPoly n v).eval (Complex.I * (x : ℂ))‖) := fun k ↦ by
    obtain ⟨p, hp_deg, hp0, hp_imag, -, hr_eq⟩ :=
      mem_unitaryApproxClass_iff_exists_paraConj.mp (hr_mem k)
    obtain ⟨v₀, hv₀⟩ := exists_vec_eq_poly hp_deg
    have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ hp0 (by rw [← hv₀, h0]; simp [vecToPoly])
    have hnorm_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀_ne
    set s : ℝ := ‖v₀‖⁻¹
    have hs_pos : 0 < s := inv_pos.mpr hnorm_pos
    set v : Fin (n + 1) → ℂ := (s : ℂ) • v₀
    refine ⟨v, ?_, fun x hx ↦ ?_⟩
    · rw [Metric.mem_sphere, dist_zero_right]
      change ‖(s : ℂ) • v₀‖ = 1
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le,
        inv_mul_cancel₀ hnorm_pos.ne']
    · have hpv : vecToPoly n v = Polynomial.C (s : ℂ) * p := by
        change vecToPoly n ((s : ℂ) • v₀) = _; rw [vecToPoly_smul, hv₀]
      have hdag_v : paraConj (vecToPoly n v) = Polynomial.C (s : ℂ) * paraConj p := by
        rw [hpv, paraConj_mul, paraConj_C, RCLike.star_def, Complex.conj_ofReal]
      rw [hdag_v, hpv, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, mul_assoc,
        ← mul_sub, norm_mul, norm_mul, mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg (s : ℂ))
      have herr_le : ‖ratEval (r_seq k) (Complex.I * (x : ℂ)) -
          expScaled ω (Complex.I * (x : ℂ))‖ ≤ unitaryError n ω + 1 / ((k : ℝ) + 1) :=
        (norm_le_imagUniformNorm
          (continuousOn_imag_sub' (isPoleFreeOn_imagUnitIcc_of_mem_unitaryApproxClass (hr_mem k)) ω)
          hx).trans (hr_lt k).le
      rw [hr_eq, ratEval_div_algebraMap_of_eval_ne_zero (hp_imag x)] at herr_le
      have hdiv_eq : (paraConj p).eval (Complex.I * (x : ℂ)) -
            p.eval (Complex.I * (x : ℂ)) * expScaled ω (Complex.I * (x : ℂ)) =
          p.eval (Complex.I * (x : ℂ)) *
            ((paraConj p).eval (Complex.I * (x : ℂ)) / p.eval (Complex.I * (x : ℂ)) -
              expScaled ω (Complex.I * (x : ℂ))) := by field_simp [hp_imag x]
      rw [hdiv_eq, norm_mul, mul_comm (unitaryError n ω + 1 / ((k : ℝ) + 1))]
      exact mul_le_mul_of_nonneg_left herr_le (norm_nonneg _)
  choose u hu_sph hu_le using hvecs
  have hM_tend : Filter.Tendsto (fun k : ℕ ↦ unitaryError n ω + 1 / ((k : ℝ) + 1))
      Filter.atTop (𝓝 (unitaryError n ω)) := by
    have h0 : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop)
    simpa using tendsto_const_nhds.add h0
  have hproper : ProperSpace (Fin (n + 1) → ℂ) := inferInstance
  obtain ⟨v, hv_sph, φ, hφ_mono, hφ_tend⟩ := (isCompact_sphere _ _).tendsto_subseq hu_sph
  set p := vecToPoly n v
  have hp0 : p ≠ 0 := fun h0 ↦ by
    have hv0 : v = 0 := (vecToPoly_eq_zero_iff n v).mp h0
    rw [Metric.mem_sphere, dist_zero_right, hv0, norm_zero] at hv_sph; norm_num at hv_sph
  have hlim_le : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      ‖(paraConj p).eval (Complex.I * (x : ℂ)) -
          p.eval (Complex.I * (x : ℂ)) * expScaled ω (Complex.I * (x : ℂ))‖ ≤
        unitaryError n ω * ‖p.eval (Complex.I * (x : ℂ))‖ := fun x hx ↦ by
    have hcont_dag : Continuous (fun w : Fin (n + 1) → ℂ ↦
        (paraConj (vecToPoly n w)).eval (Complex.I * (x : ℂ))) := by
      have heq : (fun w : Fin (n + 1) → ℂ ↦
          (paraConj (vecToPoly n w)).eval (Complex.I * (x : ℂ))) =
          fun w ↦ star ((vecToPoly n w).eval (Complex.I * (x : ℂ))) :=
        funext fun w ↦ eval_paraConj_imag (vecToPoly n w) x
      rw [heq]; exact (continuous_eval_vecToPoly n (Complex.I * (x : ℂ))).star
    have hlhs : Filter.Tendsto
        (fun k ↦ ‖(paraConj (vecToPoly n (u (φ k)))).eval (Complex.I * (x : ℂ)) -
          (vecToPoly n (u (φ k))).eval (Complex.I * (x : ℂ)) *
            expScaled ω (Complex.I * (x : ℂ))‖) Filter.atTop
        (𝓝 ‖(paraConj p).eval (Complex.I * (x : ℂ)) -
          p.eval (Complex.I * (x : ℂ)) * expScaled ω (Complex.I * (x : ℂ))‖) :=
      (((hcont_dag.tendsto v).comp hφ_tend).sub
        ((((continuous_eval_vecToPoly n (Complex.I * (x : ℂ))).tendsto v).comp hφ_tend).mul
          tendsto_const_nhds)).norm
    have hrhs : Filter.Tendsto
        (fun k ↦ (unitaryError n ω + 1 / ((φ k : ℝ) + 1)) *
          ‖(vecToPoly n (u (φ k))).eval (Complex.I * (x : ℂ))‖) Filter.atTop
        (𝓝 (unitaryError n ω * ‖p.eval (Complex.I * (x : ℂ))‖)) :=
      (hM_tend.comp hφ_mono.tendsto_atTop).mul
        (((continuous_eval_vecToPoly n (Complex.I * (x : ℂ))).tendsto v).comp hφ_tend).norm
    exact le_of_tendsto_of_tendsto hlhs hrhs (Filter.Eventually.of_forall fun k ↦ hu_le (φ k) x hx)
  set r : RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ) (paraConj p) / algebraMap ℂ[X] (RatFunc ℂ) p
  have hr_mem : r ∈ unitaryApproxClass n :=
    paraConj_div_mem_unitaryApproxClass (natDegree_vecToPoly_le n v) hp0
  have hpf := isPoleFreeOn_imagUnitIcc_of_mem_unitaryApproxClass hr_mem
  refine ⟨r, isUnitaryBestApproximant_iff.mpr
    ⟨hr_mem, le_antisymm ?_ (unitaryError_le_of_mem hr_mem)⟩⟩
  rw [imagUniformNorm_le_iff (continuousOn_imag_sub' hpf ω)]
  intro x hx
  by_cases hpx : p.eval (Complex.I * (x : ℂ)) ≠ 0
  · rw [ratEval_div_algebraMap_of_eval_ne_zero hpx]
    have hpos : 0 < ‖p.eval (Complex.I * (x : ℂ))‖ := norm_pos_iff.mpr hpx
    have hdiv : ‖(paraConj p).eval (Complex.I * (x : ℂ)) / p.eval (Complex.I * (x : ℂ)) -
          expScaled ω (Complex.I * (x : ℂ))‖ =
        ‖(paraConj p).eval (Complex.I * (x : ℂ)) -
          p.eval (Complex.I * (x : ℂ)) * expScaled ω (Complex.I * (x : ℂ))‖ /
          ‖p.eval (Complex.I * (x : ℂ))‖ := by rw [← norm_div]; congr 1; field_simp [hpx]
    rw [hdiv, div_le_iff₀ hpos]; exact hlim_le x hx
  · have hroots_fin : {y : ℝ | p.eval (Complex.I * (y : ℂ)) = 0 ∧ y ≠ x}.Finite := by
      have hinj : Function.Injective (fun y : ℝ ↦ Complex.I * (y : ℂ)) := fun a b hab ↦
        Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero hab)
      have hsub : (fun y : ℝ ↦ Complex.I * (y : ℂ)) ''
          {y : ℝ | p.eval (Complex.I * (y : ℂ)) = 0 ∧ y ≠ x} ⊆ (p.roots.toFinset : Set ℂ) := by
        rintro _ ⟨y, ⟨hy0, _⟩, rfl⟩; simpa [Polynomial.mem_roots hp0] using hy0
      exact (Finset.finite_toSet p.roots.toFinset |>.subset hsub).of_finite_image hinj.injOn
    have hnebot : (𝓝[Set.Icc (-1 : ℝ) 1 \ {x}] x).NeBot :=
      (accPt_principal_iff_nhdsWithin).mp (accPt_Icc_self (by norm_num) hx)
    have hev_p_ne : ∀ᶠ y : ℝ in 𝓝[Set.Icc (-1 : ℝ) 1 \ {x}] x,
        p.eval (Complex.I * (y : ℂ)) ≠ 0 := by
      have hopen : IsOpen ({y : ℝ | p.eval (Complex.I * (y : ℂ)) = 0 ∧ y ≠ x}ᶜ) :=
        hroots_fin.isClosed.isOpen_compl
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds (by simp)), self_mem_nhdsWithin]
        with y hy_not hy_mem hzero
      exact hy_not ⟨hzero, hy_mem.2⟩
    have hev_le : ∀ᶠ y : ℝ in 𝓝[Set.Icc (-1 : ℝ) 1 \ {x}] x,
        ‖ratEval r (Complex.I * (y : ℂ)) - expScaled ω (Complex.I * (y : ℂ))‖ ≤
          unitaryError n ω := by
      filter_upwards [self_mem_nhdsWithin, hev_p_ne] with y hy_mem hy_p
      rw [ratEval_div_algebraMap_of_eval_ne_zero hy_p]
      have hpos : 0 < ‖p.eval (Complex.I * (y : ℂ))‖ := norm_pos_iff.mpr hy_p
      have hdiv : ‖(paraConj p).eval (Complex.I * (y : ℂ)) / p.eval (Complex.I * (y : ℂ)) -
            expScaled ω (Complex.I * (y : ℂ))‖ =
          ‖(paraConj p).eval (Complex.I * (y : ℂ)) -
            p.eval (Complex.I * (y : ℂ)) * expScaled ω (Complex.I * (y : ℂ))‖ /
            ‖p.eval (Complex.I * (y : ℂ))‖ := by rw [← norm_div]; congr 1; field_simp [hy_p]
      rw [hdiv, div_le_iff₀ hpos]; exact hlim_le y hy_mem.1
    have hcont_at := (continuousOn_imag_sub' hpf ω).norm x hx
    exact le_of_tendsto (hcont_at.tendsto.mono_left (nhdsWithin_mono x Set.sdiff_subset)) hev_le

@[simp]
theorem chebyshevError_zero (n : ℕ) : chebyshevError n 0 = 0 := by
  refine le_antisymm ?_ (chebyshevError_nonneg n 0)
  refine (chebyshevError_le_of_isPoleFreeOn (one_mem_ratApproxClass n)
    (isPoleFreeOn_one imagUnitIcc)).trans (le_of_eq ?_)
  refine le_antisymm ?_ (imagUniformNorm_nonneg _)
  rw [imagUniformNorm_le_iff (g := fun z ↦ ratEval 1 z - expScaled 0 z)
    (continuousOn_imag_sub' (isPoleFreeOn_one imagUnitIcc) 0)]
  intro x _; simp

@[simp]
theorem unitaryError_zero (n : ℕ) : unitaryError n 0 = 0 := by
  refine le_antisymm ?_ (unitaryError_nonneg n 0)
  refine (unitaryError_le_of_mem (one_mem_unitaryApproxClass n)).trans (le_of_eq ?_)
  refine le_antisymm ?_ (imagUniformNorm_nonneg _)
  rw [imagUniformNorm_le_iff (g := fun z ↦ ratEval 1 z - expScaled 0 z)
    (continuousOn_imag_sub' (isPoleFreeOn_one imagUnitIcc) 0)]
  intro x _; simp

theorem isChebyshevApproximant_zero_iff {n : ℕ} {r : RatFunc ℂ} :
    IsChebyshevApproximant n 0 r ↔ r = 1 := by
  constructor
  · intro hr
    obtain ⟨_, hp, heq⟩ := isChebyshevApproximant_iff.mp hr
    rw [chebyshevError_zero] at heq
    have hzero : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ratEval r (Complex.I * (x : ℂ)) = 1 := fun x hx ↦ by
      have hle := (imagUniformNorm_le_iff (g := fun z ↦ ratEval r z - expScaled 0 z)
        (continuousOn_imag_sub' hp 0)).mp heq.le x hx
      exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by simpa using hle) (norm_nonneg _)))
    have hpoly : r.num = r.denom := by
      refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
      have hinj : Set.InjOn (fun x : ℝ ↦ Complex.I * (x : ℂ)) (Set.Icc (-1 : ℝ) 1) :=
        fun x _ y _ hxy ↦ Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero hxy)
      refine ((Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1)).image hinj).mono ?_
      rintro _ ⟨x, hx, rfl⟩
      have hden := isPoleFreeOn_iff.mp hp (Complex.I * (x : ℂ))
        (mem_imagUnitIcc_iff.mpr ⟨x, hx, rfl⟩)
      have hx1 := hzero x hx
      rw [ratEval_eq_eval_div, div_eq_one_iff_eq hden] at hx1; exact hx1
    rw [← RatFunc.num_div_denom r, hpoly, div_self (RatFunc.algebraMap_ne_zero r.denom_ne_zero)]
  · rintro rfl
    refine isChebyshevApproximant_iff.mpr
      ⟨one_mem_ratApproxClass n, isPoleFreeOn_one imagUnitIcc, ?_⟩
    rw [chebyshevError_zero]
    refine le_antisymm ?_ (imagUniformNorm_nonneg _)
    rw [imagUniformNorm_le_iff (g := fun z ↦ ratEval 1 z - expScaled 0 z)
      (continuousOn_imag_sub' (isPoleFreeOn_one imagUnitIcc) 0)]
    intro x _; simp

theorem isUnitaryBestApproximant_zero_iff {n : ℕ} {r : RatFunc ℂ} :
    IsUnitaryBestApproximant n 0 r ↔ r = 1 := by
  constructor
  · intro hr
    obtain ⟨hmem, heq⟩ := isUnitaryBestApproximant_iff.mp hr
    have heq' : imagUniformNorm (fun z ↦ ratEval r z - expScaled 0 z) = chebyshevError n 0 := by
      simpa [unitaryError_zero, chebyshevError_zero] using heq
    exact isChebyshevApproximant_zero_iff.mp (isChebyshevApproximant_iff.mpr
      ⟨(mem_unitaryApproxClass_iff.mp hmem).1,
        isPoleFreeOn_imagUnitIcc_of_mem_unitaryApproxClass hmem, heq'⟩)
  · rintro rfl
    refine isUnitaryBestApproximant_iff.mpr ⟨one_mem_unitaryApproxClass n, ?_⟩
    rw [unitaryError_zero]
    refine le_antisymm ?_ (imagUniformNorm_nonneg _)
    rw [imagUniformNorm_le_iff (g := fun z ↦ ratEval 1 z - expScaled 0 z)
      (continuousOn_imag_sub' (isPoleFreeOn_one imagUnitIcc) 0)]
    intro x _; simp

private lemma poly_eval_div_tpow_tendsto_leadingCoeff (p : ℂ[X]) :
    Filter.Tendsto (fun t : ℝ ↦ p.eval (t : ℂ) / (t : ℂ) ^ p.natDegree)
      Filter.atTop (𝓝 p.leadingCoeff) := by
  have heq : ∀ᶠ t : ℝ in Filter.atTop, p.eval (t : ℂ) / (t : ℂ) ^ p.natDegree =
      p.leadingCoeff + ∑ i ∈ Finset.range p.natDegree,
        p.coeff i * ((t : ℂ) ^ i / (t : ℂ) ^ p.natDegree) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm, add_div,
      Polynomial.coeff_natDegree, mul_div_cancel_right₀ _ (pow_ne_zero _ ht0)]
    congr 1; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [mul_div_assoc]
  have hsum0 : Filter.Tendsto (fun t : ℝ ↦ ∑ i ∈ Finset.range p.natDegree,
      p.coeff i * ((t : ℂ) ^ i / (t : ℂ) ^ p.natDegree)) Filter.atTop (𝓝 0) := by
    have hz : (0 : ℂ) = ∑ _ ∈ Finset.range p.natDegree, (0 : ℂ) := by simp
    rw [hz]
    refine tendsto_finsetSum _ fun i hi ↦ ?_
    have hi_lt : i < p.natDegree := Finset.mem_range.mp hi
    have hterm : Filter.Tendsto (fun t : ℝ ↦ (t : ℂ) ^ i / (t : ℂ) ^ p.natDegree)
        Filter.atTop (𝓝 0) := by
      have hreal : Filter.Tendsto (fun t : ℝ ↦ t ^ i / t ^ p.natDegree) Filter.atTop (𝓝 0) :=
        tendsto_pow_div_pow_atTop_zero hi_lt
      have hcast := (Complex.continuous_ofReal.tendsto 0).comp hreal
      simpa [Function.comp_def] using hcast
    simpa using tendsto_const_nhds.mul hterm
  exact (Filter.Tendsto.congr' (heq.mono fun _ h ↦ h.symm))
    (by simpa using tendsto_const_nhds.add hsum0)

/-- Strict positivity $E_{n,\omega}^c > 0$ for every frequency $\omega > 0$, since no rational
function agrees identically with $z \mapsto \mathrm{e}^{\omega z}$ on $\mathrm{i}[-1, 1]$. -/
theorem chebyshevError_pos_of_pos (n : ℕ) {ω : ℝ} (hω : 0 < ω) :
    0 < chebyshevError n ω := by
  refine lt_of_le_of_ne (chebyshevError_nonneg n ω) fun h0 ↦ ?_
  obtain ⟨r, hr⟩ := exists_isChebyshevApproximant n ω
  obtain ⟨-, hr_pf, hr_norm⟩ := isChebyshevApproximant_iff.mp hr
  rw [← h0] at hr_norm
  have hzero : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      r.num.eval (Complex.I * (x : ℂ)) =
        r.denom.eval (Complex.I * (x : ℂ)) * expScaled ω (Complex.I * (x : ℂ)) := fun x hx ↦ by
    have hle := (imagUniformNorm_le_iff (g := fun z ↦ ratEval r z - expScaled ω z)
      (continuousOn_imag_sub' hr_pf ω)).mp hr_norm.le x hx
    have hsub0 : ratEval r (Complex.I * (x : ℂ)) - expScaled ω (Complex.I * (x : ℂ)) = 0 :=
      norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
    have hden := isPoleFreeOn_iff.mp hr_pf (Complex.I * (x : ℂ))
      (mem_imagUnitIcc_iff.mpr ⟨x, hx, rfl⟩)
    rw [ratEval_eq_eval_div, sub_eq_zero, div_eq_iff hden] at hsub0
    exact hsub0.trans (mul_comm _ _)
  set r' := ratScale (ω : ℂ)⁻¹ r
  have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
  set N : ℂ[X] := r'.num; set D : ℂ[X] := r'.denom
  have han_N : AnalyticOnNhd ℂ (fun z : ℂ ↦ N.eval z) Set.univ := AnalyticOnNhd.eval_polynomial N
  have han_Dexp : AnalyticOnNhd ℂ (fun z : ℂ ↦ D.eval z * Complex.exp z) Set.univ :=
    (AnalyticOnNhd.eval_polynomial D).mul analyticOnNhd_cexp
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), N.eval z = D.eval z * Complex.exp z := by
    rw [Filter.frequently_iff]; intro U hU
    rcases mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hU with ⟨V, hV, hV_sub⟩
    rcases Metric.mem_nhds_iff.mp hV with ⟨ε, hε, hball⟩
    set δ := min (ε / 2) ω
    have hδ : 0 < δ := lt_min (half_pos hε) hω
    set z : ℂ := Complex.I * (δ : ℂ)
    have hz_ne : z ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hδ.ne')
    refine ⟨z, hV_sub ⟨hball (by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hδ.le]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)), hz_ne⟩, ?_⟩
    set x : ℝ := δ / ω
    have hx : x ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨le_trans (by norm_num) (div_nonneg hδ.le hω.le), (div_le_one hω).mpr (min_le_right _ _)⟩
    have hzx : (ω : ℂ)⁻¹ * z = Complex.I * (x : ℂ) := by dsimp [z, x]; push_cast; ring
    have hden_ne : D.eval z ≠ 0 := fun h0 ↦ by
      have h := (denom_ratScale_eval_eq_zero_iff (inv_ne_zero hωc) r z).mp h0
      rw [hzx] at h
      exact isPoleFreeOn_iff.mp hr_pf (Complex.I * (x : ℂ)) (mem_imagUnitIcc_iff.mpr ⟨x, hx, rfl⟩) h
    have hrat_eq : N.eval z / D.eval z = Complex.exp z := by
      have hr' : ratEval r' z = N.eval z / D.eval z := ratEval_eq_eval_div r' z
      have hden_r := isPoleFreeOn_iff.mp hr_pf (Complex.I * (x : ℂ))
        (mem_imagUnitIcc_iff.mpr ⟨x, hx, rfl⟩)
      rw [← hr', ratEval_ratScale (inv_ne_zero hωc), hzx, ratEval_eq_eval_div, hzero x hx,
        mul_comm, mul_div_cancel_right₀ _ hden_r, expScaled_apply]
      congr 1; dsimp [x, z]; push_cast; field_simp [hωc]
    rw [mul_comm]; exact (div_eq_iff hden_ne).mp hrat_eq
  have heq_all : ∀ z : ℂ, N.eval z = D.eval z * Complex.exp z :=
    congrFun (han_N.eq_of_frequently_eq han_Dexp hfreq)
  have hD_ne : D ≠ 0 := r'.denom_ne_zero
  have htend_N : Filter.Tendsto (fun t : ℝ ↦ ‖N.eval (t : ℂ)‖ / t ^ N.natDegree)
      Filter.atTop (𝓝 ‖N.leadingCoeff‖) := by
    have h := (poly_eval_div_tpow_tendsto_leadingCoeff N).norm
    refine h.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le]
  have htend_D : Filter.Tendsto (fun t : ℝ ↦ ‖D.eval (t : ℂ)‖ / t ^ D.natDegree)
      Filter.atTop (𝓝 ‖D.leadingCoeff‖) := by
    have h := (poly_eval_div_tpow_tendsto_leadingCoeff D).norm
    refine h.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le]
  have hcontra : Filter.Tendsto
      (fun t : ℝ ↦ (‖D.eval (t : ℂ)‖ / t ^ D.natDegree) *
        (Real.exp t * t ^ D.natDegree / t ^ N.natDegree))
      Filter.atTop (𝓝 ‖N.leadingCoeff‖) := by
    refine htend_N.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    have h1 : ‖N.eval (t : ℂ)‖ = ‖D.eval (t : ℂ)‖ * Real.exp t := by
      have h := congrArg norm (heq_all (t : ℂ))
      rw [norm_mul, ← Complex.ofReal_exp, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos t).le] at h
      exact h
    rw [h1]; field_simp [pow_ne_zero _ ht.ne']
  have hprod_atTop : Filter.Tendsto
      (fun t : ℝ ↦ Real.exp t * t ^ D.natDegree / t ^ N.natDegree) Filter.atTop Filter.atTop := by
    have hev : ∀ᶠ t : ℝ in Filter.atTop,
        Real.exp t / t ^ N.natDegree ≤ Real.exp t * t ^ D.natDegree / t ^ N.natDegree := by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht
      have hmul : Real.exp t ≤ Real.exp t * t ^ D.natDegree :=
        le_mul_of_one_le_right (Real.exp_pos t).le (one_le_pow₀ ht)
      exact div_le_div_of_nonneg_right hmul (pow_nonneg (zero_le_one.trans ht) _)
    exact Filter.tendsto_atTop_mono' Filter.atTop hev (Real.tendsto_exp_div_pow_atTop N.natDegree)
  have htot : Filter.Tendsto
      (fun t : ℝ ↦ (‖D.eval (t : ℂ)‖ / t ^ D.natDegree) *
        (Real.exp t * t ^ D.natDegree / t ^ N.natDegree)) Filter.atTop Filter.atTop :=
    Filter.Tendsto.pos_mul_atTop (norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hD_ne))
      htend_D hprod_atTop
  exact htot.not_tendsto (disjoint_nhds_atTop _).symm hcontra

/-- Strict positivity $E_{n,\omega}^u > 0$ for every frequency $\omega > 0$. -/
theorem unitaryError_pos_of_pos (n : ℕ) {ω : ℝ} (hω : 0 < ω) :
    0 < unitaryError n ω :=
  lt_of_lt_of_le (chebyshevError_pos_of_pos n hω) (chebyshevError_le_unitaryError n ω)

end Papers.arxiv_2410_06903
