module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qihao Zhou, Haishan Ye, Luo Luo,
   "Near-Optimal Distributed Minimax Optimization under the Second-Order Similarity",
   arXiv:2405.16126, https://arxiv.org/abs/2405.16126. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16126.Basic
public import Papers.arxiv_2405_16126.OptimalityCriteria
public import Papers.arxiv_2405_16126.SVOGSAlgorithm

import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Formalization Notes 1–2 Counterexamples (SVOGS Algorithm)

Machine-checked counterexamples on canonical carriers for verified SVOGS edge-case discrepancies
(Notes 1–2: `erratum1`, `erratum2`) in `main.tex`
(`arXiv:2405.16126`). The intended-domain joint non-vacuity witnesses live in
`Papers.arxiv_2405_16126.NonVacuityWitnesses`.

## Main declarations

- `Papers.arxiv_2405_16126.erratum1_snapshot_alignment_counterexample`: refutes `main.tex`
  L999/L1116 and Lemma 1's literal `lyapunovOriginal` under Algorithm 1's snapshot update
  $w^{k+1} = z^{k+1}$ (`main.tex` L338, L445, L999, L1116).
- `Papers.arxiv_2405_16126.erratum2_cc_subproblem_tolerance_counterexample`: refutes the
  linear subproblem error bound from squared tolerance (`main.tex` L456, L474, L1040).

## Source correspondence

Anchored to `main.tex` (`arXiv:2405.16126`) and documented in
`Papers/arxiv_2405_16126/README.md` (`## Formalization Notes`).

## Formalization notes

All statements verified on canonical carriers under standard Lean axioms.
-/

public section

open Filter Set Topology Finset
open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2405_16126

/-! ### Shared Quadratic Saddle Helpers -/

section QuadHelpers

private noncomputable def quadSaddleObj (a b : ℝ) (z : SaddleSpace ℝ ℝ) : ℝ :=
  a * z.fst * z.snd + (b / 2) * z.fst ^ 2 - (b / 2) * z.snd ^ 2

private lemma quadSaddleObj_hasGradientAt (a b x y : ℝ) :
    HasGradientAt (quadSaddleObj a b) (mkZ (a * y + b * x) (a * x - b * y)) (mkZ x y) := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc; rw [Metric.eventually_nhds_iff]
  refine ⟨c / (|a| + |b| + 1), by positivity, fun h hh ↦ ?_⟩
  rw [dist_zero_right] at hh
  have hrem : quadSaddleObj a b (mkZ x y + h) - quadSaddleObj a b (mkZ x y) -
      InnerProductSpace.toDual ℝ (SaddleSpace ℝ ℝ) (mkZ (a * y + b * x) (a * x - b * y)) h =
      a * h.fst * h.snd + (b / 2) * (h.fst ^ 2 - h.snd ^ 2) := by
    simp only [InnerProductSpace.toDual_apply_apply, inner_eq, mkZ_fst, mkZ_snd,
      RCLike.inner_apply, conj_trivial, quadSaddleObj]
    change (a * (x + h.fst) * (y + h.snd) + (b / 2) * (x + h.fst) ^ 2 -
        (b / 2) * (y + h.snd) ^ 2) - (a * x * y + (b / 2) * x ^ 2 - (b / 2) * y ^ 2) -
      (h.fst * (a * y + b * x) + h.snd * (a * x - b * y)) = _
    ring
  rw [hrem, Real.norm_eq_abs]
  have hnorm : ‖h‖ ^ 2 = h.fst ^ 2 + h.snd ^ 2 := by
    rw [norm_sq_eq h, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  have hf_le : |h.fst| ≤ ‖h‖ := by nlinarith [norm_nonneg h, sq_nonneg h.snd, sq_abs h.fst]
  have hs_le : |h.snd| ≤ ‖h‖ := by nlinarith [norm_nonneg h, sq_nonneg h.fst, sq_abs h.snd]
  have h1 : |a * h.fst * h.snd| ≤ |a| * ‖h‖ ^ 2 := by
    rw [abs_mul, abs_mul]
    calc |a| * |h.fst| * |h.snd| ≤ |a| * ‖h‖ * ‖h‖ := by gcongr
      _ = |a| * ‖h‖ ^ 2 := by ring
  have h2 : |(b / 2) * (h.fst ^ 2 - h.snd ^ 2)| ≤ |b| * ‖h‖ ^ 2 := by
    rw [abs_mul, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hdiff : |h.fst ^ 2 - h.snd ^ 2| ≤ ‖h‖ ^ 2 :=
      abs_le.mpr ⟨by nlinarith [sq_nonneg h.fst], by nlinarith [sq_nonneg h.snd]⟩
    nlinarith [abs_nonneg b]
  have h3 : (|a| + |b|) * ‖h‖ ^ 2 ≤ c * ‖h‖ := by
    have hbound : (|a| + |b| + 1) * ‖h‖ ≤ c := ((lt_div_iff₀' (by positivity)).mp hh).le
    nlinarith [norm_nonneg h]
  linarith [abs_add_le (a * h.fst * h.snd) ((b / 2) * (h.fst ^ 2 - h.snd ^ 2))]

private lemma quadSaddleObj_canonicalSaddleOp (a b : ℝ) (z : SaddleSpace ℝ ℝ) :
    canonicalSaddleOp (quadSaddleObj a b) z =
      mkZ (a * z.snd + b * z.fst) (-a * z.fst + b * z.snd) := by
  have hg := (quadSaddleObj_hasGradientAt a b z.fst z.snd).gradient
  rw [mkZ_eta] at hg
  rw [canonicalSaddleOp_def, hg, signFlip_def]
  apply saddleSpace_ext
  · simp
  · simp; ring

private noncomputable def quadGradCLM (a b : ℝ) : SaddleSpace ℝ ℝ →L[ℝ] SaddleSpace ℝ ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun h ↦ mkZ (a * h.snd + b * h.fst) (a * h.fst - b * h.snd)
      map_add' := fun u v ↦ saddleSpace_ext (by simp [mkZ_fst]; ring) (by simp [mkZ_snd]; ring)
      map_smul' := fun c u ↦ saddleSpace_ext (by simp [mkZ_fst]; ring) (by simp [mkZ_snd]; ring) }

private lemma quadGradCLM_norm_le (a b : ℝ) : ‖quadGradCLM a b‖ ≤ |a| + |b| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (abs_nonneg a) (abs_nonneg b)) fun h ↦ ?_
  have h1 : ‖mkZ (a * h.snd) (a * h.fst)‖ ≤ |a| * ‖h‖ := by
    have hsq : ‖mkZ (a * h.snd) (a * h.fst)‖ ^ 2 ≤ (|a| * ‖h‖) ^ 2 := by
      rw [norm_mkZ_sq, mul_pow, norm_sq_eq h]; simp only [Real.norm_eq_abs, sq_abs]
      ring_nf; exact le_rfl
    nlinarith [norm_nonneg (mkZ (a * h.snd) (a * h.fst)), mul_nonneg (abs_nonneg a) (norm_nonneg h)]
  have h2 : ‖mkZ (b * h.fst) (-b * h.snd)‖ ≤ |b| * ‖h‖ := by
    have hsq : ‖mkZ (b * h.fst) (-b * h.snd)‖ ^ 2 ≤ (|b| * ‖h‖) ^ 2 := by
      rw [norm_mkZ_sq, mul_pow, norm_sq_eq h]; simp only [Real.norm_eq_abs, sq_abs]
      ring_nf; exact le_rfl
    have hnn : 0 ≤ |b| * ‖h‖ := mul_nonneg (abs_nonneg b) (norm_nonneg h)
    nlinarith [norm_nonneg (mkZ (b * h.fst) (-b * h.snd))]
  have heq : quadGradCLM a b h = mkZ (a * h.snd) (a * h.fst) + mkZ (b * h.fst) (-b * h.snd) := by
    apply saddleSpace_ext
    · simp [quadGradCLM]
    · simp [quadGradCLM]; ring
  rw [heq]; exact le_trans (norm_add_le _ _) (by linarith)

private lemma quadSaddleObj_hessianOp (a b : ℝ) (z : SaddleSpace ℝ ℝ) :
    hessianOp (quadSaddleObj a b) z = quadGradCLM a b := by
  have hg : gradient (quadSaddleObj a b) = fun w ↦ quadGradCLM a b w := funext fun w ↦ by
    have h := (quadSaddleObj_hasGradientAt a b w.fst w.snd).gradient; rwa [mkZ_eta] at h
  rw [hessianOp_def, hg]; exact (quadGradCLM a b).hasFDerivAt.fderiv

private lemma quadSaddleObj_isSmoothOp {a b L : ℝ} (hL : |a| + |b| ≤ L) :
    IsSmoothOp (canonicalSaddleOp (quadSaddleObj a b)) L := fun z₁ z₂ ↦ by
  rw [quadSaddleObj_canonicalSaddleOp, quadSaddleObj_canonicalSaddleOp, mkZ_sub]
  have hsq_eq : ‖mkZ (a * z₁.snd + b * z₁.fst - (a * z₂.snd + b * z₂.fst))
      (-a * z₁.fst + b * z₁.snd - (-a * z₂.fst + b * z₂.snd))‖ ^ 2 =
      (a ^ 2 + b ^ 2) * ‖z₁ - z₂‖ ^ 2 := by
    rw [norm_mkZ_sq, norm_sq_eq (z₁ - z₂)]; simp only [Real.norm_eq_abs, sq_abs]
    change (a * z₁.snd + b * z₁.fst - (a * z₂.snd + b * z₂.fst)) ^ 2 +
        (-a * z₁.fst + b * z₁.snd - (-a * z₂.fst + b * z₂.snd)) ^ 2 =
      (a ^ 2 + b ^ 2) * ((z₁.fst - z₂.fst) ^ 2 + (z₁.snd - z₂.snd) ^ 2)
    ring
  have hab : a ^ 2 + b ^ 2 ≤ (|a| + |b|) ^ 2 := by
    rw [add_sq, sq_abs, sq_abs]; linarith [mul_nonneg (abs_nonneg a) (abs_nonneg b)]
  have hsq : ‖mkZ (a * z₁.snd + b * z₁.fst - (a * z₂.snd + b * z₂.fst))
      (-a * z₁.fst + b * z₁.snd - (-a * z₂.fst + b * z₂.snd))‖ ^ 2 ≤
      ((|a| + |b|) * ‖z₁ - z₂‖) ^ 2 := by
    rw [hsq_eq, mul_pow]; exact mul_le_mul_of_nonneg_right hab (sq_nonneg _)
  have h1 : ‖mkZ (a * z₁.snd + b * z₁.fst - (a * z₂.snd + b * z₂.fst))
      (-a * z₁.fst + b * z₁.snd - (-a * z₂.fst + b * z₂.snd))‖ ≤ (|a| + |b|) * ‖z₁ - z₂‖ := by
    nlinarith [norm_nonneg (mkZ (a * z₁.snd + b * z₁.fst - (a * z₂.snd + b * z₂.fst))
      (-a * z₁.fst + b * z₁.snd - (-a * z₂.fst + b * z₂.snd))),
      mul_nonneg (add_nonneg (abs_nonneg a) (abs_nonneg b)) (norm_nonneg (z₁ - z₂))]
  exact le_trans h1 (mul_le_mul_of_nonneg_right hL (norm_nonneg _))

private lemma quadSaddleObj_isStronglyConvexConcave (a b : ℝ) :
    IsStronglyConvexConcave (quadSaddleObj a b) (canonicalSaddleOp (quadSaddleObj a b)) b := by
  refine ⟨fun x x' y ↦ ?_, fun x y y' ↦ ?_⟩
  · simp only [quadSaddleObj_canonicalSaddleOp, mkZ_fst, mkZ_snd, RCLike.inner_apply, conj_trivial,
      Real.norm_eq_abs, sq_abs, quadSaddleObj]
    linarith [show a * x * y + b / 2 * x ^ 2 - b / 2 * y ^ 2 =
      (a * x' * y + b / 2 * x' ^ 2 - b / 2 * y ^ 2) + (x - x') * (a * y + b * x') +
        b / 2 * (x - x') ^ 2 by ring]
  · simp only [quadSaddleObj_canonicalSaddleOp, mkZ_fst, mkZ_snd, RCLike.inner_apply, conj_trivial,
      Real.norm_eq_abs, sq_abs, quadSaddleObj]
    linarith [show a * x * y + b / 2 * x ^ 2 - b / 2 * y ^ 2 =
      (a * x * y' + b / 2 * x ^ 2 - b / 2 * y' ^ 2) - (y - y') * (-a * x + b * y') -
        b / 2 * (y - y') ^ 2 by ring]

private lemma quadSaddleObj_two_isSecondOrderSimilar {a₀ a₁ b δ : ℝ}
    (h0 : |a₀ - (a₀ + a₁) / 2| ≤ δ) (h1 : |a₁ - (a₀ + a₁) / 2| ≤ δ) :
    IsSecondOrderSimilar (fun i : Fin 2 ↦ quadSaddleObj (if i = 0 then a₀ else a₁) b) δ := by
  let f : Fin 2 → SaddleSpace ℝ ℝ → ℝ := fun i ↦ quadSaddleObj (if i = 0 then a₀ else a₁) b
  refine ⟨fun i w ↦ ?_, fun i w ↦ ?_, fun i z ↦ ?_⟩
  · simpa only [mkZ_eta] using (quadSaddleObj_hasGradientAt _ b w.fst w.snd).differentiableAt
  · have hg : gradient (f i) = fun u ↦ quadGradCLM (if i = 0 then a₀ else a₁) b u :=
      funext fun u ↦ by
        have h := (quadSaddleObj_hasGradientAt (if i = 0 then a₀ else a₁) b u.fst u.snd).gradient
        rwa [mkZ_eta] at h
    rw [hg]; exact (quadGradCLM _ b).differentiableAt (x := w)
  · have havg : avgObjective f = quadSaddleObj ((a₀ + a₁) / 2) b := by
      funext w; simp only [avgObjective_def, Fin.sum_univ_two, f, quadSaddleObj]; norm_num; ring
    rw [havg, quadSaddleObj_hessianOp, quadSaddleObj_hessianOp]
    have hdiff : quadGradCLM (if i = 0 then a₀ else a₁) b - quadGradCLM ((a₀ + a₁) / 2) b =
        quadGradCLM ((if i = 0 then a₀ else a₁) - (a₀ + a₁) / 2) 0 := by
      apply ContinuousLinearMap.ext; intro h; apply saddleSpace_ext
      · simp [quadGradCLM]; split_ifs <;> ring
      · simp [quadGradCLM]; split_ifs <;> ring
    rw [hdiff]
    have hle := quadGradCLM_norm_le ((if i = 0 then a₀ else a₁) - (a₀ + a₁) / 2) 0
    rw [abs_zero, add_zero] at hle
    fin_cases i <;> [exact le_trans hle h0; exact le_trans hle h1]

end QuadHelpers

/-! ### Compiling Counterexamples for Formalization Notes 1–3 -/

section Errata1To3

/-- **Note 1 Counterexample** (Lemma 1 `\label{lem:convergenceLya}`, `main.tex` L338, L445,
L999, L1116):
(1) on $n = 2$ with $f_0(x, y) = -x y + \frac{1}{2}x^2 - \frac{1}{2}y^2$ and
$f_1(x, y) = x y + \frac{1}{2}x^2 - \frac{1}{2}y^2$ ($L = 2, \delta = 1, \mu = 1, z^* = 0$), the
functions satisfy `IsSmoothOp`, `IsStronglyConvexConcave`, and `IsSecondOrderSimilar`;
(2) starting from Algorithm 1's literal initialization $z^0 = w^0 = z^{-1} = w^{-1} = (1, 0)$ with
$\eta = 1/32$, the exact subproblem iterate $z^1 = u^0$ satisfies $\|z^1\|^2 < \|z^0\|^2$, so under
Algorithm 1's literal snapshot rule $w^1 = z^1$ w.p. $p$ and $w^0$ w.p. $1 - p$ (`main.tex` L338),
for every $p > 0$,
$\mathbb{E}[\|w^1 - z^*\|^2] = p\|z^1\|^2 + (1 - p)\|w^0\|^2 < p\|z^0\|^2 + (1 - p)\|w^0\|^2$,
directly falsifying `main.tex` L999 and showing $\mathbb{E}[e_2(0, 0)] \ne 0$ (`main.tex` L1116);
and (3) on the $1$-smooth convex-concave ($\mu = 0$) $1$-second-order-similar problem
$f_0(x, y) = -xy$, $f_1(x, y) = xy$ with $\eta = 1/32, \gamma = p = 1/8, b = 1$ at state
$(z^k, z^{k-1}, w^{k-1}, w^k) = ((4/5, 0), (4/5, 0), (1, 0), (1, 0))$, the exact one-step
stochastic expectation over the uniform mini-batch $S \in \mathrm{Fin}\ 1 \to \mathrm{Fin}\ 2$
(`svogsDelta`) and random snapshot $w^{k+1} \in \{u(S), w^k\}$ strictly increases the literal
Lyapunov potential `lyapunovOriginal` (`\label{eq:Lyapunov}`, L446), violating Lemma 1. -/
theorem erratum1_snapshot_alignment_counterexample :
    let f : Fin 2 → SaddleSpace ℝ ℝ → ℝ := fun i z ↦
      (if i = 0 then (-1 : ℝ) else 1) * z.fst * z.snd + (1 / 2 : ℝ) * z.fst ^ 2 -
        (1 / 2 : ℝ) * z.snd ^ 2
    let F : Fin 2 → SaddleSpace ℝ ℝ → SaddleSpace ℝ ℝ := fun i ↦ canonicalSaddleOp (f i)
    let f₀ : Fin 2 → SaddleSpace ℝ ℝ → ℝ := fun i z ↦
      (if i = 0 then (-1 : ℝ) else 1) * z.fst * z.snd
    let F₀ : Fin 2 → SaddleSpace ℝ ℝ → SaddleSpace ℝ ℝ := fun i ↦ canonicalSaddleOp (f₀ i)
    (∀ i, IsSmoothOp (F i) 2) ∧
    IsStronglyConvexConcave (avgObjective f) (avgOp F) 1 ∧
    IsSecondOrderSimilar f 1 ∧
    (let η : ℝ := 1 / 32
     let G := avgDiffOp (by norm_num : 0 < 2) F
     let z₀ : SaddleSpace ℝ ℝ := mkZ 1 0
     let v := z₀ - η • G z₀
     let c : ℝ := 1 + η
     let D : ℝ := c ^ 2 + η ^ 2
     let z₁ : SaddleSpace ℝ ℝ := mkZ ((c * v.fst + η * v.snd) / D) ((-η * v.fst + c * v.snd) / D)
     (∀ z ∈ Set.univ, 0 ≤ inner ℝ (η • F ⟨0, by norm_num⟩ z₁ + z₁ - v) (z - z₁)) ∧
     ∀ p : ℝ, 0 < p →
       p * ‖z₁ - 0‖ ^ 2 + (1 - p) * ‖z₀ - 0‖ ^ 2 <
         p * ‖z₀ - 0‖ ^ 2 + (1 - p) * ‖z₀ - 0‖ ^ 2) ∧
    (let η : ℝ := 1 / 32; let γ : ℝ := 1 / 8; let p : ℝ := 1 / 8
     let G₀ := avgDiffOp (by norm_num : 0 < 2) F₀
     let z₀ : SaddleSpace ℝ ℝ := mkZ (4 / 5) 0
     let w₀ : SaddleSpace ℝ ℝ := mkZ 1 0
     let zBar := (1 - γ) • z₀ + γ • w₀
     let v : (Fin 1 → Fin 2) → SaddleSpace ℝ ℝ := fun S ↦
       zBar - η • svogsDelta (by norm_num : 0 < 2) F₀ 1 z₀ z₀ w₀ S
     let D : ℝ := 1 + η ^ 2
     let u : (Fin 1 → Fin 2) → SaddleSpace ℝ ℝ := fun S ↦
       mkZ (((v S).fst + η * (v S).snd) / D) ((-η * (v S).fst + (v S).snd) / D)
     (∀ i, IsSmoothOp (F₀ i) 1) ∧
     IsConvexConcave (avgObjective f₀) (avgOp F₀) ∧
     IsSecondOrderSimilar f₀ 1 ∧
     (∀ S z, z ∈ Set.univ → 0 ≤ inner ℝ (η • F₀ ⟨0, by norm_num⟩ (u S) + u S - v S) (z - u S)) ∧
     lyapunovOriginal G₀ η 0 γ p 0 z₀ z₀ w₀ w₀ <
       uniformBatchExp (n := 2) (b := 1) fun S ↦
         p * lyapunovOriginal G₀ η 0 γ p 0 (u S) z₀ w₀ (u S) +
         (1 - p) * lyapunovOriginal G₀ η 0 γ p 0 (u S) z₀ w₀ w₀) := by
  intro f F f₀ F₀
  have hf_eq : f = fun i ↦ quadSaddleObj (if i = 0 then -1 else 1) 1 := rfl
  have hf0_eq : f₀ = fun i ↦ quadSaddleObj (if i = 0 then -1 else 1) 0 := by
    funext i z; simp only [f₀, quadSaddleObj]; ring
  have havg_eq : avgObjective f = quadSaddleObj 0 1 := by
    funext z; simp only [avgObjective_def, Fin.sum_univ_two, f, quadSaddleObj]; norm_num; ring
  have havgF_eq : avgOp F = canonicalSaddleOp (quadSaddleObj 0 1) := by
    funext z; simp only [avgOp_def, Fin.sum_univ_two, F, hf_eq, quadSaddleObj_canonicalSaddleOp]
    apply saddleSpace_ext <;> (change (2 : ℝ)⁻¹ * _ = _; simp; ring)
  have havg0_eq : avgObjective f₀ = quadSaddleObj 0 0 := by
    funext z; simp only [avgObjective_def, Fin.sum_univ_two, hf0_eq, quadSaddleObj]; norm_num
  have havgF0_eq : avgOp F₀ = canonicalSaddleOp (quadSaddleObj 0 0) := by
    funext z; simp only [avgOp_def, Fin.sum_univ_two, F₀, hf0_eq, quadSaddleObj_canonicalSaddleOp]
    apply saddleSpace_ext <;> (change (2 : ℝ)⁻¹ * _ = _; simp)
  refine ⟨fun i ↦ by
      change IsSmoothOp (canonicalSaddleOp (f i)) 2
      rw [hf_eq]; exact quadSaddleObj_isSmoothOp (by fin_cases i <;> norm_num),
    by rw [havg_eq, havgF_eq]; exact quadSaddleObj_isStronglyConvexConcave 0 1,
    by rw [hf_eq]; exact quadSaddleObj_two_isSecondOrderSimilar (by norm_num) (by norm_num),
    ?_, ?_⟩
  · intro η G z₀ v c D z₁
    have hG_eq : ∀ z : SaddleSpace ℝ ℝ, G z = mkZ z.snd (-z.fst) := fun z ↦ by
      simp only [G, avgDiffOp_def, avgOp_def, Fin.sum_univ_two, F, hf_eq,
        quadSaddleObj_canonicalSaddleOp]
      apply saddleSpace_ext <;> (simp; ring)
    have hsol : η • F ⟨0, by norm_num⟩ z₁ + z₁ - v = 0 := by
      have h0 : F ⟨0, by norm_num⟩ z₁ = mkZ (-z₁.snd + z₁.fst) (z₁.fst + z₁.snd) := by
        simp only [F, hf_eq, Fin.isValue, quadSaddleObj_canonicalSaddleOp]
        apply saddleSpace_ext <;> simp
      rw [h0]; apply saddleSpace_ext <;>
      · first
          | change η * (-z₁.snd + z₁.fst) + z₁.fst - v.fst = 0
          | change η * (z₁.fst + z₁.snd) + z₁.snd - v.snd = 0
        simp only [z₁, v, hG_eq, c, D, η, z₀, mkZ_fst, mkZ_snd, mkZ_sub, mkZ_smul, smul_eq_mul]
        norm_num
    refine ⟨fun z _ ↦ by rw [hsol, inner_zero_left], fun p hp ↦ ?_⟩
    have hlt : ‖z₁ - 0‖ ^ 2 < ‖z₀ - 0‖ ^ 2 := by
      simp only [sub_zero, norm_sq_eq, z₁, v, hG_eq, c, D, η, z₀, mkZ_fst, mkZ_snd, mkZ_sub,
        mkZ_smul, smul_eq_mul, Real.norm_eq_abs, sq_abs]
      norm_num
    nlinarith
  · intro η γ p G₀ z₀ w₀ zBar v D u
    have hG0_eq : ∀ z : SaddleSpace ℝ ℝ, G₀ z = mkZ z.snd (-z.fst) := fun z ↦ by
      simp only [G₀, avgDiffOp_def, avgOp_def, Fin.sum_univ_two, F₀, hf0_eq,
        quadSaddleObj_canonicalSaddleOp]
      apply saddleSpace_ext <;> simp
    have hF0_0 : ∀ z : SaddleSpace ℝ ℝ, F₀ 0 z = mkZ (-z.snd) z.fst := fun z ↦ by
      simp [F₀, hf0_eq, quadSaddleObj_canonicalSaddleOp]
    have hF0_1 : ∀ z : SaddleSpace ℝ ℝ, F₀ 1 z = mkZ z.snd (-z.fst) := fun z ↦ by
      simp [F₀, hf0_eq, quadSaddleObj_canonicalSaddleOp]
    have hdelta : ∀ S : Fin 1 → Fin 2,
        svogsDelta (by norm_num : 0 < 2) F₀ 1 z₀ z₀ w₀ S =
          if S 0 = 0 then mkZ 0 (-1) else mkZ 0 (-3 / 5) := fun S ↦ by
      rw [svogsDelta_def]
      simp only [one_smul, batchAvg_def, diffOp_def, Fin.sum_univ_one, Nat.cast_one, inv_one,
        sub_self, add_zero, avgDiffOp_def, avgOp_def, Fin.sum_univ_two]
      have hcases : S 0 = 0 ∨ S 0 = 1 := by
        have hlt := (S 0).isLt
        rcases eq_or_ne (S 0).val 0 with h0 | h1
        · left; exact Fin.ext h0
        · right; exact Fin.ext (by omega)
      rcases hcases with hS0 | hS1
      · simp only [hS0, ↓reduceIte, Fin.zero_eta, hF0_0, hF0_1, z₀, w₀]
        apply saddleSpace_ext <;> simp
      · simp only [hS1, one_ne_zero, ↓reduceIte, Fin.zero_eta, hF0_0, hF0_1, z₀, w₀]
        apply saddleSpace_ext
        · simp
        · simp; norm_num
    have hsol : ∀ S : Fin 1 → Fin 2, η • F₀ ⟨0, by norm_num⟩ (u S) + u S - v S = 0 := fun S ↦ by
      change η • F₀ 0 (u S) + u S - v S = 0
      rw [hF0_0]; apply saddleSpace_ext <;>
      · first
          | change η * (-(u S).snd) + (u S).fst - (v S).fst = 0
          | change η * (u S).fst + (u S).snd - (v S).snd = 0
        simp only [u, v, hdelta, zBar, D, η, γ, z₀, w₀, mkZ_fst, mkZ_snd, mkZ_add,
          mkZ_smul, smul_eq_mul]
        split_ifs <;> norm_num
    refine ⟨fun i ↦ by
        change IsSmoothOp (canonicalSaddleOp (f₀ i)) 1
        rw [hf0_eq]; exact quadSaddleObj_isSmoothOp (by fin_cases i <;> norm_num),
      by
        rw [havg0_eq, havgF0_eq]
        exact IsStronglyConvexConcave.isConvexConcave le_rfl
          (quadSaddleObj_isStronglyConvexConcave 0 0),
      by rw [hf0_eq]; exact quadSaddleObj_two_isSecondOrderSimilar (by norm_num) (by norm_num),
      fun S z _ ↦ by rw [hsol S, inner_zero_left], ?_⟩
    rw [uniformBatchExp_def]
    have hsum : ∑ S : Fin 1 → Fin 2,
        (p * lyapunovOriginal G₀ η 0 γ p 0 (u S) z₀ w₀ (u S) +
          (1 - p) * lyapunovOriginal G₀ η 0 γ p 0 (u S) z₀ w₀ w₀) =
        (p * lyapunovOriginal G₀ η 0 γ p 0 (u (fun _ ↦ 0)) z₀ w₀ (u (fun _ ↦ 0)) +
          (1 - p) * lyapunovOriginal G₀ η 0 γ p 0 (u (fun _ ↦ 0)) z₀ w₀ w₀) +
        (p * lyapunovOriginal G₀ η 0 γ p 0 (u (fun _ ↦ 1)) z₀ w₀ (u (fun _ ↦ 1)) +
          (1 - p) * lyapunovOriginal G₀ η 0 γ p 0 (u (fun _ ↦ 1)) z₀ w₀ w₀) := by
      have hequiv : (Finset.univ : Finset (Fin 1 → Fin 2)) = {fun _ ↦ 0, fun _ ↦ 1} := by
        ext S; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        have hcases : S 0 = 0 ∨ S 0 = 1 := by
          have hlt := (S 0).isLt
          rcases eq_or_ne (S 0).val 0 with h0 | h1
          · left; exact Fin.ext h0
          · right; exact Fin.ext (by omega)
        rcases hcases with hS0 | hS1
        · left; funext i; rw [Subsingleton.elim i 0, hS0]
        · right; funext i; rw [Subsingleton.elim i 0, hS1]
      rw [hequiv, Finset.sum_pair (fun h ↦ by
        have h0 := congrFun h 0; simp at h0)]
    rw [hsum]
    simp only [lyapunovOriginal_def, hG0_eq, inner_eq, norm_sq_eq, sub_zero, u, v, hdelta,
      Fin.isValue, ↓reduceIte, one_ne_zero, zBar, D, η, γ, p, z₀, w₀, mkZ_sub, mkZ_add, mkZ_smul,
      mkZ_fst, mkZ_snd, smul_eq_mul, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
    norm_num

/-- **Note 2 Counterexample** (Lemma 1 L456 & Theorem 1 L474 / L1040): on $n = 1$,
$f_0(x, y) = x y$ on $\mathcal{X} = \mathcal{Y} = [-1, 1]$, for every $c > 1$, the exact
subproblem solution $\hat{u} = (0, 1)$ from $z = (1, 1)$ with $\eta = 1$ admits a feasible point
$u = (c^{-1/2}, 1)$ satisfying
$\|u - \hat{u}\|^2 \le c^{-1} \min\{\|\hat{u} - z\|, \|\hat{u} - z\|^2\}$
while strictly violating $\|u - \hat{u}\| \le c^{-1} \|\hat{u} - z\|$. -/
theorem erratum2_cc_subproblem_tolerance_counterexample :
    let Xset : Set ℝ := Set.Icc (-1 : ℝ) 1
    let Yset : Set ℝ := Set.Icc (-1 : ℝ) 1
    let f : Fin 1 → SaddleSpace ℝ ℝ → ℝ := fun _ z ↦ z.fst * z.snd
    let F : Fin 1 → SaddleSpace ℝ ℝ → SaddleSpace ℝ ℝ := fun i ↦ canonicalSaddleOp (f i)
    IsSmoothOp (F 0) 1 ∧ IsConvexConcave (f 0) (F 0) ∧ IsSecondOrderSimilar f 0 ∧
    ∀ c : ℝ, 1 < c →
      let z : SaddleSpace ℝ ℝ := mkZ 1 1
      let uHat : SaddleSpace ℝ ℝ := mkZ 0 1
      let u : SaddleSpace ℝ ℝ := mkZ (Real.sqrt c⁻¹) 1
      z ∈ prodConstraint Xset Yset ∧ uHat ∈ prodConstraint Xset Yset ∧
      u ∈ prodConstraint Xset Yset ∧
      (∀ w ∈ prodConstraint Xset Yset,
        0 ≤ inner ℝ ((1 : ℝ) • F 0 uHat + uHat - (z - (1 : ℝ) • 0)) (w - uHat)) ∧
      ‖u - uHat‖ ^ 2 ≤ c⁻¹ * min ‖uHat - z‖ (‖uHat - z‖ ^ 2) ∧
      c⁻¹ * ‖uHat - z‖ < ‖u - uHat‖ := by
  intro Xset Yset f F
  have hf_eq : f = fun _ ↦ quadSaddleObj 1 0 := by
    funext _ z; simp only [f, quadSaddleObj]; ring
  have hss : IsSecondOrderSimilar f 0 := by
    rw [hf_eq]; refine ⟨fun i w ↦ ?_, fun i w ↦ ?_, fun i z ↦ ?_⟩
    · simpa only [mkZ_eta] using (quadSaddleObj_hasGradientAt 1 0 w.fst w.snd).differentiableAt
    · have hg : gradient (quadSaddleObj 1 0) = fun u ↦ quadGradCLM 1 0 u := funext fun u ↦ by
        have h := (quadSaddleObj_hasGradientAt 1 0 u.fst u.snd).gradient; rwa [mkZ_eta] at h
      rw [hg]; exact (quadGradCLM 1 0).differentiableAt (x := w)
    · have havg : avgObjective (fun _ : Fin 1 ↦ quadSaddleObj 1 0) = quadSaddleObj 1 0 := by
        funext w; rw [avgObjective_def, Fin.sum_univ_one]; simp
      rw [havg, sub_self, norm_zero]
  refine ⟨by
      change IsSmoothOp (canonicalSaddleOp (f 0)) 1; rw [hf_eq]
      exact quadSaddleObj_isSmoothOp (by norm_num),
    by
      change IsConvexConcave (f 0) (canonicalSaddleOp (f 0)); rw [hf_eq]
      exact IsStronglyConvexConcave.isConvexConcave le_rfl
        (quadSaddleObj_isStronglyConvexConcave 1 0),
    hss, ?_⟩
  intro c hc z uHat u
  have hcinv_pos : 0 < c⁻¹ := inv_pos.mpr (by linarith)
  have hcinv_lt1 : c⁻¹ < 1 := inv_lt_one_of_one_lt₀ hc
  have hsqrt_lt1 : Real.sqrt c⁻¹ < 1 := by
    simpa using Real.sqrt_lt_sqrt hcinv_pos.le hcinv_lt1
  have hz_mem : z ∈ prodConstraint Xset Yset :=
    ⟨⟨by norm_num [z], by norm_num [z]⟩, ⟨by norm_num [z], by norm_num [z]⟩⟩
  have huHat_mem : uHat ∈ prodConstraint Xset Yset :=
    ⟨⟨by norm_num [uHat], by norm_num [uHat]⟩, ⟨by norm_num [uHat], by norm_num [uHat]⟩⟩
  have hu_mem : u ∈ prodConstraint Xset Yset :=
    ⟨⟨by simp only [u, mkZ_fst]; linarith [Real.sqrt_nonneg c⁻¹],
      by simp only [u, mkZ_fst]; exact hsqrt_lt1.le⟩,
      ⟨by norm_num [u], by norm_num [u]⟩⟩
  have hvi : ∀ w ∈ prodConstraint Xset Yset,
      0 ≤ inner ℝ ((1 : ℝ) • F 0 uHat + uHat - (z - (1 : ℝ) • 0)) (w - uHat) := fun w _ ↦ by
    have hLHS : (1 : ℝ) • F 0 uHat + uHat - (z - (1 : ℝ) • 0) = 0 := by
      apply saddleSpace_ext <;> simp [F, hf_eq, quadSaddleObj_canonicalSaddleOp, uHat, z]
    rw [hLHS, inner_zero_left]
  have hnorm_uz : ‖uHat - z‖ = 1 := by
    have hsq : ‖uHat - z‖ ^ 2 = 1 := by
      rw [norm_sq_eq]; simp [uHat, z]
    nlinarith [norm_nonneg (uHat - z)]
  have hnorm_uu : ‖u - uHat‖ = Real.sqrt c⁻¹ := by
    have hsq : ‖u - uHat‖ ^ 2 = (Real.sqrt c⁻¹) ^ 2 := by
      rw [norm_sq_eq]; simp [u, uHat]
    nlinarith [norm_nonneg (u - uHat), Real.sqrt_nonneg c⁻¹]
  have hlin_gt : c⁻¹ * ‖uHat - z‖ < ‖u - uHat‖ := by
    rw [hnorm_uz, hnorm_uu, mul_one]
    have hsq_lt : c⁻¹ ^ 2 < c⁻¹ := by nlinarith
    have h1 := Real.sqrt_lt_sqrt (sq_nonneg c⁻¹) hsq_lt
    rwa [Real.sqrt_sq hcinv_pos.le] at h1
  exact ⟨hz_mem, huHat_mem, hu_mem, hvi,
    by rw [hnorm_uz, hnorm_uu, Real.sq_sqrt hcinv_pos.le]; norm_num, hlin_gt⟩

end Errata1To3

end Papers.arxiv_2405_16126
