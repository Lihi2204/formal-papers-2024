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
public import Papers.arxiv_2405_16126.ComplexityBounds
public import Papers.arxiv_2405_16126.GradientMapping
public import Papers.arxiv_2405_16126.SVOGSAlgorithm

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Intended-Domain Joint Non-Vacuity Witnesses

Heterogeneous $n = 2$ distributed saddle-point witnesses on canonical `SaddleSpace ℝ ℝ` carriers
(`main.tex`, `arXiv:2405.16126`), instantiating the main
complexity and gradient-mapping theorems under `IsSecondOrderSimilar`:
- `Papers.arxiv_2405_16126.intended_domain_nonvacuity_cc`
- `Papers.arxiv_2405_16126.intended_domain_nonvacuity_scsc`
- `Papers.arxiv_2405_16126.intended_domain_nonvacuity_gradientMapping_cc`
- `Papers.arxiv_2405_16126.intended_domain_nonvacuity_scsc_constrained`
- `Papers.arxiv_2405_16126.intended_domain_nonvacuity_gradientMapping_scsc`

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

/-! ### Intended-Domain Joint Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- **Intended-Domain Joint Non-Vacuity Witness for Convex-Concave SVOGS
(Corollary 1 / Theorem 1)**:
explicit non-degenerate heterogeneous $n = 2$ distributed saddle-point problem with
$f_0(x, y) = \frac{3}{2} x y$, $f_1(x, y) = \frac{1}{2} x y$ ($f(x, y) = x y$, $f_0 \ne f_1$),
$Z = [-1, 1]^2$, $D = 2\sqrt{2}$, $L = 2$, $\delta = 1$, $\varepsilon = 1/10$, $z^* = (0, 0)$, and
$z_0 = (1/2, 1/2) \ne z^*$, directly instantiating the constructive Extragradient (`egIter`)
Corollary 1 `cor_complexity_svogs_cc_of_secondOrderSimilar`. -/
theorem intended_domain_nonvacuity_cc :
    let Xset : Set ℝ := Set.Icc (-1 : ℝ) 1
    let Yset : Set ℝ := Set.Icc (-1 : ℝ) 1
    let Z : Set (SaddleSpace ℝ ℝ) := prodConstraint Xset Yset
    let hX_ne : Xset.Nonempty := ⟨0, by norm_num, by norm_num⟩
    let hY_ne : Yset.Nonempty := ⟨0, by norm_num, by norm_num⟩
    let hZ_ne : Z.Nonempty := prodConstraint_nonempty hX_ne hY_ne
    let hZ_comp : IsComplete Z := (prodConstraint_isClosed isClosed_Icc isClosed_Icc).isComplete
    let hZ_conv : Convex ℝ Z := prodConstraint_convex (convex_Icc _ _) (convex_Icc _ _)
    let f_i : Fin 2 → SaddleSpace ℝ ℝ → ℝ := fun i z ↦
      (if i = 0 then (3 / 2 : ℝ) else 1 / 2) * z.fst * z.snd
    let F := fun i ↦ canonicalSaddleOp (f_i i)
    let D : ℝ := 2 * Real.sqrt 2; let L : ℝ := 2; let δ : ℝ := 1; let ε : ℝ := 1 / 10
    let zStar : SaddleSpace ℝ ℝ := 0; let z₀ : SaddleSpace ℝ ℝ := mkZ (1 / 2) (1 / 2)
    let b : ℕ := Nat.ceil (Real.sqrt ((2 : ℕ) : ℝ))
    let γ : ℝ := (Real.sqrt ((2 : ℕ) : ℝ) + 8)⁻¹; let p : ℝ := γ
    let η : ℝ := min (Real.sqrt (γ * (b : ℝ)) / (4 * δ)) (32 * δ)⁻¹
    let K : ℕ := Nat.ceil (20 * D ^ 2 / (ε * η))
    let F0max : ℝ := Finset.univ.sup' ⟨⟨0, by norm_num⟩, Finset.mem_univ _⟩ (fun i ↦ ‖F i z₀‖)
    let ζ : ℝ := ccTotalZeta η L δ γ D F0max ε
    let Tsub : ℕ := Nat.ceil (4 * (1 + η * L) * max 0 (Real.log (D ^ 2 / ζ)))
    let egSolver : SVOGSState ℝ ℝ → (Fin b → Fin 2) → SaddleSpace ℝ ℝ := fun st S ↦
      egIter Z hZ_ne hZ_comp hZ_conv (2 * (L + η⁻¹))⁻¹
        (svogsSubproblemOp (F ⟨0, by norm_num⟩) η (((1 - γ) • st.zCurr + γ • st.wCurr) -
          η • svogsDelta (by norm_num : 0 < 2) F 1 st.zCurr st.zPrev st.wPrev S))
        (GameTheory.hilbertProjection Z hZ_ne hZ_comp hZ_conv st.zCurr) Tsub
    f_i 0 ≠ f_i 1 ∧ z₀ ≠ zStar ∧
      svogsExp p (fun ω : SVOGSOutcome 2 b K ↦ dualityGap Xset Yset (avgObjective f_i)
          (((K : ℝ)⁻¹) • ∑ k : Fin K, egSolver (svogsTraj z₀ egSolver ω k.val k.isLt.le) (ω k).1))
        ≤ ε ∧ (K : ℝ) ≤ 640 * δ * D ^ 2 / ε + 1 ∧
      ((2 : ℕ) : ℝ) + (K : ℝ) * ((b : ℝ) * (1 - p) + ((2 : ℕ) : ℝ) * p) ≤
        ((2 : ℕ) : ℝ) + (640 * δ * D ^ 2 / ε + 1) * (2 * Real.sqrt ((2 : ℕ) : ℝ) + 1) ∧
      ((2 : ℕ) : ℝ) + (K : ℝ) * (((b : ℝ) * (1 - p) + ((2 : ℕ) : ℝ) * p) + 2 * (Tsub : ℝ)) ≤
        ((2 : ℕ) : ℝ) + (640 * δ * D ^ 2 / ε + 1) *
          (2 * Real.sqrt ((2 : ℕ) : ℝ) + 3 + (8 + L / (4 * δ)) * max 0 (Real.log (D ^ 2 / ζ))) := by
  intro Xset Yset Z hX_ne hY_ne hZ_ne hZ_comp hZ_conv f_i F D L δ ε zStar z₀ b γ p η K F0max ζ
    Tsub egSolver
  have hf_eq : f_i = fun i ↦ quadSaddleObj (if i = 0 then 3 / 2 else 1 / 2) 0 := by
    funext i z; simp only [f_i, quadSaddleObj]; ring
  have hn : 0 < 2 := by norm_num
  have hD : 0 < D := by positivity
  have hdiam : HasDiameterBound (prodConstraint Xset Yset) D := fun z₁ hz₁ z₂ hz₂ ↦ by
    have hsq : ‖z₁ - z₂‖ ^ 2 ≤ D ^ 2 := by
      rw [norm_sq_eq]
      have hx : ‖z₁.fst - z₂.fst‖ ^ 2 ≤ 4 := by
        rw [Real.norm_eq_abs, sq_abs]
        have habs : |z₁.fst - z₂.fst| ≤ 2 := abs_le.mpr
          ⟨by linarith [hz₁.1.1, hz₂.1.2], by linarith [hz₁.1.2, hz₂.1.1]⟩
        nlinarith [abs_le.mp habs]
      have hy : ‖z₁.snd - z₂.snd‖ ^ 2 ≤ 4 := by
        rw [Real.norm_eq_abs, sq_abs]
        have habs : |z₁.snd - z₂.snd| ≤ 2 := abs_le.mpr
          ⟨by linarith [hz₁.2.1, hz₂.2.2], by linarith [hz₁.2.2, hz₂.2.1]⟩
        nlinarith [abs_le.mp habs]
      have hD2 : D ^ 2 = 8 := by dsimp only [D]; rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      change ‖z₁.fst - z₂.fst‖ ^ 2 + ‖z₁.snd - z₂.snd‖ ^ 2 ≤ D ^ 2
      linarith
    nlinarith [norm_nonneg (z₁ - z₂), hD]
  have havg_eq : avgObjective f_i = quadSaddleObj 1 0 := by
    funext z; simp only [avgObjective_def, Fin.sum_univ_two, hf_eq, quadSaddleObj]; norm_num; ring
  have havgF_eq : avgOp F = canonicalSaddleOp (quadSaddleObj 1 0) := by
    funext z; simp only [avgOp_def, Fin.sum_univ_two, F, hf_eq, quadSaddleObj_canonicalSaddleOp]
    apply saddleSpace_ext <;> (change (2 : ℝ)⁻¹ * _ = _; simp; ring)
  have hss : IsSecondOrderSimilar f_i δ := by
    rw [hf_eq]; exact quadSaddleObj_two_isSecondOrderSimilar (by norm_num [δ]) (by norm_num [δ])
  have hvi : ∀ z ∈ prodConstraint Xset Yset, 0 ≤ inner ℝ (avgOp F zStar) (z - zStar) := fun z _ ↦ by
    have h0 : avgOp F zStar = 0 := by rw [havgF_eq]; simp [quadSaddleObj_canonicalSaddleOp, zStar]
    rw [h0, inner_zero_left]
  have hsmooth : ∀ i, IsSmoothOp (F i) L := fun i ↦ by
    change IsSmoothOp (canonicalSaddleOp (f_i i)) L
    rw [hf_eq]; exact quadSaddleObj_isSmoothOp (by fin_cases i <;> norm_num [L])
  have h_cc : ∀ i, IsConvexConcave (f_i i) (F i) := fun i ↦ by
    change IsConvexConcave (f_i i) (canonicalSaddleOp (f_i i))
    rw [hf_eq]
    fin_cases i
    · exact IsStronglyConvexConcave.isConvexConcave le_rfl
        (quadSaddleObj_isStronglyConvexConcave (3 / 2) 0)
    · exact IsStronglyConvexConcave.isConvexConcave le_rfl
        (quadSaddleObj_isStronglyConvexConcave (1 / 2) 0)
  have hcor := cor_complexity_svogs_cc_of_secondOrderSimilar hn hX_ne hY_ne isClosed_Icc
    isClosed_Icc (convex_Icc _ _) (convex_Icc _ _) (by positivity : 0 < δ) (by norm_num : δ ≤ L) hD
    (by positivity : 0 < ε) hdiam hsmooth h_cc hss zStar z₀
    ⟨⟨by norm_num [zStar], by norm_num [zStar]⟩, by norm_num [zStar], by norm_num [zStar]⟩
    ⟨⟨by norm_num [z₀], by norm_num [z₀]⟩, by norm_num [z₀], by norm_num [z₀]⟩ hvi
  have hne_f : f_i 0 ≠ f_i 1 := fun h ↦ by
    have hv := congrFun h (mkZ 1 1)
    simp only [hf_eq, quadSaddleObj, Fin.isValue, ↓reduceIte, one_ne_zero, mkZ_fst, mkZ_snd] at hv
    norm_num at hv
  have hne_z : z₀ ≠ zStar := fun h ↦ by
    have hf := congrArg Prod.fst (congrArg WithLp.ofLp h)
    simp only [z₀, zStar] at hf; change (1 / 2 : ℝ) = (0 : ℝ) at hf; norm_num at hf
  exact ⟨hne_f, hne_z, hcor⟩

/-- **Intended-Domain Joint Non-Vacuity Witness for Strongly-Convex-Strongly-Concave SVOGS
(Corollary 2 / Theorem 2)**: explicit non-degenerate heterogeneous $n = 2$ distributed SCSC
minimax problem with $f_0(x, y) = \frac{3}{2} x y + \frac{1}{2} x^2 - \frac{1}{2} y^2$,
$f_1(x, y) = \frac{1}{2} x y + \frac{1}{2} x^2 - \frac{1}{2} y^2$, $L = 3$, $\delta = 1$,
$\mu = 1$, $\varepsilon = 1/10$, $z^* = (0, 0)$, and $z_0 = (1, 0) \ne z^*$, directly instantiating
the constructive Extragradient (`egIter`) Corollary 2
`cor_complexity_svogs_scsc_of_secondOrderSimilar`. -/
theorem intended_domain_nonvacuity_scsc :
    let f_i : Fin 2 → SaddleSpace ℝ ℝ → ℝ := fun i z ↦
      (if i = 0 then (3 / 2 : ℝ) else 1 / 2) * z.fst * z.snd + (1 / 2 : ℝ) * z.fst ^ 2 -
        (1 / 2 : ℝ) * z.snd ^ 2
    let F := fun i ↦ canonicalSaddleOp (f_i i)
    let L : ℝ := 3; let μ : ℝ := 1; let δ : ℝ := 1; let ε : ℝ := 1 / 10
    let zStar : SaddleSpace ℝ ℝ := 0; let z₀ : SaddleSpace ℝ ℝ := mkZ 1 0
    let m : ℝ := min (Real.sqrt ((2 : ℕ) : ℝ)) (δ / μ)
    let b : ℕ := Nat.ceil m; let γ : ℝ := (m + 8)⁻¹
    let p : ℝ := γ
    let η : ℝ := min (Real.sqrt ((7 / 8 : ℝ) * γ * (b : ℝ)) / (4 * δ)) (32 * δ)⁻¹
    let α : ℝ := max (1 - η * μ / 6) (1 - p * η * μ / (2 * γ + η * μ))
    let Φ₀ : ℝ := stateLyapunovAligned (avgDiffOp (by norm_num : 0 < 2) F) η μ γ p zStar
      (SVOGSState.init z₀)
    let K : ℕ := if 2 * η * Φ₀ ≤ ε then 0 else Nat.ceil (192 * (δ / μ) * Real.log (2 * η * Φ₀ / ε))
    let Tsub : ℕ := Nat.ceil (4 * (1 + η * L) * Real.log (scscErrorConst η μ δ γ))
    let Llog : ℝ := max 0 (Real.log (2 * η * Φ₀ / ε))
    let egSolver : SVOGSState ℝ ℝ → (Fin b → Fin 2) → SaddleSpace ℝ ℝ := fun st S ↦
      egIter Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ (2 * (L + η⁻¹))⁻¹
        (svogsSubproblemOp (F ⟨0, by norm_num⟩) η (((1 - γ) • st.zCurr + γ • st.wCurr) -
          η • svogsDelta (by norm_num : 0 < 2) F α st.zCurr st.zPrev st.wPrev S))
        st.zCurr Tsub
    f_i 0 ≠ f_i 1 ∧ z₀ ≠ zStar ∧
      svogsExp p (fun ω : SVOGSOutcome 2 b K ↦
        ‖(svogsTraj z₀ egSolver ω K le_rfl).zCurr - zStar‖ ^ 2) ≤ ε ∧
      (K : ℝ) ≤ 192 * (δ / μ) * Llog + 1 ∧
      ((2 : ℕ) : ℝ) + (K : ℝ) * ((b : ℝ) * (1 - p) + ((2 : ℕ) : ℝ) * p) ≤
        (2 * ((2 : ℕ) : ℝ) + 2 * Real.sqrt ((2 : ℕ) : ℝ) + 1) +
        (192 * ((2 : ℕ) : ℝ) + (384 * Real.sqrt ((2 : ℕ) : ℝ) + 192) * (δ / μ)) * Llog ∧
      ((2 : ℕ) : ℝ) + (K : ℝ) * (((b : ℝ) * (1 - p) + ((2 : ℕ) : ℝ) * p) + 2 * (Tsub : ℝ)) ≤
        (2 * ((2 : ℕ) : ℝ) + 2 * Real.sqrt ((2 : ℕ) : ℝ) + 3 +
          (8 + L / (4 * δ)) * Real.log (8285 * (δ / μ))) +
        (192 * ((2 : ℕ) : ℝ) + (384 * Real.sqrt ((2 : ℕ) : ℝ) + 576) * (δ / μ) +
          (1536 * δ + 48 * L) / μ * Real.log (8285 * (δ / μ))) * Llog := by
  intro f_i F L μ δ ε zStar z₀ m b γ p η α Φ₀ K Tsub Llog egSolver
  have hf_eq : f_i = fun i ↦ quadSaddleObj (if i = 0 then 3 / 2 else 1 / 2) 1 := rfl
  have hn : 0 < 2 := by norm_num
  have hsmooth0 : IsSmoothOp (F ⟨0, hn⟩) L := by
    change IsSmoothOp (canonicalSaddleOp (f_i ⟨0, hn⟩)) L
    rw [hf_eq]; exact quadSaddleObj_isSmoothOp (by norm_num [L])
  have havg_eq : avgObjective f_i = quadSaddleObj 1 1 := by
    funext z; simp only [avgObjective_def, Fin.sum_univ_two, hf_eq, quadSaddleObj]; norm_num; ring
  have havgF_eq : avgOp F = canonicalSaddleOp (quadSaddleObj 1 1) := by
    funext z; simp only [avgOp_def, Fin.sum_univ_two, F, hf_eq, quadSaddleObj_canonicalSaddleOp]
    apply saddleSpace_ext <;> (change (2 : ℝ)⁻¹ * _ = _; simp; ring)
  have hss : IsSecondOrderSimilar f_i δ := by
    rw [hf_eq]; exact quadSaddleObj_two_isSecondOrderSimilar (by norm_num [δ]) (by norm_num [δ])
  have h_cc : ∀ i, IsConvexConcave (f_i i) (F i) := fun i ↦ by
    change IsConvexConcave (f_i i) (canonicalSaddleOp (f_i i))
    rw [hf_eq]
    fin_cases i
    · exact IsStronglyConvexConcave.isConvexConcave (by norm_num)
        (quadSaddleObj_isStronglyConvexConcave (3 / 2) 1)
    · exact IsStronglyConvexConcave.isConvexConcave (by norm_num)
        (quadSaddleObj_isStronglyConvexConcave (1 / 2) 1)
  have hcor := cor_complexity_svogs_scsc_of_secondOrderSimilar hn (by norm_num : (0 : ℝ) < μ)
    (by norm_num : μ ≤ δ) (by norm_num : δ ≤ L) (by norm_num : (0 : ℝ) < ε)
    hsmooth0 h_cc
    (by rw [havg_eq, havgF_eq]; exact quadSaddleObj_isStronglyConvexConcave 1 1)
    hss zStar z₀ (fun z ↦ by
      have h0 : avgOp F zStar = 0 := by rw [havgF_eq]; simp [quadSaddleObj_canonicalSaddleOp, zStar]
      rw [h0, inner_zero_left])
  have hne_f : f_i 0 ≠ f_i 1 := fun h ↦ by
    have hv := congrFun h (mkZ 1 1)
    simp only [hf_eq, quadSaddleObj, Fin.isValue, ↓reduceIte, one_ne_zero, mkZ_fst, mkZ_snd] at hv
    norm_num at hv
  have hne_z : z₀ ≠ zStar := fun h ↦ by
    have hf := congrArg Prod.fst (congrArg WithLp.ofLp h)
    simp only [z₀, zStar] at hf; change (1 : ℝ) = (0 : ℝ) at hf; norm_num at hf
  exact ⟨hne_f, hne_z, hcor⟩

/-- **Intended-Domain Joint Non-Vacuity Witness for Gradient-Mapping CC SVOGS
(Section 4.3 / Table 3 / Appendix G)**: explicit non-degenerate heterogeneous $n = 2$ distributed
saddle-point problem with $f_0(x, y) = \frac{3}{2} x y$, $f_1(x, y) = \frac{1}{2} x y$,
$Z = [-1, 1]^2$, $D = 2\sqrt{2}$, $L = 2$, $\delta = 1$, $\tau = 1$, $\varepsilon = 1/10$,
$z_0 = (1/2, 1/2)$, and unique regularized VI solution $\hat{z}$ of
`cor_gradientMapping_cc_of_secondOrderSimilar`. -/
theorem intended_domain_nonvacuity_gradientMapping_cc :
    let Xset : Set ℝ := Set.Icc (-1 : ℝ) 1
    let Yset : Set ℝ := Set.Icc (-1 : ℝ) 1
    let Z : Set (SaddleSpace ℝ ℝ) := prodConstraint Xset Yset
    let hZ_ne : Z.Nonempty := prodConstraint_nonempty ⟨0, by norm_num, by norm_num⟩
      ⟨0, by norm_num, by norm_num⟩
    let hZ_comp : IsComplete Z := (prodConstraint_isClosed isClosed_Icc isClosed_Icc).isComplete
    let hZ_conv : Convex ℝ Z := prodConstraint_convex (convex_Icc _ _) (convex_Icc _ _)
    let f_i : Fin 2 → SaddleSpace ℝ ℝ → ℝ := fun i z ↦
      (if i = 0 then (3 / 2 : ℝ) else 1 / 2) * z.fst * z.snd
    let F := fun i ↦ canonicalSaddleOp (f_i i)
    let D : ℝ := 2 * Real.sqrt 2; let L : ℝ := 2; let δ : ℝ := 1; let τ : ℝ := 1
    let ε : ℝ := 1 / 10; let z₀ : SaddleSpace ℝ ℝ := mkZ (1 / 2) (1 / 2)
    let lam : ℝ := Real.sqrt ε / (2 * D); let Fhat := fun i ↦ regOp (F i) z₀ lam
    let Lhat : ℝ := L + lam; let C : ℝ := 2 / τ + L + lam; let εDist : ℝ := ε / (4 * C ^ 2)
    let m : ℝ := min (Real.sqrt ((2 : ℕ) : ℝ)) (δ / lam); let b : ℕ := Nat.ceil m
    let γ : ℝ := (m + 8)⁻¹; let p : ℝ := γ
    let η : ℝ := min (Real.sqrt ((7 / 8 : ℝ) * γ * (b : ℝ)) / (4 * δ)) (32 * δ)⁻¹
    let α : ℝ := max (1 - η * lam / 6) (1 - p * η * lam / (2 * γ + η * lam))
    let Tsub : ℕ := Nat.ceil (4 * (1 + η * Lhat) * Real.log (scscErrorConst η lam δ γ))
    let Llog : ℝ := max 0 (Real.log (20 * C ^ 2 * D ^ 2 / ε))
    let commRound : ℝ := (b : ℝ) * (1 - p) + ((2 : ℕ) : ℝ) * p
    let gradRound : ℝ := commRound + 2 * (Tsub : ℝ)
    ∃ zHat : SaddleSpace ℝ ℝ,
      f_i 0 ≠ f_i 1 ∧ zHat ∈ Z ∧
      let Φ₀ : ℝ := stateLyapunovAligned (avgDiffOp (by norm_num : 0 < 2) Fhat) η lam γ p
        zHat (SVOGSState.init z₀)
      let K : ℕ := if 2 * η * Φ₀ ≤ εDist then 0
        else Nat.ceil (192 * (δ / lam) * Real.log (2 * η * Φ₀ / εDist))
      let egSolver : SVOGSState ℝ ℝ → (Fin b → Fin 2) → SaddleSpace ℝ ℝ := fun st S ↦
        egIter Z hZ_ne hZ_comp hZ_conv (2 * (Lhat + η⁻¹))⁻¹
          (svogsSubproblemOp (Fhat ⟨0, by norm_num⟩) η (((1 - γ) • st.zCurr + γ • st.wCurr) -
            η • svogsDelta (by norm_num : 0 < 2) Fhat α st.zCurr st.zPrev st.wPrev S))
          (GameTheory.hilbertProjection Z hZ_ne hZ_comp hZ_conv st.zCurr) Tsub
      svogsExp p (fun ω : SVOGSOutcome 2 b K ↦
          ‖gradientMapping Z hZ_ne hZ_comp hZ_conv (avgOp F) τ
            (svogsTraj z₀ egSolver ω K le_rfl).zCurr‖ ^ 2) ≤ ε ∧
        (K : ℝ) ≤ 384 * (δ * D / Real.sqrt ε) * Llog + 1 ∧
        ((2 : ℕ) : ℝ) + (K : ℝ) * commRound ≤
          (2 * ((2 : ℕ) : ℝ) + 2 * Real.sqrt ((2 : ℕ) : ℝ) + 1) +
          (192 * ((2 : ℕ) : ℝ) +
            (768 * Real.sqrt ((2 : ℕ) : ℝ) + 384) * (δ * D / Real.sqrt ε)) * Llog ∧
        ((2 : ℕ) : ℝ) + (K : ℝ) * gradRound ≤
          (2 * ((2 : ℕ) : ℝ) + 2 * Real.sqrt ((2 : ℕ) : ℝ) + 3 +
            (8 + Lhat / (4 * δ)) * Real.log (16570 * (δ * D / Real.sqrt ε))) +
          (192 * ((2 : ℕ) : ℝ) +
            (768 * Real.sqrt ((2 : ℕ) : ℝ) + 1152) * (δ * D / Real.sqrt ε) +
            (3072 * δ + 96 * Lhat) * (D / Real.sqrt ε) *
              Real.log (16570 * (δ * D / Real.sqrt ε))) * Llog := by
  intro Xset Yset Z hZ_ne hZ_comp hZ_conv f_i F D L δ τ ε z₀ lam Fhat Lhat C εDist
    m b γ p η α Tsub Llog commRound gradRound
  have hf_eq : f_i = fun i ↦ quadSaddleObj (if i = 0 then 3 / 2 else 1 / 2) 0 := by
    funext i z; simp only [f_i, quadSaddleObj]; ring
  have hn : 0 < 2 := by norm_num
  have hD : 0 < D := by positivity
  have hdiam : HasDiameterBound Z D := fun z₁ hz₁ z₂ hz₂ ↦ by
    have hsq : ‖z₁ - z₂‖ ^ 2 ≤ D ^ 2 := by
      rw [norm_sq_eq]
      have hx : ‖z₁.fst - z₂.fst‖ ^ 2 ≤ 4 := by
        rw [Real.norm_eq_abs, sq_abs]
        have habs : |z₁.fst - z₂.fst| ≤ 2 := abs_le.mpr
          ⟨by linarith [hz₁.1.1, hz₂.1.2], by linarith [hz₁.1.2, hz₂.1.1]⟩
        nlinarith [abs_le.mp habs]
      have hy : ‖z₁.snd - z₂.snd‖ ^ 2 ≤ 4 := by
        rw [Real.norm_eq_abs, sq_abs]
        have habs : |z₁.snd - z₂.snd| ≤ 2 := abs_le.mpr
          ⟨by linarith [hz₁.2.1, hz₂.2.2], by linarith [hz₁.2.2, hz₂.2.1]⟩
        nlinarith [abs_le.mp habs]
      have hD2 : D ^ 2 = 8 := by dsimp only [D]; rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      change ‖z₁.fst - z₂.fst‖ ^ 2 + ‖z₁.snd - z₂.snd‖ ^ 2 ≤ D ^ 2
      linarith
    nlinarith [norm_nonneg (z₁ - z₂), hD]
  have havg_eq : avgObjective f_i = quadSaddleObj 1 0 := by
    funext z; simp only [avgObjective_def, Fin.sum_univ_two, hf_eq, quadSaddleObj]; norm_num; ring
  have havgF_eq : avgOp F = canonicalSaddleOp (quadSaddleObj 1 0) := by
    funext z; simp only [avgOp_def, Fin.sum_univ_two, F, hf_eq, quadSaddleObj_canonicalSaddleOp]
    apply saddleSpace_ext <;> (change (2 : ℝ)⁻¹ * _ = _; simp; ring)
  have hsmooth : ∀ i, IsSmoothOp (F i) L := fun i ↦ by
    change IsSmoothOp (canonicalSaddleOp (f_i i)) L
    rw [hf_eq]; exact quadSaddleObj_isSmoothOp (by fin_cases i <;> norm_num [L])
  have h_cc : ∀ i, IsConvexConcave (f_i i) (F i) := fun i ↦ by
    change IsConvexConcave (f_i i) (canonicalSaddleOp (f_i i))
    rw [hf_eq]
    fin_cases i
    · exact IsStronglyConvexConcave.isConvexConcave le_rfl
        (quadSaddleObj_isStronglyConvexConcave (3 / 2) 0)
    · exact IsStronglyConvexConcave.isConvexConcave le_rfl
        (quadSaddleObj_isStronglyConvexConcave (1 / 2) 0)
  have hss : IsSecondOrderSimilar f_i δ := by
    rw [hf_eq]; exact quadSaddleObj_two_isSecondOrderSimilar (by norm_num [δ]) (by norm_num [δ])
  have hlam_pos : 0 < lam := by positivity
  have havg_cc : IsConvexConcave (avgObjective f_i) (avgOp F) := isConvexConcave_avgObjective h_cc
  have hreg_sc : IsStronglyConvexConcave (regObj (avgObjective f_i) z₀ lam)
      (regOp (avgOp F) z₀ lam) lam := regOp_isStronglyConvexConcave havg_cc z₀ lam
  have hreg_sm : IsSmoothOp (regOp (avgOp F) z₀ lam) (L + lam) :=
    regOp_isSmoothOp (isSmoothOp_avgOp hn hsmooth) hlam_pos.le z₀
  obtain ⟨zHat, hzHat_vi, -⟩ := existsUnique_viSol_of_stronglyConvexConcave hZ_ne
    (prodConstraint_isClosed isClosed_Icc isClosed_Icc) hZ_conv hlam_pos (by linarith) hreg_sm
    hreg_sc
  have hne_f : f_i 0 ≠ f_i 1 := fun h ↦ by
    have hv := congrFun h (mkZ 1 1)
    simp only [hf_eq, quadSaddleObj, Fin.isValue, ↓reduceIte, one_ne_zero, mkZ_fst, mkZ_snd] at hv
    norm_num at hv
  have hε_small : ε ≤ 4 * δ ^ 2 * D ^ 2 := by
    have hD2 : D ^ 2 = 8 := by dsimp only [D]; rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [hD2]; norm_num [δ, ε]
  have hz₀_mem : z₀ ∈ Z :=
    ⟨⟨by norm_num [z₀], by norm_num [z₀]⟩, by norm_num [z₀], by norm_num [z₀]⟩
  exact ⟨zHat, hne_f, hzHat_vi.mem, cor_gradientMapping_cc_of_secondOrderSimilar hn hZ_ne hZ_comp
    hZ_conv (by norm_num : 0 < δ) (by norm_num : δ ≤ L) hD (by norm_num : 0 < τ)
    (by norm_num : 0 < ε) hε_small hdiam hsmooth h_cc hss z₀ hz₀_mem zHat hzHat_vi⟩

private lemma scsc_constrained_witness_facts :
    let Z : Set (SaddleSpace ℝ ℝ) := prodConstraint (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1)
    let f_i : Fin 2 → SaddleSpace ℝ ℝ → ℝ := fun i z ↦
      (if i = 0 then (3 / 2 : ℝ) else 1 / 2) * z.fst * z.snd + (1 / 2 : ℝ) * z.fst ^ 2 -
        (1 / 2 : ℝ) * z.snd ^ 2
    let F := fun i ↦ canonicalSaddleOp (f_i i)
    let zStar : SaddleSpace ℝ ℝ := 0; let z₀ : SaddleSpace ℝ ℝ := mkZ 1 0
    f_i 0 ≠ f_i 1 ∧ z₀ ∈ Z ∧ z₀ ≠ zStar ∧
      (∀ i, IsSmoothOp (F i) 3) ∧ (∀ i, IsConvexConcave (f_i i) (F i)) ∧
      IsStronglyConvexConcave (avgObjective f_i) (avgOp F) 1 ∧
      IsSecondOrderSimilar f_i 1 ∧ GameTheory.IsVariationalInequalitySol Z (avgOp F) zStar := by
  intro Z f_i F zStar z₀
  have hf_eq : f_i = fun i ↦ quadSaddleObj (if i = 0 then 3 / 2 else 1 / 2) 1 := rfl
  have havg_eq : avgObjective f_i = quadSaddleObj 1 1 := by
    funext z; simp only [avgObjective_def, Fin.sum_univ_two, hf_eq, quadSaddleObj]; norm_num; ring
  have havgF_eq : avgOp F = canonicalSaddleOp (quadSaddleObj 1 1) := by
    funext z
    simp only [avgOp_def, Fin.sum_univ_two, F, hf_eq, quadSaddleObj_canonicalSaddleOp]
    apply saddleSpace_ext <;> (change (2 : ℝ)⁻¹ * _ = _; simp; ring)
  have hsm : ∀ i, IsSmoothOp (F i) 3 := fun i ↦ quadSaddleObj_isSmoothOp
    (a := if i = 0 then 3 / 2 else 1 / 2) (b := 1) (L := 3) (by fin_cases i <;> norm_num)
  have h_cc : ∀ i, IsConvexConcave (f_i i) (F i) := fun i ↦
    IsStronglyConvexConcave.isConvexConcave (by norm_num)
      (quadSaddleObj_isStronglyConvexConcave (if i = 0 then 3 / 2 else 1 / 2) 1)
  have hsc : IsStronglyConvexConcave (avgObjective f_i) (avgOp F) 1 := by
    rw [havg_eq, havgF_eq]; exact quadSaddleObj_isStronglyConvexConcave 1 1
  have hss : IsSecondOrderSimilar f_i 1 := by
    rw [hf_eq]; exact quadSaddleObj_two_isSecondOrderSimilar (by norm_num) (by norm_num)
  have hzStar_vi : GameTheory.IsVariationalInequalitySol Z (avgOp F) zStar := by
    rw [GameTheory.isVariationalInequalitySol_iff]
    exact ⟨⟨⟨by norm_num [zStar], by norm_num [zStar]⟩, by norm_num [zStar], by norm_num [zStar]⟩,
      fun z _ ↦ by
        have h0 : avgOp F zStar = 0 := by
          rw [havgF_eq]; simp [quadSaddleObj_canonicalSaddleOp, zStar]
        rw [h0, inner_zero_left]⟩
  have hne_f : f_i 0 ≠ f_i 1 := fun h ↦ by
    have hv := congrFun h (mkZ 1 1)
    simp only [hf_eq, quadSaddleObj, Fin.isValue, ↓reduceIte, one_ne_zero, mkZ_fst, mkZ_snd] at hv
    norm_num at hv
  have hz₀_mem : z₀ ∈ Z :=
    ⟨⟨by norm_num [z₀], by norm_num [z₀]⟩, by norm_num [z₀], by norm_num [z₀]⟩
  have hne_z : z₀ ≠ zStar := fun h ↦ by
    have hf := congrArg Prod.fst (congrArg WithLp.ofLp h)
    simp only [z₀, zStar] at hf; change (1 : ℝ) = (0 : ℝ) at hf; norm_num at hf
  exact ⟨hne_f, hz₀_mem, hne_z, hsm, h_cc, hsc, hss, hzStar_vi⟩

/-- **Intended-Domain Joint Non-Vacuity Witness for Constrained SCSC SVOGS
(Corollary 2 / Theorem 2)**: heterogeneous $n = 2$ SCSC witness on $Z = [-1, 1]^2$ with
$L = 3$, $\mu = 1$, $\delta = 1$, $\varepsilon = 1/10$, $z^* = 0$, $z_0 = (1, 0) \in Z$,
instantiating `cor_complexity_svogs_scsc_constrained_of_secondOrderSimilar`. -/
theorem intended_domain_nonvacuity_scsc_constrained :
    let Z : Set (SaddleSpace ℝ ℝ) := prodConstraint (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1)
    let hZ_ne : Z.Nonempty := prodConstraint_nonempty
      (Set.nonempty_Icc.mpr (by norm_num)) (Set.nonempty_Icc.mpr (by norm_num))
    let hZ_comp : IsComplete Z := (prodConstraint_isClosed isClosed_Icc isClosed_Icc).isComplete
    let hZ_conv : Convex ℝ Z := prodConstraint_convex (convex_Icc _ _) (convex_Icc _ _)
    let f_i : Fin 2 → SaddleSpace ℝ ℝ → ℝ := fun i z ↦
      (if i = 0 then (3 / 2 : ℝ) else 1 / 2) * z.fst * z.snd + (1 / 2 : ℝ) * z.fst ^ 2 -
        (1 / 2 : ℝ) * z.snd ^ 2
    let F := fun i ↦ canonicalSaddleOp (f_i i)
    let L : ℝ := 3; let μ : ℝ := 1; let δ : ℝ := 1; let ε : ℝ := 1 / 10
    let zStar : SaddleSpace ℝ ℝ := 0; let z₀ : SaddleSpace ℝ ℝ := mkZ 1 0
    let m : ℝ := min (Real.sqrt ((2 : ℕ) : ℝ)) (δ / μ); let b : ℕ := Nat.ceil m
    let γ : ℝ := (m + 8)⁻¹; let p : ℝ := γ
    let η : ℝ := min (Real.sqrt ((7 / 8 : ℝ) * γ * (b : ℝ)) / (4 * δ)) (32 * δ)⁻¹
    let α : ℝ := max (1 - η * μ / 6) (1 - p * η * μ / (2 * γ + η * μ))
    let Φ₀ : ℝ := stateLyapunovAligned (avgDiffOp (by norm_num : 0 < 2) F) η μ γ p zStar
      (SVOGSState.init z₀)
    let Tsub : ℕ := Nat.ceil (4 * (1 + η * L) * Real.log (scscErrorConst η μ δ γ))
    let K : ℕ := if 2 * η * Φ₀ ≤ ε then 0
      else Nat.ceil (192 * (δ / μ) * Real.log (2 * η * Φ₀ / ε))
    let Llog : ℝ := max 0 (Real.log (2 * η * Φ₀ / ε))
    let egSolver : SVOGSState ℝ ℝ → (Fin b → Fin 2) → SaddleSpace ℝ ℝ := fun st S ↦
      egIter Z hZ_ne hZ_comp hZ_conv (2 * (L + η⁻¹))⁻¹
        (svogsSubproblemOp (F ⟨0, by norm_num⟩) η (((1 - γ) • st.zCurr + γ • st.wCurr) -
          η • svogsDelta (by norm_num : 0 < 2) F α st.zCurr st.zPrev st.wPrev S))
        (GameTheory.hilbertProjection Z hZ_ne hZ_comp hZ_conv st.zCurr) Tsub
    let commRound : ℝ := (b : ℝ) * (1 - p) + ((2 : ℕ) : ℝ) * p
    let gradRound : ℝ := commRound + 2 * (Tsub : ℝ)
    f_i 0 ≠ f_i 1 ∧ z₀ ∈ Z ∧ z₀ ≠ zStar ∧
      svogsExp p (fun ω : SVOGSOutcome 2 b K ↦ ‖(svogsTraj z₀ egSolver ω K le_rfl).zCurr -
        zStar‖ ^ 2) ≤ ε ∧
      (K : ℝ) ≤ 192 * (δ / μ) * Llog + 1 ∧
      ((2 : ℕ) : ℝ) + (K : ℝ) * commRound ≤
        (2 * ((2 : ℕ) : ℝ) + 2 * Real.sqrt ((2 : ℕ) : ℝ) + 1) +
        (192 * ((2 : ℕ) : ℝ) + (384 * Real.sqrt ((2 : ℕ) : ℝ) + 192) * (δ / μ)) * Llog ∧
      ((2 : ℕ) : ℝ) + (K : ℝ) * gradRound ≤
        (2 * ((2 : ℕ) : ℝ) + 2 * Real.sqrt ((2 : ℕ) : ℝ) + 3 +
          (8 + L / (4 * δ)) * Real.log (8285 * (δ / μ))) +
        (192 * ((2 : ℕ) : ℝ) + (384 * Real.sqrt ((2 : ℕ) : ℝ) + 576) * (δ / μ) +
          (1536 * δ + 48 * L) / μ * Real.log (8285 * (δ / μ))) * Llog := by
  intro Z hZ_ne hZ_comp hZ_conv f_i F L μ δ ε zStar z₀ m b γ p η α Φ₀ Tsub K Llog
    egSolver commRound gradRound
  obtain ⟨hne_f, hz₀_mem, hne_z, hsm, h_cc, hsc, hss, hzStar_vi⟩ := scsc_constrained_witness_facts
  have hn : 0 < 2 := by norm_num
  have hcor := cor_complexity_svogs_scsc_constrained_of_secondOrderSimilar hn
    (Z := Z) hZ_ne hZ_comp hZ_conv (f_i := f_i) (L := L) (μ := μ) (δ := δ) (ε := ε)
    (by norm_num : (0 : ℝ) < μ) (by norm_num : μ ≤ δ)
    (by norm_num : δ ≤ L) (by norm_num : (0 : ℝ) < ε)
    (hsm ⟨0, hn⟩) h_cc hsc hss zStar z₀ hzStar_vi
  exact ⟨hne_f, hz₀_mem, hne_z, hcor⟩

/-- **Intended-Domain Joint Non-Vacuity Witness for Gradient-Mapping SCSC SVOGS
(Section 4.3 / Appendix G)**: heterogeneous $n = 2$ SCSC witness on $Z = [-1, 1]^2$ with
$L = 3$, $\mu = 1$, $\delta = 1$, $\tau = 1$, $\varepsilon = 1/10$, $z^* = 0$,
$z_0 = (1, 0) \in Z$, instantiating `cor_gradientMapping_scsc_of_secondOrderSimilar`. -/
theorem intended_domain_nonvacuity_gradientMapping_scsc :
    let Z : Set (SaddleSpace ℝ ℝ) := prodConstraint (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1)
    let hZ_ne : Z.Nonempty := prodConstraint_nonempty
      (Set.nonempty_Icc.mpr (by norm_num)) (Set.nonempty_Icc.mpr (by norm_num))
    let hZ_comp : IsComplete Z := (prodConstraint_isClosed isClosed_Icc isClosed_Icc).isComplete
    let hZ_conv : Convex ℝ Z := prodConstraint_convex (convex_Icc _ _) (convex_Icc _ _)
    let f_i : Fin 2 → SaddleSpace ℝ ℝ → ℝ := fun i z ↦
      (if i = 0 then (3 / 2 : ℝ) else 1 / 2) * z.fst * z.snd + (1 / 2 : ℝ) * z.fst ^ 2 -
        (1 / 2 : ℝ) * z.snd ^ 2
    let F := fun i ↦ canonicalSaddleOp (f_i i)
    let L : ℝ := 3; let μ : ℝ := 1; let δ : ℝ := 1; let τ : ℝ := 1; let ε : ℝ := 1 / 10
    let zStar : SaddleSpace ℝ ℝ := 0; let z₀ : SaddleSpace ℝ ℝ := mkZ 1 0
    let C : ℝ := 2 / τ + L; let εDist : ℝ := ε / C ^ 2
    let m : ℝ := min (Real.sqrt ((2 : ℕ) : ℝ)) (δ / μ); let b : ℕ := Nat.ceil m
    let γ : ℝ := (m + 8)⁻¹; let p : ℝ := γ
    let η : ℝ := min (Real.sqrt ((7 / 8 : ℝ) * γ * (b : ℝ)) / (4 * δ)) (32 * δ)⁻¹
    let α : ℝ := max (1 - η * μ / 6) (1 - p * η * μ / (2 * γ + η * μ))
    let Φ₀ : ℝ := stateLyapunovAligned (avgDiffOp (by norm_num : 0 < 2) F) η μ γ p zStar
      (SVOGSState.init z₀)
    let Tsub : ℕ := Nat.ceil (4 * (1 + η * L) * Real.log (scscErrorConst η μ δ γ))
    let K : ℕ := if 2 * η * Φ₀ ≤ εDist then 0
      else Nat.ceil (192 * (δ / μ) * Real.log (2 * η * Φ₀ / εDist))
    let Llog : ℝ := max 0 (Real.log (2 * η * Φ₀ * C ^ 2 / ε))
    let egSolver : SVOGSState ℝ ℝ → (Fin b → Fin 2) → SaddleSpace ℝ ℝ := fun st S ↦
      egIter Z hZ_ne hZ_comp hZ_conv (2 * (L + η⁻¹))⁻¹
        (svogsSubproblemOp (F ⟨0, by norm_num⟩) η (((1 - γ) • st.zCurr + γ • st.wCurr) -
          η • svogsDelta (by norm_num : 0 < 2) F α st.zCurr st.zPrev st.wPrev S))
        (GameTheory.hilbertProjection Z hZ_ne hZ_comp hZ_conv st.zCurr) Tsub
    let commRound : ℝ := (b : ℝ) * (1 - p) + ((2 : ℕ) : ℝ) * p
    let gradRound : ℝ := commRound + 2 * (Tsub : ℝ)
    f_i 0 ≠ f_i 1 ∧ z₀ ∈ Z ∧ z₀ ≠ zStar ∧
      svogsExp p (fun ω : SVOGSOutcome 2 b K ↦
          ‖gradientMapping Z hZ_ne hZ_comp hZ_conv (avgOp F) τ
            (svogsTraj z₀ egSolver ω K le_rfl).zCurr‖ ^ 2) ≤ ε ∧
        (K : ℝ) ≤ 192 * (δ / μ) * Llog + 1 ∧
        ((2 : ℕ) : ℝ) + (K : ℝ) * commRound ≤
          (2 * ((2 : ℕ) : ℝ) + 2 * Real.sqrt ((2 : ℕ) : ℝ) + 1) +
          (192 * ((2 : ℕ) : ℝ) + (384 * Real.sqrt ((2 : ℕ) : ℝ) + 192) * (δ / μ)) * Llog ∧
        ((2 : ℕ) : ℝ) + (K : ℝ) * gradRound ≤
          (2 * ((2 : ℕ) : ℝ) + 2 * Real.sqrt ((2 : ℕ) : ℝ) + 3 +
            (8 + L / (4 * δ)) * Real.log (8285 * (δ / μ))) +
          (192 * ((2 : ℕ) : ℝ) + (384 * Real.sqrt ((2 : ℕ) : ℝ) + 576) * (δ / μ) +
            (1536 * δ + 48 * L) / μ * Real.log (8285 * (δ / μ))) * Llog := by
  intro Z hZ_ne hZ_comp hZ_conv f_i F L μ δ τ ε zStar z₀ C εDist m b γ p η α Φ₀ Tsub K
    Llog egSolver commRound gradRound
  obtain ⟨hne_f, hz₀_mem, hne_z, hsm, h_cc, hsc, hss, hzStar_vi⟩ := scsc_constrained_witness_facts
  have hn : 0 < 2 := by norm_num
  have hcor := cor_gradientMapping_scsc_of_secondOrderSimilar hn (Z := Z) hZ_ne hZ_comp hZ_conv
    (f_i := f_i) (L := L) (μ := μ) (δ := δ) (τ := τ) (ε := ε)
    (by norm_num : (0 : ℝ) < μ) (by norm_num : μ ≤ δ) (by norm_num : δ ≤ L)
    (by norm_num : (0 : ℝ) < τ) (by norm_num : (0 : ℝ) < ε) hsm h_cc hsc hss zStar z₀ hzStar_vi
  exact ⟨hne_f, hz₀_mem, hne_z, hcor⟩

end NonVacuityWitnesses

end Papers.arxiv_2405_16126
