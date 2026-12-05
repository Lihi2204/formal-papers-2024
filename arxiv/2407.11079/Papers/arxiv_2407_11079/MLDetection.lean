module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingjie Shao, Wei-Kun Chen, Cheng-Yang Yu,
   Ya-Feng Liu, Wing-Kin Ma, "One-Bit MIMO Detection: From Global Maximum-Likelihood Detector to
   Amplitude Retrieval Approach", arXiv:2407.11079 (v1), https://arxiv.org/abs/2407.11079.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2407_11079/README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2407_11079.ProbitLikelihood
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.Lattice

/-!
# One-Bit MIMO Maximum-Likelihood MILP Reformulation and Delayed Constraint Generation

This module formalizes Section III-B of Mingjie Shao, Wei-Kun Chen, Cheng-Yang Yu, Ya-Feng Liu, and
Wing-Kin Ma, *"One-Bit MIMO Detection: From Global Maximum-Likelihood Detector to Amplitude
Retrieval Approach"* (`arXiv:2407.11079v1`), under standard Lean axioms:

* **Convexity of $-\log \Phi$ and supporting hyperplanes**: strict monotonicity of
  $(-\log \Phi)'(z) = -\phi(z)/\Phi(z)$ via $0 < z\Phi(z) + \phi(z)$, convexity of
  $z \mapsto -\log \Phi(z)$ and $g_i(\bm x)$, Euclidean gradient `HasGradientAt`, and supporting
  hyperplanes.
* **MILP reformulation and equivalence**: epigraph (`IsML2Optimal`) and full MILP (`IsML3Optimal`)
  reformulations and their exact equivalence with discrete one-bit ML detection (`IsMLOptimal`).
* **Delayed constraint generation**: cut index set $\mathcal{C}$ of size $M \cdot 2^N$, relaxed
  MILP attainment (`exists_isRelaxedMILPOptimal`), lower-bound/optimality certificates, strict cut
  growth, and the recursive solver `delayedConstraintSolve` (`delayedConstraintSolve_spec`).

## Main declarations

* `Papers.arxiv_2407_11079.negLogStdNormalCdf`,
  `Papers.arxiv_2407_11079.negLogStdNormalCdfDeriv`,
  `Papers.arxiv_2407_11079.mul_stdNormalCdf_add_stdNormalPdf_pos`,
  `Papers.arxiv_2407_11079.strictMono_negLogStdNormalCdfDeriv`,
  `Papers.arxiv_2407_11079.negLogStdNormalCdf_ge_linearApprox`,
  `Papers.arxiv_2407_11079.convexOn_negLogStdNormalCdf`.
* `Papers.arxiv_2407_11079.mlTermGrad`, `Papers.arxiv_2407_11079.hasGradientAt_mlTermLoss`,
  `Papers.arxiv_2407_11079.convexOn_mlTermLoss`,
  `Papers.arxiv_2407_11079.mlTermLinearApprox_le_mlTermLoss`,
  `Papers.arxiv_2407_11079.IsML2Optimal`, `Papers.arxiv_2407_11079.IsML3Optimal`,
  `Papers.arxiv_2407_11079.exists_isML3Optimal_iff_isMLOptimal`.
* `Papers.arxiv_2407_11079.mlConstraintIndexFinset`,
  `Papers.arxiv_2407_11079.CoversAllAntennas`, `Papers.arxiv_2407_11079.tightCutSlack`,
  `Papers.arxiv_2407_11079.exists_isRelaxedMILPOptimal`,
  `Papers.arxiv_2407_11079.delayedConstraintSolve`,
  `Papers.arxiv_2407_11079.delayedConstraintSolve_spec`.

## Source correspondence

`arXiv:2407.11079v1` (`maindraftarxiv.tex`): Section III-B.1 and Section III-B.2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_11079

/-! ### 1. Convexity of `-log Φ` and supporting hyperplanes -/

/-- Negative log-standard-normal cumulative distribution function `z ↦ -log Φ(z)`. -/
noncomputable def negLogStdNormalCdf (z : ℝ) : ℝ := -Real.log (stdNormalCdf z)

theorem negLogStdNormalCdf_def (z : ℝ) : negLogStdNormalCdf z = -Real.log (stdNormalCdf z) := by rfl

/-- `negLogStdNormalCdf` is everywhere strictly positive. -/
theorem negLogStdNormalCdf_pos (z : ℝ) : 0 < negLogStdNormalCdf z := by
  rw [negLogStdNormalCdf_def, neg_pos]
  exact Real.log_neg (stdNormalCdf_pos z) (stdNormalCdf_lt_one z)

/-- Derivative `z ↦ -φ(z) / Φ(z)` of `negLogStdNormalCdf`. -/
noncomputable def negLogStdNormalCdfDeriv (z : ℝ) : ℝ := -stdNormalPdf z / stdNormalCdf z

theorem negLogStdNormalCdfDeriv_def (z : ℝ) :
    negLogStdNormalCdfDeriv z = -stdNormalPdf z / stdNormalCdf z := by rfl

/-- `negLogStdNormalCdfDeriv` is everywhere strictly negative. -/
theorem negLogStdNormalCdfDeriv_neg (z : ℝ) : negLogStdNormalCdfDeriv z < 0 := by
  rw [negLogStdNormalCdfDeriv_def, div_neg_iff]
  exact Or.inr ⟨neg_neg_of_pos (stdNormalPdf_pos z), stdNormalCdf_pos z⟩

/-- The derivative of `negLogStdNormalCdf` at `z` is `negLogStdNormalCdfDeriv z`. -/
theorem hasDerivAt_negLogStdNormalCdf (z : ℝ) :
    HasDerivAt negLogStdNormalCdf (negLogStdNormalCdfDeriv z) z := by
  have hfn : negLogStdNormalCdf = fun u ↦ -Real.log (stdNormalCdf u) :=
    funext negLogStdNormalCdf_def
  rw [hfn, negLogStdNormalCdfDeriv_def]
  convert ((hasDerivAt_stdNormalCdf z).log (stdNormalCdf_pos z).ne').neg using 1; ring

private theorem strictMono_of_hasDerivAt_pos {f f' : ℝ → ℝ}
    (hf : ∀ x : ℝ, HasDerivAt f (f' x) x) (hpos : ∀ x : ℝ, 0 < f' x) : StrictMono f := by
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun x ↦ (hf x).continuousAt
  intro a b hab
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f f' hab hcont.continuousOn (fun x _ ↦ hf x)
  have hsub := (div_pos_iff_of_pos_right (sub_pos.mpr hab)).mp (hc ▸ hpos c)
  linarith

/-- The Gaussian Mill's-ratio quantity `z Φ(z) + φ(z)` is strictly positive for all `z : ℝ`. -/
theorem mul_stdNormalCdf_add_stdNormalPdf_pos (z : ℝ) :
    0 < z * stdNormalCdf z + stdNormalPdf z := by
  have hnonneg : ∀ w : ℝ, 0 ≤ w * stdNormalCdf w + stdNormalPdf w := fun w ↦ by
    rcases le_or_gt 0 w with hw | hw
    · positivity [stdNormalCdf_pos w, stdNormalPdf_pos w]
    · let F : ℝ → ℝ := fun t ↦ (-w) * stdNormalCdf t - stdNormalPdf t
      let F' : ℝ → ℝ := fun t ↦ (t - w) * stdNormalPdf t
      have hF : ∀ t : ℝ, HasDerivAt F (F' t) t := fun t ↦ by
        convert ((hasDerivAt_stdNormalCdf t).const_mul (-w)).sub (hasDerivAt_stdNormalPdf t) using 1
        dsimp [F']; ring
      have hFcont : Continuous F := continuous_iff_continuousAt.mpr fun t ↦ (hF t).continuousAt
      have hFle : ∀ a : ℝ, a < w → F w ≤ (-w) * stdNormalCdf a := fun a haw ↦ by
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F F' haw hFcont.continuousOn
          (fun t _ ↦ hF t)
        have hdiv : (F w - F a) / (w - a) < 0 :=
          hslope ▸ mul_neg_of_neg_of_pos (sub_neg.mpr hc.2) (stdNormalPdf_pos c)
        have hsub : F w - F a < 0 := by
          rcases div_neg_iff.mp hdiv with ⟨_, hneg⟩ | ⟨hneg, _⟩ <;> linarith
        have hpdf := stdNormalPdf_nonneg a
        dsimp [F] at hsub ⊢; linarith
      have hlim : Filter.Tendsto (fun a : ℝ ↦ (-w) * stdNormalCdf a) Filter.atBot (nhds 0) := by
        simp_rw [stdNormalCdf_def]
        simpa using (ProbabilityTheory.tendsto_cdf_atBot
          (ProbabilityTheory.gaussianReal 0 1)).const_mul (-w)
      have hFw : F w ≤ 0 := ge_of_tendsto hlim
        (Filter.eventually_atBot.mpr ⟨w - 1, fun a ha ↦ hFle a (by linarith)⟩)
      dsimp [F] at hFw; linarith
  let ψ : ℝ → ℝ := fun t ↦ t * stdNormalCdf t + stdNormalPdf t
  have hψ : ∀ t : ℝ, HasDerivAt ψ (stdNormalCdf t) t := fun t ↦ by
    convert ((hasDerivAt_id' t).mul (hasDerivAt_stdNormalCdf t)).add (hasDerivAt_stdNormalPdf t)
      using 1; ring
  exact (hnonneg (z - 1)).trans_lt (strictMono_of_hasDerivAt_pos hψ stdNormalCdf_pos (by linarith))

/-- The derivative of `negLogStdNormalCdfDeriv` at `z` is `φ(z) (z Φ(z) + φ(z)) / Φ(z)²`. -/
theorem hasDerivAt_negLogStdNormalCdfDeriv (z : ℝ) :
    HasDerivAt negLogStdNormalCdfDeriv
      (stdNormalPdf z * (z * stdNormalCdf z + stdNormalPdf z) / (stdNormalCdf z) ^ 2) z := by
  have hfn : negLogStdNormalCdfDeriv = fun u ↦ -stdNormalPdf u / stdNormalCdf u :=
    funext negLogStdNormalCdfDeriv_def
  rw [hfn]
  have hnum : HasDerivAt (fun x : ℝ ↦ -stdNormalPdf x) (-(-z * stdNormalPdf z)) z :=
    (hasDerivAt_stdNormalPdf z).neg
  convert hnum.div (hasDerivAt_stdNormalCdf z) (stdNormalCdf_pos z).ne' using 1; ring

/-- The derivative `negLogStdNormalCdfDeriv` of `-log Φ` is strictly increasing on `ℝ`. -/
theorem strictMono_negLogStdNormalCdfDeriv : StrictMono negLogStdNormalCdfDeriv :=
  strictMono_of_hasDerivAt_pos hasDerivAt_negLogStdNormalCdfDeriv fun z ↦
    div_pos (mul_pos (stdNormalPdf_pos z) (mul_stdNormalCdf_add_stdNormalPdf_pos z))
      (sq_pos_of_pos (stdNormalCdf_pos z))

/-- Supporting-line inequality for `negLogStdNormalCdf`. -/
theorem negLogStdNormalCdf_ge_linearApprox (z zHat : ℝ) :
    negLogStdNormalCdf zHat + negLogStdNormalCdfDeriv zHat * (z - zHat) ≤
      negLogStdNormalCdf z := by
  have hcont : Continuous negLogStdNormalCdf :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_negLogStdNormalCdf x).continuousAt
  rcases lt_trichotomy z zHat with hlt | rfl | hgt
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope negLogStdNormalCdf
      negLogStdNormalCdfDeriv hlt hcont.continuousOn (fun x _ ↦ hasDerivAt_negLogStdNormalCdf x)
    have hpos : 0 < zHat - z := sub_pos.mpr hlt
    have hmul := mul_le_mul_of_nonneg_right (strictMono_negLogStdNormalCdfDeriv hc.2).le hpos.le
    rw [hslope, div_mul_cancel₀ _ hpos.ne'] at hmul; linarith
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope negLogStdNormalCdf
      negLogStdNormalCdfDeriv hgt hcont.continuousOn (fun x _ ↦ hasDerivAt_negLogStdNormalCdf x)
    have hpos : 0 < z - zHat := sub_pos.mpr hgt
    have hmul := mul_le_mul_of_nonneg_right (strictMono_negLogStdNormalCdfDeriv hc.1).le hpos.le
    rw [hslope, div_mul_cancel₀ _ hpos.ne'] at hmul; linarith

/-- The function `negLogStdNormalCdf` (`z ↦ -log Φ(z)`) is convex on `ℝ`. -/
theorem convexOn_negLogStdNormalCdf : ConvexOn ℝ Set.univ negLogStdNormalCdf := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hax := mul_le_mul_of_nonneg_left (negLogStdNormalCdf_ge_linearApprox x (a * x + b * y)) ha
  have hby := mul_le_mul_of_nonneg_left (negLogStdNormalCdf_ge_linearApprox y (a * x + b * y)) hb
  have hkey : a * (negLogStdNormalCdf (a * x + b * y) +
        negLogStdNormalCdfDeriv (a * x + b * y) * (x - (a * x + b * y))) +
      b * (negLogStdNormalCdf (a * x + b * y) +
        negLogStdNormalCdfDeriv (a * x + b * y) * (y - (a * x + b * y))) =
      (a + b) * negLogStdNormalCdf (a * x + b * y) +
        negLogStdNormalCdfDeriv (a * x + b * y) * (1 - (a + b)) * (a * x + b * y) := by ring
  simp only [smul_eq_mul]
  rw [hab, one_mul, sub_self, mul_zero, zero_mul, add_zero] at hkey; linarith

/-! ### 2. Per-antenna gradient, convexity, linear cuts, and MILP reformulation -/

/-- Expresses `mlTermLoss` in terms of `negLogStdNormalCdf`. -/
theorem mlTermLoss_eq_negLogStdNormalCdf {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (r : Fin M → ℝ) (σ : ℝ) (i : Fin M) (x : Fin N → ℝ) :
    mlTermLoss H r σ i x = negLogStdNormalCdf (dotProduct (signedRow H r i) x / σ) := by
  rw [mlTermLoss_def, negLogStdNormalCdf_def]

/-- Gradient vector `∇g_i(x) = -(φ(b_iᵀ x / σ) / Φ(b_iᵀ x / σ)) (b_i / σ)` of `g_i(x)`. -/
noncomputable def mlTermGrad {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ)
    (σ : ℝ) (i : Fin M) (x : Fin N → ℝ) : Fin N → ℝ :=
  fun j ↦ (negLogStdNormalCdfDeriv (dotProduct (signedRow H r i) x / σ) / σ) * signedRow H r i j

theorem mlTermGrad_def {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ)
    (σ : ℝ) (i : Fin M) (x : Fin N → ℝ) : mlTermGrad H r σ i x =
      fun j ↦ (negLogStdNormalCdfDeriv (dotProduct (signedRow H r i) x / σ) / σ) *
        signedRow H r i j := by rfl

@[simp]
theorem mlTermGrad_apply {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ)
    (σ : ℝ) (i : Fin M) (x : Fin N → ℝ) (j : Fin N) : mlTermGrad H r σ i x j =
      (negLogStdNormalCdfDeriv (dotProduct (signedRow H r i) x / σ) / σ) *
        signedRow H r i j := by rfl

/-- Euclidean `HasGradientAt` theorem for each per-antenna ML loss `g_i` on
`EuclideanSpace ℝ (Fin N)`. -/
theorem hasGradientAt_mlTermLoss {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ)
    (σ : ℝ) (i : Fin M) (x : EuclideanSpace ℝ (Fin N)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin N) ↦ mlTermLoss H r σ i y.ofLp)
      (WithLp.toLp 2 (mlTermGrad H r σ i x.ofLp)) x := by
  let bScaled : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun j : Fin N ↦ signedRow H r i j / σ
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin N)) :=
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) bScaled
  have hL_apply : ∀ y : EuclideanSpace ℝ (Fin N),
      L y = dotProduct (signedRow H r i) y.ofLp / σ := fun y ↦ by
    change inner ℝ bScaled y = dotProduct (signedRow H r i) y.ofLp / σ
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, dotProduct,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change y.ofLp j * (signedRow H r i j / σ) = signedRow H r i j * y.ofLp j / σ; ring
  have hfn : (fun y : EuclideanSpace ℝ (Fin N) ↦ mlTermLoss H r σ i y.ofLp) =
      negLogStdNormalCdf ∘ L := by ext y; simp [mlTermLoss_eq_negLogStdNormalCdf, hL_apply]
  rw [hfn, hasGradientAt_iff_hasFDerivAt]
  convert (hasDerivAt_negLogStdNormalCdf (L x)).comp_hasFDerivAt x L.hasFDerivAt using 1
  change InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))
      (WithLp.toLp 2 (mlTermGrad H r σ i x.ofLp)) = negLogStdNormalCdfDeriv (L x) • L
  rw [← map_smul]; congr 1; ext j
  change mlTermGrad H r σ i x.ofLp j = negLogStdNormalCdfDeriv (L x) * (signedRow H r i j / σ)
  rw [mlTermGrad_apply, hL_apply]; ring

/-- Each per-antenna ML loss `mlTermLoss H r σ i` is convex on `Fin N → ℝ`. -/
theorem convexOn_mlTermLoss {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ)
    (σ : ℝ) (i : Fin M) : ConvexOn ℝ Set.univ (mlTermLoss H r σ i) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [mlTermLoss_eq_negLogStdNormalCdf]
  have hlin : dotProduct (signedRow H r i) (a • x + b • y) / σ =
      a * (dotProduct (signedRow H r i) x / σ) + b * (dotProduct (signedRow H r i) y / σ) := by
    simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact congrArg (· / σ) (Finset.sum_congr rfl fun _ _ ↦ by ring)
  rw [hlin]
  simpa only [smul_eq_mul] using convexOn_negLogStdNormalCdf.2 trivial trivial ha hb hab

/-- Inner product of `mlTermGrad H r σ i xHat` with a displacement `x - xHat`. -/
theorem dotProduct_mlTermGrad_sub {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ)
    (σ : ℝ) (i : Fin M) (xHat x : Fin N → ℝ) :
    dotProduct (mlTermGrad H r σ i xHat) (x - xHat) =
      negLogStdNormalCdfDeriv (dotProduct (signedRow H r i) xHat / σ) *
        (dotProduct (signedRow H r i) x / σ - dotProduct (signedRow H r i) xHat / σ) := by
  have hsum : dotProduct (signedRow H r i) x - dotProduct (signedRow H r i) xHat =
      ∑ j : Fin N, signedRow H r i j * (x j - xHat j) := by
    simp only [dotProduct, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [← sub_div, hsum, mul_div_left_comm, Finset.sum_mul]
  simp only [dotProduct, mlTermGrad_apply, Pi.sub_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- First-order supporting-hyperplane linear approximation of `g_i` at `xHat`. -/
noncomputable def mlTermLinearApprox {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ)
    (σ : ℝ) (i : Fin M) (xHat x : Fin N → ℝ) : ℝ :=
  mlTermLoss H r σ i xHat + dotProduct (mlTermGrad H r σ i xHat) (x - xHat)

theorem mlTermLinearApprox_def {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ)
    (σ : ℝ) (i : Fin M) (xHat x : Fin N → ℝ) : mlTermLinearApprox H r σ i xHat x =
      mlTermLoss H r σ i xHat + dotProduct (mlTermGrad H r σ i xHat) (x - xHat) := by rfl

/-- The linear approximation `mlTermLinearApprox` is exact at `xHat = x`. -/
@[simp]
theorem mlTermLinearApprox_self {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ)
    (σ : ℝ) (i : Fin M) (x : Fin N → ℝ) :
    mlTermLinearApprox H r σ i x x = mlTermLoss H r σ i x := by
  rw [mlTermLinearApprox_def, sub_self, dotProduct_zero, add_zero]

/-- Supporting-hyperplane inequality: `mlTermLinearApprox` underestimates `mlTermLoss`. -/
theorem mlTermLinearApprox_le_mlTermLoss {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (r : Fin M → ℝ) (σ : ℝ) (i : Fin M) (xHat x : Fin N → ℝ) :
    mlTermLinearApprox H r σ i xHat x ≤ mlTermLoss H r σ i x := by
  rw [mlTermLinearApprox_def, dotProduct_mlTermGrad_sub, mlTermLoss_eq_negLogStdNormalCdf,
    mlTermLoss_eq_negLogStdNormalCdf]
  exact negLogStdNormalCdf_ge_linearApprox
    (dotProduct (signedRow H r i) x / σ) (dotProduct (signedRow H r i) xHat / σ)

/-- Continuity of `x ↦ mlTermLinearApprox H r σ i xHat x` on `Fin N → ℝ`. -/
theorem continuous_mlTermLinearApprox {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (r : Fin M → ℝ) (σ : ℝ) (i : Fin M) (xHat : Fin N → ℝ) :
    Continuous (mlTermLinearApprox H r σ i xHat) := by
  have hfn : mlTermLinearApprox H r σ i xHat = fun x : Fin N → ℝ ↦
      mlTermLoss H r σ i xHat + ∑ j : Fin N, mlTermGrad H r σ i xHat j * (x j - xHat j) := by
    ext x; rw [mlTermLinearApprox_def, dotProduct]; rfl
  rw [hfn]; fun_prop

/-- Linear epigraph objective `∑ i, w_i` on auxiliary slack variables `w : Fin M → ℝ`. -/
def epigraphObj {M : ℕ} (w : Fin M → ℝ) : ℝ := ∑ i : Fin M, w i

theorem epigraphObj_def {M : ℕ} (w : Fin M → ℝ) : epigraphObj w = ∑ i : Fin M, w i := by rfl

/-- Feasibility predicate for the nonlinear epigraph reformulation of one-bit ML detection. -/
def IsML2Feasible {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ)
    (σ : ℝ) (x : Fin N → ℝ) (w : Fin M → ℝ) : Prop :=
  IsBinaryVec x ∧ ∀ i : Fin M, mlTermLoss H r σ i x ≤ w i

theorem isML2Feasible_iff {M N : ℕ} {H : Matrix (Fin M) (Fin N) ℝ} {r : Fin M → ℝ}
    {σ : ℝ} {x : Fin N → ℝ} {w : Fin M → ℝ} :
    IsML2Feasible H r σ x w ↔ IsBinaryVec x ∧ ∀ i : Fin M, mlTermLoss H r σ i x ≤ w i := by rfl

/-- Optimality predicate for the nonlinear epigraph reformulation of one-bit ML detection. -/
def IsML2Optimal {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ)
    (σ : ℝ) (xStar : Fin N → ℝ) (wStar : Fin M → ℝ) : Prop :=
  IsML2Feasible H r σ xStar wStar ∧
    ∀ (x : Fin N → ℝ) (w : Fin M → ℝ), IsML2Feasible H r σ x w → epigraphObj wStar ≤ epigraphObj w

theorem isML2Optimal_iff {M N : ℕ} {H : Matrix (Fin M) (Fin N) ℝ} {r : Fin M → ℝ}
    {σ : ℝ} {xStar : Fin N → ℝ} {wStar : Fin M → ℝ} : IsML2Optimal H r σ xStar wStar ↔
      IsML2Feasible H r σ xStar wStar ∧ ∀ (x : Fin N → ℝ) (w : Fin M → ℝ),
        IsML2Feasible H r σ x w → epigraphObj wStar ≤ epigraphObj w := by rfl

/-- Feasibility predicate for the full MILP reformulation of one-bit ML detection. -/
def IsML3Feasible {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ)
    (σ : ℝ) (x : Fin N → ℝ) (w : Fin M → ℝ) : Prop :=
  IsBinaryVec x ∧
    ∀ (i : Fin M) (xHat : Fin N → ℝ), IsBinaryVec xHat → mlTermLinearApprox H r σ i xHat x ≤ w i

theorem isML3Feasible_iff {M N : ℕ} {H : Matrix (Fin M) (Fin N) ℝ} {r : Fin M → ℝ}
    {σ : ℝ} {x : Fin N → ℝ} {w : Fin M → ℝ} : IsML3Feasible H r σ x w ↔ IsBinaryVec x ∧
      ∀ (i : Fin M) (xHat : Fin N → ℝ),
        IsBinaryVec xHat → mlTermLinearApprox H r σ i xHat x ≤ w i := by rfl

/-- Optimality predicate for the full MILP reformulation of one-bit ML detection. -/
def IsML3Optimal {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ)
    (σ : ℝ) (xStar : Fin N → ℝ) (wStar : Fin M → ℝ) : Prop :=
  IsML3Feasible H r σ xStar wStar ∧
    ∀ (x : Fin N → ℝ) (w : Fin M → ℝ), IsML3Feasible H r σ x w → epigraphObj wStar ≤ epigraphObj w

theorem isML3Optimal_iff {M N : ℕ} {H : Matrix (Fin M) (Fin N) ℝ} {r : Fin M → ℝ}
    {σ : ℝ} {xStar : Fin N → ℝ} {wStar : Fin M → ℝ} : IsML3Optimal H r σ xStar wStar ↔
      IsML3Feasible H r σ xStar wStar ∧ ∀ (x : Fin N → ℝ) (w : Fin M → ℝ),
        IsML3Feasible H r σ x w → epigraphObj wStar ≤ epigraphObj w := by rfl

/-- The nonlinear epigraph problem and the full MILP reformulation have identical feasible sets. -/
theorem isML2Feasible_iff_isML3Feasible {M N : ℕ} {H : Matrix (Fin M) (Fin N) ℝ}
    {r : Fin M → ℝ} {σ : ℝ} {x : Fin N → ℝ} {w : Fin M → ℝ} :
    IsML2Feasible H r σ x w ↔ IsML3Feasible H r σ x w := by
  rw [isML2Feasible_iff, isML3Feasible_iff]
  refine ⟨fun ⟨hx, hw⟩ ↦ ⟨hx, fun i xHat _ ↦
    (mlTermLinearApprox_le_mlTermLoss H r σ i xHat x).trans (hw i)⟩,
    fun ⟨hx, hw⟩ ↦ ⟨hx, fun i ↦ ?_⟩⟩
  simpa only [mlTermLinearApprox_self] using hw i x hx

/-- The nonlinear epigraph problem and the full MILP reformulation have identical optimal pairs. -/
theorem isML2Optimal_iff_isML3Optimal {M N : ℕ} {H : Matrix (Fin M) (Fin N) ℝ}
    {r : Fin M → ℝ} {σ : ℝ} {xStar : Fin N → ℝ} {wStar : Fin M → ℝ} :
    IsML2Optimal H r σ xStar wStar ↔ IsML3Optimal H r σ xStar wStar := by
  simp only [isML2Optimal_iff, isML3Optimal_iff, isML2Feasible_iff_isML3Feasible]

/-- Equivalence between the nonlinear epigraph problem and discrete one-bit ML detection. -/
theorem isML2Optimal_iff_isMLOptimal {M N : ℕ} {H : Matrix (Fin M) (Fin N) ℝ}
    {r : Fin M → ℝ} {σ : ℝ} {xStar : Fin N → ℝ} {wStar : Fin M → ℝ} :
    IsML2Optimal H r σ xStar wStar ↔
      IsMLOptimal H r σ xStar ∧ wStar = fun i ↦ mlTermLoss H r σ i xStar := by
  rw [isML2Optimal_iff, isMLOptimal_iff]
  constructor
  · rintro ⟨hFeasStar, hmin⟩
    obtain ⟨hxStar, hwStar⟩ := isML2Feasible_iff.mp hFeasStar
    have hObjLe : mlObjective H r σ xStar ≤ epigraphObj wStar := by
      rw [mlObjective_def, epigraphObj_def]; exact Finset.sum_le_sum fun i _ ↦ hwStar i
    have hEpiLe : epigraphObj wStar ≤ mlObjective H r σ xStar := by
      rw [mlObjective_def, ← epigraphObj_def]
      exact hmin xStar _ (isML2Feasible_iff.mpr ⟨hxStar, fun _ ↦ le_rfl⟩)
    have hwEq : wStar = fun i ↦ mlTermLoss H r σ i xStar := funext fun i ↦ by
      have hdiff : (∑ j : Fin M, (wStar j - mlTermLoss H r σ j xStar)) = 0 := by
        rw [Finset.sum_sub_distrib, ← epigraphObj_def, ← mlObjective_def]; linarith
      have hi0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sub_nonneg.mpr (hwStar j))).mp
        hdiff i (Finset.mem_univ i)
      linarith
    refine ⟨⟨hxStar, fun x hx ↦ hObjLe.trans ?_⟩, hwEq⟩
    rw [mlObjective_def, ← epigraphObj_def]
    exact hmin x _ (isML2Feasible_iff.mpr ⟨hx, fun _ ↦ le_rfl⟩)
  · rintro ⟨⟨hxStar, hOpt⟩, rfl⟩
    refine ⟨isML2Feasible_iff.mpr ⟨hxStar, fun _ ↦ le_rfl⟩, fun x w hFeas ↦ ?_⟩
    obtain ⟨hx, hw⟩ := isML2Feasible_iff.mp hFeas
    rw [epigraphObj_def, ← mlObjective_def]
    exact (hOpt x hx).trans (by
      rw [mlObjective_def, epigraphObj_def]; exact Finset.sum_le_sum fun i _ ↦ hw i)

/-- Equivalence between the full MILP reformulation and discrete one-bit ML detection. -/
theorem isML3Optimal_iff_isMLOptimal {M N : ℕ} {H : Matrix (Fin M) (Fin N) ℝ}
    {r : Fin M → ℝ} {σ : ℝ} {xStar : Fin N → ℝ} {wStar : Fin M → ℝ} :
    IsML3Optimal H r σ xStar wStar ↔
      IsMLOptimal H r σ xStar ∧ wStar = fun i ↦ mlTermLoss H r σ i xStar :=
  isML2Optimal_iff_isML3Optimal.symm.trans isML2Optimal_iff_isMLOptimal

/-- Projection equivalence between the full MILP reformulation and discrete one-bit ML detection. -/
theorem exists_isML3Optimal_iff_isMLOptimal {M N : ℕ} {H : Matrix (Fin M) (Fin N) ℝ}
    {r : Fin M → ℝ} {σ : ℝ} {xStar : Fin N → ℝ} :
    (∃ wStar : Fin M → ℝ, IsML3Optimal H r σ xStar wStar) ↔ IsMLOptimal H r σ xStar := by
  simp only [isML3Optimal_iff_isMLOptimal]
  exact ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦ ⟨_, h, rfl⟩⟩

/-- Existence of a global optimal pair `(xStar, wStar)` for the full MILP reformulation. -/
theorem exists_isML3Optimal {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ) (σ : ℝ) :
    ∃ (xStar : Fin N → ℝ) (wStar : Fin M → ℝ),
      IsML3Optimal H r σ xStar wStar ∧ epigraphObj wStar = mlMinVal H r σ := by
  obtain ⟨xStar, hML, hVal⟩ := exists_isMLOptimal H r σ
  refine ⟨xStar, fun i ↦ mlTermLoss H r σ i xStar, isML3Optimal_iff_isMLOptimal.mpr ⟨hML, rfl⟩, ?_⟩
  rw [epigraphObj_def, ← mlObjective_def, hVal]

/-- Every globally feasible pair `(x, w)` of the full MILP reformulation bounds `mlMinVal` above. -/
theorem mlMinVal_le_epigraphObj_of_isML3Feasible {M N : ℕ} {H : Matrix (Fin M) (Fin N) ℝ}
    {r : Fin M → ℝ} {σ : ℝ} {x : Fin N → ℝ} {w : Fin M → ℝ} (hFeas : IsML3Feasible H r σ x w) :
    mlMinVal H r σ ≤ epigraphObj w := by
  obtain ⟨hx, hw⟩ := isML2Feasible_iff.mp (isML2Feasible_iff_isML3Feasible.mpr hFeas)
  refine (mlMinVal_le_of_isBinaryVec hx).trans ?_
  rw [mlObjective_def, epigraphObj_def]; exact Finset.sum_le_sum fun i _ ↦ hw i

/-! ### 3. Delayed constraint generation framework -/

/-- The finite index set `C = Fin M × {-1, 1}^N` of all supporting-hyperplane constraints. -/
noncomputable def mlConstraintIndexFinset (M N : ℕ) : Finset (Fin M × (Fin N → ℝ)) :=
  Finset.univ ×ˢ binaryVecFinset N

theorem mlConstraintIndexFinset_def (M N : ℕ) :
    mlConstraintIndexFinset M N = Finset.univ ×ˢ binaryVecFinset N := by rfl

@[simp]
theorem mem_mlConstraintIndexFinset_iff {M N : ℕ} {p : Fin M × (Fin N → ℝ)} :
    p ∈ mlConstraintIndexFinset M N ↔ IsBinaryVec p.2 := by
  rw [mlConstraintIndexFinset_def, Finset.mem_product, mem_binaryVecFinset_iff]; simp

/-- The total number of supporting-hyperplane constraints in the full MILP is `M * 2 ^ N`. -/
theorem card_mlConstraintIndexFinset (M N : ℕ) :
    (mlConstraintIndexFinset M N).card = M * 2 ^ N := by
  rw [mlConstraintIndexFinset_def, Finset.card_product, Finset.card_univ, Fintype.card_fin,
    card_binaryVecFinset]

/-- Antenna-coverage condition stating that `S` contains at least one cut for every antenna `i`. -/
def CoversAllAntennas {M N : ℕ} (S : Finset (Fin M × (Fin N → ℝ))) : Prop :=
  ∀ i : Fin M, ∃ xHat : Fin N → ℝ, (i, xHat) ∈ S

theorem coversAllAntennas_iff {M N : ℕ} {S : Finset (Fin M × (Fin N → ℝ))} :
    CoversAllAntennas S ↔ ∀ i : Fin M, ∃ xHat : Fin N → ℝ, (i, xHat) ∈ S := by rfl

/-- The full constraint set `mlConstraintIndexFinset M N` covers all receive antennas. -/
theorem coversAllAntennas_mlConstraintIndexFinset (M N : ℕ) :
    CoversAllAntennas (mlConstraintIndexFinset M N) := by
  rw [coversAllAntennas_iff]; intro i
  obtain ⟨xHat, hxHat⟩ := binaryVecFinset_nonempty N
  exact ⟨xHat, mem_mlConstraintIndexFinset_iff.mpr (mem_binaryVecFinset_iff.mp hxHat)⟩

/-- Monotonicity of `CoversAllAntennas` under finset inclusion. -/
theorem CoversAllAntennas.mono {M N : ℕ} {S T : Finset (Fin M × (Fin N → ℝ))}
    (hCov : CoversAllAntennas S) (hST : S ⊆ T) : CoversAllAntennas T := by
  rw [coversAllAntennas_iff] at hCov ⊢
  exact fun i ↦ let ⟨xHat, hxHat⟩ := hCov i; ⟨xHat, hST hxHat⟩

/-- Pointwise tight slack `w_i(x) = max_{(i, xHat) ∈ S} (g_i(xHat) + ⟨∇g_i(xHat), x - xHat⟩)`. -/
noncomputable def tightCutSlack {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ)
    (σ : ℝ) (S : Finset (Fin M × (Fin N → ℝ))) (hCov : CoversAllAntennas S)
    (x : Fin N → ℝ) (i : Fin M) : ℝ := by
  classical
  exact (S.filter fun p ↦ p.1 = i).sup'
    (let ⟨xHat, hxHat⟩ := coversAllAntennas_iff.mp hCov i
     ⟨(i, xHat), Finset.mem_filter.mpr ⟨hxHat, rfl⟩⟩)
    (fun p ↦ mlTermLinearApprox H r σ i p.2 x)

/-- Every active cut `p ∈ S` is satisfied by `tightCutSlack H r σ S hCov x`. -/
theorem mlTermLinearApprox_le_tightCutSlack {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (r : Fin M → ℝ) (σ : ℝ) {S : Finset (Fin M × (Fin N → ℝ))} (hCov : CoversAllAntennas S)
    (x : Fin N → ℝ) {p : Fin M × (Fin N → ℝ)} (hp : p ∈ S) :
    mlTermLinearApprox H r σ p.1 p.2 x ≤ tightCutSlack H r σ S hCov x p.1 := by
  classical
  rw [tightCutSlack]
  exact Finset.le_sup' (f := fun q : Fin M × (Fin N → ℝ) ↦ mlTermLinearApprox H r σ p.1 q.2 x)
    ((Finset.mem_filter (p := fun q : Fin M × (Fin N → ℝ) ↦ q.1 = p.1)).mpr ⟨hp, rfl⟩)

/-- Any slack vector `w` satisfying all cuts in `S` dominates `tightCutSlack` coordinatewise. -/
theorem tightCutSlack_le {M N : ℕ} {H : Matrix (Fin M) (Fin N) ℝ}
    {r : Fin M → ℝ} {σ : ℝ} {S : Finset (Fin M × (Fin N → ℝ))} (hCov : CoversAllAntennas S)
    {x : Fin N → ℝ} {w : Fin M → ℝ}
    (hw : ∀ p ∈ S, mlTermLinearApprox H r σ p.1 p.2 x ≤ w p.1) (i : Fin M) :
    tightCutSlack H r σ S hCov x i ≤ w i := by
  classical
  rw [tightCutSlack]; refine Finset.sup'_le _ _ fun p hp ↦ ?_
  obtain ⟨hpS, rfl⟩ := Finset.mem_filter.mp hp; exact hw p hpS

/-- Any slack vector `w` satisfying all cuts in `S` dominates `tightCutSlack` in `epigraphObj`. -/
theorem epigraphObj_tightCutSlack_le {M N : ℕ} {H : Matrix (Fin M) (Fin N) ℝ}
    {r : Fin M → ℝ} {σ : ℝ} {S : Finset (Fin M × (Fin N → ℝ))} (hCov : CoversAllAntennas S)
    {x : Fin N → ℝ} {w : Fin M → ℝ}
    (hw : ∀ p ∈ S, mlTermLinearApprox H r σ p.1 p.2 x ≤ w p.1) :
    epigraphObj (tightCutSlack H r σ S hCov x) ≤ epigraphObj w := by
  rw [epigraphObj_def, epigraphObj_def]
  exact Finset.sum_le_sum fun i _ ↦ tightCutSlack_le hCov hw i

/-- Continuity of `x ↦ epigraphObj (tightCutSlack H r σ S hCov x)` on `Fin N → ℝ`. -/
theorem continuous_epigraphObj_tightCutSlack {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (r : Fin M → ℝ) (σ : ℝ) {S : Finset (Fin M × (Fin N → ℝ))} (hCov : CoversAllAntennas S) :
    Continuous (fun x : Fin N → ℝ ↦ epigraphObj (tightCutSlack H r σ S hCov x)) := by
  classical
  have hcoord : ∀ i : Fin M, Continuous (fun x : Fin N → ℝ ↦ tightCutSlack H r σ S hCov x i) := by
    intro i
    have hi : (fun x : Fin N → ℝ ↦ tightCutSlack H r σ S hCov x i) =
        (S.filter fun p ↦ p.1 = i).sup'
          (let ⟨xHat, hxHat⟩ := coversAllAntennas_iff.mp hCov i
           ⟨(i, xHat), Finset.mem_filter.mpr ⟨hxHat, rfl⟩⟩)
          (fun p x ↦ mlTermLinearApprox H r σ i p.2 x) := by
      ext x; rw [tightCutSlack, Finset.sup'_apply]
    rw [hi]; exact Continuous.finset_sup' _ fun p _ ↦ continuous_mlTermLinearApprox H r σ i p.2
  have hfn : (fun x : Fin N → ℝ ↦ epigraphObj (tightCutSlack H r σ S hCov x)) =
      fun x ↦ ∑ i : Fin M, tightCutSlack H r σ S hCov x i := funext fun _ ↦ epigraphObj_def _
  rw [hfn]; fun_prop

/-- Feasibility predicate for the relaxed MILP problem over an active constraint subset `S`. -/
def IsRelaxedMILPFeasible {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ)
    (σ : ℝ) (S : Finset (Fin M × (Fin N → ℝ))) (x : Fin N → ℝ) (w : Fin M → ℝ) : Prop :=
  IsBinaryVec x ∧ ∀ p ∈ S, mlTermLinearApprox H r σ p.1 p.2 x ≤ w p.1

theorem isRelaxedMILPFeasible_iff {M N : ℕ} {H : Matrix (Fin M) (Fin N) ℝ} {r : Fin M → ℝ}
    {σ : ℝ} {S : Finset (Fin M × (Fin N → ℝ))} {x : Fin N → ℝ} {w : Fin M → ℝ} :
    IsRelaxedMILPFeasible H r σ S x w ↔
      IsBinaryVec x ∧ ∀ p ∈ S, mlTermLinearApprox H r σ p.1 p.2 x ≤ w p.1 := by rfl

/-- Optimality predicate for the relaxed MILP problem over an active constraint subset `S`. -/
def IsRelaxedMILPOptimal {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ)
    (σ : ℝ) (S : Finset (Fin M × (Fin N → ℝ))) (xBar : Fin N → ℝ) (wBar : Fin M → ℝ) : Prop :=
  IsRelaxedMILPFeasible H r σ S xBar wBar ∧ ∀ (x : Fin N → ℝ) (w : Fin M → ℝ),
    IsRelaxedMILPFeasible H r σ S x w → epigraphObj wBar ≤ epigraphObj w

theorem isRelaxedMILPOptimal_iff {M N : ℕ} {H : Matrix (Fin M) (Fin N) ℝ} {r : Fin M → ℝ}
    {σ : ℝ} {S : Finset (Fin M × (Fin N → ℝ))} {xBar : Fin N → ℝ} {wBar : Fin M → ℝ} :
    IsRelaxedMILPOptimal H r σ S xBar wBar ↔ IsRelaxedMILPFeasible H r σ S xBar wBar ∧
      ∀ (x : Fin N → ℝ) (w : Fin M → ℝ),
        IsRelaxedMILPFeasible H r σ S x w → epigraphObj wBar ≤ epigraphObj w := by rfl

/-- Attainment of an optimal solution `(xBar, wBar)` for the relaxed MILP whenever `S` covers all
receive antennas. -/
theorem exists_isRelaxedMILPOptimal {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (r : Fin M → ℝ) (σ : ℝ) {S : Finset (Fin M × (Fin N → ℝ))} (hCov : CoversAllAntennas S) :
    ∃ (xBar : Fin N → ℝ) (wBar : Fin M → ℝ), IsRelaxedMILPOptimal H r σ S xBar wBar := by
  obtain ⟨xBar, hxBarMem, hxBarMin⟩ := Finset.exists_mem_eq_inf' (binaryVecFinset_nonempty N)
    (fun x ↦ epigraphObj (tightCutSlack H r σ S hCov x))
  refine ⟨xBar, tightCutSlack H r σ S hCov xBar, isRelaxedMILPOptimal_iff.mpr
    ⟨isRelaxedMILPFeasible_iff.mpr ⟨mem_binaryVecFinset_iff.mp hxBarMem,
      fun p hp ↦ mlTermLinearApprox_le_tightCutSlack H r σ hCov xBar hp⟩, fun x w hFeas ↦ ?_⟩⟩
  obtain ⟨hxBin, hw⟩ := isRelaxedMILPFeasible_iff.mp hFeas
  exact (hxBarMin ▸ Finset.inf'_le _ (mem_binaryVecFinset_iff.mpr hxBin)).trans
    (epigraphObj_tightCutSlack_le hCov hw)

/-- Any feasible solution of the full MILP problem is feasible for the relaxed MILP over `S ⊆ C`. -/
theorem isRelaxedMILPFeasible_of_isML3Feasible {M N : ℕ} {H : Matrix (Fin M) (Fin N) ℝ}
    {r : Fin M → ℝ} {σ : ℝ} {S : Finset (Fin M × (Fin N → ℝ))}
    (hS : S ⊆ mlConstraintIndexFinset M N) {x : Fin N → ℝ} {w : Fin M → ℝ}
    (h : IsML3Feasible H r σ x w) : IsRelaxedMILPFeasible H r σ S x w := by
  obtain ⟨hx, hw⟩ := isML3Feasible_iff.mp h
  exact isRelaxedMILPFeasible_iff.mpr
    ⟨hx, fun p hp ↦ hw p.1 p.2 (mem_mlConstraintIndexFinset_iff.mp (hS hp))⟩

/-- Lower-bound property of the relaxed MILP over `S ⊆ C`. -/
theorem epigraphObj_le_of_isRelaxedMILPOptimal {M N : ℕ} {H : Matrix (Fin M) (Fin N) ℝ}
    {r : Fin M → ℝ} {σ : ℝ} {S : Finset (Fin M × (Fin N → ℝ))}
    (hS : S ⊆ mlConstraintIndexFinset M N) {xBar : Fin N → ℝ} {wBar : Fin M → ℝ}
    (hBar : IsRelaxedMILPOptimal H r σ S xBar wBar)
    {xStar : Fin N → ℝ} {wStar : Fin M → ℝ} (hStar : IsML3Optimal H r σ xStar wStar) :
    epigraphObj wBar ≤ epigraphObj wStar :=
  (isRelaxedMILPOptimal_iff.mp hBar).2 xStar wStar
    (isRelaxedMILPFeasible_of_isML3Feasible hS (isML3Optimal_iff.mp hStar).1)

/-- Optimality certificate: if `(xBar, wBar)` is relaxed-MILP optimal over `S ⊆ C` and satisfies
`g_i(xBar) ≤ wBar_i` for all `i`, then `(xBar, wBar)` is optimal for the full MILP. -/
theorem isML3Optimal_of_isRelaxedMILPOptimal {M N : ℕ} {H : Matrix (Fin M) (Fin N) ℝ}
    {r : Fin M → ℝ} {σ : ℝ} {S : Finset (Fin M × (Fin N → ℝ))}
    (hS : S ⊆ mlConstraintIndexFinset M N) {xBar : Fin N → ℝ} {wBar : Fin M → ℝ}
    (hBar : IsRelaxedMILPOptimal H r σ S xBar wBar)
    (hTight : ∀ i : Fin M, mlTermLoss H r σ i xBar ≤ wBar i) :
    IsML3Optimal H r σ xBar wBar := by
  obtain ⟨hBarFeas, hBarMin⟩ := isRelaxedMILPOptimal_iff.mp hBar
  have hML3Feas : IsML3Feasible H r σ xBar wBar := isML2Feasible_iff_isML3Feasible.mp
    (isML2Feasible_iff.mpr ⟨(isRelaxedMILPFeasible_iff.mp hBarFeas).1, hTight⟩)
  exact isML3Optimal_iff.mpr
    ⟨hML3Feas, fun x w hFeas ↦ hBarMin x w (isRelaxedMILPFeasible_of_isML3Feasible hS hFeas)⟩

/-- Under `∀ i, g_i(xBar) ≤ wBar_i`, the relaxed MILP optimizer `xBar` is ML-optimal. -/
theorem isMLOptimal_of_isRelaxedMILPOptimal {M N : ℕ} {H : Matrix (Fin M) (Fin N) ℝ}
    {r : Fin M → ℝ} {σ : ℝ} {S : Finset (Fin M × (Fin N → ℝ))}
    (hS : S ⊆ mlConstraintIndexFinset M N) {xBar : Fin N → ℝ} {wBar : Fin M → ℝ}
    (hBar : IsRelaxedMILPOptimal H r σ S xBar wBar)
    (hTight : ∀ i : Fin M, mlTermLoss H r σ i xBar ≤ wBar i) : IsMLOptimal H r σ xBar :=
  (isML3Optimal_iff_isMLOptimal.mp (isML3Optimal_of_isRelaxedMILPOptimal hS hBar hTight)).1

/-- Set of violated supporting-hyperplane cuts `{(i, xBar) | wBar_i < g_i(xBar)}`. -/
noncomputable def violatedCuts {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ)
    (σ : ℝ) (xBar : Fin N → ℝ) (wBar : Fin M → ℝ) : Finset (Fin M × (Fin N → ℝ)) := by
  classical
  exact (Finset.univ.filter (fun i : Fin M ↦ wBar i < mlTermLoss H r σ i xBar)).map
    ⟨fun i ↦ (i, xBar), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩

@[simp]
theorem mem_violatedCuts_iff {M N : ℕ} {H : Matrix (Fin M) (Fin N) ℝ} {r : Fin M → ℝ}
    {σ : ℝ} {xBar : Fin N → ℝ} {wBar : Fin M → ℝ} {p : Fin M × (Fin N → ℝ)} :
    p ∈ violatedCuts H r σ xBar wBar ↔
      p.2 = xBar ∧ wBar p.1 < mlTermLoss H r σ p.1 xBar := by
  classical
  rw [violatedCuts, Finset.mem_map]
  exact ⟨fun ⟨_, hi, hEq⟩ ↦ hEq ▸ ⟨rfl, (Finset.mem_filter.mp hi).2⟩,
    fun ⟨hp2, hlt⟩ ↦ ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, Prod.ext rfl hp2.symm⟩⟩

/-- One iteration update `S ← S ∪ violatedCuts` of delayed constraint generation. -/
noncomputable def delayedConstraintStep {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (r : Fin M → ℝ) (σ : ℝ) (S : Finset (Fin M × (Fin N → ℝ)))
    (xBar : Fin N → ℝ) (wBar : Fin M → ℝ) : Finset (Fin M × (Fin N → ℝ)) := by
  classical
  exact S ∪ violatedCuts H r σ xBar wBar

@[simp]
theorem mem_delayedConstraintStep_iff {M N : ℕ} {H : Matrix (Fin M) (Fin N) ℝ}
    {r : Fin M → ℝ} {σ : ℝ} {S : Finset (Fin M × (Fin N → ℝ))}
    {xBar : Fin N → ℝ} {wBar : Fin M → ℝ} {p : Fin M × (Fin N → ℝ)} :
    p ∈ delayedConstraintStep H r σ S xBar wBar ↔
      p ∈ S ∨ p ∈ violatedCuts H r σ xBar wBar := by
  classical
  rw [delayedConstraintStep, Finset.mem_union]

/-- `delayedConstraintStep` preserves `CoversAllAntennas`. -/
theorem coversAllAntennas_delayedConstraintStep {M N : ℕ} {H : Matrix (Fin M) (Fin N) ℝ}
    {r : Fin M → ℝ} {σ : ℝ} {S : Finset (Fin M × (Fin N → ℝ))}
    (hCov : CoversAllAntennas S) (xBar : Fin N → ℝ) (wBar : Fin M → ℝ) :
    CoversAllAntennas (delayedConstraintStep H r σ S xBar wBar) :=
  hCov.mono fun _ hp ↦ mem_delayedConstraintStep_iff.mpr (Or.inl hp)

/-- Any violated cut `(i, xBar)` at a feasible relaxed-MILP solution is outside `S`. -/
theorem not_mem_of_lt_mlTermLoss {M N : ℕ} {H : Matrix (Fin M) (Fin N) ℝ}
    {r : Fin M → ℝ} {σ : ℝ} {S : Finset (Fin M × (Fin N → ℝ))}
    {xBar : Fin N → ℝ} {wBar : Fin M → ℝ}
    (hFeas : IsRelaxedMILPFeasible H r σ S xBar wBar) {i : Fin M}
    (hViol : wBar i < mlTermLoss H r σ i xBar) : (i, xBar) ∉ S := fun hmem ↦ by
  have hle := (isRelaxedMILPFeasible_iff.mp hFeas).2 (i, xBar) hmem
  rw [mlTermLinearApprox_self] at hle; linarith

/-- Whenever a cut is violated at a relaxed-MILP feasible point, `delayedConstraintStep` strictly
increases `S.card` while remaining inside `mlConstraintIndexFinset M N`. -/
theorem card_lt_card_delayedConstraintStep {M N : ℕ} {H : Matrix (Fin M) (Fin N) ℝ}
    {r : Fin M → ℝ} {σ : ℝ} {S : Finset (Fin M × (Fin N → ℝ))}
    {xBar : Fin N → ℝ} {wBar : Fin M → ℝ}
    (hS : S ⊆ mlConstraintIndexFinset M N) (hFeas : IsRelaxedMILPFeasible H r σ S xBar wBar)
    {i : Fin M} (hViol : wBar i < mlTermLoss H r σ i xBar) :
    S.card < (delayedConstraintStep H r σ S xBar wBar).card ∧
      delayedConstraintStep H r σ S xBar wBar ⊆ mlConstraintIndexFinset M N := by
  have hssub : S ⊂ delayedConstraintStep H r σ S xBar wBar :=
    Finset.ssubset_iff_subset_ne.mpr ⟨fun p hp ↦ mem_delayedConstraintStep_iff.mpr (Or.inl hp),
      fun heq ↦ not_mem_of_lt_mlTermLoss hFeas hViol (heq ▸ mem_delayedConstraintStep_iff.mpr
        (Or.inr (mem_violatedCuts_iff.mpr ⟨rfl, hViol⟩)))⟩
  refine ⟨Finset.card_lt_card hssub, fun p hp ↦ ?_⟩
  rcases mem_delayedConstraintStep_iff.mp hp with hpS | hpV
  · exact hS hpS
  · rw [mem_mlConstraintIndexFinset_iff, (mem_violatedCuts_iff.mp hpV).1]
    exact (isRelaxedMILPFeasible_iff.mp hFeas).1

private noncomputable def chooseRelaxedMILPOptimal {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (r : Fin M → ℝ) (σ : ℝ) {S : Finset (Fin M × (Fin N → ℝ))} (hCov : CoversAllAntennas S) :
    (Fin N → ℝ) × (Fin M → ℝ) :=
  ((exists_isRelaxedMILPOptimal H r σ hCov).choose,
   (exists_isRelaxedMILPOptimal H r σ hCov).choose_spec.choose)

private theorem chooseRelaxedMILPOptimal_spec {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (r : Fin M → ℝ) (σ : ℝ) {S : Finset (Fin M × (Fin N → ℝ))} (hCov : CoversAllAntennas S) :
    IsRelaxedMILPOptimal H r σ S (chooseRelaxedMILPOptimal H r σ hCov).1
      (chooseRelaxedMILPOptimal H r σ hCov).2 :=
  (exists_isRelaxedMILPOptimal H r σ hCov).choose_spec.choose_spec

private noncomputable def delayedConstraintSolveAux {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (r : Fin M → ℝ) (σ : ℝ) :
    ℕ → ∀ (S : Finset (Fin M × (Fin N → ℝ))), CoversAllAntennas S → (Fin N → ℝ) × (Fin M → ℝ)
  | 0, _, hCov => chooseRelaxedMILPOptimal H r σ hCov
  | fuel + 1, S, hCov => by
    classical
    let sol := chooseRelaxedMILPOptimal H r σ hCov
    exact if ∀ i : Fin M, mlTermLoss H r σ i sol.1 ≤ sol.2 i then sol
      else delayedConstraintSolveAux H r σ fuel
        (delayedConstraintStep H r σ S sol.1 sol.2)
        (coversAllAntennas_delayedConstraintStep hCov sol.1 sol.2)

private theorem delayedConstraintSolveAux_spec {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (r : Fin M → ℝ) (σ : ℝ) :
    ∀ (fuel : ℕ) {S : Finset (Fin M × (Fin N → ℝ))},
      S ⊆ mlConstraintIndexFinset M N → ∀ (hCov : CoversAllAntennas S),
      M * 2 ^ N - S.card ≤ fuel →
      IsML3Optimal H r σ (delayedConstraintSolveAux H r σ fuel S hCov).1
        (delayedConstraintSolveAux H r σ fuel S hCov).2 ∧
      IsMLOptimal H r σ (delayedConstraintSolveAux H r σ fuel S hCov).1
  | 0, S, hS, hCov, hfuel => by
    dsimp [delayedConstraintSolveAux]
    have hOpt := chooseRelaxedMILPOptimal_spec H r σ hCov
    have hTight : ∀ i : Fin M, mlTermLoss H r σ i (chooseRelaxedMILPOptimal H r σ hCov).1 ≤
        (chooseRelaxedMILPOptimal H r σ hCov).2 i := by
      by_contra hnot; push Not at hnot; obtain ⟨i, hi⟩ := hnot
      have hstep := card_lt_card_delayedConstraintStep hS (isRelaxedMILPOptimal_iff.mp hOpt).1 hi
      have hle := card_mlConstraintIndexFinset M N ▸ Finset.card_le_card hstep.2; omega
    exact ⟨isML3Optimal_of_isRelaxedMILPOptimal hS hOpt hTight,
      isMLOptimal_of_isRelaxedMILPOptimal hS hOpt hTight⟩
  | fuel + 1, S, hS, hCov, hfuel => by
    classical
    dsimp [delayedConstraintSolveAux]
    have hOpt := chooseRelaxedMILPOptimal_spec H r σ hCov
    split_ifs with hTight
    · exact ⟨isML3Optimal_of_isRelaxedMILPOptimal hS hOpt hTight,
        isMLOptimal_of_isRelaxedMILPOptimal hS hOpt hTight⟩
    · push Not at hTight; obtain ⟨i, hi⟩ := hTight
      have hstep := card_lt_card_delayedConstraintStep hS (isRelaxedMILPOptimal_iff.mp hOpt).1 hi
      have hle := card_mlConstraintIndexFinset M N ▸ Finset.card_le_card hstep.2
      exact delayedConstraintSolveAux_spec H r σ fuel hstep.2
        (coversAllAntennas_delayedConstraintStep hCov _ _) (by omega)

/-- Recursive delayed constraint generation solver iteratively solving the relaxed MILP over `S`
and appending all violated cuts until `g_i(xBar) ≤ wBar_i` holds for all `i`. -/
noncomputable def delayedConstraintSolve {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (r : Fin M → ℝ) (σ : ℝ) (S : Finset (Fin M × (Fin N → ℝ))) (hCov : CoversAllAntennas S) :
    (Fin N → ℝ) × (Fin M → ℝ) :=
  delayedConstraintSolveAux H r σ (M * 2 ^ N - S.card) S hCov

/-- Global finite-termination and optimality theorem for `delayedConstraintSolve`. -/
theorem delayedConstraintSolve_spec {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (r : Fin M → ℝ) (σ : ℝ) {S : Finset (Fin M × (Fin N → ℝ))}
    (hS : S ⊆ mlConstraintIndexFinset M N) (hCov : CoversAllAntennas S) :
    IsML3Optimal H r σ (delayedConstraintSolve H r σ S hCov).1
      (delayedConstraintSolve H r σ S hCov).2 ∧
    IsMLOptimal H r σ (delayedConstraintSolve H r σ S hCov).1 :=
  delayedConstraintSolveAux_spec H r σ (M * 2 ^ N - S.card) hS hCov le_rfl

end Papers.arxiv_2407_11079
