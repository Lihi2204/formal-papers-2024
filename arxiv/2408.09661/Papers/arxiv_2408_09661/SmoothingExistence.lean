module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengwei Xu, Yu-Hong Dai, Xin-Wei Liu, Bo
   Wang, "Enhanced Barrier-Smoothing Technique for Bilevel Optimization with Nonsmooth
   Mappings", arXiv:2408.09661v2, https://arxiv.org/abs/2408.09661v2. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_09661.SmoothingMapping

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Existence, Joint Lipschitz Continuity, and Smoothness of SBAL Smoothing Mappings

Local existence, uniqueness, uniform joint Lipschitz continuity in $(x, \sqrt{r})$ independent of
$\rho > 0$, $C^1$ regularity in $x$ for $r > 0, \rho > 0$, and exact implicit sensitivity formulas
for the smoothing primal-dual solution mapping $(y_r^\rho(x), s_r^\rho(x))$ (Theorem 3.1),
together with a genuine counterexample showing failure of Lipschitz continuity in $r$ at $r = 0^+$.

## Main declarations

- `Papers.arxiv_2408_09661.BilevelProblem.exists_smoothing_solution_mapping`: Theorem 3.1.
- `Papers.arxiv_2408_09661.exists_counterexample_thm_3_1_not_lipschitz_in_r`: genuine
  strongly regular counterexample to Lipschitz continuity in $r$ near $r = 0^+$.

## Source correspondence

- `arXiv:2408.09661v2`, Section 3.1 (`\label{implicit-c}`, lines 1454-1592).

## Formalization Notes

- In `arXiv:2408.09661v2`, Theorem 3.1 (`\label{implicit-c}`, lines 1457-1458) claims that
  $(y_r^\rho(x), s_r^\rho(x))$ is Lipschitz continuous on $\mathbb{B}_\delta(\bar{x}) \times
  \mathbb{B}_\delta(0, \bar{\rho})$. At $r = 0^+$ along active or biactive indices, the mapping is
  only $\frac{1}{2}$-Hölder continuous in $r$ (`exists_counterexample_thm_3_1_not_lipschitz_in_r`),
  and is jointly Lipschitz in $(x, \sqrt{r})$ uniformly in $\rho > 0$
  (`exists_smoothing_solution_mapping`). All results hold under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2408_09661

open Filter Topology BigOperators VariationalAnalysis
open ContinuousLinearMap (compL)
open scoped Gradient NNReal

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev YS (l m : ℕ) := WithLp 2 (Euc l × Euc m)
private abbrev Tot3 (d l m : ℕ) := WithLp 2 (Euc d × YS l m)
private abbrev Tot4 (d l m : ℕ) := WithLp 2 (ℝ × Tot3 d l m)
private noncomputable abbrev ep {n : ℕ} (i : Fin n) : Euc n →L[ℝ] ℝ := EuclideanSpace.proj i

private lemma lpInj {A B : Type*} {x y : WithLp 2 (A × B)}
    (h1 : x.ofLp.1 = y.ofLp.1) (h2 : x.ofLp.2 = y.ofLp.2) : x = y :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

private lemma lpNormLe {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
    (a : A) (b : B) : ‖WithLp.toLp 2 (a, b)‖ ≤ ‖a‖ + ‖b‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [WithLp.prod_norm_sq_eq_of_L2]; change ‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2
  nlinarith [norm_nonneg a, norm_nonneg b]

private lemma locLip_smul {E F : Type*} [PseudoMetricSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → ℝ} {g : E → F} {x₀ : E}
    (hf : LocallyLipschitzAt f x₀) (hg : LocallyLipschitzAt g x₀) :
    LocallyLipschitzAt (fun x ↦ f x • g x) x₀ := by
  obtain ⟨Kf, rf, hrf, hLf⟩ := hf.exists_ball_lipschitzOnWith
  obtain ⟨Kg, rg, hrg, hLg⟩ := hg.exists_ball_lipschitzOnWith
  let r := min rf rg; have hr : 0 < r := lt_min hrf hrg
  let Mf : ℝ := |f x₀| + (Kf : ℝ) * r; let Mg : ℝ := ‖g x₀‖ + (Kg : ℝ) * r
  have hMf : 0 ≤ Mf := by positivity
  have hMg : 0 ≤ Mg := by positivity
  let K : ℝ≥0 := ⟨Mf * Kg + Kf * Mg, by positivity⟩
  refine ⟨K, Metric.ball x₀ r, Metric.ball_mem_nhds x₀ hr,
    lipschitzOnWith_iff_dist_le_mul.2 fun x hx y hy ↦ ?_⟩
  have hxf : x ∈ Metric.ball x₀ rf := Metric.ball_subset_ball (min_le_left _ _) hx
  have hyf : y ∈ Metric.ball x₀ rf := Metric.ball_subset_ball (min_le_left _ _) hy
  have hxg : x ∈ Metric.ball x₀ rg := Metric.ball_subset_ball (min_le_right _ _) hx
  have hyg : y ∈ Metric.ball x₀ rg := Metric.ball_subset_ball (min_le_right _ _) hy
  have hfx : |f x| ≤ Mf := by
    have hd := by simpa [Real.dist_eq] using hLf.dist_le_mul x hxf x₀ (Metric.mem_ball_self hrf)
    have hxr : dist x x₀ ≤ r := (Metric.mem_ball.1 hx).le
    calc |f x| ≤ |f x - f x₀| + |f x₀| := by simpa using abs_add_le (f x - f x₀) (f x₀)
      _ ≤ (Kf : ℝ) * dist x x₀ + |f x₀| := add_le_add hd le_rfl
      _ ≤ (Kf : ℝ) * r + |f x₀| := add_le_add (mul_le_mul_of_nonneg_left hxr Kf.coe_nonneg) le_rfl
      _ = Mf := add_comm _ _
  have hgy : ‖g y‖ ≤ Mg := by
    have hd := by simpa [dist_eq_norm] using hLg.dist_le_mul y hyg x₀ (Metric.mem_ball_self hrg)
    have hyr : dist y x₀ ≤ r := (Metric.mem_ball.1 hy).le
    calc ‖g y‖ ≤ ‖g y - g x₀‖ + ‖g x₀‖ := by simpa using norm_add_le (g y - g x₀) (g x₀)
      _ ≤ (Kg : ℝ) * dist y x₀ + ‖g x₀‖ := add_le_add hd le_rfl
      _ ≤ (Kg : ℝ) * r + ‖g x₀‖ := add_le_add (mul_le_mul_of_nonneg_left hyr Kg.coe_nonneg) le_rfl
      _ = Mg := add_comm _ _
  have hdf := by simpa [Real.dist_eq, dist_eq_norm] using hLf.dist_le_mul x hxf y hyf
  have hdg := by simpa [dist_eq_norm] using hLg.dist_le_mul x hxg y hyg
  rw [dist_eq_norm, show f x • g x - f y • g y = f x • (g x - g y) + (f x - f y) • g y by
    rw [smul_sub, sub_smul]; abel]
  calc ‖f x • (g x - g y) + (f x - f y) • g y‖
      ≤ |f x| * ‖g x - g y‖ + |f x - f y| * ‖g y‖ :=
        (norm_add_le _ _).trans (by simp only [norm_smul, Real.norm_eq_abs]; rfl)
    _ ≤ Mf * ((Kg : ℝ) * dist x y) + ((Kf : ℝ) * dist x y) * Mg :=
        add_le_add (mul_le_mul hfx hdg (norm_nonneg _) hMf)
          (mul_le_mul hdf hgy (norm_nonneg _) (by positivity))
    _ = (K : ℝ) * dist x y := by change _ = (Mf * Kg + Kf * Mg) * dist x y; ring

private lemma locLip_sum {E F ι : Type*} [PseudoMetricSpace E] [NormedAddCommGroup F]
    {s : Finset ι} {f : ι → E → F} {x₀ : E} (hf : ∀ i ∈ s, LocallyLipschitzAt (f i) x₀) :
    LocallyLipschitzAt (fun x ↦ ∑ i ∈ s, f i x) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (LipschitzWith.const (0 : F)).locallyLipschitzAt x₀
  | @insert a t hat ih =>
    have ha := hf a (Finset.mem_insert_self a t)
    have ht := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    obtain ⟨K, U, hU, hL⟩ := ha.add ht
    exact ⟨K, U, hU, fun x hx y hy ↦ by
      simpa only [Finset.sum_insert hat, Pi.add_apply] using hL hx hy⟩

private lemma locLip_prodLp {E A B : Type*} [PseudoMetricSpace E]
    [NormedAddCommGroup A] [NormedAddCommGroup B] {f : E → A} {g : E → B} {x₀ : E}
    (hf : LocallyLipschitzAt f x₀) (hg : LocallyLipschitzAt g x₀) :
    LocallyLipschitzAt (fun x ↦ WithLp.toLp 2 (f x, g x)) x₀ := by
  obtain ⟨Kf, Uf, hUf, hLf⟩ := hf
  obtain ⟨Kg, Ug, hUg, hLg⟩ := hg
  refine ⟨Kf + Kg, Uf ∩ Ug, Filter.inter_mem hUf hUg,
    lipschitzOnWith_iff_dist_le_mul.2 fun x hx y hy ↦ ?_⟩
  rw [dist_eq_norm, show WithLp.toLp 2 (f x, g x) - WithLp.toLp 2 (f y, g y) =
    WithLp.toLp 2 (f x - f y, g x - g y) from lpInj rfl rfl]
  have hfxy : ‖f x - f y‖ ≤ (Kf : ℝ) * dist x y := by
    simpa [dist_eq_norm] using hLf.dist_le_mul x hx.1 y hy.1
  have hgxy : ‖g x - g y‖ ≤ (Kg : ℝ) * dist x y := by
    simpa [dist_eq_norm] using hLg.dist_le_mul x hx.2 y hy.2
  exact (lpNormLe _ _).trans (by rw [NNReal.coe_add, add_mul]; exact add_le_add hfxy hgxy)

namespace BilevelProblem

variable {d l m p q : ℕ}

private noncomputable def mapG (P : BilevelProblem d l m p q) (z : Tot4 d l m) : Tot4 d l m :=
  WithLp.toLp 2 (z.ofLp.1, WithLp.toLp 2 (z.ofLp.2.ofLp.1,
    P.sbalMapC (z.ofLp.1 ^ 2) 1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2.ofLp.2))

private noncomputable def prσ (d l m : ℕ) : Tot4 d l m →L[ℝ] ℝ := WithLp.fstL 2 ℝ _ _
private noncomputable def prX (d l m : ℕ) : Tot4 d l m →L[ℝ] Euc d :=
  (WithLp.fstL 2 ℝ _ _).comp (WithLp.sndL 2 ℝ _ _)
private noncomputable def prY (d l m : ℕ) : Tot4 d l m →L[ℝ] Euc l :=
  (WithLp.fstL 2 ℝ _ _).comp ((WithLp.sndL 2 ℝ _ _).comp (WithLp.sndL 2 ℝ _ _))
private noncomputable def prS (d l m : ℕ) : Tot4 d l m →L[ℝ] Euc m :=
  (WithLp.sndL 2 ℝ _ _).comp ((WithLp.sndL 2 ℝ _ _).comp (WithLp.sndL 2 ℝ _ _))
private noncomputable def prXY (d l m : ℕ) : Tot4 d l m →L[ℝ] WithLp 2 (Euc d × Euc l) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (Euc d) (Euc l)).symm.toContinuousLinearMap.comp
    ((prX d l m).prod (prY d l m))
private noncomputable def embYS4 (d l m : ℕ) (σ : ℝ) (x : Euc d) (ys : YS l m) : Tot4 d l m :=
  WithLp.toLp 2 (σ, WithLp.toLp 2 (x, ys))
private noncomputable def embYS4L (d l m : ℕ) : YS l m →L[ℝ] Tot4 d l m :=
  let L : YS l m →ₗ[ℝ] Tot4 d l m :=
    { toFun := fun ys ↦ WithLp.toLp 2 ((0 : ℝ), WithLp.toLp 2 ((0 : Euc d), ys))
      map_add' := fun _ _ ↦ lpInj (by simp) (lpInj (by simp) rfl)
      map_smul' := fun _ _ ↦ lpInj (by simp) (lpInj (by simp) rfl) }
  { toLinearMap := L, cont := L.continuous_of_finiteDimensional }

private lemma hasFDerivAt_embYS4 (σ : ℝ) (x : Euc d) (ys : YS l m) :
    HasFDerivAt (embYS4 d l m σ x) (embYS4L d l m) ys := by
  have he : embYS4 d l m σ x = fun ys' ↦ WithLp.toLp 2 (σ, WithLp.toLp 2 (x, 0)) +
      embYS4L d l m ys' := by
    ext ys' : 1
    exact lpInj (by simp [embYS4, embYS4L])
      (lpInj (by simp [embYS4, embYS4L]) (by simp [embYS4, embYS4L]))
  rw [he]; exact (embYS4L d l m).hasFDerivAt.const_add _

private noncomputable def scaleOne (P : BilevelProblem d l m p q) (x : Euc d) (y : Euc l) :
    YS l m ≃L[ℝ] YS l m :=
  let A := (fderiv ℝ (P.lowerIneq x) y).adjoint
  ContinuousLinearEquiv.equivOfInverse
    (blockCLM (.id ℝ _) (-A) 0 (-ContinuousLinearMap.id ℝ (Euc m)))
    (blockCLM (.id ℝ _) (-A) 0 (-ContinuousLinearMap.id ℝ (Euc m)))
    (fun v ↦ WithLp.ofLp_injective 2 <| by
      simp only [blockCLM_apply, ContinuousLinearMap.id_apply, neg_apply, zero_apply, map_neg,
        neg_neg, zero_add]
      exact Prod.ext (neg_add_cancel_right _ _) rfl)
    (fun u ↦ WithLp.ofLp_injective 2 <| by
      simp only [blockCLM_apply, ContinuousLinearMap.id_apply, neg_apply, zero_apply, map_neg,
        neg_neg, zero_add]
      exact Prod.ext (neg_add_cancel_right _ _) rfl)

@[simp] private lemma scaleOne_apply (P : BilevelProblem d l m p q) (x : Euc d) (y : Euc l)
    (v : YS l m) : P.scaleOne x y v =
      WithLp.toLp 2 (v.ofLp.1 - (fderiv ℝ (P.lowerIneq x) y).adjoint v.ofLp.2, -v.ofLp.2) := by
  change (ContinuousLinearEquiv.equivOfInverse _ _ _ _) v = _
  simp [blockCLM_apply, sub_eq_add_neg]

private lemma sbalScaleEquiv_one_eq_scaleOne (P : BilevelProblem d l m p q) {r : ℝ} (hr : 0 < r)
    (x : Euc d) (y : Euc l) (s : Euc m) :
    P.sbalScaleEquiv r 1 x y s hr zero_lt_one = P.scaleOne x y := by
  apply ContinuousLinearEquiv.ext; refine funext fun v ↦ ?_; apply WithLp.ofLp_injective 2
  have hd (i : Fin m) : P.sbalScaleDiag r 1 x y s i = 1 := by
    rw [P.sbalScaleDiag_def, one_mul,
      div_self (P.sbalZ_add_sbalKappa_pos hr zero_lt_one x y s i).ne']
  have hdv : diagEuclideanCLM (P.sbalScaleDiag r 1 x y s) v.ofLp.2 = v.ofLp.2 := by
    ext i; simp [diagEuclideanCLM_apply, hd i]
  simp only [sbalScaleEquiv_apply, scaleOne_apply, hdv, div_one, one_smul]

private lemma locLip_mapG (P : BilevelProblem d l m p q) (hsmooth : P.HasStandingSmoothness)
    (z₀ : Tot4 d l m) : LocallyLipschitzAt P.mapG z₀ := by
  have hg2 := (P.hasStandingSmoothness_def.mp hsmooth).2.2.2.2
  have hxy_cd : ContDiff ℝ 1 (prXY d l m) := (prXY d l m).contDiff
  have hg_cd : ContDiff ℝ 1 (fun z : Tot4 d l m ↦ P.lowerIneq (prX d l m z) (prY d l m z)) := by
    rw [show (fun z : Tot4 d l m ↦ P.lowerIneq (prX d l m z) (prY d l m z)) =
      (fun xy ↦ P.lowerIneq xy.ofLp.1 xy.ofLp.2) ∘ ⇑(prXY d l m) from funext fun _ ↦ rfl]
    exact (hg2.of_le (by norm_num)).comp hxy_cd
  have ht_ll (i : Fin m) : LocallyLipschitzAt
      (fun z : Tot4 d l m ↦ prS d l m z i + P.lowerIneq (prX d l m z) (prY d l m z) i) z₀ :=
    (((ep i).comp (prS d l m)).contDiff.add
      ((ep i).contDiff.comp hg_cd)).contDiffAt.locallyLipschitzAt
  have hz_ll (i : Fin m) : LocallyLipschitzAt (fun z : Tot4 d l m ↦
      P.sbalZ (prσ d l m z ^ 2) 1 (prX d l m z) (prY d l m z) (prS d l m z) i) z₀ := by
    have hsq (a b : ℝ) : ‖WithLp.toLp 2 (a, b)‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
      simp [Real.norm_eq_abs, sq_abs]
    have heq : (fun z : Tot4 d l m ↦ P.sbalZ (prσ d l m z ^ 2) 1 (prX d l m z) (prY d l m z)
        (prS d l m z) i) = fun z ↦ (1 / 2 : ℝ) * (‖WithLp.toLp 2 (prS d l m z i +
        P.lowerIneq (prX d l m z) (prY d l m z) i, 2 * prσ d l m z)‖ -
        (prS d l m z i + P.lowerIneq (prX d l m z) (prY d l m z) i)) := by
      ext z; rw [P.sbalZ_apply, one_mul, mul_one, hsq]
      ring_nf
    rw [heq]
    exact (((LipschitzWith.of_dist_le_mul fun a b : WithLp 2 (ℝ × ℝ) ↦ by
      simpa [Real.dist_eq, dist_eq_norm] using abs_norm_sub_norm_le a b :
        LipschitzWith 1 norm).locallyLipschitzAt _).comp
      (locLip_prodLp (ht_ll i) ((2 : ℝ) • prσ d l m).contDiff.contDiffAt.locallyLipschitzAt)).add
      (ht_ll i).neg |>.smul (1 / 2 : ℝ)
  have hκ_ll (i : Fin m) : LocallyLipschitzAt (fun z : Tot4 d l m ↦
      P.sbalKappa (prσ d l m z ^ 2) 1 (prX d l m z) (prY d l m z) (prS d l m z) i) z₀ := by
    have heq : (fun z : Tot4 d l m ↦ P.sbalKappa (prσ d l m z ^ 2) 1 (prX d l m z) (prY d l m z)
        (prS d l m z) i) = fun z ↦ P.sbalZ (prσ d l m z ^ 2) 1 (prX d l m z) (prY d l m z)
        (prS d l m z) i + (prS d l m z i + P.lowerIneq (prX d l m z) (prY d l m z) i) := by
      ext z; rw [P.sbalKappa_apply, one_mul]; ring
    rw [heq]; exact (hz_ll i).add (ht_ll i)
  have hgf_ll : LocallyLipschitzAt (fun z : Tot4 d l m ↦
      ∇ (P.lowerObj (prX d l m z)) (prY d l m z)) z₀ := by
    rw [show (fun z : Tot4 d l m ↦ ∇ (P.lowerObj (prX d l m z)) (prY d l m z)) =
      (fun xy ↦ ∇ (P.lowerObj xy.ofLp.1) xy.ofLp.2) ∘ ⇑(prXY d l m) from funext fun _ ↦ rfl]
    exact ((P.contDiff_grad_lowerObj_sm hsmooth).comp hxy_cd).contDiffAt.locallyLipschitzAt
  have hgi_ll (i : Fin m) : LocallyLipschitzAt (fun z : Tot4 d l m ↦
      ∇ (fun y' ↦ P.lowerIneq (prX d l m z) y' i) (prY d l m z)) z₀ := by
    rw [show (fun z : Tot4 d l m ↦ ∇ (fun y' ↦ P.lowerIneq (prX d l m z) y' i) (prY d l m z)) =
      (fun xy ↦ ∇ (fun y' ↦ P.lowerIneq xy.ofLp.1 y' i) xy.ofLp.2) ∘ ⇑(prXY d l m) from
        funext fun _ ↦ rfl]
    exact ((P.contDiff_grad_lowerIneq_sm hsmooth i).comp hxy_cd).contDiffAt.locallyLipschitzAt
  have hphi_ll : LocallyLipschitzAt (fun z : Tot4 d l m ↦
      P.sbalPhi (prσ d l m z ^ 2) 1 (prX d l m z) (prY d l m z) (prS d l m z)) z₀ := by
    simp_rw [P.sbalPhi_def, div_one]
    exact hgf_ll.add (locLip_sum fun i _ ↦ locLip_smul (hκ_ll i) (hgi_ll i))
  have hpsi_ll : LocallyLipschitzAt (fun z : Tot4 d l m ↦
      P.sbalPsi (prσ d l m z ^ 2) 1 (prX d l m z) (prY d l m z) (prS d l m z)) z₀ := by
    have hzVec : LocallyLipschitzAt (fun z : Tot4 d l m ↦
        P.sbalZ (prσ d l m z ^ 2) 1 (prX d l m z) (prY d l m z) (prS d l m z)) z₀ := by
      have heq : (fun z : Tot4 d l m ↦
          P.sbalZ (prσ d l m z ^ 2) 1 (prX d l m z) (prY d l m z) (prS d l m z)) =
          fun z ↦ ∑ i : Fin m, P.sbalZ (prσ d l m z ^ 2) 1 (prX d l m z) (prY d l m z)
            (prS d l m z) i • EuclideanSpace.single i (1 : ℝ) := by
        ext z j; simp [Finset.sum_apply, Pi.single_apply]
      rw [heq]; exact locLip_sum fun i _ ↦ locLip_smul (hz_ll i)
        ((LipschitzWith.const (EuclideanSpace.single i (1 : ℝ))).locallyLipschitzAt z₀)
    obtain ⟨K, U, hU, hL⟩ := hzVec.add hg_cd.contDiffAt.locallyLipschitzAt
    exact ⟨K, U, hU, fun z₁ hz₁ z₂ hz₂ ↦ by
      simpa only [Pi.add_apply, P.sbalPsi_def] using hL hz₁ hz₂⟩
  have heqG : P.mapG = fun z : Tot4 d l m ↦ WithLp.toLp 2 (prσ d l m z, WithLp.toLp 2 (prX d l m z,
      WithLp.toLp 2 (P.sbalPhi (prσ d l m z ^ 2) 1 (prX d l m z) (prY d l m z) (prS d l m z),
        P.sbalPsi (prσ d l m z ^ 2) 1 (prX d l m z) (prY d l m z) (prS d l m z)))) :=
    funext fun z ↦ lpInj rfl (lpInj rfl (P.sbalMapC_def _ _ _ _ _))
  rw [heqG]
  exact locLip_prodLp (prσ d l m).contDiff.contDiffAt.locallyLipschitzAt
    (locLip_prodLp (prX d l m).contDiff.contDiffAt.locallyLipschitzAt
      (locLip_prodLp hphi_ll hpsi_ll))

private lemma not_differentiableAt_abs_zero : ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
  intro hd
  have h0 : HasDerivAt (abs : ℝ → ℝ) (deriv abs 0) 0 := hd.hasDerivAt
  have hpos' : HasDerivWithinAt (abs : ℝ → ℝ) 1 (Set.Ici (0 : ℝ)) 0 :=
    (hasDerivWithinAt_id (0 : ℝ) (Set.Ici (0 : ℝ))).congr (fun _ hx ↦ abs_of_nonneg hx) abs_zero
  have hneg' : HasDerivWithinAt (abs : ℝ → ℝ) (-1) (Set.Iic (0 : ℝ)) 0 :=
    (hasDerivWithinAt_id (0 : ℝ) (Set.Iic (0 : ℝ))).neg.congr
      (fun _ hx ↦ abs_of_nonpos hx) (by simp)
  have hpos : derivWithin abs (Set.Ici (0 : ℝ)) 0 = 1 :=
    hpos'.derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ))
  have hneg : derivWithin abs (Set.Iic (0 : ℝ)) 0 = -1 :=
    hneg'.derivWithin (uniqueDiffWithinAt_Iic (0 : ℝ))
  have h1 : deriv (abs : ℝ → ℝ) 0 = 1 :=
    (h0.hasDerivWithinAt (s := Set.Ici (0 : ℝ))).derivWithin
      (uniqueDiffWithinAt_Ici (0 : ℝ)) |>.symm.trans hpos
  have h2 : deriv (abs : ℝ → ℝ) 0 = -1 :=
    (h0.hasDerivWithinAt (s := Set.Iic (0 : ℝ))).derivWithin
      (uniqueDiffWithinAt_Iic (0 : ℝ)) |>.symm.trans hneg
  linarith

private lemma deriv_sbalZ_zero_of_diffAt (P : BilevelProblem d l m p q)
    {x : Euc d} {y : Euc l} {s : Euc m}
    (hdiff : DifferentiableAt ℝ P.mapG (embYS4 d l m 0 x (WithLp.toLp 2 (y, s)))) (i : Fin m) :
    s i + P.lowerIneq x y i ≠ 0 := by
  intro ht0
  let embσ : ℝ → Tot4 d l m := fun σ ↦ WithLp.toLp 2 (σ, WithLp.toLp 2 (x, WithLp.toLp 2 (y, s)))
  let in0L : ℝ →ₗ[ℝ] Tot4 d l m :=
    { toFun := fun σ ↦ WithLp.toLp 2 (σ, (0 : Tot3 d l m))
      map_add' := fun _ _ ↦ lpInj rfl (by simp)
      map_smul' := fun _ _ ↦ lpInj rfl (by simp) }
  let in0 : ℝ →L[ℝ] Tot4 d l m :=
    { toLinearMap := in0L, cont := in0L.continuous_of_finiteDimensional }
  have hemb : embσ = fun σ ↦ in0 σ + WithLp.toLp 2 (0, WithLp.toLp 2 (x, WithLp.toLp 2 (y, s))) :=
    funext fun σ ↦ lpInj (by simp [embσ, in0, in0L]) (by simp [embσ, in0, in0L])
  have hdσ : DifferentiableAt ℝ embσ 0 := by
    rw [hemb]; exact in0.differentiableAt.add_const _
  have hcomp : DifferentiableAt ℝ (fun σ ↦ P.sbalPsi (σ ^ 2) 1 x y s i) 0 := by
    have hp : (fun z : Tot4 d l m ↦ ((z.ofLp.2.ofLp.2).ofLp.2) i) ∘ P.mapG ∘ embσ =
        fun σ ↦ P.sbalPsi (σ ^ 2) 1 x y s i := funext fun σ ↦ by
      simp only [Function.comp_def, embσ, mapG]
      exact congrArg (fun z : Euc m ↦ z i) (P.sbalMapC_snd (σ ^ 2) 1 x y s)
    rw [← hp]
    exact ((ep i).comp ((WithLp.sndL 2 ℝ _ _).comp ((WithLp.sndL 2 ℝ _ _).comp
      (WithLp.sndL 2 ℝ _ _)))).differentiableAt.comp 0 (hdiff.comp 0 hdσ)
  have habs : (fun σ : ℝ ↦ P.sbalPsi (σ ^ 2) 1 x y s i - P.lowerIneq x y i) = abs := by
    ext σ; rw [P.sbalPsi_apply, P.sbalZ_apply, one_mul, ht0]; ring_nf
    rw [show σ ^ 2 * 4 = (2 * σ) ^ 2 by ring, Real.sqrt_sq_eq_abs, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring
  exact not_differentiableAt_abs_zero (habs ▸ hcomp.sub_const _)

private lemma fderiv_ys_zero_sigma (P : BilevelProblem d l m p q)
    (hsmooth : P.HasStandingSmoothness) {x : Euc d} {y : Euc l} {s : Euc m}
    (ht : ∀ i : Fin m, s i + P.lowerIneq x y i ≠ 0) :
    let ys := WithLp.toLp 2 (y, s)
    let w : Fin m → ℝ := fun i ↦ if 0 < s i + P.lowerIneq x y i then 0 else 1
    let κ : Euc m := P.sbalKappa 0 1 x y s
    HasFDerivAt (fun ys' : YS l m ↦ P.sbalMapC 0 1 x ys'.ofLp.1 ys'.ofLp.2)
      ((P.scaleOne x y).toContinuousLinearMap.comp (P.kktOperatorA x y κ (diagEuclideanCLM w)))
      ys := by
  intro ys w κ
  have hg2 := (P.hasStandingSmoothness_def.mp hsmooth).2.2.2.2
  have hxyL (y' : Euc l) : HasFDerivAt (fun b : Euc l ↦ WithLp.toLp 2 (x, b))
      ((WithLp.prodContinuousLinearEquiv 2 ℝ (Euc d) (Euc l)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.inr ℝ (Euc d) (Euc l))) y' := by
    let e := (WithLp.prodContinuousLinearEquiv 2 ℝ (Euc d) (Euc l)).symm.toContinuousLinearMap
    let inr := e.comp (ContinuousLinearMap.inr ℝ (Euc d) (Euc l))
    rw [show (fun b : Euc l ↦ (WithLp.toLp 2 (x, b) : WithLp 2 (Euc d × Euc l))) =
      fun b ↦ e (x, 0) + inr b from funext fun b ↦ WithLp.ofLp_injective 2 <| by simp [e, inr]]
    exact inr.hasFDerivAt.const_add _
  have hg_diff : DifferentiableAt ℝ (P.lowerIneq x) y :=
    ((hg2.differentiable (by norm_num) _).hasFDerivAt.comp y (hxyL y)).differentiableAt
  have hgf_diff : DifferentiableAt ℝ (fun y' ↦ ∇ (P.lowerObj x) y') y :=
    (((P.contDiff_grad_lowerObj_sm hsmooth).differentiable one_ne_zero _).hasFDerivAt.comp
      y (hxyL y)).differentiableAt
  have hgi_diff (i : Fin m) : DifferentiableAt ℝ (fun y' ↦ ∇ (fun z ↦ P.lowerIneq x z i) y') y :=
    (((P.contDiff_grad_lowerIneq_sm hsmooth i).differentiable one_ne_zero _).hasFDerivAt.comp
      y (hxyL y)).differentiableAt
  let fstY : YS l m →L[ℝ] Euc l := WithLp.fstL 2 ℝ _ _
  let sndS : YS l m →L[ℝ] Euc m := WithLp.sndL 2 ℝ _ _
  have hg_ys : HasFDerivAt (fun ys' : YS l m ↦ P.lowerIneq x ys'.ofLp.1)
      ((fderiv ℝ (P.lowerIneq x) y).comp fstY) ys :=
    hg_diff.hasFDerivAt.comp ys fstY.hasFDerivAt
  have ht_cont (i : Fin m) : ContinuousAt
      (fun ys' : YS l m ↦ ys'.ofLp.2 i + P.lowerIneq x ys'.ofLp.1 i) ys :=
    ((ep i).continuous.continuousAt.comp sndS.continuous.continuousAt).add
      ((ep i).continuous.continuousAt.comp hg_ys.continuousAt)
  have ht_fd (i : Fin m) : HasFDerivAt
      (fun ys' : YS l m ↦ ys'.ofLp.2 i + P.lowerIneq x ys'.ofLp.1 i)
      ((ep i).comp sndS + (ep i).comp ((fderiv ℝ (P.lowerIneq x) y).comp fstY)) ys :=
    ((ep i).hasFDerivAt.comp ys sndS.hasFDerivAt).add
      ((ep i).hasFDerivAt.comp ys hg_ys)
  have hzκ (i : Fin m) :
      HasFDerivAt (fun ys' : YS l m ↦ P.sbalZ 0 1 x ys'.ofLp.1 ys'.ofLp.2 i)
        (-w i • ((ep i).comp sndS + (ep i).comp ((fderiv ℝ (P.lowerIneq x) y).comp fstY))) ys ∧
      HasFDerivAt (fun ys' : YS l m ↦ P.sbalKappa 0 1 x ys'.ofLp.1 ys'.ofLp.2 i)
        ((1 - w i) • ((ep i).comp sndS + (ep i).comp ((fderiv ℝ (P.lowerIneq x) y).comp fstY)))
        ys := by
    rcases (ht i).lt_or_gt with hlt | hgt
    · have hw1 : w i = 1 := ite_eq_right (not_lt.mpr hlt.le)
      have hev : ∀ᶠ ys' in 𝓝 ys, ys'.ofLp.2 i + P.lowerIneq x ys'.ofLp.1 i < 0 :=
        (ht_cont i).eventually (gt_mem_nhds hlt)
      have hz_ev : (fun ys' : YS l m ↦ P.sbalZ 0 1 x ys'.ofLp.1 ys'.ofLp.2 i) =ᶠ[𝓝 ys]
          fun ys' ↦ -(ys'.ofLp.2 i + P.lowerIneq x ys'.ofLp.1 i) := hev.mono fun ys' h ↦ by
        dsimp only
        rw [P.sbalZ_apply, one_mul, mul_zero, zero_mul, add_zero, Real.sqrt_sq_eq_abs,
          abs_of_neg h]; ring
      have hκ_ev : (fun ys' : YS l m ↦ P.sbalKappa 0 1 x ys'.ofLp.1 ys'.ofLp.2 i) =ᶠ[𝓝 ys]
          fun _ ↦ (0 : ℝ) := hev.mono fun ys' h ↦ by
        dsimp only
        rw [P.sbalKappa_apply_eq_half_sqrt_add, one_mul, mul_zero, zero_mul, add_zero,
          Real.sqrt_sq_eq_abs, abs_of_neg h]; ring
      exact ⟨((ht_fd i).neg.congr_of_eventuallyEq hz_ev).congr_fderiv
          (by rw [hw1]; ext v; simp; abel),
        ((hasFDerivAt_const (0 : ℝ) ys).congr_of_eventuallyEq hκ_ev).congr_fderiv
          (by rw [hw1, sub_self, zero_smul])⟩
    · have hw0 : w i = 0 := ite_eq_left hgt
      have hev : ∀ᶠ ys' in 𝓝 ys, 0 < ys'.ofLp.2 i + P.lowerIneq x ys'.ofLp.1 i :=
        (ht_cont i).eventually (lt_mem_nhds hgt)
      have hz_ev : (fun ys' : YS l m ↦ P.sbalZ 0 1 x ys'.ofLp.1 ys'.ofLp.2 i) =ᶠ[𝓝 ys]
          fun _ ↦ (0 : ℝ) := hev.mono fun ys' h ↦ by
        dsimp only
        rw [P.sbalZ_apply, one_mul, mul_zero, zero_mul, add_zero, Real.sqrt_sq h.le]; ring
      have hκ_ev : (fun ys' : YS l m ↦ P.sbalKappa 0 1 x ys'.ofLp.1 ys'.ofLp.2 i) =ᶠ[𝓝 ys]
          fun ys' ↦ ys'.ofLp.2 i + P.lowerIneq x ys'.ofLp.1 i := hev.mono fun ys' h ↦ by
        dsimp only
        rw [P.sbalKappa_apply_eq_half_sqrt_add, one_mul, mul_zero, zero_mul, add_zero,
          Real.sqrt_sq h.le]; ring
      exact ⟨((hasFDerivAt_const (0 : ℝ) ys).congr_of_eventuallyEq hz_ev).congr_fderiv
          (by rw [hw0, neg_zero, zero_smul]),
        ((ht_fd i).congr_of_eventuallyEq hκ_ev).congr_fderiv (by rw [hw0, sub_zero, one_smul])⟩
  have hpsi : HasFDerivAt (fun ys' : YS l m ↦ P.sbalPsi 0 1 x ys'.ofLp.1 ys'.ofLp.2)
      ((∑ i : Fin m, ContinuousLinearMap.smulRight (-w i • ((ep i).comp sndS +
        (ep i).comp ((fderiv ℝ (P.lowerIneq x) y).comp fstY))) (EuclideanSpace.single i (1 : ℝ))) +
        (fderiv ℝ (P.lowerIneq x) y).comp fstY) ys :=
    (((HasFDerivAt.sum (u := Finset.univ) fun i _ ↦ (hzκ i).1.smul_const
      (EuclideanSpace.single i (1 : ℝ))).congr_of_eventuallyEq (Eventually.of_forall fun ys' ↦ by
        ext i; simp [Finset.sum_apply, Pi.single_apply])).add hg_ys).congr_of_eventuallyEq
      (Eventually.of_forall fun ys' ↦ P.sbalPsi_def _ _ _ _ _)
  have hgf_ys : HasFDerivAt (fun ys' : YS l m ↦ ∇ (P.lowerObj x) ys'.ofLp.1)
      ((fderiv ℝ (fun y' ↦ ∇ (P.lowerObj x) y') y).comp fstY) ys :=
    (hgf_diff.hasFDerivAt.comp ys fstY.hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hgi_ys (i : Fin m) :
      HasFDerivAt (fun ys' : YS l m ↦ ∇ (fun z ↦ P.lowerIneq x z i) ys'.ofLp.1)
      ((fderiv ℝ (fun y' ↦ ∇ (fun z ↦ P.lowerIneq x z i) y') y).comp fstY) ys :=
    ((hgi_diff i).hasFDerivAt.comp ys fstY.hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hterm (i : Fin m) : HasFDerivAt (fun ys' : YS l m ↦
      (P.sbalKappa 0 1 x ys'.ofLp.1 ys'.ofLp.2 i / 1) •
        ∇ (fun z ↦ P.lowerIneq x z i) ys'.ofLp.1)
      (κ i • ((fderiv ℝ (fun y' ↦ ∇ (fun z ↦ P.lowerIneq x z i) y') y).comp fstY) +
        ContinuousLinearMap.smulRight ((1 - w i) • ((ep i).comp sndS +
          (ep i).comp ((fderiv ℝ (P.lowerIneq x) y).comp fstY)))
          (∇ (fun z ↦ P.lowerIneq x z i) y)) ys :=
    (((hzκ i).2.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ div_one _)).smul
      (hgi_ys i)).congr_fderiv <| by
        ext v
        simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul, κ,
          div_one]
        ring
  have hphi : HasFDerivAt (fun ys' : YS l m ↦ P.sbalPhi 0 1 x ys'.ofLp.1 ys'.ofLp.2)
      ((fderiv ℝ (fun y' ↦ ∇ (P.lowerObj x) y') y).comp fstY + ∑ i : Fin m,
        (κ i • ((fderiv ℝ (fun y' ↦ ∇ (fun z ↦ P.lowerIneq x z i) y') y).comp fstY) +
          ContinuousLinearMap.smulRight ((1 - w i) • ((ep i).comp sndS +
            (ep i).comp ((fderiv ℝ (P.lowerIneq x) y).comp fstY)))
            (∇ (fun z ↦ P.lowerIneq x z i) y))) ys :=
    (hgf_ys.add (HasFDerivAt.sum fun i _ ↦ hterm i)).congr_of_eventuallyEq
      (Eventually.of_forall fun ys' ↦ by simp only [Pi.add_apply, Finset.sum_apply, P.sbalPhi_def])
  have hadj (u : Euc m) : (fderiv ℝ (P.lowerIneq x) y).adjoint u =
      ∑ i : Fin m, u i • ∇ (fun y' ↦ P.lowerIneq x y' i) y := by
    refine ext_inner_right ℝ fun dy ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, sum_inner, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := ((ep i).hasFDerivAt.comp y hg_diff.hasFDerivAt).fderiv
    have hgi_val : ∇ (fun y' ↦ P.lowerIneq x y' i) y = (InnerProductSpace.toDual ℝ (Euc l)).symm
        ((ep i).comp (fderiv ℝ (P.lowerIneq x) y)) := by rw [gradient, ← hi]; rfl
    rw [real_inner_smul_left, hgi_val, InnerProductSpace.toDual_symm_apply]
    simp only [RCLike.inner_apply, conj_trivial, ContinuousLinearMap.comp_apply,
      EuclideanSpace.coe_proj, mul_comm]
  refine (((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.hasFDerivAt.comp ys
    (hphi.prodMk hpsi)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦
      P.sbalMapC_def _ _ _ _ _)).congr_fderiv ?_
  ext v : 1; apply WithLp.ofLp_injective 2
  have hfst_v : v.fst = v.ofLp.1 := rfl
  have hsnd_v : v.snd = v.ofLp.2 := rfl
  refine Prod.ext ?_ ?_
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      WithLp.prodContinuousLinearEquiv_symm_apply, WithLp.ofLp_toLp, scaleOne_apply,
      ContinuousLinearEquiv.coe_coe, kktOperatorA_apply, P.lowerLagrangianHessianYY_apply,
      add_apply, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply, sub_apply,
      ContinuousLinearMap.id_apply, EuclideanSpace.coe_proj, fstY, sndS, smul_eq_mul,
      WithLp.fstL_apply, WithLp.sndL_apply, hfst_v, hsnd_v]
    rw [Finset.sum_add_distrib, hadj, hadj, sub_eq_add_neg]
    simp_rw [add_assoc]
    congr 1; congr 1
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← neg_smul, ← add_smul]; congr 1
    simp only [PiLp.add_apply, PiLp.sub_apply, diagEuclideanCLM_apply]
    ring
  · ext i
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      WithLp.prodContinuousLinearEquiv_symm_apply, WithLp.ofLp_toLp, scaleOne_apply,
      ContinuousLinearEquiv.coe_coe, kktOperatorA_apply, add_apply, sum_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, sub_apply, ContinuousLinearMap.id_apply,
      EuclideanSpace.coe_proj, fstY, sndS, PiLp.add_apply, PiLp.neg_apply, PiLp.sub_apply,
      WithLp.fstL_apply, WithLp.sndL_apply, hfst_v, hsnd_v, smul_eq_mul, diagEuclideanCLM_apply]
    have hsum_i : (∑ j : Fin m, (-w j * (v.ofLp.2 j + fderiv ℝ (P.lowerIneq x) y v.ofLp.1 j)) •
        EuclideanSpace.single j (1 : ℝ)) i =
        -w i * (v.ofLp.2 i + fderiv ℝ (P.lowerIneq x) y v.ofLp.1 i) := by
      have h1 : (∑ j : Fin m, (-w j * (v.ofLp.2 j + fderiv ℝ (P.lowerIneq x) y v.ofLp.1 j)) •
          EuclideanSpace.single j (1 : ℝ)) i = inner ℝ (∑ j : Fin m,
            (-w j * (v.ofLp.2 j + fderiv ℝ (P.lowerIneq x) y v.ofLp.1 j)) •
            EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ)) := by
        simp [EuclideanSpace.inner_single_right]
      rw [h1, sum_inner]
      simp [inner_smul_left, EuclideanSpace.inner_single_left, PiLp.single_apply]
    rw [hsum_i]; ring

private lemma tendsto_fderiv_lowerIneq (P : BilevelProblem d l m p q)
    (hsmooth : P.HasStandingSmoothness) {xk : ℕ → Euc d} {yk : ℕ → Euc l}
    {xBar : Euc d} {yBar : Euc l}
    (hxy_t : Tendsto (fun k ↦ WithLp.toLp 2 (xk k, yk k)) atTop
      (𝓝 (WithLp.toLp 2 (xBar, yBar)))) :
    Tendsto (fun k ↦ fderiv ℝ (P.lowerIneq (xk k)) (yk k)) atTop
      (𝓝 (fderiv ℝ (P.lowerIneq xBar) yBar)) := by
  have hg2 := (P.hasStandingSmoothness_def.mp hsmooth).2.2.2.2
  let eXY := (WithLp.prodContinuousLinearEquiv 2 ℝ (Euc d) (Euc l)).symm.toContinuousLinearMap
  let inr := eXY.comp (ContinuousLinearMap.inr ℝ (Euc d) (Euc l))
  have hfg : Continuous (fun xy : WithLp 2 (Euc d × Euc l) ↦
      (fderiv ℝ (fun z : WithLp 2 (Euc d × Euc l) ↦ P.lowerIneq z.ofLp.1 z.ofLp.2) xy).comp
        inr) :=
    (compL ℝ (Euc l) (WithLp 2 (Euc d × Euc l)) (Euc m)).continuous₂.comp
      ((hg2.continuous_fderiv (by norm_num)).prodMk continuous_const)
  refine ((hfg.tendsto (WithLp.toLp 2 (xBar, yBar))).comp hxy_t).congr'
    (Eventually.of_forall fun k ↦ ?_) |>.trans_eq ?_
  · have h1 : HasFDerivAt (fun b ↦ WithLp.toLp 2 (xk k, b)) inr (yk k) := by
      have he : (fun b : Euc l ↦ (WithLp.toLp 2 (xk k, b) : WithLp 2 (Euc d × Euc l))) =
          fun b ↦ WithLp.toLp 2 (xk k, (0 : Euc l)) + inr b := by
        ext b : 1; apply WithLp.ofLp_injective 2; simp [inr, eXY]
      rw [he]; exact inr.hasFDerivAt.const_add _
    exact (((hg2.differentiable (by norm_num) _).hasFDerivAt.comp (yk k) h1).fderiv).symm
  · have h1 : HasFDerivAt (fun b ↦ WithLp.toLp 2 (xBar, b)) inr yBar := by
      have he : (fun b : Euc l ↦ (WithLp.toLp 2 (xBar, b) : WithLp 2 (Euc d × Euc l))) =
          fun b ↦ WithLp.toLp 2 (xBar, (0 : Euc l)) + inr b := by
        ext b : 1; apply WithLp.ofLp_injective 2; simp [inr, eXY]
      rw [he]; exact inr.hasFDerivAt.const_add _
    exact congr_arg 𝓝 ((((hg2.differentiable (by norm_num) _).hasFDerivAt.comp
      yBar h1).fderiv).symm)

private lemma tendsto_scaleOne (P : BilevelProblem d l m p q)
    {xk : ℕ → Euc d} {yk : ℕ → Euc l} {xBar : Euc d} {yBar : Euc l}
    (hgy_t : Tendsto (fun k ↦ fderiv ℝ (P.lowerIneq (xk k)) (yk k)) atTop
      (𝓝 (fderiv ℝ (P.lowerIneq xBar) yBar))) :
    Tendsto (fun k ↦ (P.scaleOne (xk k) (yk k)).toContinuousLinearMap) atTop
      (𝓝 (P.scaleOne xBar yBar).toContinuousLinearMap) := by
  let B_opL : (Euc m →L[ℝ] Euc l) →ₗ[ℝ] (YS l m →L[ℝ] YS l m) :=
    { toFun := fun A ↦ blockCLM 0 (-A) 0 0
      map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦
        lpInj (by
          simp only [blockCLM_apply, add_apply, WithLp.ofLp_add, Prod.fst_add, zero_apply,
            neg_apply, zero_add, neg_add]) (by simp)
      map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦
        lpInj (by
          simp only [blockCLM_apply, smul_apply, WithLp.ofLp_smul, Prod.smul_fst, zero_apply,
            neg_apply, RingHom.id_apply, zero_add, smul_neg]) (by simp) }
  let B_op : (Euc m →L[ℝ] Euc l) →L[ℝ] (YS l m →L[ℝ] YS l m) :=
    { toLinearMap := B_opL, cont := B_opL.continuous_of_finiteDimensional }
  have hB_eq (x : Euc d) (y : Euc l) : (P.scaleOne x y).toContinuousLinearMap =
      blockCLM (.id ℝ _) 0 0 (-ContinuousLinearMap.id ℝ (Euc m)) +
        B_op (fderiv ℝ (P.lowerIneq x) y).adjoint := by
    ext v; apply WithLp.ofLp_injective 2
    simp only [ContinuousLinearEquiv.coe_coe, scaleOne_apply, add_apply, blockCLM_apply,
      ContinuousLinearMap.id_apply, zero_apply, neg_apply, B_op, B_opL,
      ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_add,
      WithLp.ofLp_toLp, Prod.mk_add_mk, zero_add, add_zero, sub_eq_add_neg]
  simp_rw [hB_eq]
  exact tendsto_const_nhds.add ((B_op.continuous.tendsto _).comp
    ((ContinuousLinearMap.adjoint.continuous.tendsto _).comp hgy_t))

private lemma tendsto_lowerLagrangianHessianYY (P : BilevelProblem d l m p q)
    (hsmooth : P.HasStandingSmoothness) {xk : ℕ → Euc d} {yk : ℕ → Euc l}
    {κk : ℕ → Euc m} {xBar : Euc d} {yBar : Euc l} {uBar : Euc m}
    (hxy_t : Tendsto (fun k ↦ WithLp.toLp 2 (xk k, yk k)) atTop
      (𝓝 (WithLp.toLp 2 (xBar, yBar))))
    (hκ_t : ∀ i : Fin m, Tendsto (fun k ↦ κk k i) atTop (𝓝 (uBar i))) :
    Tendsto (fun k ↦ P.lowerLagrangianHessianYY (xk k) (yk k) (κk k)) atTop
      (𝓝 (P.lowerLagrangianHessianYY xBar yBar uBar)) := by
  have hcd_gf : ContDiff ℝ 1 (fun xy : WithLp 2 (Euc d × Euc l) ↦
      ∇ (P.lowerObj xy.ofLp.1) xy.ofLp.2) := P.contDiff_grad_lowerObj_sm hsmooth
  have hcd_gi (i : Fin m) : ContDiff ℝ 1 (fun xy : WithLp 2 (Euc d × Euc l) ↦
      ∇ (fun y' ↦ P.lowerIneq xy.ofLp.1 y' i) xy.ofLp.2) :=
    P.contDiff_grad_lowerIneq_sm hsmooth i
  let eXY := (WithLp.prodContinuousLinearEquiv 2 ℝ (Euc d) (Euc l)).symm.toContinuousLinearMap
  let inr := eXY.comp (ContinuousLinearMap.inr ℝ (Euc d) (Euc l))
  have hhf : Continuous (fun xy : WithLp 2 (Euc d × Euc l) ↦
      (fderiv ℝ (fun z ↦ ∇ (P.lowerObj z.ofLp.1) z.ofLp.2) xy).comp inr) :=
    (compL ℝ (Euc l) (WithLp 2 (Euc d × Euc l)) (Euc l)).continuous₂.comp
      ((hcd_gf.continuous_fderiv one_ne_zero).prodMk continuous_const)
  have hhgi (i : Fin m) : Continuous (fun xy : WithLp 2 (Euc d × Euc l) ↦
      (fderiv ℝ (fun z ↦ ∇ (fun y' ↦ P.lowerIneq z.ofLp.1 y' i) z.ofLp.2) xy).comp inr) :=
    (compL ℝ (Euc l) (WithLp 2 (Euc d × Euc l)) (Euc l)).continuous₂.comp
      (((hcd_gi i).continuous_fderiv one_ne_zero).prodMk continuous_const)
  have hsum_terms : Tendsto (fun k ↦ ∑ i : Fin m,
      κk k i • ((fderiv ℝ (fun z ↦ ∇ (fun y' ↦ P.lowerIneq z.ofLp.1 y' i) z.ofLp.2)
        (WithLp.toLp 2 (xk k, yk k))).comp inr)) atTop
      (𝓝 (∑ i : Fin m, uBar i •
        ((fderiv ℝ (fun z ↦ ∇ (fun y' ↦ P.lowerIneq z.ofLp.1 y' i) z.ofLp.2)
          (WithLp.toLp 2 (xBar, yBar))).comp inr))) := by
    classical
    let F_term : Fin m → ℕ → (Euc l →L[ℝ] Euc l) := fun i k ↦
      κk k i • ((fderiv ℝ (fun z ↦ ∇ (fun y' ↦ P.lowerIneq z.ofLp.1 y' i) z.ofLp.2)
        (WithLp.toLp 2 (xk k, yk k))).comp inr)
    let L_term : Fin m → (Euc l →L[ℝ] Euc l) := fun i ↦ uBar i •
      ((fderiv ℝ (fun z ↦ ∇ (fun y' ↦ P.lowerIneq z.ofLp.1 y' i) z.ofLp.2)
        (WithLp.toLp 2 (xBar, yBar))).comp inr)
    have hterm_t (i : Fin m) : Tendsto (F_term i) atTop (𝓝 (L_term i)) :=
      (hκ_t i).smul (((hhgi i).tendsto _).comp hxy_t)
    suffices ∀ s : Finset (Fin m),
        Tendsto (fun k ↦ ∑ i ∈ s, F_term i k) atTop (𝓝 (∑ i ∈ s, L_term i)) from
      this Finset.univ
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert a s has ih => simp_rw [Finset.sum_insert has]; exact (hterm_t a).add ih
  have hsum : Tendsto (fun k ↦ (fderiv ℝ (fun z ↦ ∇ (P.lowerObj z.ofLp.1) z.ofLp.2)
      (WithLp.toLp 2 (xk k, yk k))).comp inr + ∑ i : Fin m,
      κk k i • ((fderiv ℝ (fun z ↦ ∇ (fun y' ↦ P.lowerIneq z.ofLp.1 y' i) z.ofLp.2)
        (WithLp.toLp 2 (xk k, yk k))).comp inr)) atTop
      (𝓝 ((fderiv ℝ (fun z ↦ ∇ (P.lowerObj z.ofLp.1) z.ofLp.2)
        (WithLp.toLp 2 (xBar, yBar))).comp inr + ∑ i : Fin m, uBar i •
          ((fderiv ℝ (fun z ↦ ∇ (fun y' ↦ P.lowerIneq z.ofLp.1 y' i) z.ofLp.2)
            (WithLp.toLp 2 (xBar, yBar))).comp inr))) :=
    ((hhf.tendsto _).comp hxy_t).add hsum_terms
  refine (hsum.congr' (Eventually.of_forall fun k ↦ ?_)).trans_eq (congr_arg 𝓝 ?_)
  · ext y' : 1
    simp only [P.lowerLagrangianHessianYY_apply, add_apply, sum_apply, smul_apply]
    congr 1
    · have h1 : HasFDerivAt (fun b ↦ WithLp.toLp 2 (xk k, b)) inr (yk k) := by
        have he : (fun b ↦ (WithLp.toLp 2 (xk k, b) : WithLp 2 (Euc d × Euc l))) =
            fun b ↦ WithLp.toLp 2 (xk k, (0 : Euc l)) + inr b := by
          ext b : 1; apply WithLp.ofLp_injective 2; simp [inr, eXY]
        rw [he]; exact inr.hasFDerivAt.const_add _
      exact congr_arg (· y')
        (((hcd_gf.differentiable one_ne_zero _).hasFDerivAt.comp (yk k) h1).fderiv.symm)
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 : HasFDerivAt (fun b ↦ WithLp.toLp 2 (xk k, b)) inr (yk k) := by
        have he : (fun b ↦ (WithLp.toLp 2 (xk k, b) : WithLp 2 (Euc d × Euc l))) =
            fun b ↦ WithLp.toLp 2 (xk k, (0 : Euc l)) + inr b := by
          ext b : 1; apply WithLp.ofLp_injective 2; simp [inr, eXY]
        rw [he]; exact inr.hasFDerivAt.const_add _
      congr 1
      exact congr_arg (· y')
        (((hcd_gi i).differentiable one_ne_zero _).hasFDerivAt.comp (yk k) h1).fderiv.symm
  · ext y' : 1
    simp only [P.lowerLagrangianHessianYY_apply, add_apply, sum_apply, smul_apply]
    congr 1
    · have h1 : HasFDerivAt (fun b ↦ WithLp.toLp 2 (xBar, b)) inr yBar := by
        have he : (fun b ↦ (WithLp.toLp 2 (xBar, b) : WithLp 2 (Euc d × Euc l))) =
            fun b ↦ WithLp.toLp 2 (xBar, (0 : Euc l)) + inr b := by
          ext b : 1; apply WithLp.ofLp_injective 2; simp [inr, eXY]
        rw [he]; exact inr.hasFDerivAt.const_add _
      exact congr_arg (· y')
        (((hcd_gf.differentiable one_ne_zero _).hasFDerivAt.comp yBar h1).fderiv.symm)
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 : HasFDerivAt (fun b ↦ WithLp.toLp 2 (xBar, b)) inr yBar := by
        have he : (fun b ↦ (WithLp.toLp 2 (xBar, b) : WithLp 2 (Euc d × Euc l))) =
            fun b ↦ WithLp.toLp 2 (xBar, (0 : Euc l)) + inr b := by
          ext b : 1; apply WithLp.ofLp_injective 2; simp [inr, eXY]
        rw [he]; exact inr.hasFDerivAt.const_add _
      congr 1
      exact congr_arg (· y')
        (((hcd_gi i).differentiable one_ne_zero _).hasFDerivAt.comp yBar h1).fderiv.symm

private lemma tendsto_kktOperatorA (P : BilevelProblem d l m p q)
    {xk : ℕ → Euc d} {yk : ℕ → Euc l} {κk : ℕ → Euc m} {Wk : ℕ → (Euc m →L[ℝ] Euc m)}
    {xBar : Euc d} {yBar : Euc l} {uBar : Euc m} {W₀ : Euc m →L[ℝ] Euc m}
    (hH_t : Tendsto (fun k ↦ P.lowerLagrangianHessianYY (xk k) (yk k) (κk k)) atTop
      (𝓝 (P.lowerLagrangianHessianYY xBar yBar uBar)))
    (hgy_t : Tendsto (fun k ↦ fderiv ℝ (P.lowerIneq (xk k)) (yk k)) atTop
      (𝓝 (fderiv ℝ (P.lowerIneq xBar) yBar)))
    (hW_t : Tendsto Wk atTop (𝓝 W₀)) :
    Tendsto (fun k ↦ P.kktOperatorA (xk k) (yk k) (κk k) (Wk k)) atTop
      (𝓝 (P.kktOperatorA xBar yBar uBar W₀)) := by
  let B4L : ((Euc l →L[ℝ] Euc l) × (Euc m →L[ℝ] Euc l)) ×
      ((Euc l →L[ℝ] Euc m) × (Euc m →L[ℝ] Euc m)) →ₗ[ℝ] (YS l m →L[ℝ] YS l m) :=
    { toFun := fun q ↦ blockCLM q.1.1 q.1.2 q.2.1 q.2.2
      map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦
        lpInj (by
          simp only [blockCLM_apply, WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, add_apply]; abel)
          (by
            simp only [blockCLM_apply, WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, add_apply]
            abel)
      map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦
        lpInj (by
          simp only [blockCLM_apply, WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd,
            RingHom.id_apply, smul_apply, smul_add])
          (by
            simp only [blockCLM_apply, WithLp.ofLp_smul, Prod.smul_snd, Prod.smul_fst,
              RingHom.id_apply, smul_apply, smul_add]) }
  let B4 : ((Euc l →L[ℝ] Euc l) × (Euc m →L[ℝ] Euc l)) ×
      ((Euc l →L[ℝ] Euc m) × (Euc m →L[ℝ] Euc m)) →L[ℝ] (YS l m →L[ℝ] YS l m) :=
    { toLinearMap := B4L, cont := B4L.continuous_of_finiteDimensional }
  let qPtA (x : Euc d) (y : Euc l) (κ : Euc m) (W : Euc m →L[ℝ] Euc m) :
      ((Euc l →L[ℝ] Euc l) × (Euc m →L[ℝ] Euc l)) ×
        ((Euc l →L[ℝ] Euc m) × (Euc m →L[ℝ] Euc m)) :=
    ((P.lowerLagrangianHessianYY x y κ, (fderiv ℝ (P.lowerIneq x) y).adjoint),
      ((W - ContinuousLinearMap.id ℝ (Euc m)).comp (fderiv ℝ (P.lowerIneq x) y), W))
  have hA_eq_B4 (x : Euc d) (y : Euc l) (κ : Euc m) (W : Euc m →L[ℝ] Euc m) :
      P.kktOperatorA x y κ W = B4 (qPtA x y κ W) := by
    rw [P.kktOperatorA_def]; rfl
  simp_rw [hA_eq_B4]
  refine (B4.continuous.tendsto (qPtA xBar yBar uBar W₀)).comp ?_
  exact (hH_t.prodMk_nhds ((ContinuousLinearMap.adjoint.continuous.tendsto _).comp
    hgy_t)).prodMk_nhds
    ((((compL ℝ (Euc l) (Euc m) (Euc m)).continuous₂.tendsto _).comp
      ((hW_t.sub tendsto_const_nhds).prodMk_nhds hgy_t)).prodMk_nhds hW_t)

private lemma cj_mapG_fst_two (P : BilevelProblem d l m p q) (pBar : Tot4 d l m)
    {M : Tot4 d l m →L[ℝ] Tot4 d l m} (hM : M ∈ clarkeJacobian P.mapG pBar) (v : Tot4 d l m) :
    (M v).ofLp.1 = v.ofLp.1 ∧ (M v).ofLp.2.ofLp.1 = v.ofLp.2.ofLp.1 := by
  let p₁ : (Tot4 d l m →L[ℝ] Tot4 d l m) →ₗ[ℝ] (Tot4 d l m →L[ℝ] ℝ) :=
    ((compL ℝ (Tot4 d l m) (Tot4 d l m) ℝ) (prσ d l m)).toLinearMap
  let p₂ : (Tot4 d l m →L[ℝ] Tot4 d l m) →ₗ[ℝ] (Tot4 d l m →L[ℝ] Euc d) :=
    ((compL ℝ (Tot4 d l m) (Tot4 d l m) (Euc d)) (prX d l m)).toLinearMap
  rw [clarkeJacobian_def] at hM
  have h1 : p₁ M = prσ d l m := by
    have hpr₁ : prσ d l m ∘ P.mapG = prσ d l m := funext fun _ ↦ rfl
    rw [← Set.mem_singleton_iff, ← (convex_singleton (𝕜 := ℝ) (prσ d l m)).convexHull_eq]
    exact convexHull_mono (s := p₁ '' bouligandJacobian P.mapG pBar) (t := {prσ d l m})
      (by rintro _ ⟨N, ⟨pk, _, hpk_d, hpk_f⟩, rfl⟩
          change (prσ d l m).comp N = prσ d l m
          refine tendsto_nhds_unique ((p₁.continuous_of_finiteDimensional.tendsto N).comp hpk_f)
            (tendsto_const_nhds.congr fun k ↦ ?_)
          have h0 : HasFDerivAt (prσ d l m ∘ P.mapG) (prσ d l m) (pk k) :=
            hpr₁.symm ▸ (prσ d l m).hasFDerivAt
          exact (((prσ d l m).hasFDerivAt.comp (pk k) (hpk_d k).hasFDerivAt).unique h0).symm)
      (p₁.image_convexHull _ ▸ Set.mem_image_of_mem p₁ hM)
  have h2 : p₂ M = prX d l m := by
    have hpr₂ : prX d l m ∘ P.mapG = prX d l m := funext fun _ ↦ rfl
    rw [← Set.mem_singleton_iff, ← (convex_singleton (𝕜 := ℝ) (prX d l m)).convexHull_eq]
    exact convexHull_mono (s := p₂ '' bouligandJacobian P.mapG pBar) (t := {prX d l m})
      (by rintro _ ⟨N, ⟨pk, _, hpk_d, hpk_f⟩, rfl⟩
          change (prX d l m).comp N = prX d l m
          refine tendsto_nhds_unique ((p₂.continuous_of_finiteDimensional.tendsto N).comp hpk_f)
            (tendsto_const_nhds.congr fun k ↦ ?_)
          have h0 : HasFDerivAt (prX d l m ∘ P.mapG) (prX d l m) (pk k) :=
            hpr₂.symm ▸ (prX d l m).hasFDerivAt
          exact (((prX d l m).hasFDerivAt.comp (pk k) (hpk_d k).hasFDerivAt).unique h0).symm)
      (p₂.image_convexHull _ ▸ Set.mem_image_of_mem p₂ hM)
  exact ⟨DFunLike.congr_fun h1 v, DFunLike.congr_fun h2 v⟩

private lemma cj_mapG_maxRank (P : BilevelProblem d l m p q) (hsmooth : P.HasStandingSmoothness)
    {xBar : Euc d} {yBar : Euc l} {uBar : Euc m}
    (hkkt : P.IsLowerKKT xBar yBar uBar) (hsr : P.HasLowerStrongRegularity xBar yBar uBar) :
    HasMaximalRankClarkeJacobian P.mapG (embYS4 d l m 0 xBar (WithLp.toLp 2 (yBar, uBar))) := by
  classical
  let pBar := embYS4 d l m 0 xBar (WithLp.toLp 2 (yBar, uBar))
  let resYS : (Tot4 d l m →L[ℝ] Tot4 d l m) →L[ℝ] (YS l m →L[ℝ] YS l m) :=
    (compL ℝ (YS l m) (Tot4 d l m) (YS l m)
      ((WithLp.sndL 2 ℝ (Euc d) (YS l m)).comp (WithLp.sndL 2 ℝ ℝ (Tot3 d l m)))).comp
      ((compL ℝ (YS l m) (Tot4 d l m) (Tot4 d l m)).flip (embYS4L d l m))
  have hres_apply (T : Tot4 d l m →L[ℝ] Tot4 d l m) (v : YS l m) :
      resYS T v = (T (embYS4L d l m v)).ofLp.2.ofLp.2 := rfl
  let A_img : (Euc m →L[ℝ] Euc m) → YS l m →L[ℝ] YS l m :=
    fun W ↦ (P.scaleOne xBar yBar).toContinuousLinearMap.comp (P.kktOperatorA xBar yBar uBar W)
  let S_clarke := A_img '' VariationalAnalysis.clarkeJacobian (negOrthantProj m)
    (uBar + P.lowerIneq xBar yBar)
  have hS_conv : Convex ℝ S_clarke := by
    let F_aff : (Euc m →L[ℝ] Euc m) →ₗ[ℝ] (YS l m →L[ℝ] YS l m) :=
      { toFun := fun W ↦ (P.scaleOne xBar yBar).toContinuousLinearMap.comp
          (blockCLM 0 0 (W.comp (fderiv ℝ (P.lowerIneq xBar) yBar)) W)
        map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun v ↦ by
          simp only [ContinuousLinearMap.comp_apply, add_apply, ← map_add]
          congr 1; exact lpInj (by simp) (by simp; abel)
        map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun v ↦ by
          simp only [ContinuousLinearMap.comp_apply, RingHom.id_apply, smul_apply, ← map_smul]
          congr 1; exact lpInj (by simp) (by simp [smul_add]) }
    let C₀ : YS l m →L[ℝ] YS l m := (P.scaleOne xBar yBar).toContinuousLinearMap.comp
      (blockCLM (P.lowerLagrangianHessianYY xBar yBar uBar)
        (fderiv ℝ (P.lowerIneq xBar) yBar).adjoint
        (-(fderiv ℝ (P.lowerIneq xBar) yBar)) 0)
    have hA_eq (W : Euc m →L[ℝ] Euc m) : A_img W = C₀ + F_aff W := by
      ext v; apply WithLp.ofLp_injective 2
      simp only [A_img, C₀, F_aff, ContinuousLinearMap.comp_apply, add_apply,
        ContinuousLinearEquiv.coe_coe, kktOperatorA_apply, scaleOne_apply, blockCLM_apply,
        LinearMap.coe_mk, AddHom.coe_mk, zero_apply, neg_apply, ContinuousLinearMap.id_apply,
        WithLp.ofLp_add, Prod.mk_add_mk, WithLp.ofLp_toLp, zero_add, add_zero, sub_eq_add_neg,
        map_add, map_neg]
      exact Prod.ext (by abel) (by abel)
    rw [show S_clarke = (fun T ↦ C₀ + T) '' (F_aff ''
        VariationalAnalysis.clarkeJacobian (negOrthantProj m) (uBar + P.lowerIneq xBar yBar)) by
      ext T; simp only [S_clarke, Set.mem_image]
      constructor
      · rintro ⟨W, hW, rfl⟩; exact ⟨F_aff W, ⟨W, hW, rfl⟩, (hA_eq W).symm⟩
      · rintro ⟨_, ⟨W, hW, rfl⟩, rfl⟩; exact ⟨W, hW, hA_eq W⟩]
    exact ((convex_clarkeJacobian _ _).linear_image F_aff).translate C₀
  have hbj_mem : ∀ M ∈ bouligandJacobian P.mapG pBar, resYS M ∈ S_clarke := by
    rintro M ⟨pk, hpk_t, hpk_d, hpk_f⟩
    let σk (k : ℕ) : ℝ := (pk k).ofLp.1
    let xk (k : ℕ) : Euc d := (pk k).ofLp.2.ofLp.1
    let yk (k : ℕ) : Euc l := (pk k).ofLp.2.ofLp.2.ofLp.1
    let sk (k : ℕ) : Euc m := (pk k).ofLp.2.ofLp.2.ofLp.2
    let wk (k : ℕ) : Fin m → ℝ := fun i ↦ if σk k = 0 then
      (if 0 < sk k i + P.lowerIneq (xk k) (yk k) i then 0 else 1)
      else P.sbalWeight (σk k ^ 2) 1 (xk k) (yk k) (sk k) i
    have hwk_Icc (k : ℕ) (i : Fin m) : wk k i ∈ Set.Icc (0 : ℝ) 1 := by
      dsimp only [wk]; split_ifs
      · exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨zero_le_one, le_rfl⟩
      · exact P.sbalWeight_mem_Icc (sq_pos_of_ne_zero ‹_›) zero_lt_one _ _ _ i
    obtain ⟨w₀, hw₀_mem, φ, hφ, hw_t⟩ :=
      (isCompact_univ_pi fun _ : Fin m ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).tendsto_subseq
        fun k i _ ↦ hwk_Icc k i
    have hσ_t : Tendsto σk atTop (𝓝 0) :=
      ((prσ d l m).continuous.tendsto pBar).comp hpk_t
    have hx_t : Tendsto xk atTop (𝓝 xBar) :=
      ((prX d l m).continuous.tendsto pBar).comp hpk_t
    have hy_t : Tendsto yk atTop (𝓝 yBar) :=
      ((prY d l m).continuous.tendsto pBar).comp hpk_t
    have hs_t : Tendsto sk atTop (𝓝 uBar) :=
      ((prS d l m).continuous.tendsto pBar).comp hpk_t
    have hxy_t : Tendsto (fun k ↦ WithLp.toLp 2 (xk k, yk k)) atTop
        (𝓝 (WithLp.toLp 2 (xBar, yBar))) :=
      ((prXY d l m).continuous.tendsto pBar).comp hpk_t
    have hg_t (i : Fin m) : Tendsto (fun k ↦ P.lowerIneq (xk k) (yk k) i) atTop
        (𝓝 (P.lowerIneq xBar yBar i)) :=
      (((ep i).continuous.comp (P.hasStandingSmoothness_def.mp hsmooth).2.2.2.2.continuous).tendsto
        _).comp hxy_t
    have hκ_t (i : Fin m) : Tendsto (fun k ↦ P.sbalKappa (σk k ^ 2) 1 (xk k) (yk k) (sk k) i)
        atTop (𝓝 (uBar i)) := by
      have ht_i := ((tendsto_const_nhds (x := (1 : ℝ))).mul
        (((ep i).continuous.tendsto uBar).comp hs_t)).add (hg_t i)
      have hsq_t := ((ht_i.pow 2).add ((tendsto_const_nhds (x := (4 : ℝ))).mul
        ((hσ_t.pow 2).mul (tendsto_const_nhds (x := (1 : ℝ)))))).sqrt
      have hlim : (1 / 2 : ℝ) * (Real.sqrt ((1 * (ep i uBar) + P.lowerIneq xBar yBar i) ^ 2 +
          4 * (0 ^ 2 * 1)) + (1 * (ep i uBar) + P.lowerIneq xBar yBar i)) = uBar i := by
        rw [show ep i uBar = uBar i from rfl, one_mul, zero_pow two_ne_zero, zero_mul, mul_zero,
          add_zero, Real.sqrt_sq_eq_abs]
        rcases P.isLowerKKT_iff_gradient.mp hkkt with ⟨hg_le, hu_nn, hcompl, _⟩
        rcases (hg_le i).lt_or_eq with hgi | hgi
        · rw [(mul_eq_zero.mp (hcompl i)).resolve_right hgi.ne, zero_add, abs_of_neg hgi]; ring
        · rw [hgi, add_zero, abs_of_nonneg (hu_nn i)]; ring
      have heq : (fun k ↦ P.sbalKappa (σk k ^ 2) 1 (xk k) (yk k) (sk k) i) = fun k ↦
          (1 / 2 : ℝ) * (Real.sqrt ((1 * sk k i + P.lowerIneq (xk k) (yk k) i) ^ 2 +
            4 * (σk k ^ 2 * 1)) + (1 * sk k i + P.lowerIneq (xk k) (yk k) i)) :=
        funext fun k ↦ by rw [P.sbalKappa_apply_eq_half_sqrt_add, mul_assoc (4 : ℝ)]
      rw [heq]
      exact Filter.Tendsto.mono_right ((hsq_t.add ht_i).const_mul (1 / 2 : ℝ))
        (le_of_eq (congr_arg 𝓝 hlim))
    have ht_lim (i : Fin m) : Tendsto (fun k ↦ sk k i + P.lowerIneq (xk k) (yk k) i) atTop
        (𝓝 ((uBar + P.lowerIneq xBar yBar) i)) :=
      (((ep i).continuous.tendsto uBar).comp hs_t).add (hg_t i)
    have hw_pos (i : Fin m) (hi : 0 < (uBar + P.lowerIneq xBar yBar) i) : w₀ i = 0 := by
      have hev := (ht_lim i).eventually (lt_mem_nhds hi)
      have hwk_t : Tendsto (fun k ↦ wk k i) atTop (𝓝 0) := by
        have hnz : Tendsto (fun k ↦ P.sbalWeight (σk k ^ 2) 1 (xk k) (yk k) (sk k) i)
            atTop (𝓝 0) := by
          rcases P.isLowerKKT_iff_gradient.mp hkkt with ⟨hle, _, hcompl, _⟩
          have hκ_pos : 0 < uBar i := by
            have := hle i; simp only [PiLp.add_apply] at hi; linarith
          have hg0 : P.lowerIneq xBar yBar i = 0 :=
            (mul_eq_zero.mp (hcompl i)).resolve_left hκ_pos.ne'
          have hz_i : Tendsto (fun k ↦ P.sbalZ (σk k ^ 2) 1 (xk k) (yk k) (sk k) i) atTop
              (𝓝 0) := by
            have heq : (fun k ↦ P.sbalZ (σk k ^ 2) 1 (xk k) (yk k) (sk k) i) = fun k ↦
                P.sbalKappa (σk k ^ 2) 1 (xk k) (yk k) (sk k) i -
                  (sk k i + P.lowerIneq (xk k) (yk k) i) := funext fun k ↦ by
              rw [P.sbalKappa_apply, one_mul]; ring
            have hlim : uBar i - (uBar + P.lowerIneq xBar yBar) i = 0 := by
              simp [PiLp.add_apply, hg0]
            rw [heq]; exact ((hκ_t i).sub (ht_lim i)).trans_eq (congr_arg 𝓝 hlim)
          simp_rw [P.sbalWeight_def]
          have hden : Tendsto (fun k ↦ P.sbalZ (σk k ^ 2) 1 (xk k) (yk k) (sk k) i +
              P.sbalKappa (σk k ^ 2) 1 (xk k) (yk k) (sk k) i / 1) atTop (𝓝 (0 + uBar i / 1)) :=
            hz_i.add ((hκ_t i).div_const 1)
          have hlim_w : (0 : ℝ) / (0 + uBar i / 1) = 0 := zero_div _
          exact Filter.Tendsto.mono_right ((hz_i.div hden (by linarith)).congr fun _ ↦ rfl)
            (le_of_eq (congr_arg 𝓝 hlim_w))
        refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
        filter_upwards [hev, hnz.eventually (Metric.ball_mem_nhds 0 hε)] with k hk_gt hk_ε
        by_cases hσ : σk k = 0
        · simp only [wk, hσ, ↓reduceIte, hk_gt]; simpa [dist_self] using hε
        · simp only [wk, hσ, ↓reduceIte]; exact hk_ε
      exact tendsto_nhds_unique (((continuous_apply i).tendsto w₀).comp hw_t)
        (hwk_t.comp hφ.tendsto_atTop)
    have hw_neg (i : Fin m) (hi : (uBar + P.lowerIneq xBar yBar) i < 0) : w₀ i = 1 := by
      have hev := (ht_lim i).eventually (gt_mem_nhds hi)
      have hwk_t : Tendsto (fun k ↦ wk k i) atTop (𝓝 1) := by
        have hnz : Tendsto (fun k ↦ P.sbalWeight (σk k ^ 2) 1 (xk k) (yk k) (sk k) i)
            atTop (𝓝 1) := by
          have hg_i_neg : P.lowerIneq xBar yBar i < 0 := by
            have hu := (P.isLowerKKT_iff_gradient.mp hkkt).2.1 i
            simp only [PiLp.add_apply] at hi; linarith
          have hu0 : uBar i = 0 :=
            ((mul_eq_zero.mp ((P.isLowerKKT_iff_gradient.mp hkkt).2.2.1 i)).resolve_right
              hg_i_neg.ne)
          have hz_lim : Tendsto (fun k ↦ P.sbalZ (σk k ^ 2) 1 (xk k) (yk k) (sk k) i) atTop
              (𝓝 (-P.lowerIneq xBar yBar i)) := by
            have heq : (fun k ↦ P.sbalZ (σk k ^ 2) 1 (xk k) (yk k) (sk k) i) = fun k ↦
                P.sbalKappa (σk k ^ 2) 1 (xk k) (yk k) (sk k) i -
                  (sk k i + P.lowerIneq (xk k) (yk k) i) := funext fun k ↦ by
              rw [P.sbalKappa_apply, one_mul]; ring
            have hlim : uBar i - (uBar + P.lowerIneq xBar yBar) i =
                -P.lowerIneq xBar yBar i := by simp [PiLp.add_apply, hu0]
            rw [heq]; exact ((hκ_t i).sub (ht_lim i)).trans_eq (congr_arg 𝓝 hlim)
          have hκ0 : Tendsto (fun k ↦ P.sbalKappa (σk k ^ 2) 1 (xk k) (yk k) (sk k) i) atTop
              (𝓝 0) := (hκ_t i).trans_eq (congr_arg 𝓝 hu0)
          simp_rw [P.sbalWeight_def]
          have hden : Tendsto (fun k ↦ P.sbalZ (σk k ^ 2) 1 (xk k) (yk k) (sk k) i +
              P.sbalKappa (σk k ^ 2) 1 (xk k) (yk k) (sk k) i / 1) atTop
              (𝓝 (-P.lowerIneq xBar yBar i + 0 / 1)) := hz_lim.add (hκ0.div_const 1)
          have hlim_w : (-P.lowerIneq xBar yBar i) / (-P.lowerIneq xBar yBar i + 0 / 1) = 1 := by
            rw [zero_div, add_zero, div_self (neg_ne_zero.mpr hg_i_neg.ne)]
          exact Filter.Tendsto.mono_right ((hz_lim.div hden (by linarith)).congr fun _ ↦ rfl)
            (le_of_eq (congr_arg 𝓝 hlim_w))
        refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
        filter_upwards [hev, hnz.eventually (Metric.ball_mem_nhds 1 hε)] with k hk_lt hk_ε
        by_cases hσ : σk k = 0
        · simp only [wk, hσ, ↓reduceIte, not_lt.mpr hk_lt.le]; simpa [dist_self] using hε
        · simp only [wk, hσ, ↓reduceIte]; exact hk_ε
      exact tendsto_nhds_unique (((continuous_apply i).tendsto w₀).comp hw_t)
        (hwk_t.comp hφ.tendsto_atTop)
    have hw₀_clarke : diagEuclideanCLM w₀ ∈
        VariationalAnalysis.clarkeJacobian (negOrthantProj m) (uBar + P.lowerIneq xBar yBar) :=
      mem_clarkeJacobian_negOrthantProj_iff.mpr
        ⟨w₀, rfl, hw_pos, hw_neg, fun i _ ↦ hw₀_mem i (Set.mem_univ i)⟩
    have hfd_ys (k : ℕ) : resYS (fderiv ℝ P.mapG (pk k)) =
        (P.scaleOne (xk k) (yk k)).toContinuousLinearMap.comp
          (P.kktOperatorA (xk k) (yk k) (P.sbalKappa (σk k ^ 2) 1 (xk k) (yk k) (sk k))
            (diagEuclideanCLM (wk k))) := by
      have hys_k : embYS4 d l m (σk k) (xk k) (WithLp.toLp 2 (yk k, sk k)) = pk k :=
        lpInj rfl (lpInj rfl (lpInj rfl rfl))
      have hpk_d' : DifferentiableAt ℝ P.mapG
          (embYS4 d l m (σk k) (xk k) (WithLp.toLp 2 (yk k, sk k))) := by
        rw [hys_k]; exact hpk_d k
      have hfd_comp : HasFDerivAt (fun ys' : YS l m ↦ P.sbalMapC (σk k ^ 2) 1 (xk k)
          ys'.ofLp.1 ys'.ofLp.2) (resYS (fderiv ℝ P.mapG (pk k))) (WithLp.toLp 2 (yk k, sk k)) := by
        have hcomp := (((WithLp.sndL 2 ℝ _ _).comp (WithLp.sndL 2 ℝ _ _)).hasFDerivAt.comp _
          hpk_d'.hasFDerivAt).comp (WithLp.toLp 2 (yk k, sk k))
          (hasFDerivAt_embYS4 (σk k) (xk k) (WithLp.toLp 2 (yk k, sk k)))
        refine hcomp.congr_fderiv ?_
        ext v
        change (fderiv ℝ P.mapG (embYS4 d l m (σk k) (xk k) _) (embYS4L d l m v)).ofLp.2.ofLp.2 =
          (fderiv ℝ P.mapG (pk k) (embYS4L d l m v)).ofLp.2.ofLp.2
        rw [hys_k]
      by_cases hσ : σk k = 0
      · have hpk_d0 : DifferentiableAt ℝ P.mapG
            (embYS4 d l m 0 (xk k) (WithLp.toLp 2 (yk k, sk k))) := by
          rw [← hσ]; exact hpk_d'
        have ht_ne : ∀ i : Fin m, sk k i + P.lowerIneq (xk k) (yk k) i ≠ 0 := fun i ↦
          P.deriv_sbalZ_zero_of_diffAt hpk_d0 i
        have hfd0 := P.fderiv_ys_zero_sigma hsmooth ht_ne
        have hwk_eq : (fun i ↦ if 0 < sk k i + P.lowerIneq (xk k) (yk k) i then 0 else 1) =
            wk k := funext fun i ↦ by simp [wk, hσ]
        have hfd_comp0 : HasFDerivAt (fun ys' : YS l m ↦ P.sbalMapC 0 1 (xk k)
            ys'.ofLp.1 ys'.ofLp.2) (resYS (fderiv ℝ P.mapG (pk k)))
            (WithLp.toLp 2 (yk k, sk k)) := by
          simpa only [hσ, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using hfd_comp
        have hκ0 : P.sbalKappa (σk k ^ 2) 1 (xk k) (yk k) (sk k) =
            P.sbalKappa 0 1 (xk k) (yk k) (sk k) := by rw [hσ, zero_pow two_ne_zero]
        rw [hwk_eq] at hfd0; rw [hκ0]; exact hfd_comp0.unique hfd0
      · have hσsq : 0 < σk k ^ 2 := sq_pos_of_ne_zero hσ
        rw [← hfd_comp.fderiv,
          P.fderiv_sbalMapC_ys_eq hsmooth hσsq zero_lt_one (xk k) (yk k) (sk k),
          P.sbalScaleEquiv_one_eq_scaleOne hσsq]
        congr 1; ext v : 1; apply WithLp.ofLp_injective 2
        have hwk_eq : P.sbalWeight (σk k ^ 2) 1 (xk k) (yk k) (sk k) = wk k :=
          funext fun i ↦ by simp [wk, hσ]
        simp only [P.sbalOperatorB_apply, P.kktOperatorA_apply, P.sbalDiagW_def, div_one, hwk_eq]
    have hrhs_t : Tendsto (fun k ↦ (P.scaleOne (xk (φ k)) (yk (φ k))).toContinuousLinearMap.comp
        (P.kktOperatorA (xk (φ k)) (yk (φ k))
          (P.sbalKappa (σk (φ k) ^ 2) 1 (xk (φ k)) (yk (φ k)) (sk (φ k)))
          (diagEuclideanCLM (wk (φ k))))) atTop (𝓝 (A_img (diagEuclideanCLM w₀))) := by
      have hgy_t : Tendsto (fun k ↦ fderiv ℝ (P.lowerIneq (xk (φ k))) (yk (φ k))) atTop
          (𝓝 (fderiv ℝ (P.lowerIneq xBar) yBar)) :=
        P.tendsto_fderiv_lowerIneq hsmooth (hxy_t.comp hφ.tendsto_atTop)
      have hscale_t := P.tendsto_scaleOne hgy_t
      have hH_t := P.tendsto_lowerLagrangianHessianYY hsmooth (hxy_t.comp hφ.tendsto_atTop)
        fun i ↦ (hκ_t i).comp hφ.tendsto_atTop
      have hW_t : Tendsto (fun k ↦ diagEuclideanCLM (wk (φ k))) atTop
          (𝓝 (diagEuclideanCLM w₀)) := by
        let D_opL : (Fin m → ℝ) →ₗ[ℝ] (Euc m →L[ℝ] Euc m) :=
          { toFun := diagEuclideanCLM
            map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ PiLp.ext fun _ ↦
              by simp [add_mul]
            map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ PiLp.ext fun _ ↦
              by simp [mul_assoc] }
        let D_op : (Fin m → ℝ) →L[ℝ] (Euc m →L[ℝ] Euc m) :=
          { toLinearMap := D_opL, cont := D_opL.continuous_of_finiteDimensional }
        exact (D_op.continuous.tendsto w₀).comp hw_t
      have hA_t := P.tendsto_kktOperatorA hH_t hgy_t hW_t
      exact ((compL ℝ (YS l m) (YS l m) (YS l m)).continuous₂.tendsto _).comp
        (hscale_t.prodMk_nhds hA_t)
    have hM_eq : resYS M = A_img (diagEuclideanCLM w₀) := by
      have h1 : Tendsto (fun k ↦ resYS (fderiv ℝ P.mapG (pk (φ k)))) atTop (𝓝 (resYS M)) :=
        (resYS.continuous.tendsto M).comp (hpk_f.comp hφ.tendsto_atTop)
      have h2 : Tendsto (fun k ↦ resYS (fderiv ℝ P.mapG (pk (φ k)))) atTop
          (𝓝 (A_img (diagEuclideanCLM w₀))) := by
        dsimp only [A_img]
        exact hrhs_t.congr' (Eventually.of_forall fun k ↦ (hfd_ys (φ k)).symm)
      exact tendsto_nhds_unique h1 h2
    exact hM_eq ▸ ⟨diagEuclideanCLM w₀, hw₀_clarke, rfl⟩
  have hclarke_mem : ∀ M ∈ clarkeJacobian P.mapG pBar, resYS M ∈ S_clarke := by
    intro M hM; rw [clarkeJacobian_def] at hM
    exact (resYS.toLinearMap.image_convexHull _ ▸ Set.mem_image_of_mem resYS hM) |>
      convexHull_min (by rintro _ ⟨N, hN, rfl⟩; exact hbj_mem N hN) hS_conv
  rw [hasMaximalRankClarkeJacobian_iff_forall_injective rfl]
  intro M hM v₁ v₂ hMv
  have hker : M (v₁ - v₂) = 0 := by rw [map_sub, hMv, sub_self]
  have h12 := P.cj_mapG_fst_two pBar hM (v₁ - v₂); rw [hker] at h12
  have hv₁₂ : v₁ - v₂ = embYS4L d l m (v₁ - v₂).ofLp.2.ofLp.2 :=
    lpInj h12.1.symm (lpInj h12.2.symm rfl)
  obtain ⟨W, hW, hres⟩ := hclarke_mem M hM
  have hys1 : A_img W (v₁ - v₂).ofLp.2.ofLp.2 = 0 := by
    calc A_img W (v₁ - v₂).ofLp.2.ofLp.2 = resYS M (v₁ - v₂).ofLp.2.ofLp.2 :=
          DFunLike.congr_fun hres (v₁ - v₂).ofLp.2.ofLp.2
      _ = (M (v₁ - v₂)).ofLp.2.ofLp.2 := by rw [hres_apply, ← hv₁₂]
      _ = 0 := by rw [hker]; rfl
  have hys0 : (P.scaleOne xBar yBar) (P.kktOperatorA xBar yBar uBar W (v₁ - v₂).ofLp.2.ofLp.2) =
      (P.scaleOne xBar yBar) 0 := by
    simpa only [A_img, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      map_zero] using hys1
  have hys2 : P.kktOperatorA xBar yBar uBar W (v₁ - v₂).ofLp.2.ofLp.2 =
      P.kktOperatorA xBar yBar uBar W 0 := by
    rw [map_zero]
    exact (P.scaleOne xBar yBar).injective hys0
  have hys_zero := (P.bijective_kktOperatorA hsmooth hkkt hsr hW).1 hys2
  exact sub_eq_zero.mp (by rw [hv₁₂, hys_zero, map_zero])

/-- Theorem 3.1 (with erratum correction): local existence, uniqueness, uniform joint Lipschitz
continuity in $(x, \sqrt{r})$ independent of $\rho > 0$, $C^1$ smoothness in $x$ for $r, \rho > 0$,
and implicit sensitivity derivative formulas for $(y_r^\rho(x), s_r^\rho(x))$. -/
theorem exists_smoothing_solution_mapping (P : BilevelProblem d l m p q)
    {xBar : EuclideanSpace ℝ (Fin d)} {yBar : EuclideanSpace ℝ (Fin l)}
    {uBar : EuclideanSpace ℝ (Fin m)} {ρBar : ℝ}
    (hsmooth : P.HasStandingSmoothness) (hkkt : P.IsLowerKKT xBar yBar uBar)
    (hsr : P.HasLowerStrongRegularity xBar yBar uBar) (hρBar : 0 < ρBar) :
    ∃ δ > (0 : ℝ), ∃ ε > (0 : ℝ), ∃ K : ℝ≥0,
      ∃ (ySol : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l))
        (sSol : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)),
        (∀ ρ : ℝ, 0 < ρ →
          WithLp.toLp 2 ((0 : ℝ), ρ) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), ρBar)) δ →
          ySol 0 ρ xBar = yBar ∧ sSol 0 ρ xBar = uBar) ∧
        (∀ r ρ : ℝ, 0 ≤ r → 0 < ρ →
          WithLp.toLp 2 (r, ρ) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), ρBar)) δ →
          ∀ x ∈ Metric.ball xBar δ,
            WithLp.toLp 2 (ySol r ρ x, sSol r ρ x) ∈ Metric.ball (WithLp.toLp 2 (yBar, uBar)) ε ∧
            P.sbalMapC r ρ x (ySol r ρ x) (sSol r ρ x) = 0 ∧
            ∀ (y' : EuclideanSpace ℝ (Fin l)) (s' : EuclideanSpace ℝ (Fin m)),
              WithLp.toLp 2 (y', s') ∈ Metric.ball (WithLp.toLp 2 (yBar, uBar)) ε →
              P.sbalMapC r ρ x y' s' = 0 → y' = ySol r ρ x ∧ s' = sSol r ρ x) ∧
        (∀ r₁ r₂ ρ₁ ρ₂ : ℝ, 0 ≤ r₁ → 0 ≤ r₂ → 0 < ρ₁ → 0 < ρ₂ →
          WithLp.toLp 2 (r₁, ρ₁) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), ρBar)) δ →
          WithLp.toLp 2 (r₂, ρ₂) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), ρBar)) δ →
          ∀ x₁ x₂ : EuclideanSpace ℝ (Fin d),
            x₁ ∈ Metric.ball xBar δ → x₂ ∈ Metric.ball xBar δ →
            ‖WithLp.toLp 2 (ySol r₁ ρ₁ x₁, sSol r₁ ρ₁ x₁) -
                WithLp.toLp 2 (ySol r₂ ρ₂ x₂, sSol r₂ ρ₂ x₂)‖ ≤
              (K : ℝ) * (‖x₁ - x₂‖ + |Real.sqrt r₁ - Real.sqrt r₂|)) ∧
        (∀ r ρ : ℝ, 0 < r → 0 < ρ →
          WithLp.toLp 2 (r, ρ) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), ρBar)) δ →
          ContDiffOn ℝ 1 (fun x ↦ WithLp.toLp 2 (ySol r ρ x, sSol r ρ x)) (Metric.ball xBar δ) ∧
          ∀ x ∈ Metric.ball xBar δ,
            ∃ (eC eB : WithLp 2 (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) ≃L[ℝ]
                WithLp 2 (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))),
              eC.toContinuousLinearMap =
                fderiv ℝ (fun ys : WithLp 2 (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) ↦
                    P.sbalMapC r ρ x ys.ofLp.1 ys.ofLp.2)
                  (WithLp.toLp 2 (ySol r ρ x, sSol r ρ x)) ∧
              eB.toContinuousLinearMap = P.sbalOperatorB r ρ x (ySol r ρ x) (sSol r ρ x) ∧
              HasFDerivAt (fun x' ↦ WithLp.toLp 2 (ySol r ρ x', sSol r ρ x'))
                (-eC.symm.toContinuousLinearMap.comp
                  (fderiv ℝ (fun x' : EuclideanSpace ℝ (Fin d) ↦
                    P.sbalMapC r ρ x' (ySol r ρ x) (sSol r ρ x)) x)) x ∧
              fderiv ℝ (fun x' ↦ WithLp.toLp 2 (ySol r ρ x', sSol r ρ x')) x =
                -eB.symm.toContinuousLinearMap.comp
                  (P.sbalOperatorRhs r ρ x (ySol r ρ x) (sSol r ρ x))) := by
  let pBar := embYS4 d l m 0 xBar (WithLp.toLp 2 (yBar, uBar))
  have hpBar : P.mapG pBar = WithLp.toLp 2 (0, WithLp.toLp 2 (xBar, (0 : YS l m))) := by
    refine lpInj rfl (lpInj rfl ?_)
    change P.sbalMapC ((0 : ℝ) ^ 2) 1 xBar yBar uBar = 0
    rw [zero_pow two_ne_zero]
    exact (P.sbalMapC_eq_zero_iff le_rfl zero_lt_one xBar yBar uBar).mpr <| by
      rcases P.isLowerKKT_iff_gradient.mp hkkt with ⟨hg, hu, hcompl, hstat⟩
      exact ⟨hstat, fun i ↦ ⟨hg i, hu i, by simpa [mul_comm] using hcompl i⟩⟩
  obtain ⟨r₁, hr₁, r₁', hr₁', H, _, _, hH_spec, hH_left, L_H, hH_lip⟩ :=
    (P.locLip_mapG hsmooth pBar).clarke_inverse_function rfl (P.cj_mapG_maxRank hsmooth hkkt hsr)
  obtain ⟨δ_a, hδ_a, ε_a, hε_a, K_a, hapriori⟩ :=
    P.apriori_smoothing_root_lipschitz hsmooth hkkt hsr
  obtain ⟨δ₁, hδ₁, hbij₁⟩ := P.exists_ball_bijective_fderiv_sbalMapC_ys hsmooth hkkt hsr hρBar
  let ε : ℝ := min ε_a (min (δ₁ / 2) r₁)
  have hε : 0 < ε := lt_min hε_a (lt_min (half_pos hδ₁) hr₁)
  let M_r : ℝ := (ε / ((L_H : ℝ) + 1)) ^ 2
  let δ : ℝ := min (min δ_a (min (δ₁ / 2) ρBar)) (min (min 1 (r₁' ^ 2 / 2))
    (min (δ_a ^ 2 / 2) (M_r / 2)))
  have hδ : 0 < δ := lt_min (lt_min hδ_a (lt_min (half_pos hδ₁) hρBar))
    (lt_min (lt_min zero_lt_one (half_pos (sq_pos_of_pos hr₁')))
      (lt_min (half_pos (sq_pos_of_pos hδ_a)) (half_pos (sq_pos_of_pos
        (div_pos hε (by positivity))))))
  have hδ_le_sq : δ ≤ δ_a ^ 2 / 2 :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  let qPt (r : ℝ) (x : Euc d) : Tot4 d l m :=
    WithLp.toLp 2 (Real.sqrt r, WithLp.toLp 2 (x, (0 : YS l m)))
  let ySol : ℝ → ℝ → Euc d → Euc l := fun r _ x ↦ (H (qPt r x)).ofLp.2.ofLp.2.ofLp.1
  let sSol : ℝ → ℝ → Euc d → Euc m := fun r _ x ↦ (H (qPt r x)).ofLp.2.ofLp.2.ofLp.2
  have hq_norm {r : ℝ} {x : Euc d} (hr : 0 ≤ r) (hrδ : r < δ) (hx : x ∈ Metric.ball xBar δ) :
      dist (qPt r x) (P.mapG pBar) < min r₁' (ε / ((L_H : ℝ) + 1)) := by
    rw [hpBar, dist_eq_norm, show qPt r x - WithLp.toLp 2 (0, WithLp.toLp 2 (xBar, (0 : YS l m))) =
      WithLp.toLp 2 (Real.sqrt r - 0, WithLp.toLp 2 (x - xBar, (0 : YS l m))) from
        WithLp.ofLp_injective 2 (Prod.ext rfl
          (WithLp.ofLp_injective 2 (Prod.ext rfl (sub_self (0 : YS l m))))),
      ← Real.sqrt_sq (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    change Real.sqrt (‖Real.sqrt r - 0‖ ^ 2 + (‖x - xBar‖ ^ 2 + ‖(0 : YS l m)‖ ^ 2)) < _
    simp only [sub_zero, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hr, norm_zero,
      zero_pow two_ne_zero, add_zero]
    have hxδ : ‖x - xBar‖ < δ := by simpa [dist_eq_norm] using Metric.mem_ball.1 hx
    have hδ_le1 : δ ≤ 1 := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
    have hsum : r + ‖x - xBar‖ ^ 2 < 2 * δ := by nlinarith [norm_nonneg (x - xBar)]
    refine lt_min ?_ ?_
    · rw [← Real.sqrt_sq hr₁'.le]; refine Real.sqrt_lt_sqrt (by positivity) ?_
      have h1 : δ ≤ r₁' ^ 2 / 2 :=
        ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
      linarith
    · rw [← Real.sqrt_sq (div_nonneg hε.le (by positivity))]
      refine Real.sqrt_lt_sqrt (by positivity) ?_
      have h1 : δ ≤ M_r / 2 :=
        ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
      linarith
  have hH_bar : H (qPt 0 xBar) = pBar := by
    rw [show qPt 0 xBar = P.mapG pBar by simp [qPt, hpBar]]
    exact hH_left pBar (Metric.mem_ball_self hr₁) (Metric.mem_ball_self hr₁')
  have hr_lt_δ {r ρ : ℝ}
      (hball : WithLp.toLp 2 (r, ρ) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), ρBar)) δ) :
      r < δ := by
    have hd := Metric.mem_ball.1 hball; rw [dist_eq_norm] at hd
    have h1 : r - 0 ≤ |r - 0| := le_abs_self _
    have h2 : |r - 0| ≤ ‖WithLp.toLp 2 (r, ρ) - WithLp.toLp 2 ((0 : ℝ), ρBar)‖ := by
      rw [← Real.norm_eq_abs, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        WithLp.prod_norm_sq_eq_of_L2]
      exact le_add_of_nonneg_right (sq_nonneg _)
    linarith
  have hsol_prop {r ρ : ℝ} (hr : 0 ≤ r) (hρ : 0 < ρ)
      (hrρ : WithLp.toLp 2 (r, ρ) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), ρBar)) δ)
      {x : Euc d} (hx : x ∈ Metric.ball xBar δ) :
      WithLp.toLp 2 (ySol r ρ x, sSol r ρ x) ∈ Metric.ball (WithLp.toLp 2 (yBar, uBar)) ε ∧
        P.sbalMapC r ρ x (ySol r ρ x) (sSol r ρ x) = 0 := by
    have hqn := hq_norm hr (hr_lt_δ hrρ) hx
    have hq_b : qPt r x ∈ Metric.ball (P.mapG pBar) r₁' := hqn.trans_le (min_le_left _ _)
    obtain ⟨hHp_r₁, hGH⟩ := hH_spec (qPt r x) hq_b
    have hmapG0 : P.mapG (H (qPt r x)) = qPt r x := hGH
    have hfst : (H (qPt r x)).ofLp.1 = Real.sqrt r := by
      simpa [mapG, qPt] using congr_arg (fun w : Tot4 d l m ↦ w.ofLp.1) hmapG0
    have hsnd1 : (H (qPt r x)).ofLp.2.ofLp.1 = x := by
      simpa [mapG, qPt] using congr_arg (fun w : Tot4 d l m ↦ w.ofLp.2.ofLp.1) hmapG0
    have hC1 : P.sbalMapC r 1 x (ySol r ρ x) (sSol r ρ x) = 0 := by
      have h0 := congr_arg (fun w : Tot4 d l m ↦ w.ofLp.2.ofLp.2) hmapG0
      simp only [mapG, qPt, WithLp.ofLp_toLp, hfst, Real.sq_sqrt hr, hsnd1] at h0
      exact h0
    have hCρ : P.sbalMapC r ρ x (ySol r ρ x) (sSol r ρ x) = 0 :=
      (P.sbalMapC_eq_zero_iff hr hρ x _ _).mpr
        ((P.sbalMapC_eq_zero_iff hr zero_lt_one x _ _).mp hC1)
    have hys_dist :
        dist (WithLp.toLp 2 (ySol r ρ x, sSol r ρ x)) (WithLp.toLp 2 (yBar, uBar)) < ε := by
      have hH_bar' : H (P.mapG pBar) = pBar := by
        rwa [show P.mapG pBar = qPt 0 xBar by simp [qPt, hpBar]]
      have hL : dist (H (qPt r x)) pBar ≤ (L_H : ℝ) * dist (qPt r x) (P.mapG pBar) := by
        simpa only [hH_bar'] using
          hH_lip.dist_le_mul (qPt r x) hq_b (P.mapG pBar) (Metric.mem_ball_self hr₁')
      have hsub : dist (WithLp.toLp 2 (ySol r ρ x, sSol r ρ x)) (WithLp.toLp 2 (yBar, uBar)) ≤
          dist (H (qPt r x)) pBar := by
        rw [dist_eq_norm, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
        have h1 : ‖H (qPt r x) - pBar‖ ^ 2 = ‖(H (qPt r x) - pBar).ofLp.1‖ ^ 2 +
            ‖(H (qPt r x) - pBar).ofLp.2‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 _
        have h2 : ‖(H (qPt r x) - pBar).ofLp.2‖ ^ 2 =
            ‖(H (qPt r x) - pBar).ofLp.2.ofLp.1‖ ^ 2 +
              ‖WithLp.toLp 2 (ySol r ρ x, sSol r ρ x) - WithLp.toLp 2 (yBar, uBar)‖ ^ 2 :=
          WithLp.prod_norm_sq_eq_of_L2 _
        have hnn1 : 0 ≤ ‖(H (qPt r x) - pBar).ofLp.1‖ ^ 2 := sq_nonneg _
        have hnn2 : 0 ≤ ‖(H (qPt r x) - pBar).ofLp.2.ofLp.1‖ ^ 2 := sq_nonneg _
        linarith [h1, h2, hnn1, hnn2]
      calc dist (WithLp.toLp 2 (ySol r ρ x, sSol r ρ x)) (WithLp.toLp 2 (yBar, uBar))
          ≤ (L_H : ℝ) * dist (qPt r x) (P.mapG pBar) := hsub.trans hL
        _ ≤ ((L_H : ℝ) + 1) * dist (qPt r x) (P.mapG pBar) :=
            mul_le_mul_of_nonneg_right (by linarith [L_H.coe_nonneg]) dist_nonneg
        _ < ((L_H : ℝ) + 1) * (ε / ((L_H : ℝ) + 1)) :=
            mul_lt_mul_of_pos_left (hqn.trans_le (min_le_right _ _)) (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)
    exact ⟨Metric.mem_ball.2 hys_dist, hCρ⟩
  refine ⟨δ, hδ, ε, hε, K_a, ySol, sSol, fun ρ _ _ ↦ ?_, fun r ρ hr hρ hrρ x hx ↦ ?_,
    fun r₁ r₂ ρ₁ ρ₂ hr₁ hr₂ hρ₁ hρ₂ hrρ₁ hrρ₂ x₁ x₂ hx₁ hx₂ ↦ ?_,
    fun r ρ hr hρ hrρ ↦ ?_⟩
  · have h1 : ySol 0 ρ xBar = yBar := congr_arg (fun w : Tot4 d l m ↦ w.ofLp.2.ofLp.2.ofLp.1) hH_bar
    have h2 : sSol 0 ρ xBar = uBar := congr_arg (fun w : Tot4 d l m ↦ w.ofLp.2.ofLp.2.ofLp.2) hH_bar
    exact ⟨h1, h2⟩
  · obtain ⟨hball, hC0⟩ := hsol_prop hr hρ hrρ hx
    refine ⟨hball, hC0, fun y' s' hy' hC' ↦ ?_⟩
    have hσ_lt : Real.sqrt r < δ_a := by
      rw [← Real.sqrt_sq hδ_a.le]; refine Real.sqrt_lt_sqrt hr ?_
      exact lt_trans (hr_lt_δ hrρ) (by linarith [hδ_le_sq, sq_pos_of_pos hδ_a])
    have hx_a : x ∈ Metric.ball xBar δ_a :=
      Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hx
    have hle := hapriori hx_a hx_a (Real.sqrt_nonneg r) hσ_lt (Real.sqrt_nonneg r) hσ_lt hρ hρ
      (Metric.ball_subset_ball (min_le_left _ _) hy')
      (Metric.ball_subset_ball (min_le_left _ _) hball) (by simpa [Real.sq_sqrt hr] using hC')
      (by simpa [Real.sq_sqrt hr] using hC0)
    simp only [sub_self, norm_zero, abs_zero, add_zero, mul_zero] at hle
    have heq := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))
    exact ⟨congr_arg (fun w : YS l m ↦ w.ofLp.1) heq,
      congr_arg (fun w : YS l m ↦ w.ofLp.2) heq⟩
  · have hσ₁_lt : Real.sqrt r₁ < δ_a := by
      rw [← Real.sqrt_sq hδ_a.le]; refine Real.sqrt_lt_sqrt hr₁ ?_
      exact lt_trans (hr_lt_δ hrρ₁) (by linarith [hδ_le_sq, sq_pos_of_pos hδ_a])
    have hσ₂_lt : Real.sqrt r₂ < δ_a := by
      rw [← Real.sqrt_sq hδ_a.le]; refine Real.sqrt_lt_sqrt hr₂ ?_
      exact lt_trans (hr_lt_δ hrρ₂) (by linarith [hδ_le_sq, sq_pos_of_pos hδ_a])
    exact hapriori
      (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hx₁)
      (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hx₂)
      (Real.sqrt_nonneg r₁) hσ₁_lt (Real.sqrt_nonneg r₂) hσ₂_lt hρ₁ hρ₂
      (Metric.ball_subset_ball (min_le_left _ _) (hsol_prop hr₁ hρ₁ hrρ₁ hx₁).1)
      (Metric.ball_subset_ball (min_le_left _ _) (hsol_prop hr₂ hρ₂ hrρ₂ hx₂).1)
      (by simpa [Real.sq_sqrt hr₁] using (hsol_prop hr₁ hρ₁ hrρ₁ hx₁).2)
      (by simpa [Real.sq_sqrt hr₂] using (hsol_prop hr₂ hρ₂ hrρ₂ hx₂).2)
  · have hpt (x : Euc d) (hx : x ∈ Metric.ball xBar δ) : ContDiffAt ℝ 1
        (fun x' ↦ WithLp.toLp 2 (ySol r ρ x', sSol r ρ x')) x ∧
        ∃ (eC eB : YS l m ≃L[ℝ] YS l m),
          eC.toContinuousLinearMap = fderiv ℝ (fun ys : YS l m ↦
            P.sbalMapC r ρ x ys.ofLp.1 ys.ofLp.2) (WithLp.toLp 2 (ySol r ρ x, sSol r ρ x)) ∧
          eB.toContinuousLinearMap = P.sbalOperatorB r ρ x (ySol r ρ x) (sSol r ρ x) ∧
          HasFDerivAt (fun x' ↦ WithLp.toLp 2 (ySol r ρ x', sSol r ρ x'))
            (-eC.symm.toContinuousLinearMap.comp
              (fderiv ℝ (fun x' : Euc d ↦ P.sbalMapC r ρ x' (ySol r ρ x) (sSol r ρ x)) x)) x ∧
          fderiv ℝ (fun x' ↦ WithLp.toLp 2 (ySol r ρ x', sSol r ρ x')) x =
            -eB.symm.toContinuousLinearMap.comp
              (P.sbalOperatorRhs r ρ x (ySol r ρ x) (sSol r ρ x)) := by
      let ys₀ : YS l m := WithLp.toLp 2 (ySol r ρ x, sSol r ρ x)
      let F : Euc d × YS l m → YS l m := fun p ↦ P.sbalMapC r ρ p.1 p.2.ofLp.1 p.2.ofLp.2
      have hcd : ContDiffAt ℝ 1 F (x, ys₀) := P.contDiffAt_sbalMapC hr hρ hsmooth x ys₀
      obtain ⟨hball_ys, hC_zero⟩ := hsol_prop hr.le hρ hrρ hx
      have hxys_δ₁ : WithLp.toLp 2 (x, ys₀) ∈
          Metric.ball (WithLp.toLp 2 (xBar, WithLp.toLp 2 (yBar, uBar))) δ₁ := by
        rw [Metric.mem_ball, dist_eq_norm,
          show WithLp.toLp 2 (x, ys₀) - WithLp.toLp 2 (xBar, WithLp.toLp 2 (yBar, uBar)) =
            WithLp.toLp 2 (x - xBar, ys₀ - WithLp.toLp 2 (yBar, uBar)) from lpInj rfl rfl]
        have hx_le : ‖x - xBar‖ < δ₁ / 2 := (Metric.mem_ball.1 hx).trans_le
          (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
        have hys_le : ‖ys₀ - WithLp.toLp 2 (yBar, uBar)‖ < δ₁ / 2 := by
          simpa [dist_eq_norm, ys₀] using (Metric.mem_ball.1 hball_ys).trans_le
            ((min_le_right _ _).trans (min_le_left _ _))
        exact (lpNormLe _ _).trans_lt (by linarith)
      have hrρ_δ₁ : WithLp.toLp 2 (r, ρ) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), ρBar)) δ₁ :=
        Metric.ball_subset_ball (by
          have hle : δ ≤ δ₁ / 2 :=
            ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
          linarith [hδ₁]) hrρ
      obtain ⟨hbijC, hbijB⟩ := hbij₁ r ρ hr hρ hrρ_δ₁ (WithLp.toLp 2 (x, ys₀)) hxys_δ₁
      have hys_deriv : fderiv ℝ F (x, ys₀) ∘L ContinuousLinearMap.inr ℝ (Euc d) (YS l m) =
          fderiv ℝ (fun ys : YS l m ↦ P.sbalMapC r ρ x ys.ofLp.1 ys.ofLp.2) ys₀ := by
        have h := (((hcd.differentiableAt one_ne_zero).hasFDerivAt.comp ys₀
          ((hasFDerivAt_const x ys₀).prodMk (hasFDerivAt_id ys₀))).fderiv)
        rw [show (0 : YS l m →L[ℝ] Euc d).prod (.id ℝ (YS l m)) =
          ContinuousLinearMap.inr ℝ (Euc d) (YS l m) from rfl] at h
        exact h.symm
      have hx_deriv : fderiv ℝ F (x, ys₀) ∘L ContinuousLinearMap.inl ℝ (Euc d) (YS l m) =
          fderiv ℝ (fun x' : Euc d ↦ P.sbalMapC r ρ x' ys₀.ofLp.1 ys₀.ofLp.2) x := by
        have h := (((hcd.differentiableAt one_ne_zero).hasFDerivAt.comp x
          ((hasFDerivAt_id x : HasFDerivAt _ (ContinuousLinearMap.id ℝ (Euc d)) x).prodMk
            (hasFDerivAt_const ys₀ x))).fderiv)
        rw [show (ContinuousLinearMap.id ℝ (Euc d)).prod (0 : Euc d →L[ℝ] YS l m) =
          ContinuousLinearMap.inl ℝ (Euc d) (YS l m) from rfl] at h
        exact h.symm
      let eC : YS l m ≃L[ℝ] YS l m :=
        (LinearEquiv.ofBijective (fderiv ℝ (fun ys : YS l m ↦
          P.sbalMapC r ρ x ys.ofLp.1 ys.ofLp.2) ys₀).toLinearMap hbijC).toContinuousLinearEquiv
      let eB : YS l m ≃L[ℝ] YS l m :=
        (LinearEquiv.ofBijective (P.sbalOperatorB r ρ x (ySol r ρ x) (sSol r ρ x)).toLinearMap
          hbijB).toContinuousLinearEquiv
      have hinv : (fderiv ℝ F (x, ys₀) ∘L
          ContinuousLinearMap.inr ℝ (Euc d) (YS l m)).IsInvertible := ⟨eC, hys_deriv.symm⟩
      have hinv_eq : (fderiv ℝ F (x, ys₀) ∘L ContinuousLinearMap.inr ℝ (Euc d) (YS l m)).inverse =
          eC.symm.toContinuousLinearMap := by
        rw [hys_deriv]
        have heq : (fderiv ℝ (fun ys : YS l m ↦ P.sbalMapC r ρ x ys.ofLp.1 ys.ofLp.2) ys₀) =
            eC.toContinuousLinearMap := rfl
        rw [heq]; exact ContinuousLinearMap.inverse_equiv eC
      let ψ := hcd.implicitFunction one_ne_zero hinv
      have hcont_sol : ContinuousAt (fun x' ↦ WithLp.toLp 2 (ySol r ρ x', sSol r ρ x')) x :=
        (LipschitzOnWith.of_dist_le_mul (K := K_a) fun x₁ hx₁ x₂ hx₂ ↦ by
          have hle := hapriori
            (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hx₁)
            (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hx₂)
            (Real.sqrt_nonneg r) (by
              rw [← Real.sqrt_sq hδ_a.le]; refine Real.sqrt_lt_sqrt hr.le ?_
              exact lt_trans (hr_lt_δ hrρ) (by linarith [hδ_le_sq, sq_pos_of_pos hδ_a]))
            (Real.sqrt_nonneg r) (by
              rw [← Real.sqrt_sq hδ_a.le]; refine Real.sqrt_lt_sqrt hr.le ?_
              exact lt_trans (hr_lt_δ hrρ) (by linarith [hδ_le_sq, sq_pos_of_pos hδ_a]))
            hρ hρ
            (Metric.ball_subset_ball (min_le_left _ _) (hsol_prop hr.le hρ hrρ hx₁).1)
            (Metric.ball_subset_ball (min_le_left _ _) (hsol_prop hr.le hρ hrρ hx₂).1)
            (by simpa [Real.sq_sqrt hr.le] using (hsol_prop hr.le hρ hrρ hx₁).2)
            (by simpa [Real.sq_sqrt hr.le] using (hsol_prop hr.le hρ hrρ hx₂).2)
          simpa [dist_eq_norm] using hle).continuousOn.continuousAt
          (Metric.isOpen_ball.mem_nhds hx)
      have hev_eq : (fun x' ↦ WithLp.toLp 2 (ySol r ρ x', sSol r ρ x')) =ᶠ[𝓝 x] ψ := by
        have hpair : Tendsto (fun x' ↦ (x', WithLp.toLp 2 (ySol r ρ x', sSol r ρ x'))) (𝓝 x)
            (𝓝 (x, ys₀)) := tendsto_id.prodMk_nhds hcont_sol.tendsto
        filter_upwards [Metric.isOpen_ball.mem_nhds hx,
          hpair.eventually (hcd.eventually_apply_eq_iff_implicitFunction one_ne_zero hinv)] with
            x' hx' hiff
        change F (x', WithLp.toLp 2 (ySol r ρ x', sSol r ρ x')) = F (x, ys₀) ↔ _ at hiff
        rw [show F (x', WithLp.toLp 2 (ySol r ρ x', sSol r ρ x')) = 0 from
          (hsol_prop hr.le hρ hrρ hx').2, show F (x, ys₀) = 0 from hC_zero] at hiff
        exact (hiff.mp rfl).symm
      have hstrict := ((hcd.hasStrictFDerivAt_implicitFunction one_ne_zero
        hinv).hasFDerivAt).congr_of_eventuallyEq hev_eq
      rw [hinv_eq, hx_deriv] at hstrict
      have hcd_ψ : ContDiffAt ℝ 1 (fun x' ↦ WithLp.toLp 2 (ySol r ρ x', sSol r ρ x')) x :=
        (hcd.contDiffAt_implicitFunction one_ne_zero hinv).congr_of_eventuallyEq hev_eq
      refine ⟨hcd_ψ, eC, eB, rfl, rfl, hstrict, ?_⟩
      rw [hstrict.fderiv]
      have heq := P.inv_fderiv_sbalMapC_comp_x_eq_sbalOperator hsmooth hr hρ (eC := eC) (eB := eB)
        rfl rfl
      dsimp only [ys₀, WithLp.ofLp_toLp]
      exact congrArg Neg.neg heq
    exact ⟨fun x hx ↦ (hpt x hx).1.contDiffWithinAt, fun x hx ↦ (hpt x hx).2⟩

end BilevelProblem

/-- Genuine smooth strictly convex counterexample to Lipschitz continuity in $r$ at $r = 0^+$:
for $f(x, y) = \frac{1}{2} y^2$ and $g(x, y) = y$, the unique root around $(0, 0, 0)$ is
$(y_r^\rho(0), s_r^\rho(0)) = (-\sqrt{r}, \sqrt{r})$, violating any Lipschitz bound in $r$ near
$r = 0^+$. -/
theorem exists_counterexample_thm_3_1_not_lipschitz_in_r :
    ∃ (P : BilevelProblem 1 1 1 1 1),
      P.HasStandingSmoothness ∧
      P.IsLowerKKT 0 0 0 ∧
      P.HasLowerStrongRegularity 0 0 0 ∧
      (∀ r : ℝ, 0 ≤ r →
        P.sbalMapC r 1 0 (WithLp.toLp 2 fun _ ↦ -Real.sqrt r)
          (WithLp.toLp 2 fun _ ↦ Real.sqrt r) = 0) ∧
      ∀ K : ℝ, ∃ r : ℝ, 0 < r ∧ r < 1 ∧
        K * r < ‖WithLp.toLp 2
            (WithLp.toLp 2 fun _ : Fin 1 ↦ -Real.sqrt r,
              WithLp.toLp 2 fun _ : Fin 1 ↦ Real.sqrt r) -
          WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 1)), (0 : EuclideanSpace ℝ (Fin 1)))‖ := by
  let P : BilevelProblem 1 1 1 1 1 :=
    { upperObj := fun _ _ ↦ 0, upperIneq := fun _ _ ↦ 0, upperEq := fun _ _ ↦ 0
      lowerObj := fun _ y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2, lowerIneq := fun _ y ↦ y }
  have hns (z : Euc 1) : ‖z‖ ^ 2 = (ep 0 z) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]; rfl
  have hgrad_f (x y : Euc 1) : ∇ (P.lowerObj x) y = y := by
    have hf : HasFDerivAt (P.lowerObj x) (InnerProductSpace.toDual ℝ (Euc 1) y) y :=
      ((((hasDerivAt_pow 2 (y 0)).const_mul (1 / 2 : ℝ)).comp_hasFDerivAt y
        (ep 0).hasFDerivAt).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
          change (1 / 2 : ℝ) * ‖z‖ ^ 2 = (1 / 2 : ℝ) * (ep 0 z) ^ 2; rw [hns]))
        |>.congr_fderiv (by
          ext v
          simp only [smul_apply, EuclideanSpace.coe_proj, smul_eq_mul,
            InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_one,
            RCLike.inner_apply, conj_trivial, Nat.cast_ofNat]
          ring)
    rw [gradient, hf.fderiv, LinearIsometryEquiv.symm_apply_apply]
  have hgrad_g (x y : Euc 1) (i : Fin 1) :
      ∇ (fun y' ↦ P.lowerIneq x y' i) y = EuclideanSpace.single i (1 : ℝ) :=
    ext_inner_right ℝ fun z ↦ by
      have h1 : HasFDerivAt (fun y' : Euc 1 ↦ y' i) (ep i) y := (ep i).hasFDerivAt
      rw [inner_gradient_left]; change (fderiv ℝ (fun y' : Euc 1 ↦ y' i) y) z = _
      rw [h1.fderiv, PiLp.inner_apply, Finset.sum_eq_single i
        (fun j _ hj ↦ by simp [hj]) (fun h ↦ False.elim (h (Finset.mem_univ _)))]
      simp
  have hsmooth : P.HasStandingSmoothness := by
    rw [P.hasStandingSmoothness_def]
    let sndP := WithLp.sndL 2 ℝ (Euc 1) (Euc 1)
    have hf_eq : (fun xy : WithLp 2 (Euc 1 × Euc 1) ↦ P.lowerObj xy.ofLp.1 xy.ofLp.2) =
        fun xy ↦ (1 / 2 : ℝ) * (ep 0 (sndP xy)) ^ 2 := funext fun xy ↦ by
      change (1 / 2 : ℝ) * ‖xy.ofLp.2‖ ^ 2 = _; rw [hns]; rfl
    exact ⟨contDiff_const, contDiff_const, contDiff_const,
      hf_eq ▸ (contDiff_const.mul ((((ep 0).comp sndP).contDiff (n := 2)).pow 2)), sndP.contDiff⟩
  have hkkt : P.IsLowerKKT 0 0 0 := (P.isLowerKKT_iff_gradient).mpr
    ⟨fun _ ↦ by simp [P], fun _ ↦ le_rfl, fun _ ↦ by simp [P], by simp [hgrad_f]⟩
  have hsr : P.HasLowerStrongRegularity 0 0 0 := by
    rw [P.hasLowerStrongRegularity_iff, P.lowerLevelNLP_hasLICQ_iff]
    refine ⟨fun lam _ hsum i ↦ ?_, fun dy _ hdy ↦ ?_⟩
    · fin_cases i
      have h0 := congr_arg (fun z : Euc 1 ↦ z 0) hsum
      simp only [Fin.sum_univ_one, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at h0
      rw [hgrad_g] at h0; simpa using h0
    · have hfd : fderiv ℝ (fun y' ↦ ∇ (P.lowerObj 0) y') 0 = .id ℝ (Euc 1) := by
        rw [show (fun y' : Euc 1 ↦ ∇ (P.lowerObj 0) y') = ⇑(ContinuousLinearMap.id ℝ (Euc 1)) from
          funext fun y' ↦ hgrad_f 0 y', ContinuousLinearMap.fderiv]
      rw [P.lowerLagrangianHessianYY_apply, hfd, ContinuousLinearMap.id_apply,
        Finset.sum_eq_zero (fun _ _ ↦ by simp), add_zero, real_inner_self_eq_norm_sq]
      exact sq_pos_of_pos (norm_pos_iff.mpr hdy)
  refine ⟨P, hsmooth, hkkt, hsr, fun r hr ↦ ?_, fun K ↦ ?_⟩
  · rw [P.sbalMapC_eq_zero_iff hr zero_lt_one]
    refine ⟨?_, fun i ↦ ?_⟩
    · rw [hgrad_f, Fin.sum_univ_one, hgrad_g]
      ext j; fin_cases j; simp
    · fin_cases i; refine ⟨by simp [P, Real.sqrt_nonneg], Real.sqrt_nonneg r, ?_⟩
      change Real.sqrt r * (-Real.sqrt r) = -r
      rw [mul_neg, Real.mul_self_sqrt hr]
  · let r₀ : ℝ := min (1 / 2) (1 / (max K 0 + 1) ^ 2)
    have hr₀_pos : 0 < r₀ := lt_min (by norm_num) (by positivity)
    have hr₀_lt : r₀ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    refine ⟨r₀, hr₀_pos, hr₀_lt, ?_⟩
    have hnorm : ‖WithLp.toLp 2
        (WithLp.toLp 2 fun _ : Fin 1 ↦ -Real.sqrt r₀,
          WithLp.toLp 2 fun _ : Fin 1 ↦ Real.sqrt r₀) -
        WithLp.toLp 2 ((0 : Euc 1), (0 : Euc 1))‖ = Real.sqrt (2 * r₀) := by
      rw [show WithLp.toLp 2 ((0 : Euc 1), (0 : Euc 1)) = 0 from lpInj rfl rfl, sub_zero,
        ← Real.sqrt_sq (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      change Real.sqrt (‖-Real.sqrt r₀‖ ^ 2 + ‖Real.sqrt r₀‖ ^ 2) = Real.sqrt (2 * r₀)
      rw [norm_neg, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hr₀_pos.le]
      ring_nf
    rw [hnorm]
    have hK_le : K * r₀ ≤ max K 0 * r₀ := mul_le_mul_of_nonneg_right (le_max_left _ _) hr₀_pos.le
    have hmul : (max K 0) ^ 2 * r₀ ^ 2 < 2 * r₀ := by
      have h1 : (max K 0) ^ 2 * r₀ ≤ (max K 0) ^ 2 / (max K 0 + 1) ^ 2 := by
        rw [div_eq_mul_inv, ← one_div]
        exact mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg _)
      have h2 : (max K 0) ^ 2 / (max K 0 + 1) ^ 2 < 1 :=
        (div_lt_one (by positivity)).mpr (by nlinarith [le_max_right K 0])
      nlinarith [hr₀_pos]
    calc K * r₀ ≤ max K 0 * r₀ := hK_le
      _ = Real.sqrt ((max K 0 * r₀) ^ 2) :=
          (Real.sqrt_sq (mul_nonneg (le_max_right _ _) hr₀_pos.le)).symm
      _ < Real.sqrt (2 * r₀) := Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)

end Papers.arxiv_2408_09661
