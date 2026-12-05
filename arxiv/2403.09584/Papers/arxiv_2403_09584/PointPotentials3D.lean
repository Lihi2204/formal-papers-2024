module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristram de Piro, "Functions Analytic at
   Infinity and Normality", arXiv:2403.09584 (v1), https://arxiv.org/abs/2403.09584. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09584.Defs
public import Papers.arxiv_2403_09584.PotentialCalculus

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2403_09584.Examples2D

/-!
# Three-Dimensional Point-Charge Potentials (`\label{examples2}`, Part 1)

Formalization of the point-charge normality results in Lemma `examples2` (`\label{examples2}`) of
Tristram de Piro, *Functions Analytic at Infinity and Normality* (`arXiv:2403.09584v1`), proved
under standard Lean axioms:

* Homogeneous-scaling derivative bounds of arbitrary order `partialDeriv3 i j k` for shifted
  inverse-square-root kernels $p \mapsto (\|p - a\|^2 + d^2)^{-1/2}$ on $\mathbb{R}^3$,
* Normality of $p \mapsto (\|p - a\|^2 + d^2)^{-1/2}$ outside any closed bounded set $W$ on which
  $\|p - a\|^2 + d^2 > s^2 > 0$,
* Lemma `examples2`, part 1 (`pointPotential3D_isNormal3D`): `pointPotential3D a` is normal
  outside `Metric.closedBall a s` for every $a \in \mathbb{R}^3$ and $s > 0$, and
* Global ($W = \emptyset$) 3D normality and quasi-normality witnesses for
  $p \mapsto (\|p\|^2 + 1)^{-1/2}$.

## Main declarations

* `Papers.«arxiv-2403.09584».exists_partialDeriv3_inv_sqrt_bound`,
  `Papers.«arxiv-2403.09584».exists_partialDeriv3_pointPotential3D_bound`: uniform decay bounds for
  all iterated partial derivatives `partialDeriv3 i j k`.
* `Papers.«arxiv-2403.09584».isNormal3D_inv_sqrt_norm_sq_add`: general 3D normality of
  $(\|p - a\|^2 + d^2)^{-1/2}$.
* `Papers.«arxiv-2403.09584».pointPotential3D_isNormal3D`: Lemma `examples2`, part 1.
* `Papers.«arxiv-2403.09584».inv_sqrt_norm_sq_add_one_isNormal3D`,
  `Papers.«arxiv-2403.09584».inv_sqrt_norm_sq_add_one_isQuasiNormal3D`: global ($W = \emptyset$)
  witnesses for `IsNormal3D ∅` and `IsQuasiNormal3D ∅`.

## Source correspondence

* `\label{examples2}` (point charge): `isNormal3D_inv_sqrt_norm_sq_add`,
  `pointPotential3D_isNormal3D`, `inv_sqrt_norm_sq_add_one_isNormal3D`.

## Formalization notes

In the proof of `\label{examples2}` (`main.tex:757` and `main.tex:783`), the intermediate zero-set
calculations divide out $(z - c)$ for $m = 3$ (missing the root $z = c$) and omit a factor of
$1/2$ inside $\sqrt{(6 \pm \sqrt{30})/4}\,s$ for $m = 4$, but the compiled statement `IsNormal3D`
holds with uniform zero bound `val = 4`.
-/

open Filter Set Topology
open scoped ContDiff

public section

namespace Papers.arxiv_2403_09584

/-! ### 1. Shifted Norm Identities and Homogeneous Derivative Bounds via $\mathbb{R}^4$ -/

/-- Squared shifted Euclidean norm expansion in $\mathbb{R}^3$. -/
lemma norm_vec3_sub_sq (x y z : ℝ) (a : Euclid3) (d : ℝ) :
    ‖vec3 x y z - a‖ ^ 2 + d ^ 2 = (x - a 0) ^ 2 + (y - a 1) ^ 2 + (z - a 2) ^ 2 + d ^ 2 := by
  have hsub : vec3 x y z - a = vec3 (x - a 0) (y - a 1) (z - a 2) := by
    ext i; fin_cases i <;> simp
  rw [hsub, norm_vec3_sq]

/-- Smoothness of $p \mapsto (\|p - a\|^2 + d^2)^{-1/2}$ wherever $\|p - a\|^2 + d^2 > 0$. -/
lemma contDiffOn_inv_sqrt_norm3_sq_add {a : Euclid3} {d : ℝ} {U : Set Euclid3}
    (hU : ∀ p ∈ U, 0 < ‖p - a‖ ^ 2 + d ^ 2) :
    ContDiffOn ℝ ∞ (fun p : Euclid3 ↦ (‖p - a‖ ^ 2 + d ^ 2) ^ (-(1 / 2 : ℝ))) U := by
  have hg : ContDiffOn ℝ ∞ (fun p : Euclid3 ↦ ‖p - a‖ ^ 2 + d ^ 2) U :=
    (((contDiff_id.sub contDiff_const).norm_sq ℝ).add contDiff_const).contDiffOn
  refine fun p hp ↦ ContDiffAt.comp_contDiffWithinAt
    (g := fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) p
    ((Real.contDiffAt_rpow_const_of_ne (p := -(1 / 2 : ℝ)) (hU p hp).ne').of_le le_top)
    (hg p hp)

private abbrev Euclid4 : Type := EuclideanSpace ℝ (Fin 4)

private noncomputable def inj3LM : Euclid3 →ₗ[ℝ] Euclid4 where
  toFun p := WithLp.toLp 2 ![p 0, p 1, p 2, 0]
  map_add' p q := by ext i; fin_cases i <;> simp
  map_smul' c p := by ext i; fin_cases i <;> simp

private noncomputable def inj3 : Euclid3 →L[ℝ] Euclid4 := inj3LM.toContinuousLinearMap

private noncomputable def e43 : Euclid4 := WithLp.toLp 2 ![0, 0, 0, 1]

private lemma norm_inj3_add_sq (u : Euclid3) (d : ℝ) :
    ‖inj3 u + d • e43‖ ^ 2 = ‖u‖ ^ 2 + d ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, Fin.sum_univ_three,
    Fin.sum_univ_three]
  simp [inj3, inj3LM, e43, Real.norm_eq_abs, sq_abs, add_assoc]

private lemma norm_inj3_add_eq_sqrt (u : Euclid3) (d : ℝ) :
    ‖inj3 u + d • e43‖ = Real.sqrt (‖u‖ ^ 2 + d ^ 2) := by
  rw [← norm_inj3_add_sq, Real.sqrt_sq (norm_nonneg _)]

private lemma contDiffOn_invNorm4 :
    ContDiffOn ℝ ∞ (fun X : Euclid4 ↦ ‖X‖⁻¹) ({0} : Set Euclid4)ᶜ := by
  have hg : ContDiffOn ℝ ∞ (fun X : Euclid4 ↦ ‖X‖ ^ 2) ({0} : Set Euclid4)ᶜ :=
    (contDiff_id.norm_sq ℝ).contDiffOn
  refine ContDiffOn.congr (fun X hX ↦ ContDiffAt.comp_contDiffWithinAt
    (g := fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) X
    ((Real.contDiffAt_rpow_const_of_ne (p := -(1 / 2 : ℝ))
      (sq_pos_of_pos (norm_pos_iff.mpr (by simpa using hX))).ne').of_le le_top)
    (hg X hX)) fun X _ ↦ by
      dsimp only [Function.comp_apply]
      symm
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg X),
        show ((2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]

private lemma fderiv_homog_neg {G : Euclid4 → ℝ} {m : ℕ}
    (hG_sm : ContDiffOn ℝ ∞ G ({0} : Set Euclid4)ᶜ)
    (hG_hom : ∀ t : ℝ, 0 < t → ∀ X : Euclid4, X ≠ 0 → G (t • X) = (t ^ m)⁻¹ * G X)
    (v : Euclid4) :
    ContDiffOn ℝ ∞ (fun X ↦ fderiv ℝ G X v) ({0} : Set Euclid4)ᶜ ∧
    ∀ t : ℝ, 0 < t → ∀ X : Euclid4, X ≠ 0 →
      fderiv ℝ G (t • X) v = (t ^ (m + 1))⁻¹ * fderiv ℝ G X v := by
  have hu : IsOpen (({0} : Set Euclid4)ᶜ) := isClosed_singleton.isOpen_compl
  have hsm' : ContDiffOn ℝ ∞ (fun X ↦ fderiv ℝ G X v) ({0} : Set Euclid4)ᶜ :=
    (hG_sm.fderiv_of_isOpen hu (m := ∞) (by simp)).clm_apply contDiffOn_const
  refine ⟨hsm', fun t ht X hX ↦ ?_⟩
  have htX : t • X ≠ 0 := smul_ne_zero ht.ne' hX
  have hdX : DifferentiableAt ℝ G X :=
    (hG_sm.differentiableOn (by simp)).differentiableAt (hu.mem_nhds hX)
  have hdtX : DifferentiableAt ℝ G (t • X) :=
    (hG_sm.differentiableOn (by simp)).differentiableAt (hu.mem_nhds htX)
  have h1 : HasFDerivAt (fun Y : Euclid4 ↦ G (t • Y))
      ((fderiv ℝ G (t • X)).comp (t • ContinuousLinearMap.id ℝ Euclid4)) X :=
    hdtX.hasFDerivAt.comp X (t • ContinuousLinearMap.id ℝ Euclid4).hasFDerivAt
  have hev : (fun Y : Euclid4 ↦ G (t • Y)) =ᶠ[𝓝 X] fun Y ↦ (t ^ m)⁻¹ * G Y :=
    Filter.eventually_of_mem (hu.mem_nhds hX) fun Y hY ↦ hG_hom t ht Y hY
  have h2 : HasFDerivAt (fun Y : Euclid4 ↦ G (t • Y)) ((t ^ m)⁻¹ • fderiv ℝ G X) X :=
    (hdX.hasFDerivAt.const_mul (t ^ m)⁻¹).congr_of_eventuallyEq hev
  have heq := ContinuousLinearMap.ext_iff.mp (h1.unique h2) v
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul] at heq
  calc fderiv ℝ G (t • X) v = t⁻¹ * (t * fderiv ℝ G (t • X) v) := by
        rw [inv_mul_cancel_left₀ ht.ne']
    _ = t⁻¹ * ((t ^ m)⁻¹ * fderiv ℝ G X v) := by rw [heq]
    _ = (t ^ (m + 1))⁻¹ * fderiv ℝ G X v := by rw [pow_succ, mul_inv]; ring

private noncomputable def partialDeriv4 : ℕ → ℕ → ℕ → (Euclid4 → ℝ) → (Euclid4 → ℝ)
  | 0, 0, 0, G => G
  | i + 1, j, k, G => partialDeriv4 i j k (fun X ↦ fderiv ℝ G X (inj3 e30))
  | 0, j + 1, k, G => partialDeriv4 0 j k (fun X ↦ fderiv ℝ G X (inj3 e31))
  | 0, 0, k + 1, G => partialDeriv4 0 0 k (fun X ↦ fderiv ℝ G X (inj3 e32))

private lemma partialDeriv4_homog :
    ∀ (i j k m : ℕ) {G : Euclid4 → ℝ},
      ContDiffOn ℝ ∞ G ({0} : Set Euclid4)ᶜ →
      (∀ t : ℝ, 0 < t → ∀ X : Euclid4, X ≠ 0 → G (t • X) = (t ^ m)⁻¹ * G X) →
      ContDiffOn ℝ ∞ (partialDeriv4 i j k G) ({0} : Set Euclid4)ᶜ ∧
      (∀ t : ℝ, 0 < t → ∀ X : Euclid4, X ≠ 0 →
        partialDeriv4 i j k G (t • X) = (t ^ (m + (i + j + k)))⁻¹ * partialDeriv4 i j k G X)
  | 0, 0, 0, m, G, hsm, hhom => by
      simpa [partialDeriv4] using ⟨hsm, hhom⟩
  | i + 1, j, k, m, G, hsm, hhom => by
      obtain ⟨hsm1, hhom1⟩ := fderiv_homog_neg hsm hhom (inj3 e30)
      obtain ⟨hsm2, hhom2⟩ := partialDeriv4_homog i j k (m + 1) hsm1 hhom1
      refine ⟨by simpa [partialDeriv4] using hsm2, fun t ht X hX ↦ ?_⟩
      rw [partialDeriv4, hhom2 t ht X hX, show m + 1 + (i + j + k) = m + (i + 1 + j + k) by omega]
  | 0, j + 1, k, m, G, hsm, hhom => by
      obtain ⟨hsm1, hhom1⟩ := fderiv_homog_neg hsm hhom (inj3 e31)
      obtain ⟨hsm2, hhom2⟩ := partialDeriv4_homog 0 j k (m + 1) hsm1 hhom1
      refine ⟨by simpa [partialDeriv4] using hsm2, fun t ht X hX ↦ ?_⟩
      rw [partialDeriv4, hhom2 t ht X hX, show m + 1 + (0 + j + k) = m + (0 + (j + 1) + k) by omega]
  | 0, 0, k + 1, m, G, hsm, hhom => by
      obtain ⟨hsm1, hhom1⟩ := fderiv_homog_neg hsm hhom (inj3 e32)
      obtain ⟨hsm2, hhom2⟩ := partialDeriv4_homog 0 0 k (m + 1) hsm1 hhom1
      refine ⟨by simpa [partialDeriv4] using hsm2, fun t ht X hX ↦ ?_⟩
      rw [partialDeriv4, hhom2 t ht X hX,
        show m + 1 + (0 + 0 + k) = m + (0 + 0 + (k + 1)) by omega]
termination_by i j k => i + j + k

private lemma partialDeriv3_comp_inj3 (a : Euclid3) (d : ℝ) :
    ∀ (i j k : ℕ) {G : Euclid4 → ℝ},
      ContDiffOn ℝ ∞ G ({0} : Set Euclid4)ᶜ →
      ∀ p : Euclid3, inj3 (p - a) + d • e43 ≠ 0 →
        partialDeriv3 i j k (fun q ↦ G (inj3 (q - a) + d • e43)) p =
          partialDeriv4 i j k G (inj3 (p - a) + d • e43)
  | 0, 0, 0, G, _, p, _ => by simp [partialDeriv4]
  | i + 1, j, k, G, hsm, p, hp => by
      have hu4 : IsOpen (({0} : Set Euclid4)ᶜ) := isClosed_singleton.isOpen_compl
      have haff_cont : Continuous (fun q : Euclid3 ↦ inj3 (q - a) + d • e43) :=
        (inj3.continuous.comp (continuous_id.sub continuous_const)).add continuous_const
      have hu3 : IsOpen {q : Euclid3 | inj3 (q - a) + d • e43 ≠ 0} := hu4.preimage haff_cont
      have hstep : EqOn (fun q ↦ fderiv ℝ (fun r ↦ G (inj3 (r - a) + d • e43)) q e30)
          (fun q ↦ fderiv ℝ G (inj3 (q - a) + d • e43) (inj3 e30))
          {q : Euclid3 | inj3 (q - a) + d • e43 ≠ 0} := fun q hq ↦ by
        have hdG : DifferentiableAt ℝ G (inj3 (q - a) + d • e43) :=
          (hsm.differentiableOn (by simp)).differentiableAt (hu4.mem_nhds hq)
        have haff : HasFDerivAt (fun r : Euclid3 ↦ inj3 (r - a) + d • e43) inj3 q := by
          have h1 := (inj3.hasFDerivAt (x := q)).add_const (-inj3 a + d • e43)
          refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ ?_)
          dsimp only; rw [map_sub]; abel
        change (fderiv ℝ (G ∘ fun r ↦ inj3 (r - a) + d • e43) q) e30 = _
        rw [(hdG.hasFDerivAt.comp q haff).fderiv]; rfl
      have hsm1 : ContDiffOn ℝ ∞ (fun X ↦ fderiv ℝ G X (inj3 e30)) ({0} : Set Euclid4)ᶜ :=
        (hsm.fderiv_of_isOpen hu4 (m := ∞) (by simp)).clm_apply contDiffOn_const
      rw [partialDeriv3_succ_x_eq, partialDeriv3_congr_of_isOpen hu3 hstep i j k hp,
        partialDeriv3_comp_inj3 a d i j k hsm1 p hp, partialDeriv4]
  | 0, j + 1, k, G, hsm, p, hp => by
      have hu4 : IsOpen (({0} : Set Euclid4)ᶜ) := isClosed_singleton.isOpen_compl
      have haff_cont : Continuous (fun q : Euclid3 ↦ inj3 (q - a) + d • e43) :=
        (inj3.continuous.comp (continuous_id.sub continuous_const)).add continuous_const
      have hu3 : IsOpen {q : Euclid3 | inj3 (q - a) + d • e43 ≠ 0} := hu4.preimage haff_cont
      have hstep : EqOn (fun q ↦ fderiv ℝ (fun r ↦ G (inj3 (r - a) + d • e43)) q e31)
          (fun q ↦ fderiv ℝ G (inj3 (q - a) + d • e43) (inj3 e31))
          {q : Euclid3 | inj3 (q - a) + d • e43 ≠ 0} := fun q hq ↦ by
        have hdG : DifferentiableAt ℝ G (inj3 (q - a) + d • e43) :=
          (hsm.differentiableOn (by simp)).differentiableAt (hu4.mem_nhds hq)
        have haff : HasFDerivAt (fun r : Euclid3 ↦ inj3 (r - a) + d • e43) inj3 q := by
          have h1 := (inj3.hasFDerivAt (x := q)).add_const (-inj3 a + d • e43)
          refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ ?_)
          dsimp only; rw [map_sub]; abel
        change (fderiv ℝ (G ∘ fun r ↦ inj3 (r - a) + d • e43) q) e31 = _
        rw [(hdG.hasFDerivAt.comp q haff).fderiv]; rfl
      have hsm1 : ContDiffOn ℝ ∞ (fun X ↦ fderiv ℝ G X (inj3 e31)) ({0} : Set Euclid4)ᶜ :=
        (hsm.fderiv_of_isOpen hu4 (m := ∞) (by simp)).clm_apply contDiffOn_const
      rw [partialDeriv3_zero_succ_y_eq, partialDeriv3_congr_of_isOpen hu3 hstep 0 j k hp,
        partialDeriv3_comp_inj3 a d 0 j k hsm1 p hp, partialDeriv4]
  | 0, 0, k + 1, G, hsm, p, hp => by
      have hu4 : IsOpen (({0} : Set Euclid4)ᶜ) := isClosed_singleton.isOpen_compl
      have haff_cont : Continuous (fun q : Euclid3 ↦ inj3 (q - a) + d • e43) :=
        (inj3.continuous.comp (continuous_id.sub continuous_const)).add continuous_const
      have hu3 : IsOpen {q : Euclid3 | inj3 (q - a) + d • e43 ≠ 0} := hu4.preimage haff_cont
      have hstep : EqOn (fun q ↦ fderiv ℝ (fun r ↦ G (inj3 (r - a) + d • e43)) q e32)
          (fun q ↦ fderiv ℝ G (inj3 (q - a) + d • e43) (inj3 e32))
          {q : Euclid3 | inj3 (q - a) + d • e43 ≠ 0} := fun q hq ↦ by
        have hdG : DifferentiableAt ℝ G (inj3 (q - a) + d • e43) :=
          (hsm.differentiableOn (by simp)).differentiableAt (hu4.mem_nhds hq)
        have haff : HasFDerivAt (fun r : Euclid3 ↦ inj3 (r - a) + d • e43) inj3 q := by
          have h1 := (inj3.hasFDerivAt (x := q)).add_const (-inj3 a + d • e43)
          refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ ?_)
          dsimp only; rw [map_sub]; abel
        change (fderiv ℝ (G ∘ fun r ↦ inj3 (r - a) + d • e43) q) e32 = _
        rw [(hdG.hasFDerivAt.comp q haff).fderiv]; rfl
      have hsm1 : ContDiffOn ℝ ∞ (fun X ↦ fderiv ℝ G X (inj3 e32)) ({0} : Set Euclid4)ᶜ :=
        (hsm.fderiv_of_isOpen hu4 (m := ∞) (by simp)).clm_apply contDiffOn_const
      rw [partialDeriv3_zero_zero_succ_z_eq, partialDeriv3_congr_of_isOpen hu3 hstep 0 0 k hp,
        partialDeriv3_comp_inj3 a d 0 0 k hsm1 p hp, partialDeriv4]
termination_by i j k => i + j + k

/-- Uniform homogeneous-scaling bound on `partialDeriv3 i j k` of
$q \mapsto (\|q - a\|^2 + d^2)^{-1/2}$, with constant $C > 0$ depending only on $(i, j, k)$. -/
theorem exists_partialDeriv3_inv_sqrt_bound (i j k : ℕ) :
    ∃ C > 0, ∀ (a : Euclid3) (d : ℝ) (p : Euclid3), 0 < ‖p - a‖ ^ 2 + d ^ 2 →
      |partialDeriv3 i j k (fun q ↦ (‖q - a‖ ^ 2 + d ^ 2) ^ (-(1 / 2 : ℝ))) p| ≤
        C / (Real.sqrt (‖p - a‖ ^ 2 + d ^ 2)) ^ (i + j + k + 1) := by
  have hhom0 : ∀ t : ℝ, 0 < t → ∀ X : Euclid4, X ≠ 0 → ‖X‖⁻¹ = ‖X‖⁻¹ ∧
      ‖t • X‖⁻¹ = (t ^ 1)⁻¹ * ‖X‖⁻¹ := fun t ht X _ ↦ by
    refine ⟨rfl, ?_⟩
    rw [norm_smul, Real.norm_of_nonneg ht.le, mul_inv, pow_one]
  obtain ⟨hsm4, hhom4⟩ := partialDeriv4_homog i j k 1 contDiffOn_invNorm4
    (fun t ht X hX ↦ (hhom0 t ht X hX).2)
  have hsphere_sub : Metric.sphere (0 : Euclid4) 1 ⊆ ({0} : Set Euclid4)ᶜ := fun Y hY hY0 ↦ by
    have : ‖Y‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hY
    simp [mem_singleton_iff.mp hY0] at this
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : Euclid4) 1).exists_bound_of_continuousOn
    (hsm4.continuousOn.mono hsphere_sub)
  let C : ℝ := max M 0 + 1
  refine ⟨C, by positivity, fun a d p hp ↦ ?_⟩
  let X : Euclid4 := inj3 (p - a) + d • e43
  have hX_norm : ‖X‖ = Real.sqrt (‖p - a‖ ^ 2 + d ^ 2) := norm_inj3_add_eq_sqrt (p - a) d
  have hX_pos : 0 < ‖X‖ := by rw [hX_norm]; exact Real.sqrt_pos.mpr hp
  have hX_ne : X ≠ 0 := norm_pos_iff.mp hX_pos
  have hfun_eq' : (fun q : Euclid3 ↦ (‖q - a‖ ^ 2 + d ^ 2) ^ (-(1 / 2 : ℝ))) =
      fun q : Euclid3 ↦ ‖inj3 (q - a) + d • e43‖⁻¹ := funext fun q ↦ by
    rw [norm_inj3_add_eq_sqrt, Real.sqrt_eq_rpow, Real.rpow_neg (by positivity)]
  rw [hfun_eq', partialDeriv3_comp_inj3 a d i j k contDiffOn_invNorm4 p hX_ne]
  have hunit : ‖X‖⁻¹ • X ∈ Metric.sphere (0 : Euclid4) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hX_pos.le), inv_mul_cancel₀ hX_pos.ne']
  have hbd_unit : |partialDeriv4 i j k (fun Y ↦ ‖Y‖⁻¹) (‖X‖⁻¹ • X)| ≤ C := by
    have hb := hM (‖X‖⁻¹ • X) hunit
    rw [Real.norm_eq_abs] at hb
    exact (hb.trans (le_max_left M 0)).trans (le_add_of_nonneg_right zero_le_one)
  have hscale := hhom4 ‖X‖⁻¹ (inv_pos.mpr hX_pos) X hX_ne
  rw [show 1 + (i + j + k) = i + j + k + 1 by omega, inv_pow, inv_inv] at hscale
  rw [hscale, abs_mul, abs_of_pos (pow_pos hX_pos _), mul_comm] at hbd_unit
  rwa [← hX_norm, le_div_iff₀ (pow_pos hX_pos _)]

/-- Uniform homogeneous-scaling bound on `partialDeriv3 i j k (pointPotential3D a)` away from `a`,
with constant $C > 0$ depending only on $(i, j, k)$. -/
theorem exists_partialDeriv3_pointPotential3D_bound (i j k : ℕ) :
    ∃ C > 0, ∀ (a p : Euclid3), p ≠ a →
      |partialDeriv3 i j k (pointPotential3D a) p| ≤ C / ‖p - a‖ ^ (i + j + k + 1) := by
  obtain ⟨C, hC, hbd⟩ := exists_partialDeriv3_inv_sqrt_bound i j k
  refine ⟨C, hC, fun a p hpa ↦ ?_⟩
  have hpos : 0 < ‖p - a‖ ^ 2 + (0 : ℝ) ^ 2 := by
    simpa using sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hpa))
  have heq : pointPotential3D a =
      fun q : Euclid3 ↦ (‖q - a‖ ^ 2 + (0 : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) := funext fun q ↦ by
    rw [pointPotential3D_def, zero_pow two_ne_zero, add_zero, ← Real.rpow_natCast,
      ← Real.rpow_mul (norm_nonneg _), show ((2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num,
      Real.rpow_neg_one]
  rw [heq]
  exact (hbd a 0 p hpos).trans_eq
    (by rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq (norm_nonneg _)])

/-! ### 2. Normality of Generalized 3D Point-Charge Potentials (`\label{examples2}`, Part 1) -/

private lemma inv_sqrt_norm3_sq_add_le {a p : Euclid3} {d s : ℝ}
    (hs : 0 < s) (hb : s ^ 2 < ‖p - a‖ ^ 2 + d ^ 2) (hp1 : 1 < ‖p‖) :
    (Real.sqrt (‖p - a‖ ^ 2 + d ^ 2))⁻¹ ≤ max 2 (2 * ‖a‖ / s) / ‖p‖ := by
  have hp_pos : 0 < ‖p‖ := zero_lt_one.trans hp1
  by_cases h2 : 2 * ‖a‖ ≤ ‖p‖
  · have hhalf : ‖p‖ / 2 ≤ ‖p - a‖ := by linarith [norm_sub_norm_le p a]
    have hle : ‖p‖ / 2 ≤ Real.sqrt (‖p - a‖ ^ 2 + d ^ 2) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ ‖p‖ / 2)]
      exact Real.sqrt_le_sqrt
        ((pow_le_pow_left₀ (by positivity) hhalf 2).trans (le_add_of_nonneg_right (sq_nonneg d)))
    calc (Real.sqrt (‖p - a‖ ^ 2 + d ^ 2))⁻¹ ≤ (‖p‖ / 2)⁻¹ := inv_anti₀ (half_pos hp_pos) hle
      _ = 2 / ‖p‖ := inv_div _ _
      _ ≤ max 2 (2 * ‖a‖ / s) / ‖p‖ := by gcongr; exact le_max_left _ _
  · push Not at h2
    have hs_lt : s < Real.sqrt (‖p - a‖ ^ 2 + d ^ 2) := by
      rw [← Real.sqrt_sq hs.le]; exact Real.sqrt_lt_sqrt (sq_nonneg s) hb
    calc (Real.sqrt (‖p - a‖ ^ 2 + d ^ 2))⁻¹ ≤ s⁻¹ := inv_anti₀ hs hs_lt.le
      _ ≤ (2 * ‖a‖ / s) / ‖p‖ := by
          rw [div_div, le_div_iff₀ (mul_pos hs hp_pos), inv_mul_cancel_left₀ hs.ne']
          exact h2.le
      _ ≤ max 2 (2 * ‖a‖ / s) / ‖p‖ := by gcongr; exact le_max_right _ _

/-- General 3D normality of $p \mapsto (\|p - a\|^2 + d^2)^{-1/2}$ outside any closed bounded
set $W \subseteq \mathbb{R}^3$ on which $\|p - a\|^2 + d^2 > s^2 > 0$. -/
theorem isNormal3D_inv_sqrt_norm_sq_add {W : Set Euclid3} {a : Euclid3} {d s : ℝ}
    (hs : 0 < s) (hWc : IsClosed W) (hWb : Bornology.IsBounded W)
    (hbound : ∀ p ∈ Wᶜ, s ^ 2 < ‖p - a‖ ^ 2 + d ^ 2) :
    IsNormal3D W (fun p ↦ (‖p - a‖ ^ 2 + d ^ 2) ^ (-(1 / 2 : ℝ))) := by
  let f : Euclid3 → ℝ := fun p ↦ (‖p - a‖ ^ 2 + d ^ 2) ^ (-(1 / 2 : ℝ))
  have hf_pos : ∀ p ∈ Wᶜ, 0 < ‖p - a‖ ^ 2 + d ^ 2 := fun p hp ↦
    (sq_pos_of_pos hs).trans (hbound p hp)
  have hf_sm : ContDiffOn ℝ ∞ f Wᶜ := contDiffOn_inv_sqrt_norm3_sq_add hf_pos
  have hX : ∀ x : ℝ, IsNormal2D (sliceSetX3 W x) (sliceX3 f x) := fun x ↦ by
    have hsb := isClosed_isBounded_sliceSetX3 hWc hWb x
    let d' : ℝ := Real.sqrt ((x - a 0) ^ 2 + d ^ 2)
    have hsq_eq : ∀ q : Euclid2,
        ‖vec3 x (q 0) (q 1) - a‖ ^ 2 + d ^ 2 = ‖q - vec2 (a 1) (a 2)‖ ^ 2 + d' ^ 2 := fun q ↦ by
      rw [norm_vec3_sub_sq, ← vec2_eta q, norm_vec2_sub_sq,
        show d' ^ 2 = (x - a 0) ^ 2 + d ^ 2 from Real.sq_sqrt (by positivity)]; simp; ring
    have heq : sliceX3 f x =
        fun q : Euclid2 ↦ (‖q - vec2 (a 1) (a 2)‖ ^ 2 + d' ^ 2) ^ (-(1 / 2 : ℝ)) :=
      funext fun q ↦ by dsimp [sliceX3_def, f]; rw [hsq_eq q]
    rw [heq]
    exact isNormal2D_inv_sqrt_norm_sq_add hs hsb.1 hsb.2 fun q hq ↦ hsq_eq q ▸ hbound _ hq
  have hY : ∀ y : ℝ, IsNormal2D (sliceSetY3 W y) (sliceY3 f y) := fun y ↦ by
    have hsb := isClosed_isBounded_sliceSetY3 hWc hWb y
    let d' : ℝ := Real.sqrt ((y - a 1) ^ 2 + d ^ 2)
    have hsq_eq : ∀ q : Euclid2,
        ‖vec3 (q 0) y (q 1) - a‖ ^ 2 + d ^ 2 = ‖q - vec2 (a 0) (a 2)‖ ^ 2 + d' ^ 2 := fun q ↦ by
      rw [norm_vec3_sub_sq, ← vec2_eta q, norm_vec2_sub_sq,
        show d' ^ 2 = (y - a 1) ^ 2 + d ^ 2 from Real.sq_sqrt (by positivity)]; simp; ring
    have heq : sliceY3 f y =
        fun q : Euclid2 ↦ (‖q - vec2 (a 0) (a 2)‖ ^ 2 + d' ^ 2) ^ (-(1 / 2 : ℝ)) :=
      funext fun q ↦ by dsimp [sliceY3_def, f]; rw [hsq_eq q]
    rw [heq]
    exact isNormal2D_inv_sqrt_norm_sq_add hs hsb.1 hsb.2 fun q hq ↦ hsq_eq q ▸ hbound _ hq
  have hZ : ∀ z : ℝ, IsNormal2D (sliceSetZ3 W z) (sliceZ3 f z) := fun z ↦ by
    have hsb := isClosed_isBounded_sliceSetZ3 hWc hWb z
    let d' : ℝ := Real.sqrt ((z - a 2) ^ 2 + d ^ 2)
    have hsq_eq : ∀ q : Euclid2,
        ‖vec3 (q 0) (q 1) z - a‖ ^ 2 + d ^ 2 = ‖q - vec2 (a 0) (a 1)‖ ^ 2 + d' ^ 2 := fun q ↦ by
      rw [norm_vec3_sub_sq, ← vec2_eta q, norm_vec2_sub_sq,
        show d' ^ 2 = (z - a 2) ^ 2 + d ^ 2 from Real.sq_sqrt (by positivity)]; simp; ring
    have heq : sliceZ3 f z =
        fun q : Euclid2 ↦ (‖q - vec2 (a 0) (a 1)‖ ^ 2 + d' ^ 2) ^ (-(1 / 2 : ℝ)) :=
      funext fun q ↦ by dsimp [sliceZ3_def, f]; rw [hsq_eq q]
    rw [heq]
    exact isNormal2D_inv_sqrt_norm_sq_add hs hsb.1 hsb.2 fun q hq ↦ hsq_eq q ▸ hbound _ hq
  let B : ℝ := max 2 (2 * ‖a‖ / s)
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_two (le_max_left _ _)
  have hvmd : IsVeryModerateDecrease3D W f := by
    refine ⟨B, hB_pos, fun p hp hp1 ↦ ?_⟩
    have hfp : |f p| = (Real.sqrt (‖p - a‖ ^ 2 + d ^ 2))⁻¹ := by
      dsimp [f]
      rw [abs_of_nonneg (Real.rpow_nonneg (hf_pos p hp).le _), ← Real.rpow_neg_one,
        Real.sqrt_eq_rpow, ← Real.rpow_mul (hf_pos p hp).le]
      norm_num
    rw [hfp]; exact inv_sqrt_norm3_sq_add_le hs (hbound p hp) hp1
  have hpderiv : ∀ i j k : ℕ, 1 ≤ i + j + k →
      IsModerateDecreaseN3D (i + j + k + 1) W (partialDeriv3 i j k f) := fun i j k _ ↦ by
    obtain ⟨C₀, hC₀, hbd⟩ := exists_partialDeriv3_inv_sqrt_bound i j k
    refine ⟨C₀ * B ^ (i + j + k + 1), by positivity, fun p hp hp1 ↦ ?_⟩
    have h1 := hbd a d p (hf_pos p hp)
    have h2 := pow_le_pow_left₀ (inv_nonneg.mpr (Real.sqrt_nonneg _))
      (inv_sqrt_norm3_sq_add_le hs (hbound p hp) hp1) (i + j + k + 1)
    rw [inv_pow, div_pow] at h2
    calc |partialDeriv3 i j k f p|
        ≤ C₀ * ((Real.sqrt (‖p - a‖ ^ 2 + d ^ 2)) ^ (i + j + k + 1))⁻¹ := by
          simpa [f, div_eq_mul_inv] using h1
      _ ≤ C₀ * (B ^ (i + j + k + 1) / ‖p‖ ^ (i + j + k + 1)) :=
          mul_le_mul_of_nonneg_left h2 hC₀.le
      _ = C₀ * B ^ (i + j + k + 1) / ‖p‖ ^ (i + j + k + 1) := by ring
  refine ⟨hWc, hWb, hf_sm, hX, hY, hZ, hvmd, hpderiv, ⟨4, ?_, ?_, ?_⟩⟩
  · intro x y m hm
    have heq : sliceXY3 f x y = invSqrtQuad1D (a 2) ((x - a 0) ^ 2 + (y - a 1) ^ 2 + d ^ 2) :=
      funext fun z ↦ by dsimp [sliceXY3_def, f, invSqrtQuad1D_def]; rw [norm_vec3_sub_sq]; ring_nf
    rw [heq]
    exact invSqrtQuad1D_zero_ncard_le_four (fun z hz ↦ by
      have h := hf_pos (vec3 x y z) hz; rw [norm_vec3_sub_sq] at h; linarith) hm
  · intro x z m hm
    have heq : sliceXZ3 f x z = invSqrtQuad1D (a 1) ((x - a 0) ^ 2 + (z - a 2) ^ 2 + d ^ 2) :=
      funext fun y ↦ by dsimp [sliceXZ3_def, f, invSqrtQuad1D_def]; rw [norm_vec3_sub_sq]; ring_nf
    rw [heq]
    exact invSqrtQuad1D_zero_ncard_le_four (fun y hy ↦ by
      have h := hf_pos (vec3 x y z) hy; rw [norm_vec3_sub_sq] at h; linarith) hm
  · intro y z m hm
    have heq : sliceYZ3 f y z = invSqrtQuad1D (a 0) ((y - a 1) ^ 2 + (z - a 2) ^ 2 + d ^ 2) :=
      funext fun x ↦ by dsimp [sliceYZ3_def, f, invSqrtQuad1D_def]; rw [norm_vec3_sub_sq]; ring_nf
    rw [heq]
    exact invSqrtQuad1D_zero_ncard_le_four (fun x hx ↦ by
      have h := hf_pos (vec3 x y z) hx; rw [norm_vec3_sub_sq] at h; linarith) hm

/-- Lemma `\label{examples2}`, part 1: For every $a \in \mathbb{R}^3$ and $s > 0$, the 3D
point-charge potential `pointPotential3D a` is normal outside `Metric.closedBall a s`. -/
theorem pointPotential3D_isNormal3D (a : Euclid3) {s : ℝ} (hs : 0 < s) :
    IsNormal3D (Metric.closedBall a s) (pointPotential3D a) := by
  have heq : pointPotential3D a =
      fun p : Euclid3 ↦ (‖p - a‖ ^ 2 + (0 : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) := funext fun p ↦ by
    rw [pointPotential3D_def, zero_pow two_ne_zero, add_zero, ← Real.rpow_natCast,
      ← Real.rpow_mul (norm_nonneg _), show ((2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num,
      Real.rpow_neg_one]
  rw [heq]
  refine isNormal3D_inv_sqrt_norm_sq_add hs Metric.isClosed_closedBall Metric.isBounded_closedBall
    fun p hp ↦ ?_
  have hlt : s < ‖p - a‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hp
  nlinarith [sq_nonneg (‖p - a‖ - s)]

/-- Global ($W = \emptyset$) 3D normality witness: $p \mapsto (\|p\|^2 + 1)^{-1/2}$ is normal on
all of $\mathbb{R}^3$. -/
theorem inv_sqrt_norm_sq_add_one_isNormal3D :
    IsNormal3D ∅ (fun p : Euclid3 ↦ (‖p‖ ^ 2 + 1) ^ (-(1 / 2 : ℝ))) := by
  have heq : (fun p : Euclid3 ↦ (‖p‖ ^ 2 + 1) ^ (-(1 / 2 : ℝ))) =
      fun p : Euclid3 ↦ (‖p - 0‖ ^ 2 + (1 : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) := by simp
  rw [heq]
  exact isNormal3D_inv_sqrt_norm_sq_add (s := 1 / 2) (by norm_num) isClosed_empty
    Bornology.isBounded_empty fun p _ ↦ by nlinarith [sq_nonneg ‖p - 0‖]

private lemma invSqrtQuad1D_origin_boundedIntervals {A : ℝ} (hA : 0 < A) {k : ℕ} (hk : k ≤ 2) :
    ∃ a ≥ 0, ∃ L ∈ Ioc (0 : ℝ) 1,
      {t ∈ (∅ : Set ℝ)ᶜ | iteratedDeriv k (invSqrtQuad1D 0 A) t = 0} ⊆
        Ioo (a - L) (a + L) ∪ Ioo (-a - L) (-a + L) := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · refine ⟨0, le_rfl, 1, ⟨zero_lt_one, le_rfl⟩, fun t ht ↦ ?_⟩
    exfalso
    exact (Real.rpow_pos_of_pos (by positivity : 0 < (t - 0) ^ 2 + A) _).ne'
      (by simpa [invSqrtQuad1D_def] using ht.2)
  · refine ⟨0, le_rfl, 1, ⟨zero_lt_one, le_rfl⟩, fun t ht ↦ ?_⟩
    have hz := ht.2
    rw [(iteratedDeriv_invSqrtQuad1D (by positivity : 0 < (t - 0) ^ 2 + A)).1] at hz
    rcases mul_eq_zero.mp hz with h | h
    · have ht0 : t = 0 := by linarith
      subst ht0; exact Or.inl ⟨by norm_num, by norm_num⟩
    · exact absurd h (Real.rpow_pos_of_pos (by positivity) _).ne'
  · refine ⟨Real.sqrt (A / 2), Real.sqrt_nonneg _, 1, ⟨zero_lt_one, le_rfl⟩, fun t ht ↦ ?_⟩
    have hz := ht.2
    rw [(iteratedDeriv_invSqrtQuad1D (by positivity : 0 < (t - 0) ^ 2 + A)).2.1] at hz
    rcases mul_eq_zero.mp hz with h | h
    · rcases mem_pair_sqrt_of_sub_sq (by linarith : (t - 0) ^ 2 = A / 2) with rfl | rfl
      · exact Or.inl ⟨by linarith, by linarith⟩
      · exact Or.inr ⟨by linarith, by linarith⟩
    · exact absurd h (Real.rpow_pos_of_pos (by positivity) _).ne'

private lemma finite_inBoundedIntervals {S : Set ℝ} {N : ℕ} (hfin : S.Finite)
    (hcard : S.ncard ≤ N) : InBoundedIntervals N (2 * N) S := by
  classical
  let fs := hfin.toFinset
  have hfs_card : fs.card ≤ N := by simpa [fs, Set.ncard_eq_toFinset_card S hfin] using hcard
  let e : Fin fs.card ≃ {x // x ∈ fs} := fs.equivFin.symm
  refine ⟨fs.card, fun i ↦ (e i).1 - 1, fun i ↦ (e i).1 + 1, hfs_card, fun i ↦ by linarith, ?_,
    fun x hx ↦ ?_⟩
  · have hsum : (∑ _i : Fin fs.card, (2 : ℝ)) = 2 * fs.card := by simp [mul_comm]
    calc (∑ i : Fin fs.card, ((e i).1 + 1 - ((e i).1 - 1)))
        = ∑ _i : Fin fs.card, (2 : ℝ) := Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 2 * fs.card := hsum
      _ ≤ 2 * N := by exact_mod_cast Nat.mul_le_mul_left 2 hfs_card
  · have hxfs : x ∈ fs := hfin.mem_toFinset.mpr hx
    refine mem_iUnion.mpr ⟨e.symm ⟨x, hxfs⟩, ?_⟩
    simp

/-- Global ($W = \emptyset$) 3D quasi-normality witness: $p \mapsto (\|p\|^2 + 1)^{-1/2}$ is
quasi-normal on all of $\mathbb{R}^3$. -/
theorem inv_sqrt_norm_sq_add_one_isQuasiNormal3D :
    IsQuasiNormal3D ∅ (fun p : Euclid3 ↦ (‖p‖ ^ 2 + 1) ^ (-(1 / 2 : ℝ))) := by
  rcases inv_sqrt_norm_sq_add_one_isNormal3D with
    ⟨hWc, hWb, hsm, hX, hY, hZ, hvmd, hpderiv, ⟨val, hzXY, hzXZ, hzYZ⟩⟩
  have h2d_qn : ∀ {g : Euclid2 → ℝ} {d : ℝ}, 0 < d →
      g = (fun q : Euclid2 ↦ (‖q - 0‖ ^ 2 + d ^ 2) ^ (-(1 / 2 : ℝ))) →
      IsNormal2D ∅ g → IsQuasiNormal2D ∅ g := fun {g d} hd hg hn ↦ by
    rcases hn with ⟨hc2, hb2, hsm2, hXa, hYa, hv2, hdx2, hdy2, _⟩
    refine ⟨hc2, hb2, hsm2, hXa, hYa, hv2, hdx2, hdy2, 1, zero_lt_one, 1, zero_lt_one,
      fun x _ k hk ↦ ?_, fun y _ k hk ↦ ?_⟩
    · have heq : sliceX2 g x = invSqrtQuad1D 0 (x ^ 2 + d ^ 2) := funext fun y ↦ by
        rw [hg]; dsimp [sliceX2_def, invSqrtQuad1D_def]; rw [norm_vec2_sub_sq]; simp; ring_nf
      have hset : sliceSetX2 (∅ : Set Euclid2) x = ∅ := rfl
      rw [heq, hset]
      exact invSqrtQuad1D_origin_boundedIntervals (by positivity) hk
    · have heq : sliceY2 g y = invSqrtQuad1D 0 (y ^ 2 + d ^ 2) := funext fun x ↦ by
        rw [hg]; dsimp [sliceY2_def, invSqrtQuad1D_def]; rw [norm_vec2_sub_sq]; simp; ring_nf
      have hset : sliceSetY2 (∅ : Set Euclid2) y = ∅ := rfl
      rw [heq, hset]
      exact invSqrtQuad1D_origin_boundedIntervals (by positivity) hk
  refine ⟨hWc, hWb, hsm,
    fun x ↦ h2d_qn (d := Real.sqrt (x ^ 2 + 1)) (Real.sqrt_pos.mpr (by positivity))
      (funext fun q ↦ by
        dsimp [sliceX3_def]
        rw [norm_vec3_sq, Real.sq_sqrt (by positivity), sub_zero, ← vec2_eta q, norm_vec2_sq]
        simp; ring_nf) (hX x),
    fun y ↦ h2d_qn (d := Real.sqrt (y ^ 2 + 1)) (Real.sqrt_pos.mpr (by positivity))
      (funext fun q ↦ by
        dsimp [sliceY3_def]
        rw [norm_vec3_sq, Real.sq_sqrt (by positivity), sub_zero, ← vec2_eta q, norm_vec2_sq]
        simp; ring_nf) (hY y),
    fun z ↦ h2d_qn (d := Real.sqrt (z ^ 2 + 1)) (Real.sqrt_pos.mpr (by positivity))
      (funext fun q ↦ by
        dsimp [sliceZ3_def]
        rw [norm_vec3_sq, Real.sq_sqrt (by positivity), sub_zero, ← vec2_eta q, norm_vec2_sq]
        simp; ring_nf) (hZ z),
    hvmd, hpderiv, 1, zero_lt_one, val + 1, 2 * ((val + 1 : ℕ) : ℝ), by positivity,
    fun x y _ m hm ↦ finite_inBoundedIntervals ((hzXY x y m hm).1)
      ((hzXY x y m hm).2.trans (Nat.le_succ val)),
    fun x z _ m hm ↦ finite_inBoundedIntervals ((hzXZ x z m hm).1)
      ((hzXZ x z m hm).2.trans (Nat.le_succ val)),
    fun y z _ m hm ↦ finite_inBoundedIntervals ((hzYZ y z m hm).1)
      ((hzYZ y z m hm).2.trans (Nat.le_succ val))⟩

end Papers.arxiv_2403_09584
