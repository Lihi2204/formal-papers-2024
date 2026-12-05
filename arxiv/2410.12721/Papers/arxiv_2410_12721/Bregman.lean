module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deven Mithal, Lorenzo Orecchia, "Geometry
   and Duality of Alternating Markov Chains", arXiv:2410.12721,
   https://arxiv.org/abs/2410.12721. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12721.Defs
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Optimization.FirstOrder.BregmanMirror.Legendre
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

import PaperLib.Analysis.Convex.FenchelRockafellar
import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.Subdifferential

/-!
# Bregman Divergences, Pythagorean Relation, and KL Chain Rule

This module formalizes Section 2.1 of Deven Mithal and Lorenzo Orecchia,
*Geometry and Duality of Alternating Markov Chains* (`arXiv:2410.12721`) using the canonical
Legendre, Fenchel-conjugate, Bregman-divergence, and discrete-KL carriers from `PaperLib` and
`TauCeti`:

* **Definition 2.1 (`paper.tex:309-310`)**: Legendre functions `VariationalAnalysis.IsLegendre` on
  finite-dimensional real inner product spaces (`VariationalAnalysis.InGamma0` extended-real
  potentials).
* **Definition 2.2 (`def-bregman-div`, `paper.tex:312-317`)**: Induced Bregman divergence
  `Optimization.erealBregmanDiv` and its three-point identity.
* **Lemma 2.3 (`lem-bregman-properties`, `paper.tex:321-328`)**: Non-negativity, strict positivity,
  gradient injectivity, Legendre status of the Fenchel conjugate
  `isLegendre_fenchelConjugate_of_isLegendre`, and the dual reverse identity
  `erealBregmanDiv_eq_fenchelConjugate` without supercoercivity or oracle hypotheses.
* **Proposition 2.4 (`prop-pythagorean-generic`, `paper.tex:332-342`)**: Existence, uniqueness,
  and automatic interior attainment of Bregman projections onto closed convex sets
  (`existsUnique_isBregmanProjection`, `IsBregmanProjection.mem_interior`,
  `IsBregmanProjection.unique`), the convex Pythagorean inequality
  (`pythagorean_le_of_isBregmanProjection`), and the affine Pythagorean equality
  (`pythagorean_eq_of_isBregmanProjection_affine`).
* **Example 2.1 (`ex-kl`, `paper.tex:345-347`)**: Canonical `InformationTheory.discreteKLDiv`,
  reverse KL (`rklDivReal`, `rklDivENNReal`), and realization of `discreteKLDiv` as the Bregman
  divergence of negative Shannon entropy
  (`erealBregmanDiv_shannonNegEntropyEReal_eq_discreteKLDiv`).
* **Proposition 2.5 (`prop-chain-kl`, `paper.tex:351-357`)**: Chain rules for the KL divergence on
  finite product spaces $\mathcal{X} \times \mathcal{Y}$ (`discreteKLDiv_chain_rule_X`,
  `discreteKLDiv_chain_rule_Y`).
-/

public section

namespace Papers.arxiv_2410_12721

open Filter Metric Set Finset ProbabilityTheory InformationTheory VariationalAnalysis
open PaperLib.Optimization
open TauCeti (fenchelConjugate subdifferential)
open scoped Topology ENNReal InnerProductSpace

variable {E Ω X Y : Type*}

/-! ### Lemma 2.3 (`lem-bregman-properties`): Properties and Legendre Duality -/

section LegendreBregman

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The Bregman divergence of a proper, lower semicontinuous, convex Legendre function is
non-negative on $\mathrm{dom}(\omega) \times \mathrm{int}(\mathrm{dom}(\omega))$. -/
theorem erealBregmanDiv_nonneg_of_isLegendre {ω : E → EReal} (hω : InGamma0 ω)
    (hleg : IsLegendre ω) {p q : E} (hp : p ∈ {z : E | ω z ≠ ⊤})
    (hq : q ∈ interior {z : E | ω z ≠ ⊤}) :
    0 ≤ erealBregmanDiv ω p q :=
  PaperLib.Optimization.erealBregmanDiv_nonneg_of_isLegendre hω hleg hp hq

/-- The Bregman divergence of a Legendre function vanishes if and only if its arguments coincide. -/
theorem erealBregmanDiv_eq_zero_iff_of_isLegendre {ω : E → EReal} (hω : InGamma0 ω)
    (hleg : IsLegendre ω) {p q : E} (hp : p ∈ {z : E | ω z ≠ ⊤})
    (hq : q ∈ interior {z : E | ω z ≠ ⊤}) :
    erealBregmanDiv ω p q = 0 ↔ p = q :=
  PaperLib.Optimization.erealBregmanDiv_eq_zero_iff_of_isLegendre hω hleg hp hq

/-- Strict positivity of the Bregman divergence of a Legendre function off the diagonal. -/
theorem erealBregmanDiv_pos_iff_of_isLegendre {ω : E → EReal} (hω : InGamma0 ω)
    (hleg : IsLegendre ω) {p q : E} (hp : p ∈ {z : E | ω z ≠ ⊤})
    (hq : q ∈ interior {z : E | ω z ≠ ⊤}) :
    0 < erealBregmanDiv ω p q ↔ p ≠ q := by
  constructor
  · intro hpos heq
    rw [heq, erealBregmanDiv_self] at hpos
    exact lt_irrefl 0 hpos
  · intro hne
    have hnn := erealBregmanDiv_nonneg_of_isLegendre hω hleg hp hq
    exact lt_of_le_of_ne hnn
      (Ne.symm (mt (erealBregmanDiv_eq_zero_iff_of_isLegendre hω hleg hp hq).mp hne))

/-- The Fenchel conjugate of a proper, lower semicontinuous, convex Legendre function is again
Legendre. -/
theorem isLegendre_fenchelConjugate_of_isLegendre {ω : E → EReal} (hω : InGamma0 ω)
    (hleg : IsLegendre ω) :
    IsLegendre (fenchelConjugate (innerₗ E) ω) :=
  hω.isLegendre_fenchelConjugate_iff.mpr hleg

/-- The gradient of a Legendre function maps the interior of its effective domain into the interior
of the effective domain of its Fenchel conjugate. -/
theorem gradient_mem_interior_fenchelConjugate {ω : E → EReal} (hω : InGamma0 ω)
    (hleg : IsLegendre ω) {x : E} (hx : x ∈ interior {z : E | ω z ≠ ⊤}) :
    gradient (fun z ↦ (ω z).toReal) x ∈
      interior {z : E | fenchelConjugate (innerₗ E) ω z ≠ ⊤} := by
  have hsub : x ∈ subdifferential (innerₗ E) (fenchelConjugate (innerₗ E) ω)
      (gradient (fun z ↦ (ω z).toReal) x) :=
    hω.mem_subdifferential_fenchelConjugate_iff.mpr
      ((mem_subdifferential_iff_eq_gradient_of_isLegendre hω hleg hx).mpr rfl)
  by_contra hnot
  have hempty := subdifferential_eq_empty_of_notMem_interior hω.fenchelConjugate
    (isLegendre_fenchelConjugate_of_isLegendre hω hleg).isEssentiallySmooth hnot
  rw [hempty] at hsub
  exact hsub

/-- Left inverse relation between the gradients of a Legendre function and its Fenchel conjugate on
the interior of the effective domain. -/
theorem gradient_fenchelConjugate_comp_gradient {ω : E → EReal} (hω : InGamma0 ω)
    (hleg : IsLegendre ω) {x : E} (hx : x ∈ interior {z : E | ω z ≠ ⊤}) :
    gradient (fun z ↦ (fenchelConjugate (innerₗ E) ω z).toReal)
        (gradient (fun z ↦ (ω z).toReal) x) = x := by
  have hgx := gradient_mem_interior_fenchelConjugate hω hleg hx
  have hsub : x ∈ subdifferential (innerₗ E) (fenchelConjugate (innerₗ E) ω)
      (gradient (fun z ↦ (ω z).toReal) x) :=
    hω.mem_subdifferential_fenchelConjugate_iff.mpr
      ((mem_subdifferential_iff_eq_gradient_of_isLegendre hω hleg hx).mpr rfl)
  exact ((mem_subdifferential_iff_eq_gradient_of_isLegendre hω.fenchelConjugate
    (isLegendre_fenchelConjugate_of_isLegendre hω hleg) hgx).mp hsub).symm

/-- Injectivity of the gradient of a Legendre function on the interior of its effective domain. -/
theorem gradient_injOn_interior_of_isLegendre {ω : E → EReal} (hω : InGamma0 ω)
    (hleg : IsLegendre ω) :
    InjOn (gradient (fun z ↦ (ω z).toReal)) (interior {z : E | ω z ≠ ⊤}) := by
  intro x hx y hy hxy
  have hx' := gradient_fenchelConjugate_comp_gradient hω hleg hx
  have hy' := gradient_fenchelConjugate_comp_gradient hω hleg hy
  rw [← hx', hxy, hy']

/-- Dual reverse property of Bregman divergences for a Legendre function and its Fenchel conjugate:
$B_\omega(p, q) = B_{\omega^*}(\nabla \omega(q), \nabla \omega(p))$ for all
$p, q \in \mathrm{int}(\mathrm{dom}\,\omega)$. -/
theorem erealBregmanDiv_eq_fenchelConjugate {ω : E → EReal} (hω : InGamma0 ω)
    (hleg : IsLegendre ω) {p q : E} (hp : p ∈ interior {z : E | ω z ≠ ⊤})
    (hq : q ∈ interior {z : E | ω z ≠ ⊤}) :
    erealBregmanDiv ω p q =
      erealBregmanDiv (fenchelConjugate (innerₗ E) ω)
        (gradient (fun z ↦ (ω z).toReal) q) (gradient (fun z ↦ (ω z).toReal) p) := by
  have hleg' := isLegendre_fenchelConjugate_of_isLegendre hω hleg
  have hgp := gradient_mem_interior_fenchelConjugate hω hleg hp
  have hdp := differentiableAt_toReal_of_isLegendre hω.fenchelConjugate hleg' _ hgp
  have hfp : (ω p).toReal + (fenchelConjugate (innerₗ E) ω
      (gradient (fun z ↦ (ω z).toReal) p)).toReal =
      ⟪p, gradient (fun z ↦ (ω z).toReal) p⟫_ℝ := by
    have h := toReal_add_legendreConj_gradient_eq hω hleg hp
    rw [real_inner_comm] at h
    simpa only [legendreConj_def] using h
  have hfq : (ω q).toReal + (fenchelConjugate (innerₗ E) ω
      (gradient (fun z ↦ (ω z).toReal) q)).toReal =
      ⟪gradient (fun z ↦ (ω z).toReal) q, q⟫_ℝ := by
    have h := toReal_add_legendreConj_gradient_eq hω hleg hq
    simpa only [legendreConj_def] using h
  rw [erealBregmanDiv_eq_inner (differentiableAt_toReal_of_isLegendre hω hleg q hq) p,
    erealBregmanDiv_eq_inner hdp _,
    gradient_fenchelConjugate_comp_gradient hω hleg hp,
    inner_sub_right, inner_sub_right, real_inner_comm (gradient (fun z ↦ (ω z).toReal) q) p]
  linarith

/-! ### Proposition 2.4 (`prop-pythagorean-generic`): Bregman Projections & Pythagorean Relation -/

/-- A point $p' \in S \cap \mathrm{dom}(\omega)$ is a Bregman projection of $q$ onto $S$ with
respect to $\omega$ if it minimizes $p \mapsto B_\omega(p, q)$ over
$S \cap \mathrm{dom}(\omega)$. -/
def IsBregmanProjection (ω : E → EReal) (S : Set E) (q p' : E) : Prop :=
  p' ∈ S ∩ {z : E | ω z ≠ ⊤} ∧
    ∀ p ∈ S ∩ {z : E | ω z ≠ ⊤}, erealBregmanDiv ω p' q ≤ erealBregmanDiv ω p q

omit [FiniteDimensional ℝ E] in
lemma isBregmanProjection_def (ω : E → EReal) (S : Set E) (q p' : E) :
    IsBregmanProjection ω S q p' ↔
      p' ∈ S ∩ {z : E | ω z ≠ ⊤} ∧
        ∀ p ∈ S ∩ {z : E | ω z ≠ ⊤}, erealBregmanDiv ω p' q ≤ erealBregmanDiv ω p q := by rfl

private lemma isCoercive_tilted_of_isLegendre {ω : E → EReal} (hω : InGamma0 ω)
    (hleg : IsLegendre ω) {q : E} (hq : q ∈ interior {z : E | ω z ≠ ⊤}) :
    IsCoercive (fun z : E ↦
      ω z + ((⟪z, -gradient (fun u ↦ (ω u).toReal) q⟫_ℝ + 0 : ℝ) : EReal)) := by
  let g : E := gradient (fun u ↦ (ω u).toReal) q
  let F : E → EReal := fun z ↦ ω z + ((⟪z, -g⟫_ℝ + 0 : ℝ) : EReal)
  have hF_eval : ∀ z ∈ {u : E | ω u ≠ ⊤},
      (F z).toReal - (F q).toReal = erealBregmanDiv ω z q := fun z hz ↦ by
    have hFz : F z = (((ω z).toReal - ⟪g, z⟫_ℝ : ℝ) : EReal) := by
      dsimp only [F]
      rw [← EReal.coe_toReal hz (hω.ne_bot z), ← EReal.coe_add, add_zero,
        inner_neg_right, real_inner_comm z g, sub_eq_add_neg, EReal.toReal_coe]
    have hFq : F q = (((ω q).toReal - ⟪g, q⟫_ℝ : ℝ) : EReal) := by
      dsimp only [F]
      rw [← EReal.coe_toReal (interior_subset hq) (hω.ne_bot q), ← EReal.coe_add,
        add_zero, inner_neg_right, real_inner_comm q g, sub_eq_add_neg, EReal.toReal_coe]
    rw [hFz, hFq, EReal.toReal_coe, EReal.toReal_coe,
      erealBregmanDiv_eq_inner (differentiableAt_toReal_of_isLegendre hω hleg q hq) z,
      inner_sub_right]
    ring
  obtain ⟨r, hr_pos, hball⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_interior.mem_nhds hq)
  rw [isCoercive_iff_forall_exists]
  intro M
  by_cases hnt : Nontrivial E
  · have hsphere_sub : sphere q r ⊆ interior {z : E | ω z ≠ ⊤} :=
      sphere_subset_closedBall.trans hball
    have hsphere_ne : (sphere q r).Nonempty := NormedSpace.sphere_nonempty.mpr hr_pos.le
    have hsphere_compact : IsCompact (sphere q r) := isCompact_sphere q r
    have hcont : ContinuousOn (fun z : E ↦ erealBregmanDiv ω z q) (sphere q r) := by
      have hω_cont : ContinuousOn (fun z : E ↦ (ω z).toReal) (sphere q r) :=
        ((TauCeti.convexOn_toReal hω.convex_epigraph hω.ne_bot).continuousOn_interior).mono
          hsphere_sub
      have heq : EqOn (fun z : E ↦ erealBregmanDiv ω z q)
          (fun z : E ↦ (ω z).toReal - (ω q).toReal - ⟪g, z - q⟫_ℝ) (sphere q r) :=
        fun z _ ↦ erealBregmanDiv_eq_inner (differentiableAt_toReal_of_isLegendre hω hleg q hq) z
      refine ContinuousOn.congr ?_ heq
      exact (hω_cont.sub continuousOn_const).sub
        ((continuous_const.inner (continuous_id.sub continuous_const)).continuousOn)
    obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := hsphere_compact.exists_isMinOn hsphere_ne hcont
    have hz₀_ne : z₀ ≠ q := by
      intro heq
      rw [mem_sphere, heq, dist_self] at hz₀_mem
      linarith
    have hδ_pos : 0 < erealBregmanDiv ω z₀ q :=
      (erealBregmanDiv_pos_iff_of_isLegendre hω hleg (interior_subset (hsphere_sub hz₀_mem))
        hq).mpr hz₀_ne
    set δ : ℝ := erealBregmanDiv ω z₀ q
    have hconv_toReal : ConvexOn ℝ {z : E | ω z ≠ ⊤} (fun z : E ↦ (F z).toReal) := by
      have hF_gamma : InGamma0 F := hω.add_affine (-g) 0
      have hdom : {z : E | F z ≠ ⊤} = {z : E | ω z ≠ ⊤} := by
        ext z
        simp only [F, mem_ofPred_eq]
        constructor
        · intro h htop
          exact h (by rw [htop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)])
        · intro h
          exact EReal.add_ne_top h (EReal.coe_ne_top _)
      rw [← hdom]
      exact TauCeti.convexOn_toReal hF_gamma.convex_epigraph hF_gamma.ne_bot
    refine ⟨‖q‖ + max r ((max (M - (F q).toReal) 0) * r / δ), fun x hx ↦ ?_⟩
    by_cases hx_top : ω x = ⊤
    · simp only [hx_top, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), le_top]
    · have hx_dom : x ∈ {z : E | ω z ≠ ⊤} := hx_top
      have hdist_ge : max r ((max (M - (F q).toReal) 0) * r / δ) ≤ ‖x - q‖ := by
        have htri : ‖x‖ ≤ ‖x - q‖ + ‖q‖ := by
          simpa [sub_add_cancel] using norm_add_le (x - q) q
        linarith
      have hxq_pos : 0 < ‖x - q‖ := lt_of_lt_of_le hr_pos ((le_max_left _ _).trans hdist_ge)
      set t : ℝ := r / ‖x - q‖
      have ht_pos : 0 < t := div_pos hr_pos hxq_pos
      have ht_le : t ≤ 1 := (div_le_one hxq_pos).mpr ((le_max_left _ _).trans hdist_ge)
      let y : E := (1 - t) • q + t • x
      have hy_sphere : y ∈ sphere q r := by
        rw [mem_sphere, dist_eq_norm]
        have hsub : y - q = t • (x - q) := by
          simp only [y, sub_smul, one_smul, smul_sub]
          abel
        rw [hsub, norm_smul, Real.norm_of_nonneg ht_pos.le]
        dsimp only [t]
        exact div_mul_cancel₀ r hxq_pos.ne'
      have hy_ge : δ ≤ erealBregmanDiv ω y q := hz₀_min hy_sphere
      have hconv_ineq := hconv_toReal.2 (interior_subset hq) hx_dom (sub_nonneg.mpr ht_le)
        ht_pos.le (sub_add_cancel 1 t)
      have hFy : (F y).toReal - (F q).toReal = erealBregmanDiv ω y q :=
        hF_eval y (interior_subset (hsphere_sub hy_sphere))
      have hFx : (F x).toReal - (F q).toReal = erealBregmanDiv ω x q := hF_eval x hx_dom
      have hdiv_le : δ ≤ t * erealBregmanDiv ω x q := by
        have h1 : (F y).toReal ≤ (1 - t) * (F q).toReal + t * (F x).toReal := by
          simpa only [smul_eq_mul] using hconv_ineq
        nlinarith
      have hlin : (max (M - (F q).toReal) 0) * r / δ ≤ ‖x - q‖ :=
        (le_max_right _ _).trans hdist_ge
      have hFx_ge : M ≤ (F x).toReal := by
        have hmul : δ * ‖x - q‖ ≤ r * erealBregmanDiv ω x q := by
          have := mul_le_mul_of_nonneg_right hdiv_le hxq_pos.le
          have htx : t * erealBregmanDiv ω x q * ‖x - q‖ = r * erealBregmanDiv ω x q := by
            dsimp only [t]
            field_simp [hxq_pos.ne']
          linarith
        have h2 : (max (M - (F q).toReal) 0) * r ≤ δ * ‖x - q‖ := by
          have := mul_le_mul_of_nonneg_left hlin hδ_pos.le
          rwa [mul_div_cancel₀ _ hδ_pos.ne'] at this
        have h3 : max (M - (F q).toReal) 0 ≤ erealBregmanDiv ω x q := by
          nlinarith
        linarith [le_max_left (M - (F q).toReal) 0]
      have hF_ne_top : F x ≠ ⊤ := EReal.add_ne_top hx_top (EReal.coe_ne_top _)
      have hF_ne_bot : F x ≠ ⊥ := EReal.add_ne_bot_iff.mpr ⟨hω.ne_bot x, EReal.coe_ne_bot _⟩
      change (M : EReal) ≤ F x
      rw [← EReal.coe_toReal hF_ne_top hF_ne_bot, EReal.coe_le_coe_iff]
      exact hFx_ge
  · rw [not_nontrivial_iff_subsingleton] at hnt
    refine ⟨1, fun x hx ↦ ?_⟩
    have hx0 : x = 0 := Subsingleton.elim x 0
    rw [hx0, norm_zero] at hx
    linarith

private lemma isMinOn_charIndicator_add_tilted_iff {ω : E → EReal} (hω : InGamma0 ω)
    (hleg : IsLegendre ω) {S : Set E} {q p' : E}
    (hq : q ∈ interior {z : E | ω z ≠ ⊤}) :
    IsBregmanProjection ω S q p' ↔
      IsMinOn (fun z : E ↦ charIndicator S z +
        (ω z + ((⟪z, -gradient (fun u ↦ (ω u).toReal) q⟫_ℝ + 0 : ℝ) : EReal))) univ p' ∧
      p' ∈ S ∩ {z : E | ω z ≠ ⊤} := by
  let g : E := gradient (fun u ↦ (ω u).toReal) q
  let F : E → EReal := fun z ↦ charIndicator S z + (ω z + ((⟪z, -g⟫_ℝ + 0 : ℝ) : EReal))
  have hval : ∀ z ∈ S ∩ {u : E | ω u ≠ ⊤},
      F z = ((erealBregmanDiv ω z q + ((ω q).toReal - ⟪g, q⟫_ℝ) : ℝ) : EReal) := by
    intro z ⟨hzS, hzω⟩
    simp only [F, charIndicator_of_mem hzS, zero_add]
    rw [← EReal.coe_toReal hzω (hω.ne_bot z), ← EReal.coe_add, EReal.coe_eq_coe_iff,
      erealBregmanDiv_eq_inner (differentiableAt_toReal_of_isLegendre hω hleg q hq) z,
      inner_sub_right, add_zero, inner_neg_right, real_inner_comm z g]
    ring
  have htop : ∀ z, z ∉ S ∩ {u : E | ω u ≠ ⊤} → F z = ⊤ := by
    intro z hz
    by_cases hzS : z ∈ S
    · have hzω : ω z = ⊤ := by
        by_contra hne
        exact hz ⟨hzS, hne⟩
      simp only [F, charIndicator_of_mem hzS, zero_add, hzω,
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    · simp only [F, charIndicator_of_notMem hzS,
        EReal.top_add_of_ne_bot (EReal.add_ne_bot_iff.mpr ⟨hω.ne_bot z, EReal.coe_ne_bot _⟩)]
  constructor
  · rintro ⟨hp'_mem, hp'_min⟩
    refine ⟨isMinOn_iff.mpr fun z _ ↦ ?_, hp'_mem⟩
    change F p' ≤ F z
    by_cases hz : z ∈ S ∩ {u : E | ω u ≠ ⊤}
    · rw [hval p' hp'_mem, hval z hz, EReal.coe_le_coe_iff]
      linarith [hp'_min z hz]
    · rw [htop z hz]
      exact le_top
  · rintro ⟨hmin, hp'_mem⟩
    refine ⟨hp'_mem, fun p hp ↦ ?_⟩
    have hle : F p' ≤ F p := isMinOn_iff.mp hmin p (mem_univ p)
    rw [hval p' hp'_mem, hval p hp, EReal.coe_le_coe_iff] at hle
    linarith

private lemma mem_interior_and_subdiff_of_isBregmanProjection {ω : E → EReal} (hω : InGamma0 ω)
    (hleg : IsLegendre ω) {S : Set E} (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    (hS_ne : (S ∩ interior {z : E | ω z ≠ ⊤}).Nonempty) {q p' : E}
    (hq : q ∈ interior {z : E | ω z ≠ ⊤}) (hp' : IsBregmanProjection ω S q p') :
    p' ∈ interior {z : E | ω z ≠ ⊤} ∧
      gradient (fun u ↦ (ω u).toReal) q - gradient (fun u ↦ (ω u).toReal) p' ∈
        subdifferential (innerₗ E) (charIndicator S) p' := by
  let g : E := gradient (fun u ↦ (ω u).toReal) q
  obtain ⟨x₀, hx₀S, hx₀_int⟩ := hS_ne
  have hS_nonempty : S.Nonempty := ⟨x₀, hx₀S⟩
  have hchi : InGamma0 (charIndicator S) :=
    inGamma0_charIndicator_iff.mpr ⟨hS_nonempty, hS_closed, hS_conv⟩
  have hmin := ((isMinOn_charIndicator_add_tilted_iff hω hleg hq).mp hp').1
  have h0 : (0 : E) ∈ subdifferential (innerₗ E)
      (fun z : E ↦ (charIndicator S + ω) z + ((innerₗ E z (-g) + 0 : ℝ) : EReal)) p' := by
    rw [TauCeti.mem_subdifferential_iff]
    have hp'S : p' ∈ S := hp'.1.1
    have hp'ω : ω p' ≠ ⊤ := hp'.1.2
    refine ⟨?_, ?_, fun z ↦ ?_⟩
    · exact EReal.add_ne_bot_iff.mpr
        ⟨EReal.add_ne_bot_iff.mpr ⟨charIndicator_ne_bot S p', hω.ne_bot p'⟩, EReal.coe_ne_bot _⟩
    · refine EReal.add_ne_top ?_ (EReal.coe_ne_top _)
      simp only [Pi.add_apply, charIndicator_of_mem hp'S, zero_add]
      exact hp'ω
    · simp only [map_zero, EReal.coe_zero, add_zero, Pi.add_apply, innerₗ_apply_apply]
      have hle := isMinOn_iff.mp hmin z (mem_univ z)
      simpa only [add_assoc, add_zero] using hle
  have hg_sub : g ∈ subdifferential (innerₗ E) (charIndicator S + ω) p' := by
    simpa only [sub_neg_eq_add, zero_add] using
      (TauCeti.mem_subdifferential_add_affine_iff (innerₗ E) (-g) 0).mp h0
  have hqual : ∃ z₀ : E, charIndicator S z₀ ≠ ⊤ ∧ ω z₀ ≠ ⊤ ∧
      ∃ M : ℝ, ∀ᶠ w in 𝓝 z₀, ω w ≤ (M : EReal) := by
    refine ⟨x₀, by simp [charIndicator_of_mem hx₀S], interior_subset hx₀_int, (ω x₀).toReal + 1, ?_⟩
    have hcont :=
      ((TauCeti.convexOn_toReal hω.convex_epigraph hω.ne_bot).continuousOn_interior).continuousAt
        (isOpen_interior.mem_nhds hx₀_int)
    filter_upwards [isOpen_interior.mem_nhds hx₀_int,
      hcont.eventually (gt_mem_nhds (lt_add_one (ω x₀).toReal))] with w hw_int hw_lt
    rw [← EReal.coe_toReal (interior_subset hw_int) (hω.ne_bot w), EReal.coe_le_coe_iff]
    exact hw_lt.le
  rw [TauCeti.subdifferential_innerₗ_add_eq hchi.convex_epigraph hω.convex_epigraph
    hchi.ne_bot hω.ne_bot hqual p'] at hg_sub
  obtain ⟨u, hu, v, hv, huv⟩ := hg_sub
  have hp'_int : p' ∈ interior {z : E | ω z ≠ ⊤} := by
    by_contra hnot
    rw [subdifferential_eq_empty_of_notMem_interior hω hleg.isEssentiallySmooth hnot] at hv
    exact hv
  have hv_eq : v = gradient (fun u ↦ (ω u).toReal) p' :=
    (mem_subdifferential_iff_eq_gradient_of_isLegendre hω hleg hp'_int).mp hv
  have hu_eq : u = g - gradient (fun u ↦ (ω u).toReal) p' := by
    rw [← huv, hv_eq, add_sub_cancel_right]
  exact ⟨hp'_int, hu_eq ▸ hu⟩

/-- Any Bregman projection of $q \in \mathrm{int}(\mathrm{dom}\,\omega)$ onto a closed convex set
$S$ meeting $\mathrm{int}(\mathrm{dom}\,\omega)$ automatically lies in
$\mathrm{int}(\mathrm{dom}\,\omega)$. -/
theorem IsBregmanProjection.mem_interior {ω : E → EReal} (hω : InGamma0 ω)
    (hleg : IsLegendre ω) {S : Set E} (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    (hS_ne : (S ∩ interior {z : E | ω z ≠ ⊤}).Nonempty) {q p' : E}
    (hq : q ∈ interior {z : E | ω z ≠ ⊤}) (hp' : IsBregmanProjection ω S q p') :
    p' ∈ interior {z : E | ω z ≠ ⊤} :=
  (mem_interior_and_subdiff_of_isBregmanProjection hω hleg hS_closed hS_conv hS_ne hq hp').1

/-- Generalized Pythagorean inequality for Bregman projections onto a closed convex set $S$:
$B_\omega(p, p') + B_\omega(p', q) \le B_\omega(p, q)$ for all $p \in S \cap \mathrm{dom}(\omega)$.
-/
theorem pythagorean_le_of_isBregmanProjection {ω : E → EReal} (hω : InGamma0 ω)
    (hleg : IsLegendre ω) {S : Set E} (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    (hS_ne : (S ∩ interior {z : E | ω z ≠ ⊤}).Nonempty) {q p' p : E}
    (hq : q ∈ interior {z : E | ω z ≠ ⊤}) (hp' : IsBregmanProjection ω S q p')
    (hp : p ∈ S ∩ {z : E | ω z ≠ ⊤}) :
    erealBregmanDiv ω p p' + erealBregmanDiv ω p' q ≤ erealBregmanDiv ω p q := by
  obtain ⟨hp'_int, hsub⟩ :=
    mem_interior_and_subdiff_of_isBregmanProjection hω hleg hS_closed hS_conv hS_ne hq hp'
  rw [VariationalAnalysis.mem_subdifferential_charIndicator_iff] at hsub
  have hinner_le : ⟪p - p', gradient (fun u ↦ (ω u).toReal) q -
      gradient (fun u ↦ (ω u).toReal) p'⟫_ℝ ≤ 0 := by
    simpa only [innerₗ_apply_apply] using hsub.2 p hp.1
  have hthree := erealBregmanDiv_three_point
    (differentiableAt_toReal_of_isLegendre hω hleg p' hp'_int)
    (differentiableAt_toReal_of_isLegendre hω hleg q hq) p
  have hflip : ⟪gradient (fun u ↦ (ω u).toReal) p' - gradient (fun u ↦ (ω u).toReal) q,
      p - p'⟫_ℝ = -⟪p - p', gradient (fun u ↦ (ω u).toReal) q -
      gradient (fun u ↦ (ω u).toReal) p'⟫_ℝ := by
    rw [real_inner_comm, ← inner_neg_right, neg_sub]
  linarith

/-- Uniqueness of the Bregman projection onto a closed convex set $S$ meeting
$\mathrm{int}(\mathrm{dom}\,\omega)$. -/
theorem IsBregmanProjection.unique {ω : E → EReal} (hω : InGamma0 ω)
    (hleg : IsLegendre ω) {S : Set E} (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    (hS_ne : (S ∩ interior {z : E | ω z ≠ ⊤}).Nonempty) {q p₁ p₂ : E}
    (hq : q ∈ interior {z : E | ω z ≠ ⊤})
    (hp₁ : IsBregmanProjection ω S q p₁) (hp₂ : IsBregmanProjection ω S q p₂) :
    p₁ = p₂ := by
  have hp₁_int := hp₁.mem_interior hω hleg hS_closed hS_conv hS_ne hq
  have hpyth := pythagorean_le_of_isBregmanProjection hω hleg hS_closed hS_conv hS_ne hq hp₁ hp₂.1
  have hle : erealBregmanDiv ω p₂ q ≤ erealBregmanDiv ω p₁ q := hp₂.2 p₁ hp₁.1
  have hnn : 0 ≤ erealBregmanDiv ω p₂ p₁ :=
    erealBregmanDiv_nonneg_of_isLegendre hω hleg hp₂.1.2 hp₁_int
  have hzero : erealBregmanDiv ω p₂ p₁ = 0 := by linarith
  exact ((erealBregmanDiv_eq_zero_iff_of_isLegendre hω hleg hp₂.1.2 hp₁_int).mp hzero).symm

/-- Existence and uniqueness of the Bregman projection of $q \in \mathrm{int}(\mathrm{dom}\,\omega)$
onto any closed convex set $S$ meeting $\mathrm{int}(\mathrm{dom}\,\omega)$. -/
theorem existsUnique_isBregmanProjection {ω : E → EReal} (hω : InGamma0 ω)
    (hleg : IsLegendre ω) {S : Set E} (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    (hS_ne : (S ∩ interior {z : E | ω z ≠ ⊤}).Nonempty) {q : E}
    (hq : q ∈ interior {z : E | ω z ≠ ⊤}) :
    ∃! p' : E, IsBregmanProjection ω S q p' := by
  let g : E := gradient (fun u ↦ (ω u).toReal) q
  obtain ⟨x₀, hx₀S, hx₀_int⟩ := hS_ne
  have hchi : InGamma0 (charIndicator S) :=
    inGamma0_charIndicator_iff.mpr ⟨⟨x₀, hx₀S⟩, hS_closed, hS_conv⟩
  have htilted : InGamma0 (fun z : E ↦ ω z + ((⟪z, -g⟫_ℝ + 0 : ℝ) : EReal)) :=
    hω.add_affine (-g) 0
  have hF : InGamma0 (fun z : E ↦ charIndicator S z +
      (ω z + ((⟪z, -g⟫_ℝ + 0 : ℝ) : EReal))) :=
    hchi.add_of_exists_ne_top htilted
      ⟨x₀, by simp [charIndicator_of_mem hx₀S],
        EReal.add_ne_top (interior_subset hx₀_int) (EReal.coe_ne_top _)⟩
  have hcoer : IsCoercive (fun z : E ↦ charIndicator S z +
      (ω z + ((⟪z, -g⟫_ℝ + 0 : ℝ) : EReal))) := by
    rw [isCoercive_iff_forall_exists]
    intro M
    obtain ⟨R, hR⟩ := isCoercive_iff_forall_exists.mp
      (isCoercive_tilted_of_isLegendre hω hleg hq) M
    refine ⟨R, fun x hx ↦ ?_⟩
    have h1 := hR x hx
    have h2 : (0 : EReal) ≤ charIndicator S x := charIndicator_nonneg S x
    simpa only [zero_add] using add_le_add h2 h1
  obtain ⟨p', hp'_min⟩ := hF.exists_isMinOn_of_isCoercive hcoer
  have hp'_ne_top : charIndicator S p' + (ω p' + ((⟪p', -g⟫_ℝ + 0 : ℝ) : EReal)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (hp'_min (mem_univ x₀))
    simp only [charIndicator_of_mem hx₀S, zero_add]
    exact EReal.add_ne_top (interior_subset hx₀_int) (EReal.coe_ne_top _)
  have hp'S : p' ∈ S := by
    by_contra hnot
    have hne_bot : ω p' + ((⟪p', -g⟫_ℝ + 0 : ℝ) : EReal) ≠ ⊥ :=
      EReal.add_ne_bot_iff.mpr ⟨hω.ne_bot p', EReal.coe_ne_bot (⟪p', -g⟫_ℝ + 0)⟩
    rw [charIndicator_of_notMem hnot, EReal.top_add_of_ne_bot hne_bot] at hp'_ne_top
    exact hp'_ne_top rfl
  have hp'ω : ω p' ≠ ⊤ := by
    intro htop
    rw [charIndicator_of_mem hp'S, zero_add, htop,
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at hp'_ne_top
    exact hp'_ne_top rfl
  have hp'_proj : IsBregmanProjection ω S q p' :=
    (isMinOn_charIndicator_add_tilted_iff hω hleg hq).mpr ⟨hp'_min, ⟨hp'S, hp'ω⟩⟩
  exact ⟨p', hp'_proj, fun p₂ hp₂ ↦
    hp₂.unique hω hleg hS_closed hS_conv ⟨x₀, hx₀S, hx₀_int⟩ hq hp'_proj⟩

/-- Pythagorean equality for Bregman projections onto an affine subspace $L \subseteq E$:
$B_\omega(p, q) = B_\omega(p, p') + B_\omega(p', q)$ for all $p \in L \cap \mathrm{dom}(\omega)$. -/
theorem pythagorean_eq_of_isBregmanProjection_affine {ω : E → EReal} (hω : InGamma0 ω)
    (hleg : IsLegendre ω) (L : AffineSubspace ℝ E)
    (hL_ne : ((L : Set E) ∩ interior {z : E | ω z ≠ ⊤}).Nonempty) {q p' p : E}
    (hq : q ∈ interior {z : E | ω z ≠ ⊤})
    (hp' : IsBregmanProjection ω (L : Set E) q p')
    (hp : p ∈ (L : Set E) ∩ {z : E | ω z ≠ ⊤}) :
    erealBregmanDiv ω p q = erealBregmanDiv ω p p' + erealBregmanDiv ω p' q := by
  have hL_closed : IsClosed (L : Set E) := L.isClosed_of_finiteDimensional
  have hL_conv : Convex ℝ (L : Set E) := L.convex
  obtain ⟨hp'_int, hsub⟩ :=
    mem_interior_and_subdiff_of_isBregmanProjection hω hleg hL_closed hL_conv hL_ne hq hp'
  rw [VariationalAnalysis.mem_subdifferential_charIndicator_iff] at hsub
  have hle1 : ⟪p - p', gradient (fun u ↦ (ω u).toReal) q -
      gradient (fun u ↦ (ω u).toReal) p'⟫_ℝ ≤ 0 := by
    simpa only [innerₗ_apply_apply] using hsub.2 p hp.1
  have hrefl_mem : (2 : ℝ) • p' - p ∈ (L : Set E) := by
    have h1 : (2 : ℝ) • p' - p = (-1 : ℝ) • (p -ᵥ p') +ᵥ p' := by
      simp only [vsub_eq_sub, vadd_eq_add, neg_smul, one_smul, two_smul]
      abel
    rw [h1]
    exact L.vadd_mem_of_mem_direction
      (L.direction.smul_mem (-1 : ℝ) (L.vsub_mem_direction hp.1 hp'.1.1)) hp'.1.1
  have hle2 : ⟪((2 : ℝ) • p' - p) - p', gradient (fun u ↦ (ω u).toReal) q -
      gradient (fun u ↦ (ω u).toReal) p'⟫_ℝ ≤ 0 := by
    simpa only [innerₗ_apply_apply] using hsub.2 _ hrefl_mem
  have hneg : ((2 : ℝ) • p' - p) - p' = -(p - p') := by
    simp only [two_smul]
    abel
  rw [hneg, inner_neg_left] at hle2
  have hzero : ⟪p - p', gradient (fun u ↦ (ω u).toReal) q -
      gradient (fun u ↦ (ω u).toReal) p'⟫_ℝ = 0 := by linarith
  have hthree := erealBregmanDiv_three_point
    (differentiableAt_toReal_of_isLegendre hω hleg p' hp'_int)
    (differentiableAt_toReal_of_isLegendre hω hleg q hq) p
  have hflip : ⟪gradient (fun u ↦ (ω u).toReal) p' - gradient (fun u ↦ (ω u).toReal) q,
      p - p'⟫_ℝ = 0 := by
    rw [real_inner_comm, ← neg_sub (gradient (fun u ↦ (ω u).toReal) q), inner_neg_right, hzero,
      neg_zero]
  linarith

end LegendreBregman

/-! ### Example 2.1 (`ex-kl`): KL and Reverse KL Divergences -/

/-- Real-valued reverse Kullback-Leibler divergence
$D_{\mathrm{RKL}}(p, q) := D_{\mathrm{KL}}(q, p)$ defined via `InformationTheory.discreteKLDiv`. -/
noncomputable def rklDivReal [Fintype Ω] (p q : Ω → ℝ) : ℝ :=
  discreteKLDiv q p

lemma rklDivReal_def [Fintype Ω] (p q : Ω → ℝ) :
    rklDivReal p q = discreteKLDiv q p := by rfl

@[simp]
theorem rklDivReal_self [Fintype Ω] (p : Ω → ℝ) :
    rklDivReal p p = 0 :=
  discreteKLDiv_self p

/-- Extended $[0, \infty]$-valued reverse Kullback-Leibler divergence, equal to
$D_{\mathrm{KL}}(q, p)$ when $\mathrm{supp}(q) \subseteq \mathrm{supp}(p)$ and $+\infty$
otherwise. -/
noncomputable def rklDivENNReal [Fintype Ω] (p q : Ω → ℝ) : ℝ≥0∞ :=
  by
    classical
    exact if suppDist q ⊆ suppDist p then ENNReal.ofReal (rklDivReal p q) else ⊤

theorem rklDivENNReal_of_suppDist_subset [Fintype Ω] {p q : Ω → ℝ}
    (h : suppDist q ⊆ suppDist p) :
    rklDivENNReal p q = ENNReal.ofReal (rklDivReal p q) := by
  classical
  simp [rklDivENNReal, h]

theorem rklDivENNReal_of_not_suppDist_subset [Fintype Ω] {p q : Ω → ℝ}
    (h : ¬ suppDist q ⊆ suppDist p) :
    rklDivENNReal p q = ⊤ := by
  classical
  simp [rklDivENNReal, h]

open ProbabilityTheory InformationTheory in
theorem discreteKLDiv_nonneg_of_isProbDist [Fintype Ω] {p q : Ω → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (hsupp : suppDist p ⊆ suppDist q) :
    0 ≤ discreteKLDiv p q := by
  refine discreteKLDiv_nonneg hp.nonneg hq.nonneg hp.sum_eq_one hq.sum_eq_one fun ω hq0 ↦ ?_
  by_contra hp_ne
  have hp_pos : 0 < p ω := lt_of_le_of_ne (hp.nonneg ω) (Ne.symm hp_ne)
  have hq_pos : 0 < q ω := (mem_suppDist_iff q ω).mp (hsupp ((mem_suppDist_iff p ω).mpr hp_pos))
  linarith

theorem rklDivReal_nonneg [Fintype Ω] {p q : Ω → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (hsupp : suppDist q ⊆ suppDist p) :
    0 ≤ rklDivReal p q :=
  discreteKLDiv_nonneg_of_isProbDist hq hp hsupp

theorem discreteKLDiv_eq_sum_klFun [Fintype Ω] {p q : Ω → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (hsupp : suppDist p ⊆ suppDist q) :
    discreteKLDiv p q = ∑ ω : Ω, q ω * klFun (p ω / q ω) := by
  have hterm : ∀ ω : Ω,
      q ω * klFun (p ω / q ω) = p ω * Real.log (p ω / q ω) + q ω - p ω := fun ω ↦ by
    by_cases hq0 : q ω = 0
    · have hp0 : p ω = 0 := by
        by_contra hp_ne
        have hp_pos : 0 < p ω := lt_of_le_of_ne (hp.nonneg ω) (Ne.symm hp_ne)
        have hq_pos : 0 < q ω :=
          (mem_suppDist_iff q ω).mp (hsupp ((mem_suppDist_iff p ω).mpr hp_pos))
        exact hq_pos.ne' hq0
      simp [hq0, hp0]
    · rw [klFun_apply]
      have : q ω * (p ω / q ω * Real.log (p ω / q ω) + 1 - p ω / q ω) =
          (q ω * (p ω / q ω)) * Real.log (p ω / q ω) + q ω - q ω * (p ω / q ω) := by ring
      rw [this, mul_div_cancel₀ _ hq0]
  simp_rw [hterm, sum_sub_distrib, sum_add_distrib, hp.sum_eq_one, hq.sum_eq_one,
    add_sub_cancel_right, discreteKLDiv_eq_sum]

theorem discreteKLDiv_eq_zero_iff [Fintype Ω] {p q : Ω → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (hsupp : suppDist p ⊆ suppDist q) :
    discreteKLDiv p q = 0 ↔ p = q := by
  constructor
  · intro h0
    rw [discreteKLDiv_eq_sum_klFun hp hq hsupp] at h0
    have hnonneg : ∀ ω ∈ (univ : Finset Ω), 0 ≤ q ω * klFun (p ω / q ω) := fun ω _ ↦
      mul_nonneg (hq.nonneg ω) (klFun_nonneg (div_nonneg (hp.nonneg ω) (hq.nonneg ω)))
    have hall := (sum_eq_zero_iff_of_nonneg hnonneg).mp h0
    ext ω
    by_cases hq0 : q ω = 0
    · have hp0 : p ω = 0 := by
        by_contra hp_ne
        have hp_pos : 0 < p ω := lt_of_le_of_ne (hp.nonneg ω) (Ne.symm hp_ne)
        have hq_pos : 0 < q ω :=
          (mem_suppDist_iff q ω).mp (hsupp ((mem_suppDist_iff p ω).mpr hp_pos))
        exact hq_pos.ne' hq0
      rw [hp0, hq0]
    · have hterm := hall ω (mem_univ ω)
      rcases mul_eq_zero.mp hterm with hq_zero | hkl_zero
      · exact absurd hq_zero hq0
      · have hdiv1 : p ω / q ω = 1 :=
          (klFun_eq_zero_iff (div_nonneg (hp.nonneg ω) (hq.nonneg ω))).mp hkl_zero
        exact (div_eq_one_iff_eq hq0).mp hdiv1
  · rintro rfl
    exact discreteKLDiv_self p

theorem rklDivReal_eq_zero_iff [Fintype Ω] {p q : Ω → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (hsupp : suppDist q ⊆ suppDist p) :
    rklDivReal p q = 0 ↔ p = q := by
  rw [rklDivReal_def, discreteKLDiv_eq_zero_iff hq hp hsupp, eq_comm]

/-- Helper for Fréchet derivatives of separable sums on `EuclideanSpace ℝ Ω`. -/
theorem hasGradientAt_separable_euclidean [Fintype Ω]
    {φ : Ω → ℝ → ℝ} {φ' : Ω → ℝ} {q : EuclideanSpace ℝ Ω}
    (hφ : ∀ ω : Ω, HasDerivAt (φ ω) (φ' ω) (q ω)) :
    HasGradientAt (fun x : EuclideanSpace ℝ Ω ↦ ∑ ω : Ω, φ ω (x ω))
      (WithLp.toLp 2 φ') q := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsum : HasFDerivAt (fun x : EuclideanSpace ℝ Ω ↦ ∑ ω : Ω, φ ω (x ω))
      (∑ ω : Ω, (φ' ω) • (EuclideanSpace.proj (𝕜 := ℝ) ω)) q := by
    have h := HasFDerivAt.sum (u := (univ : Finset Ω)) fun ω _ ↦
      (hφ ω).comp_hasFDerivAt q (EuclideanSpace.proj (𝕜 := ℝ) ω).hasFDerivAt
    convert h using 1
    ext x
    simp [Finset.sum_apply]
  convert hsum using 1
  ext x
  simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine sum_congr rfl fun ω _ ↦ ?_
  change x ω * φ' ω = φ' ω * x ω
  ring

/-- Negative Shannon entropy extended-real potential $f(p) = \sum_{\omega \in \Omega}
p(\omega) \log p(\omega)$ on the nonnegative orthant of `EuclideanSpace ℝ Ω`. -/
noncomputable def shannonNegEntropyEReal [Fintype Ω] (p : EuclideanSpace ℝ Ω) : EReal :=
  by
    classical
    exact if ∀ ω, 0 ≤ p ω then ((∑ ω : Ω, p ω * Real.log (p ω) : ℝ) : EReal) else ⊤

/-- The Bregman divergence induced by negative Shannon entropy on strictly positive probability
distributions equals the discrete Kullback-Leibler divergence. -/
theorem erealBregmanDiv_shannonNegEntropyEReal_eq_discreteKLDiv [Fintype Ω]
    {p q : EuclideanSpace ℝ Ω} (hp : IsProbDist (⇑p)) (hq : IsProbDist (⇑q))
    (hq_pos : ∀ ω, 0 < q ω) :
    erealBregmanDiv shannonNegEntropyEReal p q = discreteKLDiv (⇑p) (⇑q) := by
  have hopen : IsOpen {x : EuclideanSpace ℝ Ω | ∀ ω, 0 < x ω} := by
    have heq : {x : EuclideanSpace ℝ Ω | ∀ ω, 0 < x ω} =
        ⋂ ω : Ω, (fun x : EuclideanSpace ℝ Ω ↦ x ω) ⁻¹' Ioi (0 : ℝ) := by
      ext x; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun ω ↦
      isOpen_Ioi.preimage (EuclideanSpace.proj (𝕜 := ℝ) ω).continuous
  have hgrad_raw : HasGradientAt (fun x : EuclideanSpace ℝ Ω ↦ ∑ ω : Ω, x ω * Real.log (x ω))
      (WithLp.toLp 2 (fun ω ↦ Real.log (q ω) + 1)) q :=
    hasGradientAt_separable_euclidean fun ω ↦ Real.hasDerivAt_mul_log (hq_pos ω).ne'
  have hev : (fun x : EuclideanSpace ℝ Ω ↦ (shannonNegEntropyEReal x).toReal) =ᶠ[𝓝 q]
      fun x : EuclideanSpace ℝ Ω ↦ ∑ ω : Ω, x ω * Real.log (x ω) := by
    filter_upwards [hopen.mem_nhds hq_pos] with x hx
    classical
    have hxnn : ∀ ω, 0 ≤ x ω := fun ω ↦ (hx ω).le
    simp [shannonNegEntropyEReal, hxnn]
  have hgrad : HasGradientAt (fun x : EuclideanSpace ℝ Ω ↦ (shannonNegEntropyEReal x).toReal)
      (WithLp.toLp 2 (fun ω ↦ Real.log (q ω) + 1)) q :=
    hgrad_raw.congr_of_eventuallyEq hev
  rw [erealBregmanDiv_eq_inner hgrad.differentiableAt p, hgrad.gradient]
  have hp_val : (shannonNegEntropyEReal p).toReal = ∑ ω : Ω, p ω * Real.log (p ω) := by
    classical simp [shannonNegEntropyEReal, hp.nonneg]
  have hq_val : (shannonNegEntropyEReal q).toReal = ∑ ω : Ω, q ω * Real.log (q ω) := by
    classical simp [shannonNegEntropyEReal, hq.nonneg]
  rw [hp_val, hq_val, PiLp.inner_apply, discreteKLDiv_eq_sum]
  have hlog : ∀ ω : Ω, p ω * Real.log (p ω / q ω) =
      p ω * Real.log (p ω) - p ω * Real.log (q ω) := fun ω ↦ by
    by_cases hp0 : p ω = 0
    · simp [hp0]
    · have hp_pos : 0 < p ω := lt_of_le_of_ne (hp.nonneg ω) (Ne.symm hp0)
      rw [Real.log_div hp_pos.ne' (hq_pos ω).ne', mul_sub]
  have hterm : ∀ ω : Ω, ⟪(WithLp.toLp 2 (fun ω ↦ Real.log (q ω) + 1)) ω, (p - q) ω⟫_ℝ =
      (p ω * Real.log (q ω) - q ω * Real.log (q ω)) + (p ω - q ω) := fun ω ↦ by
    simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
    change (p ω - q ω) * (Real.log (q ω) + 1) = _
    ring
  simp only [hlog, hterm, sum_sub_distrib, sum_add_distrib, hp.sum_eq_one, hq.sum_eq_one]
  ring

/-! ### Proposition 2.5 (`prop-chain-kl`): Chain Rule for KL Divergence -/

/-- Conditional distribution $P[y|x] = P(x, y) / P_{\mathcal{X}}(x)$. -/
noncomputable def condYGivenX [Fintype Y] (P : X × Y → ℝ) (x : X) (y : Y) : ℝ :=
  P (x, y) / marginalX P x

lemma condYGivenX_def [Fintype Y] (P : X × Y → ℝ) (x : X) (y : Y) :
    condYGivenX P x y = P (x, y) / marginalX P x := by rfl

@[simp]
lemma condYGivenX_apply [Fintype Y] (P : X × Y → ℝ) (x : X) (y : Y) :
    condYGivenX P x y = P (x, y) / marginalX P x := by rfl

/-- Conditional distribution $P[x|y] = P(x, y) / P_{\mathcal{Y}}(y)$. -/
noncomputable def condXGivenY [Fintype X] (P : X × Y → ℝ) (y : Y) (x : X) : ℝ :=
  P (x, y) / marginalY P y

lemma condXGivenY_def [Fintype X] (P : X × Y → ℝ) (y : Y) (x : X) :
    condXGivenY P y x = P (x, y) / marginalY P y := by rfl

@[simp]
lemma condXGivenY_apply [Fintype X] (P : X × Y → ℝ) (y : Y) (x : X) :
    condXGivenY P y x = P (x, y) / marginalY P y := by rfl

theorem isProbDist_condYGivenX [Fintype Y] {P : X × Y → ℝ}
    (hnonneg : ∀ p, 0 ≤ P p) {x : X} (hx : 0 < marginalX P x) :
    IsProbDist (condYGivenX P x) := by
  rw [isProbDist_iff]
  refine ⟨fun y ↦ div_nonneg (hnonneg (x, y)) hx.le, ?_⟩
  simp only [condYGivenX_apply, ← sum_div, ← marginalX_apply]
  exact div_self hx.ne'

theorem isProbDist_condXGivenY [Fintype X] {P : X × Y → ℝ}
    (hnonneg : ∀ p, 0 ≤ P p) {y : Y} (hy : 0 < marginalY P y) :
    IsProbDist (condXGivenY P y) := by
  rw [isProbDist_iff]
  refine ⟨fun x ↦ div_nonneg (hnonneg (x, y)) hy.le, ?_⟩
  simp only [condXGivenY_apply, ← sum_div, ← marginalY_apply]
  exact div_self hy.ne'

/-- Conditional KL divergence
$D_{\mathrm{KL}}(P[y|x], Q[y|x] \mid P_{\mathcal{X}}) =
\sum_{x \in \mathcal{X}} P_{\mathcal{X}}(x) D_{\mathrm{KL}}(P[\cdot|x], Q[\cdot|x])$. -/
noncomputable def condKLDivYGivenX [Fintype X] [Fintype Y] (P Q : X × Y → ℝ) : ℝ :=
  ∑ x : X, marginalX P x * discreteKLDiv (condYGivenX P x) (condYGivenX Q x)

lemma condKLDivYGivenX_def [Fintype X] [Fintype Y] (P Q : X × Y → ℝ) :
    condKLDivYGivenX P Q =
      ∑ x : X, marginalX P x * discreteKLDiv (condYGivenX P x) (condYGivenX Q x) := by rfl

/-- Conditional KL divergence
$D_{\mathrm{KL}}(P[x|y], Q[x|y] \mid P_{\mathcal{Y}}) =
\sum_{y \in \mathcal{Y}} P_{\mathcal{Y}}(y) D_{\mathrm{KL}}(P[\cdot|y], Q[\cdot|y])$. -/
noncomputable def condKLDivXGivenY [Fintype X] [Fintype Y] (P Q : X × Y → ℝ) : ℝ :=
  ∑ y : Y, marginalY P y * discreteKLDiv (condXGivenY P y) (condXGivenY Q y)

lemma condKLDivXGivenY_def [Fintype X] [Fintype Y] (P Q : X × Y → ℝ) :
    condKLDivXGivenY P Q =
      ∑ y : Y, marginalY P y * discreteKLDiv (condXGivenY P y) (condXGivenY Q y) := by rfl

/-- Chain rule for the discrete KL divergence on a finite product space $\mathcal{X} \times
\mathcal{Y}$ with respect to the $\mathcal{X}$-marginal: for nonnegative $P, Q$ with
$\mathrm{supp}(P) \subseteq \mathrm{supp}(Q)$,
$D_{\mathrm{KL}}(P, Q) = D_{\mathrm{KL}}(P_{\mathcal{X}}, Q_{\mathcal{X}}) +
D_{\mathrm{KL}}(P[y|x], Q[y|x] \mid P_{\mathcal{X}})$. -/
theorem discreteKLDiv_chain_rule_X [Fintype X] [Fintype Y] {P Q : X × Y → ℝ}
    (hP : ∀ p, 0 ≤ P p) (hQ : ∀ p, 0 ≤ Q p) (hsupp : suppDist P ⊆ suppDist Q) :
    discreteKLDiv P Q =
      discreteKLDiv (marginalX P) (marginalX Q) + condKLDivYGivenX P Q := by
  unfold condKLDivYGivenX
  simp_rw [discreteKLDiv_eq_sum]
  rw [Fintype.sum_prod_type, ← sum_add_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases hPx : marginalX P x = 0
  · have hPxy : ∀ y : Y, P (x, y) = 0 := fun y ↦ by
      have hle : P (x, y) ≤ marginalX P x := by
        rw [marginalX_apply]
        exact single_le_sum (fun y' _ ↦ hP (x, y')) (mem_univ y)
      exact le_antisymm (hPx ▸ hle) (hP (x, y))
    simp [hPxy]
  · have hPx_nonneg : 0 ≤ marginalX P x := by
      rw [marginalX_apply]
      exact sum_nonneg fun y _ ↦ hP (x, y)
    have hPx_pos : 0 < marginalX P x := lt_of_le_of_ne hPx_nonneg (Ne.symm hPx)
    have hQx_pos : 0 < marginalX Q x := by
      have hex : ∃ y : Y, 0 < P (x, y) := by
        by_contra! hle
        have hsum_le : marginalX P x ≤ 0 := by
          rw [marginalX_apply]
          exact sum_nonpos fun y _ ↦ hle y
        exact hsum_le.not_gt hPx_pos
      obtain ⟨y, hy⟩ := hex
      have hQy : 0 < Q (x, y) :=
        (mem_suppDist_iff Q (x, y)).mp (hsupp ((mem_suppDist_iff P (x, y)).mpr hy))
      rw [marginalX_apply]
      exact sum_pos' (fun y' _ ↦ hQ (x, y')) ⟨y, mem_univ y, hQy⟩
    have hfirst : marginalX P x * Real.log (marginalX P x / marginalX Q x) =
        ∑ y : Y, P (x, y) * Real.log (marginalX P x / marginalX Q x) := by
      rw [← sum_mul, ← marginalX_apply]
    rw [mul_sum, hfirst, ← sum_add_distrib]
    refine sum_congr rfl fun y _ ↦ ?_
    simp only [condYGivenX_apply]
    rw [← mul_assoc, mul_div_cancel₀ _ hPx]
    by_cases hPxy0 : P (x, y) = 0
    · simp [hPxy0]
    · have hPxy_pos : 0 < P (x, y) := lt_of_le_of_ne (hP (x, y)) (Ne.symm hPxy0)
      have hQxy_pos : 0 < Q (x, y) :=
        (mem_suppDist_iff Q (x, y)).mp (hsupp ((mem_suppDist_iff P (x, y)).mpr hPxy_pos))
      have hdiv : P (x, y) / Q (x, y) =
          (marginalX P x / marginalX Q x) *
            ((P (x, y) / marginalX P x) / (Q (x, y) / marginalX Q x)) := by
        field_simp [hPx_pos.ne', hQx_pos.ne', hQxy_pos.ne']
      rw [hdiv, Real.log_mul (div_pos hPx_pos hQx_pos).ne'
        (div_pos (div_pos hPxy_pos hPx_pos) (div_pos hQxy_pos hQx_pos)).ne', mul_add]

/-- Chain rule for the discrete KL divergence on a finite product space $\mathcal{X} \times
\mathcal{Y}$ with respect to the $\mathcal{Y}$-marginal: for nonnegative $P, Q$ with
$\mathrm{supp}(P) \subseteq \mathrm{supp}(Q)$,
$D_{\mathrm{KL}}(P, Q) = D_{\mathrm{KL}}(P_{\mathcal{Y}}, Q_{\mathcal{Y}}) +
D_{\mathrm{KL}}(P[x|y], Q[x|y] \mid P_{\mathcal{Y}})$. -/
theorem discreteKLDiv_chain_rule_Y [Fintype X] [Fintype Y] {P Q : X × Y → ℝ}
    (hP : ∀ p, 0 ≤ P p) (hQ : ∀ p, 0 ≤ Q p) (hsupp : suppDist P ⊆ suppDist Q) :
    discreteKLDiv P Q =
      discreteKLDiv (marginalY P) (marginalY Q) + condKLDivXGivenY P Q := by
  unfold condKLDivXGivenY
  simp_rw [discreteKLDiv_eq_sum]
  rw [Fintype.sum_prod_type_right, ← sum_add_distrib]
  refine sum_congr rfl fun y _ ↦ ?_
  by_cases hPy : marginalY P y = 0
  · have hPxy : ∀ x : X, P (x, y) = 0 := fun x ↦ by
      have hle : P (x, y) ≤ marginalY P y := by
        rw [marginalY_apply]
        exact single_le_sum (fun x' _ ↦ hP (x', y)) (mem_univ x)
      exact le_antisymm (hPy ▸ hle) (hP (x, y))
    simp [hPxy]
  · have hPy_nonneg : 0 ≤ marginalY P y := by
      rw [marginalY_apply]
      exact sum_nonneg fun x _ ↦ hP (x, y)
    have hPy_pos : 0 < marginalY P y := lt_of_le_of_ne hPy_nonneg (Ne.symm hPy)
    have hQy_pos : 0 < marginalY Q y := by
      have hex : ∃ x : X, 0 < P (x, y) := by
        by_contra! hle
        have hsum_le : marginalY P y ≤ 0 := by
          rw [marginalY_apply]
          exact sum_nonpos fun x _ ↦ hle x
        exact hsum_le.not_gt hPy_pos
      obtain ⟨x, hx⟩ := hex
      have hQx : 0 < Q (x, y) :=
        (mem_suppDist_iff Q (x, y)).mp (hsupp ((mem_suppDist_iff P (x, y)).mpr hx))
      rw [marginalY_apply]
      exact sum_pos' (fun x' _ ↦ hQ (x', y)) ⟨x, mem_univ x, hQx⟩
    have hfirst : marginalY P y * Real.log (marginalY P y / marginalY Q y) =
        ∑ x : X, P (x, y) * Real.log (marginalY P y / marginalY Q y) := by
      rw [← sum_mul, ← marginalY_apply]
    rw [mul_sum, hfirst, ← sum_add_distrib]
    refine sum_congr rfl fun x _ ↦ ?_
    simp only [condXGivenY_apply]
    rw [← mul_assoc, mul_div_cancel₀ _ hPy]
    by_cases hPxy0 : P (x, y) = 0
    · simp [hPxy0]
    · have hPxy_pos : 0 < P (x, y) := lt_of_le_of_ne (hP (x, y)) (Ne.symm hPxy0)
      have hQxy_pos : 0 < Q (x, y) :=
        (mem_suppDist_iff Q (x, y)).mp (hsupp ((mem_suppDist_iff P (x, y)).mpr hPxy_pos))
      have hdiv : P (x, y) / Q (x, y) =
          (marginalY P y / marginalY Q y) *
            ((P (x, y) / marginalY P y) / (Q (x, y) / marginalY Q y)) := by
        field_simp [hPy_pos.ne', hQy_pos.ne', hQxy_pos.ne']
      rw [hdiv, Real.log_mul (div_pos hPy_pos hQy_pos).ne'
        (div_pos (div_pos hPxy_pos hPy_pos) (div_pos hQxy_pos hQy_pos)).ne', mul_add]

end Papers.arxiv_2410_12721
