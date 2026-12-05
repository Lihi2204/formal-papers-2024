/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Gao, Suyun Jiang, Hong Liu and Maya
   Sankar, "Generalized Ramsey--Tur\'an density for cliques", arXiv:2403.12919 (v1),
   https://arxiv.org/abs/2403.12919v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Sphere.CapMeasure
public import PaperLib.MeasureTheory.Group.SpecialOrthogonal
public import Papers.arxiv_2403_12919.Defs

import PaperLib.Geometry.Sphere.Covering
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Finset.Card
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance

/-!
# Bollobás–Erdős Sphere Graphs and Deterministic Blowup Properties

Formalization of the Bollobás–Erdős preliminaries in Section 2.2 of Gao–Jiang–Liu–Sankar,
*Generalized Ramsey–Turán density for cliques*: the Bollobás–Erdős sphere graph
$\mathrm{BE}(X,Y)$ and its four quantitative properties (Lemma `\ref{lem:BE}`), random
$SO(h)$-rotation laws, deterministic $K_3$-free and $K_4$-free edge-density upper bounds, and
the deterministic weighted-graph blowup graph `RamseyTuran.blowupGraph` with its
$K_t$-freeness, independence-number, and partwise edge-density bounds.

## Main declarations

- **Bollobás–Erdős graphs and Lemma `\ref{lem:BE}`**: `RamseyTuran.bollobasErdosPartGraph`,
  `RamseyTuran.bollobasErdosGraph`, `RamseyTuran.bollobasErdos_sphere_dist_lt_ge`,
  `RamseyTuran.bollobasErdos_prob_dist_lt_ge`,
  `RamseyTuran.bollobasErdosPartGraph_cliqueFree_three_of_lt`,
  `RamseyTuran.bollobasErdosPartGraph_cliqueFree_three`,
  `RamseyTuran.bollobasErdosGraph_cliqueFree_four_of_lt`,
  `RamseyTuran.bollobasErdosGraph_cliqueFree_four`,
  `RamseyTuran.exists_bollobasErdosPart_indepNum_le`.
- **Random $SO(h)$ rotations and deterministic density bounds**:
  `RamseyTuran.map_actSphere_haarProbMeasure`,
  `RamseyTuran.haarProbMeasure_actSphere_dist_lt_ge`,
  `RamseyTuran.edgeDensity_self_le_of_cliqueFree_three`,
  `RamseyTuran.edgeDensity_le_of_cliqueFree_four`.
- **Deterministic blowup construction**: `RamseyTuran.OrdPair`, `RamseyTuran.getRot`,
  `RamseyTuran.partSet`, `RamseyTuran.blowupGraph`, `RamseyTuran.blowupGraph_indepNum_le`,
  `RamseyTuran.blowupGraph_cliqueFree`, `RamseyTuran.blowupGraph_edgeDensity_one`,
  `RamseyTuran.blowupGraph_edgeDensity_self_le`, `RamseyTuran.blowupGraph_edgeDensity_half_le`.

## Source correspondence

Corresponds to `main.tex`, Section 2.2 (lines 842–870, and the
deterministic blowup construction used in lines 875–886):
- Bollobás–Erdős construction (lines 846–850): `RamseyTuran.bollobasErdosPartGraph`,
  `RamseyTuran.bollobasErdosGraph`.
- Lemma `\ref{lem:BE}` (lines 855–867):
  - Part (1): `RamseyTuran.bollobasErdos_prob_dist_lt_ge`.
  - Part (2): `RamseyTuran.bollobasErdosPartGraph_cliqueFree_three`.
  - Part (3): `RamseyTuran.bollobasErdosGraph_cliqueFree_four`.
  - Part (4): `RamseyTuran.exists_bollobasErdosPart_indepNum_le`.
- Deterministic blowup construction and structural bounds (lines 878–886):
  `RamseyTuran.blowupGraph`, `RamseyTuran.blowupGraph_indepNum_le`,
  `RamseyTuran.blowupGraph_cliqueFree`.
-/

@[expose] public section

open Finset Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2403_12919

namespace RamseyTuran

private abbrev Euc (h : ℕ) := EuclideanSpace ℝ (Fin h)
private noncomputable abbrev Sph (h : ℕ) := sphere (0 : Euc h) 1
private abbrev SOH (h : ℕ) := Matrix.specialOrthogonalGroup (Fin h) ℝ
private noncomputable abbrev haarSO (h : ℕ) := Matrix.SpecialOrthogonalGroup.haarProbMeasure h
private noncomputable abbrev rotS {h : ℕ} (g : SOH h) (x : Sph h) : Sph h :=
  Matrix.SpecialOrthogonalGroup.actSphere g x

private lemma nontrivial_euc {h : ℕ} (hh : 1 ≤ h) : Nontrivial (Euc h) :=
  Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)

/-! ### 1. Bollobás–Erdős Graph $\mathrm{BE}(X, Y)$ and Lemma `\ref{lem:BE}` -/

section BollobasErdos

/-- The induced graph $G[X]$ on a point configuration $X : \iota \to \mathbb{S}^{h-1}$ in the
Bollobás–Erdős construction with threshold parameter $\mu$: distinct vertices $i, i'$ are adjacent
when $\|X_i - X_{i'}\| > 2 - \mu$. -/
def bollobasErdosPartGraph {ι : Type*} {h : ℕ}
    (X : ι → sphere (0 : EuclideanSpace ℝ (Fin h)) 1) (μ : ℝ) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ 2 - μ < ‖(X i : EuclideanSpace ℝ (Fin h)) - (X j : EuclideanSpace ℝ (Fin h))‖
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa [norm_sub_rev] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
lemma bollobasErdosPartGraph_adj {ι : Type*} {h : ℕ}
    (X : ι → sphere (0 : EuclideanSpace ℝ (Fin h)) 1) (μ : ℝ) {i j : ι} :
    (bollobasErdosPartGraph X μ).Adj i j ↔
      i ≠ j ∧ 2 - μ < ‖(X i : EuclideanSpace ℝ (Fin h)) - (X j : EuclideanSpace ℝ (Fin h))‖ :=
  Iff.rfl

/-- The Bollobás–Erdős graph $\mathrm{BE}(X, Y)$ on the disjoint union $\iota \oplus \kappa$ of
two point sets $X, Y$ on the unit sphere $\mathbb{S}^{h-1} \subset \mathbb{R}^h$ with parameter
$\mu$: cross-edges join pairs at distance $< \sqrt{2} - \mu$ and within-part edges join distinct
pairs at distance $> 2 - \mu$. -/
def bollobasErdosGraph {ι κ : Type*} {h : ℕ}
    (X : ι → sphere (0 : EuclideanSpace ℝ (Fin h)) 1)
    (Y : κ → sphere (0 : EuclideanSpace ℝ (Fin h)) 1) (μ : ℝ) : SimpleGraph (ι ⊕ κ) where
  Adj u v := match u, v with
    | Sum.inl i, Sum.inl i' =>
        i ≠ i' ∧ 2 - μ < ‖(X i : EuclideanSpace ℝ (Fin h)) - (X i' : EuclideanSpace ℝ (Fin h))‖
    | Sum.inr j, Sum.inr j' =>
        j ≠ j' ∧ 2 - μ < ‖(Y j : EuclideanSpace ℝ (Fin h)) - (Y j' : EuclideanSpace ℝ (Fin h))‖
    | Sum.inl i, Sum.inr j =>
        ‖(X i : EuclideanSpace ℝ (Fin h)) - (Y j : EuclideanSpace ℝ (Fin h))‖ < Real.sqrt 2 - μ
    | Sum.inr j, Sum.inl i =>
        ‖(X i : EuclideanSpace ℝ (Fin h)) - (Y j : EuclideanSpace ℝ (Fin h))‖ < Real.sqrt 2 - μ
  symm := ⟨fun u v h ↦ by
    cases u <;> cases v <;>
      first | exact h | exact ⟨h.1.symm, by simpa [norm_sub_rev] using h.2⟩⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact h.1 rfl⟩

@[simp]
lemma bollobasErdosGraph_adj_inl_inl {ι κ : Type*} {h : ℕ}
    (X : ι → sphere (0 : EuclideanSpace ℝ (Fin h)) 1)
    (Y : κ → sphere (0 : EuclideanSpace ℝ (Fin h)) 1) (μ : ℝ) (i i' : ι) :
    (bollobasErdosGraph X Y μ).Adj (Sum.inl i) (Sum.inl i') ↔
      i ≠ i' ∧ 2 - μ < ‖(X i : EuclideanSpace ℝ (Fin h)) - (X i' : EuclideanSpace ℝ (Fin h))‖ :=
  Iff.rfl

@[simp]
lemma bollobasErdosGraph_adj_inr_inr {ι κ : Type*} {h : ℕ}
    (X : ι → sphere (0 : EuclideanSpace ℝ (Fin h)) 1)
    (Y : κ → sphere (0 : EuclideanSpace ℝ (Fin h)) 1) (μ : ℝ) (j j' : κ) :
    (bollobasErdosGraph X Y μ).Adj (Sum.inr j) (Sum.inr j') ↔
      j ≠ j' ∧ 2 - μ < ‖(Y j : EuclideanSpace ℝ (Fin h)) - (Y j' : EuclideanSpace ℝ (Fin h))‖ :=
  Iff.rfl

@[simp]
lemma bollobasErdosGraph_adj_inl_inr {ι κ : Type*} {h : ℕ}
    (X : ι → sphere (0 : EuclideanSpace ℝ (Fin h)) 1)
    (Y : κ → sphere (0 : EuclideanSpace ℝ (Fin h)) 1) (μ : ℝ) (i : ι) (j : κ) :
    (bollobasErdosGraph X Y μ).Adj (Sum.inl i) (Sum.inr j) ↔
      ‖(X i : EuclideanSpace ℝ (Fin h)) - (Y j : EuclideanSpace ℝ (Fin h))‖ < Real.sqrt 2 - μ :=
  Iff.rfl

@[simp]
lemma bollobasErdosGraph_adj_inr_inl {ι κ : Type*} {h : ℕ}
    (X : ι → sphere (0 : EuclideanSpace ℝ (Fin h)) 1)
    (Y : κ → sphere (0 : EuclideanSpace ℝ (Fin h)) 1) (μ : ℝ) (j : κ) (i : ι) :
    (bollobasErdosGraph X Y μ).Adj (Sum.inr j) (Sum.inl i) ↔
      ‖(X i : EuclideanSpace ℝ (Fin h)) - (Y j : EuclideanSpace ℝ (Fin h))‖ < Real.sqrt 2 - μ :=
  Iff.rfl

private lemma sqrt_div_pi_mul_div_sqrt_le {h : ℕ} (hh : 16 ≤ h) {ε : ℝ} (hε : 0 < ε) :
    Real.sqrt ((h : ℝ) / Real.pi) * (ε / Real.sqrt (h : ℝ)) ≤ Real.sqrt 2 * ε := by
  have hh_pos : (0 : ℝ) < h := by exact_mod_cast (by omega : 0 < h)
  have hspi : 1 ≤ Real.sqrt Real.pi :=
    (Real.le_sqrt (by norm_num) Real.pi_pos.le).mpr (by linarith [Real.pi_gt_three])
  have hs2 : 1 ≤ Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  rw [Real.sqrt_div hh_pos.le, show Real.sqrt (h : ℝ) / Real.sqrt Real.pi *
      (ε / Real.sqrt (h : ℝ)) = ε / Real.sqrt Real.pi by
    field_simp [(Real.sqrt_pos.mpr hh_pos).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']]
  have hle : ε / Real.sqrt Real.pi ≤ ε := by
    simpa using div_le_div_of_nonneg_left hε.le zero_lt_one hspi
  nlinarith

/-- Single-point chordal-distance lower bound on $\mathbb{S}^{h-1}$ for $h \ge 16$ and
$\mu = \varepsilon / \sqrt{h}$. -/
theorem bollobasErdos_sphere_dist_lt_ge {h : ℕ} (hh : 16 ≤ h) {ε : ℝ} (hε : 0 < ε)
    (y : sphere (0 : EuclideanSpace ℝ (Fin h)) 1) :
    1 / 2 - Real.sqrt 2 * ε ≤
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin h))
        {x : sphere (0 : EuclideanSpace ℝ (Fin h)) 1 |
          ‖(x : EuclideanSpace ℝ (Fin h)) - (y : EuclideanSpace ℝ (Fin h))‖ <
            Real.sqrt 2 - ε / Real.sqrt (h : ℝ)}).toReal := by
  have hlow := TauCeti.Probability.uniformSphereMeasure_dist_lt_ge (E := Euc h)
    (by rw [finrank_euclideanSpace_fin]; omega) y (show 0 ≤ ε / Real.sqrt (h : ℝ) by positivity)
  rw [finrank_euclideanSpace_fin] at hlow; linarith [sqrt_div_pi_mul_div_sqrt_le hh hε]

/-- Spherical-pair chordal-distance lower bound: for independent uniform points
$x, y \in \mathbb{S}^{h-1}$ with $h \ge 16$ and $\mu = \varepsilon / \sqrt{h}$,
$\Pr[\|x - y\| < \sqrt{2} - \mu] \ge \frac{1}{2} - \sqrt{2}\,\varepsilon$. -/
theorem bollobasErdos_prob_dist_lt_ge {h : ℕ} (hh : 16 ≤ h) {ε : ℝ} (hε : 0 < ε) :
    let E := EuclideanSpace ℝ (Fin h)
    let σ := TauCeti.Probability.uniformSphereMeasure E
    1 / 2 - Real.sqrt 2 * ε ≤
      ((σ.prod σ) {p : sphere (0 : E) 1 × sphere (0 : E) 1 |
        ‖(p.1 : E) - (p.2 : E)‖ < Real.sqrt 2 - ε / Real.sqrt (h : ℝ)}).toReal := by
  intro E σ
  have hlow := TauCeti.Probability.uniformSphereMeasure_prod_dist_lt_ge (E := E)
    (by rw [finrank_euclideanSpace_fin]; omega) (show 0 ≤ ε / Real.sqrt (h : ℝ) by positivity)
  rw [finrank_euclideanSpace_fin] at hlow; linarith [sqrt_div_pi_mul_div_sqrt_le hh hε]

private lemma mu_lt_quarter {h : ℕ} (hh : 16 ≤ h) {ε : ℝ} (hε1 : ε < 1) :
    ε / Real.sqrt (h : ℝ) < 1 / 4 := by
  have h4 : (4 : ℝ) ≤ Real.sqrt (h : ℝ) :=
    (Real.le_sqrt (by norm_num) (Nat.cast_nonneg h)).mpr (by exact_mod_cast hh)
  rw [div_lt_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 4)]; linarith

/-- For any $\mu < 1/4$, the within-part Bollobás–Erdős graph $G[X]$ is $K_3$-free. -/
theorem bollobasErdosPartGraph_cliqueFree_three_of_lt {ι : Type*} {h : ℕ}
    (X : ι → sphere (0 : EuclideanSpace ℝ (Fin h)) 1) {μ : ℝ} (hμ : μ < 1 / 4) :
    (bollobasErdosPartGraph X μ).CliqueFree 3 := by
  classical
  intro t ht
  rcases card_eq_three.mp ht.card_eq with ⟨a, b, c, hab, hac, hbc, rfl⟩
  have hpair : ∀ u v : Sph h, 2 - μ < ‖(u : Euc h) - (v : Euc h)‖ →
      2 * ⟪(u : Euc h), (v : Euc h)⟫_ℝ < -1 := fun u v huv ↦ by
    have hsq := (sq_lt_sq₀ (by linarith) (norm_nonneg _)).mpr huv
    rw [norm_sub_sq_real, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere] at hsq; nlinarith
  have hxy := hpair (X a) (X b) (ht.isClique (by simp) (by simp) hab).2
  have hxz := hpair (X a) (X c) (ht.isClique (by simp) (by simp) hac).2
  have hyz := hpair (X b) (X c) (ht.isClique (by simp) (by simp) hbc).2
  have hsum : 0 ≤ ‖(X a : Euc h) + (X b : Euc h) + (X c : Euc h)‖ ^ 2 := sq_nonneg _
  rw [norm_add_sq_real, norm_add_sq_real, inner_add_left,
    norm_eq_of_mem_sphere (X a), norm_eq_of_mem_sphere (X b), norm_eq_of_mem_sphere (X c)] at hsum
  linarith

/-- Within-part triangle-freeness: for $\varepsilon < 1$, $h \ge 16$, and
$\mu = \varepsilon / \sqrt{h}$, the within-part Bollobás–Erdős graph $G[X]$ is $K_3$-free. -/
theorem bollobasErdosPartGraph_cliqueFree_three {ι : Type*} {h : ℕ} (hh : 16 ≤ h)
    {ε : ℝ} (hε1 : ε < 1) (X : ι → sphere (0 : EuclideanSpace ℝ (Fin h)) 1) :
    (bollobasErdosPartGraph X (ε / Real.sqrt (h : ℝ))).CliqueFree 3 :=
  bollobasErdosPartGraph_cliqueFree_three_of_lt X (mu_lt_quarter hh hε1)

/-- For any $0 < \mu < 1/4$, the Bollobás–Erdős graph $\mathrm{BE}(X, Y)$ is $K_4$-free. -/
theorem bollobasErdosGraph_cliqueFree_four_of_lt {ι κ : Type*} {h : ℕ}
    (X : ι → sphere (0 : EuclideanSpace ℝ (Fin h)) 1)
    (Y : κ → sphere (0 : EuclideanSpace ℝ (Fin h)) 1)
    {μ : ℝ} (hμ0 : 0 < μ) (hμ : μ < 1 / 4) :
    (bollobasErdosGraph X Y μ).CliqueFree 4 := by
  classical
  intro t ht
  let A : Finset ι := t.preimage Sum.inl Sum.inl_injective.injOn
  let B : Finset κ := t.preimage Sum.inr Sum.inr_injective.injOn
  have hA_le : A.card ≤ 2 := by
    by_contra hgt; push Not at hgt
    obtain ⟨A', hsub, hcard⟩ := exists_subset_card_eq hgt
    refine bollobasErdosPartGraph_cliqueFree_three_of_lt X hμ A' ⟨fun i hi i' hi' hii' ↦ ?_, hcard⟩
    exact (bollobasErdosGraph_adj_inl_inl X Y μ i i').mp <|
      ht.isClique (Finset.mem_preimage.mp (hsub hi)) (Finset.mem_preimage.mp (hsub hi'))
        (fun h ↦ hii' (Sum.inl.inj h))
  have hB_le : B.card ≤ 2 := by
    by_contra hgt; push Not at hgt
    obtain ⟨B', hsub, hcard⟩ := exists_subset_card_eq hgt
    refine bollobasErdosPartGraph_cliqueFree_three_of_lt Y hμ B' ⟨fun j hj j' hj' hjj' ↦ ?_, hcard⟩
    exact (bollobasErdosGraph_adj_inr_inr X Y μ j j').mp <|
      ht.isClique (Finset.mem_preimage.mp (hsub hj)) (Finset.mem_preimage.mp (hsub hj'))
        (fun h ↦ hjj' (Sum.inr.inj h))
  have hsum_card : A.card + B.card = 4 := by
    have hdisj : Disjoint (A.image Sum.inl) (B.image Sum.inr) :=
      disjoint_left.mpr fun _ hu hv ↦ by
        rcases mem_image.mp hu with ⟨_, _, rfl⟩
        rcases mem_image.mp hv with ⟨_, _, h⟩; exact nomatch h
    have hunion : A.image Sum.inl ∪ B.image Sum.inr = t := by ext u; cases u <;> simp [A, B]
    rw [← ht.card_eq, ← hunion, card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ Sum.inr_injective]
  rcases card_eq_two.mp (show A.card = 2 by omega) with ⟨i₁, i₂, hi₁₂, hAeq⟩
  rcases card_eq_two.mp (show B.card = 2 by omega) with ⟨j₁, j₂, hj₁₂, hBeq⟩
  have hi₁ : Sum.inl i₁ ∈ t := mem_preimage.mp (hAeq ▸ mem_insert_self i₁ {i₂})
  have hi₂ : Sum.inl i₂ ∈ t := mem_preimage.mp (hAeq ▸ Finset.mem_insert_of_mem (by simp))
  have hj₁ : Sum.inr j₁ ∈ t := mem_preimage.mp (hBeq ▸ mem_insert_self j₁ {j₂})
  have hj₂ : Sum.inr j₂ ∈ t := mem_preimage.mp (hBeq ▸ Finset.mem_insert_of_mem (by simp))
  have hsum_sq : ∀ u v : Sph h, 2 - μ < ‖(u : Euc h) - (v : Euc h)‖ →
      ‖(u : Euc h) + (v : Euc h)‖ ^ 2 < 4 * μ - μ ^ 2 := fun u v huv ↦ by
    have hsq := (sq_lt_sq₀ (by linarith) (norm_nonneg _)).mpr huv
    have hpar : ‖(u : Euc h) + (v : Euc h)‖ ^ 2 + ‖(u : Euc h) - (v : Euc h)‖ ^ 2 = 4 := by
      rw [norm_add_sq_real, norm_sub_sq_real, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere]; ring
    nlinarith
  have hxsum := hsum_sq (X i₁) (X i₂)
    ((bollobasErdosGraph_adj_inl_inl X Y μ i₁ i₂).mp
      (ht.isClique hi₁ hi₂ (fun h ↦ hi₁₂ (Sum.inl.inj h)))).2
  have hysum := hsum_sq (Y j₁) (Y j₂)
    ((bollobasErdosGraph_adj_inr_inr X Y μ j₁ j₂).mp
      (ht.isClique hj₁ hj₂ (fun h ↦ hj₁₂ (Sum.inr.inj h)))).2
  have hcs : ⟪(X i₁ : Euc h) + (X i₂ : Euc h), (Y j₁ : Euc h) + (Y j₂ : Euc h)⟫_ℝ <
      4 * μ - μ ^ 2 := by
    have hsq : (‖(X i₁ : Euc h) + (X i₂ : Euc h)‖ * ‖(Y j₁ : Euc h) + (Y j₂ : Euc h)‖) ^ 2 <
        (4 * μ - μ ^ 2) ^ 2 := by
      rw [mul_pow, sq (4 * μ - μ ^ 2)]
      exact mul_lt_mul'' hxsum hysum (sq_nonneg _) (sq_nonneg _)
    exact lt_of_le_of_lt (real_inner_le_norm _ _)
      ((sq_lt_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by nlinarith)).mp hsq)
  have hsqrt2_gt : (1.4 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hcross : ∀ u v : Sph h, ‖(u : Euc h) - (v : Euc h)‖ < Real.sqrt 2 - μ →
      2 * Real.sqrt 2 * μ - μ ^ 2 < 2 * ⟪(u : Euc h), (v : Euc h)⟫_ℝ := fun u v huv ↦ by
    have hsq := (sq_lt_sq₀ (norm_nonneg _) (by linarith)).mpr huv
    rw [norm_sub_sq_real, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere] at hsq
    have : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num); nlinarith
  have h11 := hcross (X i₁) (Y j₁) (ht.isClique hi₁ hj₁ Sum.inl_ne_inr)
  have h12 := hcross (X i₁) (Y j₂) (ht.isClique hi₁ hj₂ Sum.inl_ne_inr)
  have h21 := hcross (X i₂) (Y j₁) (ht.isClique hi₂ hj₁ Sum.inl_ne_inr)
  have h22 := hcross (X i₂) (Y j₂) (ht.isClique hi₂ hj₂ Sum.inl_ne_inr)
  have hexp : ⟪(X i₁ : Euc h) + (X i₂ : Euc h), (Y j₁ : Euc h) + (Y j₂ : Euc h)⟫_ℝ =
      ⟪(X i₁ : Euc h), (Y j₁ : Euc h)⟫_ℝ + ⟪(X i₁ : Euc h), (Y j₂ : Euc h)⟫_ℝ +
      ⟪(X i₂ : Euc h), (Y j₁ : Euc h)⟫_ℝ + ⟪(X i₂ : Euc h), (Y j₂ : Euc h)⟫_ℝ := by
    rw [inner_add_left, inner_add_right, inner_add_right]; ring
  nlinarith

/-- $K_4$-freeness of the Bollobás–Erdős graph: for $0 < \varepsilon < 1$, $h \ge 16$, and
$\mu = \varepsilon / \sqrt{h}$, the Bollobás–Erdős graph $\mathrm{BE}(X, Y)$ is $K_4$-free. -/
theorem bollobasErdosGraph_cliqueFree_four {ι κ : Type*} {h : ℕ} (hh : 16 ≤ h)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (X : ι → sphere (0 : EuclideanSpace ℝ (Fin h)) 1)
    (Y : κ → sphere (0 : EuclideanSpace ℝ (Fin h)) 1) :
    (bollobasErdosGraph X Y (ε / Real.sqrt (h : ℝ))).CliqueFree 4 :=
  bollobasErdosGraph_cliqueFree_four_of_lt X Y (by positivity) (mu_lt_quarter hh hε1)

private lemma measure_pi_not_injective_eq_zero {h n : ℕ} (hh : 2 ≤ h) :
    (Measure.pi (fun _ : Fin n ↦ TauCeti.Probability.uniformSphereMeasure (Euc h)))
      {X : Fin n → Sph h | ¬ Function.Injective X} = 0 := by
  have : Nontrivial (Euc h) := nontrivial_euc (by omega)
  let σ := TauCeti.Probability.uniformSphereMeasure (Euc h)
  have hd : 2 ≤ Module.finrank ℝ (Euc h) := by rw [finrank_euclideanSpace_fin]; exact hh
  have hsub : {X : Fin n → Sph h | ¬ Function.Injective X} ⊆
      ⋃ i : Fin n, ⋃ j ∈ univ.erase i, {X : Fin n → Sph h | X i = X j} := fun X hX ↦ by
    simp only [mem_ofPred_eq, Function.Injective, not_forall] at hX
    rcases hX with ⟨i, j, hij, hne⟩
    exact mem_iUnion.mpr ⟨i, mem_iUnion₂.mpr ⟨j, mem_erase.mpr ⟨Ne.symm hne, mem_univ j⟩, hij⟩⟩
  refine measure_mono_null hsub (measure_iUnion_null fun i ↦
    (measure_biUnion_null_iff (countable_toSet _)).mpr fun j hj ↦ ?_)
  let P := Measure.pi (fun _ : Fin n ↦ σ)
  have hind : IndepFun (fun X : Fin n → Sph h ↦ X i) (fun X ↦ X j) P :=
    (iIndepFun_pi (μ := fun _ : Fin n ↦ σ) (X := fun _ ↦ id)
      (fun _ ↦ aemeasurable_id)).indepFun (Ne.symm (mem_erase.mp hj).1)
  have hmap : P.map (fun X : Fin n → Sph h ↦ (X i, X j)) = σ.prod σ := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
      (measurable_pi_apply j).aemeasurable).mp hind,
      (measurePreserving_eval (fun _ : Fin n ↦ σ) i).map_eq,
      (measurePreserving_eval (fun _ : Fin n ↦ σ) j).map_eq]
  have hD : MeasurableSet ({p : Sph h × Sph h | p.1 = p.2}) := isClosed_diagonal.measurableSet
  change P ((fun X : Fin n → Sph h ↦ (X i, X j)) ⁻¹' {p | p.1 = p.2}) = 0
  rw [← Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) hD, hmap,
    Measure.prod_apply_symm hD]
  exact (lintegral_eq_zero_iff (measurable_measure_prodMk_right hD)).mpr
    (ae_of_all _ (TauCeti.Probability.uniformSphereMeasure_singleton hd))

private lemma chebyshev_count_gt_le {h n : ℕ} (hh : 1 ≤ h) (hn : 0 < n)
    {A : Set (Sph h)} (hA : MeasurableSet A) [DecidablePred (· ∈ A)]
    {q η : ℝ} (hη : 0 < η)
    (hAq : (TauCeti.Probability.uniformSphereMeasure (Euc h) A).toReal ≤ q) :
    (Measure.pi (fun _ : Fin n ↦ TauCeti.Probability.uniformSphereMeasure (Euc h)))
      {X : Fin n → Sph h |
        (n : ℝ) * (q + η) < ((univ.filter (fun i : Fin n ↦ X i ∈ A)).card : ℝ)} ≤
      ENNReal.ofReal (1 / ((n : ℝ) * η ^ 2)) := by
  have : Nontrivial (Euc h) := nontrivial_euc hh
  let σ := TauCeti.Probability.uniformSphereMeasure (Euc h)
  let P := Measure.pi (fun _ : Fin n ↦ σ)
  let f : Sph h → ℝ := A.indicator 1
  have hf_meas : Measurable f := measurable_const.indicator hA
  have hf_bdd : ∀ x, f x ∈ Icc (0 : ℝ) 1 := fun x ↦ by by_cases hx : x ∈ A <;> simp [f, hx]
  have hf_lp : MemLp f 2 σ :=
    memLp_of_bounded (ae_of_all σ hf_bdd) hf_meas.aestronglyMeasurable 2
  have hf_int : ∫ x, f x ∂σ = (σ A).toReal := by
    simpa [f, Measure.real] using integral_indicator_one hA
  have hf_var : variance f σ ≤ 1 := by
    have hbd := variance_le_sub_mul_sub (ae_of_all σ hf_bdd) hf_meas.aemeasurable
    have hnn : 0 ≤ ∫ x, f x ∂σ := hf_int ▸ ENNReal.toReal_nonneg
    have hle1 : ∫ x, f x ∂σ ≤ 1 :=
      hf_int ▸ ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
    nlinarith
  let Z : (Fin n → Sph h) → ℝ := ∑ i : Fin n, fun X ↦ f (X i)
  have hZ_eq : ∀ X, Z X = ((univ.filter (fun i : Fin n ↦ X i ∈ A)).card : ℝ) := fun X ↦ by
    simp only [Z, Finset.sum_apply, f, Set.indicator, Pi.one_apply, Finset.sum_boole]
  have hZ_lp : MemLp Z 2 P := memLp_finsetSum' univ fun i _ ↦
    hf_lp.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n ↦ σ) i)
  have hZ_int : ∫ X, Z X ∂P = (n : ℝ) * (σ A).toReal := by
    have hint : ∀ i : Fin n, Integrable (fun X : Fin n → Sph h ↦ f (X i)) P := fun i ↦
      (hf_lp.comp_measurePreserving
        (measurePreserving_eval (fun _ : Fin n ↦ σ) i)).integrable one_le_two
    calc ∫ X, Z X ∂P = ∑ i : Fin n, ∫ X, f (X i) ∂P := by
          simpa [Z] using integral_finsetSum univ (fun i _ ↦ hint i)
      _ = ∑ _i : Fin n, ∫ x, f x ∂σ := sum_congr rfl fun i _ ↦ by
          rw [← (measurePreserving_eval (fun _ : Fin n ↦ σ) i).map_eq,
            integral_map (measurable_pi_apply i).aemeasurable hf_meas.aestronglyMeasurable]
      _ = (n : ℝ) * (σ A).toReal := by simp [hf_int]
  have hZ_var : variance Z P ≤ (n : ℝ) := by
    rw [variance_sum_pi (μ := fun _ : Fin n ↦ σ) (X := fun _ ↦ f) (fun _ ↦ hf_lp)]
    exact (sum_le_sum fun _ _ ↦ hf_var).trans (by simp)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsub : {X : Fin n → Sph h |
        (n : ℝ) * (q + η) < ((univ.filter (fun i : Fin n ↦ X i ∈ A)).card : ℝ)} ⊆
      {X : Fin n → Sph h | (n : ℝ) * η ≤ |Z X - ∫ Y, Z Y ∂P|} := fun X hX ↦ by
    simp only [mem_ofPred_eq] at hX ⊢; rw [hZ_eq X, hZ_int]
    exact (show (n : ℝ) * η ≤ _ by nlinarith).trans (le_abs_self _)
  exact (measure_mono hsub).trans <| (meas_ge_le_variance_div_sq hZ_lp (mul_pos hn_pos hη)).trans <|
    ENNReal.ofReal_le_ofReal <| (div_le_div_of_nonneg_right hZ_var (sq_nonneg _)).trans_eq <| by
      field_simp [hn_pos.ne', hη.ne']

/-- Within-part independence-number upper bound: for $0 < \varepsilon < 1$ and $h \ge 16$, for all
sufficiently large $n$ there exists an injective configuration $X : \mathrm{Fin}\,n \to
\mathbb{S}^{h-1}$ whose within-part Bollobás–Erdős graph $G[X]$ has independence number at most
$e^{-\varepsilon\sqrt{h}/4} n$. -/
theorem exists_bollobasErdosPart_indepNum_le {h : ℕ} (hh : 16 ≤ h)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ n : ℕ in atTop,
      ∃ X : Fin n → sphere (0 : EuclideanSpace ℝ (Fin h)) 1,
        Function.Injective X ∧
        ((bollobasErdosPartGraph X (ε / Real.sqrt (h : ℝ))).indepNum : ℝ) ≤
          Real.exp (-ε * Real.sqrt (h : ℝ) / 4) * (n : ℝ) := by
  classical
  have : Nontrivial (Euc h) := nontrivial_euc (by omega)
  let σ := TauCeti.Probability.uniformSphereMeasure (Euc h)
  let μ : ℝ := ε / Real.sqrt (h : ℝ)
  have hμ0 : 0 < μ := by positivity
  have hμ_lt : μ < 1 / 4 := mu_lt_quarter hh hε1
  obtain ⟨C, _, hcov, _⟩ := Metric.exists_finset_closedBall_sphere_cover
    (Set.univ : Set (Sph h)) (show 0 < μ / 8 by linarith)
  let U : Finset (Sph h) → Set (Sph h) := fun T ↦ ⋃ c ∈ T, closedBall c (μ / 8)
  let ℱ : Finset (Finset (Sph h)) :=
    C.powerset.filter (fun T ↦ ∀ x ∈ U T, ∀ y ∈ U T, dist (x : Euc h) (y : Euc h) ≤ 2 - μ / 2)
  let q : ℝ := (1 - μ / 4) ^ h
  let q' : ℝ := Real.exp (-ε * Real.sqrt (h : ℝ) / 4)
  have hU_le_q : ∀ T ∈ ℱ, (σ (U T)).toReal ≤ q := fun T hT ↦ by
    have hle := TauCeti.Probability.uniformSphereMeasure_toReal_le_pow_of_diam_le (E := Euc h)
      (U T) (D := 2 - μ / 2) (by linarith) (mem_filter.mp hT).2
    rw [finrank_euclideanSpace_fin] at hle
    simpa only [q, show (2 - μ / 2) / 2 = 1 - μ / 4 by ring] using hle
  have hq_lt : q < q' := by
    have hbase : 1 - μ / 4 < Real.exp (-μ / 4) := by
      linarith [Real.add_one_lt_exp (show -μ / 4 ≠ 0 by linarith)]
    have hexp : (Real.exp (-μ / 4)) ^ h = q' := by
      rw [← Real.exp_nat_mul]; congr 1
      have hh_pos : (0 : ℝ) < h := by exact_mod_cast (by omega : 0 < h)
      have hsq : Real.sqrt (h : ℝ) ^ 2 = h := Real.sq_sqrt hh_pos.le
      simp only [μ]; field_simp [(Real.sqrt_pos.mpr hh_pos).ne']; nlinarith
    exact hexp ▸ pow_lt_pow_left₀ hbase (by linarith) (by omega)
  let η : ℝ := q' - q
  have hη : 0 < η := sub_pos.mpr hq_lt
  filter_upwards [eventually_ge_atTop (max 1 (Nat.floor ((ℱ.card : ℝ) / η ^ 2) + 1))] with n hn
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one ((le_max_left _ _).trans hn)
  have hn_gt : (ℱ.card : ℝ) / η ^ 2 < (n : ℝ) := by
    have h1 : (Nat.floor ((ℱ.card : ℝ) / η ^ 2) : ℝ) + 1 ≤ (n : ℝ) := by
      exact_mod_cast (le_max_right 1 _).trans hn
    linarith [Nat.lt_floor_add_one ((ℱ.card : ℝ) / η ^ 2)]
  let P := Measure.pi (fun _ : Fin n ↦ σ)
  let B_all : Set (Fin n → Sph h) := {X | ¬ Function.Injective X} ∪
    ⋃ T ∈ ℱ, {X | (n : ℝ) * q' < ((univ.filter (fun i : Fin n ↦ X i ∈ U T)).card : ℝ)}
  have hB_lt : P B_all < 1 := by
    have h_union : P (⋃ T ∈ ℱ, {X : Fin n → Sph h |
        (n : ℝ) * q' < ((univ.filter (fun i : Fin n ↦ X i ∈ U T)).card : ℝ)}) ≤
        ENNReal.ofReal ((ℱ.card : ℝ) / ((n : ℝ) * η ^ 2)) :=
      (measure_biUnion_finset_le ℱ _).trans <|
        (sum_le_sum fun T hT ↦ by
          simpa only [show q + η = q' by ring] using chebyshev_count_gt_le (by omega) hn_pos
            (measurableSet_biUnion T fun _ _ ↦ isClosed_closedBall.measurableSet) hη
            (hU_le_q T hT)).trans_eq <| by
          rw [sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_one_div]
    have hfrac_lt : (ℱ.card : ℝ) / ((n : ℝ) * η ^ 2) < 1 :=
      (div_lt_one (mul_pos (Nat.cast_pos.mpr hn_pos) (sq_pos_of_pos hη))).mpr
        ((div_lt_iff₀ (sq_pos_of_pos hη)).mp hn_gt)
    calc P B_all ≤ P {X | ¬ Function.Injective X} + _ := measure_union_le _ _
      _ = _ := by rw [measure_pi_not_injective_eq_zero (by omega), zero_add]
      _ ≤ ENNReal.ofReal ((ℱ.card : ℝ) / ((n : ℝ) * η ^ 2)) := h_union
      _ < 1 := ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hfrac_lt
  have hne : B_allᶜ.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, compl_empty_iff] at hemp
    rw [hemp, measure_univ] at hB_lt; exact lt_irrefl 1 hB_lt
  rcases hne with ⟨X, hX⟩
  simp only [B_all, mem_compl_iff, Set.mem_union, mem_iUnion, not_or, not_exists,
    mem_ofPred_eq, not_not, not_lt] at hX
  refine ⟨X, hX.1, ?_⟩
  obtain ⟨I, hI⟩ := (bollobasErdosPartGraph X μ).exists_isNIndepSet_indepNum
  rw [← hI.card_eq]
  let T : Finset (Sph h) := C.filter (fun c ↦ ∃ i ∈ I, X i ∈ closedBall c (μ / 8))
  have hT_mem : T ∈ ℱ := mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ C), fun x hx y hy ↦ by
    rcases mem_iUnion₂.mp hx with ⟨c₁, hc₁, hxc₁⟩; rcases mem_iUnion₂.mp hy with ⟨c₂, hc₂, hyc₂⟩
    rcases (mem_filter.mp hc₁).2 with ⟨i₁, hi₁, hXi₁⟩
    rcases (mem_filter.mp hc₂).2 with ⟨i₂, hi₂, hXi₂⟩
    have hXi_dist : dist (X i₁ : Euc h) (X i₂ : Euc h) ≤ 2 - μ := by
      by_cases heq : i₁ = i₂
      · subst heq; rw [dist_self]; linarith
      · have hnadj := hI.isIndepSet hi₁ hi₂ heq
        simp only [bollobasErdosPartGraph_adj, ne_eq, heq, not_false_eq_true, true_and,
          not_lt] at hnadj
        rwa [dist_eq_norm]
    have d1 : dist (x : Euc h) (c₁ : Euc h) ≤ μ / 8 := by simpa [Subtype.dist_eq] using hxc₁
    have d2 : dist (c₁ : Euc h) (X i₁ : Euc h) ≤ μ / 8 := by
      rw [dist_comm]; simpa [Subtype.dist_eq] using hXi₁
    have d3 : dist (X i₂ : Euc h) (c₂ : Euc h) ≤ μ / 8 := by simpa [Subtype.dist_eq] using hXi₂
    have d4 : dist (c₂ : Euc h) (y : Euc h) ≤ μ / 8 := by
      rw [dist_comm]; simpa [Subtype.dist_eq] using hyc₂
    linarith [dist_triangle (x : Euc h) (c₁ : Euc h) (y : Euc h),
      dist_triangle (c₁ : Euc h) (X i₁ : Euc h) (y : Euc h),
      dist_triangle (X i₁ : Euc h) (X i₂ : Euc h) (y : Euc h),
      dist_triangle (X i₂ : Euc h) (c₂ : Euc h) (y : Euc h)]⟩
  have hI_sub : I ⊆ univ.filter (fun i : Fin n ↦ X i ∈ U T) := fun i hi ↦ by
    rcases mem_iUnion₂.mp (hcov (Set.mem_univ (X i))) with ⟨c, hcC, hXc⟩
    exact mem_filter.mpr ⟨mem_univ i, mem_iUnion₂.mpr ⟨c, mem_filter.mpr ⟨hcC, i, hi, hXc⟩, hXc⟩⟩
  have hcard_le : (I.card : ℝ) ≤ ((univ.filter (fun i : Fin n ↦ X i ∈ U T)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hI_sub
  linarith [hX.2 T hT_mem]

end BollobasErdos

/-! ### 2. Random $SO(h)$ Rotation Law and Deterministic Bipartite Density Bounds -/

section RotationAndDensity

/-- Pushing forward the normalized Haar measure on $SO(h)$ ($h \ge 2$) by evaluation at any fixed
unit vector $x \in \mathbb{S}^{h-1}$ produces the uniform probability measure on
$\mathbb{S}^{h-1}$. -/
theorem map_actSphere_haarProbMeasure {h : ℕ} (hh : 2 ≤ h)
    (x : sphere (0 : EuclideanSpace ℝ (Fin h)) 1) :
    (Matrix.SpecialOrthogonalGroup.haarProbMeasure h).map
        (fun g ↦ Matrix.SpecialOrthogonalGroup.actSphere g x) =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin h)) := by
  have : NeZero h := ⟨by omega⟩
  obtain ⟨g₀, hg₀⟩ := Matrix.SpecialOrthogonalGroup.exists_actSphere_northPole_eq hh x
  have hcomp_g₀ : (fun g : SOH h ↦ rotS g x) =
      (fun g : SOH h ↦ rotS g (Matrix.SpecialOrthogonalGroup.northPole h)) ∘ (· * g₀) :=
    funext fun g ↦ by
      simp [Function.comp_apply, rotS, Matrix.SpecialOrthogonalGroup.actSphere_mul, hg₀]
  have hmeas_np : Measurable (fun g : SOH h ↦ rotS g (Matrix.SpecialOrthogonalGroup.northPole h)) :=
    (Matrix.SpecialOrthogonalGroup.continuous_actSphere_left _).measurable
  have hshift : (haarSO h).map (fun g ↦ rotS g x) =
      (haarSO h).map (fun g ↦ rotS g (Matrix.SpecialOrthogonalGroup.northPole h)) := by
    rw [hcomp_g₀, ← Measure.map_map hmeas_np (measurable_mul_const g₀),
      MeasureTheory.map_mul_right_eq_self (haarSO h) g₀]
  rw [hshift, haarSO, ← Matrix.SpecialOrthogonalGroup.map_sphereSection_mul_stabilizerEmb h hh]
  let Φ : Sph h × SOH (h - 1) → SOH h := fun p ↦
    Matrix.SpecialOrthogonalGroup.sphereSection h hh p.1 *
      Matrix.SpecialOrthogonalGroup.stabilizerEmb (Nat.sub_le h 1) p.2
  have hΦ : Measurable Φ :=
    ((Matrix.SpecialOrthogonalGroup.measurable_sphereSection h hh).comp measurable_fst).mul
      ((Matrix.SpecialOrthogonalGroup.measurable_stabilizerEmb (Nat.sub_le h 1)).comp
        measurable_snd)
  rw [Measure.map_map hmeas_np hΦ, show (fun g ↦
      rotS g (Matrix.SpecialOrthogonalGroup.northPole h)) ∘ Φ = Prod.fst from funext fun p ↦ by
    have hsub : h - 1 < h := by omega
    simp [Φ, rotS, Matrix.SpecialOrthogonalGroup.actSphere_mul,
      Matrix.SpecialOrthogonalGroup.stabilizerEmb_actSphere_northPole hsub,
      Matrix.SpecialOrthogonalGroup.actSphere_sphereSection_northPole],
    Measure.map_fst_prod, measure_univ, one_smul]

/-- For fixed $x, y \in \mathbb{S}^{h-1}$ ($h \ge 16$) and a Haar-random rotation
$\rho \in SO(h)$, $\Pr[\|\rho x - y\| < \sqrt{2} - \varepsilon / \sqrt{h}] \ge
\frac{1}{2} - \sqrt{2}\,\varepsilon$. -/
theorem haarProbMeasure_actSphere_dist_lt_ge {h : ℕ} (hh : 16 ≤ h) {ε : ℝ} (hε : 0 < ε)
    (x y : sphere (0 : EuclideanSpace ℝ (Fin h)) 1) :
    1 / 2 - Real.sqrt 2 * ε ≤
      (Matrix.SpecialOrthogonalGroup.haarProbMeasure h
        {g : Matrix.specialOrthogonalGroup (Fin h) ℝ |
          ‖(Matrix.SpecialOrthogonalGroup.actSphere g x : EuclideanSpace ℝ (Fin h)) -
            (y : EuclideanSpace ℝ (Fin h))‖ < Real.sqrt 2 - ε / Real.sqrt (h : ℝ)}).toReal := by
  let A : Set (Sph h) := {z | ‖(z : Euc h) - (y : Euc h)‖ < Real.sqrt 2 - ε / Real.sqrt (h : ℝ)}
  have hA : MeasurableSet A :=
    (isOpen_lt (continuous_subtype_val.sub continuous_const).norm continuous_const).measurableSet
  change _ ≤ ((haarSO h) ((fun g : SOH h ↦ rotS g x) ⁻¹' A)).toReal
  rw [← Measure.map_apply (Matrix.SpecialOrthogonalGroup.continuous_actSphere_left x).measurable hA,
    map_actSphere_haarProbMeasure (by omega) x]
  exact bollobasErdos_sphere_dist_lt_ge hh hε y

/-- Lift a subset `S ⊆ A` into `Finset ↥(A : Set V)` preserving cardinality. -/
private def liftFinset {V : Type*} {S A : Finset V} (hSA : S ⊆ A) : Finset (A : Set V) :=
  S.attach.map ⟨fun x ↦ ⟨x.1, hSA x.2⟩,
    fun _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)⟩

private lemma card_liftFinset {V : Type*} {S A : Finset V} (hSA : S ⊆ A) :
    (liftFinset hSA).card = S.card := by simp [liftFinset]

private lemma card_le_indepNum_induce {V : Type*} (G : SimpleGraph V) {S A : Finset V}
    (hSA : S ⊆ A) (hind : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ G.Adj u v) :
    S.card ≤ (G.induce (A : Set V)).indepNum := by
  have hI : (G.induce (A : Set V)).IsIndepSet (liftFinset hSA : Set (A : Set V)) := by
    intro u hu v hv huv hadj
    rcases mem_map.mp (mem_coe.mp hu) with ⟨⟨u', hu'⟩, _, rfl⟩
    rcases mem_map.mp (mem_coe.mp hv) with ⟨⟨v', hv'⟩, _, rfl⟩
    exact hind u' hu' v' hv' (fun h ↦ huv (Subtype.ext h)) hadj
  rw [← card_liftFinset hSA]; exact hI.card_le_indepNum

/-- Deterministic self-density bound for a $K_3$-free induced subgraph $G[A]$:
$d_G(A, A) \le \alpha(G[A]) / |A|$. -/
theorem edgeDensity_self_le_of_cliqueFree_three {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (hcf : (G.induce (A : Set V)).CliqueFree 3) :
    (G.edgeDensity A A : ℝ) ≤ ((G.induce (A : Set V)).indepNum : ℝ) / (A.card : ℝ) := by
  classical
  by_cases hA : A.Nonempty
  · have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
    have hdeg : ∀ x ∈ A, (A.filter (G.Adj x)).card ≤ (G.induce (A : Set V)).indepNum := fun x hx ↦
      card_le_indepNum_induce G (filter_subset _ A) fun u hu v hv huv hadj ↦ by
        have hxu : G.Adj x u := (mem_filter.mp hu).2
        have hxv : G.Adj x v := (mem_filter.mp hv).2
        have hSA : ({x, u, v} : Finset V) ⊆ A := insert_subset hx
          (insert_subset (mem_filter.mp hu).1 (singleton_subset_iff.mpr (mem_filter.mp hv).1))
        have hcard3 : ({x, u, v} : Finset V).card = 3 := by
          rw [card_insert_of_notMem, card_pair huv]; simp [hxu.ne, hxv.ne]
        refine hcf (liftFinset hSA) ⟨fun a ha b hb hab ↦ ?_, by rw [card_liftFinset, hcard3]⟩
        rcases mem_map.mp (mem_coe.mp ha) with ⟨⟨a', ha'⟩, _, rfl⟩
        rcases mem_map.mp (mem_coe.mp hb) with ⟨⟨b', hb'⟩, _, rfl⟩
        have hab' : a' ≠ b' := fun h ↦ hab (Subtype.ext h)
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha' hb'
        rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl <;>
          first | exact absurd rfl hab' | exact hxu | exact hxv | exact hadj |
            exact hxu.symm | exact hxv.symm | exact hadj.symm
    have hinter : (G.interedges A A).card = ∑ x ∈ A, (A.filter (G.Adj x)).card := by
      rw [SimpleGraph.interedges, Rel.interedges, card_filter, sum_product]
      exact sum_congr rfl fun _ _ ↦ (card_filter _ _).symm
    have hsum : ((G.interedges A A).card : ℝ) ≤
        (A.card : ℝ) * ((G.induce (A : Set V)).indepNum : ℝ) := by
      rw [hinter, Nat.cast_sum]
      exact (sum_le_sum fun x hx ↦ Nat.cast_le.mpr (hdeg x hx)).trans (by simp)
    rw [SimpleGraph.edgeDensity_def]; push_cast
    rw [div_le_div_iff₀ (mul_pos hA_pos hA_pos) hA_pos]; nlinarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA, SimpleGraph.edgeDensity_empty_left]; simp

/-- Deterministic bipartite edge-density upper bound for a $K_4$-free induced subgraph
$G[A \cup B]$ ($A, B$ disjoint and nonempty):
$d_G(A, B) \le \frac{1}{2} + \frac{\alpha(G[A])}{|A|} + \frac{\alpha(G[B])}{2|B|}$. -/
theorem edgeDensity_le_of_cliqueFree_four {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V}
    (hdisj : Disjoint A B) (hA : A.Nonempty) (hB : B.Nonempty)
    (hcf : (G.induce ((A ∪ B : Finset V) : Set V)).CliqueFree 4) :
    (G.edgeDensity A B : ℝ) ≤
      1 / 2 + ((G.induce (A : Set V)).indepNum : ℝ) / (A.card : ℝ) +
        ((G.induce (B : Set V)).indepNum : ℝ) / (2 * (B.card : ℝ)) := by
  classical
  let αA : ℕ := (G.induce (A : Set V)).indepNum
  let αB : ℕ := (G.induce (B : Set V)).indepNum
  let H : Finset V := A.filter (fun x ↦ B.card + αB < 2 * (B.filter (G.Adj x)).card)
  have hH_le : H.card ≤ αA :=
    card_le_indepNum_induce G (filter_subset _ A) fun x hx x' hx' hxx' hadj ↦ by
      have hxA : x ∈ A := (mem_filter.mp hx).1; have hx'A : x' ∈ A := (mem_filter.mp hx').1
      have hdeg1 := (mem_filter.mp hx).2; have hdeg2 := (mem_filter.mp hx').2
      let N := B.filter (G.Adj x) ∩ B.filter (G.Adj x')
      have hNB : N ⊆ B := inter_subset_left.trans (filter_subset _ B)
      have hunion_le : (B.filter (G.Adj x) ∪ B.filter (G.Adj x')).card ≤ B.card :=
        Finset.card_le_card (union_subset (filter_subset _ B) (filter_subset _ B))
      have hN_gt : αB < N.card := by
        have := card_union_add_card_inter (B.filter (G.Adj x)) (B.filter (G.Adj x'))
        change αB < (B.filter (G.Adj x) ∩ B.filter (G.Adj x')).card; omega
      have hnot_ind : ¬ ∀ u ∈ N, ∀ v ∈ N, u ≠ v → ¬ G.Adj u v := fun hind ↦
        not_le_of_gt hN_gt (card_le_indepNum_induce G hNB hind)
      push Not at hnot_ind
      rcases hnot_ind with ⟨b₁, hb₁, b₂, hb₂, hb₁₂, hyadj⟩
      have hAB_ne : ∀ a ∈ A, ∀ b ∈ B, a ≠ b := fun a ha b hb h ↦ disjoint_left.mp hdisj ha (h ▸ hb)
      have hxb₁ : G.Adj x b₁ := (mem_filter.mp (mem_inter.mp hb₁).1).2
      have hx'b₁ : G.Adj x' b₁ := (mem_filter.mp (mem_inter.mp hb₁).2).2
      have hxb₂ : G.Adj x b₂ := (mem_filter.mp (mem_inter.mp hb₂).1).2
      have hx'b₂ : G.Adj x' b₂ := (mem_filter.mp (mem_inter.mp hb₂).2).2
      have hQ_sub : ({x, x', b₁, b₂} : Finset V) ⊆ A ∪ B :=
        insert_subset (mem_union_left B hxA) (insert_subset (mem_union_left B hx'A)
          (insert_subset (mem_union_right A (hNB hb₁))
            (singleton_subset_iff.mpr (mem_union_right A (hNB hb₂)))))
      have hcard4 : ({x, x', b₁, b₂} : Finset V).card = 4 := by
        rw [card_insert_of_notMem, card_insert_of_notMem, card_pair hb₁₂]
        · simp [hAB_ne x' hx'A b₁ (hNB hb₁), hAB_ne x' hx'A b₂ (hNB hb₂)]
        · simp [hxx', hAB_ne x hxA b₁ (hNB hb₁), hAB_ne x hxA b₂ (hNB hb₂)]
      refine hcf (liftFinset hQ_sub) ⟨fun a ha b hb hab ↦ ?_, by rw [card_liftFinset, hcard4]⟩
      rcases mem_map.mp (mem_coe.mp ha) with ⟨⟨a', ha'⟩, _, rfl⟩
      rcases mem_map.mp (mem_coe.mp hb) with ⟨⟨b', hb'⟩, _, rfl⟩
      have hab' : a' ≠ b' := fun h ↦ hab (Subtype.ext h)
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha' hb'
      rcases ha' with rfl | rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl hab' | exact hadj | exact hxb₁ | exact hxb₂ | exact hx'b₁ |
          exact hx'b₂ | exact hyadj | exact hadj.symm | exact hxb₁.symm | exact hxb₂.symm |
          exact hx'b₁.symm | exact hx'b₂.symm | exact hyadj.symm
  have hinter : (G.interedges A B).card = ∑ x ∈ A, (B.filter (G.Adj x)).card := by
    rw [SimpleGraph.interedges, Rel.interedges, card_filter, sum_product]
    exact sum_congr rfl fun _ _ ↦ (card_filter _ _).symm
  have hsum : ((G.interedges A B).card : ℝ) ≤
      (αA : ℝ) * (B.card : ℝ) + (A.card : ℝ) * (((B.card : ℝ) + (αB : ℝ)) / 2) := by
    rw [hinter, Nat.cast_sum,
      ← sum_filter_add_sum_filter_not A (fun x ↦ B.card + αB < 2 * (B.filter (G.Adj x)).card)]
    have h1 : ∑ x ∈ H, ((B.filter (G.Adj x)).card : ℝ) ≤ (αA : ℝ) * (B.card : ℝ) :=
      (sum_le_sum fun x _ ↦ Nat.cast_le.mpr (card_filter_le B (G.Adj x))).trans <| by
        simpa using mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hH_le) (Nat.cast_nonneg B.card)
    have h2 : ∑ x ∈ A.filter (fun x ↦ ¬ B.card + αB < 2 * (B.filter (G.Adj x)).card),
          ((B.filter (G.Adj x)).card : ℝ) ≤ (A.card : ℝ) * (((B.card : ℝ) + (αB : ℝ)) / 2) := by
      have hle_sum : ∑ x ∈ A.filter (fun x ↦ ¬ B.card + αB < 2 * (B.filter (G.Adj x)).card),
            ((B.filter (G.Adj x)).card : ℝ) ≤
          ∑ _x ∈ A.filter (fun x ↦ ¬ B.card + αB < 2 * (B.filter (G.Adj x)).card),
            (((B.card : ℝ) + (αB : ℝ)) / 2) := sum_le_sum fun x hx ↦ by
        have hleR : (2 : ℝ) * ((B.filter (G.Adj x)).card : ℝ) ≤ (B.card : ℝ) + (αB : ℝ) := by
          exact_mod_cast Nat.le_of_not_lt (mem_filter.mp hx).2
        linarith
      exact hle_sum.trans <| by
        simpa using mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le A _))
          (by positivity : (0 : ℝ) ≤ ((B.card : ℝ) + αB) / 2)
    exact add_le_add h1 h2
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB.card_pos
  rw [SimpleGraph.edgeDensity_def]; push_cast
  exact (div_le_div_of_nonneg_right hsum (mul_pos hA_pos hB_pos).le).trans_eq <| by
    field_simp [hA_pos.ne', hB_pos.ne']; ring

end RotationAndDensity

/-! ### 3. Deterministic Weighted-Graph Blowup Infrastructure -/

section BlowupConstruction

/-- Ordered pairs $(i, j)$ with $i < j$ in $\mathrm{Fin}\,r$, indexing independent random
$SO(h)$ rotations. -/
abbrev OrdPair (r : ℕ) : Type := {p : Fin r × Fin r // p.1 < p.2}

/-- Non-dependent rotation lookup for a pair `(i, j) : Fin r × Fin r`, returning `1` when
`¬ i < j`. -/
def getRot {r h : ℕ} (ρ : OrdPair r → Matrix.specialOrthogonalGroup (Fin h) ℝ)
    (i j : Fin r) : Matrix.specialOrthogonalGroup (Fin h) ℝ :=
  if hlt : i < j then ρ ⟨(i, j), hlt⟩ else 1

/-- Evaluation of `getRot` on an ordered pair `i < j`. -/
lemma getRot_of_lt {r h : ℕ} (ρ : OrdPair r → Matrix.specialOrthogonalGroup (Fin h) ℝ)
    {i j : Fin r} (hlt : i < j) :
    getRot ρ i j = ρ ⟨(i, j), hlt⟩ := by simp [getRot, hlt]

/-- Vertex fiber `part⁻¹({i})` in `Fin N` for a part assignment `part : Fin N → Fin r`. -/
def partSet {r N : ℕ} (part : Fin N → Fin r) (i : Fin r) : Finset (Fin N) :=
  Finset.univ.filter (fun v ↦ part v = i)

@[simp]
lemma mem_partSet {r N : ℕ} {part : Fin N → Fin r} {i : Fin r} {v : Fin N} :
    v ∈ partSet part i ↔ part v = i := by simp [partSet]

/-- Distinct parts `partSet part i` and `partSet part j` are disjoint. -/
lemma disjoint_partSet {r N : ℕ} (part : Fin N → Fin r) {i j : Fin r} (hij : i ≠ j) :
    Disjoint (partSet part i) (partSet part j) :=
  Finset.disjoint_left.mpr fun _ hu hv ↦ hij ((mem_partSet.mp hu).symm.trans (mem_partSet.mp hv))

/-- The part fibers `partSet part i` cover `Finset.univ`. -/
lemma biUnion_partSet {r N : ℕ} (part : Fin N → Fin r) :
    Finset.univ.biUnion (partSet part) = Finset.univ := by ext v; simp [partSet]

/-- The cardinalities of the part fibers sum to `N`. -/
lemma sum_card_partSet {r N : ℕ} (part : Fin N → Fin r) :
    ∑ i : Fin r, (partSet part i).card = N := by
  rw [← Finset.card_biUnion (fun i _ j _ hij ↦ disjoint_partSet part hij), biUnion_partSet,
    Finset.card_univ, Fintype.card_fin]

/-- Blowup graph on `Fin N` with weighted template `R`, part assignment `part`, sphere embedding
`X`, threshold `μ`, and pairwise $SO(h)$ rotations `ρ`. -/
def blowupGraph {r N h : ℕ} (R : WeightedGraph (Fin r))
    (part : Fin N → Fin r) (X : Fin N → sphere (0 : EuclideanSpace ℝ (Fin h)) 1)
    (μ : ℝ) (ρ : OrdPair r → Matrix.specialOrthogonalGroup (Fin h) ℝ) :
    SimpleGraph (Fin N) where
  Adj u v :=
    if part u < part v then
      R.eWeight (part u) (part v) = 1 ∨
        (R.eWeight (part u) (part v) = 1 / 2 ∧
          ‖(Matrix.SpecialOrthogonalGroup.actSphere (getRot ρ (part u) (part v)) (X u) :
              EuclideanSpace ℝ (Fin h)) -
            (X v : EuclideanSpace ℝ (Fin h))‖ < Real.sqrt 2 - μ)
    else if part v < part u then
      R.eWeight (part v) (part u) = 1 ∨
        (R.eWeight (part v) (part u) = 1 / 2 ∧
          ‖(Matrix.SpecialOrthogonalGroup.actSphere (getRot ρ (part v) (part u)) (X v) :
              EuclideanSpace ℝ (Fin h)) -
            (X u : EuclideanSpace ℝ (Fin h))‖ < Real.sqrt 2 - μ)
    else
      u ≠ v ∧ 2 - μ < ‖(X u : EuclideanSpace ℝ (Fin h)) - (X v : EuclideanSpace ℝ (Fin h))‖
  symm := ⟨fun u v h ↦ by
    by_cases hlt : part u < part v
    · have hngt : ¬ part v < part u := not_lt_of_gt hlt
      simp only [hlt, ↓reduceIte] at h; simp only [hngt, ↓reduceIte, hlt, h]
    · by_cases hgt : part v < part u
      · simp only [hlt, ↓reduceIte, hgt] at h; simp only [hgt, ↓reduceIte, h]
      · simp only [hlt, ↓reduceIte, hgt] at h ⊢
        exact ⟨h.1.symm, by simpa [norm_sub_rev] using h.2⟩⟩
  loopless := ⟨fun u h ↦ by simp only [lt_irrefl, ↓reduceIte] at h; exact h.1 rfl⟩

/-- Adjacency characterization in `blowupGraph` for vertices in the same part. -/
lemma blowupGraph_adj_same {r N h : ℕ} {R : WeightedGraph (Fin r)} {part : Fin N → Fin r}
    {X : Fin N → sphere (0 : EuclideanSpace ℝ (Fin h)) 1} {μ : ℝ}
    {ρ : OrdPair r → Matrix.specialOrthogonalGroup (Fin h) ℝ}
    {u v : Fin N} (heq : part u = part v) :
    (blowupGraph R part X μ ρ).Adj u v ↔
      u ≠ v ∧ 2 - μ < ‖(X u : EuclideanSpace ℝ (Fin h)) - (X v : EuclideanSpace ℝ (Fin h))‖ := by
  change (if part u < part v then _ else if part v < part u then _ else _) ↔ _
  simp [heq]

/-- Adjacency characterization in `blowupGraph` for vertices with `part u < part v`. -/
lemma blowupGraph_adj_lt {r N h : ℕ} {R : WeightedGraph (Fin r)} {part : Fin N → Fin r}
    {X : Fin N → sphere (0 : EuclideanSpace ℝ (Fin h)) 1} {μ : ℝ}
    {ρ : OrdPair r → Matrix.specialOrthogonalGroup (Fin h) ℝ}
    {u v : Fin N} (hlt : part u < part v) :
    (blowupGraph R part X μ ρ).Adj u v ↔
      R.eWeight (part u) (part v) = 1 ∨
        (R.eWeight (part u) (part v) = 1 / 2 ∧
          ‖(Matrix.SpecialOrthogonalGroup.actSphere (getRot ρ (part u) (part v)) (X u) :
              EuclideanSpace ℝ (Fin h)) -
            (X v : EuclideanSpace ℝ (Fin h))‖ < Real.sqrt 2 - μ) := by
  change (if part u < part v then _ else _) ↔ _
  simp [hlt]

/-- The subgraph of `blowupGraph` induced on `partSet part i` equals the within-part
Bollobás–Erdős graph on `partSet part i`. -/
lemma blowupGraph_induce_part_eq {r N h : ℕ} (R : WeightedGraph (Fin r))
    (part : Fin N → Fin r) (X : Fin N → sphere (0 : EuclideanSpace ℝ (Fin h)) 1)
    (μ : ℝ) (ρ : OrdPair r → Matrix.specialOrthogonalGroup (Fin h) ℝ) (i : Fin r) :
    (blowupGraph R part X μ ρ).induce (partSet part i : Set (Fin N)) =
      bollobasErdosPartGraph (fun v : ↥(partSet part i : Set (Fin N)) ↦ X (v : Fin N)) μ := by
  ext u v
  have hu : part (u : Fin N) = i := mem_partSet.mp u.2
  have hv : part (v : Fin N) = i := mem_partSet.mp v.2
  change (blowupGraph R part X μ ρ).Adj (u : Fin N) (v : Fin N) ↔ _
  rw [blowupGraph_adj_same (hu.trans hv.symm), bollobasErdosPartGraph_adj, Subtype.coe_ne_coe]

private lemma blowupGraph_induce_part_cliqueFree_three {r N h : ℕ} (R : WeightedGraph (Fin r))
    (part : Fin N → Fin r) (X : Fin N → Sph h) {μ : ℝ} (hμ : μ < 1 / 4) (ρ : OrdPair r → SOH h)
    (i : Fin r) :
    ((blowupGraph R part X μ ρ).induce (partSet part i : Set (Fin N))).CliqueFree 3 := by
  rw [blowupGraph_induce_part_eq]; exact bollobasErdosPartGraph_cliqueFree_three_of_lt _ hμ

/-- Global independence-number bound for `blowupGraph` from partwise independence bounds. -/
lemma blowupGraph_indepNum_le {r N h : ℕ} (R : WeightedGraph (Fin r))
    (part : Fin N → Fin r) (X : Fin N → sphere (0 : EuclideanSpace ℝ (Fin h)) 1)
    (μ : ℝ) (ρ : OrdPair r → Matrix.specialOrthogonalGroup (Fin h) ℝ) {c : ℝ}
    (hpart : ∀ i : Fin r,
      ((bollobasErdosPartGraph
        (fun v : ↥(partSet part i : Set (Fin N)) ↦ X (v : Fin N)) μ).indepNum : ℝ) ≤
        c * ((partSet part i).card : ℝ)) :
    ((blowupGraph R part X μ ρ).indepNum : ℝ) ≤ c * (N : ℝ) := by
  classical
  obtain ⟨I, hI⟩ := (blowupGraph R part X μ ρ).exists_isNIndepSet_indepNum
  rw [← hI.card_eq]
  have hcard : I.card = ∑ i : Fin r, (I.filter (fun v ↦ part v = i)).card :=
    Finset.card_eq_sum_card_fiberwise fun _ _ ↦ Finset.mem_univ _
  have hpart_le : ∀ i : Fin r,
      ((I.filter (fun v ↦ part v = i)).card : ℝ) ≤ c * ((partSet part i).card : ℝ) := fun i ↦ by
    have hle := card_le_indepNum_induce (blowupGraph R part X μ ρ)
      (S := I.filter (fun v ↦ part v = i)) (A := partSet part i)
      (fun v hv ↦ mem_partSet.mpr (Finset.mem_filter.mp hv).2)
      (fun u hu v hv huv ↦ hI.isIndepSet (mem_filter.mp hu).1 (mem_filter.mp hv).1 huv)
    rw [blowupGraph_induce_part_eq] at hle
    exact (Nat.cast_le.mpr hle).trans (hpart i)
  calc (I.card : ℝ) = ∑ i : Fin r, ((I.filter (fun v ↦ part v = i)).card : ℝ) := by
        rw [hcard, Nat.cast_sum]
    _ ≤ ∑ i : Fin r, c * ((partSet part i).card : ℝ) := Finset.sum_le_sum fun i _ ↦ hpart_le i
    _ = c * (N : ℝ) := by rw [← Finset.mul_sum, ← Nat.cast_sum, sum_card_partSet]

private lemma blowupGraph_induce_pair_cliqueFree_four {r N h : ℕ} (R : WeightedGraph (Fin r))
    (part : Fin N → Fin r) (X : Fin N → Sph h) {μ : ℝ} (hμ0 : 0 < μ) (hμ : μ < 1 / 4)
    (ρ : OrdPair r → SOH h) {i j : Fin r} (hlt : i < j) (h12 : R.eWeight i j = 1 / 2) :
    ((blowupGraph R part X μ ρ).induce
      ((partSet part i ∪ partSet part j : Finset (Fin N)) : Set (Fin N))).CliqueFree 4 := by
  classical
  let g := getRot ρ i j
  let X' : ↥(partSet part i : Set (Fin N)) → Sph h := fun u ↦ rotS g (X (u : Fin N))
  let Y' : ↥(partSet part j : Set (Fin N)) → Sph h := fun v ↦ X (v : Fin N)
  let ψ : ↥((partSet part i ∪ partSet part j : Finset (Fin N)) : Set (Fin N)) →
      ↥(partSet part i : Set (Fin N)) ⊕ ↥(partSet part j : Set (Fin N)) :=
    fun u ↦ if hu : part (u : Fin N) = i then Sum.inl ⟨(u : Fin N), mem_partSet.mpr hu⟩
      else Sum.inr ⟨(u : Fin N), mem_partSet.mpr (by
        rcases Finset.mem_union.mp u.2 with hi | hj
        · exact absurd (mem_partSet.mp hi) hu
        · exact mem_partSet.mp hj)⟩
  have hψ_inj : Function.Injective ψ := fun u v huv ↦ by
    dsimp only [ψ] at huv
    by_cases hu : part (u : Fin N) = i <;> by_cases hv : part (v : Fin N) = i <;>
      simp only [hu, hv, ↓reduceDIte] at huv
    · exact Subtype.ext (by simpa using huv)
    · exact nomatch huv
    · exact nomatch huv
    · exact Subtype.ext (by simpa using huv)
  have hnorm_g : ∀ x y : Sph h, ‖(rotS g x : Euc h) - (rotS g y : Euc h)‖ =
      ‖(x : Euc h) - (y : Euc h)‖ := fun x y ↦ by
    rw [rotS, rotS, Matrix.SpecialOrthogonalGroup.coe_actSphere,
      Matrix.SpecialOrthogonalGroup.coe_actSphere, ← map_sub, LinearIsometryEquiv.norm_map]
  intro t ht
  refine bollobasErdosGraph_cliqueFree_four_of_lt X' Y' hμ0 hμ (t.image ψ) ⟨?_, by
    rw [Finset.card_image_of_injective _ hψ_inj, ht.card_eq]⟩
  intro a ha b hb hab
  rcases Finset.mem_image.mp (Finset.mem_coe.mp ha) with ⟨u, hu, rfl⟩
  rcases Finset.mem_image.mp (Finset.mem_coe.mp hb) with ⟨v, hv, rfl⟩
  have huv : u ≠ v := fun h ↦ hab (congrArg ψ h)
  have hadj : (blowupGraph R part X μ ρ).Adj (u : Fin N) (v : Fin N) := ht.isClique hu hv huv
  have hmem_j : ∀ w : ↥((partSet part i ∪ partSet part j : Finset (Fin N)) : Set (Fin N)),
      part (w : Fin N) ≠ i → part (w : Fin N) = j := fun w hw ↦ by
    rcases Finset.mem_union.mp w.2 with hi | hj
    · exact absurd (mem_partSet.mp hi) hw
    · exact mem_partSet.mp hj
  dsimp only [ψ]
  split_ifs with hui hvj hvj
  · rw [blowupGraph_adj_same (hui.trans hvj.symm)] at hadj
    simp only [bollobasErdosGraph_adj_inl_inl, X', hnorm_g]
    exact ⟨fun h ↦ huv (Subtype.ext (by simpa using h)), hadj.2⟩
  · have hvj' := hmem_j v hvj
    rw [blowupGraph_adj_lt (by rw [hui, hvj']; exact hlt), hui, hvj', h12] at hadj
    rcases hadj with h1 | ⟨_, hd⟩
    · norm_num at h1
    · exact hd
  · have hui' := hmem_j u hui
    have hadj' := hadj.symm
    rw [blowupGraph_adj_lt (by rw [hvj, hui']; exact hlt), hvj, hui', h12] at hadj'
    rcases hadj' with h1 | ⟨_, hd⟩
    · norm_num at h1
    · exact hd
  · have hui' := hmem_j u hui; have hvj' := hmem_j v hvj
    rw [blowupGraph_adj_same (hui'.trans hvj'.symm)] at hadj
    simp only [bollobasErdosGraph_adj_inr_inr, Y']
    exact ⟨fun h ↦ huv (Subtype.ext (by simpa using h)), hadj.2⟩

/-- When $R$ is $\mathcal{K}_t$-free ($t \ge 3$) with edge weights in $\{0, 1/2, 1\}$ and
$0 < \mu < 1/4$, `blowupGraph R part X μ ρ` is $K_t$-free for every choice of rotations `ρ`. -/
theorem blowupGraph_cliqueFree {r N h t : ℕ} (ht : 3 ≤ t)
    {R : WeightedGraph (Fin r)} (hR : R.IsWeightedCliqueFree t)
    (hvals : ∀ u v, R.eWeight u v = 0 ∨ R.eWeight u v = 1 / 2 ∨ R.eWeight u v = 1)
    (part : Fin N → Fin r) (X : Fin N → sphere (0 : EuclideanSpace ℝ (Fin h)) 1)
    {μ : ℝ} (hμ0 : 0 < μ) (hμ : μ < 1 / 4)
    (ρ : OrdPair r → Matrix.specialOrthogonalGroup (Fin h) ℝ) :
    (blowupGraph R part X μ ρ).CliqueFree t := by
  classical
  intro W hW
  let S₁ : Finset (Fin r) := Finset.univ.filter (fun i ↦ 1 ≤ (W ∩ partSet part i).card)
  let S₂ : Finset (Fin r) := Finset.univ.filter (fun i ↦ 2 ≤ (W ∩ partSet part i).card)
  have hS₂_sub : S₂ ⊆ S₁ := fun i hi ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, by have := (Finset.mem_filter.mp hi).2; omega⟩
  have hpart_le2 : ∀ i : Fin r, (W ∩ partSet part i).card ≤ 2 := fun i ↦ by
    by_contra hgt; push Not at hgt
    obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hgt
    refine blowupGraph_induce_part_cliqueFree_three R part X hμ ρ i
      (liftFinset (hAsub.trans Finset.inter_subset_right)) ⟨?_, by rw [card_liftFinset, hAcard]⟩
    intro u hu v hv huv
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hu) with ⟨⟨u', hu'⟩, _, rfl⟩
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hv) with ⟨⟨v', hv'⟩, _, rfl⟩
    exact hW.isClique (Finset.mem_inter.mp (hAsub hu')).1 (Finset.mem_inter.mp (hAsub hv')).1
      (fun h ↦ huv (Subtype.ext h))
  have hsum_card : S₁.card + S₂.card = t := by
    have hW_sum : W.card = ∑ i : Fin r, (W ∩ partSet part i).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := part) (s := W) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
      exact Finset.sum_congr rfl fun i _ ↦ congrArg Finset.card (by ext v; simp [partSet])
    have hpt : ∀ i : Fin r, (W ∩ partSet part i).card =
        (if i ∈ S₁ then 1 else 0) + (if i ∈ S₂ then 1 else 0) := fun i ↦ by
      have := hpart_le2 i; simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs <;> omega
    rw [← hW.card_eq, hW_sum]; simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_boole]
    simp
  have hcl₁ : (R.thresholdGraph 0).IsClique (S₁ : Set (Fin r)) := fun i hi j hj hij ↦ by
    refine ⟨hij, ?_⟩
    obtain ⟨u, hu⟩ := card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (mem_filter.mp hi).2)
    obtain ⟨v, hv⟩ := card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (mem_filter.mp hj).2)
    have hpu : part u = i := mem_partSet.mp (Finset.mem_inter.mp hu).2
    have hpv : part v = j := mem_partSet.mp (Finset.mem_inter.mp hv).2
    have hadj := hW.isClique (Finset.mem_inter.mp hu).1 (Finset.mem_inter.mp hv).1
      (fun h ↦ hij (hpu.symm.trans (h ▸ hpv)))
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · rw [blowupGraph_adj_lt (by rw [hpu, hpv]; exact hlt), hpu, hpv] at hadj
      rcases hadj with h1 | ⟨h12, _⟩ <;> linarith
    · have hadj' := hadj.symm
      rw [blowupGraph_adj_lt (by rw [hpv, hpu]; exact hgt), hpv, hpu, R.eWeight_symm] at hadj'
      rcases hadj' with h1 | ⟨h12, _⟩ <;> linarith
  have hcl₂ : (R.thresholdGraph (1 / 2)).IsClique (S₂ : Set (Fin r)) := fun i hi j hj hij ↦ by
    refine ⟨hij, ?_⟩
    obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq (Finset.mem_filter.mp hi).2
    obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq (Finset.mem_filter.mp hj).2
    have hAB_disj : Disjoint A B :=
      (disjoint_partSet part hij).mono (hAsub.trans Finset.inter_subset_right)
        (hBsub.trans Finset.inter_subset_right)
    have hAB_sub : A ∪ B ⊆ partSet part i ∪ partSet part j :=
      Finset.union_subset_union (hAsub.trans Finset.inter_subset_right)
        (hBsub.trans Finset.inter_subset_right)
    have hAB_W : A ∪ B ⊆ W :=
      Finset.union_subset (hAsub.trans Finset.inter_subset_left)
        (hBsub.trans Finset.inter_subset_left)
    have hnot12 : R.eWeight i j ≠ 1 / 2 := fun h12 ↦ by
      have hQ_cl : ((blowupGraph R part X μ ρ).induce
          ((partSet part i ∪ partSet part j : Finset (Fin N)) : Set (Fin N))).IsNClique 4
            (liftFinset hAB_sub) := by
        refine ⟨fun u hu v hv huv ↦ ?_, by
          rw [card_liftFinset, Finset.card_union_of_disjoint hAB_disj, hAcard, hBcard]⟩
        rcases Finset.mem_map.mp (Finset.mem_coe.mp hu) with ⟨⟨u', hu'⟩, _, rfl⟩
        rcases Finset.mem_map.mp (Finset.mem_coe.mp hv) with ⟨⟨v', hv'⟩, _, rfl⟩
        exact hW.isClique (hAB_W hu') (hAB_W hv') (fun h ↦ huv (Subtype.ext h))
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact blowupGraph_induce_pair_cliqueFree_four R part X hμ0 hμ ρ hlt h12 _ hQ_cl
      · have hcf' := blowupGraph_induce_pair_cliqueFree_four R part X hμ0 hμ ρ hgt
          (R.eWeight_symm i j ▸ h12)
        rw [Finset.union_comm] at hcf'; exact hcf' _ hQ_cl
    have hpos : 0 < R.eWeight i j := (hcl₁ (hS₂_sub hi) (hS₂_sub hj) hij).2
    rcases hvals i j with h0 | h12 | h1 <;> first | exact absurd h12 hnot12 | linarith
  by_cases hS₂_pos : 1 ≤ S₂.card
  · exact hR S₁ S₂ ⟨hS₂_sub, le_trans hS₂_pos (Finset.card_le_card hS₂_sub), hS₂_pos, hsum_card,
      hcl₁, hcl₂⟩
  · obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < S₁.card)
    obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (show 0 < (S₁.erase i₀).card by
      rw [Finset.card_erase_of_mem hi₀]; omega)
    have hji : j₀ ≠ i₀ := (Finset.mem_erase.mp hj₀).1
    have hj₀₁ : j₀ ∈ S₁ := (Finset.mem_erase.mp hj₀).2
    refine hR (S₁.erase j₀) {i₀} ⟨Finset.singleton_subset_iff.mpr
      (Finset.mem_erase.mpr ⟨hji.symm, hi₀⟩), ?_, by simp, ?_,
      hcl₁.subset (Finset.coe_subset.mpr (Finset.erase_subset j₀ S₁)), by simp⟩
    · rw [Finset.card_erase_of_mem hj₀₁]; omega
    · rw [Finset.card_erase_of_mem hj₀₁, Finset.card_singleton]; omega

/-- Edge density in `blowupGraph` between two nonempty parts of weight `1` equals `1`. -/
lemma blowupGraph_edgeDensity_one {r N h : ℕ} (R : WeightedGraph (Fin r))
    (part : Fin N → Fin r) (X : Fin N → sphere (0 : EuclideanSpace ℝ (Fin h)) 1)
    (μ : ℝ) (ρ : OrdPair r → Matrix.specialOrthogonalGroup (Fin h) ℝ)
    [DecidableRel (blowupGraph R part X μ ρ).Adj] {i j : Fin r} (h1 : R.eWeight i j = 1)
    (hi : (partSet part i).Nonempty) (hj : (partSet part j).Nonempty) :
    ((blowupGraph R part X μ ρ).edgeDensity (partSet part i) (partSet part j) : ℝ) = 1 := by
  have hij : i ≠ j := by rintro rfl; rw [R.eWeight_self] at h1; norm_num at h1
  have hinter : (blowupGraph R part X μ ρ).interedges (partSet part i) (partSet part j) =
      partSet part i ×ˢ partSet part j := by
    ext ⟨u, v⟩
    simp only [SimpleGraph.interedges, Rel.interedges, Finset.mem_filter, Finset.mem_product,
      and_iff_left_iff_imp]
    rintro ⟨hu, hv⟩
    have hpu : part u = i := mem_partSet.mp hu; have hpv : part v = j := mem_partSet.mp hv
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · rw [blowupGraph_adj_lt (by rw [hpu, hpv]; exact hlt), hpu, hpv]; exact Or.inl h1
    · exact SimpleGraph.Adj.symm <| by
        rw [blowupGraph_adj_lt (by rw [hpv, hpu]; exact hgt), hpv, hpu, R.eWeight_symm]
        exact Or.inl h1
  rw [SimpleGraph.edgeDensity_def, hinter, Finset.card_product]; push_cast
  exact div_self (mul_ne_zero (Nat.cast_ne_zero.mpr hi.card_pos.ne')
    (Nat.cast_ne_zero.mpr hj.card_pos.ne'))

/-- Self-density upper bound on `partSet part i` in `blowupGraph`. -/
lemma blowupGraph_edgeDensity_self_le {r N h : ℕ} (R : WeightedGraph (Fin r))
    (part : Fin N → Fin r) (X : Fin N → sphere (0 : EuclideanSpace ℝ (Fin h)) 1)
    {μ : ℝ} (hμ : μ < 1 / 4) (ρ : OrdPair r → Matrix.specialOrthogonalGroup (Fin h) ℝ)
    [DecidableRel (blowupGraph R part X μ ρ).Adj] {c : ℝ} (hc : 0 ≤ c) (i : Fin r)
    (hpart : ((bollobasErdosPartGraph
        (fun v : ↥(partSet part i : Set (Fin N)) ↦ X (v : Fin N)) μ).indepNum : ℝ) ≤
      c * ((partSet part i).card : ℝ)) :
    ((blowupGraph R part X μ ρ).edgeDensity (partSet part i) (partSet part i) : ℝ) ≤ c := by
  by_cases hi : (partSet part i).Nonempty
  · have hle := edgeDensity_self_le_of_cliqueFree_three (blowupGraph R part X μ ρ)
      (partSet part i) (blowupGraph_induce_part_cliqueFree_three R part X hμ ρ i)
    rw [blowupGraph_induce_part_eq] at hle
    exact hle.trans ((div_le_iff₀ (Nat.cast_pos.mpr hi.card_pos)).mpr hpart)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hi, SimpleGraph.edgeDensity_empty_left]
    simpa using hc

/-- Bipartite edge-density upper bound in `blowupGraph` across a weight-`1/2` pair `(i, j)`. -/
lemma blowupGraph_edgeDensity_half_le {r N h : ℕ} (R : WeightedGraph (Fin r))
    (part : Fin N → Fin r) (X : Fin N → sphere (0 : EuclideanSpace ℝ (Fin h)) 1)
    {μ : ℝ} (hμ0 : 0 < μ) (hμ : μ < 1 / 4)
    (ρ : OrdPair r → Matrix.specialOrthogonalGroup (Fin h) ℝ)
    [DecidableRel (blowupGraph R part X μ ρ).Adj]
    {c : ℝ} (hc : 0 ≤ c) {i j : Fin r} (h12 : R.eWeight i j = 1 / 2)
    (hi : (partSet part i).Nonempty) (hj : (partSet part j).Nonempty)
    (hpart : ∀ k : Fin r, ((bollobasErdosPartGraph
        (fun v : ↥(partSet part k : Set (Fin N)) ↦ X (v : Fin N)) μ).indepNum : ℝ) ≤
      c * ((partSet part k).card : ℝ)) :
    ((blowupGraph R part X μ ρ).edgeDensity (partSet part i) (partSet part j) : ℝ) ≤
      1 / 2 + 2 * c := by
  have hij : i ≠ j := by rintro rfl; rw [R.eWeight_self] at h12; norm_num at h12
  have hcf : ((blowupGraph R part X μ ρ).induce
      ((partSet part i ∪ partSet part j : Finset (Fin N)) : Set (Fin N))).CliqueFree 4 := by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact blowupGraph_induce_pair_cliqueFree_four R part X hμ0 hμ ρ hlt h12
    · rw [Finset.union_comm]
      exact blowupGraph_induce_pair_cliqueFree_four R part X hμ0 hμ ρ hgt
        (R.eWeight_symm i j ▸ h12)
  have hle := edgeDensity_le_of_cliqueFree_four (blowupGraph R part X μ ρ)
    (disjoint_partSet part hij) hi hj hcf
  rw [blowupGraph_induce_part_eq, blowupGraph_induce_part_eq] at hle
  have h1 : ((bollobasErdosPartGraph
      (fun v : ↥(partSet part i : Set (Fin N)) ↦ X (v : Fin N)) μ).indepNum : ℝ) /
      ((partSet part i).card : ℝ) ≤ c :=
    (div_le_iff₀ (Nat.cast_pos.mpr hi.card_pos)).mpr (hpart i)
  have h2 : ((bollobasErdosPartGraph
      (fun v : ↥(partSet part j : Set (Fin N)) ↦ X (v : Fin N)) μ).indepNum : ℝ) /
      (2 * ((partSet part j).card : ℝ)) ≤ c / 2 := by
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (partSet part j).card) (by norm_num)]
    linarith [hpart j]
  linarith

end BlowupConstruction

end RamseyTuran

end Papers.arxiv_2403_12919
