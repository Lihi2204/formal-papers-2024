module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rolf Schneider, "The copolarity of
   pseudo-cones", arXiv:2407.17320 (arXiv:2407.17320v1), https://arxiv.org/abs/2407.17320.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17320.Reciprocity
public import TauCeti.Analysis.Convex.Conjugate

/-!
# Extended Quadratic Support Duality and Minimax Identities of Pseudo-Cones

Formalizes the remainder of Section 2 (`\label{2.1n}`, lines 171–205) of Rolf Schneider,
*"The copolarity of pseudo-cones"* (`arXiv:2407.17320v1`): the modified quadratic support function
`tildePseudoSupportFun`, discrepancy refutations on convexity and the Legendre–Fenchel transform,
level-`-1` and homogeneous-quotient support formulas on `C`, quadratic envelopes, exact minimax
and ray-saddle repairs, and explicit $\mathbb{R}^2$ benchmark witnesses.

## Main declarations

- `tildePseudoSupportFun`, `tildePseudoSupportFun_def`, `tildePseudoSupportFun_of_mem_polarCone`,
  `tildePseudoSupportFun_of_notMem_polarCone`.
- `not_convexOn_half_sq_pseudoSupportFun_hyperbola`, `not_convexOn_neg_half_sq_pseudoSupportFun`,
  `not_convex_epigraph_tildePseudoSupportFun`, `fenchelConjugate_tildePseudoSupportFun_eq_top`,
  `fenchelConjugate_tildePseudoSupportFun_ne`.
- `nonempty_level_neg_one_inner`, `bddAbove_level_neg_one_inner`,
  `pseudoSupportFun_copolar_eq_sSup_level_neg_one`, `nonempty_div_neg_pseudoSupportFun`,
  `bddAbove_div_neg_pseudoSupportFun`, `pseudoSupportFun_copolar_eq_sSup_div_neg_pseudoSupportFun`,
  `isLeast_linear_add_half_sq`, `tildePseudoSupportFun_copolar_eq_iInf_iSup`,
  `nonempty_level_quad_inner`, `bddAbove_level_quad_inner`,
  `bddBelow_range_sSup_level_quad_inner`, `neg_half_sq_pseudoSupportFun_copolar_eq_sInf_sSup`,
  `nonempty_ray_quad_inner`, `bddBelow_ray_quad_inner`, `nonempty_sInf_ray_quad_inner`,
  `bddAbove_sInf_ray_quad_inner`, `neg_half_sq_pseudoSupportFun_copolar_eq_sSup_sInf`.
- `fenchelConjugate_tildePseudoSupportFun_ne_hyperbolaPseudoConeFinTwo`,
  `notMem_nonnegQuadrantFinTwo_one_neg_two`,
  `erealPseudoSupportFun_copolar_shiftedQuadrantFinTwo_one_neg_two`,
  `sSup_level_neg_one_shiftedQuadrantFinTwo_one_neg_two`,
  `sSup_div_neg_shiftedQuadrantFinTwo_one_neg_two`,
  `sSup_div_neg_ne_zero_shiftedQuadrantFinTwo_one_neg_two`.

## Source correspondence

Source preprint: `arXiv:2407.17320v1` (`main.tex`).
- `\label{2.1n}` (lines 171–205): `tildePseudoSupportFun`, discrepancy witnesses,
  `isLeast_linear_add_half_sq`, `pseudoSupportFun_copolar_eq_sSup_level_neg_one`,
  `pseudoSupportFun_copolar_eq_sSup_div_neg_pseudoSupportFun`,
  `tildePseudoSupportFun_copolar_eq_iInf_iSup`,
  `neg_half_sq_pseudoSupportFun_copolar_eq_sInf_sSup`,
  `neg_half_sq_pseudoSupportFun_copolar_eq_sSup_sInf`.

## Formalization Notes

Two statement discrepancies in Section 2 of `arXiv:2407.17320v1` are formalized with
counterexamples and repaired theorems:
1. **Non-convexity and Legendre transform of $\widetilde{h}_K$ (`\label{2.1n}`, lines 174–180)**:
   `-(1 / 2) * h_K(u)^2` is strictly concave along positive rays in `interior (polarCone C)` so
   neither `-(1 / 2) * h_K^2` on `polarCone C` nor the epigraph of `tildePseudoSupportFun C K` is
   convex, and `TauCeti.fenchelConjugate (innerₗ E) (tildePseudoSupportFun C K) ≡ ⊤`. (Likewise
   `(1 / 2) * h_K^2` fails convexity even on `polarCone C` for `hyperbolaPseudoConeFinTwo`.)
   Retaining `inf_{a > 0}` recovers exact minimax and saddle identities.
2. **Cone domain $x \in C$ in level-$-1$ and quotient formulas for $h_{K^*}(x)$ (lines 185–189)**:
   Both suprema equal $h_{K^*}(x)$ for `x ∈ C`, whereas on `shiftedQuadrantFinTwo` at
   `x = (1, -2) ∉ nonnegQuadrantFinTwo`, `erealPseudoSupportFun (copolar K) x = ⊤` while both the
   level-$-1$ supremum and homogeneous-quotient supremum equal `2`.
-/

public section

namespace Papers.arxiv_2407_17320

open Convex Filter Metric Set Topology
open scoped Pointwise RealInnerProductSpace

/-! ### Private quadratic-envelope and coordinate helpers -/

private lemma pos_quad_ge_of_forall {lam b : ℝ} (hlam : lam ≤ 0)
    (hb : ∀ a : {a : ℝ // 0 < a}, b ≤ lam * a.1 + (1 / 2 : ℝ) * a.1 ^ 2) :
    b ≤ -(1 / 2 : ℝ) * lam ^ 2 := by
  rcases eq_or_lt_of_le hlam with rfl | hneg
  · simp only [zero_pow (by decide : 2 ≠ 0), mul_zero]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let a₀ : {a : ℝ // 0 < a} := ⟨min 1 ε, lt_min zero_lt_one hε⟩
    nlinarith [hb a₀, a₀.2, min_le_left 1 ε, min_le_right 1 ε]
  · have h := hb ⟨-lam, neg_pos.mpr hneg⟩; dsimp only at h; linarith

private lemma sInf_pos_linear_add_half_sq_of_nonpos {lam : ℝ} (hlam : lam ≤ 0) :
    sInf (Set.range fun a : {a : ℝ // 0 < a} ↦ lam * a.1 + (1 / 2 : ℝ) * a.1 ^ 2) =
      -(1 / 2 : ℝ) * lam ^ 2 := by
  set S : Set ℝ := Set.range fun a : {a : ℝ // 0 < a} ↦ lam * a.1 + (1 / 2 : ℝ) * a.1 ^ 2
  have hS_bdd : BddBelow S := ⟨-(1 / 2 : ℝ) * lam ^ 2, by
    rintro _ ⟨a, rfl⟩; nlinarith [sq_nonneg (a.1 + lam)]⟩
  exact le_antisymm (pos_quad_ge_of_forall hlam fun a ↦ csInf_le hS_bdd ⟨a, rfl⟩)
    (le_csInf ⟨_, ⟨1, zero_lt_one⟩, rfl⟩ (by rintro _ ⟨a, rfl⟩; nlinarith [sq_nonneg (a.1 + lam)]))

private lemma inner_fin_two (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

/-! ### Modified quadratic support function and boundedness lemmas -/

section TildePseudoSupportDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The **modified quadratic support function** $\widetilde{h}_K : E \to \overline{\mathbb{R}}$,
equal to $-\frac{1}{2} h_K(u)^2$ on `polarCone C` and `⊤` outside `polarCone C`. -/
@[expose] noncomputable def tildePseudoSupportFun (C : ProperCone ℝ E) (K : Set E) (u : E) :
    EReal := by
  classical
  exact if u ∈ polarCone C then ((-((1 / 2 : ℝ) * pseudoSupportFun K u ^ 2) : ℝ) : EReal) else ⊤

/-- Definitional unfolding of `tildePseudoSupportFun`. -/
theorem tildePseudoSupportFun_def (C : ProperCone ℝ E) (K : Set E) (u : E) :
    tildePseudoSupportFun C K u = by
      classical exact if u ∈ polarCone C then
        ((-((1 / 2 : ℝ) * pseudoSupportFun K u ^ 2) : ℝ) : EReal) else ⊤ := rfl

/-- Evaluation of `tildePseudoSupportFun C K` on `polarCone C`. -/
@[simp, grind =] theorem tildePseudoSupportFun_of_mem_polarCone {C : ProperCone ℝ E} {K : Set E}
    {u : E} (hu : u ∈ polarCone C) :
    tildePseudoSupportFun C K u = ((-((1 / 2 : ℝ) * pseudoSupportFun K u ^ 2) : ℝ) : EReal) := by
  classical simp only [tildePseudoSupportFun_def, hu, ↓reduceIte]

/-- Evaluation of `tildePseudoSupportFun C K` outside `polarCone C`. -/
@[simp, grind =] theorem tildePseudoSupportFun_of_notMem_polarCone {C : ProperCone ℝ E} {K : Set E}
    {u : E} (hu : u ∉ polarCone C) : tildePseudoSupportFun C K u = ⊤ := by
  classical simp only [tildePseudoSupportFun_def, hu, ↓reduceIte]

/-- For `x ∈ C`, `{⟪x, u⟫ | u ∈ polarCone C, h_K(u) = -1}` is bounded above. -/
theorem bddAbove_level_neg_one_inner {C : ProperCone ℝ E} {K : Set E} {x : E} (hx : x ∈ C) :
    BddAbove {r : ℝ | ∃ u ∈ polarCone C, pseudoSupportFun K u = -1 ∧ r = ⟪x, u⟫} :=
  ⟨0, by rintro _ ⟨u, hu, -, rfl⟩; rw [real_inner_comm]; exact mem_polarCone.mp hu x hx⟩

private lemma level_neg_one_eq_div_neg_pseudoSupportFun (C : ProperCone ℝ E) (K : Set E) (x : E) :
    {r : ℝ | ∃ u ∈ polarCone C, pseudoSupportFun K u = -1 ∧ r = ⟪x, u⟫} =
      {r : ℝ | ∃ u ∈ polarCone C, pseudoSupportFun K u < 0 ∧
        r = ⟪x, u⟫ / (-pseudoSupportFun K u)} := by
  ext r; constructor
  · rintro ⟨u, huP, hu_eq, rfl⟩; exact ⟨u, huP, by linarith, by rw [hu_eq, neg_neg, div_one]⟩
  · rintro ⟨u, huP, hu_neg, rfl⟩
    have ha_pos : 0 < -pseudoSupportFun K u := neg_pos.mpr hu_neg
    refine ⟨(-pseudoSupportFun K u)⁻¹ • u,
      (polarCone C).smul_mem huP (inv_nonneg.mpr ha_pos.le), ?_, ?_⟩
    · rw [pseudoSupportFun_smul_right K (inv_pos.mpr ha_pos) u]; field_simp [ha_pos.ne', hu_neg.ne]
    · rw [real_inner_smul_right]; ring

/-- For `x ∈ C`, `{⟪x, u⟫ / (-h_K(u)) | u ∈ polarCone C, h_K(u) < 0}` is bounded above. -/
theorem bddAbove_div_neg_pseudoSupportFun {C : ProperCone ℝ E} {K : Set E} {x : E} (hx : x ∈ C) :
    BddAbove {r : ℝ | ∃ u ∈ polarCone C, pseudoSupportFun K u < 0 ∧
      r = ⟪x, u⟫ / (-pseudoSupportFun K u)} := by
  rw [← level_neg_one_eq_div_neg_pseudoSupportFun]; exact bddAbove_level_neg_one_inner hx

/-- For `x ∈ C` and `a : ℝ`, the level-`-a` quadratic set is bounded above. -/
theorem bddAbove_level_quad_inner {C : ProperCone ℝ E} {K : Set E} (a : ℝ) {x : E} (hx : x ∈ C) :
    BddAbove {r : ℝ | ∃ u ∈ polarCone C, pseudoSupportFun K u = -a ∧
      r = ⟪x, u⟫ + (1 / 2 : ℝ) * pseudoSupportFun K u ^ 2} :=
  ⟨(1 / 2 : ℝ) * a ^ 2, by
    rintro _ ⟨u, huP, hu_eq, rfl⟩
    have hxu : ⟪x, u⟫ ≤ 0 := by rw [real_inner_comm]; exact mem_polarCone.mp huP x hx
    rw [hu_eq]; linarith⟩

end TildePseudoSupportDefs

/-- **Quadratic envelope identity**: for every real `lam`, the minimum of
`a ↦ lam * a + (1 / 2) * a ^ 2` over `a : ℝ` equals `-(1 / 2) * lam ^ 2`. -/
theorem isLeast_linear_add_half_sq (lam : ℝ) :
    IsLeast (Set.range fun a : ℝ ↦ lam * a + (1 / 2 : ℝ) * a ^ 2) (-(1 / 2 : ℝ) * lam ^ 2) :=
  ⟨⟨-lam, by ring⟩, by rintro _ ⟨a, rfl⟩; nlinarith [sq_nonneg (a + lam)]⟩

/-! ### Discrepancy refutations and sharp minimax / saddle repairs -/

section TildePseudoSupportDiscrepancyAndRepairs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- On `polarCone nonnegQuadrantFinTwo`,
`(1 / 2) * pseudoSupportFun hyperbolaPseudoConeFinTwo u ^ 2` is **not** convex. -/
theorem not_convexOn_half_sq_pseudoSupportFun_hyperbola :
    ¬ ConvexOn ℝ (polarCone nonnegQuadrantFinTwo : Set (EuclideanSpace ℝ (Fin 2)))
      (fun u ↦ (1 / 2 : ℝ) * pseudoSupportFun hyperbolaPseudoConeFinTwo u ^ 2) := by
  intro hconv
  let u₀ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-1, 0]
  let u₁ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, -1]
  have hu₀ : u₀ ∈ polarCone nonnegQuadrantFinTwo :=
    mem_polarCone_nonnegQuadrantFinTwo.mpr ⟨by change (-1 : ℝ) ≤ 0; norm_num, le_rfl⟩
  have hu₁ : u₁ ∈ polarCone nonnegQuadrantFinTwo :=
    mem_polarCone_nonnegQuadrantFinTwo.mpr ⟨le_rfl, by change (-1 : ℝ) ≤ 0; norm_num⟩
  have hineq := hconv.2 hu₀ hu₁ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have hmidP : (1 / 2 : ℝ) • u₀ + (1 / 2 : ℝ) • u₁ ∈ polarCone nonnegQuadrantFinTwo :=
    (polarCone nonnegQuadrantFinTwo).convex hu₀ hu₁ (by norm_num) (by norm_num) (by norm_num)
  dsimp only at hineq
  rw [pseudoSupportFun_hyperbolaPseudoConeFinTwo hu₀,
    pseudoSupportFun_hyperbolaPseudoConeFinTwo hu₁,
    pseudoSupportFun_hyperbolaPseudoConeFinTwo hmidP] at hineq
  have hu₀_val : u₀ 0 = -1 ∧ u₀ 1 = 0 := ⟨rfl, rfl⟩
  have hu₁_val : u₁ 0 = 0 ∧ u₁ 1 = -1 := ⟨rfl, rfl⟩
  have hm0 : ((1 / 2 : ℝ) • u₀ + (1 / 2 : ℝ) • u₁) 0 = -(1 / 2 : ℝ) := by
    change (1 / 2 : ℝ) * u₀ 0 + (1 / 2 : ℝ) * u₁ 0 = -(1 / 2 : ℝ)
    rw [hu₀_val.1, hu₁_val.1]; ring
  have hm1 : ((1 / 2 : ℝ) • u₀ + (1 / 2 : ℝ) • u₁) 1 = -(1 / 2 : ℝ) := by
    change (1 / 2 : ℝ) * u₀ 1 + (1 / 2 : ℝ) * u₁ 1 = -(1 / 2 : ℝ)
    rw [hu₀_val.2, hu₁_val.2]; ring
  rw [hu₀_val.1, hu₀_val.2, hu₁_val.1, hu₁_val.2, hm0, hm1] at hineq
  simp only [neg_zero, mul_zero, zero_mul, Real.sqrt_zero, neg_neg, smul_eq_mul] at hineq
  rw [show (1 / 2 : ℝ) * (1 / 2) = (1 / 2 : ℝ) ^ 2 by ring,
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hineq
  norm_num at hineq

/-- For every salient `C` and $C$-pseudo-cone `K`, `u ↦ -(1 / 2) * pseudoSupportFun K u ^ 2` is
**not** convex on `polarCone C`. -/
theorem not_convexOn_neg_half_sq_pseudoSupportFun {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient) {K : Set E}
    (hK : IsCPseudoCone C K) :
    ¬ ConvexOn ℝ (polarCone C : Set E) (fun u ↦ -(1 / 2 : ℝ) * pseudoSupportFun K u ^ 2) := by
  intro hconv; obtain ⟨u₀, hu₀⟩ := interior_polarCone_nonempty_of_salient hsal
  have hu₀_P : u₀ ∈ polarCone C := interior_subset hu₀
  have hc_neg : pseudoSupportFun K u₀ < 0 := by
    have hpos := absPseudoSupportFun_pos hK hu₀; rwa [absPseudoSupportFun_def, neg_pos] at hpos
  have hmid : (1 / 2 : ℝ) • (0 : E) + (1 / 2 : ℝ) • ((2 : ℝ) • u₀) = u₀ := by
    rw [smul_zero, zero_add, smul_smul]; norm_num
  have hineq := hconv.2 (polarCone C).zero_mem ((polarCone C).smul_mem hu₀_P zero_le_two)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [hmid] at hineq; dsimp only at hineq
  rw [pseudoSupportFun_zero K, pseudoSupportFun_smul_right K two_pos u₀] at hineq
  simp only [smul_eq_mul] at hineq; linarith [sq_pos_of_neg hc_neg]

/-- For every salient `C` and $C$-pseudo-cone `K`, the real epigraph of `tildePseudoSupportFun C K`
is **not** convex. -/
theorem not_convex_epigraph_tildePseudoSupportFun {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient) {K : Set E}
    (hK : IsCPseudoCone C K) :
    ¬ Convex ℝ {p : E × ℝ | tildePseudoSupportFun C K p.1 ≤ (p.2 : EReal)} := fun hconv ↦
  not_convexOn_neg_half_sq_pseudoSupportFun hsal hK ⟨(polarCone C).convex,
    fun u hu v hv a b ha hb hab ↦ by
      have hp : (u, -(1 / 2 : ℝ) * pseudoSupportFun K u ^ 2) ∈
          {p : E × ℝ | tildePseudoSupportFun C K p.1 ≤ (p.2 : EReal)} := by
        dsimp only [Set.mem_ofPred_eq]
        rw [tildePseudoSupportFun_of_mem_polarCone hu, EReal.coe_le_coe_iff]; linarith
      have hq : (v, -(1 / 2 : ℝ) * pseudoSupportFun K v ^ 2) ∈
          {p : E × ℝ | tildePseudoSupportFun C K p.1 ≤ (p.2 : EReal)} := by
        dsimp only [Set.mem_ofPred_eq]
        rw [tildePseudoSupportFun_of_mem_polarCone hv, EReal.coe_le_coe_iff]; linarith
      have hm := hconv hp hq ha hb hab
      dsimp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] at hm
      rw [tildePseudoSupportFun_of_mem_polarCone ((polarCone C).convex hu hv ha hb hab),
        EReal.coe_le_coe_iff] at hm
      dsimp only [smul_eq_mul]; linarith⟩

/-- For every salient `C`, $C$-pseudo-cone `K`, and `x : E`, the Legendre–Fenchel conjugate
`TauCeti.fenchelConjugate (innerₗ E) (tildePseudoSupportFun C K) x` equals `⊤`. -/
theorem fenchelConjugate_tildePseudoSupportFun_eq_top {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient) {K : Set E}
    (hK : IsCPseudoCone C K) (x : E) :
    TauCeti.fenchelConjugate (innerₗ E) (tildePseudoSupportFun C K) x = ⊤ := by
  obtain ⟨u₀, hu₀⟩ := interior_polarCone_nonempty_of_salient hsal
  have hu₀_P : u₀ ∈ polarCone C := interior_subset hu₀
  set c : ℝ := absPseudoSupportFun K u₀; have hc_pos : 0 < c := absPseudoSupportFun_pos hK hu₀
  have hc_eq : pseudoSupportFun K u₀ = -c := by dsimp [c]; rw [absPseudoSupportFun_def, neg_neg]
  have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc_pos
  refine top_le_iff.mp ?_
  have htop : (⨆ t : {t : ℝ // 0 < t},
      ((t.1 * ⟪u₀, x⟫ + (1 / 2 : ℝ) * c ^ 2 * t.1 ^ 2 : ℝ) : EReal)) = ⊤ :=
    iSup_coe_eq_top fun M ↦ by
      set t : ℝ := max 1 (2 / c ^ 2 * (|M| + |⟪u₀, x⟫| + 1))
      have ht1 : 1 ≤ t := le_max_left 1 _; have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
      refine ⟨⟨t, ht_pos⟩, ?_⟩; dsimp only
      have h1 := mul_le_mul_of_nonneg_left (le_max_right 1 (2 / c ^ 2 * (|M| + |⟪u₀, x⟫| + 1)))
        (show (0 : ℝ) ≤ (1 / 2 : ℝ) * c ^ 2 by positivity)
      have h2 : (1 / 2 : ℝ) * c ^ 2 * (2 / c ^ 2 * (|M| + |⟪u₀, x⟫| + 1)) =
          |M| + |⟪u₀, x⟫| + 1 := by field_simp [hc2_pos.ne']
      have hprod := mul_le_mul ht1 (show |M| + 1 ≤ ⟪u₀, x⟫ + (1 / 2 : ℝ) * c ^ 2 * t by
        linarith [neg_abs_le ⟪u₀, x⟫]) (by positivity) ht_pos.le
      linarith [le_abs_self M, show t * ⟪u₀, x⟫ + (1 / 2 : ℝ) * c ^ 2 * t ^ 2 =
        t * (⟪u₀, x⟫ + (1 / 2 : ℝ) * c ^ 2 * t) by ring]
  rw [← htop]; refine iSup_le fun t ↦ ?_
  have hle := TauCeti.sub_le_fenchelConjugate (innerₗ E) (tildePseudoSupportFun C K) (t.1 • u₀) x
  have htu_P : t.1 • u₀ ∈ polarCone C := (polarCone C).smul_mem hu₀_P t.2.le
  rw [innerₗ_apply_apply, tildePseudoSupportFun_of_mem_polarCone htu_P,
    pseudoSupportFun_smul_right K t.2 u₀, hc_eq, ← EReal.coe_sub, real_inner_smul_left] at hle
  exact (congrArg (fun r : ℝ ↦ (r : EReal)) (by ring) :
    ((t.1 * ⟪u₀, x⟫ + (1 / 2 : ℝ) * c ^ 2 * t.1 ^ 2 : ℝ) : EReal) = _).trans_le hle

/-- For every salient `C` and $C$-pseudo-cone `K`, the Legendre–Fenchel conjugate of
`tildePseudoSupportFun C K` does **not** equal `tildePseudoSupportFun (polarCone C) (copolar K)`. -/
theorem fenchelConjugate_tildePseudoSupportFun_ne {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient) {K : Set E}
    (hK : IsCPseudoCone C K) :
    TauCeti.fenchelConjugate (innerₗ E) (tildePseudoSupportFun C K) ≠
      tildePseudoSupportFun (polarCone C) (copolar K) := by
  intro heq; have h0 := congrFun heq 0
  rw [fenchelConjugate_tildePseudoSupportFun_eq_top hsal hK 0,
    tildePseudoSupportFun_of_mem_polarCone (polarCone (polarCone C)).zero_mem,
    pseudoSupportFun_zero] at h0
  exact EReal.coe_ne_top _ h0.symm

/-- For salient `C`, a $C$-pseudo-cone `K`, and `x : E`, `{⟪x, u⟫ | u ∈ polarCone C, h_K(u) = -1}`
is nonempty. -/
theorem nonempty_level_neg_one_inner {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient) {K : Set E}
    (hK : IsCPseudoCone C K) (x : E) :
    {r : ℝ | ∃ u ∈ polarCone C, pseudoSupportFun K u = -1 ∧ r = ⟪x, u⟫}.Nonempty := by
  obtain ⟨u₀, hu₀⟩ := interior_polarCone_nonempty_of_salient hsal
  set c : ℝ := absPseudoSupportFun K u₀; have hc_pos : 0 < c := absPseudoSupportFun_pos hK hu₀
  refine ⟨⟪x, c⁻¹ • u₀⟫, c⁻¹ • u₀,
    (polarCone C).smul_mem (interior_subset hu₀) (inv_nonneg.mpr hc_pos.le), ?_, rfl⟩
  have h1 : pseudoSupportFun K u₀ = -c := by dsimp [c]; rw [absPseudoSupportFun_def, neg_neg]
  rw [pseudoSupportFun_smul_right K (inv_pos.mpr hc_pos) u₀, h1]; field_simp [hc_pos.ne']

/-- **Level-$-1$ supremum formula for $h_{K^*}$**: for salient `C`, a $C$-pseudo-cone `K`, and
`x ∈ C`, `pseudoSupportFun (copolar K) x` equals `sSup {⟪x, u⟫ | u ∈ polarCone C, h_K(u) = -1}`. -/
theorem pseudoSupportFun_copolar_eq_sSup_level_neg_one {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient) {K : Set E}
    (hK : IsCPseudoCone C K) {x : E} (hx : x ∈ C) :
    pseudoSupportFun (copolar K) x =
      sSup {r : ℝ | ∃ u ∈ polarCone C, pseudoSupportFun K u = -1 ∧ r = ⟪x, u⟫} := by
  have hKstar : IsCPseudoCone (polarCone C) (copolar K) := isCPseudoCone_copolar hsal hK
  have hxP : x ∈ polarCone (polarCone C) := by rwa [polarCone_polarCone]
  set S : Set ℝ := {r : ℝ | ∃ u ∈ polarCone C, pseudoSupportFun K u = -1 ∧ r = ⟪x, u⟫}
  refine le_antisymm ?_ (csSup_le (nonempty_level_neg_one_inner hsal hK x) ?_)
  · rw [pseudoSupportFun_le_iff hKstar.nonempty hKstar.subset hxP]; intro u hu
    have huP : u ∈ polarCone C := hKstar.subset hu
    have hle_neg1 := (pseudoSupportFun_le_iff hK.nonempty hK.subset huP).mpr (mem_copolar.mp hu)
    set a : ℝ := -pseudoSupportFun K u
    have ha_one : 1 ≤ a := by dsimp [a]; linarith
    have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha_one
    have hxu_nonpos : ⟪x, u⟫ ≤ 0 := by rw [real_inner_comm]; exact mem_polarCone.mp huP x hx
    have hu'_mem : ⟪x, a⁻¹ • u⟫ ∈ S := ⟨a⁻¹ • u,
      (polarCone C).smul_mem huP (inv_nonneg.mpr ha_pos.le), by
        have h1 : pseudoSupportFun K u = -a := by dsimp [a]; ring
        rw [pseudoSupportFun_smul_right K (inv_pos.mpr ha_pos) u, h1]; field_simp [ha_pos.ne'], rfl⟩
    calc ⟪x, u⟫ = 1 * ⟪x, u⟫ := (one_mul _).symm
      _ ≤ a⁻¹ * ⟪x, u⟫ := mul_le_mul_of_nonpos_right (inv_le_one_of_one_le₀ ha_one) hxu_nonpos
      _ = ⟪x, a⁻¹ • u⟫ := (real_inner_smul_right x u a⁻¹).symm
      _ ≤ sSup S := le_csSup (bddAbove_level_neg_one_inner hx) hu'_mem
  · rintro _ ⟨u, huP, hu_eq, rfl⟩
    exact inner_le_pseudoSupportFun hKstar.subset hxP (mem_copolar.mpr fun y hy ↦
      (inner_le_pseudoSupportFun hK.subset huP hy).trans_eq hu_eq)

/-- For salient `C`, a $C$-pseudo-cone `K`, and `x : E`, the set of homogeneous quotients
`⟪x, u⟫ / (-pseudoSupportFun K u)` over `u ∈ polarCone C` with `h_K(u) < 0` is nonempty. -/
theorem nonempty_div_neg_pseudoSupportFun {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient) {K : Set E}
    (hK : IsCPseudoCone C K) (x : E) :
    {r : ℝ | ∃ u ∈ polarCone C, pseudoSupportFun K u < 0 ∧
      r = ⟪x, u⟫ / (-pseudoSupportFun K u)}.Nonempty := by
  rw [← level_neg_one_eq_div_neg_pseudoSupportFun]; exact nonempty_level_neg_one_inner hsal hK x

/-- **Homogeneous-quotient supremum formula for $h_{K^*}$**: for salient `C`, a $C$-pseudo-cone
`K`, and `x ∈ C`, `pseudoSupportFun (copolar K) x` equals the supremum of
`⟪x, u⟫ / (-pseudoSupportFun K u)` over `u ∈ polarCone C` with `pseudoSupportFun K u < 0`. -/
theorem pseudoSupportFun_copolar_eq_sSup_div_neg_pseudoSupportFun {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient) {K : Set E}
    (hK : IsCPseudoCone C K) {x : E} (hx : x ∈ C) :
    pseudoSupportFun (copolar K) x =
      sSup {r : ℝ | ∃ u ∈ polarCone C, pseudoSupportFun K u < 0 ∧
        r = ⟪x, u⟫ / (-pseudoSupportFun K u)} := by
  rw [← level_neg_one_eq_div_neg_pseudoSupportFun]
  exact pseudoSupportFun_copolar_eq_sSup_level_neg_one hsal hK hx

/-- **Global extended-real sublevel minimax identity for $\widetilde{h}_{K^*}$**: for every salient
`C`, $C$-pseudo-cone `K`, and `x : E`, `tildePseudoSupportFun (polarCone C) (copolar K) x` equals
`⨅ a > 0, ⨆_{h_K(u) ≤ -a} (⟪x, u⟫ + (1 / 2) * a ^ 2)`. -/
theorem tildePseudoSupportFun_copolar_eq_iInf_iSup {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient) {K : Set E}
    (hK : IsCPseudoCone C K) (x : E) :
    tildePseudoSupportFun (polarCone C) (copolar K) x =
      ⨅ a : {a : ℝ // 0 < a},
        ⨆ u : {u : E // erealPseudoSupportFun K u ≤ ((-a.1 : ℝ) : EReal)},
          ((⟪x, u.1⟫ + (1 / 2 : ℝ) * a.1 ^ 2 : ℝ) : EReal) := by
  have hKstar : IsCPseudoCone (polarCone C) (copolar K) := isCPseudoCone_copolar hsal hK
  obtain ⟨w₀, hw₀⟩ := hKstar.nonempty
  have : Nonempty {a : ℝ // 0 < a} := ⟨⟨1, zero_lt_one⟩⟩
  by_cases hxC : x ∈ C
  · have hxP : x ∈ polarCone (polarCone C) := by rwa [polarCone_polarCone]
    rw [tildePseudoSupportFun_of_mem_polarCone hxP]
    set lam : ℝ := pseudoSupportFun (copolar K) x
    have hinner : ∀ a : {a : ℝ // 0 < a},
        (⨆ u : {u : E // erealPseudoSupportFun K u ≤ ((-a.1 : ℝ) : EReal)},
          ((⟪x, u.1⟫ + (1 / 2 : ℝ) * a.1 ^ 2 : ℝ) : EReal)) =
        ((lam * a.1 + (1 / 2 : ℝ) * a.1 ^ 2 : ℝ) : EReal) := fun a ↦ by
      have : Nonempty {u : E // erealPseudoSupportFun K u ≤ ((-a.1 : ℝ) : EReal)} :=
        ⟨⟨a.1 • w₀, (mem_sublevel_erealPseudoSupportFun_iff_smul_copolar a.2).mpr
          (by simpa [inv_smul_smul₀ a.2.ne'] using hw₀)⟩⟩
      refine iSup_coe_eq_coe (fun u ↦ ?_) fun b hb ↦ ?_
      · have hw := (mem_sublevel_erealPseudoSupportFun_iff_smul_copolar a.2).mp u.2
        have hle := inner_le_pseudoSupportFun hKstar.subset hxP hw
        rw [real_inner_smul_right] at hle
        have hmul := mul_le_mul_of_nonneg_left hle a.2.le
        rw [mul_inv_cancel_left₀ a.2.ne'] at hmul; linarith
      · have hlam_le : lam ≤ (b - (1 / 2 : ℝ) * a.1 ^ 2) / a.1 :=
          (pseudoSupportFun_le_iff hKstar.nonempty hKstar.subset hxP).mpr fun w hw ↦ by
            have hbw := hb ⟨a.1 • w, (mem_sublevel_erealPseudoSupportFun_iff_smul_copolar a.2).mpr
              (by simpa [inv_smul_smul₀ a.2.ne'] using hw)⟩
            dsimp only at hbw; rw [real_inner_smul_right] at hbw
            exact (le_div_iff₀' a.2).mpr (by linarith)
        have hmul := mul_le_mul_of_nonneg_right hlam_le a.2.le
        rw [div_mul_cancel₀ _ a.2.ne'] at hmul; linarith
    simp_rw [hinner]; exact (iInf_coe_eq_coe (fun a ↦ by nlinarith [sq_nonneg (a.1 + lam)])
      fun b hb ↦ by linarith [pos_quad_ge_of_forall (pseudoSupportFun_nonpos hKstar.subset hxP) hb]
      ).symm
  · have hxP : x ∉ polarCone (polarCone C) := by rwa [polarCone_polarCone]
    rw [tildePseudoSupportFun_of_notMem_polarCone hxP]
    rw [mem_polarCone] at hxP; push Not at hxP; obtain ⟨v, hvP, hxv_pos⟩ := hxP
    have hinner_top : ∀ a : {a : ℝ // 0 < a},
        (⨆ u : {u : E // erealPseudoSupportFun K u ≤ ((-a.1 : ℝ) : EReal)},
          ((⟪x, u.1⟫ + (1 / 2 : ℝ) * a.1 ^ 2 : ℝ) : EReal)) = ⊤ := fun a ↦
      iSup_coe_eq_top fun M ↦ by
        have haxv_pos : 0 < a.1 * ⟪x, v⟫ := mul_pos a.2 hxv_pos
        set t : ℝ := max 0 ((M - a.1 * ⟪x, w₀⟫ - (1 / 2 : ℝ) * a.1 ^ 2 + 1) / (a.1 * ⟪x, v⟫))
        have hwt_mem : w₀ + t • v ∈ copolar K :=
          hKstar.add_mem_of_mem_cone hw₀ ((polarCone C).smul_mem hvP (le_max_left 0 _))
        refine ⟨⟨a.1 • (w₀ + t • v), (mem_sublevel_erealPseudoSupportFun_iff_smul_copolar a.2).mpr
          (by simpa [inv_smul_smul₀ a.2.ne'] using hwt_mem)⟩, ?_⟩
        dsimp only; rw [real_inner_smul_right, inner_add_right, real_inner_smul_right]
        have h1 := mul_le_mul_of_nonneg_right
          (le_max_right 0 ((M - a.1 * ⟪x, w₀⟫ - (1 / 2 : ℝ) * a.1 ^ 2 + 1) / (a.1 * ⟪x, v⟫)))
          haxv_pos.le
        rw [div_mul_cancel₀ _ haxv_pos.ne'] at h1; linarith
    simp_rw [hinner_top, iInf_const]

/-- For salient `C`, a $C$-pseudo-cone `K`, `0 < a`, and `x : E`, the level-`-a` quadratic set is
nonempty. -/
theorem nonempty_level_quad_inner {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient) {K : Set E}
    (hK : IsCPseudoCone C K) {a : ℝ} (ha : 0 < a) (x : E) :
    {r : ℝ | ∃ u ∈ polarCone C, pseudoSupportFun K u = -a ∧
      r = ⟪x, u⟫ + (1 / 2 : ℝ) * pseudoSupportFun K u ^ 2}.Nonempty := by
  obtain ⟨_, u, huP, hu_eq, rfl⟩ := nonempty_level_neg_one_inner hsal hK x
  exact ⟨_, a • u, (polarCone C).smul_mem huP ha.le,
    by rw [pseudoSupportFun_smul_right K ha u, hu_eq]; ring, rfl⟩

private lemma sSup_level_quad_inner_eq {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient) {K : Set E}
    (hK : IsCPseudoCone C K) {a : ℝ} (ha : 0 < a) {x : E} (hx : x ∈ C) :
    sSup {r : ℝ | ∃ u ∈ polarCone C, pseudoSupportFun K u = -a ∧
      r = ⟪x, u⟫ + (1 / 2 : ℝ) * pseudoSupportFun K u ^ 2} =
      pseudoSupportFun (copolar K) x * a + (1 / 2 : ℝ) * a ^ 2 := by
  set S₁ : Set ℝ := {r : ℝ | ∃ w ∈ polarCone C, pseudoSupportFun K w = -1 ∧ r = ⟪x, w⟫}
  set Sa : Set ℝ := {r : ℝ | ∃ u ∈ polarCone C, pseudoSupportFun K u = -a ∧
    r = ⟪x, u⟫ + (1 / 2 : ℝ) * pseudoSupportFun K u ^ 2}
  rw [pseudoSupportFun_copolar_eq_sSup_level_neg_one hsal hK hx]
  refine le_antisymm (csSup_le (nonempty_level_quad_inner hsal hK ha x) ?_) ?_
  · rintro _ ⟨u, huP, hu_eq, rfl⟩
    have hw_mem : ⟪x, a⁻¹ • u⟫ ∈ S₁ := ⟨a⁻¹ • u,
      (polarCone C).smul_mem huP (inv_nonneg.mpr ha.le), by
        rw [pseudoSupportFun_smul_right K (inv_pos.mpr ha) u, hu_eq]; field_simp [ha.ne'], rfl⟩
    have hle := le_csSup (bddAbove_level_neg_one_inner hx) hw_mem; rw [real_inner_smul_right] at hle
    have hmul := mul_le_mul_of_nonneg_left hle ha.le
    rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul] at hmul; rw [hu_eq]; linarith
  · have hbound : sSup S₁ ≤ (sSup Sa - (1 / 2 : ℝ) * a ^ 2) / a :=
      csSup_le (nonempty_level_neg_one_inner hsal hK x) fun _ ⟨w, hwP, hw_eq, h⟩ ↦ by
        subst h
        have hu_eq : pseudoSupportFun K (a • w) = -a := by
          rw [pseudoSupportFun_smul_right K ha w, hw_eq]; ring
        have hle : ⟪x, a • w⟫ + (1 / 2 : ℝ) * (-a) ^ 2 ≤ sSup Sa := hu_eq ▸
          le_csSup (bddAbove_level_quad_inner a hx)
            ⟨a • w, (polarCone C).smul_mem hwP ha.le, hu_eq, rfl⟩
        rw [real_inner_smul_right] at hle; exact (le_div_iff₀' ha).mpr (by linarith)
    have hmul := mul_le_mul_of_nonneg_right hbound ha.le
    rw [div_mul_cancel₀ _ ha.ne'] at hmul; linarith

/-- For salient `C`, a $C$-pseudo-cone `K`, and `x ∈ C`, the family of level-`-a` quadratic
suprema over `a > 0` is bounded below. -/
theorem bddBelow_range_sSup_level_quad_inner {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient) {K : Set E}
    (hK : IsCPseudoCone C K) {x : E} (hx : x ∈ C) :
    BddBelow (Set.range fun a : {a : ℝ // 0 < a} ↦
      sSup {r : ℝ | ∃ u ∈ polarCone C, pseudoSupportFun K u = -a.1 ∧
        r = ⟪x, u⟫ + (1 / 2 : ℝ) * pseudoSupportFun K u ^ 2}) :=
  ⟨-(1 / 2 : ℝ) * pseudoSupportFun (copolar K) x ^ 2, by
    rintro _ ⟨a, rfl⟩; dsimp only; rw [sSup_level_quad_inner_eq hsal hK a.2 hx]
    nlinarith [sq_nonneg (a.1 + pseudoSupportFun (copolar K) x)]⟩

/-- **Real level-set minimax identity for $\widetilde{h}_{K^*}$**: for salient `C`, a
$C$-pseudo-cone `K`, and `x ∈ C`, `-(1 / 2) * pseudoSupportFun (copolar K) x ^ 2` equals the
infimum over `a > 0` of the supremum over `{u ∈ polarCone C | pseudoSupportFun K u = -a}` of
`⟪x, u⟫ + (1 / 2) * pseudoSupportFun K u ^ 2`. -/
theorem neg_half_sq_pseudoSupportFun_copolar_eq_sInf_sSup {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient) {K : Set E}
    (hK : IsCPseudoCone C K) {x : E} (hx : x ∈ C) :
    -(1 / 2 : ℝ) * pseudoSupportFun (copolar K) x ^ 2 =
      sInf (Set.range fun a : {a : ℝ // 0 < a} ↦
        sSup {r : ℝ | ∃ u ∈ polarCone C, pseudoSupportFun K u = -a.1 ∧
          r = ⟪x, u⟫ + (1 / 2 : ℝ) * pseudoSupportFun K u ^ 2}) := by
  have hKstar : IsCPseudoCone (polarCone C) (copolar K) := isCPseudoCone_copolar hsal hK
  have hxP : x ∈ polarCone (polarCone C) := by rwa [polarCone_polarCone]
  rw [show (fun a : {a : ℝ // 0 < a} ↦
      sSup {r : ℝ | ∃ u ∈ polarCone C, pseudoSupportFun K u = -a.1 ∧
        r = ⟪x, u⟫ + (1 / 2 : ℝ) * pseudoSupportFun K u ^ 2}) =
      (fun a : {a : ℝ // 0 < a} ↦
        pseudoSupportFun (copolar K) x * a.1 + (1 / 2 : ℝ) * a.1 ^ 2) from
    funext fun a ↦ sSup_level_quad_inner_eq hsal hK a.2 hx]
  exact (sInf_pos_linear_add_half_sq_of_nonpos (pseudoSupportFun_nonpos hKstar.subset hxP)).symm

omit [FiniteDimensional ℝ E] in
/-- For every `K : Set E` and `x u : E`, the positive ray quadratic set along `u` is nonempty. -/
theorem nonempty_ray_quad_inner (K : Set E) (x u : E) :
    {r : ℝ | ∃ t : ℝ, 0 < t ∧
      r = ⟪x, t • u⟫ + (1 / 2 : ℝ) * pseudoSupportFun K (t • u) ^ 2}.Nonempty :=
  ⟨⟪x, (1 : ℝ) • u⟫ + (1 / 2 : ℝ) * pseudoSupportFun K ((1 : ℝ) • u) ^ 2, 1, zero_lt_one, rfl⟩

/-- For a $C$-pseudo-cone `K`, `x : E`, and `u ∈ interior (polarCone C)`, the positive ray
quadratic set along `u` is bounded below. -/
theorem bddBelow_ray_quad_inner {C : ProperCone ℝ E} {K : Set E} (hK : IsCPseudoCone C K)
    (x : E) {u : E} (hu : u ∈ interior (polarCone C : Set E)) :
    BddBelow {r : ℝ | ∃ t : ℝ, 0 < t ∧
      r = ⟪x, t • u⟫ + (1 / 2 : ℝ) * pseudoSupportFun K (t • u) ^ 2} := by
  set c : ℝ := -pseudoSupportFun K u
  have hc_pos : 0 < c := by
    have hpos := absPseudoSupportFun_pos hK hu; rwa [absPseudoSupportFun_def] at hpos
  have hu_eq : pseudoSupportFun K u = -c := by dsimp [c]; ring
  refine ⟨-(1 / 2 : ℝ) * (⟪x, u⟫ / c) ^ 2, ?_⟩; rintro _ ⟨t, ht, rfl⟩
  rw [real_inner_smul_right, pseudoSupportFun_smul_right K ht u, hu_eq]
  have heq : t * ⟪x, u⟫ + (1 / 2 : ℝ) * (t * -c) ^ 2 - -(1 / 2 : ℝ) * (⟪x, u⟫ / c) ^ 2 =
      (1 / 2 : ℝ) * (t * c + ⟪x, u⟫ / c) ^ 2 := by field_simp [hc_pos.ne']; ring
  nlinarith [sq_nonneg (t * c + ⟪x, u⟫ / c)]

private lemma sInf_ray_quad_inner_eq {C : ProperCone ℝ E} {K : Set E} (hK : IsCPseudoCone C K)
    {x : E} (hx : x ∈ C) {u : E} (hu : u ∈ interior (polarCone C : Set E)) :
    sInf {r : ℝ | ∃ t : ℝ, 0 < t ∧
      r = ⟪x, t • u⟫ + (1 / 2 : ℝ) * pseudoSupportFun K (t • u) ^ 2} =
      -(1 / 2 : ℝ) * (⟪x, u⟫ / (-pseudoSupportFun K u)) ^ 2 := by
  set c : ℝ := -pseudoSupportFun K u
  have hc_pos : 0 < c := by
    have hpos := absPseudoSupportFun_pos hK hu; rwa [absPseudoSupportFun_def] at hpos
  have hu_eq : pseudoSupportFun K u = -c := by dsimp [c]; ring
  have hxu_nonpos : ⟪x, u⟫ ≤ 0 := by
    rw [real_inner_comm]; exact mem_polarCone.mp (interior_subset hu) x hx
  have hset : {r : ℝ | ∃ t : ℝ, 0 < t ∧
      r = ⟪x, t • u⟫ + (1 / 2 : ℝ) * pseudoSupportFun K (t • u) ^ 2} =
      Set.range fun a : {a : ℝ // 0 < a} ↦ (⟪x, u⟫ / c) * a.1 + (1 / 2 : ℝ) * a.1 ^ 2 := by
    ext r; constructor
    · rintro ⟨t, ht, rfl⟩; refine ⟨⟨t * c, mul_pos ht hc_pos⟩, ?_⟩; dsimp only
      rw [real_inner_smul_right, pseudoSupportFun_smul_right K ht u, hu_eq]; field_simp [hc_pos.ne']
    · rintro ⟨a, rfl⟩; refine ⟨a.1 / c, div_pos a.2 hc_pos, ?_⟩; dsimp only
      rw [real_inner_smul_right, pseudoSupportFun_smul_right K (div_pos a.2 hc_pos) u, hu_eq]
      field_simp [hc_pos.ne']
  rw [hset]
  exact sInf_pos_linear_add_half_sq_of_nonpos (div_nonpos_of_nonpos_of_nonneg hxu_nonpos hc_pos.le)

/-- For salient `C`, the set of ray quadratic infima over `u ∈ interior (polarCone C)` is
nonempty. -/
theorem nonempty_sInf_ray_quad_inner {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient) (K : Set E) (x : E) :
    {s : ℝ | ∃ u ∈ interior (polarCone C : Set E),
      s = sInf {r : ℝ | ∃ t : ℝ, 0 < t ∧
        r = ⟪x, t • u⟫ + (1 / 2 : ℝ) * pseudoSupportFun K (t • u) ^ 2}}.Nonempty := by
  obtain ⟨u₀, hu₀⟩ := interior_polarCone_nonempty_of_salient hsal; exact ⟨_, u₀, hu₀, rfl⟩

/-- For a $C$-pseudo-cone `K` and `x ∈ C`, the set of ray quadratic infima over
`u ∈ interior (polarCone C)` is bounded above. -/
theorem bddAbove_sInf_ray_quad_inner {C : ProperCone ℝ E} {K : Set E} (hK : IsCPseudoCone C K)
    {x : E} (hx : x ∈ C) :
    BddAbove {s : ℝ | ∃ u ∈ interior (polarCone C : Set E),
      s = sInf {r : ℝ | ∃ t : ℝ, 0 < t ∧
        r = ⟪x, t • u⟫ + (1 / 2 : ℝ) * pseudoSupportFun K (t • u) ^ 2}} :=
  ⟨0, by rintro _ ⟨u, hu, rfl⟩; rw [sInf_ray_quad_inner_eq hK hx hu]
         nlinarith [sq_nonneg (⟪x, u⟫ / (-pseudoSupportFun K u))]⟩

/-- **Ray-infimum saddle identity for $\widetilde{h}_{K^*}$**: for salient `C`, a $C$-pseudo-cone
`K`, and `x ∈ C`, `-(1 / 2) * pseudoSupportFun (copolar K) x ^ 2` equals the supremum over
`u ∈ interior (polarCone C)` of the infimum over `t > 0` of
`⟪x, t • u⟫ + (1 / 2) * pseudoSupportFun K (t • u) ^ 2`. -/
theorem neg_half_sq_pseudoSupportFun_copolar_eq_sSup_sInf {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient) {K : Set E}
    (hK : IsCPseudoCone C K) {x : E} (hx : x ∈ C) :
    -(1 / 2 : ℝ) * pseudoSupportFun (copolar K) x ^ 2 =
      sSup {s : ℝ | ∃ u ∈ interior (polarCone C : Set E),
        s = sInf {r : ℝ | ∃ t : ℝ, 0 < t ∧
          r = ⟪x, t • u⟫ + (1 / 2 : ℝ) * pseudoSupportFun K (t • u) ^ 2}} := by
  have hKstar : IsCPseudoCone (polarCone C) (copolar K) := isCPseudoCone_copolar hsal hK
  have hxP : x ∈ polarCone (polarCone C) := by rwa [polarCone_polarCone]
  set S_out : Set ℝ := {s : ℝ | ∃ u ∈ interior (polarCone C : Set E),
    s = sInf {r : ℝ | ∃ t : ℝ, 0 < t ∧
      r = ⟪x, t • u⟫ + (1 / 2 : ℝ) * pseudoSupportFun K (t • u) ^ 2}}
  have hS_bdd : BddAbove S_out := bddAbove_sInf_ray_quad_inner hK hx
  have hSup_le : sSup S_out ≤ -(1 / 2 : ℝ) * pseudoSupportFun (copolar K) x ^ 2 :=
    csSup_le (nonempty_sInf_ray_quad_inner hsal K x) fun _ ⟨u, hu, hs⟩ ↦ by
      subst hs; rw [sInf_ray_quad_inner_eq hK hx hu]
      have hc_neg : pseudoSupportFun K u < 0 := by
        have hpos := absPseudoSupportFun_pos hK hu; rwa [absPseudoSupportFun_def, neg_pos] at hpos
      have hq_le : ⟪x, u⟫ / (-pseudoSupportFun K u) ≤ pseudoSupportFun (copolar K) x := by
        rw [pseudoSupportFun_copolar_eq_sSup_div_neg_pseudoSupportFun hsal hK hx]
        exact le_csSup (bddAbove_div_neg_pseudoSupportFun hx) ⟨u, interior_subset hu, hc_neg, rfl⟩
      nlinarith [pseudoSupportFun_nonpos hKstar.subset hxP,
        sq_nonneg (pseudoSupportFun (copolar K) x - ⟪x, u⟫ / (-pseudoSupportFun K u))]
  refine le_antisymm ?_ hSup_le; set M : ℝ := sSup S_out
  have hM_nonpos : M ≤ 0 :=
    hSup_le.trans (by nlinarith [sq_nonneg (pseudoSupportFun (copolar K) x)])
  obtain ⟨u₀, hu₀⟩ := interior_polarCone_nonempty_of_salient hsal
  set c₀ : ℝ := absPseudoSupportFun K u₀; have hc₀_pos : 0 < c₀ := absPseudoSupportFun_pos hK hu₀
  set v₀ : E := c₀⁻¹ • u₀
  have hv₀_int : v₀ ∈ interior (polarCone C : Set E) :=
    smul_mem_interior_properCone (inv_pos.mpr hc₀_pos) hu₀
  have hv₀_eq : pseudoSupportFun K v₀ = -1 := by
    have h1 : pseudoSupportFun K u₀ = -c₀ := by dsimp [c₀]; rw [absPseudoSupportFun_def, neg_neg]
    dsimp [v₀]; rw [pseudoSupportFun_smul_right K (inv_pos.mpr hc₀_pos) u₀, h1]
    field_simp [hc₀_pos.ne']
  have hlam_le : pseudoSupportFun (copolar K) x ≤ -Real.sqrt (-2 * M) := by
    rw [pseudoSupportFun_le_iff hKstar.nonempty hKstar.subset hxP]; intro w hw
    have hwP : w ∈ polarCone C := hKstar.subset hw
    have hw_le := (pseudoSupportFun_le_iff hK.nonempty hK.subset hwP).mpr (mem_copolar.mp hw)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set δ : ℝ := ε / (|⟪x, v₀⟫| + 1); have hδ_pos : 0 < δ := div_pos hε (by positivity)
    set wδ : E := w + δ • v₀
    have hwδ_int : wδ ∈ interior (polarCone C : Set E) :=
      add_mem_interior_properCone hwP (smul_mem_interior_properCone hδ_pos hv₀_int)
    have hwδ_sup : pseudoSupportFun K wδ ≤ -1 - δ := by
      have hsub := pseudoSupportFun_add_le hK.nonempty hK.subset hwP
        (interior_subset (smul_mem_interior_properCone hδ_pos hv₀_int))
      rw [pseudoSupportFun_smul_right K hδ_pos v₀, hv₀_eq] at hsub; linarith
    have hdenom_pos : 0 < -pseudoSupportFun K wδ := by linarith
    have hnum_nonneg : 0 ≤ -⟪x, wδ⟫ := by
      rw [neg_nonneg, real_inner_comm]; exact mem_polarCone.mp (interior_subset hwδ_int) x hx
    have hfrac_le : (-⟪x, wδ⟫) / (-pseudoSupportFun K wδ) ≤ -⟪x, wδ⟫ :=
      (div_le_iff₀ hdenom_pos).mpr (by nlinarith)
    have hq_ge : ⟪x, w⟫ + δ * ⟪x, v₀⟫ ≤ ⟪x, wδ⟫ / (-pseudoSupportFun K wδ) := by
      have h1 : ⟪x, wδ⟫ = ⟪x, w⟫ + δ * ⟪x, v₀⟫ := by
        dsimp [wδ]; rw [inner_add_right, real_inner_smul_right]
      linarith [show (-⟪x, wδ⟫) / (-pseudoSupportFun K wδ) = -(⟪x, wδ⟫ / (-pseudoSupportFun K wδ))
        by ring]
    have hs_le_M : -(1 / 2 : ℝ) * (⟪x, wδ⟫ / (-pseudoSupportFun K wδ)) ^ 2 ≤ M :=
      le_csSup hS_bdd ⟨wδ, hwδ_int, (sInf_ray_quad_inner_eq hK hx hwδ_int).symm⟩
    have hsq_ge : Real.sqrt (-2 * M) ^ 2 ≤ (-(⟪x, wδ⟫ / (-pseudoSupportFun K wδ))) ^ 2 := by
      rw [Real.sq_sqrt (by linarith)]; linarith
    have hq_nonpos := div_nonpos_of_nonpos_of_nonneg (by linarith : ⟪x, wδ⟫ ≤ 0) hdenom_pos.le
    have hsqrt_le : Real.sqrt (-2 * M) ≤ -(⟪x, wδ⟫ / (-pseudoSupportFun K wδ)) := by
      nlinarith [Real.sqrt_nonneg (-2 * M),
        sq_nonneg (-(⟪x, wδ⟫ / (-pseudoSupportFun K wδ)) - Real.sqrt (-2 * M))]
    have h2 := mul_le_mul_of_nonneg_left (neg_abs_le ⟪x, v₀⟫) hδ_pos.le
    have h3 : δ * (|⟪x, v₀⟫| + 1) = ε := div_mul_cancel₀ ε (by positivity)
    linarith [hδ_pos]
  have hsq : Real.sqrt (-2 * M) ^ 2 ≤ (-pseudoSupportFun (copolar K) x) ^ 2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2
  rw [Real.sq_sqrt (by linarith)] at hsq; linarith

end TildePseudoSupportDiscrepancyAndRepairs

/-! ### Planar counterexample witnesses (`ℝ^2`) -/

section PlanarBenchmarks

/-- Concrete smooth planar counterexample: on `hyperbolaPseudoConeFinTwo`, the Legendre–Fenchel
conjugate of `tildePseudoSupportFun` differs from `tildePseudoSupportFun` of the copolar set. -/
theorem fenchelConjugate_tildePseudoSupportFun_ne_hyperbolaPseudoConeFinTwo :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (tildePseudoSupportFun nonnegQuadrantFinTwo hyperbolaPseudoConeFinTwo) ≠
    tildePseudoSupportFun (polarCone nonnegQuadrantFinTwo)
      (copolar hyperbolaPseudoConeFinTwo) :=
  fenchelConjugate_tildePseudoSupportFun_ne salient_nonnegQuadrantFinTwo
    isCPseudoCone_hyperbolaPseudoConeFinTwo

/-- The vector `(1, -2)` does not belong to `nonnegQuadrantFinTwo`. -/
theorem notMem_nonnegQuadrantFinTwo_one_neg_two :
    (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, -2] ∉ nonnegQuadrantFinTwo := by
  rw [mem_nonnegQuadrantFinTwo]; intro h; linarith [show (0 : ℝ) ≤ -2 from h.2]

/-- At `x = (1, -2) ∉ nonnegQuadrantFinTwo`, `erealPseudoSupportFun` of
`copolar shiftedQuadrantFinTwo` equals `⊤`. -/
theorem erealPseudoSupportFun_copolar_shiftedQuadrantFinTwo_one_neg_two :
    erealPseudoSupportFun (copolar shiftedQuadrantFinTwo)
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, -2]) = ⊤ := by
  refine erealPseudoSupportFun_eq_top_of_notMem_polarCone
    (isCPseudoCone_copolar salient_nonnegQuadrantFinTwo isCPseudoCone_shiftedQuadrantFinTwo) ?_
  rw [polarCone_polarCone]; exact notMem_nonnegQuadrantFinTwo_one_neg_two

private lemma pseudoSupportFun_shiftedQuadrantFinTwo_of_mem_polarCone
    {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ polarCone nonnegQuadrantFinTwo) :
    pseudoSupportFun shiftedQuadrantFinTwo u = u 0 + u 1 := by
  have hK := isCPseudoCone_shiftedQuadrantFinTwo
  obtain ⟨hu0, hu1⟩ := mem_polarCone_nonnegQuadrantFinTwo.mp hu; refine le_antisymm ?_ ?_
  · rw [pseudoSupportFun_le_iff hK.nonempty hK.subset hu]
    intro y hy; rw [mem_shiftedQuadrantFinTwo] at hy; rw [inner_fin_two]; nlinarith
  · let p : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1]
    have hle := inner_le_pseudoSupportFun hK.subset hu
      (show p ∈ shiftedQuadrantFinTwo from ⟨le_rfl, le_rfl⟩)
    rw [inner_fin_two] at hle; simpa [p] using hle

/-- At `x = (1, -2) ∉ nonnegQuadrantFinTwo`, the level-$-1$ supremum for
`shiftedQuadrantFinTwo` equals `2` (contrasting with `erealPseudoSupportFun = ⊤`). -/
theorem sSup_level_neg_one_shiftedQuadrantFinTwo_one_neg_two :
    sSup {r : ℝ | ∃ u ∈ polarCone nonnegQuadrantFinTwo,
      pseudoSupportFun shiftedQuadrantFinTwo u = -1 ∧
      r = ⟪(EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, -2], u⟫} = 2 := by
  refine (IsGreatest.csSup_eq ⟨?_, ?_⟩)
  · let u₀ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, -1]
    have hu₀P : u₀ ∈ polarCone nonnegQuadrantFinTwo :=
      mem_polarCone_nonnegQuadrantFinTwo.mpr ⟨le_rfl, by change (-1 : ℝ) ≤ 0; norm_num⟩
    refine ⟨u₀, hu₀P, ?_, ?_⟩
    · rw [pseudoSupportFun_shiftedQuadrantFinTwo_of_mem_polarCone hu₀P]
      change (0 : ℝ) + (-1 : ℝ) = -1; norm_num
    · rw [inner_fin_two]; change (2 : ℝ) = 1 * 0 + (-2) * (-1); norm_num
  · rintro _ ⟨u, huP, hu_eq, rfl⟩
    rw [pseudoSupportFun_shiftedQuadrantFinTwo_of_mem_polarCone huP] at hu_eq
    obtain ⟨hu0, hu1⟩ := mem_polarCone_nonnegQuadrantFinTwo.mp huP
    rw [inner_fin_two]; change 1 * u 0 + (-2) * u 1 ≤ 2; linarith

/-- At `x = (1, -2) ∉ nonnegQuadrantFinTwo`, the homogeneous-quotient supremum for
`shiftedQuadrantFinTwo` also equals `2` (contrasting with `erealPseudoSupportFun = ⊤`). -/
theorem sSup_div_neg_shiftedQuadrantFinTwo_one_neg_two :
    sSup {r : ℝ | ∃ u ∈ polarCone nonnegQuadrantFinTwo,
      pseudoSupportFun shiftedQuadrantFinTwo u < 0 ∧
      r = ⟪(EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, -2], u⟫ /
        (-pseudoSupportFun shiftedQuadrantFinTwo u)} = 2 := by
  rw [← level_neg_one_eq_div_neg_pseudoSupportFun]
  exact sSup_level_neg_one_shiftedQuadrantFinTwo_one_neg_two

/-- At `x = (1, -2) ∉ nonnegQuadrantFinTwo`, the homogeneous-quotient supremum over all
`u ∈ polarCone nonnegQuadrantFinTwo \ {0}` for `shiftedQuadrantFinTwo` also equals `2`. -/
theorem sSup_div_neg_ne_zero_shiftedQuadrantFinTwo_one_neg_two :
    sSup {r : ℝ | ∃ u ∈ polarCone nonnegQuadrantFinTwo, u ≠ 0 ∧
      r = ⟪(EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, -2], u⟫ /
        (-pseudoSupportFun shiftedQuadrantFinTwo u)} = 2 := by
  have heq : {r : ℝ | ∃ u ∈ polarCone nonnegQuadrantFinTwo, u ≠ 0 ∧
      r = ⟪(EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, -2], u⟫ /
        (-pseudoSupportFun shiftedQuadrantFinTwo u)} =
    {r : ℝ | ∃ u ∈ polarCone nonnegQuadrantFinTwo,
      pseudoSupportFun shiftedQuadrantFinTwo u < 0 ∧
      r = ⟪(EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, -2], u⟫ /
        (-pseudoSupportFun shiftedQuadrantFinTwo u)} := by
    ext r; refine exists_congr fun u ↦ and_congr_right fun huP ↦ and_congr_left fun _ ↦ ?_
    rw [pseudoSupportFun_shiftedQuadrantFinTwo_of_mem_polarCone huP]
    obtain ⟨hu0, hu1⟩ := mem_polarCone_nonnegQuadrantFinTwo.mp huP
    refine ⟨fun hne ↦ lt_of_le_of_ne (by linarith) fun hsum ↦ hne ?_,
      fun hlt h0 ↦ by simp [h0] at hlt⟩
    ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, PiLp.zero_apply] <;> linarith
  rw [heq]
  exact sSup_div_neg_shiftedQuadrantFinTwo_one_neg_two

end PlanarBenchmarks

end Papers.arxiv_2407_17320
