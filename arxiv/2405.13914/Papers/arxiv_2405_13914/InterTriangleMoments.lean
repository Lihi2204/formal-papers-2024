module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhifei Yan, "The chromatic number of very
   dense random graphs", arXiv:2405.13914 (v1), https://arxiv.org/abs/2405.13914v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_13914.Asymptotics
public import Papers.arxiv_2405_13914.RucinskiSufficiency

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation

/-!
# Triangle Central Limit Theorem and Intersecting-Triangle Moment Bounds

This module formalizes the first half of Section 5 (`\label{section*}`) of Zhifei Yan,
*The chromatic number of very dense random graphs* (`arXiv:2405.13914v2`), under standard Lean
axioms:

1. **Triangle central limit theorem (`\label{cor:xnormal}`)**: standardized `cliqueNum 3 G` in
   `G(Fin n, q n)` converges in distribution to `gaussianReal 0 1` when `n⁻¹ ≪ q ≪ 1`.
2. **Intersecting-triangle sandwich and polynomial moments (`\label{eq:s(G)<x(G)<s(G)+y(G)}`,
   `\label{lem:y(G)}`, `\label{eq:ExyG}`)**: deterministic sandwich `|x(G) - s(G)| ≤ y(G)` and
   explicit polynomial bounds on `𝔼[y(G)]` and `𝔼[y(G)²]` in `G(Fin n, q)` for all `n` and `q`.
3. **Asymptotic moment bounds (`\label{lem:y(G)}`)**: `𝔼[y(G)] = o(n^{3/2} q^{3/2})` and
   `𝔼[y(G)²] = o(n³ q³)` whenever `q ≪ n^{-7/9}`.

## Main declarations

- `Papers.«arxiv-2405.13914».tendstoInDistribution_triangleCount_of_inv_isLittleO`
- `Papers.«arxiv-2405.13914».abs_cliqueNum_three_sub_maxTriangleMatchingSize_le`
- `Papers.«arxiv-2405.13914».integral_interTriangleCount_binomialRandom_le`
- `Papers.«arxiv-2405.13914».integral_sq_interTriangleCount_binomialRandom_le`
- `Papers.«arxiv-2405.13914».interTriangleCount_first_moment_isLittleO`
- `Papers.«arxiv-2405.13914».interTriangleCount_second_moment_isLittleO`

## Source correspondence

Corresponds to Section 5 (`\label{section*}`, `\label{cor:xnormal}`,
`\label{eq:s(G)<x(G)<s(G)+y(G)}`, `\label{lem:y(G)}`, `\label{eq:ExyG}`) of `arXiv:2405.13914v2`.
-/

public section

namespace Papers.arxiv_2405_13914

open Asymptotics Filter MeasureTheory ProbabilityTheory Real SimpleGraph unitInterval
open scoped ENNReal Finset NNReal ProbabilityTheory Topology

/-! ### 1. Asymptotic regime helpers and triangle central limit theorem (`\label{cor:xnormal}`) -/

/-- `cliqueNum 3 G` agrees with `G.triangleCount` on any finite simple graph with decidable
equality and adjacency. -/
theorem cliqueNum_three_eq_triangleCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    cliqueNum 3 G = G.triangleCount := by
  rw [cliqueNum_def, G.triangleCount_def]

/-- If `n⁻¹ = o(q n)` as `n → ∞`, then `n * q n → ∞`. -/
theorem tendsto_mul_atTop_of_inv_isLittleO {q : ℕ → unitInterval}
    (hq_lo : (fun n : ℕ ↦ (n : ℝ)⁻¹) =o[atTop] (fun n ↦ (q n : ℝ))) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (q n : ℝ)) atTop atTop := by
  refine tendsto_atTop.mpr fun M ↦ ?_
  let B : ℝ := max M 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  filter_upwards [hq_lo.bound (inv_pos.mpr hB), eventually_ge_atTop 1] with n hn hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le), Real.norm_of_nonneg (q n).2.1] at hn
  have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn hn_pos.le) hB.le
  rw [mul_inv_cancel₀ hn_pos.ne', mul_one, ← mul_assoc, ← mul_assoc, mul_comm B (n : ℝ),
    mul_assoc (n : ℝ), mul_inv_cancel₀ hB.ne', mul_one] at hmul
  exact (le_max_left M 1).trans hmul

private lemma tendsto_sq_mul_one_sub_atTop_of_isLittleO_one {q : ℕ → unitInterval}
    (hq_hi : (fun n : ℕ ↦ (q n : ℝ)) =o[atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (1 - (q n : ℝ))) atTop atTop := by
  have hq0 := (Asymptotics.isLittleO_const_iff (one_ne_zero : (1 : ℝ) ≠ 0)).mp hq_hi
  have h1q : Tendsto (fun n : ℕ ↦ 1 - (q n : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hq0
  have hev : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ 2 * (1 / 2) ≤ (n : ℝ) ^ 2 * (1 - (q n : ℝ)) := by
    filter_upwards [h1q.eventually (le_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1))] with n hn
    exact mul_le_mul_of_nonneg_left hn (sq_nonneg (n : ℝ))
  exact tendsto_atTop_mono' atTop hev (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
    tendsto_natCast_atTop_atTop).atTop_mul_const (by norm_num))

/-- If `q n = o(n^{-7/9})`, then `q n = o(1)`. -/
theorem isLittleO_one_of_isLittleO_rpow_neg_seven_ninths {q : ℕ → unitInterval}
    (hq : (fun n : ℕ ↦ (q n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(7 / 9 : ℝ)))) :
    (fun n : ℕ ↦ (q n : ℝ)) =o[atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
  hq.trans ((Asymptotics.isLittleO_const_iff (one_ne_zero : (1 : ℝ) ≠ 0)).mpr
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 7 / 9)).comp tendsto_natCast_atTop_atTop))

private lemma mul_rpow_isLittleO_of_isLittleO_rpow_neg_seven_ninths {q : ℕ → unitInterval}
    (hq : (fun n : ℕ ↦ (q n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(7 / 9 : ℝ))))
    {a b c d : ℝ} (hbd : d < b) (hd : 0 ≤ d) (hexp : a - c ≤ (7 / 9) * (b - d)) :
    (fun n : ℕ ↦ (n : ℝ) ^ a * (q n : ℝ) ^ b) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ c * (q n : ℝ) ^ d) := by
  refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
  let r : ℝ := b - d
  have hr_pos : 0 < r := sub_pos.mpr hbd
  have hb_pos : 0 < b := lt_of_le_of_lt hd hbd
  let δ : ℝ := ε ^ (1 / r)
  have hδ_pos : 0 < δ := rpow_pos_of_pos hε _
  have hδ_r : δ ^ r = ε := by rw [← rpow_mul hε.le, one_div_mul_cancel hr_pos.ne', rpow_one]
  filter_upwards [hq.bound hδ_pos, eventually_ge_atTop 1] with n hqn hn1
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn_ge1
  rw [Real.norm_of_nonneg (q n).2.1, Real.norm_of_nonneg (rpow_nonneg hn_pos.le _)] at hqn
  rw [Real.norm_of_nonneg (mul_nonneg (rpow_nonneg hn_pos.le a) (rpow_nonneg (q n).2.1 b)),
    Real.norm_of_nonneg (mul_nonneg (rpow_nonneg hn_pos.le c) (rpow_nonneg (q n).2.1 d))]
  rcases eq_or_lt_of_le (q n).2.1 with hq0 | hq_pos
  · rw [← hq0, zero_rpow hb_pos.ne', mul_zero]; positivity
  · have hqb : (q n : ℝ) ^ b = (q n : ℝ) ^ r * (q n : ℝ) ^ d := by
      rw [← rpow_add hq_pos]; congr 1; dsimp [r]; ring
    have hqr_le : (q n : ℝ) ^ r ≤ ε * (n : ℝ) ^ (-(7 / 9) * r) := by
      calc (q n : ℝ) ^ r ≤ (δ * (n : ℝ) ^ (-(7 / 9 : ℝ))) ^ r :=
            rpow_le_rpow hq_pos.le hqn hr_pos.le
        _ = ε * (n : ℝ) ^ (-(7 / 9) * r) := by
            rw [mul_rpow hδ_pos.le (rpow_nonneg hn_pos.le _), hδ_r, ← rpow_mul hn_pos.le]
    have hna_le : (n : ℝ) ^ a * (n : ℝ) ^ (-(7 / 9) * r) ≤ (n : ℝ) ^ c := by
      rw [← rpow_add hn_pos]; exact rpow_le_rpow_of_exponent_le hn_ge1 (by dsimp [r]; linarith)
    calc (n : ℝ) ^ a * (q n : ℝ) ^ b
        = (n : ℝ) ^ a * ((q n : ℝ) ^ r * (q n : ℝ) ^ d) := by rw [hqb]
      _ ≤ (n : ℝ) ^ a * ((ε * (n : ℝ) ^ (-(7 / 9) * r)) * (q n : ℝ) ^ d) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hqr_le (rpow_nonneg hq_pos.le d))
            (rpow_nonneg hn_pos.le a)
      _ = ε * ((n : ℝ) ^ a * (n : ℝ) ^ (-(7 / 9) * r)) * (q n : ℝ) ^ d := by ring
      _ ≤ ε * (n : ℝ) ^ c * (q n : ℝ) ^ d :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hna_le hε.le)
            (rpow_nonneg hq_pos.le d)
      _ = ε * ((n : ℝ) ^ c * (q n : ℝ) ^ d) := by ring

/-- If `q n = o(n^{-7/9})`, then `n * (q n)² → 0` as `n → ∞`. -/
theorem tendsto_mul_sq_zero_of_isLittleO_rpow_neg_seven_ninths {q : ℕ → unitInterval}
    (hq : (fun n : ℕ ↦ (q n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(7 / 9 : ℝ)))) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (q n : ℝ) ^ 2) atTop (𝓝 0) := by
  have h : (fun n : ℕ ↦ (n : ℝ) * (q n : ℝ) ^ 2) =o[atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
    (mul_rpow_isLittleO_of_isLittleO_rpow_neg_seven_ninths hq
      (a := 1) (b := 2) (c := 0) (d := 0) (by norm_num) (by norm_num) (by norm_num)).congr'
      (Filter.Eventually.of_forall fun n ↦ by simp) (Filter.Eventually.of_forall fun _ ↦ by simp)
  exact (Asymptotics.isLittleO_const_iff (one_ne_zero : (1 : ℝ) ≠ 0)).mp h

/-- **Triangle Central Limit Theorem**: for any edge-probability sequence `q : ℕ → unitInterval`
satisfying `n⁻¹ = o(q n)` and `q n = o(1)`, the standardized triangle count
`(cliqueNum 3 G - 𝔼[cliqueNum 3 G]) / √Var(cliqueNum 3 G)` under `G(Fin n, q n)` converges in
distribution to the standard normal distribution `gaussianReal 0 1`. -/
theorem tendstoInDistribution_triangleCount_of_inv_isLittleO {q : ℕ → unitInterval}
    (hq_lo : (fun n : ℕ ↦ (n : ℝ)⁻¹) =o[atTop] (fun n ↦ (q n : ℝ)))
    (hq_hi : (fun n : ℕ ↦ (q n : ℝ)) =o[atTop] (fun _ : ℕ ↦ (1 : ℝ)))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun n (G : SimpleGraph (Fin n)) ↦
        ((cliqueNum 3 G : ℝ) - ∫ G', (cliqueNum 3 G' : ℝ) ∂G(Fin n, q n)) /
          √(Var[fun G' : SimpleGraph (Fin n) ↦ (cliqueNum 3 G' : ℝ); G(Fin n, q n)]))
      atTop Z (fun n ↦ G(Fin n, q n)) P' := by
  classical
  have hfn (n : ℕ) : (fun G' : SimpleGraph (Fin n) ↦ (cliqueNum 3 G' : ℝ)) =
      (fun G' : SimpleGraph (Fin n) ↦ (G'.triangleCount : ℝ)) :=
    funext fun G' ↦ by exact_mod_cast cliqueNum_three_eq_triangleCount G'
  convert (tendstoInDistribution_triangleCount_iff (p := q) hZ).mpr
    ⟨tendsto_mul_atTop_of_inv_isLittleO hq_lo,
      tendsto_sq_mul_one_sub_atTop_of_isLittleO_one hq_hi⟩ using 2
  funext G; rw [hfn _, cliqueNum_three_eq_triangleCount]

/-! ### 2. Intersecting-triangle sandwich and moment bounds (`\label{lem:y(G)}`) -/

/-- Pointwise deterministic sandwich `|cliqueNum 3 G - maxTriangleMatchingSize G| ≤
interTriangleCount G` on any finite simple graph `G`. -/
theorem abs_cliqueNum_three_sub_maxTriangleMatchingSize_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    |(cliqueNum 3 G : ℝ) - (maxTriangleMatchingSize G : ℝ)| ≤ (interTriangleCount G : ℝ) := by
  classical
  have hlo : (maxTriangleMatchingSize G : ℝ) ≤ (cliqueNum 3 G : ℝ) := by
    exact_mod_cast (cliqueNum_def 3 G ▸ maxTriangleMatchingSize_le_card_cliqueFinset G)
  have hhi : (cliqueNum 3 G : ℝ) ≤
      (maxTriangleMatchingSize G : ℝ) + (interTriangleCount G : ℝ) := by
    exact_mod_cast (cliqueNum_def 3 G ▸
      card_cliqueFinset_three_le_maxTriangleMatchingSize_add_interTriangleCount G)
  rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
  linarith

private noncomputable def cliqueGraph {V : Type*} (s : Finset V) : SimpleGraph V :=
  fromEdgeSet {e : Sym2 V | ¬ e.IsDiag ∧ ∀ x ∈ e, x ∈ s}

private lemma cliqueGraph_adj {V : Type*} {s : Finset V} {u v : V} :
    (cliqueGraph s).Adj u v ↔ u ≠ v ∧ u ∈ s ∧ v ∈ s := by
  rw [cliqueGraph, fromEdgeSet_adj]
  simp only [Set.mem_ofPred_eq, Sym2.mk_isDiag_iff]
  refine ⟨fun ⟨⟨huv, hmem⟩, _⟩ ↦
      ⟨huv, hmem u (Sym2.mem_mk_left u v), hmem v (Sym2.mem_mk_right u v)⟩,
    fun ⟨huv, hu, hv⟩ ↦ ⟨⟨huv, fun x hx ↦ ?_⟩, huv⟩⟩
  rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption

private lemma isClique_iff_cliqueGraph_le {V : Type*} {G : SimpleGraph V} {s : Finset V} :
    G.IsClique (s : Set V) ↔ cliqueGraph s ≤ G :=
  ⟨fun hs _ _ hadj ↦
    let ⟨huv, hu, hv⟩ := cliqueGraph_adj.mp hadj; hs hu hv huv,
   fun hle _ hu _ hv huv ↦ hle (cliqueGraph_adj.mpr ⟨huv, hu, hv⟩)⟩

private lemma cliqueGraph_mono {V : Type*} {s t : Finset V} (hst : s ⊆ t) :
    cliqueGraph s ≤ cliqueGraph t := fun _ _ hadj ↦ by
  obtain ⟨huv, hu, hv⟩ := cliqueGraph_adj.mp hadj
  exact cliqueGraph_adj.mpr ⟨huv, hst hu, hst hv⟩

private lemma cliqueGraph_inf_eq {V : Type*} [DecidableEq V] (s t : Finset V) :
    cliqueGraph s ⊓ cliqueGraph t = cliqueGraph (s ∩ t) := by
  ext u v; simp only [inf_adj, cliqueGraph_adj, Finset.mem_inter]; tauto

private lemma edgeSet_cliqueGraph_ncard {V : Type*} (s : Finset V) :
    (cliqueGraph s).edgeSet.ncard = (#s).choose 2 := by
  classical
  let emb : Sym2 s ↪ Sym2 V := ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  have heq : (cliqueGraph s).edgeSet = emb '' {e : Sym2 s | ¬ e.IsDiag} := by
    ext e; induction e using Sym2.ind with | _ u v
    simp only [cliqueGraph, edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_ofPred_eq,
      Sym2.mem_diagSet, Sym2.mk_isDiag_iff, Set.mem_image, Sym2.exists, Subtype.exists, emb,
      Function.Embedding.coeFn_mk]
    refine ⟨fun ⟨⟨huv, hall⟩, _⟩ ↦ ⟨u, hall u (Sym2.mem_mk_left u v),
        v, hall v (Sym2.mem_mk_right u v), Subtype.coe_ne_coe.mp huv, rfl⟩, ?_⟩
    rintro ⟨a, ha, b, hb, hab, heq'⟩
    change (s(a, b) : Sym2 V) = s(u, v) at heq'
    have hne : u ≠ v := fun h ↦ by
      subst h
      exact Subtype.coe_ne_coe.mpr hab (Sym2.mk_isDiag_iff.mp (heq' ▸ Sym2.mk_isDiag_iff.mpr rfl))
    refine ⟨⟨hne, fun x hx ↦ ?_⟩, hne⟩
    rcases Sym2.mem_iff.mp (heq'.symm ▸ hx) with rfl | rfl <;> assumption
  rw [heq, Set.ncard_image_of_injective _ emb.injective]
  have hfin : {e : Sym2 s | ¬ e.IsDiag} =
      ((Finset.univ.filter fun e : Sym2 s ↦ ¬ e.IsDiag) : Set _) := by ext e; simp
  rw [hfin, Set.ncard_coe_finset,
    ← Fintype.card_of_subtype ((Finset.univ : Finset (Sym2 s)).filter (¬ ·.IsDiag))
      (p := fun x ↦ ¬ x.IsDiag) (fun x ↦ by simp),
    Sym2.card_subtype_not_diag, Fintype.card_coe]

private lemma indicator_one_sup_le {V : Type*} (H₁ H₂ G : SimpleGraph V) :
    ({G' : SimpleGraph V | H₁ ≤ G'}.indicator (1 : SimpleGraph V → ℝ) G) *
      ({G' : SimpleGraph V | H₂ ≤ G'}.indicator (1 : SimpleGraph V → ℝ) G) =
    ({G' : SimpleGraph V | H₁ ⊔ H₂ ≤ G'}.indicator (1 : SimpleGraph V → ℝ) G) := by
  by_cases h1 : H₁ ≤ G
  · by_cases h2 : H₂ ≤ G
    · have ha : ({G' : SimpleGraph V | H₁ ≤ G'}.indicator (1 : SimpleGraph V → ℝ) G) = 1 :=
        Set.indicator_of_mem (Set.mem_ofPred.mpr h1) _
      have hb : ({G' : SimpleGraph V | H₂ ≤ G'}.indicator (1 : SimpleGraph V → ℝ) G) = 1 :=
        Set.indicator_of_mem (Set.mem_ofPred.mpr h2) _
      have hc : ({G' : SimpleGraph V | H₁ ⊔ H₂ ≤ G'}.indicator (1 : SimpleGraph V → ℝ) G) = 1 :=
        Set.indicator_of_mem (Set.mem_ofPred.mpr (sup_le h1 h2)) _
      rw [ha, hb, hc, mul_one]
    · have hb : ({G' : SimpleGraph V | H₂ ≤ G'}.indicator (1 : SimpleGraph V → ℝ) G) = 0 :=
        Set.indicator_of_notMem h2 _
      have hc : ({G' : SimpleGraph V | H₁ ⊔ H₂ ≤ G'}.indicator (1 : SimpleGraph V → ℝ) G) = 0 :=
        Set.indicator_of_notMem (fun h : H₁ ⊔ H₂ ≤ G ↦ h2 (le_sup_right.trans h)) _
      rw [hb, hc, mul_zero]
  · have ha : ({G' : SimpleGraph V | H₁ ≤ G'}.indicator (1 : SimpleGraph V → ℝ) G) = 0 :=
      Set.indicator_of_notMem h1 _
    have hc : ({G' : SimpleGraph V | H₁ ⊔ H₂ ≤ G'}.indicator (1 : SimpleGraph V → ℝ) G) = 0 :=
      Set.indicator_of_notMem (fun h : H₁ ⊔ H₂ ≤ G ↦ h1 (le_sup_left.trans h)) _
    rw [ha, hc, zero_mul]

private lemma integral_sum_indicator_one_binomialRandom' {V ι : Type*} [Finite V]
    (q : unitInterval) (U : Finset ι) (P : ι → Set (SimpleGraph V))
    (hmeas : ∀ i ∈ U, MeasurableSet (P i)) :
    ∫ G : SimpleGraph V,
        (∑ i ∈ U, (P i).indicator (1 : SimpleGraph V → ℝ) G) ∂G(V, q) =
      ∑ i ∈ U, (G(V, q)).real (P i) := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum : (fun G : SimpleGraph V ↦
        ∑ i ∈ insert a s, (P i).indicator (1 : SimpleGraph V → ℝ) G) =
      (fun G ↦ (P a).indicator (1 : SimpleGraph V → ℝ) G +
        ∑ i ∈ s, (P i).indicator (1 : SimpleGraph V → ℝ) G) := by
      ext G; exact Finset.sum_insert ha
    rw [hsum, integral_add (integrable_binomialRandom_of_finite _ q)
      (integrable_binomialRandom_of_finite _ q),
      integral_indicator_one (hmeas a (Finset.mem_insert_self a s)),
      ih (fun i hi ↦ hmeas i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

private def interPairs (n : ℕ) : Finset (Finset (Fin n) × Finset (Fin n)) :=
  (((Finset.univ : Finset (Fin n)).powersetCard 3) ×ˢ
    ((Finset.univ : Finset (Fin n)).powersetCard 3)).filter
      fun p ↦ p.2 ≠ p.1 ∧ (p.1 ∩ p.2).Nonempty

private lemma interTriangleCount_le_sum_interPairs {n : ℕ} (G : SimpleGraph (Fin n)) :
    (interTriangleCount G : ℝ) ≤
      ∑ p ∈ interPairs n,
        ({G' : SimpleGraph (Fin n) | cliqueGraph p.1 ⊔ cliqueGraph p.2 ≤ G'} : Set _).indicator
          (1 : SimpleGraph (Fin n) → ℝ) G := by
  classical
  let T3 := (Finset.univ : Finset (Fin n)).powersetCard 3
  let f : Finset (Fin n) × Finset (Fin n) → ℝ := fun p ↦
    ({G' : SimpleGraph (Fin n) | cliqueGraph p.1 ⊔ cliqueGraph p.2 ≤ G'} : Set _).indicator
      (1 : SimpleGraph (Fin n) → ℝ) G
  have hmem_cl : ∀ t : Finset (Fin n), t ∈ G.cliqueFinset 3 ↔ t ∈ T3 ∧ cliqueGraph t ≤ G := by
    intro t
    simp [T3, Finset.mem_powersetCard, isNClique_iff, isClique_iff_cliqueGraph_le, and_comm]
  rw [interTriangleCount_def]
  have hsub_T3 : (G.cliqueFinset 3).filter
      (fun t ↦ ∃ t' ∈ G.cliqueFinset 3, t' ≠ t ∧ (t ∩ t').Nonempty) =
    T3.filter (fun t ↦ cliqueGraph t ≤ G ∧
      ∃ t' ∈ T3, cliqueGraph t' ≤ G ∧ t' ≠ t ∧ (t ∩ t').Nonempty) := by
    ext t; simp only [Finset.mem_filter, hmem_cl]
    exact ⟨fun ⟨⟨ht1, ht2⟩, t', ⟨ht'1, ht'2⟩, hne, hne2⟩ ↦ ⟨ht1, ht2, t', ht'1, ht'2, hne, hne2⟩,
      fun ⟨ht1, ht2, t', ht'1, ht'2, hne, hne2⟩ ↦ ⟨⟨ht1, ht2⟩, t', ⟨ht'1, ht'2⟩, hne, hne2⟩⟩
  rw [hsub_T3, Finset.card_filter, Nat.cast_sum]
  have hfiber : ∑ p ∈ interPairs n, f p =
      ∑ t ∈ T3, ∑ p ∈ (interPairs n).filter (fun p ↦ p.1 = t), f p :=
    (Finset.sum_fiberwise_of_maps_to
      (fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1) _).symm
  change _ ≤ ∑ p ∈ interPairs n, f p
  rw [hfiber]
  refine Finset.sum_le_sum fun t ht ↦ ?_
  split_ifs with hex
  · obtain ⟨htG, t', ht'T, ht'G, hne, hnonemp⟩ := hex
    have hp_mem : (t, t') ∈ (interPairs n).filter (fun p ↦ p.1 = t) :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨ht, ht'T⟩, hne, hnonemp⟩, rfl⟩
    have hval : f (t, t') = 1 :=
      Set.indicator_of_mem (Set.mem_ofPred.mpr (sup_le htG ht'G)) _
    rw [Nat.cast_one, ← hval]
    exact Finset.single_le_sum (f := f)
      (fun p _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) G) hp_mem
  · rw [Nat.cast_zero]
    exact Finset.sum_nonneg fun p _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) G

private lemma interPairs_card_and_edges {n : ℕ} {p : Finset (Fin n) × Finset (Fin n)}
    (hp : p ∈ interPairs n) :
    #p.1 = 3 ∧ #p.2 = 3 ∧ (#(p.1 ∩ p.2) = 1 ∨ #(p.1 ∩ p.2) = 2) ∧
      (#(p.1 ∪ p.2) = 4 ∨ #(p.1 ∪ p.2) = 5) ∧
      (cliqueGraph p.1 ⊔ cliqueGraph p.2).edgeSet.ncard = #(p.1 ∪ p.2) + 1 := by
  obtain ⟨hp_prod, hne, hnonemp⟩ := Finset.mem_filter.mp hp
  obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp_prod
  have hc1 : #p.1 = 3 := (Finset.mem_powersetCard.mp hp1).2
  have hc2 : #p.2 = 3 := (Finset.mem_powersetCard.mp hp2).2
  have hinter_pos : 1 ≤ #(p.1 ∩ p.2) := Finset.card_pos.mpr hnonemp
  have hinter_le : #(p.1 ∩ p.2) ≤ 3 :=
    (Finset.card_le_card Finset.inter_subset_left).trans hc1.le
  have hinter_ne3 : #(p.1 ∩ p.2) ≠ 3 := fun h3 ↦ hne <|
    (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hc2, h3])).symm.trans
      (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hc1, h3]))
  have hinter_cases : #(p.1 ∩ p.2) = 1 ∨ #(p.1 ∩ p.2) = 2 := by omega
  have hunion_add := Finset.card_union_add_card_inter p.1 p.2
  have hedge_inc := Set.ncard_union_add_ncard_inter
    (cliqueGraph p.1).edgeSet (cliqueGraph p.2).edgeSet
  rw [← SimpleGraph.edgeSet_sup, ← SimpleGraph.edgeSet_inf, cliqueGraph_inf_eq,
    edgeSet_cliqueGraph_ncard, edgeSet_cliqueGraph_ncard, edgeSet_cliqueGraph_ncard,
    hc1, hc2, show (3 : ℕ).choose 2 = 3 by decide] at hedge_inc
  refine ⟨hc1, hc2, hinter_cases, by rcases hinter_cases with h1 | h2 <;> omega, ?_⟩
  rcases hinter_cases with h1 | h2
  · rw [h1] at hunion_add hedge_inc
    have : (1 : ℕ).choose 2 = 0 := by decide
    omega
  · rw [h2] at hunion_add hedge_inc
    have : (2 : ℕ).choose 2 = 1 := by decide
    omega

/-- **Explicit first-moment upper bound for `interTriangleCount`**: for every `n : ℕ` and
`q : unitInterval`, the expected number of triangles sharing a vertex with another triangle in
`G(Fin n, q)` is at most `n ^ 5 * q ^ 6 + n ^ 4 * q ^ 5`. -/
theorem integral_interTriangleCount_binomialRandom_le (n : ℕ) (q : unitInterval) :
    ∫ G : SimpleGraph (Fin n), (interTriangleCount G : ℝ) ∂G(Fin n, q) ≤
      (n : ℝ) ^ 5 * (q : ℝ) ^ 6 + (n : ℝ) ^ 4 * (q : ℝ) ^ 5 := by
  classical
  let P : Finset (Fin n) × Finset (Fin n) → Set (SimpleGraph (Fin n)) :=
    fun p ↦ {G : SimpleGraph (Fin n) | cliqueGraph p.1 ⊔ cliqueGraph p.2 ≤ G}
  have hint_le : ∫ G : SimpleGraph (Fin n), (interTriangleCount G : ℝ) ∂G(Fin n, q) ≤
      ∑ p ∈ interPairs n, (G(Fin n, q)).real (P p) :=
    (integral_mono (integrable_binomialRandom_of_finite _ q)
      (integrable_binomialRandom_of_finite _ q) interTriangleCount_le_sum_interPairs).trans_eq
      (integral_sum_indicator_one_binomialRandom' q (interPairs n) P
        (fun _ _ ↦ (Set.toFinite _).measurableSet))
  refine hint_le.trans ?_
  have hfiber : ∑ p ∈ interPairs n, (G(Fin n, q)).real (P p) =
      ∑ k ∈ ({1, 2} : Finset ℕ),
        ∑ p ∈ (interPairs n).filter (fun p ↦ #(p.1 ∩ p.2) = k), (G(Fin n, q)).real (P p) := by
    refine (Finset.sum_fiberwise_of_maps_to (fun p hp ↦ ?_) _).symm
    rcases (interPairs_card_and_edges hp).2.2.1 with h1 | h2 <;> [simp [h1]; simp [h2]]
  rw [hfiber, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  have hprob : ∀ k : ℕ, ∀ p ∈ (interPairs n).filter (fun p ↦ #(p.1 ∩ p.2) = k),
      (G(Fin n, q)).real (P p) = (q : ℝ) ^ (7 - k) := fun k p hp ↦ by
    obtain ⟨hp_in, hpk⟩ := Finset.mem_filter.mp hp
    obtain ⟨hc1, hc2, _, _, hedge⟩ := interPairs_card_and_edges hp_in
    have hunion_c := Finset.card_union_add_card_inter p.1 p.2
    rw [binomialRandom_real_le q (Set.toFinite _), hedge]
    congr 1; omega
  rw [Finset.sum_congr rfl (hprob 1), Finset.sum_const, nsmul_eq_mul,
    Finset.sum_congr rfl (hprob 2), Finset.sum_const, nsmul_eq_mul]
  have hcard_bound : ∀ k : ℕ, k = 1 ∨ k = 2 →
      #((interPairs n).filter fun p ↦ #(p.1 ∩ p.2) = k) ≤
        n.choose 3 * 3 * n.choose (3 - k) := fun k hk ↦ by
    let T3 := (Finset.univ : Finset (Fin n)).powersetCard 3
    let Src := (T3.biUnion fun s ↦ (s.powersetCard k).image (fun J ↦ (s, J))) ×ˢ
      (Finset.univ : Finset (Fin n)).powersetCard (3 - k)
    have hsub : ((interPairs n).filter fun p ↦ #(p.1 ∩ p.2) = k) ⊆
        Src.image (fun x ↦ (x.1.1, x.1.2 ∪ x.2)) := fun p hp ↦ by
      obtain ⟨hp_in, hpk⟩ := Finset.mem_filter.mp hp
      obtain ⟨hc1, hc2, _⟩ := interPairs_card_and_edges hp_in
      refine Finset.mem_image.mpr ⟨((p.1, p.1 ∩ p.2), p.2 \ (p.1 ∩ p.2)), ?_,
        Prod.ext rfl (Finset.union_sdiff_of_subset Finset.inter_subset_right)⟩
      rw [Finset.mem_product, Finset.mem_biUnion]
      refine ⟨⟨p.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc1⟩,
        Finset.mem_image.mpr ⟨p.1 ∩ p.2,
          Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_left, hpk⟩, rfl⟩⟩,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩⟩
      rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hc2, hpk]
    have hbi_le : #(T3.biUnion fun s ↦ (s.powersetCard k).image (fun J ↦ (s, J))) ≤
        n.choose 3 * 3 := by
      refine Finset.card_biUnion_le.trans ?_
      have h3k : (3 : ℕ).choose k = 3 := by rcases hk with rfl | rfl <;> decide
      have hin : ∀ s ∈ T3, #((s.powersetCard k).image (fun J ↦ (s, J))) ≤ 3 := fun s hs ↦
        Finset.card_image_le.trans_eq
          (by rw [Finset.card_powersetCard, (Finset.mem_powersetCard.mp hs).2, h3k])
      exact (Finset.sum_le_sum hin).trans_eq
        (by rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Finset.card_fin])
    exact (Finset.card_le_card hsub).trans <| Finset.card_image_le.trans <| by
      rw [Finset.card_product, Finset.card_powersetCard, Finset.card_fin]
      exact Nat.mul_le_mul_right _ hbi_le
  have h6_ch3 : 6 * n.choose 3 ≤ n ^ 3 :=
    (show 6 = (3 : ℕ).factorial by decide) ▸
      Nat.descFactorial_eq_factorial_mul_choose n 3 ▸ Nat.descFactorial_le_pow n 3
  have h2_ch2 : 2 * n.choose 2 ≤ n ^ 2 :=
    (show 2 = (2 : ℕ).factorial by decide) ▸
      Nat.descFactorial_eq_factorial_mul_choose n 2 ▸ Nat.descFactorial_le_pow n 2
  have hF1_le : #((interPairs n).filter fun p ↦ #(p.1 ∩ p.2) = 1) ≤ n ^ 5 := by
    have hb := hcard_bound 1 (Or.inl rfl)
    have hmul := Nat.mul_le_mul h6_ch3 h2_ch2
    exact hb.trans ((by nlinarith : n.choose 3 * 3 * n.choose 2 ≤
      (6 * n.choose 3) * (2 * n.choose 2)).trans (by rw [← pow_add] at hmul; exact hmul))
  have hF2_le : #((interPairs n).filter fun p ↦ #(p.1 ∩ p.2) = 2) ≤ n ^ 4 := by
    have hb := hcard_bound 2 (Or.inr rfl)
    simp only [Nat.reduceSub, Nat.choose_one_right] at hb
    have hmul := Nat.mul_le_mul_right n h6_ch3
    exact hb.trans ((by nlinarith : n.choose 3 * 3 * n ≤ (6 * n.choose 3) * n).trans
      (by simpa [pow_succ] using hmul))
  exact add_le_add
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hF1_le) (pow_nonneg q.2.1 6))
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hF2_le) (pow_nonneg q.2.1 5))

private lemma two_le_ncard_incident_interPairs {n : ℕ} {p : Finset (Fin n) × Finset (Fin n)}
    (hp : p ∈ interPairs n) {v : Fin n} (hv : v ∈ p.1 ∪ p.2) :
    2 ≤ {e ∈ (cliqueGraph p.1 ⊔ cliqueGraph p.2).edgeSet | v ∈ e}.ncard := by
  obtain ⟨hc1, hc2, _⟩ := interPairs_card_and_edges hp
  have hex_t : ∃ t : Finset (Fin n), #t = 3 ∧ v ∈ t ∧
      cliqueGraph t ≤ cliqueGraph p.1 ⊔ cliqueGraph p.2 := by
    rcases Finset.mem_union.mp hv with hv1 | hv2
    · exact ⟨p.1, hc1, hv1, le_sup_left⟩
    · exact ⟨p.2, hc2, hv2, le_sup_right⟩
  obtain ⟨t, ht3, hvt, htle⟩ := hex_t
  obtain ⟨y, z, hyz, hyz_eq⟩ := Finset.card_eq_two.mp
    (by rw [Finset.card_erase_of_mem hvt, ht3] : #(t.erase v) = 2)
  obtain ⟨hyv, hyt⟩ := Finset.mem_erase.mp (hyz_eq ▸ Finset.mem_insert_self y {z})
  obtain ⟨hzv, hzt⟩ := Finset.mem_erase.mp
    (hyz_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z))
  have he_y : s(v, y) ∈ (cliqueGraph p.1 ⊔ cliqueGraph p.2).edgeSet :=
    (cliqueGraph p.1 ⊔ cliqueGraph p.2).mem_edgeSet.mpr
      (htle (cliqueGraph_adj.mpr ⟨hyv.symm, hvt, hyt⟩))
  have he_z : s(v, z) ∈ (cliqueGraph p.1 ⊔ cliqueGraph p.2).edgeSet :=
    (cliqueGraph p.1 ⊔ cliqueGraph p.2).mem_edgeSet.mpr
      (htle (cliqueGraph_adj.mpr ⟨hzv.symm, hvt, hzt⟩))
  have hpair_sub : ({s(v, y), s(v, z)} : Set (Sym2 (Fin n))) ⊆
      {e ∈ (cliqueGraph p.1 ⊔ cliqueGraph p.2).edgeSet | v ∈ e} := fun e he ↦ by
    rcases Set.mem_insert_iff.mp he with rfl | he'
    · exact ⟨he_y, Sym2.mem_mk_left v y⟩
    · rw [Set.mem_singleton_iff.mp he']; exact ⟨he_z, Sym2.mem_mk_left v z⟩
  have hpair_ne : (s(v, y) : Sym2 (Fin n)) ≠ s(v, z) := fun heq ↦ by
    rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨hvz, _⟩
    · exact hyz rfl
    · exact hzv hvz.symm
  exact (Set.ncard_pair hpair_ne).symm.trans_le (Set.ncard_le_ncard hpair_sub (Set.toFinite _))

private lemma quad_edgeSet_ncard_ge {n : ℕ}
    {q p : Finset (Fin n) × Finset (Fin n)} (hq : q ∈ interPairs n) (hp : p ∈ interPairs n) :
    let u := #((q.1 ∪ q.2) ∪ (p.1 ∪ p.2))
    (4 ≤ u ∧ u ≤ 10) ∧
      (if u ≤ 5 then u + 1 else u + 2) ≤
        ((cliqueGraph q.1 ⊔ cliqueGraph q.2) ⊔
          (cliqueGraph p.1 ⊔ cliqueGraph p.2)).edgeSet.ncard := by
  dsimp only
  obtain ⟨_, _, _, hV₁_cases, he₁⟩ := interPairs_card_and_edges hq
  obtain ⟨_, _, _, hV₂_cases, he₂⟩ := interPairs_card_and_edges hp
  set V₁ := q.1 ∪ q.2
  set V₂ := p.1 ∪ p.2
  set G₁ := cliqueGraph q.1 ⊔ cliqueGraph q.2
  set G₂ := cliqueGraph p.1 ⊔ cliqueGraph p.2
  set u := #(V₁ ∪ V₂) with hu_def
  have hu_ge4 : 4 ≤ u := by
    have hle : #V₁ ≤ u := Finset.card_le_card Finset.subset_union_left
    rcases hV₁_cases with h4 | h5 <;> omega
  have hu_le10 : u ≤ 10 := by
    have hle : u ≤ #V₁ + #V₂ := Finset.card_union_le V₁ V₂
    rcases hV₁_cases with h4 | h5 <;> rcases hV₂_cases with h4' | h5' <;> omega
  refine ⟨⟨hu_ge4, hu_le10⟩, ?_⟩
  have hG₁_supp : G₁ ≤ cliqueGraph V₁ :=
    sup_le (cliqueGraph_mono Finset.subset_union_left)
      (cliqueGraph_mono Finset.subset_union_right)
  have hG₂_supp : G₂ ≤ cliqueGraph V₂ :=
    sup_le (cliqueGraph_mono Finset.subset_union_left)
      (cliqueGraph_mono Finset.subset_union_right)
  have hu_sdiff : u = #V₁ + #(V₂ \ V₁) := by
    rw [hu_def, ← Finset.union_sdiff_self_eq_union,
      Finset.card_union_of_disjoint Finset.disjoint_sdiff]
  by_cases hd0 : #(V₂ \ V₁) = 0
  · have hmono := Set.ncard_le_ncard
      (SimpleGraph.edgeSet_mono (le_sup_left : G₁ ≤ G₁ ⊔ G₂)) (Set.toFinite _)
    split_ifs <;> rcases hV₁_cases with h4 | h5 <;> omega
  · by_cases hd1 : #(V₂ \ V₁) = 1
    · obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hd1
      obtain ⟨hv₂, hv₁⟩ := Finset.mem_sdiff.mp (hv_eq ▸ Finset.mem_singleton_self v)
      let Ev : Set (Sym2 (Fin n)) := {e ∈ G₂.edgeSet | v ∈ e}
      have hEv_ge : 2 ≤ Ev.ncard := two_le_ncard_incident_interPairs hp hv₂
      have hdisj : Disjoint G₁.edgeSet Ev := Set.disjoint_left.mpr fun e he₁' hev ↦ by
        induction e using Sym2.ind with | _ a b
        obtain ⟨_, ha, hb⟩ := cliqueGraph_adj.mp (hG₁_supp (G₁.mem_edgeSet.mp he₁'))
        rcases Sym2.mem_iff.mp hev.2 with rfl | rfl <;> [exact hv₁ ha; exact hv₁ hb]
      have hsub : G₁.edgeSet ∪ Ev ⊆ (G₁ ⊔ G₂).edgeSet := by
        rw [SimpleGraph.edgeSet_sup G₁ G₂]
        exact Set.union_subset_union_right _ fun _ he ↦ he.1
      have hnc := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), he₁] at hnc
      split_ifs <;> omega
    · by_cases hd2 : #(V₂ \ V₁) = 2
      · obtain ⟨x, y, hxy, hxy_eq⟩ := Finset.card_eq_two.mp hd2
        obtain ⟨hx₂, hx₁⟩ := Finset.mem_sdiff.mp (hxy_eq ▸ Finset.mem_insert_self x {y})
        obtain ⟨hy₂, hy₁⟩ := Finset.mem_sdiff.mp
          (hxy_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
        let Ex : Set (Sym2 (Fin n)) := {e ∈ G₂.edgeSet | x ∈ e}
        let Ey : Set (Sym2 (Fin n)) := {e ∈ G₂.edgeSet | y ∈ e}
        have hEx_ge : 2 ≤ Ex.ncard := two_le_ncard_incident_interPairs hp hx₂
        have hEy_ge : 2 ≤ Ey.ncard := two_le_ncard_incident_interPairs hp hy₂
        have hinter_le1 : (Ex ∩ Ey).ncard ≤ 1 := by
          have hsub_xy : Ex ∩ Ey ⊆ {s(x, y)} := fun e ⟨hex, hey⟩ ↦
            Set.mem_singleton_iff.mpr ((Sym2.mem_and_mem_iff hxy).mp ⟨hex.2, hey.2⟩)
          exact (Set.ncard_le_ncard hsub_xy (Set.toFinite _)).trans (by simp)
        have hex_ey := Set.ncard_union_add_ncard_inter Ex Ey (Set.toFinite _) (Set.toFinite _)
        have hdisj : Disjoint G₁.edgeSet (Ex ∪ Ey) := Set.disjoint_left.mpr fun e he₁' hexy ↦ by
          induction e using Sym2.ind with | _ a b
          obtain ⟨_, ha, hb⟩ := cliqueGraph_adj.mp (hG₁_supp (G₁.mem_edgeSet.mp he₁'))
          rcases hexy with hex | hey
          · rcases Sym2.mem_iff.mp hex.2 with rfl | rfl <;> [exact hx₁ ha; exact hx₁ hb]
          · rcases Sym2.mem_iff.mp hey.2 with rfl | rfl <;> [exact hy₁ ha; exact hy₁ hb]
        have hsub : G₁.edgeSet ∪ (Ex ∪ Ey) ⊆ (G₁ ⊔ G₂).edgeSet := by
          rw [SimpleGraph.edgeSet_sup G₁ G₂]
          exact Set.union_subset_union_right _ (Set.union_subset (fun _ he ↦ he.1) fun _ he ↦ he.1)
        have hnc := Set.ncard_le_ncard hsub (Set.toFinite _)
        rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), he₁] at hnc
        split_ifs <;> omega
      · have hd_ge3 : 3 ≤ #(V₂ \ V₁) := by omega
        have hsdiff_inter := Finset.card_sdiff_add_card_inter V₂ V₁
        rw [Finset.inter_comm] at hsdiff_inter
        have hb_le2 : #(V₁ ∩ V₂) ≤ 2 := by rcases hV₂_cases with h4' | h5' <;> omega
        have hinf_supp : G₁ ⊓ G₂ ≤ cliqueGraph (V₁ ∩ V₂) :=
          (inf_le_inf hG₁_supp hG₂_supp).trans (cliqueGraph_inf_eq V₁ V₂).le
        have hinter_edges : (G₁.edgeSet ∩ G₂.edgeSet).ncard ≤ (#(V₁ ∩ V₂)).choose 2 := by
          rw [← SimpleGraph.edgeSet_inf, ← edgeSet_cliqueGraph_ncard (V₁ ∩ V₂)]
          exact Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hinf_supp) (Set.toFinite _)
        have hinc_edges := Set.ncard_union_add_ncard_inter
          G₁.edgeSet G₂.edgeSet (Set.toFinite _) (Set.toFinite _)
        rw [← SimpleGraph.edgeSet_sup G₁ G₂, he₁, he₂] at hinc_edges
        have hunion_verts : u + #(V₁ ∩ V₂) = #V₁ + #V₂ := Finset.card_union_add_card_inter V₁ V₂
        have hch_le : (#(V₁ ∩ V₂)).choose 2 ≤ (if #(V₁ ∩ V₂) = 2 then 1 else 0) := by
          interval_cases #(V₁ ∩ V₂) <;> decide
        split_ifs at hch_le ⊢ <;> omega

/-- **Explicit second-moment upper bound for `interTriangleCount`**: for every `n : ℕ` and
`q : unitInterval`, `𝔼[(interTriangleCount G)²]` under `G(Fin n, q)` is bounded above by the
explicit `7`-term polynomial in `(n, q)` over vertex-union sizes `u ∈ {4, …, 10}` with edge
exponents `5, 6, 8, 9, 10, 11, 12`. -/
theorem integral_sq_interTriangleCount_binomialRandom_le (n : ℕ) (q : unitInterval) :
    ∫ G : SimpleGraph (Fin n), (interTriangleCount G : ℝ) ^ 2 ∂G(Fin n, q) ≤
      ∑ u ∈ Finset.Icc 4 10,
        ((u.choose 3 ^ 4 : ℕ) : ℝ) * (n : ℝ) ^ u *
          (q : ℝ) ^ (if u ≤ 5 then u + 1 else u + 2) := by
  classical
  let Q := interPairs n ×ˢ interPairs n
  let HG : (Finset (Fin n) × Finset (Fin n)) × (Finset (Fin n) × Finset (Fin n)) →
      SimpleGraph (Fin n) :=
    fun x ↦ (cliqueGraph x.1.1 ⊔ cliqueGraph x.1.2) ⊔ (cliqueGraph x.2.1 ⊔ cliqueGraph x.2.2)
  let UG : (Finset (Fin n) × Finset (Fin n)) × (Finset (Fin n) × Finset (Fin n)) →
      Finset (Fin n) :=
    fun x ↦ (x.1.1 ∪ x.1.2) ∪ (x.2.1 ∪ x.2.2)
  let P : (Finset (Fin n) × Finset (Fin n)) × (Finset (Fin n) × Finset (Fin n)) →
      Set (SimpleGraph (Fin n)) := fun x ↦ {G : SimpleGraph (Fin n) | HG x ≤ G}
  have hpt_sq : ∀ G : SimpleGraph (Fin n),
      (interTriangleCount G : ℝ) ^ 2 ≤
        ∑ x ∈ Q, (P x).indicator (1 : SimpleGraph (Fin n) → ℝ) G := fun G ↦ by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (interTriangleCount_le_sum_interPairs G) 2).trans_eq ?_
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
    exact Finset.sum_congr rfl fun x _ ↦
      indicator_one_sup_le (cliqueGraph x.1.1 ⊔ cliqueGraph x.1.2)
        (cliqueGraph x.2.1 ⊔ cliqueGraph x.2.2) G
  have hint_le : ∫ G : SimpleGraph (Fin n), (interTriangleCount G : ℝ) ^ 2 ∂G(Fin n, q) ≤
      ∑ x ∈ Q, (G(Fin n, q)).real (P x) :=
    (integral_mono (integrable_binomialRandom_of_finite _ q)
      (integrable_binomialRandom_of_finite _ q) hpt_sq).trans_eq
      (integral_sum_indicator_one_binomialRandom' q Q P
        (fun _ _ ↦ (Set.toFinite _).measurableSet))
  refine hint_le.trans ?_
  have hfiber : ∑ x ∈ Q, (G(Fin n, q)).real (P x) =
      ∑ u ∈ Finset.Icc 4 10, ∑ x ∈ Q.filter (fun x ↦ #(UG x) = u), (G(Fin n, q)).real (P x) := by
    refine (Finset.sum_fiberwise_of_maps_to (fun x hx ↦ ?_) _).symm
    obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp hx
    obtain ⟨⟨hge4, hle10⟩, _⟩ := quad_edgeSet_ncard_ge hx1 hx2
    exact Finset.mem_Icc.mpr ⟨hge4, hle10⟩
  rw [hfiber]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  have hterm_le : ∀ x ∈ Q.filter (fun x ↦ #(UG x) = u),
      (G(Fin n, q)).real (P x) ≤ (q : ℝ) ^ (if u ≤ 5 then u + 1 else u + 2) := fun x hx ↦ by
    obtain ⟨hxQ, hxu⟩ := Finset.mem_filter.mp hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp hxQ
    obtain ⟨_, hedge_ge⟩ := quad_edgeSet_ncard_ge hx1 hx2
    rw [binomialRandom_real_le q (Set.toFinite _), ← hxu]
    exact pow_le_pow_of_le_one q.2.1 q.2.2 hedge_ge
  have hcard_Qu : #(Q.filter (fun x ↦ #(UG x) = u)) ≤ u.choose 3 ^ 4 * n ^ u := by
    let Box := ((Finset.univ : Finset (Fin n)).powersetCard u).biUnion fun W ↦
      (W.powersetCard 3 ×ˢ W.powersetCard 3) ×ˢ (W.powersetCard 3 ×ˢ W.powersetCard 3)
    have hsub : Q.filter (fun x ↦ #(UG x) = u) ⊆ Box := fun x hx ↦ by
      obtain ⟨hxQ, hxu⟩ := Finset.mem_filter.mp hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp hxQ
      obtain ⟨hc11, hc12, _⟩ := interPairs_card_and_edges hx1
      obtain ⟨hc21, hc22, _⟩ := interPairs_card_and_edges hx2
      rw [Finset.mem_biUnion]
      refine ⟨UG x, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hxu⟩, ?_⟩
      simp only [Finset.mem_product, Finset.mem_powersetCard, UG]
      exact ⟨⟨⟨Finset.subset_union_left.trans Finset.subset_union_left, hc11⟩,
          ⟨Finset.subset_union_right.trans Finset.subset_union_left, hc12⟩⟩,
        ⟨⟨Finset.subset_union_left.trans Finset.subset_union_right, hc21⟩,
          ⟨Finset.subset_union_right.trans Finset.subset_union_right, hc22⟩⟩⟩
    have hBox_le : #Box ≤ n.choose u * (u.choose 3 ^ 4) := by
      refine Finset.card_biUnion_le.trans ?_
      have hinner : ∀ W ∈ (Finset.univ : Finset (Fin n)).powersetCard u,
          #((W.powersetCard 3 ×ˢ W.powersetCard 3) ×ˢ
            (W.powersetCard 3 ×ˢ W.powersetCard 3)) = u.choose 3 ^ 4 := fun W hW ↦ by
        simp only [Finset.card_product, Finset.card_powersetCard,
          (Finset.mem_powersetCard.mp hW).2]
        ring
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul,
        Finset.card_powersetCard, Finset.card_fin]
    have hch_u : n.choose u ≤ n ^ u :=
      (Nat.choose_le_descFactorial n u).trans (Nat.descFactorial_le_pow n u)
    exact (Finset.card_le_card hsub).trans
      (hBox_le.trans ((Nat.mul_comm _ _).trans_le (Nat.mul_le_mul_left _ hch_u)))
  calc ∑ x ∈ Q.filter (fun x ↦ #(UG x) = u), (G(Fin n, q)).real (P x)
      ≤ ∑ _ ∈ Q.filter (fun x ↦ #(UG x) = u), (q : ℝ) ^ (if u ≤ 5 then u + 1 else u + 2) :=
        Finset.sum_le_sum hterm_le
    _ = (#(Q.filter (fun x ↦ #(UG x) = u)) : ℝ) * (q : ℝ) ^ (if u ≤ 5 then u + 1 else u + 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((u.choose 3 ^ 4 : ℕ) : ℝ) * (n : ℝ) ^ u *
          (q : ℝ) ^ (if u ≤ 5 then u + 1 else u + 2) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_Qu) (pow_nonneg q.2.1 _)

/-- **First-moment asymptotic bound for `interTriangleCount`**: if `q n = o(n^{-7/9})`, then
`𝔼[interTriangleCount G] = o(n^{3/2} q^{3/2})` under `G(Fin n, q n)`. -/
theorem interTriangleCount_first_moment_isLittleO {q : ℕ → unitInterval}
    (hq : (fun n : ℕ ↦ (q n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(7 / 9 : ℝ)))) :
    (fun n : ℕ ↦ ∫ G : SimpleGraph (Fin n), (interTriangleCount G : ℝ) ∂G(Fin n, q n)) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ ((3 : ℝ) / 2) * (q n : ℝ) ^ ((3 : ℝ) / 2)) := by
  have h56 : (fun n : ℕ ↦ (n : ℝ) ^ 5 * (q n : ℝ) ^ 6) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ ((3 : ℝ) / 2) * (q n : ℝ) ^ ((3 : ℝ) / 2)) :=
    (mul_rpow_isLittleO_of_isLittleO_rpow_neg_seven_ninths hq
      (a := 5) (b := 6) (c := 3 / 2) (d := 3 / 2) (by norm_num) (by norm_num) (by norm_num)).congr'
      (Filter.Eventually.of_forall fun n ↦ by simp) .rfl
  have h45 : (fun n : ℕ ↦ (n : ℝ) ^ 4 * (q n : ℝ) ^ 5) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ ((3 : ℝ) / 2) * (q n : ℝ) ^ ((3 : ℝ) / 2)) :=
    (mul_rpow_isLittleO_of_isLittleO_rpow_neg_seven_ninths hq
      (a := 4) (b := 5) (c := 3 / 2) (d := 3 / 2) (by norm_num) (by norm_num) (by norm_num)).congr'
      (Filter.Eventually.of_forall fun n ↦ by simp) .rfl
  refine Asymptotics.IsBigO.trans_isLittleO (Asymptotics.IsBigO.of_bound 1 ?_) (h56.add h45)
  refine Filter.Eventually.of_forall fun n ↦ ?_
  have hq_nn : 0 ≤ (q n : ℝ) := (q n).2.1
  rw [one_mul, Real.norm_of_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _),
    Real.norm_of_nonneg (by positivity)]
  exact integral_interTriangleCount_binomialRandom_le n (q n)

/-- **Second-moment asymptotic bound for `interTriangleCount`**: if `q n = o(n^{-7/9})`, then
`𝔼[(interTriangleCount G)²] = o(n ^ 3 * q ^ 3)` under `G(Fin n, q n)`. -/
theorem interTriangleCount_second_moment_isLittleO {q : ℕ → unitInterval}
    (hq : (fun n : ℕ ↦ (q n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(7 / 9 : ℝ)))) :
    (fun n : ℕ ↦ ∫ G : SimpleGraph (Fin n), (interTriangleCount G : ℝ) ^ 2 ∂G(Fin n, q n))
      =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 3 * (q n : ℝ) ^ 3) := by
  have hsum : (fun n : ℕ ↦ ∑ u ∈ Finset.Icc 4 10,
      ((u.choose 3 ^ 4 : ℕ) : ℝ) * (n : ℝ) ^ u *
        (q n : ℝ) ^ (if u ≤ 5 then u + 1 else u + 2)) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 3 * (q n : ℝ) ^ 3) := by
    rw [← Finset.sum_fn]
    refine Asymptotics.IsLittleO.sum fun u hu ↦ ?_
    obtain ⟨hge4, hle10⟩ := Finset.mem_Icc.mp hu
    let eu : ℕ := if u ≤ 5 then u + 1 else u + 2
    have h1 : (3 : ℝ) < (eu : ℝ) := by dsimp [eu]; interval_cases u <;> norm_num
    have h2 : (u : ℝ) - 3 ≤ (7 / 9) * ((eu : ℝ) - 3) := by
      dsimp [eu]; interval_cases u <;> norm_num
    have h_mon : (fun n : ℕ ↦ (n : ℝ) ^ u * (q n : ℝ) ^ eu) =o[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ 3 * (q n : ℝ) ^ 3) :=
      (mul_rpow_isLittleO_of_isLittleO_rpow_neg_seven_ninths hq
        (a := u) (b := eu) (c := 3) (d := 3) h1 (by norm_num) h2).congr'
        (Filter.Eventually.of_forall fun n ↦ by simp [rpow_natCast])
        (Filter.Eventually.of_forall fun n ↦ by simp)
    exact (h_mon.const_mul_left ((u.choose 3 ^ 4 : ℕ) : ℝ)).congr'
      (Filter.Eventually.of_forall fun n ↦ by dsimp [eu]; ring) .rfl
  refine Asymptotics.IsBigO.trans_isLittleO (Asymptotics.IsBigO.of_bound 1 ?_) hsum
  refine Filter.Eventually.of_forall fun n ↦ ?_
  have hq_nn : 0 ≤ (q n : ℝ) := (q n).2.1
  rw [one_mul, Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _),
    Real.norm_of_nonneg (Finset.sum_nonneg fun u _ ↦ by positivity)]
  exact integral_sq_interTriangleCount_binomialRandom_le n (q n)

end Papers.arxiv_2405_13914
