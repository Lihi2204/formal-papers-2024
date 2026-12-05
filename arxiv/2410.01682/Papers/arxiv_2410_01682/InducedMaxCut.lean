module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: EERO RÄTY, ISTVÁN TOMON, "Large cuts in
   hypergraphs via energy", arXiv:2410.01682, https://arxiv.org/abs/2410.01682, DOI:
   https://doi.org/10.1017/s0305004125000362. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_01682.InducedMaxCutSetup

/-!
# Induced Max-`3`-Cut Surplus Bound via Colored Sampling and Energy

This module formalizes Section 5 (`\label{lemma:main_cut}`, restated from `\label{thm:main}` in
Section 1) of Eero Räty and István Tomon, *Large Cuts in Hypergraphs via Energy*
(`arXiv:2410.01682`), under standard Lean axioms on `MultiHypergraph V E`:

1. **Induced degree–codegree `3`-cut surplus lower bound** (`\label{thm:main}` /
   `\label{lemma:main_cut}`): decomposing vertices around `Q ⊆ (H.induce S₀).verts` meeting at least
   `4 / 9` of `(H.induce S₀).edges` in singletons, conditioning on `X \ Q`, and applying
   `expected_cutSurplus_add_sampled_ge_explicit` over `X ∩ Q` gives
   `(1 / 50000000) * m / (√(Δ₀ * D₀) * (Real.log m) ^ 2) ≤ H.surplus 3 3` whenever
   `2 ≤ m = #(H.induce S₀).edges`, `(H.induce S₀).maxDegree ≤ Δ₀`, and
   `(H.induce S₀).maxPairCodegree ≤ D₀`.
2. **Intended-domain joint non-vacuity witness** (`exists_inducedMaxCut_witness`) on `K_4^{(3)}`
   (`MultiHypergraph.completeTripleFin4`).

## Main declarations

- `Papers.arxiv_2410_01682.surplus_three_ge_div_sqrt_deg_codeg_of_induce_explicit`
- `Papers.arxiv_2410_01682.surplus_three_ge_div_sqrt_deg_codeg_of_induce_eq_explicit`
- `Papers.arxiv_2410_01682.exists_const_surplus_three_ge_div_sqrt_deg_codeg_of_induce`
- `Papers.arxiv_2410_01682.exists_const_surplus_three_ge_div_sqrt_deg_codeg_of_induce_le`
- `Papers.arxiv_2410_01682.exists_kCutCard_three_ge_of_induce`
- `Papers.arxiv_2410_01682.exists_inducedMaxCut_witness`

## Source correspondence

- `main.tex`:
  - Section 1 (`\label{thm:main}`, lines 140–143) and Section 5 (`\label{lemma:main_cut}`, lines
    481–538): `surplus_three_ge_div_sqrt_deg_codeg_of_induce_explicit`,
    `exists_const_surplus_three_ge_div_sqrt_deg_codeg_of_induce`,
    `exists_kCutCard_three_ge_of_induce`.

## Formalization Notes

- The proof of `\label{lemma:main_cut}` in `main.tex` line 526
  uses `\surp(\mathbf{G}^*[V]) = \surp(M + \mathbf{B})`, which carries a factor of `2` under the
  ordered-pair matrix surplus convention (line 313 vs. line 307). `InducedMaxCutSetup` tracks the
  exact `1 / 2` factor in `gStar_induce_surplus_ge`, so the `Ω(·)` bound here holds with explicit
  constant `1 / 50000000` (see `README.md#formalization-notes`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Finset ProbabilityTheory unitInterval

namespace Papers.arxiv_2410_01682

section InducedMaxCutTheorem

private def sampleVertsAll {V E : Type*} [DecidableEq V] (H : MultiHypergraph V E)
    (ω : H.verts → ℕ) : Finset V :=
  H.verts.filter fun v ↦ ∃ hv : v ∈ H.verts, ω ⟨v, hv⟩ = 1

private def sampleVertsAllBool {V E : Type*} [DecidableEq V] (H : MultiHypergraph V E)
    (b : H.verts → Bool) : Finset V :=
  H.verts.filter fun v ↦ ∃ hv : v ∈ H.verts, b ⟨v, hv⟩ = true

private lemma sampleVertsAll_eq_bool {V E : Type*} [DecidableEq V] (H : MultiHypergraph V E)
    (ω : H.verts → ℕ) :
    sampleVertsAll H ω = sampleVertsAllBool H (fun u ↦ decide (ω u = 1)) := by
  ext v; simp [sampleVertsAll, sampleVertsAllBool]

private def sampleVertsIn {V E : Type*} [DecidableEq V] (H : MultiHypergraph V E) (Q : Finset V)
    (ω : {u : H.verts // u.1 ∈ Q} → ℕ) : Finset V :=
  Q.filter fun v ↦ ∃ hv : v ∈ H.verts, ∃ hvQ : v ∈ Q, ω ⟨⟨v, hv⟩, hvQ⟩ = 1

private def sampleVertsInBool {V E : Type*} [DecidableEq V] (H : MultiHypergraph V E)
    (Q : Finset V) (b : {u : H.verts // u.1 ∈ Q} → Bool) : Finset V :=
  Q.filter fun v ↦ ∃ hv : v ∈ H.verts, ∃ hvQ : v ∈ Q, b ⟨⟨v, hv⟩, hvQ⟩ = true

private lemma sampleVertsIn_eq_bool {V E : Type*} [DecidableEq V] (H : MultiHypergraph V E)
    (Q : Finset V) (ω : {u : H.verts // u.1 ∈ Q} → ℕ) :
    sampleVertsIn H Q ω = sampleVertsInBool H Q (fun u ↦ decide (ω u = 1)) := by
  ext v; simp [sampleVertsIn, sampleVertsInBool]

private def sampleVertsOut {V E : Type*} [DecidableEq V] (H : MultiHypergraph V E) (Q : Finset V)
    (ω : {u : H.verts // u.1 ∉ Q} → ℕ) : Finset V :=
  (H.verts \ Q).filter fun v ↦ ∃ hv : v ∈ H.verts, ∃ hvQ : v ∉ Q, ω ⟨⟨v, hv⟩, hvQ⟩ = 1

private def sampleVertsOutBool {V E : Type*} [DecidableEq V] (H : MultiHypergraph V E)
    (Q : Finset V) (b : {u : H.verts // u.1 ∉ Q} → Bool) : Finset V :=
  (H.verts \ Q).filter fun v ↦ ∃ hv : v ∈ H.verts, ∃ hvQ : v ∉ Q, b ⟨⟨v, hv⟩, hvQ⟩ = true

private lemma sampleVertsOut_eq_bool {V E : Type*} [DecidableEq V] (H : MultiHypergraph V E)
    (Q : Finset V) (ω : {u : H.verts // u.1 ∉ Q} → ℕ) :
    sampleVertsOut H Q ω = sampleVertsOutBool H Q (fun u ↦ decide (ω u = 1)) := by
  ext v; simp [sampleVertsOut, sampleVertsOutBool]

/-- **Explicit induced degree–codegree `3`-cut surplus lower bound** (`\label{thm:main}` /
`\label{lemma:main_cut}` with upper bounds `≤ Δ₀`, `≤ D₀`). -/
theorem surplus_three_ge_div_sqrt_deg_codeg_of_induce_explicit {V E : Type*}
    {H : MultiHypergraph V E} (S₀ : Finset V) {Δ₀ D₀ : ℕ} (hH : H.IsUniform 3)
    (hm : 2 ≤ #(H.induce S₀).edges) (hΔ : (H.induce S₀).maxDegree ≤ Δ₀)
    (hD : (H.induce S₀).maxPairCodegree ≤ D₀) :
    (1 / 50000000 : ℝ) * ((#(H.induce S₀).edges : ℝ) /
        (Real.sqrt ((Δ₀ : ℝ) * (D₀ : ℝ)) * (Real.log (#(H.induce S₀).edges : ℝ)) ^ 2)) ≤
      H.surplus 3 3 := by
  classical
  set H₀ := H.induce S₀
  set m := #H₀.edges
  have hH₀ : H₀.IsUniform 3 := fun e he ↦ by
    rw [MultiHypergraph.induce_inc_of_mem he]
    exact hH e (MultiHypergraph.mem_induce_edges_iff.mp he).1
  have hm_pos : 1 ≤ m := by omega
  have hD_min1 : 1 ≤ min D₀ Δ₀ := le_min
    ((one_le_maxPairCodegree_of_edges_pos hH₀ hm_pos).trans hD)
    ((one_le_maxPairCodegree_of_edges_pos hH₀ hm_pos).trans
      ((maxPairCodegree_le_maxDegree H₀).trans hΔ))
  have hΔ_pos : (0 : ℝ) < Δ₀ := by exact_mod_cast (hD_min1.trans (min_le_right D₀ Δ₀))
  have hD_pos : (0 : ℝ) < D₀ := by exact_mod_cast (hD_min1.trans (min_le_left D₀ Δ₀))
  have hsqrt_pos : 0 < Real.sqrt ((Δ₀ : ℝ) * (D₀ : ℝ)) := by positivity
  have hlog_ge : (1 / 2 : ℝ) < Real.log (m : ℝ) :=
    half_lt_log_two.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hm))
  have hlog_pos : 0 < Real.log (m : ℝ) := by linarith
  have hm_H : 1 ≤ #H.edges := hm_pos.trans (Finset.card_le_card fun e he ↦
    (MultiHypergraph.mem_induce_edges_iff.mp he).1)
  have hsmall : (1 / 128 : ℝ) ≤ H.surplus 3 3 := surplus_three_pos_of_edges_pos hH hm_H
  by_cases hm3000 : m < 3000
  · have hm_lt : (m : ℝ) < 3000 := by exact_mod_cast hm3000
    have h1_sqrt : (1 : ℝ) ≤ Real.sqrt ((Δ₀ : ℝ) * (D₀ : ℝ)) := by
      have h1Δ : (1 : ℝ) ≤ Δ₀ := by exact_mod_cast (hD_min1.trans (min_le_right D₀ Δ₀))
      have h1D : (1 : ℝ) ≤ D₀ := by exact_mod_cast (hD_min1.trans (min_le_left D₀ Δ₀))
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt ((Δ₀ : ℝ) * (D₀ : ℝ)) := Real.sqrt_le_sqrt (by nlinarith)
    have hden_ge : (1 / 4 : ℝ) ≤ Real.sqrt ((Δ₀ : ℝ) * (D₀ : ℝ)) * (Real.log (m : ℝ)) ^ 2 := by
      nlinarith [sq_pos_of_pos hlog_pos]
    have hfrac_le : (m : ℝ) / (Real.sqrt ((Δ₀ : ℝ) * (D₀ : ℝ)) * (Real.log (m : ℝ)) ^ 2) ≤
        12000 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  have hm_3000 : (3000 : ℝ) ≤ m := by exact_mod_cast (by omega : 3000 ≤ m)
  obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp hm_H
  obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (by rw [hH e₀ he₀]; decide : 0 < #(H.inc e₀))
  let v₀ : H.verts := ⟨w₀, H.inc_subset_verts he₀ hw₀⟩
  obtain ⟨Q, hQ_sub, hEQ_ge⟩ := exists_good_Q H₀ hH₀
  let E_Q : Finset E := H₀.edges.filter fun e ↦ #(H₀.inc e ∩ Q) = 1
  have hQ_H : Q ⊆ H.verts := hQ_sub.trans fun _ hv ↦ (MultiHypergraph.mem_induce_verts_iff.mp hv).1
  have hEQ_pos : 1 ≤ #E_Q := by
    have hm2_real : (0 : ℝ) < (m : ℝ) := by positivity
    have hpos_r : (0 : ℝ) < (#E_Q : ℝ) := lt_of_lt_of_le (by positivity) hEQ_ge
    exact Nat.cast_pos.mp hpos_r
  obtain ⟨eQ, heQ⟩ := Finset.card_pos.mp hEQ_pos
  have heQ' := Finset.mem_filter.mp heQ
  obtain ⟨wQ, hwQ⟩ := Finset.card_pos.mp (by rw [heQ'.2]; decide : 0 < #(H₀.inc eQ ∩ Q))
  let q₀ : {u : H.verts // u.1 ∈ Q} :=
    ⟨⟨wQ, hQ_H (Finset.mem_inter.mp hwQ).2⟩, (Finset.mem_inter.mp hwQ).2⟩
  let ι_Q := {u : H.verts // u.1 ∈ Q}
  let ι_out := {u : H.verts // u.1 ∉ Q}
  have hsurp_le_H : ∫ ω : H.verts → ℕ, (gStar H v₀ (sampleVertsAll H ω)).surplus 2 2
        ∂(colorSampleMeasure H.verts oneThirdProb) ≤ H.surplus 3 3 := by
    have hcard_exp : ∫ ω : H.verts → ℕ, (#(gStar H v₀ (sampleVertsAll H ω)).edges : ℝ)
          ∂(colorSampleMeasure H.verts oneThirdProb) = (4 / 9 : ℝ) * (#H.edges : ℝ) := by
      have hfn : (fun ω : H.verts → ℕ ↦ (#(gStar H v₀ (sampleVertsAll H ω)).edges : ℝ)) =
          fun ω ↦ ∑ e ∈ H.edges,
            if #(H.inc e ∩ sampleVertsAll H ω) = 1 then (1 : ℝ) else 0 := by
        ext ω; rw [card_gStar_edges_eq v₀ hH (sampleVertsAll H ω), Finset.card_filter, Nat.cast_sum]
        simp
      have hint_e : ∀ e ∈ H.edges,
          ∫ ω : H.verts → ℕ, (if #(H.inc e ∩ sampleVertsAll H ω) = 1 then (1 : ℝ) else 0)
            ∂(colorSampleMeasure H.verts oneThirdProb) = 4 / 9 := fun e he ↦ by
        let se : Finset H.verts := Finset.univ.filter fun u ↦ u.1 ∈ H.inc e
        have hse_card : #se = 3 := (card_verts_subtype_filter H (H.inc_subset_verts he)).trans
          (hH e he)
        have heq : ∀ ω : H.verts → ℕ,
            #(H.inc e ∩ sampleVertsAll H ω) = #{u ∈ se | ω u = 1} := fun ω ↦ by
          refine Finset.card_bij
            (fun v hv ↦ ⟨v, H.inc_subset_verts he (Finset.mem_inter.mp hv).1⟩) ?_
            (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h) ?_
          · intro v hv
            simp only [Finset.mem_inter, sampleVertsAll, Finset.mem_filter] at hv
            obtain ⟨hve, _, _, hω⟩ := hv
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hve⟩, hω⟩
          · intro u hu
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, se] at hu
            exact ⟨u.1, Finset.mem_inter.mpr ⟨hu.1, Finset.mem_filter.mpr
              ⟨u.2, u.2, hu.2⟩⟩, rfl⟩
        have hfun : (fun ω : H.verts → ℕ ↦
              if #(H.inc e ∩ sampleVertsAll H ω) = 1 then (1 : ℝ) else 0) =
            {ω : H.verts → ℕ | #{u ∈ se | ω u = 1} = 1}.indicator (fun _ ↦ (1 : ℝ)) := by
          ext ω; rw [heq ω]; by_cases h : #{u ∈ se | ω u = 1} = 1 <;> simp [h]
        have hmeas : MeasurableSet {ω : H.verts → ℕ | #{u ∈ se | ω u = 1} = 1} := by
          have hm := (measurableSet_singleton (1 : ℕ)).preimage
            (measurable_pi_bool_comp (α := H.verts) fun b ↦ #{u ∈ se | b u = true})
          convert hm using 1; ext ω; simp
        rw [hfun, integral_indicator_const _ hmeas, smul_eq_mul, mul_one]
        exact prob_triple_singleton hse_card
      have hint_term : ∀ e ∈ H.edges, Integrable
          (fun ω : H.verts → ℕ ↦ if #(H.inc e ∩ sampleVertsAll H ω) = 1 then (1 : ℝ) else 0)
          (colorSampleMeasure H.verts oneThirdProb) := fun e _ ↦
        (integrable_pi_bool_comp (α := H.verts) fun b ↦
          if #(H.inc e ∩ sampleVertsAllBool H b) = 1 then (1 : ℝ) else 0).congr
          (Filter.Eventually.of_forall fun ω ↦ by dsimp only; rw [← sampleVertsAll_eq_bool])
      rw [hfn, MeasureTheory.integral_finsetSum _ hint_term, Finset.sum_congr rfl hint_e,
        Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hint_max : Integrable
        (fun ω : H.verts → ℕ ↦ ((gStar H v₀ (sampleVertsAll H ω)).maxKCut 2 : ℝ))
        (colorSampleMeasure H.verts oneThirdProb) :=
      (integrable_pi_bool_comp (α := H.verts) fun b ↦
        ((gStar H v₀ (sampleVertsAllBool H b)).maxKCut 2 : ℝ)).congr
        (Filter.Eventually.of_forall fun ω ↦ by dsimp only; rw [← sampleVertsAll_eq_bool])
    have hint_edges : Integrable
        (fun ω : H.verts → ℕ ↦ (#(gStar H v₀ (sampleVertsAll H ω)).edges : ℝ))
        (colorSampleMeasure H.verts oneThirdProb) :=
      (integrable_pi_bool_comp (α := H.verts) fun b ↦
        (#(gStar H v₀ (sampleVertsAllBool H b)).edges : ℝ)).congr
        (Filter.Eventually.of_forall fun ω ↦ by dsimp only; rw [← sampleVertsAll_eq_bool])
    have hsurp_eq_fn : (fun ω : H.verts → ℕ ↦ (gStar H v₀ (sampleVertsAll H ω)).surplus 2 2) =
        fun ω ↦ ((gStar H v₀ (sampleVertsAll H ω)).maxKCut 2 : ℝ) -
          (1 / 2 : ℝ) * (#(gStar H v₀ (sampleVertsAll H ω)).edges : ℝ) := by
      ext ω; rw [MultiHypergraph.surplus_def]; simp [Nat.stirlingSecond]; norm_num
    have hmax_le : ∫ ω : H.verts → ℕ, ((gStar H v₀ (sampleVertsAll H ω)).maxKCut 2 : ℝ)
          ∂(colorSampleMeasure H.verts oneThirdProb) ≤ (H.maxKCut 3 : ℝ) := by
      have hpt : ∀ ω : H.verts → ℕ,
          ((gStar H v₀ (sampleVertsAll H ω)).maxKCut 2 : ℝ) ≤ (H.maxKCut 3 : ℝ) := fun ω ↦
        Nat.cast_le.mpr (gStar_maxKCut_le_maxKCut v₀ hH (sampleVertsAll H ω))
      calc ∫ ω, ((gStar H v₀ (sampleVertsAll H ω)).maxKCut 2 : ℝ)
            ∂(colorSampleMeasure H.verts oneThirdProb)
          ≤ ∫ _, (H.maxKCut 3 : ℝ) ∂(colorSampleMeasure H.verts oneThirdProb) :=
            integral_mono hint_max (integrable_const (H.maxKCut 3 : ℝ)) hpt
        _ = (H.maxKCut 3 : ℝ) := by simp
    rw [hsurp_eq_fn, integral_sub hint_max (hint_edges.const_mul _), integral_const_mul,
      hcard_exp, MultiHypergraph.surplus_def]
    have hstirl : ((Nat.stirlingSecond 3 3 : ℝ) * (Nat.factorial 3 : ℝ) / ((3 : ℕ) : ℝ) ^ 3) =
        2 / 9 := by simp [Nat.stirlingSecond]; norm_num
    rw [hstirl]
    linarith
  let ePi := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : H.verts ↦ ℕ) (fun u : H.verts ↦ u.1 ∈ Q)
  have hmp : MeasurePreserving ePi.symm
      ((colorSampleMeasure ι_Q oneThirdProb).prod (colorSampleMeasure ι_out oneThirdProb))
      (colorSampleMeasure H.verts oneThirdProb) :=
    (measurePreserving_piEquivPiSubtypeProd
      (fun _ : H.verts ↦ (Ber((1 : ℕ), 0, oneThirdProb) : Measure ℕ))
      (fun u : H.verts ↦ u.1 ∈ Q)).symm
  have hX_split : ∀ ω_in ω_out,
      sampleVertsAll H (ePi.symm (ω_in, ω_out)) =
        sampleVertsIn H Q ω_in ∪ sampleVertsOut H Q ω_out := fun ω_in ω_out ↦ by
    ext v
    simp only [sampleVertsAll, sampleVertsIn, sampleVertsOut, Finset.mem_union,
      Finset.mem_filter, Finset.mem_sdiff]
    by_cases hvQ : v ∈ Q
    · constructor
      · rintro ⟨hvH, _, hω⟩
        refine Or.inl ⟨hvQ, hvH, hvQ, ?_⟩
        simpa [ePi, hvQ] using hω
      · rintro (⟨_, hvH, _, hω⟩ | ⟨⟨_, hvn⟩, _⟩)
        · exact ⟨hvH, hvH, by simpa [ePi, hvQ] using hω⟩
        · exact absurd hvQ hvn
    · constructor
      · rintro ⟨hvH, _, hω⟩
        refine Or.inr ⟨⟨hvH, hvQ⟩, hvH, hvQ, ?_⟩
        simpa [ePi, hvQ] using hω
      · rintro (⟨hvQ', _⟩ | ⟨⟨hvH, _⟩, _, _, hω⟩)
        · exact absurd hvQ' hvQ
        · exact ⟨hvH, hvH, by simpa [ePi, hvQ] using hω⟩
  have hint_prod : Integrable (fun p : (ι_Q → ℕ) × (ι_out → ℕ) ↦
        (gStar H v₀ (sampleVertsIn H Q p.1 ∪ sampleVertsOut H Q p.2)).surplus 2 2)
      ((colorSampleMeasure ι_Q oneThirdProb).prod (colorSampleMeasure ι_out oneThirdProb)) := by
    let g_orig : (H.verts → ℕ) → ℝ := fun ω ↦ (gStar H v₀ (sampleVertsAll H ω)).surplus 2 2
    have hint_orig : Integrable g_orig (colorSampleMeasure H.verts oneThirdProb) :=
      (integrable_pi_bool_comp (α := H.verts) fun b ↦
        (gStar H v₀ (sampleVertsAllBool H b)).surplus 2 2).congr
        (Filter.Eventually.of_forall fun ω ↦ by dsimp only [g_orig]; rw [← sampleVertsAll_eq_bool])
    have hmp_int := (hmp.integrable_comp_emb ePi.symm.measurableEmbedding).mpr hint_orig
    exact hmp_int.congr (Filter.Eventually.of_forall fun ⟨ω_in, ω_out⟩ ↦ by
      simp only [Function.comp_apply, g_orig, hX_split])
  have hdecomp : ∫ ω : H.verts → ℕ, (gStar H v₀ (sampleVertsAll H ω)).surplus 2 2
        ∂(colorSampleMeasure H.verts oneThirdProb) =
      ∫ ω_out : ι_out → ℕ,
        (∫ ω_in : ι_Q → ℕ,
          (gStar H v₀ (sampleVertsIn H Q ω_in ∪ sampleVertsOut H Q ω_out)).surplus 2 2
          ∂(colorSampleMeasure ι_Q oneThirdProb))
        ∂(colorSampleMeasure ι_out oneThirdProb) := by
    rw [← hmp.integral_comp', ← integral_prod_symm _ hint_prod]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ⟨ω_in, ω_out⟩ ↦ by
      simp [hX_split])
  let S := H₀.verts \ Q
  let V₀_of : (ι_out → ℕ) → Finset V := fun ω_out ↦ S \ sampleVertsOut H Q ω_out
  let V₀_ofBool : (ι_out → Bool) → Finset V := fun b ↦ S \ sampleVertsOutBool H Q b
  have hV₀_eq_bool : ∀ ω_out, V₀_of ω_out = V₀_ofBool (fun u ↦ decide (ω_out u = 1)) :=
    fun ω_out ↦ by ext v; simp [V₀_of, V₀_ofBool, sampleVertsOut, sampleVertsOutBool]
  have hcond_lo : ∀ ω_out : ι_out → ℕ,
      (1 / 4608000 : ℝ) * (((#(gZero H v₀ Q (V₀_of ω_out)).edges : ℝ) - 300) /
          (Real.sqrt ((Δ₀ : ℝ) * (D₀ : ℝ)) * (Real.log (m : ℝ)) ^ 2)) ≤
        ∫ ω_in : ι_Q → ℕ,
          (gStar H v₀ (sampleVertsIn H Q ω_in ∪ sampleVertsOut H Q ω_out)).surplus 2 2
          ∂(colorSampleMeasure ι_Q oneThirdProb) := fun ω_out ↦ by
    set G₀ := gZero H v₀ Q (V₀_of ω_out)
    let M : Matrix G₀.verts G₀.verts ℝ :=
      Matrix.of fun u v ↦ ((gOneStar H v₀ (sampleVertsOut H Q ω_out) (V₀_of ω_out)).pairCodegree
        u.1 v.1 : ℝ)
    have hM_symm : M.IsSymm := Matrix.ext fun u v ↦ by
      simp only [M, Matrix.transpose_apply, Matrix.of_apply]
      exact_mod_cast (gOneStar H v₀ (sampleVertsOut H Q ω_out) (V₀_of ω_out)).pairCodegree_comm
        v.1 u.1
    have hM_diag : ∀ u, M u u = 0 := fun u ↦ by simp [M, MultiHypergraph.pairCodegree_self]
    have hV₀_S : V₀_of ω_out ⊆ S := Finset.sdiff_subset
    have hV₀_H : V₀_of ω_out ⊆ H.verts := fun _ hv ↦
      (MultiHypergraph.mem_induce_verts_iff.mp (Finset.mem_sdiff.mp (hV₀_S hv)).1).1
    have hV₀_in : ∀ ω_in, Disjoint (V₀_of ω_out) (sampleVertsIn H Q ω_in) := fun _ ↦
      Finset.disjoint_left.mpr fun _ hvV hvX ↦
        (Finset.mem_sdiff.mp (hV₀_S hvV)).2 (Finset.filter_subset _ _ hvX)
    have hV₀_out : Disjoint (V₀_of ω_out) (sampleVertsOut H Q ω_out) := disjoint_sdiff_self_left
    have hX_in_Q : ∀ ω_in, sampleVertsIn H Q ω_in ⊆ Q := fun _ ↦ Finset.filter_subset _ _
    have hX_out_Q : Disjoint (sampleVertsOut H Q ω_out) Q :=
      Finset.disjoint_left.mpr fun _ hvX hvQ ↦
        (Finset.mem_sdiff.mp (Finset.filter_subset _ _ hvX)).2 hvQ
    have hω_in_iff : ∀ ω_in (u : ι_Q), u.1.1 ∈ sampleVertsIn H Q ω_in ↔ ω_in u = 1 :=
      fun ω_in u ↦ by
      simp only [sampleVertsIn, Finset.mem_filter]
      exact ⟨fun ⟨_, _, _, hω⟩ ↦ hω, fun hω ↦ ⟨u.2, u.1.2, u.2, hω⟩⟩
    have hint_gStar_in : Integrable
        (fun ω_in : ι_Q → ℕ ↦
          (gStar H v₀ (sampleVertsIn H Q ω_in ∪ sampleVertsOut H Q ω_out)).surplus 2 2)
        (colorSampleMeasure ι_Q oneThirdProb) :=
      (integrable_pi_bool_comp (α := ι_Q) fun b ↦
        (gStar H v₀ (sampleVertsInBool H Q b ∪ sampleVertsOut H Q ω_out)).surplus 2 2).congr
        (Filter.Eventually.of_forall fun ω_in ↦ by dsimp only; rw [← sampleVertsIn_eq_bool])
    by_cases hf300 : #G₀.edges ≤ 300
    · have hnum_nonpos : (#G₀.edges : ℝ) - 300 ≤ 0 := by
        have : (#G₀.edges : ℝ) ≤ 300 := by exact_mod_cast hf300
        linarith
      have hlhs_nonpos : (1 / 4608000 : ℝ) * (((#G₀.edges : ℝ) - 300) /
          (Real.sqrt ((Δ₀ : ℝ) * (D₀ : ℝ)) * (Real.log (m : ℝ)) ^ 2)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (div_nonpos_of_nonpos_of_nonneg hnum_nonpos (by positivity))
      exact hlhs_nonpos.trans (integral_nonneg fun ω_in ↦
        MultiHypergraph.surplus_nonneg (gStar_isUniform v₀ _) (by decide))
    · have hf_gt : 300 < #G₀.edges := by omega
      have hf_real : (300 : ℝ) < (#G₀.edges : ℝ) := by exact_mod_cast hf_gt
      have hp_lo : 100 / (#G₀.edges : ℝ) < (oneThirdProb : ℝ) := by
        rw [oneThirdProb_coe, div_lt_iff₀ (by positivity)]
        linarith
      obtain ⟨hG₀_Δ, hG₀_D, hG₀_EQ, hEQ_m⟩ := gZero_props v₀ hH hQ_sub hV₀_S q₀
      have hfm : #G₀.edges ≤ m := hG₀_EQ.trans hEQ_m
      have hf_log_pos : 0 < Real.log (#G₀.edges : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < #G₀.edges))
      have hlog_fm : Real.log (#G₀.edges : ℝ) ≤ Real.log (m : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast hfm)
      have hD_le : ∀ q, (colorSubgraph G₀ (colorMap H v₀ Q q₀) q).maxDegree ≤ min D₀ Δ₀ :=
        fun q ↦ le_min ((hG₀_D q).trans hD)
          ((hG₀_D q).trans ((maxPairCodegree_le_maxDegree H₀).trans hΔ))
      have hexp_cut := expected_cutSurplus_add_sampled_ge_explicit G₀ (colorMap H v₀ Q q₀)
        oneThirdProb M (gZero_isUniform v₀ Q (V₀_of ω_out)) (hG₀_Δ.trans hΔ) hD_le hD_min1
        (min_le_right D₀ Δ₀) hp_lo (by rw [oneThirdProb_coe]; norm_num) hM_symm hM_diag
      have hint_cut : Integrable
          (fun ω_in : ι_Q → ℕ ↦ (M + sampledAdjMatrix G₀ (colorMap H v₀ Q q₀) ω_in).cutSurplus)
          (colorSampleMeasure ι_Q oneThirdProb) := by
        refine (integrable_pi_bool_comp (α := ι_Q) fun b ↦
          (M + sampledAdjMatrix G₀ (colorMap H v₀ Q q₀)
            fun u ↦ if b u then 1 else 0).cutSurplus).congr
          (Filter.Eventually.of_forall fun ω_in ↦ ?_)
        have hmat : sampledAdjMatrix G₀ (colorMap H v₀ Q q₀) ω_in =
            sampledAdjMatrix G₀ (colorMap H v₀ Q q₀)
              (fun u ↦ if decide (ω_in u = 1) then 1 else 0) := by
          ext u v; simp only [sampledAdjMatrix_apply]; congr 2
          refine MultiHypergraph.ext rfl (by ext ep; simp) (funext fun ep ↦ ?_)
          simp only [sampledSubgraph_inc]
          by_cases hω : ω_in (colorMap H v₀ Q q₀ ep) = 1 <;> simp [hω]
        dsimp only; rw [← hmat]
      have hmono_in : (1 / 2 : ℝ) *
            ∫ ω_in : ι_Q → ℕ, (M + sampledAdjMatrix G₀ (colorMap H v₀ Q q₀) ω_in).cutSurplus
              ∂(colorSampleMeasure ι_Q oneThirdProb) ≤
          ∫ ω_in : ι_Q → ℕ,
            (gStar H v₀ (sampleVertsIn H Q ω_in ∪ sampleVertsOut H Q ω_out)).surplus 2 2
            ∂(colorSampleMeasure ι_Q oneThirdProb) := by
        rw [← integral_const_mul]
        exact integral_mono (hint_cut.const_mul _) hint_gStar_in fun ω_in ↦
          gStar_induce_surplus_ge v₀ hV₀_H (hV₀_in ω_in) hV₀_out (hX_in_Q ω_in) hX_out_Q
            q₀ ω_in (hω_in_iff ω_in)
      have hmin_le : Real.sqrt ((Δ₀ : ℝ) * ((min D₀ Δ₀ : ℕ) : ℝ)) ≤
          Real.sqrt ((Δ₀ : ℝ) * (D₀ : ℝ)) := by
        refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ hΔ_pos.le)
        exact_mod_cast min_le_left D₀ Δ₀
      have hmin_pos : 0 < Real.sqrt ((Δ₀ : ℝ) * ((min D₀ Δ₀ : ℕ) : ℝ)) := by
        have h1 : (0 : ℝ) < (min D₀ Δ₀ : ℕ) := by exact_mod_cast hD_min1
        positivity
      have hden_le : Real.sqrt ((Δ₀ : ℝ) * ((min D₀ Δ₀ : ℕ) : ℝ)) *
            (Real.log (#G₀.edges : ℝ)) ^ 2 ≤
          Real.sqrt ((Δ₀ : ℝ) * (D₀ : ℝ)) * (Real.log (m : ℝ)) ^ 2 :=
        mul_le_mul hmin_le (sq_le_sq' (by linarith) hlog_fm) (sq_nonneg _) hsqrt_pos.le
      have hdiv_le : ((#G₀.edges : ℝ) - 300) /
            (Real.sqrt ((Δ₀ : ℝ) * (D₀ : ℝ)) * (Real.log (m : ℝ)) ^ 2) ≤
          (#G₀.edges : ℝ) /
            (Real.sqrt ((Δ₀ : ℝ) * ((min D₀ Δ₀ : ℕ) : ℝ)) *
              (Real.log (#G₀.edges : ℝ)) ^ 2) :=
        div_le_div₀ (by positivity) (by linarith) (by positivity) hden_le
      calc (1 / 4608000 : ℝ) * (((#G₀.edges : ℝ) - 300) /
            (Real.sqrt ((Δ₀ : ℝ) * (D₀ : ℝ)) * (Real.log (m : ℝ)) ^ 2))
          ≤ (1 / 4608000 : ℝ) * ((#G₀.edges : ℝ) /
              (Real.sqrt ((Δ₀ : ℝ) * ((min D₀ Δ₀ : ℕ) : ℝ)) *
                (Real.log (#G₀.edges : ℝ)) ^ 2)) :=
            mul_le_mul_of_nonneg_left hdiv_le (by norm_num)
        _ = (1 / 2 : ℝ) * ((1 / 768000 : ℝ) * ((1 / 3 : ℝ) * (#G₀.edges : ℝ) /
              (Real.sqrt ((Δ₀ : ℝ) * ((min D₀ Δ₀ : ℕ) : ℝ)) *
                (Real.log (#G₀.edges : ℝ)) ^ 2))) := by ring
        _ ≤ (1 / 2 : ℝ) * ∫ ω_in : ι_Q → ℕ,
              (M + sampledAdjMatrix G₀ (colorMap H v₀ Q q₀) ω_in).cutSurplus
                ∂(colorSampleMeasure ι_Q oneThirdProb) :=
            mul_le_mul_of_nonneg_left (by simpa [oneThirdProb_coe] using hexp_cut) (by norm_num)
        _ ≤ _ := hmono_in
  have hf_exp_ge : (16 / 81 : ℝ) * (m : ℝ) ≤
      ∫ ω_out : ι_out → ℕ, (#(gZero H v₀ Q (V₀_of ω_out)).edges : ℝ)
        ∂(colorSampleMeasure ι_out oneThirdProb) := by
    let countSub (ω_out : ι_out → ℕ) : ℕ :=
      #(E_Q.filter fun e ↦ H₀.inc e \ Q ⊆ V₀_of ω_out)
    have hcount_le : ∀ ω_out, countSub ω_out ≤ #(gZero H v₀ Q (V₀_of ω_out)).edges := fun ω_out ↦ by
      refine Finset.card_le_card_of_injOn (fun e ↦ (e, H₀.inc e \ Q)) (fun e he ↦ ?_)
        (fun e₁ _ e₂ _ hEq ↦ (Prod.mk.inj hEq).1)
      rw [Finset.mem_coe, Finset.mem_filter] at he
      obtain ⟨heEQ, hsubV⟩ := he
      have he' := Finset.mem_filter.mp heEQ
      have heH : e ∈ H.edges := (MultiHypergraph.mem_induce_edges_iff.mp he'.1).1
      have hinc_eq : H₀.inc e = H.inc e := MultiHypergraph.induce_inc_of_mem he'.1
      have hcard_p : #(H₀.inc e \ Q) = 2 := by
        have hsd := Finset.card_sdiff_add_card_inter (H₀.inc e) Q
        rw [hH₀ e he'.1, he'.2] at hsd
        omega
      have hep_u : (e, H₀.inc e \ Q) ∈ (H.underlying 2).edges :=
        MultiHypergraph.mem_underlying_edges_iff.mpr
          ⟨heH, hinc_eq ▸ Finset.sdiff_subset, hcard_p⟩
      obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp he'.2
      have hw_mem : w ∈ H₀.inc e ∩ Q := hw_eq ▸ Finset.mem_singleton_self w
      have hc_eq : (colorVert H v₀ (e, H₀.inc e \ Q)).1 = w := by
        have hc := (colorVert_mem_sdiff v₀ hH hep_u).1
        rw [Finset.mem_sdiff] at hc
        have hcw : (colorVert H v₀ (e, H₀.inc e \ Q)).1 ∈ H₀.inc e ∩ Q :=
          Finset.mem_inter.mpr ⟨hinc_eq ▸ hc.1, by_contra fun hnQ ↦
            hc.2 (Finset.mem_sdiff.mpr ⟨hinc_eq ▸ hc.1, hnQ⟩)⟩
        exact Finset.mem_singleton.mp (hw_eq ▸ hcw)
      exact (mem_gZero_edges_iff v₀ Q (V₀_of ω_out)).mpr
        ⟨hep_u, hsubV, hc_eq ▸ (Finset.mem_inter.mp hw_mem).2⟩
    have hint_gZ : Integrable (fun ω_out : ι_out → ℕ ↦ (#(gZero H v₀ Q (V₀_of ω_out)).edges : ℝ))
        (colorSampleMeasure ι_out oneThirdProb) :=
      (integrable_pi_bool_comp (α := ι_out) fun b ↦
        (#(gZero H v₀ Q (V₀_ofBool b)).edges : ℝ)).congr
        (Filter.Eventually.of_forall fun ω_out ↦ by dsimp only; rw [← hV₀_eq_bool])
    have hint_sub : Integrable (fun ω_out : ι_out → ℕ ↦ (countSub ω_out : ℝ))
        (colorSampleMeasure ι_out oneThirdProb) :=
      (integrable_pi_bool_comp (α := ι_out) fun b ↦
        (#(E_Q.filter fun e ↦ H₀.inc e \ Q ⊆ V₀_ofBool b) : ℝ)).congr
        (Filter.Eventually.of_forall fun ω_out ↦ by dsimp only [countSub]; rw [← hV₀_eq_bool])
    have hint_e : ∀ e ∈ E_Q,
        ∫ ω_out : ι_out → ℕ, (if H₀.inc e \ Q ⊆ V₀_of ω_out then (1 : ℝ) else 0)
          ∂(colorSampleMeasure ι_out oneThirdProb) = 4 / 9 := fun e he ↦ by
      have he' := Finset.mem_filter.mp he
      have hcard_p : #(H₀.inc e \ Q) = 2 := by
        have hsd := Finset.card_sdiff_add_card_inter (H₀.inc e) Q
        rw [hH₀ e he'.1, he'.2] at hsd
        omega
      obtain ⟨a, b, hab, hp_eq⟩ := Finset.card_eq_two.mp hcard_p
      have ha_mem : a ∈ H₀.inc e \ Q := hp_eq ▸ Finset.mem_insert_self _ _
      have hb_mem : b ∈ H₀.inc e \ Q :=
        hp_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have haS : a ∈ S := Finset.mem_sdiff.mpr ⟨H₀.inc_subset_verts he'.1
        (Finset.mem_sdiff.mp ha_mem).1, (Finset.mem_sdiff.mp ha_mem).2⟩
      have hbS : b ∈ S := Finset.mem_sdiff.mpr ⟨H₀.inc_subset_verts he'.1
        (Finset.mem_sdiff.mp hb_mem).1, (Finset.mem_sdiff.mp hb_mem).2⟩
      have haH : a ∈ H.verts := (MultiHypergraph.mem_induce_verts_iff.mp
        (Finset.mem_sdiff.mp haS).1).1
      have hbH : b ∈ H.verts := (MultiHypergraph.mem_induce_verts_iff.mp
        (Finset.mem_sdiff.mp hbS).1).1
      let a' : ι_out := ⟨⟨a, haH⟩, (Finset.mem_sdiff.mp haS).2⟩
      let b' : ι_out := ⟨⟨b, hbH⟩, (Finset.mem_sdiff.mp hbS).2⟩
      have hab' : a' ≠ b' := fun h ↦ hab (congrArg (fun x : ι_out ↦ x.1.1) h)
      have hiff : ∀ ω_out : ι_out → ℕ,
          H₀.inc e \ Q ⊆ V₀_of ω_out ↔ ω_out a' ≠ 1 ∧ ω_out b' ≠ 1 := fun ω_out ↦ by
        rw [hp_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff]
        have haV : a ∈ V₀_of ω_out ↔ ω_out a' ≠ 1 := by
          simp [V₀_of, sampleVertsOut, haS, haH, (Finset.mem_sdiff.mp haS).2, a']
        have hbV : b ∈ V₀_of ω_out ↔ ω_out b' ≠ 1 := by
          simp [V₀_of, sampleVertsOut, hbS, hbH, (Finset.mem_sdiff.mp hbS).2, b']
        exact and_congr haV hbV
      have hfun : (fun ω_out : ι_out → ℕ ↦ if H₀.inc e \ Q ⊆ V₀_of ω_out then (1 : ℝ) else 0) =
          {ω_out : ι_out → ℕ | ω_out a' ≠ 1 ∧ ω_out b' ≠ 1}.indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω_out; simp only [hiff ω_out]
        by_cases h : ω_out a' ≠ 1 ∧ ω_out b' ≠ 1 <;> simp [h]
      have hm_ev : ∀ i : ι_out, MeasurableSet {ω_out : ι_out → ℕ | ω_out i = 1} :=
        fun i ↦ (measurableSet_singleton 1).preimage (measurable_pi_apply i)
      have hmeas : MeasurableSet {ω_out : ι_out → ℕ | ω_out a' ≠ 1 ∧ ω_out b' ≠ 1} :=
        (hm_ev a').compl.inter (hm_ev b').compl
      rw [hfun, integral_indicator_const _ hmeas, smul_eq_mul, mul_one]
      exact prob_pair_all_ne_one hab'
    have hint_count_sum : ∫ ω_out : ι_out → ℕ, (countSub ω_out : ℝ)
          ∂(colorSampleMeasure ι_out oneThirdProb) = (4 / 9 : ℝ) * (#E_Q : ℝ) := by
      have hfn : (fun ω_out : ι_out → ℕ ↦ (countSub ω_out : ℝ)) =
          fun ω_out ↦ ∑ e ∈ E_Q, if H₀.inc e \ Q ⊆ V₀_of ω_out then (1 : ℝ) else 0 := by
        ext ω_out; dsimp only [countSub]; rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp
      have hint_term : ∀ e ∈ E_Q, Integrable
          (fun ω_out : ι_out → ℕ ↦ if H₀.inc e \ Q ⊆ V₀_of ω_out then (1 : ℝ) else 0)
          (colorSampleMeasure ι_out oneThirdProb) := fun e _ ↦
        (integrable_pi_bool_comp (α := ι_out) fun b ↦
          if H₀.inc e \ Q ⊆ V₀_ofBool b then (1 : ℝ) else 0).congr
          (Filter.Eventually.of_forall fun ω_out ↦ by dsimp only; rw [← hV₀_eq_bool])
      rw [hfn, MeasureTheory.integral_finsetSum _ hint_term, Finset.sum_congr rfl hint_e,
        Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hle_int := integral_mono hint_sub hint_gZ fun ω_out ↦ Nat.cast_le.mpr (hcount_le ω_out)
    rw [hint_count_sum] at hle_int
    have hEQ_ge' : (4 / 9 : ℝ) * (m : ℝ) ≤ (#E_Q : ℝ) := hEQ_ge
    linarith
  have hint_gZ : Integrable (fun ω_out : ι_out → ℕ ↦ (#(gZero H v₀ Q (V₀_of ω_out)).edges : ℝ))
      (colorSampleMeasure ι_out oneThirdProb) :=
    (integrable_pi_bool_comp (α := ι_out) fun b ↦
      (#(gZero H v₀ Q (V₀_ofBool b)).edges : ℝ)).congr
      (Filter.Eventually.of_forall fun ω_out ↦ by dsimp only; rw [← hV₀_eq_bool])
  let K : ℝ := (1 / 4608000 : ℝ) / (Real.sqrt ((Δ₀ : ℝ) * (D₀ : ℝ)) * (Real.log (m : ℝ)) ^ 2)
  have hK_pos : 0 ≤ K := by positivity
  have hint_lhs : Integrable (fun ω_out : ι_out → ℕ ↦
        K * ((#(gZero H v₀ Q (V₀_of ω_out)).edges : ℝ) - 300))
      (colorSampleMeasure ι_out oneThirdProb) := (hint_gZ.sub (integrable_const _)).const_mul K
  have hmono_out : ∫ ω_out : ι_out → ℕ,
        K * ((#(gZero H v₀ Q (V₀_of ω_out)).edges : ℝ) - 300)
          ∂(colorSampleMeasure ι_out oneThirdProb) ≤
      ∫ ω_out : ι_out → ℕ,
        (∫ ω_in : ι_Q → ℕ,
          (gStar H v₀ (sampleVertsIn H Q ω_in ∪ sampleVertsOut H Q ω_out)).surplus 2 2
          ∂(colorSampleMeasure ι_Q oneThirdProb))
        ∂(colorSampleMeasure ι_out oneThirdProb) := by
    refine integral_mono hint_lhs hint_prod.integral_prod_right fun ω_out ↦ ?_
    simpa only [K, mul_div_assoc', div_mul_eq_mul_div] using hcond_lo ω_out
  have hlhs_eval : ∫ ω_out : ι_out → ℕ,
        K * ((#(gZero H v₀ Q (V₀_of ω_out)).edges : ℝ) - 300)
          ∂(colorSampleMeasure ι_out oneThirdProb) =
      K * ((∫ ω_out : ι_out → ℕ, (#(gZero H v₀ Q (V₀_of ω_out)).edges : ℝ)
        ∂(colorSampleMeasure ι_out oneThirdProb)) - 300) := by
    rw [integral_const_mul, integral_sub hint_gZ (integrable_const _), integral_const,
      probReal_univ, one_smul]
  rw [hlhs_eval] at hmono_out
  have hfinal_num : (79 / 810 : ℝ) * (m : ℝ) ≤
      (∫ ω_out : ι_out → ℕ, (#(gZero H v₀ Q (V₀_of ω_out)).edges : ℝ)
        ∂(colorSampleMeasure ι_out oneThirdProb)) - 300 := by linarith
  have hbound : K * ((79 / 810 : ℝ) * (m : ℝ)) ≤ H.surplus 3 3 :=
    (mul_le_mul_of_nonneg_left hfinal_num hK_pos).trans (hmono_out.trans (hdecomp ▸ hsurp_le_H))
  have hconst_le : (1 / 50000000 : ℝ) * ((m : ℝ) /
        (Real.sqrt ((Δ₀ : ℝ) * (D₀ : ℝ)) * (Real.log (m : ℝ)) ^ 2)) ≤
      K * ((79 / 810 : ℝ) * (m : ℝ)) := by
    have hnum : (1 / 50000000 : ℝ) * (m : ℝ) ≤
        ((1 / 4608000 : ℝ) * (79 / 810 : ℝ)) * (m : ℝ) :=
      mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg m)
    have hdiv := div_le_div_of_nonneg_right hnum (by positivity :
      0 ≤ Real.sqrt ((Δ₀ : ℝ) * (D₀ : ℝ)) * (Real.log (m : ℝ)) ^ 2)
    calc (1 / 50000000 : ℝ) * ((m : ℝ) /
          (Real.sqrt ((Δ₀ : ℝ) * (D₀ : ℝ)) * (Real.log (m : ℝ)) ^ 2))
        = ((1 / 50000000 : ℝ) * (m : ℝ)) /
            (Real.sqrt ((Δ₀ : ℝ) * (D₀ : ℝ)) * (Real.log (m : ℝ)) ^ 2) := by ring
      _ ≤ (((1 / 4608000 : ℝ) * (79 / 810 : ℝ)) * (m : ℝ)) /
            (Real.sqrt ((Δ₀ : ℝ) * (D₀ : ℝ)) * (Real.log (m : ℝ)) ^ 2) := hdiv
      _ = K * ((79 / 810 : ℝ) * (m : ℝ)) := by dsimp only [K]; ring
  exact hconst_le.trans hbound

/-- Exact-degree and exact-codegree form of `\label{thm:main}` / `\label{lemma:main_cut}` with
explicit constant `1 / 50000000`. -/
theorem surplus_three_ge_div_sqrt_deg_codeg_of_induce_eq_explicit {V E : Type*}
    {H : MultiHypergraph V E} (S₀ : Finset V) (hH : H.IsUniform 3)
    (hm : 2 ≤ #(H.induce S₀).edges) :
    (1 / 50000000 : ℝ) * ((#(H.induce S₀).edges : ℝ) /
        (Real.sqrt (((H.induce S₀).maxDegree : ℝ) * ((H.induce S₀).maxPairCodegree : ℝ)) *
          (Real.log (#(H.induce S₀).edges : ℝ)) ^ 2)) ≤
      H.surplus 3 3 :=
  surplus_three_ge_div_sqrt_deg_codeg_of_induce_explicit S₀ hH hm le_rfl le_rfl

/-- **Induced degree–codegree `3`-cut surplus theorem** (`\label{thm:main}` /
`\label{lemma:main_cut}`): every `3`-uniform multi-hypergraph `H` containing an induced
subhypergraph `H.induce S₀` with `m ≥ 2` edges, maximum degree `Δ`, and maximum pair codegree `D`
satisfies `c * (m / (√(Δ * D) * (Real.log m) ^ 2)) ≤ H.surplus 3 3`. -/
theorem exists_const_surplus_three_ge_div_sqrt_deg_codeg_of_induce :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V E : Type*} (H : MultiHypergraph V E) (S₀ : Finset V),
        H.IsUniform 3 → 2 ≤ #(H.induce S₀).edges →
        c * ((#(H.induce S₀).edges : ℝ) /
          (Real.sqrt (((H.induce S₀).maxDegree : ℝ) * ((H.induce S₀).maxPairCodegree : ℝ)) *
            (Real.log (#(H.induce S₀).edges : ℝ)) ^ 2)) ≤ H.surplus 3 3 :=
  ⟨1 / 50000000, by norm_num, fun H S₀ hH hm ↦
    surplus_three_ge_div_sqrt_deg_codeg_of_induce_eq_explicit S₀ hH hm⟩

/-- Upper-bound parameter form of `\label{thm:main}` / `\label{lemma:main_cut}` accepting arbitrary
bounds `(H.induce S₀).maxDegree ≤ Δ₀` and `(H.induce S₀).maxPairCodegree ≤ D₀`. -/
theorem exists_const_surplus_three_ge_div_sqrt_deg_codeg_of_induce_le :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V E : Type*} (H : MultiHypergraph V E) (S₀ : Finset V) {Δ₀ D₀ : ℕ},
        H.IsUniform 3 → 2 ≤ #(H.induce S₀).edges →
        (H.induce S₀).maxDegree ≤ Δ₀ → (H.induce S₀).maxPairCodegree ≤ D₀ →
        c * ((#(H.induce S₀).edges : ℝ) /
          (Real.sqrt ((Δ₀ : ℝ) * (D₀ : ℝ)) *
            (Real.log (#(H.induce S₀).edges : ℝ)) ^ 2)) ≤ H.surplus 3 3 :=
  ⟨1 / 50000000, by norm_num, fun H S₀ _ _ hH hm hΔ hD ↦
    surplus_three_ge_div_sqrt_deg_codeg_of_induce_explicit S₀ hH hm hΔ hD⟩

/-- Explicit `3`-cut edge count form of `\label{thm:main}` / `\label{lemma:main_cut}`:
`∃ col : V → Fin 3` cutting at least
`(2 / 9) * #H.edges + c * m / (√(Δ * D) * (Real.log m) ^ 2)` hyperedges. -/
theorem exists_kCutCard_three_ge_of_induce :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V E : Type*} (H : MultiHypergraph V E) (S₀ : Finset V),
        H.IsUniform 3 → 2 ≤ #(H.induce S₀).edges →
        ∃ col : V → Fin 3,
          (2 / 9 : ℝ) * (#H.edges : ℝ) + c * ((#(H.induce S₀).edges : ℝ) /
            (Real.sqrt (((H.induce S₀).maxDegree : ℝ) * ((H.induce S₀).maxPairCodegree : ℝ)) *
              (Real.log (#(H.induce S₀).edges : ℝ)) ^ 2)) ≤ (H.kCutCard 3 col : ℝ) := by
  obtain ⟨c, hc, hbound⟩ := exists_const_surplus_three_ge_div_sqrt_deg_codeg_of_induce
  refine ⟨c, hc, fun H S₀ hH hm ↦ ?_⟩
  obtain ⟨col, hcol⟩ := H.exists_kCutCard_eq_maxKCut (k := 3) (by decide)
  have hb := hbound H S₀ hH hm
  rw [MultiHypergraph.surplus_def] at hb
  have hstirl : ((Nat.stirlingSecond 3 3 : ℝ) * (Nat.factorial 3 : ℝ) / ((3 : ℕ) : ℝ) ^ 3) =
      2 / 9 := by simp [Nat.stirlingSecond]; norm_num
  rw [hstirl, ← hcol] at hb
  exact ⟨col, by linarith⟩

/-- **Intended-domain joint non-vacuity witness** on `K_4^{(3)}`
(`MultiHypergraph.completeTripleFin4`, `S₀ = Finset.univ`): all hypotheses of `\label{thm:main}`
(`3`-uniform, `4 ≥ 2` edges, `Δ = 3`, `D = 2`) hold simultaneously with strict positivity of both
the lower bound and `surplus 3 3`. -/
theorem exists_inducedMaxCut_witness :
    let H := MultiHypergraph.completeTripleFin4
    let S₀ : Finset (Fin 4) := Finset.univ
    H.IsUniform 3 ∧ 2 ≤ #(H.induce S₀).edges ∧ (H.induce S₀).maxDegree = 3 ∧
      (H.induce S₀).maxPairCodegree = 2 ∧
      0 < (1 / 50000000 : ℝ) * ((#(H.induce S₀).edges : ℝ) /
        (Real.sqrt (((H.induce S₀).maxDegree : ℝ) * ((H.induce S₀).maxPairCodegree : ℝ)) *
          (Real.log (#(H.induce S₀).edges : ℝ)) ^ 2)) ∧
      (1 / 50000000 : ℝ) * ((#(H.induce S₀).edges : ℝ) /
        (Real.sqrt (((H.induce S₀).maxDegree : ℝ) * ((H.induce S₀).maxPairCodegree : ℝ)) *
          (Real.log (#(H.induce S₀).edges : ℝ)) ^ 2)) ≤ H.surplus 3 3 := by
  let H := MultiHypergraph.completeTripleFin4
  have hH : H.IsUniform 3 := TauCeti.UniformHypergraph.isUniform_toMultiHypergraph _
  have hverts : H.verts = Finset.univ := by
    ext v
    change v ∈ (TauCeti.UniformHypergraph.complete 3 (Fin 4)).toMultiHypergraph.verts ↔
      v ∈ (Finset.univ : Finset (Fin 4))
    rw [TauCeti.UniformHypergraph.toMultiHypergraph_verts]
    simp only [Finset.mem_univ, iff_true, Finset.mem_biUnion, id_eq]
    refine ⟨Finset.univ.erase (v + 1), ?_, Finset.mem_erase.mpr ⟨by fin_cases v <;> decide,
      Finset.mem_univ _⟩⟩
    rw [TauCeti.UniformHypergraph.mem_edges_complete, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
  have hind : H.induce Finset.univ = H := by rw [← hverts, H.induce_verts_self]
  have hedges4 : #H.edges = 4 := by
    change #(TauCeti.UniformHypergraph.complete 3 (Fin 4)).toMultiHypergraph.edges = 4
    rw [TauCeti.UniformHypergraph.toMultiHypergraph_edges,
      TauCeti.UniformHypergraph.card_edges_complete, Fintype.card_fin]
    decide
  have hdeg : ∀ v : Fin 4, H.degree v = 3 := fun v ↦ by
    have hinc : H.incEdges v = Finset.univ.filter (fun e : Finset (Fin 4) ↦ #e = 3 ∧ v ∈ e) := by
      ext e
      simp only [MultiHypergraph.mem_incEdges_iff, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro ⟨he, hve⟩
        have he' : e ∈ (TauCeti.UniformHypergraph.complete 3 (Fin 4)).edges := he
        rw [TauCeti.UniformHypergraph.mem_edges_complete] at he'
        have hinc_e : H.inc e = e := TauCeti.UniformHypergraph.toMultiHypergraph_inc_of_mem he
        exact ⟨he', hinc_e ▸ hve⟩
      · intro ⟨hc, hve⟩
        have he : e ∈ H.edges := by
          change e ∈ (TauCeti.UniformHypergraph.complete 3 (Fin 4)).edges
          exact TauCeti.UniformHypergraph.mem_edges_complete.mpr hc
        have hinc_e : H.inc e = e := TauCeti.UniformHypergraph.toMultiHypergraph_inc_of_mem he
        exact ⟨he, hinc_e.symm ▸ hve⟩
    rw [H.degree_def, hinc]
    fin_cases v <;> decide
  have hmaxDeg : H.maxDegree = 3 := by
    refine le_antisymm (H.maxDegree_le_iff.mpr fun v _ ↦ (hdeg v).le) ?_
    rw [← hdeg 0]; exact H.degree_le_maxDegree 0
  have hpair : ∀ u v : Fin 4, u ≠ v → H.pairCodegree u v = 2 := fun u v huv ↦ by
    have hfilt : @Finset.filter (Finset (Fin 4)) (fun e ↦ u ∈ H.inc e ∧ v ∈ H.inc e)
        (Classical.decPred _) H.edges =
        Finset.univ.filter (fun e : Finset (Fin 4) ↦ #e = 3 ∧ u ∈ e ∧ v ∈ e) := by
      ext e
      simp only [@Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · intro ⟨he, hu, hv⟩
        have he' : e ∈ (TauCeti.UniformHypergraph.complete 3 (Fin 4)).edges := he
        rw [TauCeti.UniformHypergraph.mem_edges_complete] at he'
        have hinc_e : H.inc e = e := TauCeti.UniformHypergraph.toMultiHypergraph_inc_of_mem he
        exact ⟨he', hinc_e ▸ hu, hinc_e ▸ hv⟩
      · intro ⟨hc, hu, hv⟩
        have he : e ∈ H.edges := TauCeti.UniformHypergraph.mem_edges_complete.mpr hc
        have hinc_e : H.inc e = e := TauCeti.UniformHypergraph.toMultiHypergraph_inc_of_mem he
        exact ⟨he, hinc_e.symm ▸ hu, hinc_e.symm ▸ hv⟩
    rw [H.pairCodegree_of_ne huv, hfilt]
    fin_cases u <;> fin_cases v <;> first | exact absurd rfl huv | decide
  have hmaxPair : H.maxPairCodegree = 2 := by
    refine le_antisymm (H.maxPairCodegree_le_iff.mpr fun u _ v _ ↦ ?_) ?_
    · by_cases huv : u = v
      · subst huv; simp
      · exact (hpair u v huv).le
    · rw [← hpair 0 1 (by decide)]; exact H.pairCodegree_le_maxPairCodegree 0 1
  have hm2 : 2 ≤ #(H.induce (Finset.univ : Finset (Fin 4))).edges := by rw [hind, hedges4]; decide
  have hbd := surplus_three_ge_div_sqrt_deg_codeg_of_induce_eq_explicit
    (Finset.univ : Finset (Fin 4)) hH hm2
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hpos : 0 < (1 / 50000000 : ℝ) * ((#(H.induce (Finset.univ : Finset (Fin 4))).edges : ℝ) /
      (Real.sqrt (((H.induce (Finset.univ : Finset (Fin 4))).maxDegree : ℝ) *
        ((H.induce (Finset.univ : Finset (Fin 4))).maxPairCodegree : ℝ)) *
        (Real.log (#(H.induce (Finset.univ : Finset (Fin 4))).edges : ℝ)) ^ 2)) := by
    rw [hind, hedges4, hmaxDeg, hmaxPair]
    positivity
  exact ⟨hH, hm2, by rw [hind, hmaxDeg], by rw [hind, hmaxPair], hpos, hbd⟩

end InducedMaxCutTheorem

end Papers.arxiv_2410_01682
