module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong Liu, Bjarne Schülke, Shuaichao Wang,
   Haotian Yang, Yixiao Zhang, "Separating hypergraph Turán densities", arXiv:2410.08921,
   https://arxiv.org/abs/2410.08921, DOI: https://doi.org/10.1112/blms.70195. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2410_08921.LowerBoundK53
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Edge Counts and Asymptotic Turán Density Lower Bound for `K_5^{(3)-}`

This module computes the exact edge counts and asymptotic Turán density lower bounds for the
Frankl–Füredi iterated blow-up `S_6^*` and the six-part construction `extremalK53Minus`,
establishing `(31097 + 277 * √277) / 59248 ≤ π(K_5^{(3)-})` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_08921.le_singleTuranDensity_of_seq`
- `Papers.arxiv_2410_08921.two_sevenths_le_singleTuranDensity_completeMinusEdge_three_four`
- `Papers.arxiv_2410_08921.three_mul_card_edges_debiasioJiang`,
  `tendsto_card_edges_debiasioJiang_div_cube`, `card_edgesTriple`, `card_edgesSkew`,
  `three_mul_card_edges_extremalK53Minus`
- `Papers.arxiv_2410_08921.k53DensityPoly`, `k53DensityPoly_le_max_of_constraint`,
  `k53DensityPoly_eq_max_iff_of_constraint`, `k53DensityPoly_le_singleTuranDensity`
- `Papers.arxiv_2410_08921.lower_bound_singleTuranDensity_completeMinusEdge_three_five`,
  `decimal_enclosure_k53_lower_bound`

## Source correspondence

- `main.tex` (`arXiv:2410.08921`):
  - Section 3 (, line 777):
    `two_sevenths_le_singleTuranDensity_completeMinusEdge_three_four`.
  - Section 1 and Section 3 (,
    lines 823–830): `three_mul_card_edges_extremalK53Minus`, `k53DensityPoly_le_singleTuranDensity`,
    and `lower_bound_singleTuranDensity_completeMinusEdge_three_five`.

## Formalization Notes

None.
-/

public section

open Finset Filter TauCeti TauCeti.UniformHypergraph

namespace Papers.arxiv_2410_08921

/-! ### Sequential Turán density criterion and Frankl–Füredi `K_4^{(3)-}` lower bound -/

section FranklFurediBound

/-- If `(G k)` is a sequence of `F`-free `3`-uniform hypergraphs on finite vertex types `W k`
whose vertex counts tend to infinity and whose normalized edge densities `6 * #E / |W k| ^ 3`
converge to `c`, then `c ≤ singleTuranDensity F`. -/
theorem le_singleTuranDensity_of_seq {V : Type*} [Fintype V]
    {F : UniformHypergraph 3 V} {W : ℕ → Type*} [∀ k, Fintype (W k)] [∀ k, DecidableEq (W k)]
    (G : ∀ k, UniformHypergraph 3 (W k)) (hfree : ∀ k, ¬ F.Embeds (G k))
    (hcard : Tendsto (fun k ↦ Fintype.card (W k)) atTop atTop)
    {c : ℝ} (hlim : Tendsto
      (fun k ↦ 6 * (#(G k).edges : ℝ) / (Fintype.card (W k) : ℝ) ^ 3) atTop (nhds c)) :
    c ≤ singleTuranDensity F := by
  have hturan : Tendsto (fun k ↦ 6 * (singleTuranNumber F (Fintype.card (W k)) : ℝ) /
      (Fintype.card (W k) : ℝ) ^ 3) atTop (nhds (singleTuranDensity F)) := by
    have hfac : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
    simpa only [hfac, Function.comp_def] using
      (tendsto_factorial_mul_singleTuranNumber_div_pow F).comp hcard
  refine le_of_tendsto_of_tendsto hlim hturan (Filter.Eventually.of_forall fun k ↦ ?_)
  have hle : (#(G k).edges : ℝ) ≤ (singleTuranNumber F (Fintype.card (W k)) : ℝ) :=
    Nat.cast_le.mpr (card_edges_le_singleTuranNumber_of_fintype (hfree k))
  dsimp only
  gcongr

private lemma tendsto_edgeDensity_iterBlowup_franklFurediS6 :
    Tendsto (fun r : ℕ ↦ 6 * (#(iterBlowup franklFurediS6 r).edges : ℝ) / ((6 ^ r : ℕ) : ℝ) ^ 3)
      atTop (nhds ((2 : ℝ) / 7)) := by
  have h := tendsto_edgeDensity_iterBlowup (by omega : 2 ≤ 6) franklFurediS6
  rw [card_edges_franklFurediS6] at h
  have hval : (6 : ℝ) * ((10 : ℕ) : ℝ) / (((6 : ℕ) : ℝ) ^ 3 - ((6 : ℕ) : ℝ)) = (2 : ℝ) / 7 := by
    norm_num
  rwa [hval] at h

/-- Frankl–Füredi lower bound `2 / 7 ≤ π(K_4^{(3)-})` from the iterated blow-up of `S_6`. -/
theorem two_sevenths_le_singleTuranDensity_completeMinusEdge_three_four :
    (2 : ℝ) / 7 ≤ singleTuranDensity (completeMinusEdge 3 4) := by
  let G := fun r : ℕ ↦ blowupVert (iterBlowup franklFurediS6 r) 1
  have hfree : ∀ r : ℕ, ¬ (completeMinusEdge 3 4).Embeds (G r) := fun r ↦
    not_embeds_completeMinusEdge_of_miss_two (miss_two_of_vertexLink_cliqueFree3
      (cliqueFree_vertexLink_iterBlowup cliqueFree_vertexLink_franklFurediS6 (by omega) r) 1)
  have hcard_eq : ∀ r : ℕ, Fintype.card ((Fin r → Fin 6) × Fin 1) = 6 ^ r := fun r ↦ by
    simp [Fintype.card_prod]
  have hcard : Tendsto (fun r : ℕ ↦ Fintype.card ((Fin r → Fin 6) × Fin 1)) atTop atTop := by
    simp_rw [hcard_eq]
    exact tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun r hr ↦
      hr.trans (Nat.le_of_lt (Nat.lt_pow_self (by omega : 1 < 6)))⟩
  have hlim : Tendsto (fun r : ℕ ↦ 6 * (#(G r).edges : ℝ) /
      (Fintype.card ((Fin r → Fin 6) × Fin 1) : ℝ) ^ 3) atTop (nhds ((2 : ℝ) / 7)) := by
    refine tendsto_edgeDensity_iterBlowup_franklFurediS6.congr fun r ↦ ?_
    dsimp only [G]; rw [card_edges_blowupVert, one_pow, one_mul, hcard_eq]
  exact le_singleTuranDensity_of_seq G hfree hcard hlim

end FranklFurediBound

/-! ### Exact edge counts of `edgesTriple`, `edgesSkew`, and `extremalK53Minus` -/

section EdgeCounts

private lemma six_mul_sum_sq_succ (d : ℕ) :
    6 * ∑ m ∈ range (d + 1), m ^ 2 = d * (d + 1) * (2 * d + 1) := by
  induction d with
  | zero => simp
  | succ d ih => rw [sum_range_succ, mul_add, ih]; ring

private lemma three_mul_two_sum_sq (n : ℕ) :
    3 * (2 * ∑ m ∈ range n, m ^ 2) = (n - 1) * n * (2 * n - 1) := by
  cases n with
  | zero => simp
  | succ d =>
      rw [← mul_assoc, show 3 * 2 = 6 by rfl, six_mul_sum_sq_succ d, Nat.add_sub_cancel,
        show 2 * (d + 1) - 1 = 2 * d + 1 by omega]

/-- Exact edge count of the DeBiasio–Jiang bipartite `3`-graph `debiasioJiang n`, multiplied by
`3`: `3 * #(debiasioJiang n).edges = (n - 1) * n * (2 * n - 1)`. -/
theorem three_mul_card_edges_debiasioJiang (n : ℕ) :
    3 * #(debiasioJiang n).edges = (n - 1) * n * (2 * n - 1) := by
  let dom : Finset (Σ _ : Fin n, Fin n × Fin n × Bool) :=
    univ.sigma fun k : Fin n ↦
      (univ.filter (· < k)) ×ˢ (univ.filter (· < k)) ×ˢ (univ : Finset Bool)
  let mkEdge : (Σ _ : Fin n, Fin n × Fin n × Bool) → Finset (Fin n ⊕ Fin n) :=
    fun ⟨k, i, j, b⟩ ↦ {Sum.inl i, Sum.inr j, if b then Sum.inl k else Sum.inr k}
  let sumIdx : Fin n ⊕ Fin n → Fin n := Sum.elim id id
  have hbij : dom.card = #(debiasioJiang n).edges := by
    refine card_bij (fun t _ ↦ mkEdge t) ?_ ?_ ?_
    · rintro ⟨k, i, j, b⟩ ht
      simp only [dom, mem_sigma, mem_product, mem_filter, mem_univ, true_and, and_true] at ht
      rw [mem_edges_debiasioJiang_iff]
      refine ⟨i, j, k, ht.1, ht.2, ?_⟩
      cases b <;> simp [mkEdge]
    · rintro ⟨k₁, i₁, j₁, b₁⟩ ht₁ ⟨k₂, i₂, j₂, b₂⟩ ht₂ hEq
      simp only [dom, mem_sigma, mem_product, mem_filter, mem_univ, true_and, and_true] at ht₁ ht₂
      let z₁ : Fin n ⊕ Fin n := if b₁ then Sum.inl k₁ else Sum.inr k₁
      let z₂ : Fin n ⊕ Fin n := if b₂ then Sum.inl k₂ else Sum.inr k₂
      have hz₁ : sumIdx z₁ = k₁ := by cases b₁ <;> rfl
      have hz₂ : sumIdx z₂ = k₂ := by cases b₂ <;> rfl
      have hle₁ : ∀ w ∈ mkEdge ⟨k₁, i₁, j₁, b₁⟩, sumIdx w ≤ k₁ := fun w hw ↦ by
        simp only [mkEdge, mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact ht₁.1.le
        · exact ht₁.2.le
        · exact hz₁.le
      have hle₂ : ∀ w ∈ mkEdge ⟨k₂, i₂, j₂, b₂⟩, sumIdx w ≤ k₂ := fun w hw ↦ by
        simp only [mkEdge, mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact ht₂.1.le
        · exact ht₂.2.le
        · exact hz₂.le
      have hk : k₁ = k₂ := le_antisymm
        (hz₁ ▸ hle₂ z₁ (hEq ▸ by simp [mkEdge, z₁]))
        (hz₂ ▸ hle₁ z₂ (hEq.symm ▸ by simp [mkEdge, z₂]))
      subst hk
      have hz₂_mem : z₂ ∈ mkEdge ⟨k₁, i₁, j₁, b₁⟩ := hEq.symm ▸ by simp [mkEdge, z₂]
      simp only [mkEdge, mem_insert, mem_singleton] at hz₂_mem
      have hz_eq : z₂ = z₁ := by
        rcases hz₂_mem with h | h | h
        · exact absurd (hz₂.symm.trans (congrArg sumIdx h)) ht₁.1.ne'
        · exact absurd (hz₂.symm.trans (congrArg sumIdx h)) ht₁.2.ne'
        · exact h
      have hb : b₁ = b₂ := by
        revert hz_eq
        dsimp only [z₁, z₂]
        cases b₁ <;> cases b₂
        all_goals simp
      subst hb
      have hi_mem : (Sum.inl i₁ : Fin n ⊕ Fin n) ∈ mkEdge ⟨k₁, i₂, j₂, b₁⟩ :=
        hEq ▸ by simp [mkEdge]
      simp only [mkEdge, mem_insert, mem_singleton] at hi_mem
      have hi : i₁ = i₂ := by
        rcases hi_mem with h | h | h
        · exact Sum.inl.inj h
        · cases h
        · exact absurd (congrArg sumIdx h |>.trans hz₁) ht₁.1.ne
      have hj_mem : (Sum.inr j₁ : Fin n ⊕ Fin n) ∈ mkEdge ⟨k₁, i₂, j₂, b₁⟩ :=
        hEq ▸ by simp [mkEdge]
      simp only [mkEdge, mem_insert, mem_singleton] at hj_mem
      have hj : j₁ = j₂ := by
        rcases hj_mem with h | h | h
        · cases h
        · exact Sum.inr.inj h
        · exact absurd (congrArg sumIdx h |>.trans hz₁) ht₁.2.ne
      subst hi hj; rfl
    · intro e he
      rcases mem_edges_debiasioJiang_iff.mp he with ⟨i, j, k, hik, hjk, rfl | rfl⟩
      · exact ⟨⟨k, i, j, true⟩, by simp [dom, hik, hjk], rfl⟩
      · exact ⟨⟨k, i, j, false⟩, by simp [dom, hik, hjk], rfl⟩
  have hlt_card : ∀ k : Fin n, #(univ.filter fun i : Fin n ↦ i < k) = k.val := fun k ↦
    (card_bij (s := univ.filter fun i : Fin n ↦ i < k) (t := range k.val)
      (fun i _ ↦ i.val) (fun _ hi ↦ mem_range.mpr (mem_filter.mp hi).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, (mem_range.mp hm).trans k.isLt⟩,
        mem_filter.mpr ⟨mem_univ _, mem_range.mp hm⟩, rfl⟩)).trans (card_range k.val)
  have hdom : dom.card = 2 * ∑ m ∈ range n, m ^ 2 := by
    simp only [dom, card_sigma, card_product, hlt_card, card_univ, Fintype.card_bool]
    have hsum : (∑ k : Fin n, k.val * (k.val * 2)) = ∑ m ∈ range n, 2 * m ^ 2 :=
      sum_bij (fun k _ ↦ k.val) (fun k _ ↦ mem_range.mpr k.isLt) (fun _ _ _ _ h ↦ Fin.ext h)
        (fun m hm ↦ ⟨⟨m, mem_range.mp hm⟩, mem_univ _, rfl⟩) (fun k _ ↦ by ring)
    rw [hsum, ← mul_sum]
  rw [← hbij, hdom, three_mul_two_sum_sq]

/-- Asymptotic edge count `(2 / 3 - o(1)) * n ^ 3` of the DeBiasio–Jiang bipartite `3`-graph
(`main.tex:783`, ): `#(debiasioJiang n).edges / n ^ 3 → 2 / 3`. -/
theorem tendsto_card_edges_debiasioJiang_div_cube :
    Tendsto (fun n : ℕ ↦ (#(debiasioJiang n).edges : ℝ) / (n : ℝ) ^ 3)
      atTop (nhds ((2 : ℝ) / 3)) := by
  have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hfn : Tendsto (fun n : ℕ ↦ (2 : ℝ) / 3 - (1 : ℝ) / (n : ℝ) +
      ((1 : ℝ) / 3) * ((1 : ℝ) / (n : ℝ)) ^ 2) atTop (nhds ((2 : ℝ) / 3)) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ) / 3).sub hinv).add
      ((hinv.pow 2).const_mul ((1 : ℝ) / 3))
  refine hfn.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h3 := congrArg (fun m : ℕ ↦ (m : ℝ)) (three_mul_card_edges_debiasioJiang n)
  have h2n : 1 ≤ 2 * n := by omega
  have hs1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn]; simp
  have hs2 : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by rw [Nat.cast_sub h2n]; push_cast; rfl
  simp only [Nat.cast_mul, Nat.cast_ofNat, hs1, hs2] at h3
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiv : (#(debiasioJiang n).edges : ℝ) =
      (((n : ℝ) - 1) * (n : ℝ) * (2 * (n : ℝ) - 1)) / 3 := by linarith
  rw [hdiv]
  field_simp [hn0]
  ring

private def allowedTriples : Finset (Finset PartIdx) :=
  (univ : Finset PartIdx).powersetCard 3 \ forbiddenTriples

private lemma count_allowedTriples_q :
    (allowedTriples.filter fun t ↦ #(t.filter fun m ↦ m = 2 ∨ m = 5) = 0).card = 4 ∧
    (allowedTriples.filter fun t ↦ #(t.filter fun m ↦ m = 2 ∨ m = 5) = 1).card = 8 ∧
    (allowedTriples.filter fun t ↦ #(t.filter fun m ↦ m = 2 ∨ m = 5) = 2).card = 4 ∧
    (∀ t ∈ allowedTriples, #(t.filter fun m ↦ m = 2 ∨ m = 5) < 3) := by
  simp only [allowedTriples, forbiddenTriples_def]; decide

/-- Exact cardinality of the three-part edge class `edgesTriple r p q`. -/
theorem card_edgesTriple (r p q : ℕ) :
    let A := 6 ^ r * p
    let B := 6 ^ r * q
    (edgesTriple r p q).card = 4 * A ^ 3 + 8 * A ^ 2 * B + 4 * A * B ^ 2 := by
  intro A B
  rw [card_eq_sum_card_fiberwise (f := fun e ↦ e.image Sigma.fst) (t := allowedTriples)
    (fun e he ↦ by
      rcases mem_edgesTriple_iff.mp he with ⟨_, hc3, hnot⟩
      exact mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hc3⟩, hnot⟩)]
  have hfib : ∀ t ∈ allowedTriples,
      ({e ∈ edgesTriple r p q | e.image Sigma.fst = t}).card =
        ∏ m ∈ t, (6 ^ r * partMult p q m) := by
    intro t ht
    rcases mem_sdiff.mp ht with ⟨htp, htnot⟩
    have ht3 : t.card = 3 := (mem_powersetCard.mp htp).2
    let Φ : (∀ m : ↥t, PartBlock r p q m.1) → Finset (BlockVertex r p q) :=
      fun g ↦ (univ : Finset ↥t).image fun m ↦ ⟨m.1, g m⟩
    have hΦ_card : ∀ g, (Φ g).card = 3 := fun g ↦ by
      rw [card_image_of_injective _ (fun m₁ m₂ h ↦ Subtype.ext (congrArg Sigma.fst h)),
        card_univ, Fintype.card_coe, ht3]
    have hΦ_img : ∀ g, (Φ g).image Sigma.fst = t := fun g ↦ by
      ext x; simp only [Φ, image_image, mem_image, mem_univ, Function.comp_apply, true_and,
        Subtype.exists, exists_prop, exists_eq_right]
    have hbij : (univ : Finset (∀ m : ↥t, PartBlock r p q m.1)).card =
        ({e ∈ edgesTriple r p q | e.image Sigma.fst = t}).card := by
      refine card_bij (fun g _ ↦ Φ g) ?_ ?_ ?_
      · intro g _
        exact mem_filter.mpr ⟨mem_edgesTriple_iff.mpr
          ⟨hΦ_card g, (hΦ_img g).symm ▸ ht3, (hΦ_img g).symm ▸ htnot⟩, hΦ_img g⟩
      · intro g₁ _ g₂ _ hEq; funext m
        have hm : (⟨m.1, g₁ m⟩ : BlockVertex r p q) ∈ Φ g₂ :=
          hEq ▸ mem_image_of_mem _ (mem_univ m)
        rcases mem_image.mp hm with ⟨m', _, hm'⟩
        have hsub : m' = m := Subtype.ext (congrArg Sigma.fst hm')
        subst hsub; exact (eq_of_heq (Sigma.mk.inj hm').2).symm
      · intro e he
        rcases mem_filter.mp he with ⟨heT, himg⟩
        have he3 : e.card = 3 := (mem_edgesTriple_iff.mp heT).1
        have hex : ∀ m : ↥t, ∃ v ∈ e, v.1 = m.1 := fun m ↦ mem_image.mp (himg.symm ▸ m.2)
        let g : ∀ m : ↥t, PartBlock r p q m.1 := fun m ↦ (hex m).choose_spec.2 ▸ (hex m).choose.2
        have hcast : ∀ (v : BlockVertex r p q) {i : PartIdx} (h : v.1 = i),
            (⟨i, h ▸ v.2⟩ : BlockVertex r p q) = v := by rintro ⟨i, x⟩ _ rfl; rfl
        refine ⟨g, mem_univ g, eq_of_subset_of_card_le (fun w hw ↦ ?_) (by rw [he3, hΦ_card g])⟩
        rcases mem_image.mp hw with ⟨m, _, rfl⟩
        rw [show (⟨m.1, g m⟩ : BlockVertex r p q) = (hex m).choose from
          hcast (hex m).choose (hex m).choose_spec.2]
        exact (hex m).choose_spec.1
    rw [← hbij, card_univ, Fintype.card_pi]
    simp only [card_partBlock]
    exact Finset.prod_coe_sort t (fun m ↦ 6 ^ r * partMult p q m)
  rw [sum_congr rfl hfib]
  have hprod : ∀ t ∈ allowedTriples, ∏ m ∈ t, (6 ^ r * partMult p q m) =
      B ^ #(t.filter fun m ↦ m = 2 ∨ m = 5) * A ^ (3 - #(t.filter fun m ↦ m = 2 ∨ m = 5)) := by
    intro t ht
    have ht3 : t.card = 3 := (mem_powersetCard.mp (mem_sdiff.mp ht).1).2
    have hite : ∀ m : PartIdx, 6 ^ r * partMult p q m = if m = 2 ∨ m = 5 then B else A :=
      fun m ↦ by rw [partMult_apply]; dsimp only [A, B]; split_ifs <;> rfl
    simp_rw [hite, prod_ite, prod_const]
    have hadd := card_filter_add_card_filter_not (s := t) (fun m ↦ m = 2 ∨ m = 5)
    rw [show #{m ∈ t | ¬(m = 2 ∨ m = 5)} = 3 - #{m ∈ t | m = 2 ∨ m = 5} by omega]
  rw [sum_congr rfl hprod]
  rcases count_allowedTriples_q with ⟨hc0, hc1, hc2, hlt3⟩
  have hpart : allowedTriples = (range 3).biUnion
      fun k ↦ allowedTriples.filter fun t ↦ #(t.filter fun m ↦ m = 2 ∨ m = 5) = k := by
    ext t; simp only [mem_biUnion, mem_range, mem_filter]
    exact ⟨fun ht ↦ ⟨_, hlt3 t ht, ht, rfl⟩, fun ⟨_, _, ht, _⟩ ↦ ht⟩
  conv_lhs => rw [hpart]
  rw [sum_biUnion (fun k₁ _ k₂ _ hne ↦ disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2))]
  have hinner : ∀ k : ℕ,
      (∑ t ∈ allowedTriples.filter (fun t ↦ #(t.filter fun m ↦ m = 2 ∨ m = 5) = k),
        B ^ #(t.filter fun m ↦ m = 2 ∨ m = 5) *
          A ^ (3 - #(t.filter fun m ↦ m = 2 ∨ m = 5))) =
      (allowedTriples.filter fun t ↦ #(t.filter fun m ↦ m = 2 ∨ m = 5) = k).card *
        (B ^ k * A ^ (3 - k)) := fun k ↦ by
    rw [sum_congr rfl fun t ht ↦ by rw [(mem_filter.mp ht).2], sum_const, smul_eq_mul]
  simp only [sum_range_succ, sum_range_zero, zero_add, hinner, hc0, hc1, hc2]; ring

private def skewPairs : Finset (PartIdx × PartIdx) :=
  univ.filter fun pq ↦ allowedSkew pq.1 pq.2 = true

private lemma skewPairs_partition_props :
    (skewPairs.filter fun pq ↦ pq.1 = 2 ∨ pq.1 = 5).card = 4 ∧
    (skewPairs.filter fun pq ↦ ¬(pq.1 = 2 ∨ pq.1 = 5)).card = 4 ∧
    (∀ pq ∈ skewPairs, (pq.1 = 2 ∨ pq.1 = 5) → ¬(pq.2 = 2 ∨ pq.2 = 5)) ∧
    (∀ pq ∈ skewPairs, ¬(pq.1 = 2 ∨ pq.1 = 5) → (pq.2 = 2 ∨ pq.2 = 5)) := by
  simp only [skewPairs, mem_filter, mem_univ, true_and, allowedSkew_def]; decide

/-- Exact cardinality of the `(2, 1)`-skewed bipartite edge class `edgesSkew r p q`. -/
theorem card_edgesSkew (r p q : ℕ) :
    let A := 6 ^ r * p
    let B := 6 ^ r * q
    (edgesSkew r p q).card = 4 * A.choose 2 * B + 4 * B.choose 2 * A := by
  intro A B
  let fib := fun pq : PartIdx × PartIdx ↦ (edgesSkew r p q).filter fun e ↦
    (e.filter fun v ↦ v.1 = pq.1).card = 2 ∧ (e.filter fun v ↦ v.1 = pq.2).card = 1
  have hpart : edgesSkew r p q = skewPairs.biUnion fib := by
    ext e; simp only [fib, skewPairs, mem_biUnion, mem_filter, mem_univ, true_and]
    refine ⟨fun he ↦ ?_, fun ⟨_, _, he, _⟩ ↦ he⟩
    rcases mem_edgesSkew_iff.mp he with ⟨_, i, j, hsk, hi, hj⟩
    exact ⟨(i, j), hsk, he, hi, hj⟩
  have hdisj : (skewPairs : Set (PartIdx × PartIdx)).PairwiseDisjoint fib := by
    intro ⟨i₁, j₁⟩ h1 ⟨i₂, j₂⟩ h2 hne
    have hsk1 : allowedSkew i₁ j₁ = true := (mem_filter.mp h1).2
    have hsk2 : allowedSkew i₂ j₂ = true := (mem_filter.mp h2).2
    have hij1 : i₁ ≠ j₁ := fun h ↦ by
      subst h; exact Bool.false_ne_true (allowedSkew_irrefl i₁ ▸ hsk1)
    have hij2 : i₂ ≠ j₂ := fun h ↦ by
      subst h; exact Bool.false_ne_true (allowedSkew_irrefl i₂ ▸ hsk2)
    refine disjoint_left.mpr fun e he1 he2 ↦ hne ?_
    rcases mem_filter.mp he1 with ⟨heE, hi1, hj1⟩
    rcases mem_filter.mp he2 with ⟨_, hi2, hj2⟩
    rcases eq_pair_of_mem_edgesSkew hij1 (mem_edgesSkew_iff.mp heE).1 hi1 hj1 hi2 hj2 hij2 with
      ⟨rfl, rfl⟩
    rfl
  rw [hpart, card_biUnion hdisj]
  have hfib : ∀ pq ∈ skewPairs, #(fib pq) =
      (6 ^ r * partMult p q pq.1).choose 2 * (6 ^ r * partMult p q pq.2) := by
    rintro ⟨i, j⟩ hpq
    have hsk : allowedSkew i j = true := (mem_filter.mp hpq).2
    have hij : i ≠ j := fun h ↦ by subst h; exact Bool.false_ne_true (allowedSkew_irrefl i ▸ hsk)
    let embI : PartBlock r p q i ↪ BlockVertex r p q :=
      ⟨fun x ↦ ⟨i, x⟩, fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2⟩
    let dom := (univ : Finset (PartBlock r p q i)).powersetCard 2 ×ˢ
      (univ : Finset (PartBlock r p q j))
    let Ψ : Finset (PartBlock r p q i) × PartBlock r p q j → Finset (BlockVertex r p q) :=
      fun sy ↦ sy.1.map embI ∪ {⟨j, sy.2⟩}
    have hΨ_not : ∀ (s : Finset (PartBlock r p q i)) (y : PartBlock r p q j),
        (⟨j, y⟩ : BlockVertex r p q) ∉ s.map embI := by
      intro s y hm; rcases mem_map.mp hm with ⟨x, _, hx⟩
      exact hij (congrArg Sigma.fst hx)
    have hΨ_fi : ∀ sy : Finset (PartBlock r p q i) × PartBlock r p q j,
        (Ψ sy).filter (fun v ↦ v.1 = i) = sy.1.map embI := fun ⟨s, y⟩ ↦ by
      ext v; simp only [Ψ, mem_filter, mem_union, mem_singleton]
      refine ⟨fun ⟨hv, hvi⟩ ↦ hv.elim id fun h ↦ absurd (hvi.symm.trans (congrArg Sigma.fst h)) hij,
        fun hv ↦ ⟨Or.inl hv, ?_⟩⟩
      rcases mem_map.mp hv with ⟨x, _, rfl⟩; rfl
    have hΨ_fj : ∀ sy : Finset (PartBlock r p q i) × PartBlock r p q j,
        (Ψ sy).filter (fun v ↦ v.1 = j) = {⟨j, sy.2⟩} := fun ⟨s, y⟩ ↦ by
      ext v; simp only [Ψ, mem_filter, mem_union, mem_singleton]
      refine ⟨fun ⟨hv, hvj⟩ ↦ hv.elim (fun hm ↦ ?_) id, fun hv ↦ ⟨Or.inr hv, hv ▸ rfl⟩⟩
      rcases mem_map.mp hm with ⟨x, _, rfl⟩; exact absurd hvj hij
    have hbij : dom.card = #(fib (i, j)) := by
      refine card_bij (fun sy _ ↦ Ψ sy) ?_ ?_ ?_
      · rintro ⟨s, y⟩ hsy
        have hs2 : s.card = 2 := (mem_powersetCard.mp (mem_product.mp hsy).1).2
        have hc3 : (Ψ (s, y)).card = 3 := by
          rw [card_union_of_disjoint (disjoint_singleton_right.mpr (hΨ_not s y)),
            card_map, hs2, card_singleton]
        have hci : #((Ψ (s, y)).filter fun v ↦ v.1 = i) = 2 := by rw [hΨ_fi, card_map, hs2]
        have hcj : #((Ψ (s, y)).filter fun v ↦ v.1 = j) = 1 := by rw [hΨ_fj, card_singleton]
        exact mem_filter.mpr ⟨mem_edgesSkew_iff.mpr ⟨hc3, i, j, hsk, hci, hcj⟩, hci, hcj⟩
      · rintro ⟨s₁, y₁⟩ _ ⟨s₂, y₂⟩ _ hEq
        have hs : s₁ = s₂ := Finset.map_injective embI
          ((hΨ_fi (s₁, y₁)).symm.trans (congrArg (Finset.filter (fun v ↦ v.1 = i)) hEq |>.trans
            (hΨ_fi (s₂, y₂))))
        have hy_mk : (⟨j, y₁⟩ : BlockVertex r p q) = ⟨j, y₂⟩ := singleton_injective
          ((hΨ_fj (s₁, y₁)).symm.trans (congrArg (Finset.filter (fun v ↦ v.1 = j)) hEq |>.trans
            (hΨ_fj (s₂, y₂))))
        exact Prod.ext hs (eq_of_heq (Sigma.mk.inj hy_mk).2)
      · intro e he
        rcases mem_filter.mp he with ⟨heE, hci, hcj⟩
        have he3 : e.card = 3 := (mem_edgesSkew_iff.mp heE).1
        let s : Finset (PartBlock r p q i) := univ.filter fun x ↦ embI x ∈ e
        have hs_map : s.map embI = e.filter (fun v ↦ v.1 = i) := by
          ext ⟨m, x⟩; simp only [s, embI, Finset.mem_map, mem_filter, mem_univ, true_and]
          refine ⟨by rintro ⟨x', hx', hEq⟩; exact ⟨hEq ▸ hx', (congrArg Sigma.fst hEq).symm⟩,
            fun ⟨hve, hmi⟩ ↦ ?_⟩
          cases hmi; exact ⟨x, hve, rfl⟩
        have hs2 : s.card = 2 := by rw [← card_map embI, hs_map, hci]
        rcases card_pos.mp (by rw [hcj]; omega) with ⟨v, hv⟩
        rcases mem_filter.mp hv with ⟨hve, hvj⟩
        rcases v with ⟨m, y⟩; dsimp only at hvj; subst hvj
        have hΨ_sub : Ψ (s, y) ⊆ e := union_subset
          (hs_map.trans_subset (filter_subset _ e)) (singleton_subset_iff.mpr hve)
        have hΨ_c3 : (Ψ (s, y)).card = 3 := by
          rw [card_union_of_disjoint (disjoint_singleton_right.mpr (hΨ_not s y)),
            card_map, hs2, card_singleton]
        exact ⟨(s, y), mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ s, hs2⟩, mem_univ y⟩,
          eq_of_subset_of_card_le hΨ_sub (by rw [he3, hΨ_c3])⟩
    rw [← hbij]; simp only [dom, card_product, card_powersetCard, card_univ, card_partBlock]
  rw [sum_congr rfl hfib, ← sum_filter_add_sum_filter_not skewPairs (fun pq ↦ pq.1 = 2 ∨ pq.1 = 5)]
  rcases skewPairs_partition_props with ⟨hcB, hcA, hBA, hAB⟩
  have hsum1 : (∑ pq ∈ skewPairs.filter (fun pq ↦ pq.1 = 2 ∨ pq.1 = 5),
      (6 ^ r * partMult p q pq.1).choose 2 * (6 ^ r * partMult p q pq.2)) = 4 * B.choose 2 * A := by
    rw [sum_congr rfl fun pq hpq ↦ ?_, sum_const, hcB, smul_eq_mul, mul_assoc]
    rcases mem_filter.mp hpq with ⟨hpqS, h1⟩
    have h2 := hBA pq hpqS h1
    rw [partMult_apply, partMult_apply, ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]
  have hsum2 : (∑ pq ∈ skewPairs.filter (fun pq ↦ ¬(pq.1 = 2 ∨ pq.1 = 5)),
      (6 ^ r * partMult p q pq.1).choose 2 * (6 ^ r * partMult p q pq.2)) = 4 * A.choose 2 * B := by
    rw [sum_congr rfl fun pq hpq ↦ ?_, sum_const, hcA, smul_eq_mul, mul_assoc]
    rcases mem_filter.mp hpq with ⟨hpqS, h1⟩
    have h2 := hAB pq hpqS h1
    rw [partMult_apply, partMult_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
      ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)]
  rw [hsum1, hsum2]; ring

/-- Exact edge count of `extremalK53Minus r p q`, multiplied by `3`. -/
theorem three_mul_card_edges_extremalK53Minus (r p q : ℕ) :
    let A := 6 ^ r * p
    let B := 6 ^ r * q
    3 * #(extremalK53Minus r p q).edges =
      3 * (4 * A ^ 3 + 8 * A ^ 2 * B + 4 * A * B ^ 2 +
           4 * A.choose 2 * B + 4 * B.choose 2 * A +
           (4 * p ^ 3 + 2 * q ^ 3) * #(iterBlowup franklFurediS6 r).edges) +
      2 * ((A - 1) * A * (2 * A - 1)) := by
  intro A B
  let bip := edgesSkew r p q ∪ edgesDJ01 r p q ∪ edgesDJ34 r p q
  have hgrp : (extremalK53Minus r p q).edges =
      (edgesTriple r p q ∪ bip) ∪ edgesDiag r p q := by
    ext e; simp only [edges_extremalK53Minus, bip, mem_union, or_assoc]
  have hd_tb : Disjoint (edgesTriple r p q) bip := disjoint_left.mpr fun e ht hb ↦ by
    have h3 := (mem_edgesTriple_iff.mp ht).2.1
    have h2 := card_image_fst_of_mem_bipartite hb
    omega
  have hd_td : Disjoint (edgesTriple r p q ∪ bip) (edgesDiag r p q) :=
    disjoint_left.mpr fun e htb hd ↦ by
      have h1 := card_image_fst_of_mem_edgesDiag hd
      rcases mem_union.mp htb with ht | hb
      · have h3 := (mem_edgesTriple_iff.mp ht).2.1; omega
      · have h2 := card_image_fst_of_mem_bipartite hb; omega
  have hd_sk01 : Disjoint (edgesSkew r p q) (edgesDJ01 r p q) :=
    disjoint_left.mpr fun e hsk h01 ↦ by
      rcases image_fst_edgesSkew hsk with ⟨i, j, hij, himg⟩
      exact (allowedSkew_not_dj i j hij).1 (himg.symm.trans (image_fst_edgesDJ01 h01))
  have hd_34 : Disjoint (edgesSkew r p q ∪ edgesDJ01 r p q) (edgesDJ34 r p q) :=
    disjoint_left.mpr fun e h h34 ↦ by
      rcases mem_union.mp h with hsk | h01
      · rcases image_fst_edgesSkew hsk with ⟨i, j, hij, himg⟩
        exact (allowedSkew_not_dj i j hij).2 (himg.symm.trans (image_fst_edgesDJ34 h34))
      · exact absurd ((image_fst_edgesDJ01 h01).symm.trans (image_fst_edgesDJ34 h34)) (by decide)
  have hcard : #(extremalK53Minus r p q).edges =
      (edgesTriple r p q).card + (edgesSkew r p q).card + (edgesDJ01 r p q).card +
        (edgesDJ34 r p q).card + (edgesDiag r p q).card := by
    rw [hgrp, card_union_of_disjoint hd_td, card_union_of_disjoint hd_tb]
    dsimp only [bip]
    rw [card_union_of_disjoint hd_34, card_union_of_disjoint hd_sk01]; ring
  rw [hcard, card_edgesTriple, card_edgesSkew, card_edgesDJ01, card_edgesDJ34, card_edgesDiag]
  have hdj := three_mul_card_edges_debiasioJiang A
  dsimp only [A, B] at hdj ⊢
  linarith

end EdgeCounts

/-! ### Asymptotic edge density and main `K_5^{(3)-}` lower bound -/

section AsymptoticBound

/-- The homogeneous degree-`3` asymptotic edge-density polynomial
`(232 / 7) * x ^ 3 + (4 / 7) * y ^ 3 + 60 * x ^ 2 * y + 36 * x * y ^ 2` of `H(r, p, q)`. -/
noncomputable def k53DensityPoly (x y : ℝ) : ℝ :=
  (232 / 7) * x ^ 3 + (4 / 7) * y ^ 3 + 60 * x ^ 2 * y + 36 * x * y ^ 2

/-- Definitional unfolding of `k53DensityPoly x y`. -/
@[simp] lemma k53DensityPoly_apply (x y : ℝ) :
    k53DensityPoly x y =
      (232 / 7) * x ^ 3 + (4 / 7) * y ^ 3 + 60 * x ^ 2 * y + 36 * x * y ^ 2 := by rfl

/-- Constrained maximization of `k53DensityPoly` on `0 ≤ y`, `4 * x + 2 * y = 1`
(`main.tex:829`, in particular for all `x, y ≥ 0` with `4 * x + 2 * y = 1`):
`k53DensityPoly x y ≤ (31097 + 277 * √277) / 59248`. -/
theorem k53DensityPoly_le_max_of_constraint {x y : ℝ}
    (hy : 0 ≤ y) (hsum : 4 * x + 2 * y = 1) :
    k53DensityPoly x y ≤ (31097 + 277 * Real.sqrt 277) / 59248 := by
  let s : ℝ := Real.sqrt 277
  have hs2 : s ^ 2 = 277 := Real.sq_sqrt (by norm_num)
  have hs_gt16 : 16 < s := by
    have h16 : (16 : ℝ) ^ 2 < s ^ 2 := by rw [hs2]; norm_num
    nlinarith [Real.sqrt_nonneg 277]
  have hy_eq : y = (1 - 4 * x) / 2 := by linarith
  have hident : (31097 + 277 * s) / 59248 - k53DensityPoly x y =
      (x - (45 - s) / 184) ^ 2 * (90 + 4 * s - 368 * x) / 7 -
        ((3 * (184 * x - 45) + 2 * s) / 118496) * (s ^ 2 - 277) := by
    rw [hy_eq]; dsimp [k53DensityPoly]; ring
  rw [hs2, sub_self, mul_zero, sub_zero] at hident
  have hlin_pos : 0 < 90 + 4 * s - 368 * x := by linarith
  have hnonneg : 0 ≤ (x - (45 - s) / 184) ^ 2 * (90 + 4 * s - 368 * x) / 7 :=
    div_nonneg (mul_nonneg (sq_nonneg _) hlin_pos.le) (by norm_num)
  linarith

/-- Unique maximizer characterization for `k53DensityPoly` on `0 ≤ y`, `4 * x + 2 * y = 1`
(`main.tex:829`): equality with `(31097 + 277 * √277) / 59248` holds iff
`x = (45 - √277) / 184` and `y = (1 + √277) / 92`. -/
theorem k53DensityPoly_eq_max_iff_of_constraint {x y : ℝ}
    (hy : 0 ≤ y) (hsum : 4 * x + 2 * y = 1) :
    k53DensityPoly x y = (31097 + 277 * Real.sqrt 277) / 59248 ↔
      x = (45 - Real.sqrt 277) / 184 ∧ y = (1 + Real.sqrt 277) / 92 := by
  let s : ℝ := Real.sqrt 277
  have hs2 : s ^ 2 = 277 := Real.sq_sqrt (by norm_num)
  have hs_gt16 : 16 < s := by
    have h16 : (16 : ℝ) ^ 2 < s ^ 2 := by rw [hs2]; norm_num
    nlinarith [Real.sqrt_nonneg 277]
  have hy_eq : y = (1 - 4 * x) / 2 := by linarith
  have hident : (31097 + 277 * s) / 59248 - k53DensityPoly x y =
      (x - (45 - s) / 184) ^ 2 * (90 + 4 * s - 368 * x) / 7 -
        ((3 * (184 * x - 45) + 2 * s) / 118496) * (s ^ 2 - 277) := by
    rw [hy_eq]; dsimp [k53DensityPoly]; ring
  rw [hs2, sub_self, mul_zero, sub_zero] at hident
  have hlin_pos : 0 < 90 + 4 * s - 368 * x := by linarith
  refine ⟨fun hEq ↦ ?_, ?_⟩
  · have hzero : (x - (45 - s) / 184) ^ 2 * (90 + 4 * s - 368 * x) = 0 := by linarith
    have hsq0 : (x - (45 - s) / 184) ^ 2 = 0 :=
      (mul_eq_zero.mp hzero).resolve_right hlin_pos.ne'
    have hx_val : x = (45 - s) / 184 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    exact ⟨hx_val, by linarith⟩
  · rintro ⟨hx_eq, _⟩
    have hzero : (x - (45 - s) / 184) ^ 2 = 0 := by
      change (x - (45 - Real.sqrt 277) / 184) ^ 2 = 0
      rw [hx_eq, sub_self, zero_pow (by norm_num)]
    rw [hzero, zero_mul, zero_div] at hident
    linarith

private lemma two_mul_choose_two_cast (n : ℕ) :
    2 * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
      rw [show m + 1 = m.succ from rfl, Nat.choose_succ_succ m 1, Nat.choose_one_right]
      push_cast; linarith

/-- For every `p ≥ 1` and `q ≥ 1`, taking `r → ∞` in `extremalK53Minus r p q` shows that
`k53DensityPoly (p / (4 * p + 2 * q)) (q / (4 * p + 2 * q)) ≤ π(K_5^{(3)-})`. -/
theorem k53DensityPoly_le_singleTuranDensity {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    let S : ℝ := 4 * (p : ℝ) + 2 * (q : ℝ)
    k53DensityPoly ((p : ℝ) / S) ((q : ℝ) / S) ≤ singleTuranDensity (completeMinusEdge 3 5) := by
  intro S
  let x : ℝ := (p : ℝ) / S
  let y : ℝ := (q : ℝ) / S
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hS_pos : 0 < S := by dsimp [S]; positivity
  have hcard : Tendsto (fun r : ℕ ↦ Fintype.card (BlockVertex r p q)) atTop atTop := by
    simp_rw [card_blockVertex]
    exact tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun r hr ↦ hr.trans
      ((Nat.le_of_lt (Nat.lt_pow_self (by omega : 1 < 6))).trans
        (Nat.le_mul_of_pos_right _ (by omega)))⟩
  let c₀ : ℝ := 32 * x ^ 3 + 60 * x ^ 2 * y + 36 * x * y ^ 2
  let c₁ : ℝ := 4 * x ^ 3 + 2 * y ^ 3
  let e₁ : ℝ := (24 * (p : ℝ) * (q : ℝ) + 12 * (p : ℝ) ^ 2) / S ^ 3
  let e₂ : ℝ := 4 * (p : ℝ) / S ^ 3
  have hformula : ∀ r : ℕ,
      6 * (#(extremalK53Minus r p q).edges : ℝ) / (Fintype.card (BlockVertex r p q) : ℝ) ^ 3 =
        c₀ + c₁ * (6 * (#(iterBlowup franklFurediS6 r).edges : ℝ) / ((6 ^ r : ℕ) : ℝ) ^ 3) -
          e₁ * (1 / 6 : ℝ) ^ r + e₂ * (1 / 36 : ℝ) ^ r := by
    intro r
    have h6r_ge1 : 1 ≤ 6 ^ r := Nat.one_le_pow r 6 (by omega)
    have hA_ge1 : 1 ≤ 6 ^ r * p := Nat.mul_le_mul h6r_ge1 hp
    have h2A_ge1 : 1 ≤ 2 * (6 ^ r * p) := by omega
    have h3 := congrArg (fun m : ℕ ↦ (2 : ℝ) * (m : ℝ))
      (three_mul_card_edges_extremalK53Minus r p q)
    have h6E : 6 * (#(extremalK53Minus r p q).edges : ℝ) =
        (2 : ℝ) * ((3 * #(extremalK53Minus r p q).edges : ℕ) : ℝ) := by push_cast; ring
    have hchA := two_mul_choose_two_cast (6 ^ r * p)
    have hchB := two_mul_choose_two_cast (6 ^ r * q)
    have hsub1 : ((6 ^ r * p - 1 : ℕ) : ℝ) = (6 : ℝ) ^ r * (p : ℝ) - 1 := by
      rw [Nat.cast_sub hA_ge1]; push_cast; rfl
    have hsub2 : ((2 * (6 ^ r * p) - 1 : ℕ) : ℝ) = 2 * ((6 : ℝ) ^ r * (p : ℝ)) - 1 := by
      rw [Nat.cast_sub h2A_ge1]; push_cast; rfl
    have hlinA : ((6 ^ r * p).choose 2 : ℝ) =
        ((6 : ℝ) ^ r * p) * ((6 : ℝ) ^ r * p - 1) / 2 := by push_cast at hchA; linarith
    have hlinB : ((6 ^ r * q).choose 2 : ℝ) =
        ((6 : ℝ) ^ r * q) * ((6 : ℝ) ^ r * q - 1) / 2 := by push_cast at hchB; linarith
    rw [card_blockVertex, h6E, h3]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hsub1, hsub2, hlinA, hlinB]
    have h6r0 : (6 : ℝ) ^ r ≠ 0 := by positivity
    have hS0 : S ≠ 0 := hS_pos.ne'
    have hpow1 : (1 / 6 : ℝ) ^ r = 1 / (6 : ℝ) ^ r := one_div_pow 6 r
    have hpow2 : (1 / 36 : ℝ) ^ r = 1 / ((6 : ℝ) ^ r) ^ 2 := by
      rw [show (1 / 36 : ℝ) = (1 / 6 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul, hpow1,
        one_div_pow]
    dsimp only [c₀, c₁, e₁, e₂, x, y]
    rw [hpow1, hpow2]
    field_simp [h6r0, hS0]
    ring
  have hlim0 : Tendsto (fun r : ℕ ↦ (1 / 6 : ℝ) ^ r) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlim00 : Tendsto (fun r : ℕ ↦ (1 / 36 : ℝ) ^ r) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlim : Tendsto
      (fun r : ℕ ↦ 6 * (#(extremalK53Minus r p q).edges : ℝ) /
        (Fintype.card (BlockVertex r p q) : ℝ) ^ 3)
      atTop (nhds (k53DensityPoly x y)) := by
    have hcomb := ((tendsto_const_nhds (x := c₀).add
      (tendsto_edgeDensity_iterBlowup_franklFurediS6.const_mul c₁)).sub
      (hlim0.const_mul e₁)).add (hlim00.const_mul e₂)
    have htarget : c₀ + c₁ * ((2 : ℝ) / 7) - e₁ * 0 + e₂ * 0 = k53DensityPoly x y := by
      dsimp only [c₀, c₁, k53DensityPoly]; ring
    rw [htarget] at hcomb
    exact hcomb.congr fun r ↦ (hformula r).symm
  exact le_singleTuranDensity_of_seq (fun r ↦ extremalK53Minus r p q)
    (fun r ↦ not_embeds_completeMinusEdge_five_extremalK53Minus r p q) hcard hlim

private lemma tendsto_dyadic_floor_approx {z : ℝ} (hz : 0 ≤ z) :
    Tendsto (fun m : ℕ ↦ ((⌊(2 : ℝ) ^ m * z⌋₊ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m) atTop (nhds z) := by
  have hhalf : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hupper : Tendsto (fun m : ℕ ↦ z + (1 / 2 : ℝ) ^ m) atTop (nhds z) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := z)).add hhalf
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper (fun m ↦ ?_)
    (fun m ↦ ?_)
  · have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    rw [le_div_iff₀ h2m, mul_comm]
    exact_mod_cast (Nat.lt_floor_add_one ((2 : ℝ) ^ m * z)).le
  · have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hfl : (⌊(2 : ℝ) ^ m * z⌋₊ : ℝ) ≤ (2 : ℝ) ^ m * z := Nat.floor_le (by positivity)
    have hdiv : (⌊(2 : ℝ) ^ m * z⌋₊ : ℝ) / (2 : ℝ) ^ m ≤ z :=
      (div_le_iff₀ h2m).mpr (by linarith)
    have hpow : 1 / (2 : ℝ) ^ m = (1 / 2 : ℝ) ^ m := (one_div_pow 2 m).symm
    push_cast; rw [add_div, hpow]; linarith

/-- **Lower bound on the Turán density of `K_5^{(3)-}`**:
`(31097 + 277 * √277) / 59248 ≤ singleTuranDensity (completeMinusEdge 3 5)`. -/
theorem lower_bound_singleTuranDensity_completeMinusEdge_three_five :
    (31097 + 277 * Real.sqrt 277) / 59248 ≤ singleTuranDensity (completeMinusEdge 3 5) := by
  let s : ℝ := Real.sqrt 277
  have hs2 : s ^ 2 = 277 := Real.sq_sqrt (by norm_num)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg 277
  have hs_lt17 : s < 17 := by nlinarith
  let xStar : ℝ := (45 - s) / 184
  let yStar : ℝ := (1 + s) / 92
  have hx_nonneg : 0 ≤ xStar := by dsimp [xStar]; linarith
  have hy_nonneg : 0 ≤ yStar := by dsimp [yStar]; linarith
  have hsum_star : 4 * xStar + 2 * yStar = 1 := by dsimp [xStar, yStar]; ring
  have hval_star : k53DensityPoly xStar yStar = (31097 + 277 * s) / 59248 := by
    have hdiff : k53DensityPoly xStar yStar - (31097 + 277 * s) / 59248 =
        (-s / 118496) * (s ^ 2 - 277) := by
      dsimp [k53DensityPoly, xStar, yStar]; ring
    rw [hs2, sub_self, mul_zero] at hdiff
    linarith
  let pm : ℕ → ℕ := fun m ↦ ⌊(2 : ℝ) ^ m * xStar⌋₊ + 1
  let qm : ℕ → ℕ := fun m ↦ ⌊(2 : ℝ) ^ m * yStar⌋₊ + 1
  let u : ℕ → ℝ := fun m ↦ (pm m : ℝ) / (2 : ℝ) ^ m
  let v : ℕ → ℝ := fun m ↦ (qm m : ℝ) / (2 : ℝ) ^ m
  have hu : Tendsto u atTop (nhds xStar) := tendsto_dyadic_floor_approx hx_nonneg
  have hv : Tendsto v atTop (nhds yStar) := tendsto_dyadic_floor_approx hy_nonneg
  have hden_lim : Tendsto (fun m ↦ 4 * u m + 2 * v m) atTop (nhds 1) := by
    rw [← hsum_star]; exact (hu.const_mul 4).add (hv.const_mul 2)
  let xm : ℕ → ℝ := fun m ↦ (pm m : ℝ) / (4 * (pm m : ℝ) + 2 * (qm m : ℝ))
  let ym : ℕ → ℝ := fun m ↦ (qm m : ℝ) / (4 * (pm m : ℝ) + 2 * (qm m : ℝ))
  have hxm_eq : ∀ m, xm m = u m / (4 * u m + 2 * v m) := fun m ↦ by
    have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
    have hpm_pos : (0 : ℝ) < pm m := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hqm_pos : (0 : ℝ) < qm m := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hden0 : 4 * (pm m : ℝ) + 2 * (qm m : ℝ) ≠ 0 := by positivity
    dsimp only [xm, u, v]; field_simp [h2m, hden0]
  have hym_eq : ∀ m, ym m = v m / (4 * u m + 2 * v m) := fun m ↦ by
    have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
    have hpm_pos : (0 : ℝ) < pm m := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hqm_pos : (0 : ℝ) < qm m := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hden0 : 4 * (pm m : ℝ) + 2 * (qm m : ℝ) ≠ 0 := by positivity
    dsimp only [ym, u, v]; field_simp [h2m, hden0]
  have hxm : Tendsto xm atTop (nhds xStar) := by
    simpa only [div_one] using (hu.div hden_lim one_ne_zero).congr fun m ↦ (hxm_eq m).symm
  have hym : Tendsto ym atTop (nhds yStar) := by
    simpa only [div_one] using (hv.div hden_lim one_ne_zero).congr fun m ↦ (hym_eq m).symm
  have hpoly : Tendsto (fun m ↦ k53DensityPoly (xm m) (ym m)) atTop
      (nhds (k53DensityPoly xStar yStar)) := by
    dsimp only [k53DensityPoly]
    exact ((((hxm.pow 3).const_mul (232 / 7)).add ((hym.pow 3).const_mul (4 / 7))).add
      (((hxm.pow 2).const_mul 60).mul hym)).add ((hxm.const_mul 36).mul (hym.pow 2))
  rw [hval_star] at hpoly
  refine le_of_tendsto_of_tendsto hpoly tendsto_const_nhds (Filter.Eventually.of_forall fun m ↦ ?_)
  exact k53DensityPoly_le_singleTuranDensity (p := pm m) (q := qm m)
    (Nat.succ_le_succ (Nat.zero_le _)) (Nat.succ_le_succ (Nat.zero_le _))

/-- Six-decimal enclosure `0.602673 < (31097 + 277 * √277) / 59248 < 0.602674` and strict rational
lower bound `0.602673 < π(K_5^{(3)-})` matching `main.tex:587`. -/
theorem decimal_enclosure_k53_lower_bound :
    (602673 : ℝ) / 1000000 < (31097 + 277 * Real.sqrt 277) / 59248 ∧
    (31097 + 277 * Real.sqrt 277) / 59248 < (602674 : ℝ) / 1000000 ∧
    (602673 : ℝ) / 1000000 < singleTuranDensity (completeMinusEdge 3 5) := by
  have hs2 : Real.sqrt 277 ^ 2 = 277 := Real.sq_sqrt (by norm_num)
  have hs_nonneg : 0 ≤ Real.sqrt 277 := Real.sqrt_nonneg 277
  have hlow : (602673 : ℝ) / 1000000 < (31097 + 277 * Real.sqrt 277) / 59248 := by nlinarith
  have hhigh : (31097 + 277 * Real.sqrt 277) / 59248 < (602674 : ℝ) / 1000000 := by nlinarith
  exact ⟨hlow, hhigh, hlow.trans_le lower_bound_singleTuranDensity_completeMinusEdge_three_five⟩

end AsymptoticBound

end Papers.arxiv_2410_08921
