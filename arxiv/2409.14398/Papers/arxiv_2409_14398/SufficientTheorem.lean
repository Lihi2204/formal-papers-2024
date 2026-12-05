module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sahar Diskin, Anna Geisler, "Minimum degree
   k and k-connectedness usually arrive together", arXiv:2409.14398,
   https://arxiv.org/abs/2409.14398, DOI: https://doi.org/10.1016/j.disc.2025.114453. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_14398.SufficientMerge

/-!
# Proposition 3.1 and Theorem 1 (Diskin–Geisler, Section 3)

Main theorems of Section 3 (`main.tex`, lines 85–92, 127–135, and
228–250) for Sahar Diskin and Anna Geisler, *Minimum degree $k$ and $k$-connectedness usually
arrive together* (`arXiv:2409.14398`):

1. **Proposition 3.1 (`\label{prop: sufficient}`, `main.tex` l.127–129, 228–250)**:
   `proposition_sufficient`, establishing whp existence and uniqueness of a maximal
   $k$-vertex-connected component outside which every vertex has degree $< k$ in $G_p$ and is
   non-adjacent in $G$ to every other exterior vertex.
2. **Theorem 1 (`\label{th: sufficient}`, `main.tex` l.85–92, 130–135)**: `theorem_sufficient`,
   coupling `proposition_sufficient`, `tendsto_bondMeasure_exists_isolated`,
   `isVertexConnected_of_induce_subset`, `isVertexConnected_of_global_and_local_expansion`, and
   `edgeOrderMeasure_real_hittingTime_eq_ge_of_bondMeasure` to prove whp $\tau_k = \tau_{kc}$.
3. **Concrete non-vacuity witness**: `exists_nontrivial_sufficient_witness`.

## Main declarations

- `Papers.arxiv_2409_14398.proposition_sufficient`,
  `Papers.arxiv_2409_14398.theorem_sufficient`,
  `Papers.arxiv_2409_14398.exists_nontrivial_sufficient_witness`.

## Source correspondence

- `main.tex` (`arXiv:2409.14398`):
  - `\label{prop: sufficient}` (Proposition 3.1, `l.127–129`, `l.228–250`):
    `proposition_sufficient`.
  - `\label{th: sufficient}` (Theorem 1, `l.85–92`, `l.130–135`): `theorem_sufficient`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_14398

open SimpleGraph MeasureTheory ProbabilityTheory ProbabilityTheory.RandomGraphProcess Filter
open scoped Finset Topology ENNReal

/-! ### 1. Proposition 3.1 and Theorem 1 -/

section PropositionAndTheorem

/-- For a sequence of `d m`-regular graphs with `d m → ∞`, `d m ≤ |V m|^(1 - a)`, global
`c`-expansion `(P1)`, and local `(1 - ε) * d m`-expansion `(P2)` up to order
`C * d m * log |V m|` (with `0 ≤ ε < 1 / 2` and `C ≥ sufficientC c k`), and any sub-polynomial
`φ → ∞`, whp under `thresholdProb |V m| (d m) (φ m)` the percolated graph `G_p` has a unique
maximal `k`-vertex-connected component `C₀`, and all vertices outside `C₀` have degree at most
`k - 1` in `G_p` and are non-adjacent in `G`. -/
theorem proposition_sufficient {V : ℕ → Type*} [∀ m, Fintype (V m)]
    (G : ∀ m, SimpleGraph (V m)) [∀ m, (G m).LocallyFinite]
    {d : ℕ → ℕ} {a : ℝ} (ha : 0 < a) (hd_tendsto : Tendsto d atTop atTop)
    (hd_le : ∀ᶠ m in atTop, (d m : ℝ) ≤ (Fintype.card (V m) : ℝ) ^ (1 - a))
    (hreg : ∀ᶠ m in atTop, (G m).IsRegularOfDegree (d m))
    (k : ℕ) {ε c C : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1 / 2) (hc : 0 < c)
    (hC : sufficientC c k ≤ C)
    (hglob : ∀ᶠ m in atTop, ∀ U : Set (V m), 2 * U.ncard ≤ Fintype.card (V m) →
      c * (U.ncard : ℝ) ≤ (((G m).edgeBoundarySet U).ncard : ℝ))
    (hloc : ∀ᶠ m in atTop, ∀ U : Set (V m),
      (U.ncard : ℝ) ≤ C * (d m : ℝ) * Real.log (Fintype.card (V m)) →
        (1 - ε) * (d m : ℝ) * (U.ncard : ℝ) ≤ (((G m).edgeBoundarySet U).ncard : ℝ))
    {φ : ℕ → ℝ} (hφ_tendsto : Tendsto φ atTop atTop)
    (hφ_subpoly : ∀ δ > (0 : ℝ), ∀ᶠ m in atTop, φ m ≤ (Fintype.card (V m) : ℝ) ^ δ) :
    Tendsto (fun m ↦
      ((G m).bondMeasure (thresholdProb (Fintype.card (V m)) (d m) (φ m))).real
        {ω | ∃ C₀ : Set (V m),
          (((G m).bondOpenGraph ω).induce C₀).IsVertexConnected k ∧
          (∀ D : Set (V m), (((G m).bondOpenGraph ω).induce D).IsVertexConnected k → D ⊆ C₀) ∧
          (∀ v ∉ C₀, (((G m).bondOpenGraph ω).neighborSet v).ncard < k) ∧
          (∀ u ∉ C₀, ∀ v ∉ C₀, ¬ (G m).Adj u v)}) atTop (𝓝 1) := by
  classical
  obtain ⟨_, hn_tendsto⟩ := tendsto_card_of_hd ha hd_tendsto hd_le
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hn_tendsto.eventually_ge_atTop 1] with m hmn
    have hne : Nonempty (V m) := Fintype.card_pos_iff.mp hmn
    simp only [Nat.cast_zero]
    have huniv : {ω : (G m).edgeSet → Bool | ∃ C₀ : Set (V m),
        (((G m).bondOpenGraph ω).induce C₀).IsVertexConnected 0 ∧
        (∀ D : Set (V m), (((G m).bondOpenGraph ω).induce D).IsVertexConnected 0 → D ⊆ C₀) ∧
        (∀ v ∉ C₀, (((G m).bondOpenGraph ω).neighborSet v).ncard < 0) ∧
        (∀ u ∉ C₀, ∀ v ∉ C₀, ¬ (G m).Adj u v)} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact ⟨Set.univ, isVertexConnected_zero.mpr ⟨⟨hne.some, Set.mem_univ _⟩⟩,
        fun _ _ ↦ Set.subset_univ _, fun _ hv ↦ absurd (Set.mem_univ _) hv,
        fun _ hu _ _ ↦ absurd (Set.mem_univ _) hu⟩
    rw [huniv, measureReal_def, measure_univ, ENNReal.toReal_one]
  · have hC_pos : 0 < C := (sufficientC_pos hc k).trans_le hC
    let p : ℕ → unitInterval := fun m ↦ thresholdProb (Fintype.card (V m)) (d m) (φ m)
    let p₂ : ℕ → unitInterval := fun m ↦ Set.projIcc 0 1 zero_le_one (1 / (d m : ℝ))
    let φ₁ : ℕ → ℝ := fun m ↦ φ m / (1 - 1 / (d m : ℝ)) ^ (d m)
    let p₁ : ℕ → unitInterval := fun m ↦ thresholdProb (Fintype.card (V m)) (d m) (φ₁ m)
    have hspr_ev : ∀ᶠ m in atTop,
        (p₂ m : ℝ) = 1 / (d m : ℝ) ∧ φ m ≤ φ₁ m ∧ φ₁ m ≤ Real.exp 2 * φ m ∧
          p₁ m ≤ p m ∧ (p₁ m : ℝ) < 1 ∧ ProbabilityTheory.sprinklingProb (p₁ m) (p m) = p₂ m := by
      filter_upwards [hn_tendsto.eventually_ge_atTop 1, hd_tendsto.eventually_ge_atTop 2,
        hφ_tendsto.eventually_ge_atTop 1, hφ_subpoly (1 / 2) (by norm_num),
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
          (tendsto_natCast_atTop_atTop.comp hn_tendsto)).eventually_ge_atTop (Real.exp 2)] with
          m hmn hmd hmφ hmφh hmexp
      have hn0 : (0 : ℝ) < Fintype.card (V m) := Nat.cast_pos.mpr hmn
      have hprod : Real.exp 2 * φ m ≤ Fintype.card (V m) := by
        calc Real.exp 2 * φ m
            ≤ (Fintype.card (V m) : ℝ) ^ ((1 : ℝ) / 2) *
                (Fintype.card (V m) : ℝ) ^ ((1 : ℝ) / 2) :=
              mul_le_mul hmexp hmφh (by linarith) (by positivity)
          _ = Fintype.card (V m) := by rw [← Real.rpow_add hn0]; norm_num
      exact sprinkling_thresholdProb_params hmn hmd hmφ hprod
    have hφ₁_tendsto : Tendsto φ₁ atTop atTop :=
      tendsto_atTop_mono' atTop (hspr_ev.mono fun _ h ↦ h.2.1) hφ_tendsto
    have hφ₁_subpoly : ∀ δ > (0 : ℝ), ∀ᶠ m in atTop, φ₁ m ≤ (Fintype.card (V m) : ℝ) ^ δ := by
      intro δ hδ
      filter_upwards [hspr_ev, hφ_subpoly (δ / 2) (by positivity),
        hφ_tendsto.eventually_ge_atTop 0, hn_tendsto.eventually_ge_atTop 1,
        ((tendsto_rpow_atTop (by positivity : 0 < δ / 2)).comp
          (tendsto_natCast_atTop_atTop.comp hn_tendsto)).eventually_ge_atTop (Real.exp 2)] with
          m hspr hmφd hmφ0 hmn hmexp
      have hn0 : (0 : ℝ) < Fintype.card (V m) := Nat.cast_pos.mpr hmn
      calc φ₁ m ≤ Real.exp 2 * φ m := hspr.2.2.1
        _ ≤ (Fintype.card (V m) : ℝ) ^ (δ / 2) * (Fintype.card (V m) : ℝ) ^ (δ / 2) :=
            mul_le_mul hmexp hmφd hmφ0 (by positivity)
        _ = (Fintype.card (V m) : ℝ) ^ δ := by rw [← Real.rpow_add hn0]; ring_nf
    let Good₁ : ∀ m, Set ((G m).edgeSet → Bool) := fun m ↦
      {ω₁ | ∀ u v : V m, (G m).Adj u v →
        ¬ ((((G m).bondOpenGraph ω₁).neighborSet u).ncard < k + 1 ∧
          (((G m).bondOpenGraph ω₁).neighborSet v).ncard < k + 1)} ∩
      {ω₁ | ∀ K : Finset (V m), #K < k →
        ∀ comp : (((G m).bondOpenGraph ω₁).induce
          ({v : V m | k ≤ (((G m).bondOpenGraph ω₁).neighborSet v).ncard} \
            (K : Set (V m)))).ConnectedComponent,
          C * (d m : ℝ) * Real.log (Fintype.card (V m)) < (comp.supp.ncard : ℝ)}
    have hGood₁ : Tendsto (fun m ↦ ((G m).bondMeasure (p₁ m)).real (Good₁ m)) atTop (𝓝 1) :=
      tendsto_bondMeasure_inter_one G p₁ _ _
        (tendsto_bondMeasure_no_adj_lt_degree G ha hd_tendsto hd_le hreg hφ₁_tendsto
          hφ₁_subpoly (k + 1))
        (tendsto_bondMeasure_highDeg_components_large G ha hd_tendsto hd_le hreg hφ₁_tendsto
          hφ₁_subpoly hε0 hε hC_pos hloc k)
    have hfail_tendsto : Tendsto (fun m ↦
        (1 - ((G m).bondMeasure (p₁ m)).real (Good₁ m)) +
          2 * ((k : ℝ) + 1) / (Fintype.card (V m) : ℝ)) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hGood₁).add
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn_tendsto))
    refine tendsto_bondMeasure_compl_eq_one G p _ hfail_tendsto ?_
    filter_upwards [hspr_ev, hreg, hglob, hn_tendsto.eventually_ge_atTop (max 2 (k + 1)),
      hd_tendsto.eventually_ge_atTop (max 2 (6 * k)),
      ((Filter.Tendsto.const_mul_atTop (mul_pos hc hC_pos)
        (Real.tendsto_log_atTop.comp
          (tendsto_natCast_atTop_atTop.comp hn_tendsto)))).eventually_ge_atTop
            (2 * (k : ℝ))] with m hspr hregm hglobm hnm hdm hlogm
    have _ : Fintype (G m).edgeSet := Fintype.ofFinite _
    let Target : Set ((G m).edgeSet → Bool) :=
      {ω | ∃ C₀ : Set (V m),
        (((G m).bondOpenGraph ω).induce C₀).IsVertexConnected k ∧
        (∀ D : Set (V m), (((G m).bondOpenGraph ω).induce D).IsVertexConnected k → D ⊆ C₀) ∧
        (∀ v ∉ C₀, (((G m).bondOpenGraph ω).neighborSet v).ncard < k) ∧
        (∀ u ∉ C₀, ∀ v ∉ C₀, ¬ (G m).Adj u v)}
    let comb : ((G m).edgeSet → Bool) × ((G m).edgeSet → Bool) → ((G m).edgeSet → Bool) :=
      fun z e ↦ z.1 e || z.2 e
    have hmap : (((G m).bondMeasure (p₁ m)).prod ((G m).bondMeasure (p₂ m))).map comb =
        (G m).bondMeasure (p m) := by
      rw [bondMeasure_def, bondMeasure_def, bondMeasure_def,
        bernoulliHomMeasure_def, bernoulliHomMeasure_def, bernoulliHomMeasure_def]
      exact map_snd_sprinklingMap_bernoulliProdMeasure fun _ ↦
        hspr.2.2.2.2.2 ▸ add_one_sub_mul_sprinklingProb hspr.2.2.2.1 hspr.2.2.2.2.1
    rw [← hmap, map_measureReal_apply (measurable_of_countable comb)
      (Set.to_countable _).measurableSet]
    let BadPair : Set (((G m).edgeSet → Bool) × ((G m).edgeSet → Bool)) := comb ⁻¹' Targetᶜ
    have hsplit : BadPair ⊆ ({z | z.1 ∉ Good₁ m}) ∪ ({z | z.1 ∈ Good₁ m} ∩ BadPair) :=
      fun z hz ↦ by by_cases h : z.1 ∈ Good₁ m; exacts [Or.inr ⟨h, hz⟩, Or.inl h]
    have hfst : (((G m).bondMeasure (p₁ m)).prod ((G m).bondMeasure (p₂ m))).real
        {z | z.1 ∉ Good₁ m} = 1 - ((G m).bondMeasure (p₁ m)).real (Good₁ m) := by
      have hpre :
          {z : ((G m).edgeSet → Bool) × ((G m).edgeSet → Bool) | z.1 ∉ Good₁ m} =
          (Good₁ m)ᶜ ×ˢ Set.univ := by ext ⟨_, _⟩; simp
      rw [hpre, measureReal_def, Measure.prod_prod, measure_univ, mul_one, ← measureReal_def,
        probReal_compl_eq_one_sub (Set.to_countable _).measurableSet]
    have hslice : ∀ ω₁ ∈ Good₁ m, ((G m).bondMeasure (p₂ m)).real {ω₂ | (ω₁, ω₂) ∈ BadPair} ≤
        2 * ((k : ℝ) + 1) / (Fintype.card (V m) : ℝ) := fun ω₁ hω₁ ↦ by
      have hsub_slice : {ω₂ | (ω₁, ω₂) ∈ BadPair} ⊆
          {ω₂ | ¬ ∃ K : Finset (V m), #K < k ∧
            ∃ A B : Finset (V m), A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ #A ≤ #B ∧
              (A : Set (V m)) ∪ (B : Set (V m)) =
                {v : V m | k ≤ (((G m).bondOpenGraph ω₁).neighborSet v).ncard} \ (K : Set (V m)) ∧
              (∀ a ∈ A, ∀ b ∈ B, ¬ ((G m).bondOpenGraph ω₁).Adj a b) ∧
              ¬ ∃ a b : V m, a ∉ K ∧ b ∉ K ∧ ((G m).bondOpenGraph ω₂).Adj a b ∧
                (a ∈ A ∨ k ≤ (((G m).bondOpenGraph ω₂).neighborSet a ∩ (A : Set (V m))).ncard) ∧
                (b ∈ B ∨ k ≤ (((G m).bondOpenGraph ω₂).neighborSet b ∩ (B : Set (V m))).ncard)}ᶜ :=
        fun ω₂ hbad hok ↦ by
        apply hbad
        let ω_or := comb (ω₁, ω₂)
        have h12 : (G m).bondOpenGraph ω₁ ≤ (G m).bondOpenGraph ω_or :=
          fun _ _ ⟨h, he⟩ ↦ ⟨h, by simp [ω_or, comb, he]⟩
        have h2_le : (G m).bondOpenGraph ω₂ ≤ (G m).bondOpenGraph ω_or :=
          fun _ _ ⟨h, he⟩ ↦ ⟨h, by simp [ω_or, comb, he]⟩
        let C₀ : Set (V m) := {v : V m | k ≤ (((G m).bondOpenGraph ω_or).neighborSet v).ncard}
        refine ⟨C₀, isVertexConnected_highDeg_of_bridges (G m) hk hregm (by omega)
          (by omega) h12 ((G m).bondOpenGraph_le ω_or) hω₁.1
          (fun K hK A B hA hB hAB hle hU hno ↦ ?_),
          fun _ hD ↦ isVertexConnected_subset_highDeg hD,
          fun v hv ↦ Nat.lt_of_not_ge hv, fun u hu v hv huv ↦ ?_⟩
        · by_contra hnob; apply hok
          refine ⟨K, hK, A, B, hA, hB, hAB, hle, hU, hno,
            fun ⟨a, b, haK, hbK, hab, haok, hbok⟩ ↦
            hnob ⟨a, b, haK, hbK, h2_le hab,
              haok.elim Or.inl (fun h ↦ Or.inr (h.trans (Set.ncard_le_ncard
                (Set.inter_subset_inter_left _ fun _ hw ↦ h2_le hw) (Set.toFinite _)))),
              hbok.elim Or.inl (fun h ↦ Or.inr (h.trans (Set.ncard_le_ncard
                (Set.inter_subset_inter_left _ fun _ hw ↦ h2_le hw) (Set.toFinite _))))⟩⟩
        · have hu₁ : (((G m).bondOpenGraph ω₁).neighborSet u).ncard < k + 1 :=
            Nat.lt_succ_of_lt ((Set.ncard_le_ncard (fun _ hw ↦ h12 hw) (Set.toFinite _)).trans_lt
              (Nat.lt_of_not_ge hu))
          have hv₁ : (((G m).bondOpenGraph ω₁).neighborSet v).ncard < k + 1 :=
            Nat.lt_succ_of_lt ((Set.ncard_le_ncard (fun _ hw ↦ h12 hw) (Set.toFinite _)).trans_lt
              (Nat.lt_of_not_ge hv))
          exact hω₁.1 u v huv ⟨hu₁, hv₁⟩
      exact (measureReal_mono hsub_slice (measure_ne_top _ _)).trans
        (bondMeasure_real_sprinkling_merge_bad_le (G m) hk hregm (le_trans (le_max_left _ _) hnm)
          (le_trans (le_max_left _ _) hdm) (le_trans (le_max_right _ _) hdm) hc hC
          (by simpa only [Function.comp_apply] using hlogm) hglobm hspr.1 ω₁
          hω₁.1 hω₁.2)
    have hbound :=
      (measureReal_mono (μ := ((G m).bondMeasure (p₁ m)).prod ((G m).bondMeasure (p₂ m)))
        hsplit (measure_ne_top _ _)).trans (measureReal_union_le _ _)
    refine hbound.trans ?_
    rw [hfst]
    exact add_le_add le_rfl (prod_measureReal_inter_le_of_slice (by positivity) hslice)

/-- There exists $\varepsilon_0 > 0$ such that for all $\varepsilon \in (0, \varepsilon_0)$, all
constants $k \in \mathbb{N}$, and all $c > 0$, there exists $C = C(c, k) > 0$ such that for any
sequence of $d_m$-regular graphs $G_m$ on finite vertex types $V_m$ with $d_m \to \infty$ and
$d_m \le |V_m|^{1 - a}$ ($a > 0$) satisfying global $c$-edge-expansion `(P1)` and local
$(1 - \varepsilon) d_m$-edge-expansion `(P2)` up to order $C d_m \log |V_m|$, the hitting time
$\tau_k$ of minimum degree at least $k$ and the hitting time $\tau_{kc}$ of
$k$-vertex-connectivity coincide with high probability in the random graph process on $G_m$. -/
theorem theorem_sufficient.{u} :
    ∃ ε₀ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    ∀ (k : ℕ) (c : ℝ), 0 < c →
    ∃ C > (0 : ℝ),
    ∀ {V : ℕ → Type u} [∀ m, Fintype (V m)]
      (G : ∀ m, SimpleGraph (V m)) [∀ m, Fintype (G m).edgeSet] [∀ m, (G m).LocallyFinite]
      {d : ℕ → ℕ} {a : ℝ}, 0 < a →
      Tendsto d atTop atTop →
      (∀ᶠ m in atTop, (d m : ℝ) ≤ (Fintype.card (V m) : ℝ) ^ (1 - a)) →
      (∀ᶠ m in atTop, (G m).IsRegularOfDegree (d m)) →
      (∀ᶠ m in atTop, ∀ U : Set (V m), 2 * U.ncard ≤ Fintype.card (V m) →
        c * (U.ncard : ℝ) ≤ (((G m).edgeBoundarySet U).ncard : ℝ)) →
      (∀ᶠ m in atTop, ∀ U : Set (V m),
        (U.ncard : ℝ) ≤ C * (d m : ℝ) * Real.log (Fintype.card (V m)) →
          (1 - ε) * (d m : ℝ) * (U.ncard : ℝ) ≤ (((G m).edgeBoundarySet U).ncard : ℝ)) →
      Tendsto (fun m ↦
        (edgeOrderMeasure (G m)).real
          {π | hittingTime (G m)
              {H : SimpleGraph (V m) | ∀ [DecidableRel H.Adj], k ≤ H.minDegree} π =
            hittingTime (G m)
              {H : SimpleGraph (V m) | H.IsVertexConnected k} π})
        atTop (𝓝 1) := by
  refine ⟨1 / 2, by norm_num, fun ε hε0 hε k c hc ↦
    ⟨sufficientC c k, sufficientC_pos hc k, ?_⟩⟩
  intro V _ G _ _ d a ha hd_tendsto hd_le hreg hglob hloc
  classical
  obtain ⟨_, hn_tendsto⟩ := tendsto_card_of_hd ha hd_tendsto hd_le
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hn_tendsto.eventually_ge_atTop 1] with m hmn
    have hne : Nonempty (V m) := Fintype.card_pos_iff.mp hmn
    simp only [Nat.cast_zero]
    have huniv : {π : EdgeOrder (G m) |
        hittingTime (G m) {H : SimpleGraph (V m) | ∀ [DecidableRel H.Adj], 0 ≤ H.minDegree} π =
        hittingTime (G m) {H : SimpleGraph (V m) | H.IsVertexConnected 0} π} = Set.univ := by
      ext π; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have h1 :
          hittingTime (G m) {H : SimpleGraph (V m) | ∀ [DecidableRel H.Adj], 0 ≤ H.minDegree} π =
          0 :=
        Nat.eq_zero_of_le_zero (hittingTime_le_of_mem (i := 0) (Nat.zero_le _))
      have h2 : hittingTime (G m) {H : SimpleGraph (V m) | H.IsVertexConnected 0} π = 0 :=
        Nat.eq_zero_of_le_zero
          (hittingTime_le_of_mem (i := 0) (isVertexConnected_zero.mpr hne))
      rw [h1, h2]
    rw [huniv, measureReal_def, measure_univ, ENNReal.toReal_one]
  · let φ : ℕ → ℝ := fun m ↦ Real.log (Fintype.card (V m) : ℝ)
    have hφ_tendsto : Tendsto φ atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hn_tendsto)
    have hφ_subpoly : ∀ δ > (0 : ℝ), ∀ᶠ m in atTop, φ m ≤ (Fintype.card (V m) : ℝ) ^ δ :=
      fun δ hδ ↦
      (eventually_mul_log_pow_le_rpow hn_tendsto zero_lt_one 1 hδ).mono fun m hm ↦ by
        simpa [φ] using hm
    have hprop := proposition_sufficient G ha hd_tendsto hd_le hreg k hε0.le hε hc le_rfl hglob
      hloc hφ_tendsto hφ_subpoly
    have hiso := tendsto_bondMeasure_exists_isolated G ha hd_tendsto hd_le hreg hφ_tendsto
      hφ_subpoly
    have hboth := tendsto_bondMeasure_inter_one G _ _ _ hprop hiso
    have hconnG := isVertexConnected_of_global_and_local_expansion G hd_tendsto hn_tendsto hreg k
      hε hc (sufficientC_pos hc k) hglob hloc
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hboth tendsto_const_nhds ?_
      (Eventually.of_forall fun _ ↦ measureReal_le_one)
    filter_upwards [hconnG] with m hm_conn
    let P : Set (SimpleGraph (V m)) := {H | ∀ [DecidableRel H.Adj], k ≤ H.minDegree}
    let Q : Set (SimpleGraph (V m)) := {H | H.IsVertexConnected k}
    have hP_up : IsUpperSet P := fun H₁ H₂ hle hH₁ _ ↦ by
      rcases isEmpty_or_nonempty (V m) with hE | hNE
      · have : H₁.minDegree = H₂.minDegree := by simp [SimpleGraph.minDegree]
        exact this ▸ hH₁
      · obtain ⟨v, hv⟩ := H₂.exists_minimal_degree_vertex
        rw [hv]
        have h1 : k ≤ H₁.degree v := hH₁.trans (H₁.minDegree_le_degree v)
        exact h1.trans (Finset.card_le_card fun w hw ↦
          (H₂.mem_neighborFinset v w).mpr (hle ((H₁.mem_neighborFinset v w).mp hw)))
    have hQP : Q ⊆ P := fun H hH _ ↦ by
      have h2 : (2 : ℕ∞) ≤ ENat.card (V m) :=
        le_trans (by exact_mod_cast (by omega : 2 ≤ k + 1)) hH.add_one_le_card
      have _ : Nontrivial (V m) :=
        (ENat.one_lt_card_iff_nontrivial (V m)).mp (lt_of_lt_of_le (by norm_num) h2)
      exact_mod_cast hH.isEdgeConnected.le_minDegree
    have hcouple := edgeOrderMeasure_real_hittingTime_eq_ge_of_bondMeasure (G m)
      (thresholdProb (Fintype.card (V m)) (d m) (φ m)) hP_up hQP hm_conn
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans hcouple
    rintro ω ⟨⟨C₀, hC₀_conn, _, _, hC₀_dist⟩, v_iso, hv_iso⟩
    refine ⟨fun hP ↦ ?_, fun H hleH hHG hHP ↦ ?_⟩
    · have hmin : k ≤ ((G m).bondOpenGraph ω).degree v_iso :=
        hP.trans (((G m).bondOpenGraph ω).minDegree_le_degree v_iso)
      rw [← SimpleGraph.card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard, hv_iso] at hmin
      omega
    · refine isVertexConnected_of_induce_subset (C₀ := C₀) (hC₀_conn.mono fun x y hxy ↦ hleH hxy)
        fun v hv ↦ ?_
      have hsub : H.neighborSet v ⊆ C₀ := fun w hw ↦ by
        by_contra hwC; exact hC₀_dist v hv w hwC (hHG hw)
      rw [Set.inter_eq_left.mpr hsub, ← (Set.toFinite _).cast_ncard_eq]
      have hdeg : k ≤ H.degree v := hHP.trans (H.minDegree_le_degree v)
      rw [← SimpleGraph.card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard] at hdeg
      exact_mod_cast hdeg

end PropositionAndTheorem

/-! ### 2. Concrete Non-Vacuity Witness -/

section Witnesses

/-- Concrete `[Nontrivial]` non-vacuity witness exercising the deterministic gluing step
`isVertexConnected_of_induce_subset` and `isVertexConnected_subset_highDeg` on `K₄` for `k = 2`. -/
theorem exists_nontrivial_sufficient_witness :
    ((⊤ : SimpleGraph (Fin 4)).induce ({0, 1, 2} : Set (Fin 4))).IsVertexConnected 2 ∧
    (⊤ : SimpleGraph (Fin 4)).IsVertexConnected 2 := by
  have hK3 : ((⊤ : SimpleGraph (Fin 4)).induce ({0, 1, 2} : Set (Fin 4))).IsVertexConnected 2 := by
    rw [isVertexConnected_iff]
    refine ⟨?_, fun s _ ↦ ?_⟩
    · rw [ENat.card_coe_set_eq]
      have h3 : ({0, 1, 2} : Set (Fin 4)) = (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
        ext x; simp
      rw [h3, Set.encard_coe_eq_coe_finsetCard]; decide
    · intro x y
      by_cases hxy : x = y
      · exact hxy ▸ Reachable.refl x
      · exact (show (((⊤ : SimpleGraph (Fin 4)).induce _).induce sᶜ).Adj x y from
          fun h ↦ hxy (Subtype.ext (Subtype.ext h))).reachable
  refine ⟨hK3, isVertexConnected_of_induce_subset hK3 fun v hv ↦ ?_⟩
  have hv3 : v = 3 := by fin_cases v <;> simp at hv ⊢
  subst hv3
  have hsub :
      (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) ⊆
        (⊤ : SimpleGraph (Fin 4)).neighborSet 3 ∩ {0, 1, 2} := by
    intro w hw
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl <;> simp
  exact le_trans (by rw [Set.encard_coe_eq_coe_finsetCard]; decide) (Set.encard_le_encard hsub)

end Witnesses

end Papers.arxiv_2409_14398
