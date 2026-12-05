module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Jajcay, Jorik Jooken, István
   Porupsánszki, "On Vertex-Girth-Regular Graphs: (Non-)Existence, Bounds and Enumeration",
   arXiv:2408.14557 (v1), https://arxiv.org/abs/2408.14557, DOI: https://doi.org/10.37236/13333.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_14557.CombBounds

/-!
# Average-Signature Combinatorial Lower Bound for Even-Girth VGR Graphs (Theorem 8)

Formalization of Theorem 8 from Section 4 (lines 550–564) of `arXiv:2408.14557v1`: for any
`vgr(n, k, 2 * h, lam)`-graph,
`n ≥ M(k, 2h) + max (apkpExcessTerm k h lam ⌊2λ/k⌋) (apkpExcessTerm k h lam ⌈2λ/k⌉)`.

The proof avoids the paper's unrigorous continuous-derivative sketch (which drops the inner ceiling
in `apkpInnerBound`) and establishes the exact discrete inequality directly via the antipodal
quadratic inequality `2 q k (k - 1)^(h - 1) - 2 λ ≤ ((k - 1)^(h - 1) + m) q (q + 1)` over all
integers `q : ℤ`. All results are proved under standard Lean axioms.

## Main declarations

- **Positivity & Theorem 8**:
  `Papers.arxiv_2408_14557.thm8_apkpDenom_pos_of_lt`,
  `Papers.arxiv_2408_14557.thm8_even_lower_bound`,
  `Papers.arxiv_2408_14557.thm8_even_closed_lower_bound`,
  `Papers.arxiv_2408_14557.thm8_even_vgrMinOrder`.
- **Concrete intended-domain evaluations**:
  `Papers.arxiv_2408_14557.thm5_eval_k33`,
  `Papers.arxiv_2408_14557.thm6_eval_k4`,
  `Papers.arxiv_2408_14557.thm7_eval_k33`,
  `Papers.arxiv_2408_14557.thm8_eval_k33`,
  `Papers.arxiv_2408_14557.thm8_eval_cube_params`,
  `Papers.arxiv_2408_14557.thm5_eval_cycle6`.

## Source correspondence & errata

Corresponds to `main.tex` (`arXiv:2408.14557v1`), Section 4,
lines 550–564. Source discrepancies: the paper's proof sketch drops the inner ceiling
`⌈Λ^2 / (2 (k - 1)^(h - 1)) - Λ / 2⌉` when differentiating with respect to `x`; the theorem
statement itself holds unconditionally for all `vgr(n, k, 2 * h, lam)`-graphs (and in closed
`k - 2` form for `3 ≤ k`) and is proved directly here via the discrete antipodal quadratic bound.
-/

public section

open scoped Finset

namespace Papers.arxiv_2408_14557

open SimpleGraph

/-! ### 1. Antipodal Quadratic Inequality on `W = V \ B_{h-1}(u)` -/

section AntipodalQuadratic

private lemma sphere_prev_nbrs_even_aux {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k h : ℕ} (hh : 2 ≤ h)
    (hreg : G.IsRegularOfDegree k) (hg : G.egirth = ((2 * h : ℕ) : ℕ∞)) (u : V) :
    let S := fun m : ℕ ↦ Finset.univ.filter fun x : V ↦ G.edist u x = m
    ∀ a ∈ S (h - 1), (G.neighborFinset a ∩ S h).card = k - 1 := by
  intro S a ha
  obtain ⟨_, _, _, hpar⟩ := sphere_structure (t := h - 1) (by omega) (by omega) hreg hg u
  have hno_adj : ∀ x ∈ S (h - 1), ∀ z ∈ S (h - 1), ¬ G.Adj x z := fun x hx z hz hadj ↦ by
    obtain ⟨px, hpx, hpxl⟩ := exists_path_of_edist_eq (Finset.mem_filter.mp hx).2
    obtain ⟨pz, hpz, hpzl⟩ := exists_path_of_edist_eq (Finset.mem_filter.mp hz).2
    have hc := cycle_of_disjoint_adj_paths hpx hpz (hpxl.trans hpzl.symm) hadj hg
      (by rw [hpxl]; omega) (by omega)
    have hlt : (px.append (Walk.cons hadj pz.reverse)).length < 2 * h := by
      simp [Walk.length_append, Walk.length_cons, Walk.length_reverse, hpxl, hpzl]; omega
    exact not_lt_of_ge (Nat.cast_le.mp (hg ▸ hc.egirth_le_length)) hlt
  obtain ⟨p, hp, hadj, hun⟩ := hpar a ha
  have heq : G.neighborFinset a ∩ S h = (G.neighborFinset a).erase p := by
    ext w; simp only [Finset.mem_inter, Finset.mem_erase, mem_neighborFinset]
    refine ⟨fun ⟨hw, hwS⟩ ↦ ⟨fun hwp ↦ ?_, hw⟩, fun ⟨hne, hw⟩ ↦ ⟨hw, ?_⟩⟩
    · have h1 := (Finset.mem_filter.mp hp).2; have h2 := (Finset.mem_filter.mp hwS).2
      rw [← hwp, h2] at h1; exact absurd (Nat.cast_injective h1) (by omega)
    · have htri := G.edist_triangle (u := u) (v := a) (w := w)
      rw [(Finset.mem_filter.mp ha).2, edist_eq_one_iff_adj.mpr hw] at htri
      have h_eq : ((h - 1 : ℕ) : ℕ∞) + 1 = (h : ℕ∞) := by
        exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ h)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_antisymm (htri.trans_eq h_eq) ?_⟩
      by_contra! hlt
      have hle' : G.edist u w ≤ ((h - 1 : ℕ) : ℕ∞) := by
        cases h1 : G.edist u w with
        | top => rw [h1] at hlt; exact absurd hlt (not_lt_of_ge le_top)
        | coe d => rw [h1] at hlt; exact Nat.cast_le.mpr (by have := Nat.cast_lt.mp hlt; omega)
      rcases lt_or_eq_of_le hle' with hlt' | heq'
      · exact hne (hun w hw hlt')
      · exact hno_adj a ha w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq'⟩) hw
  rw [heq, Finset.card_erase_of_mem ((mem_neighborFinset G a p).mpr hadj),
    card_neighborFinset_eq_degree, hreg a]

private lemma antipodal_quadratic_ineq {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n k h lam : ℕ} (hG : IsVGRWith G n k (2 * h) lam) (q : ℤ) :
    2 * q * ((k : ℤ) * ((k - 1 : ℤ) ^ (h - 1))) - 2 * (lam : ℤ) ≤
      (((k - 1 : ℤ) ^ (h - 1)) + ((n : ℤ) - (mooreBound k (2 * h) : ℤ))) * q * (q + 1) := by
  classical
  have hk2 : 2 ≤ k := hG.two_le_degree
  have hh2 : 2 ≤ h := by have := hG.three_le_girth; omega
  obtain ⟨u⟩ := hG.nonempty
  let S := fun m : ℕ ↦ Finset.univ.filter fun x : V ↦ G.edist u x = m
  let Bh1 := (Finset.range h).biUnion S
  let W := Finset.univ \ Bh1
  obtain ⟨hS0, hS_card, _, _⟩ :=
    sphere_structure (t := h - 1) (by omega) (by omega) hG.isRegularOfDegree hG.egirth_eq u
  have hBh1_card : #Bh1 + (k - 1) ^ (h - 1) = mooreBound k (2 * h) := by
    have hdisj : (Finset.range h : Set ℕ).PairwiseDisjoint S := fun i _ j _ hij ↦ by
      rw [Function.onFun, Finset.disjoint_left]; intro x hi hj
      exact hij (Nat.cast_injective
        ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2))
    have hBh1_eq : #Bh1 = mooreBoundOdd k (h - 1) := by
      rw [Finset.card_biUnion hdisj, show h = (h - 1) + 1 by omega, Finset.sum_range_succ',
        hS0, add_comm, mooreBoundOdd_def, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
      simpa [S] using hS_card (i + 1) (Nat.succ_pos i) (by have := Finset.mem_range.mp hi; omega)
    rw [hBh1_eq, mooreBound_of_even k ⟨h, by ring⟩, Nat.mul_div_right _ (by decide : 0 < 2),
      mooreBoundEven_eq_mooreBoundOdd_add_pow (by omega) (by omega)]
  have hW_card : (#W : ℤ) =
      ((k - 1 : ℤ) ^ (h - 1)) + ((n : ℤ) - (mooreBound k (2 * h) : ℤ)) := by
    have hcard_nat : #W + #Bh1 = n := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ Bh1), Finset.card_univ, hG.card_eq]
      have : #Bh1 ≤ n := by have := hG.mooreBound_le_order; omega
      exact Nat.sub_add_cancel this
    have hk_sub : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := Nat.cast_sub (by omega)
    have h1 : (#W : ℤ) + (#Bh1 : ℤ) = (n : ℤ) := by exact_mod_cast hcard_nat
    have h2 : (#Bh1 : ℤ) + (((k - 1 : ℕ) ^ (h - 1) : ℕ) : ℤ) = (mooreBound k (2 * h) : ℤ) := by
      exact_mod_cast hBh1_card
    rw [Nat.cast_pow, hk_sub] at h2; linarith
  have hSh_sub : S h ⊆ W := fun w hw ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun hwB ↦ by
    obtain ⟨m, hm, hwm⟩ := Finset.mem_biUnion.mp hwB
    have := Nat.cast_injective
      ((Finset.mem_filter.mp hw).2.symm.trans (Finset.mem_filter.mp hwm).2)
    have := Finset.mem_range.mp hm; omega⟩
  have hzero_out : ∀ w ∈ W, w ∉ S h → (G.neighborFinset w ∩ S (h - 1)).card = 0 :=
      fun w hw hnot ↦ by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro a ha; rw [Finset.mem_inter, mem_neighborFinset] at ha
    have htri := G.edist_triangle (u := u) (v := a) (w := w)
    rw [(Finset.mem_filter.mp ha.2).2, edist_eq_one_iff_adj.mpr ha.1.symm] at htri
    have hle : G.edist u w ≤ (h : ℕ) :=
      htri.trans_eq (by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ h))
    have hge : (h : ℕ) ≤ G.edist u w := by
      by_contra! hlt
      cases hd : G.edist u w with
      | top => rw [hd] at hlt; exact absurd hlt (not_lt_of_ge le_top)
      | coe d =>
        rw [hd] at hlt
        exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_biUnion.mpr ⟨d,
          Finset.mem_range.mpr (Nat.cast_lt.mp hlt),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩⟩)
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_antisymm hle hge⟩)
  let x : V → ℤ := fun w ↦ ((G.neighborFinset w ∩ S (h - 1)).card : ℤ)
  have hsum_x : ∑ w ∈ W, x w = (k : ℤ) * ((k - 1 : ℤ) ^ (h - 1)) := by
    have heq_sub : ∑ w ∈ W, x w = ∑ w ∈ S h, x w :=
      (Finset.sum_subset hSh_sub fun w hw hnot ↦ by
        simp [x, hzero_out w hw hnot]).symm
    rw [heq_sub]
    have hdc : ∑ w ∈ S h, (G.neighborFinset w ∩ S (h - 1)).card =
        ∑ a ∈ S (h - 1), (G.neighborFinset a ∩ S h).card := by
      have hL : ∀ s t : Finset V, ∑ v ∈ s, (G.neighborFinset v ∩ t).card =
          ∑ v ∈ s, ∑ y ∈ t, (if G.Adj v y then 1 else 0) := fun s t ↦
        Finset.sum_congr rfl fun _ _ ↦ by
          rw [← Finset.sum_filter, Finset.card_eq_sum_ones]
          exact Finset.sum_congr (by ext y; simp [Finset.mem_inter, mem_neighborFinset, and_comm])
            fun _ _ ↦ rfl
      rw [hL, hL, Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [adj_comm]
    have hnat : ∑ w ∈ S h, (G.neighborFinset w ∩ S (h - 1)).card = k * (k - 1) ^ (h - 1) := by
      rw [hdc, Finset.sum_congr rfl (sphere_prev_nbrs_even_aux hh2 hG.isRegularOfDegree
        hG.egirth_eq u), Finset.sum_const, smul_eq_mul, hS_card (h - 1) (by omega) le_rfl]
      conv_rhs => rw [show h - 1 = (h - 1 - 1) + 1 by omega, pow_succ']
      ring
    have hk_sub : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := Nat.cast_sub (by omega)
    have h1 : (∑ w ∈ S h, x w) = ((k * (k - 1) ^ (h - 1) : ℕ) : ℤ) := by
      dsimp only [x]; rw [← Nat.cast_sum, hnat]
    rwa [Nat.cast_mul, Nat.cast_pow, hk_sub] at h1
  have hsum_x2 : ∑ w ∈ W, x w * (x w - 1) = 2 * (lam : ℤ) := by
    have heq_sub : ∑ w ∈ W, x w * (x w - 1) = ∑ w ∈ S h, x w * (x w - 1) :=
      (Finset.sum_subset hSh_sub fun w hw hnot ↦ by
        simp [x, hzero_out w hw hnot]).symm
    rw [heq_sub]
    have h2lam := even_cycles_eq_sum_antipodal hh2 hG.egirth_eq u
    rw [hG.vertexCycleCount_eq u] at h2lam
    have hcast : ((∑ w ∈ S h, (G.neighborFinset w ∩ S (h - 1)).card *
        ((G.neighborFinset w ∩ S (h - 1)).card - 1) : ℕ) : ℤ) =
        ∑ w ∈ S h, x w * (x w - 1) := by
      rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_
      dsimp only [x]; set y := (G.neighborFinset w ∩ S (h - 1)).card; cases y <;> simp
    rw [← hcast]; exact_mod_cast h2lam.symm
  have hpt : ∀ w ∈ W, 2 * q * x w - x w * (x w - 1) ≤ q * (q + 1) := fun w _ ↦ by
    have h0 : 0 ≤ (x w - q) * (x w - q - 1) := by
      rcases le_or_gt (x w) q with hle | hgt
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      · exact mul_nonneg (by omega) (by omega)
    linarith
  have hsum_le := Finset.sum_le_sum hpt
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_x, hsum_x2, Finset.sum_const, nsmul_eq_mul,
    hW_card] at hsum_le
  linarith

end AntipodalQuadratic

/-! ### 2. Pure Discrete Arithmetic Core of Theorem 8 -/

section DiscreteArithmeticCore

private lemma even_mul_pow_pred {k h : ℕ} (hh : 2 ≤ h) :
    (2 : ℤ) ∣ (k : ℤ) * ((k - 1 : ℤ) ^ (h - 1)) := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · refine ⟨(m : ℤ) * (((m + m : ℕ) - 1 : ℤ) ^ (h - 1)), ?_⟩; push_cast; ring
  · rw [show h - 1 = (h - 2) + 1 by omega, pow_succ']
    refine ⟨(2 * (m : ℤ) + 1) * (m : ℤ) * ((2 * (m : ℤ)) ^ (h - 2)), ?_⟩
    push_cast; ring

private lemma two_mul_apkpInnerBound_le {k h L_nat : ℕ} {t r : ℤ}
    (hk : 3 ≤ k) (ht : 0 ≤ t) (hr0 : 0 ≤ r) (hr1 : r < ((k - 1 : ℤ) ^ (h - 1)))
    (hL : (L_nat : ℤ) = t * ((k - 1 : ℤ) ^ (h - 1)) + r) :
    2 * apkpInnerBound k h L_nat ≤ t * (t - 1) * ((k - 1 : ℤ) ^ (h - 1)) + 2 * t * r := by
  set K₁ : ℤ := (k - 1 : ℤ) ^ (h - 1)
  have hK₁_pos : 0 < K₁ := pow_pos (by omega) _
  have hdvd : (2 : ℤ) ∣ t * (t - 1) := by
    rcases Int.even_or_odd t with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m * (m + m - 1), by ring⟩
    · exact ⟨(2 * m + 1) * m, by ring⟩
  obtain ⟨c₀, hc₀⟩ := hdvd
  let c : ℤ := c₀ * K₁ + t * r
  have hc2 : 2 * c = t * (t - 1) * K₁ + 2 * t * r := by
    dsimp only [c]; rw [mul_add, ← mul_assoc, ← hc₀]; ring
  rw [← hc2]; refine mul_le_mul_of_nonneg_left ?_ (by decide)
  rw [apkpInnerBound_def]
  have hK₁_2c : 0 ≤ 2 * c := by
    rw [hc2]
    have h1 : 0 ≤ t * (t - 1) := by
      rcases eq_or_lt_of_le ht with rfl | htpos
      · simp
      · exact mul_nonneg ht (by omega)
    exact add_nonneg (mul_nonneg h1 (le_of_lt hK₁_pos))
      (mul_nonneg (mul_nonneg (by decide) ht) hr0)
  have hc_nn : 0 ≤ c := by omega
  refine max_le hc_nn ?_
  rw [Int.ceil_le]
  have hK₁Q : (0 : ℚ) < (K₁ : ℚ) := by exact_mod_cast hK₁_pos
  have hK₁_cast : ((k - 1 : ℚ) ^ (h - 1)) = (K₁ : ℚ) := by
    dsimp only [K₁]; push_cast; rfl
  rw [hK₁_cast, sub_le_iff_le_add, div_le_iff₀ (by positivity : (0 : ℚ) < 2 * (K₁ : ℚ))]
  have hZ : (L_nat : ℤ) ^ 2 - K₁ * (L_nat : ℤ) ≤ 2 * c * K₁ := by
    have hrem : 2 * c * K₁ - ((L_nat : ℤ) ^ 2 - K₁ * (L_nat : ℤ)) = r * (K₁ - r) := by
      rw [hc2, hL]; ring
    have hnn : 0 ≤ r * (K₁ - r) := mul_nonneg hr0 (by omega)
    linarith
  have hQ : ((L_nat : ℚ) ^ 2) - (K₁ : ℚ) * (L_nat : ℚ) ≤ 2 * (c : ℚ) * (K₁ : ℚ) := by
    exact_mod_cast hZ
  linarith

private lemma ceil_div_int_le {x y d : ℤ} (hd : 0 < d) (h : x ≤ d * y) :
    (x + d - 1) / d ≤ y := by
  rw [Int.ediv_le_iff_le_mul hd, mul_comm y d]; omega

private lemma ceil_div_int_spec {x d : ℤ} (hd : 0 < d) :
    x ≤ d * ((x + d - 1) / d) ∧ d * ((x + d - 1) / d - 1) < x := by
  have h1 := Int.mul_ediv_add_emod (x + d - 1) d
  have h2 := Int.emod_nonneg (x + d - 1) (ne_of_gt hd)
  have h3 := Int.emod_lt_of_pos (x + d - 1) hd
  constructor <;> linarith

private lemma thm8_arithmetic_core {k h lam L_nat : ℕ} {m : ℤ}
    (hk : 3 ≤ k) (hh : 2 ≤ h) (hm : 0 ≤ m) (hL_lt : L_nat < (k - 1) ^ h)
    (hδ_lo : -((k : ℤ) - 1) ≤ 2 * (lam : ℤ) - (k : ℤ) * (L_nat : ℤ))
    (hδ_hi : 2 * (lam : ℤ) - (k : ℤ) * (L_nat : ℤ) ≤ (k : ℤ) - 1)
    (hquad : ∀ q : ℤ, 2 * q * ((k : ℤ) * ((k - 1 : ℤ) ^ (h - 1))) - 2 * (lam : ℤ) ≤
      (((k - 1 : ℤ) ^ (h - 1)) + m) * q * (q + 1)) :
    0 < apkpDenom k h lam L_nat ∧ apkpExcessTerm k h lam L_nat ≤ m := by
  set K₁ : ℤ := (k - 1 : ℤ) ^ (h - 1)
  set K : ℤ := (k - 1 : ℤ) ^ h
  set L : ℤ := (L_nat : ℤ)
  have hK₁_ge : (k : ℤ) - 1 ≤ K₁ := by
    have : (k - 1) ^ 1 ≤ (k - 1) ^ (h - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hcast : (((k - 1) ^ 1 : ℕ) : ℤ) ≤ (((k - 1) ^ (h - 1) : ℕ) : ℤ) := by exact_mod_cast this
    rw [pow_one, Nat.cast_pow, Nat.cast_sub (by omega), Nat.cast_one] at hcast; exact hcast
  have hK₁_pos : 0 < K₁ := by omega
  have hK_eq : K = ((k : ℤ) - 1) * K₁ := by
    dsimp only [K, K₁]; rw [← pow_succ', show h - 1 + 1 = h by omega]
  have hL_ltZ : L < K := by
    have h1 : (L_nat : ℤ) < (((k - 1) ^ h : ℕ) : ℤ) := by exact_mod_cast hL_lt
    rwa [Nat.cast_pow, Nat.cast_sub (by omega), Nat.cast_one] at h1
  set t : ℤ := L / K₁
  set r : ℤ := L % K₁
  have hL_decomp : L = t * K₁ + r := by
    have := Int.mul_ediv_add_emod L K₁; dsimp only [t, r]; linarith
  have hr0 : 0 ≤ r := Int.emod_nonneg L (ne_of_gt hK₁_pos)
  have hr1 : r < K₁ := Int.emod_lt_of_pos L hK₁_pos
  have ht0 : 0 ≤ t := Int.ediv_nonneg (by positivity) (le_of_lt hK₁_pos)
  have ht_le : t ≤ (k : ℤ) - 2 := by
    by_contra! hgt
    have : ((k : ℤ) - 1) * K₁ ≤ t * K₁ := mul_le_mul_of_nonneg_right (by omega) (le_of_lt hK₁_pos)
    linarith
  set u' : ℤ := (k : ℤ) - 1 - t
  have hu'1 : 1 ≤ u' := by omega
  have hk_split : (k : ℤ) = t + u' + 1 := by omega
  set A : ℤ := K - L
  have hA_eq : A = u' * K₁ - r := by dsimp only [A, u']; rw [hK_eq, hL_decomp]; ring
  have hA1 : 1 ≤ A := by omega
  set δ : ℤ := 2 * (lam : ℤ) - (k : ℤ) * L
  have hδ_lo' : -(t + u') ≤ δ := by omega
  have hδ_hi' : δ ≤ t + u' := by omega
  have hparity : (2 : ℤ) ∣ (k : ℤ) * (r - 1) → -(t + u' - 1) ≤ δ := fun hdvd ↦ by
    by_contra! hlt
    have hδ_eq : δ = -((k : ℤ) - 1) := by omega
    obtain ⟨c₁, hc₁⟩ := even_mul_pow_pred (k := k) hh
    obtain ⟨c₂, hc₂⟩ := hdvd
    have h2 : (2 : ℤ) * ((lam : ℤ) - c₁ * t - c₂) = 1 := by
      have heq : 2 * (lam : ℤ) = ((k : ℤ) * K₁) * t + (k : ℤ) * (r - 1) + 1 := by
        dsimp only [δ] at hδ_eq; rw [hL_decomp] at hδ_eq; linarith
      have hc₁' : (k : ℤ) * K₁ = 2 * c₁ := hc₁
      rw [hc₁', hc₂] at heq; linarith
    omega
  set E : ℤ := (u' - 1) * r + δ
  set D₀ : ℤ := (t + 1) * A + E
  have hD₀_le : D₀ ≤ apkpDenom k h lam L_nat := by
    have hinner := two_mul_apkpInnerBound_le hk ht0 hr0 hr1 hL_decomp
    rw [apkpDenom_def]
    have hring : 2 * (lam : ℤ) - 3 * L + K - D₀ = t * (t - 1) * K₁ + 2 * t * r := by
      have hlam : 2 * (lam : ℤ) = (k : ℤ) * L + δ := by dsimp only [δ]; ring
      dsimp only [D₀, E]; rw [hlam, hA_eq, hK_eq, hL_decomp, hk_split]; ring
    linarith
  have hD₀_pos : 1 ≤ D₀ := by
    by_cases ht_zero : t = 0
    · have hu'2 : 2 ≤ u' := by omega
      have h1 : 0 ≤ (u' - 2) * r := mul_nonneg (by omega) hr0
      have h2 : (u' - 1) * K₁ ≤ u' * K₁ :=
        mul_le_mul_of_nonneg_right (by omega) (le_of_lt hK₁_pos)
      have h3 : (k : ℤ) - 1 ≤ (u' - 1) * K₁ := calc
        (k : ℤ) - 1 ≤ K₁ := hK₁_ge
        _ = 1 * K₁ := (one_mul _).symm
        _ ≤ (u' - 1) * K₁ := mul_le_mul_of_nonneg_right (by omega) (le_of_lt hK₁_pos)
      have hD : D₀ = u' * K₁ + (u' - 2) * r + δ := by
        dsimp only [D₀, E]; rw [hA_eq, ht_zero]; ring
      linarith
    · by_cases hu2 : 2 ≤ u'
      · have hA_ge : K₁ + 1 ≤ A := by
          have h2K : 2 * K₁ ≤ u' * K₁ := mul_le_mul_of_nonneg_right hu2 (le_of_lt hK₁_pos)
          linarith
        have hE_ge : -(t + u') ≤ E := by
          have : 0 ≤ (u' - 1) * r := mul_nonneg (by omega) hr0
          dsimp only [E]; linarith
        have h1 : (t + 1) * (K₁ + 1) ≤ (t + 1) * A := mul_le_mul_of_nonneg_left hA_ge (by omega)
        have h2 : (t + 1) * (K₁ + 1) - (t + u') ≥ 1 := by
          have htK : 0 ≤ t * K₁ := mul_nonneg ht0 (le_of_lt hK₁_pos)
          have hid : (t + 1) * (K₁ + 1) - (t + u') = t * K₁ + (K₁ - u') + 1 := by ring
          linarith
        dsimp only [D₀]; linarith
      · have hu1 : u' = 1 := by omega
        have hE_eq : E = δ := by dsimp only [E]; rw [hu1]; ring
        by_cases hA2 : 2 ≤ A
        · have h1 : (t + 1) * 2 ≤ (t + 1) * A :=
            mul_le_mul_of_nonneg_left hA2 (by omega : 0 ≤ t + 1)
          dsimp only [D₀]; rw [hE_eq]; linarith
        · have hA_one : A = 1 := by omega
          have hr_eq : r = K₁ - 1 := by rw [hA_eq, hu1, one_mul] at hA_one; omega
          have hdvd_k : (2 : ℤ) ∣ (k : ℤ) * (r - 1) := by
            rw [hr_eq]; obtain ⟨c, hc⟩ := even_mul_pow_pred (k := k) hh
            exact ⟨c - (k : ℤ), by linarith⟩
          have hδ' := hparity hdvd_k
          dsimp only [D₀]; rw [hE_eq, hA_one]; linarith [ht0, hu1, hδ']
  refine ⟨by omega, ?_⟩
  have hL1 : (t + 2) * A - E ≤ (t + 1) * (t + 2) * m := by
    have hq := hquad (t + 1)
    have hlam : 2 * (lam : ℤ) = (k : ℤ) * L + δ := by dsimp only [δ]; ring
    have hid : 2 * (t + 1) * ((k : ℤ) * K₁) - 2 * (lam : ℤ) - K₁ * (t + 1) * (t + 2) =
        (t + 2) * A - E := by
      dsimp only [E]; rw [hlam, hA_eq, hL_decomp, hk_split]; ring
    linarith
  have hL2 : t * A - E - 2 * r ≤ t * (t + 1) * m := by
    have hq := hquad t
    have hlam : 2 * (lam : ℤ) = (k : ℤ) * L + δ := by dsimp only [δ]; ring
    have hid : 2 * t * ((k : ℤ) * K₁) - 2 * (lam : ℤ) - K₁ * t * (t + 1) =
        t * A - E - 2 * r := by
      dsimp only [E]; rw [hlam, hA_eq, hL_decomp, hk_split]; ring
    linarith
  have hEA : E - A ≤ t := by
    have h1 : (u' - 1) * r - u' * K₁ + r = u' * (r - K₁) := by ring
    have h2 : u' * (r - K₁) ≤ u' * (-1) :=
      mul_le_mul_of_nonneg_left (by omega : r - K₁ ≤ -1) (by omega : 0 ≤ u')
    dsimp only [E]; rw [hA_eq]; linarith
  have hnum1 : 1 ≤ (t + 2) * A - E := by
    have htA : 0 ≤ t * (A - 1) := mul_nonneg ht0 (by omega)
    have hid : (t + 2) * A - E = t * (A - 1) + (t - (E - A)) + A := by ring
    linarith [hEA, hA1]
  set d₁ : ℤ := (t + 1) * (t + 2)
  have hd₁ : 0 < d₁ := mul_pos (by omega) (by omega)
  set m₁ : ℤ := ((t + 2) * A - E + d₁ - 1) / d₁
  have hm₁_spec := ceil_div_int_spec (x := (t + 2) * A - E) hd₁
  have hm₁_le_m : m₁ ≤ m := ceil_div_int_le hd₁ hL1
  have hm₁_pos : 1 ≤ m₁ := by
    by_contra! hle
    have : d₁ * m₁ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hd₁) (by omega)
    linarith [hm₁_spec.1]
  set m₀ : ℤ := if r = 0 ∧ 1 ≤ t then max m₁ ((t * A - E + t * (t + 1) - 1) / (t * (t + 1)))
    else m₁
  have hm₀_le_m : m₀ ≤ m := by
    dsimp only [m₀]; split_ifs with hrt
    · refine max_le hm₁_le_m (ceil_div_int_le (mul_pos (by omega) (by omega)) ?_)
      rw [hrt.1] at hL2; linarith
    · exact hm₁_le_m
  have hm₀_ge_m₁ : m₁ ≤ m₀ := by
    dsimp only [m₀]; split_ifs <;> [exact le_max_left _ _; exact le_rfl]
  have hm₀_pos : 1 ≤ m₀ := le_trans hm₁_pos hm₀_ge_m₁
  have hM1 : (t + 2) * A - E ≤ d₁ * m₀ :=
    hm₁_spec.1.trans (mul_le_mul_of_nonneg_left hm₀_ge_m₁ (le_of_lt hd₁))
  have hA2_le_m₀ : A ^ 2 ≤ m₀ * D₀ := by
    set s₀ : ℤ := (t + 1) * m₀ - A
    have hdiff : m₀ * D₀ - A ^ 2 = s₀ * A + m₀ * E := by dsimp only [D₀, s₀]; ring
    by_cases hs0 : s₀ ≤ 0
    · have htm : A ≤ (t + 2) * m₀ := by
        have hlt : (t + 1) * (A - 1) < (t + 1) * ((t + 2) * m₀) := by
          have : 0 ≤ (A - E) + t := by omega
          have : (t + 1) * (A - 1) + (A - E + t + 1) = (t + 2) * A - E := by ring
          dsimp only [d₁] at hM1; linarith
        have := lt_of_mul_lt_mul_left hlt (by omega)
        omega
      have hid : m₀ * D₀ - A ^ 2 = (A - (t + 1) * m₀) * ((t + 2) * m₀ - A) +
          m₀ * (E - (t + 2) * A + d₁ * m₀) := by dsimp only [D₀, d₁]; ring
      have h1 : 0 ≤ (A - (t + 1) * m₀) * ((t + 2) * m₀ - A) :=
        mul_nonneg (by dsimp only [s₀] at hs0; omega) (by omega)
      have h2 : 0 ≤ m₀ * (E - (t + 2) * A + d₁ * m₀) := mul_nonneg (by omega) (by linarith)
      linarith
    · push Not at hs0
      by_cases hE0 : 0 ≤ E
      · have h1 : 0 ≤ s₀ * A := mul_nonneg (by omega) (by omega)
        have h2 : 0 ≤ m₀ * E := mul_nonneg (by omega) hE0
        linarith
      · push Not at hE0
        by_cases hr_zero : r = 0
        · have ht1 : 1 ≤ t := by
            by_contra! ht0'
            have htz : t = 0 := by omega
            have hLz : L = 0 := by rw [hL_decomp, htz, hr_zero]; ring
            have hEz : E = 2 * (lam : ℤ) := by dsimp only [E, δ]; rw [hr_zero, hLz]; ring
            omega
          have hM2 : t * A - E ≤ t * (t + 1) * m₀ := by
            have hd₂ : 0 < t * (t + 1) := mul_pos ht1 (by omega)
            have hspec := (ceil_div_int_spec (x := t * A - E) hd₂).1
            have hle : (t * A - E + t * (t + 1) - 1) / (t * (t + 1)) ≤ m₀ := by
              dsimp only [m₀]; split_ifs with hrt
              · exact le_max_right _ _
              · exact absurd ⟨hr_zero, ht1⟩ hrt
            exact hspec.trans (mul_le_mul_of_nonneg_left hle (le_of_lt hd₂))
          by_cases htm : t * m₀ ≤ A
          · have hid : m₀ * D₀ - A ^ 2 = (A - t * m₀) * ((t + 1) * m₀ - A) +
                m₀ * (E - t * A + t * (t + 1) * m₀) := by dsimp only [D₀]; ring
            have h1 : 0 ≤ (A - t * m₀) * ((t + 1) * m₀ - A) :=
              mul_nonneg (by omega) (by dsimp only [s₀] at hs0; omega)
            have h2 : 0 ≤ m₀ * (E - t * A + t * (t + 1) * m₀) :=
              mul_nonneg (by omega) (by linarith)
            linarith
          · have hs_ge : m₀ ≤ s₀ := by
              have hlt : A < t * m₀ := not_le.mp htm
              have hid : s₀ - m₀ = t * m₀ - A := by dsimp only [s₀]; ring
              linarith
            have hAE : 0 ≤ A + E := by
              have hE_eq : E = δ := by dsimp only [E]; rw [hr_zero]; ring
              have h1K : 1 * K₁ ≤ u' * K₁ := mul_le_mul_of_nonneg_right hu'1 (le_of_lt hK₁_pos)
              rw [hE_eq, hA_eq, hr_zero]; linarith [hK₁_ge, hk_split, hδ_lo']
            have h1 : s₀ * A + m₀ * E = (s₀ - m₀) * A + m₀ * (A + E) := by ring
            have h2 : 0 ≤ (s₀ - m₀) * A := mul_nonneg (by omega) (by omega)
            have h3 : 0 ≤ m₀ * (A + E) := mul_nonneg (by omega) hAE
            linarith
        · have hr1' : 1 ≤ r := by omega
          have hm₀_eq : m₀ = m₁ := by
            have hnrt : ¬ (r = 0 ∧ 1 ≤ t) := fun h' ↦ hr_zero h'.1
            dsimp only [m₀]; simp only [hnrt, ↓reduceIte]
          set B : ℤ := (if (2 : ℤ) ∣ (k : ℤ) * (r - 1) then t + u' - 1 else t + u') - (u' - 1) * r
          have hEB : -B ≤ E := by
            dsimp only [B, E]
            split_ifs with hdvd
            · have := hparity hdvd; linarith
            · linarith
          have hmul_id : (t + 1) * (m₀ * D₀ - A ^ 2) = s₀ * (t + 1) * A + (A + s₀) * E := by
            dsimp only [D₀, s₀]; ring
          have hAs_nn : 0 ≤ A + s₀ := by
            dsimp only [s₀]
            have htm : 0 ≤ (t + 1) * m₀ := mul_nonneg (by omega) (by omega)
            omega
          have hm₀_B : (A + s₀) * (-B) ≤ (A + s₀) * E :=
            mul_le_mul_of_nonneg_left hEB hAs_nn
          by_cases hu2 : 2 ≤ u'
          · have hBt : B ≤ t := by
              dsimp only [B]
              by_cases hr_one : r = 1
              · have hd0 : (2 : ℤ) ∣ (k : ℤ) * 0 := dvd_zero _
                rw [hr_one, sub_self]; simp only [hd0, ↓reduceIte]; omega
              · have hr2 : 2 ≤ r := by omega
                have hur : u' ≤ (u' - 1) * r := by
                  have hmul : 2 * (u' - 1) ≤ r * (u' - 1) :=
                    mul_le_mul_of_nonneg_right hr2 (by omega)
                  linarith
                split_ifs <;> omega
            have hAt : t + 1 ≤ A := by
              have h1 : 1 * K₁ ≤ (u' - 1) * K₁ :=
                mul_le_mul_of_nonneg_right (by omega) (le_of_lt hK₁_pos)
              have hid : u' * K₁ - r = (u' - 1) * K₁ + (K₁ - r) := by ring
              rw [hA_eq]; linarith
            have h1 : (A + s₀) * (-t) ≤ (A + s₀) * (-B) :=
              mul_le_mul_of_nonneg_left (by omega) hAs_nn
            have h2 : s₀ * (t + 1) * A + (A + s₀) * (-t) = t * A * (s₀ - 1) + s₀ * (A - t) := by
              ring
            have h3 : 0 ≤ t * A * (s₀ - 1) := mul_nonneg (mul_nonneg ht0 (by omega)) (by omega)
            have h4 : 0 ≤ s₀ * (A - t) := mul_nonneg (by omega) (by omega)
            have hpos : 0 ≤ (t + 1) * (m₀ * D₀ - A ^ 2) := by linarith
            linarith [nonneg_of_mul_nonneg_right hpos (by omega : 0 < t + 1)]
          · have hu1 : u' = 1 := by omega
            have ht1 : 1 ≤ t := by omega
            have hB_le : B ≤ t + 1 := by dsimp only [B]; rw [hu1]; split_ifs <;> omega
            by_cases hAt : t + 1 ≤ A
            · by_cases hs2 : 2 ≤ s₀
              · have h1 : (A + s₀) * (-(t + 1)) ≤ (A + s₀) * (-B) :=
                  mul_le_mul_of_nonneg_left (by omega) hAs_nn
                have h2 : s₀ * (t + 1) * A + (A + s₀) * (-(t + 1)) =
                    (t + 1) * ((s₀ - 1) * (A - 1) - 1) := by ring
                have h3 : 0 < (s₀ - 1) * (A - 1) := mul_pos (by omega) (by omega)
                have h4 : 0 ≤ (t + 1) * ((s₀ - 1) * (A - 1) - 1) :=
                  mul_nonneg (by omega) (by omega)
                have hpos : 0 ≤ (t + 1) * (m₀ * D₀ - A ^ 2) := by linarith
                linarith [nonneg_of_mul_nonneg_right hpos (by omega : 0 < t + 1)]
              · have hs1 : s₀ = 1 := by omega
                have hdiv_must : (2 : ℤ) ∣ (k : ℤ) * (r - 1) := by
                  by_contra hnot
                  have hA_plus : (t + 1) * m₀ = A + 1 := by dsimp only [s₀] at hs1; linarith
                  rcases Int.even_or_odd (k : ℤ) with ⟨c, hc⟩ | ⟨c, hc⟩
                  · exact hnot ⟨c * (r - 1), by rw [hc]; ring⟩
                  · have hK₁_even : (2 : ℤ) ∣ K₁ := by
                      dsimp only [K₁]
                      rw [show h - 1 = (h - 2) + 1 by omega, pow_succ', hc]
                      exact ⟨c * ((2 * c + 1 - 1) ^ (h - 2)), by ring⟩
                    rcases Int.even_or_odd r with ⟨cr, hcr⟩ | ⟨cr, hcr⟩
                    · obtain ⟨cK, hcK⟩ := hK₁_even
                      have hA_even : (2 : ℤ) ∣ A :=
                        ⟨cK - cr, by rw [hA_eq, hu1, one_mul, hcK, hcr]; ring⟩
                      have ht1_even : (2 : ℤ) ∣ (t + 1) := ⟨c, by omega⟩
                      obtain ⟨cA, hcA⟩ := hA_even; obtain ⟨ct, hct⟩ := ht1_even
                      rw [hct, hcA] at hA_plus
                      have h2_eq : 2 * (ct * m₀) = 2 * cA + 1 := by
                        rw [← mul_assoc]; exact hA_plus
                      omega
                    · exact hnot ⟨(k : ℤ) * cr, by rw [hcr]; ring⟩
                have hBt : B = t := by
                  dsimp only [B]; rw [hu1]; simp only [hdiv_must, ↓reduceIte]; ring
                have h1 : (A + 1) * (-t) ≤ (A + 1) * E := by rwa [hs1, hBt] at hm₀_B
                have h2 : 1 * (t + 1) * A + (A + 1) * (-t) = A - t := by ring
                have hpos : 0 ≤ (t + 1) * (m₀ * D₀ - A ^ 2) := by
                  rw [hmul_id, hs1]; linarith
                linarith [nonneg_of_mul_nonneg_right hpos (by omega : 0 < t + 1)]
            · have hm₀_one : m₀ = 1 := by
                have hlt : d₁ * (m₀ - 1) < d₁ := by
                  rw [hm₀_eq] at *
                  have hup : (t + 2) * A - E < d₁ := by
                    have : (t + 2) * A ≤ (t + 2) * t :=
                      mul_le_mul_of_nonneg_left (by omega) (by omega)
                    have : -E ≤ t + 1 := by linarith
                    dsimp only [d₁]; linarith
                  exact hm₁_spec.2.trans hup
                have : m₀ - 1 < 1 := lt_of_mul_lt_mul_left (by simpa using hlt) (le_of_lt hd₁)
                omega
              have hs_eq : s₀ = t + 1 - A := by dsimp only [s₀]; rw [hm₀_one]; ring
              have hgoal : (t + 1 - A) * A - B ≤ m₀ * D₀ - A ^ 2 := by
                rw [hdiff, hs_eq, hm₀_one]; linarith
              by_cases hA1' : A = 1
              · have hr_eq : r = K₁ - 1 := by rw [hA_eq, hu1, one_mul] at hA1'; omega
                have hdvd_k : (2 : ℤ) ∣ (k : ℤ) * (r - 1) := by
                  rw [hr_eq]; obtain ⟨c, hc⟩ := even_mul_pow_pred (k := k) hh
                  exact ⟨c - (k : ℤ), by linarith⟩
                have hBt : B = t := by
                  dsimp only [B]; rw [hu1]; simp only [hdvd_k, ↓reduceIte]; ring
                rw [hA1'] at hgoal ⊢; rw [hBt] at hgoal; linarith
              · by_cases hAt' : A = t
                · have hr_eq : r = K₁ - t := by rw [hA_eq, hu1, one_mul] at hAt'; omega
                  have hdvd_k : (2 : ℤ) ∣ (k : ℤ) * (r - 1) := by
                    rw [hr_eq]
                    obtain ⟨c₁, hc₁⟩ := even_mul_pow_pred (k := k) hh
                    have h2 : (2 : ℤ) ∣ (k : ℤ) * ((k : ℤ) - 1) := by
                      rcases Int.even_or_odd (k : ℤ) with ⟨c, hc⟩ | ⟨c, hc⟩
                      · exact ⟨c * ((k : ℤ) - 1), by rw [hc]; ring⟩
                      · exact ⟨(k : ℤ) * c, by rw [hc]; ring⟩
                    obtain ⟨c₂, hc₂⟩ := h2
                    exact ⟨c₁ - c₂, by
                      have : (k : ℤ) * (K₁ - t - 1) = (k : ℤ) * K₁ - (k : ℤ) * ((k : ℤ) - 1) := by
                        rw [hk_split, hu1]; ring
                      linarith⟩
                  have hBt : B = t := by
                    dsimp only [B]; rw [hu1]; simp only [hdvd_k, ↓reduceIte]; ring
                  rw [hAt'] at hgoal ⊢; rw [hBt] at hgoal; linarith
                · have hmid : 2 ≤ A ∧ A ≤ t - 1 := by omega
                  have h1 : 0 < (A - 1) * (t - A) := mul_pos (by omega) (by omega)
                  have h2 : (t + 1 - A) * A - (t + 1) = (A - 1) * (t - A) - 1 := by ring
                  linarith
  have hA2_le_m : A ^ 2 ≤ m * apkpDenom k h lam L_nat := by
    calc A ^ 2 ≤ m₀ * D₀ := hA2_le_m₀
      _ ≤ m * D₀ := mul_le_mul_of_nonneg_right hm₀_le_m (by omega)
      _ ≤ m * apkpDenom k h lam L_nat := mul_le_mul_of_nonneg_left hD₀_le hm
  rw [apkpExcessTerm_def, Int.ceil_le]
  have hdenQ : (0 : ℚ) < (apkpDenom k h lam L_nat : ℚ) := by
    exact_mod_cast (by omega : 0 < apkpDenom k h lam L_nat)
  rw [div_le_iff₀ hdenQ]
  have hA_cast : ((((k - 1 : ℤ) ^ h - (L_nat : ℤ)) : ℚ) ^ 2) = ((A ^ 2 : ℤ) : ℚ) := by
    dsimp only [A, K, L]; push_cast; rfl
  rw [hA_cast]
  exact_mod_cast hA2_le_m

end DiscreteArithmeticCore

/-! ### 3. Theorem 8: Average-Signature Combinatorial Lower Bound -/

section Theorem8

private lemma floor_and_ceil_le_pow {k h lam : ℕ} (hk : 3 ≤ k) (hh : 2 ≤ h)
    (hlam : lam ≤ nc k (2 * h)) :
    (2 * lam) / k ≤ (k - 1) ^ h ∧ (2 * lam + k - 1) / k ≤ (k - 1) ^ h := by
  have h2lam : 2 * lam ≤ k * (k - 1) ^ h := by
    have h2nc := two_mul_nc k (g := 2 * h) (by omega)
    rw [Nat.mul_div_right _ (by decide : 0 < 2)] at h2nc; omega
  refine ⟨Nat.div_le_of_le_mul h2lam, ?_⟩
  refine Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega : 0 < k)).mpr ?_)
  rw [Nat.succ_eq_add_one, add_one_mul, mul_comm ((k - 1) ^ h) k]; omega

private lemma floor_delta_bounds {k lam : ℕ} (hk : 3 ≤ k) :
    -((k : ℤ) - 1) ≤ 2 * (lam : ℤ) - (k : ℤ) * (((2 * lam) / k : ℕ) : ℤ) ∧
    2 * (lam : ℤ) - (k : ℤ) * (((2 * lam) / k : ℕ) : ℤ) ≤ (k : ℤ) - 1 := by
  have h1 : k * ((2 * lam) / k) ≤ 2 * lam := Nat.mul_div_le (2 * lam) k
  have h2 : 2 * lam < (2 * lam) / k * k + k := Nat.lt_div_mul_add (a := 2 * lam) (by omega : 0 < k)
  rw [mul_comm _ k] at h2; omega

private lemma ceil_delta_bounds {k lam : ℕ} (hk : 3 ≤ k) :
    -((k : ℤ) - 1) ≤ 2 * (lam : ℤ) - (k : ℤ) * (((2 * lam + k - 1) / k : ℕ) : ℤ) ∧
    2 * (lam : ℤ) - (k : ℤ) * (((2 * lam + k - 1) / k : ℕ) : ℤ) ≤ (k : ℤ) - 1 := by
  have h1 : k * ((2 * lam + k - 1) / k) ≤ 2 * lam + k - 1 := Nat.mul_div_le _ k
  have h2 : 2 * lam + k - 1 < (2 * lam + k - 1) / k * k + k :=
    Nat.lt_div_mul_add (a := 2 * lam + k - 1) (by omega : 0 < k)
  rw [mul_comm _ k] at h2; omega

private lemma lam_eq_one_of_isVGRWith_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n g lam : ℕ} (hG : IsVGRWith G n 2 g lam) : lam = 1 := by
  classical
  have hg3 : 3 ≤ g := hG.three_le_girth
  have hle : lam ≤ 1 := by
    have h1 := prop1_le_nc hG
    have h2 : 2 * nc 2 g = 2 := by simpa using two_mul_nc 2 (by omega : 2 ≤ g)
    omega
  have hge : 1 ≤ lam := by
    have hna : ¬ G.IsAcyclic := egirth_eq_top.not.mp (hG.egirth_eq ▸ ENat.natCast_ne_top g)
    obtain ⟨u, c, hc, hlen⟩ := exists_egirth_eq_length.mpr hna
    have hclen : c.length = g := Nat.cast_injective (hlen.symm.trans hG.egirth_eq)
    cases hceq : c with
    | nil => exact (hc.ne_nil hceq).elim
    | @cons _ w _ huw q =>
      rw [← hG.vertexCycleCount_eq u, vertexCycleCount_def]
      refine Finset.card_pos.mpr ⟨SimpleCycle.ofWalk (Walk.cons huw q) (hceq ▸ hc),
        (mem_vertexCyclesOfLength G g u _).mpr
          ⟨by rw [SimpleCycle.length_ofWalk, ← hceq, hclen],
            s(u, w), (SimpleCycle.mem_edges_ofWalk_iff _ (hceq ▸ hc) _).mpr
              (by rw [Walk.edges_cons]; exact List.mem_cons_self), Sym2.mem_mk_left u w⟩⟩
  omega

/-- Strict positivity of `apkpDenom k h lam L` for `L ∈ {⌊2λ/k⌋, ⌈2λ/k⌉}` whenever `L < (k - 1)^h`
on an existing `vgr(n, k, 2 * h, lam)`-graph. -/
theorem thm8_apkpDenom_pos_of_lt {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n k h lam L : ℕ} (hG : IsVGRWith G n k (2 * h) lam)
    (hL : L = (2 * lam) / k ∨ L = (2 * lam + k - 1) / k) (hlt : L < (k - 1) ^ h) :
    0 < apkpDenom k h lam L := by
  rcases eq_or_lt_of_le hG.two_le_degree with rfl | hk
  · have hlam1 : lam = 1 := lam_eq_one_of_isVGRWith_two hG
    subst hlam1
    rcases hL with rfl | rfl <;> simp at hlt
  · have hh2 : 2 ≤ h := by have := hG.three_le_girth; omega
    have hm : (0 : ℤ) ≤ (n : ℤ) - (mooreBound k (2 * h) : ℤ) := by
      have := hG.mooreBound_le_order; omega
    rcases hL with rfl | rfl
    · exact (thm8_arithmetic_core hk hh2 hm hlt (floor_delta_bounds hk).1 (floor_delta_bounds hk).2
        (antipodal_quadratic_ineq hG)).1
    · exact (thm8_arithmetic_core hk hh2 hm hlt (ceil_delta_bounds hk).1 (ceil_delta_bounds hk).2
        (antipodal_quadratic_ineq hG)).1

/-- **Theorem 8 (even girth, `mooreBound` form)**: for any `vgr(n, k, 2 * h, lam)`-graph,
`M(k, 2h) + max (apkpExcessTerm k h lam ⌊2λ/k⌋) (apkpExcessTerm k h lam ⌈2λ/k⌉) ≤ n`. -/
theorem thm8_even_lower_bound {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n k h lam : ℕ} (hG : IsVGRWith G n k (2 * h) lam) :
    (mooreBound k (2 * h) : ℤ) +
      max (apkpExcessTerm k h lam ((2 * lam) / k))
        (apkpExcessTerm k h lam ((2 * lam + k - 1) / k)) ≤ (n : ℤ) := by
  rcases eq_or_lt_of_le hG.two_le_degree with rfl | hk
  · have hlam1 : lam = 1 := lam_eq_one_of_isVGRWith_two hG
    subst hlam1
    have h0 : apkpExcessTerm 2 h 1 1 = 0 := by rw [apkpExcessTerm_def]; norm_num
    change (mooreBound 2 (2 * h) : ℤ) +
      max (apkpExcessTerm 2 h 1 1) (apkpExcessTerm 2 h 1 1) ≤ (n : ℤ)
    rw [max_self, h0, add_zero]
    exact_mod_cast hG.mooreBound_le_order
  · have hh2 : 2 ≤ h := by have := hG.three_le_girth; omega
    have hm : (0 : ℤ) ≤ (n : ℤ) - (mooreBound k (2 * h) : ℤ) := by
      have := hG.mooreBound_le_order; omega
    obtain ⟨hfl_le, hce_le⟩ := floor_and_ceil_le_pow hk hh2 (prop1_le_nc hG)
    have hone : ∀ L : ℕ, L ≤ (k - 1) ^ h →
        (-((k : ℤ) - 1) ≤ 2 * (lam : ℤ) - (k : ℤ) * (L : ℤ)) →
        (2 * (lam : ℤ) - (k : ℤ) * (L : ℤ) ≤ (k : ℤ) - 1) →
        apkpExcessTerm k h lam L ≤ (n : ℤ) - (mooreBound k (2 * h) : ℤ) := fun L hL_le hlo hhi ↦ by
      rcases eq_or_lt_of_le hL_le with rfl | hlt
      · rw [apkpExcessTerm_def]
        have h0 : (((k - 1 : ℤ) ^ h - (((k - 1) ^ h : ℕ) : ℤ)) : ℚ) = 0 := by
          push_cast [Nat.cast_sub (by omega : 1 ≤ k)]; ring
        rw [h0, zero_pow (by decide : 2 ≠ 0), zero_div, Int.ceil_zero]
        exact hm
      · exact (thm8_arithmetic_core hk hh2 hm hlt hlo hhi (antipodal_quadratic_ineq hG)).2
    have h1 := hone ((2 * lam) / k) hfl_le (floor_delta_bounds hk).1 (floor_delta_bounds hk).2
    have h2 := hone ((2 * lam + k - 1) / k) hce_le (ceil_delta_bounds hk).1 (ceil_delta_bounds hk).2
    have hmax : max (apkpExcessTerm k h lam ((2 * lam) / k))
        (apkpExcessTerm k h lam ((2 * lam + k - 1) / k)) ≤
        (n : ℤ) - (mooreBound k (2 * h) : ℤ) := max_le h1 h2
    linarith

/-- **Theorem 8 (even girth, closed form for `3 ≤ k`)**. -/
theorem thm8_even_closed_lower_bound {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n k h lam : ℕ} (hk : 3 ≤ k) (hG : IsVGRWith G n k (2 * h) lam) :
    ((2 * ((k - 1) ^ h - 1) / (k - 2) : ℕ) : ℤ) +
      max (apkpExcessTerm k h lam ((2 * lam) / k))
        (apkpExcessTerm k h lam ((2 * lam + k - 1) / k)) ≤ (n : ℤ) := by
  rw [← mooreBound_even_closed_eq hk]; exact thm8_even_lower_bound hG

/-- **Theorem 8** lifted unconditionally to `vgrMinOrder k (2 * h) lam`. -/
theorem thm8_even_vgrMinOrder {k h lam : ℕ} :
    ((Int.toNat ((mooreBound k (2 * h) : ℤ) +
      max (apkpExcessTerm k h lam ((2 * lam) / k))
        (apkpExcessTerm k h lam ((2 * lam + k - 1) / k))) : ℕ) : ℕ∞) ≤
      vgrMinOrder k (2 * h) lam := by
  rw [le_vgrMinOrder_iff]; rintro v ⟨G, hG⟩
  exact Nat.cast_le.mpr (Int.toNat_le.mpr (thm8_even_lower_bound hG))

end Theorem8

/-! ### 4. Concrete Intended-Domain Evaluations and Sharpness Checks -/

section ConcreteEvaluations

/-- Sharpness evaluation of Theorem 5 at `K_{3,3}` (`vgr(6, 3, 4, 6)`): the lower bound evaluates
exactly to `6`. -/
theorem thm5_eval_k33 :
    (mooreBound 3 (2 * 2) : ℤ) +
      ⌈((2 * ((3 - 1 : ℤ) ^ 2) - 2 * ⌊(2 * (6 : ℚ)) / (3 : ℚ)⌋) : ℚ) / (3 : ℚ)⌉ = 6 := by
  rw [show 2 * 2 = 4 from rfl, mooreBound_three_four]; norm_num

/-- Sharpness evaluation of Theorem 6 at `K_4` (`vgr(4, 3, 3, 3)`): the lower bound evaluates
exactly to `4`. -/
theorem thm6_eval_k4 :
    (mooreBound 3 (2 * 1 + 1) : ℤ) +
      ⌈((((3 : ℤ) * ((3 - 1 : ℤ) ^ 1) - 2 * (3 : ℤ)) : ℚ) / (3 : ℚ))⌉ = 4 := by
  rw [show 2 * 1 + 1 = 3 from rfl, mooreBound_three_three]; norm_num

/-- Sharpness evaluation of Theorem 7 at `K_{3,3}` (`k = 3, h = 2, lam = 6, Lambda = 4`):
`apkpExcessTerm 3 2 6 4 = 0`, matching `M(3, 4) = 6`. -/
theorem thm7_eval_k33 :
    (mooreBound 3 (2 * 2) : ℤ) + apkpExcessTerm 3 2 6 4 = 6 := by
  rw [show 2 * 2 = 4 from rfl, mooreBound_three_four, apkpExcessTerm_def]; norm_num

/-- Sharpness evaluation of Theorem 8 at `K_{3,3}` (`k = 3, h = 2, lam = 6`): the lower bound
evaluates exactly to `6`. -/
theorem thm8_eval_k33 :
    (mooreBound 3 (2 * 2) : ℤ) +
      max (apkpExcessTerm 3 2 6 ((2 * 6) / 3))
        (apkpExcessTerm 3 2 6 ((2 * 6 + 3 - 1) / 3)) = 6 := by
  rw [show 2 * 2 = 4 from rfl, mooreBound_three_four]
  simp only [show (2 * 6) / 3 = 4 from rfl, max_self, apkpExcessTerm_def]
  norm_num

/-- Non-trivial evaluation of Theorem 8 at the 3-cube parameters `(k, g, lam) = (3, 4, 3)`:
`M(3, 4) + max (apkpExcessTerm 3 2 3 2) (apkpExcessTerm 3 2 3 2) = 6 + 1 = 7`, and combining
with Observation 3 parity gives `8 ≤ n(3, 4, 3)` (matching `Q_3`). -/
theorem thm8_eval_cube_params :
    (mooreBound 3 (2 * 2) : ℤ) +
      max (apkpExcessTerm 3 2 3 ((2 * 3) / 3))
        (apkpExcessTerm 3 2 3 ((2 * 3 + 3 - 1) / 3)) = 7 ∧
    (8 : ℕ∞) ≤ vgrMinOrder 3 4 3 := by
  have heval : (mooreBound 3 (2 * 2) : ℤ) +
      max (apkpExcessTerm 3 2 3 ((2 * 3) / 3))
        (apkpExcessTerm 3 2 3 ((2 * 3 + 3 - 1) / 3)) = 7 := by
    rw [show 2 * 2 = 4 from rfl, mooreBound_three_four]
    simp only [show (2 * 3) / 3 = 2 from rfl, max_self, apkpExcessTerm_def, apkpDenom_def,
      apkpInnerBound_def]
    norm_num
  refine ⟨heval, ?_⟩
  have h7 : (7 : ℕ∞) ≤ vgrMinOrder 3 4 3 := by
    have h8 := thm8_even_vgrMinOrder (k := 3) (h := 2) (lam := 3)
    rw [heval] at h8; exact h8
  exact vgrMinOrder_succ_of_not_dvd_or_odd h7 (by decide)

/-- Sharpness evaluation of Theorem 5 at `C_6` (`k = 2, h = 3, lam = 1`), exercising `k = 2`. -/
theorem thm5_eval_cycle6 :
    (mooreBound 2 (2 * 3) : ℤ) +
      ⌈((2 * ((2 - 1 : ℤ) ^ 3) - 2 * ⌊(2 * (1 : ℚ)) / (2 : ℚ)⌋) : ℚ) / (2 : ℚ)⌉ = 6 := by
  rw [show 2 * 3 = 6 from rfl, mooreBound_two_left (by decide)]; norm_num

end ConcreteEvaluations

end Papers.arxiv_2408_14557
