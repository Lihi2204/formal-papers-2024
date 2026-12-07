module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Curticapean, Daniel Neuen, "Counting
   Small Induced Subgraphs: Hardness via Fourier Analysis", arXiv:2407.07051v3,
   https://arxiv.org/abs/2407.07051. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07051.ExcludedGrid.GridCluster
public import Papers.arxiv_2407_07051.ExcludedGrid.GridComb
public import Papers.arxiv_2407_07051.ExcludedGrid.GridDisentangle
public import Papers.arxiv_2407_07051.ExcludedGrid.GridMerge
public import Papers.arxiv_2407_07051.ExcludedGrid.GridSparsifier
public import Papers.arxiv_2407_07051.ExcludedGrid.GridStitch

/-!
# Excluded Grid Theorem Helper: `GridMinor`

Internal graph-minor stage supporting the Excluded Grid Theorem for `Papers.arxiv_2407_07051`
under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2407_07051.ExcludedGrid

open SimpleGraph

namespace GridMinor

open scoped Finset

/-! ### Section 1: Elementary growth and graph helpers -/

section Helpers

private lemma exists_nat_mul_pow_le_two_pow :
    ∀ (E A : ℕ), ∃ n : ℕ, 1 ≤ n ∧ A * n ^ E ≤ 2 ^ n := by
  intro E
  induction E with
  | zero =>
      intro A
      refine ⟨max 1 A, le_max_left _ _, ?_⟩
      simp only [pow_zero, mul_one]
      exact (le_max_right 1 A).trans Nat.lt_two_pow_self.le
  | succ E ih =>
      intro A
      obtain ⟨m, hm1, hm⟩ := ih (A * 2 ^ (E + 1))
      refine ⟨2 * m, by omega, ?_⟩
      have hm2 : m ≤ 2 ^ m := Nat.lt_two_pow_self.le
      calc A * (2 * m) ^ (E + 1)
          = (A * 2 ^ (E + 1) * m ^ E) * m := by ring
        _ ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul hm hm2
        _ = 2 ^ (2 * m) := by rw [← pow_add, two_mul]

private lemma isMinor_of_le_induce {V : Type*} {G : SimpleGraph V} {C : Set V}
    {H : SimpleGraph C} (hle : H ≤ G.induce C) :
    IsMinor H G := by
  refine (isMinor_iff _ _).mpr ⟨fun x ↦ {x.1}, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · intro x; exact ⟨x.1, Set.mem_singleton _⟩
  · intro x
    refine (connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨⟨x.1, Set.mem_singleton _⟩⟩⟩
    have hab : a = b := Subtype.ext (by
      rw [Set.mem_singleton_iff.mp a.2, Set.mem_singleton_iff.mp b.2])
    rw [hab]
  · intro x y hne
    exact Set.disjoint_singleton.mpr (Subtype.val_injective.ne hne)
  · intro x y hadj
    exact ⟨x.1, Set.mem_singleton _, y.1, Set.mem_singleton _, hle hadj⟩

private lemma card_edgeCut_singleton_eq_ncard_neighborSet {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (v : V) :
    #(edgeCut H {v}) = (H.neighborSet v).ncard := by
  have h1 : #(edgeCut H {v}) = #(H.neighborFinset v) := by
    refine Finset.card_bij
      (fun e _ ↦ if h : ∃ u ∈ H.neighborFinset v, s(v, u) = e then h.choose else v)
      ?_ ?_ ?_
    · intro e he
      rcases e with ⟨a, b⟩
      rw [mem_edgeCut] at he
      have hex : ∃ u ∈ H.neighborFinset v, s(v, u) = s(a, b) := by
        rcases he.2 with ⟨ha, hb⟩ | ⟨hb, ha⟩
        · rw [Finset.mem_singleton] at ha; subst ha
          exact ⟨b, (mem_neighborFinset H a b).mpr he.1, rfl⟩
        · rw [Finset.mem_singleton] at hb; subst hb
          exact ⟨a, (mem_neighborFinset H b a).mpr he.1.symm, Sym2.eq_swap⟩
      simp only [hex, ↓reduceDIte]
      exact hex.choose_spec.1
    · intro e₁ he₁ e₂ he₂ heq
      have hspec : ∀ e ∈ edgeCut H {v}, ∃ u ∈ H.neighborFinset v, s(v, u) = e := by
        intro e he
        rcases e with ⟨a, b⟩
        rw [mem_edgeCut] at he
        rcases he.2 with ⟨ha, hb⟩ | ⟨hb, ha⟩
        · rw [Finset.mem_singleton] at ha; subst ha
          exact ⟨b, (mem_neighborFinset H a b).mpr he.1, rfl⟩
        · rw [Finset.mem_singleton] at hb; subst hb
          exact ⟨a, (mem_neighborFinset H b a).mpr he.1.symm, Sym2.eq_swap⟩
      have h1 := hspec e₁ he₁
      have h2 := hspec e₂ he₂
      simp only [h1, h2, ↓reduceDIte] at heq
      rw [← h1.choose_spec.2, ← h2.choose_spec.2, heq]
    · intro u hu
      have hadj : H.Adj v u := (mem_neighborFinset H v u).mp hu
      have hmem : s(v, u) ∈ edgeCut H {v} :=
        mem_edgeCut.mpr ⟨hadj, Or.inl ⟨Finset.mem_singleton_self v,
          by simp [hadj.ne.symm]⟩⟩
      refine ⟨s(v, u), hmem, ?_⟩
      have hex : ∃ w ∈ H.neighborFinset v, s(v, w) = s(v, u) := ⟨u, hu, rfl⟩
      simp only [hex, ↓reduceDIte]
      have hpair := hex.choose_spec.2
      rcases Sym2.eq_iff.mp hpair with ⟨_, hwu⟩ | ⟨hvw, _⟩
      · exact hwu
      · exact (hadj.ne hvw).elim
  rw [h1, ← Set.ncard_coe_finset (H.neighborFinset v), coe_neighborFinset]

end Helpers

/-! ### Section 2: Robertson–Seymour Excluded Grid Theorem -/

section ExcludedGrid

/-- **Excluded Grid Treewidth Bound**: for every `r : ℕ`, there exists `W : ℕ` such that every
finite simple graph `G` with no `squareGridGraph r` minor has
`G.treewidth ≤ W`. -/
theorem exists_treewidth_bound_of_not_isMinor_squareGridGraph (r : ℕ) :
    ∃ W : ℕ, ∀ {V : Type} [Finite V] (G : SimpleGraph V),
      ¬ IsMinor (squareGridGraph r) G → G.treewidth ≤ W := by
  by_cases hr0 : r = 0
  · subst hr0
    refine ⟨0, fun {V} _ G hno ↦ (hno ?_).elim⟩
    refine (isMinor_iff _ _).mpr ⟨fun p ↦ Fin.elim0 p.1,
      (isMinorModel_iff _ _ _).mpr ⟨fun p ↦ Fin.elim0 p.1, fun p ↦ Fin.elim0 p.1,
        fun p ↦ Fin.elim0 p.1, fun p ↦ Fin.elim0 p.1⟩⟩
  have hr : 1 ≤ r := by omega
  let t : ℕ := max 2 (r * r)
  have ht2 : 2 ≤ t := le_max_left _ _
  have ht1 : 1 ≤ t := by omega
  have htr : r * r ≤ t := le_max_right _ _
  let R : ℕ := GridComb.combPathsNeeded r
  let L : ℕ := GridComb.combClustersNeeded r
  have hL1 : 1 ≤ L := GridComb.one_le_combClustersNeeded r
  let ℓ : ℕ := L + 1
  have hℓ2 : 2 ≤ ℓ := by omega
  have hℓ1 : 1 ≤ ℓ := by omega
  let C₀ : ℕ := 1200 * 2 ^ t
  have hC₀_ge : 2400 ≤ C₀ := by
    have : 2 ≤ 2 ^ t := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) ht1
    dsimp only [C₀]; omega
  let B_ov : ℕ := 16 * 2 ^ t + 1
  let D : ℕ := (2 * B_ov) ^ ℓ
  let Nmax : ℕ := mergeNMax t C₀ D
  have hNmax_pos : 1 ≤ Nmax := mergeNMax_pos t C₀ D
  let η : ℝ := disentangleCoeff t C₀ ℓ
  have hη_pos : 0 < η := disentangleCoeff_pos hℓ1
  let K_η : ℕ := Nat.ceil (1 / η) + 1
  have hK_η_pos : 1 ≤ K_η := by omega
  have hK_η_inv : 1 / (K_η : ℝ) ≤ η := by
    have h1 : 1 / η ≤ (Nat.ceil (1 / η) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (1 / η) : ℝ) ≤ (K_η : ℝ) := by
      dsimp only [K_η]; push_cast; linarith
    have hKpos : (0 : ℝ) < (K_η : ℝ) := by exact_mod_cast (by omega : 0 < K_η)
    rw [div_le_iff₀ hKpos]
    have h3 : (1 : ℝ) ≤ (K_η : ℝ) * η := by
      have := (div_le_iff₀ hη_pos).mp (h1.trans h2)
      linarith
    linarith
  let E_big : ℕ := 3 * ℓ + 4
  let A_stitch : ℕ :=
    (R + 2) * (12288 * C₀) ^ ℓ * K_η * (2048 * Nmax * C₀) * 2 ^ (3 * ℓ + 2)
  let A_deg : ℕ := 2 * 513 * 1024 * Nmax * C₀ * 2 ^ 4
  let A_big : ℕ := max A_stitch A_deg + 2 ^ 10
  obtain ⟨n, hn1, hn_pow⟩ := exists_nat_mul_pow_le_two_pow E_big A_big
  have hn10 : 10 ≤ n := by
    have h1 : 1 ≤ n ^ E_big := Nat.one_le_pow _ _ (by omega)
    have h2 : 2 ^ 10 ≤ A_big * n ^ E_big := by
      have hA : 2 ^ 10 ≤ A_big := by dsimp only [A_big]; omega
      calc 2 ^ 10 ≤ A_big := hA
        _ = A_big * 1 := (mul_one _).symm
        _ ≤ A_big * n ^ E_big := Nat.mul_le_mul_left A_big h1
    have h3 : 2 ^ 10 ≤ 2 ^ n := h2.trans hn_pow
    exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp h3
  have hn5_le : n + 5 ≤ 2 * n := by omega
  let k : ℕ := 2 ^ n
  have hk1 : 1 ≤ k := Nat.one_le_pow _ _ (by omega)
  have hlog : Nat.log 2 (4 * k) = n + 2 := by
    have h4k : 4 * k = 2 ^ (n + 2) := by
      dsimp only [k]; rw [pow_add]; ring
    rw [h4k, Nat.log_pow (by omega : 1 < 2)]
  let Δ_H : ℕ := 512 * (n + 5) ^ 2
  let Δ_cut : ℕ := 1024 * (n + 5) ^ 2
  have hΔ_H_pos : 1 ≤ Δ_H := by
    dsimp only [Δ_H]; exact Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have hΔ_cut_pos : 1 ≤ Δ_cut := by
    dsimp only [Δ_cut]; exact Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  let D_w : ℕ := Δ_cut * Nmax * C₀
  have hDw_pos : 1 ≤ D_w := by
    dsimp only [D_w]
    exact Nat.mul_pos (Nat.mul_pos hΔ_cut_pos hNmax_pos) (by omega)
  let w : ℕ := k / D_w
  -- Verify `Δ_H < w` and `4 ≤ w` from `A_deg * n ^ E_big ≤ 2 ^ n`.
  have hdeg_mul_le : (Δ_H + 1) * D_w ≤ k := by
    have hΔ1 : Δ_H + 1 ≤ 513 * (n + 5) ^ 2 := by
      dsimp only [Δ_H]
      have : 1 ≤ (n + 5) ^ 2 := Nat.one_le_pow _ _ (by omega)
      omega
    have hn4 : (n + 5) ^ 4 ≤ 2 ^ 4 * n ^ 4 := by
      calc (n + 5) ^ 4 ≤ (2 * n) ^ 4 := Nat.pow_le_pow_left hn5_le 4
        _ = 2 ^ 4 * n ^ 4 := by rw [mul_pow]
    have h4_le_E : n ^ 4 ≤ n ^ E_big := Nat.pow_le_pow_right hn1 (by dsimp only [E_big]; omega)
    calc (Δ_H + 1) * D_w
        ≤ (513 * (n + 5) ^ 2) * (1024 * (n + 5) ^ 2 * Nmax * C₀) :=
          Nat.mul_le_mul_right _ hΔ1
      _ = (513 * 1024 * Nmax * C₀) * (n + 5) ^ 4 := by ring
      _ ≤ (513 * 1024 * Nmax * C₀) * (2 ^ 4 * n ^ 4) := Nat.mul_le_mul_left _ hn4
      _ ≤ A_deg * n ^ 4 := by
          have : 513 * 1024 * Nmax * C₀ * 2 ^ 4 ≤ A_deg := by
            dsimp only [A_deg]
            have heq : 2 * 513 * 1024 * Nmax * C₀ * 2 ^ 4 =
                2 * (513 * 1024 * Nmax * C₀ * 2 ^ 4) := by ring
            rw [heq]; omega
          calc (513 * 1024 * Nmax * C₀) * (2 ^ 4 * n ^ 4)
              = (513 * 1024 * Nmax * C₀ * 2 ^ 4) * n ^ 4 := by ring
            _ ≤ A_deg * n ^ 4 := Nat.mul_le_mul_right _ this
      _ ≤ A_deg * n ^ E_big := Nat.mul_le_mul_left _ h4_le_E
      _ ≤ A_big * n ^ E_big := Nat.mul_le_mul_right _ (by
          dsimp only [A_big]; exact (le_max_right _ _).trans (Nat.le_add_right _ _))
      _ ≤ k := hn_pow
  have hΔH_lt_w : Δ_H < w := by
    have hle : Δ_H + 1 ≤ k / D_w := (Nat.le_div_iff_mul_le hDw_pos).mpr hdeg_mul_le
    dsimp only [w]; omega
  have hw4 : 4 ≤ w := by
    have : 4 ≤ Δ_H := by
      dsimp only [Δ_H]
      have : 1 ≤ (n + 5) ^ 2 := Nat.one_le_pow _ _ (by omega)
      omega
    omega
  have hk_le_two_Dw_w : k ≤ 2 * D_w * w := by
    have hlt : k < D_w * (w + 1) := by
      dsimp only [w]
      exact Nat.lt_mul_div_succ k hDw_pos
    calc k ≤ D_w * (w + 1) := hlt.le
      _ ≤ D_w * (w + w) := Nat.mul_le_mul_left D_w (by omega)
      _ = 2 * D_w * w := by ring
  -- Provide `W := 4 * k - 2`.
  refine ⟨4 * k - 2, fun {V} _ G hnoGrid ↦ ?_⟩
  by_contra htw_gt
  push Not at htw_gt
  -- Stage 0: Connected cut-matching sparsifier `H₀` on `C_sub ⊆ V`.
  obtain ⟨C_sub, H₀, T₀, hH₀_le, hH₀_conn, hT₀_card, hH₀_deg, hH₀_cut⟩ :=
    exists_connected_sparsifier_of_lt_treewidth hk1 htw_gt
  have hH₀_minor : IsMinor H₀ G := isMinor_of_le_induce hH₀_le
  have hnoGrid_H₀ : ¬ IsMinor (squareGridGraph r) H₀ :=
    fun h ↦ hnoGrid (h.trans hH₀_minor)
  have hnoKt_H₀ : ¬ IsMinor (completeGraph (Fin t)) H₀ :=
    fun h ↦ hnoGrid_H₀ ((GridComb.isMinor_rectGridGraph_completeGraph htr).trans h)
  classical
  let _ : Fintype C_sub := Fintype.ofFinite C_sub
  have hdeg_H₀ : ∀ v : C_sub, #(H₀.neighborFinset v) ≤ Δ_H := by
    intro v
    have h1 := hH₀_deg v
    rw [hlog] at h1
    have h2 : #(H₀.neighborFinset v) = (H₀.neighborSet v).ncard := by
      rw [← Set.ncard_coe_finset (H₀.neighborFinset v), coe_neighborFinset]
    simpa only [h2, Δ_H] using h1
  have hcut_v_lt : ∀ v : C_sub, #(edgeCut H₀ {v}) < w := by
    intro v
    rw [card_edgeCut_singleton_eq_ncard_neighborSet]
    have h1 := hH₀_deg v
    rw [hlog] at h1
    exact lt_of_le_of_lt h1 hΔH_lt_w
  have hTcut_H₀ : ∀ X : Finset C_sub,
      3 * min #(T₀ ∩ X) #(T₀ \ X) ≤ Δ_cut * #(edgeCut H₀ X) := by
    intro X
    have h1 := hH₀_cut X
    rw [hlog] at h1
    exact h1
  have hparam_merge : Δ_cut * Nmax * C₀ * w ≤ k := by
    simpa only [D_w, w] using Nat.mul_div_le k D_w
  have hk_large_cl : Δ_cut * (1200 * 2 ^ t) * w ≤ 3 * k := by
    have h1 : Δ_cut * C₀ * w ≤ Δ_cut * Nmax * C₀ * w := by
      have : Δ_cut * 1 * C₀ * w ≤ Δ_cut * Nmax * C₀ * w :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hNmax_pos))
      simpa only [mul_one] using this
    exact h1.trans (hparam_merge.trans (by omega))
  -- Stage 2: Good edge-well-linked cluster partition `π`.
  obtain ⟨π, hπ, hπ_props, hgood_ne, hsmall_sparse, hcomp_cut⟩ :=
    exists_goodClusterPartition (H := H₀) (t := t) (w := w) (Δ_cut := Δ_cut) (k := k)
      ht1 (by omega) hk1 hH₀_conn hnoKt_H₀ hT₀_card hcut_v_lt hTcut_H₀ hk_large_cl
  let α₀ : ℝ := 1 / (12 * (C₀ : ℝ) * Real.log (2 * ((C₀ * w : ℕ) : ℝ)))
  -- Stage 3: Long bounded-overlap cluster path with flows.
  have hdeg_pos : ∀ C ∈ π, 0 < degM H₀ C := fun C hC ↦
    Finset.card_pos.mpr
      (edgeCut_nonempty_of_connected hH₀_conn (hπ.1 C hC) (hπ_props C hC).2.2.2.2)
  obtain ⟨P_cl, stepF, hP_nd, hP_len, hP_good, hsteps, hoverlap⟩ :=
    exists_clusterPath_with_boundedFlows (H := H₀)
      (π := π) (T := T₀) (t := t) (C₀ := C₀) (D := D) (w := w) (Δ_cut := Δ_cut) (k := k)
      ht1 (by omega) hw4 (by omega) hπ hnoKt_H₀
      (fun C hC ↦ (hπ_props C hC).1) hdeg_pos
      (fun C hC ↦ (hπ_props C hC).2.2.1)
      hgood_ne hsmall_sparse hcomp_cut hT₀_card
      (fun C hC ↦ (hπ_props C hC).2.2.2.1)
      (fun C _ ↦ hTcut_H₀ C) hparam_merge
  -- Stage 4a: Disentangle into `ℓ` pairwise cluster-disjoint flows of value `≥ η * w`.
  obtain ⟨Q, U, F, hQ_inj, hQ_memπ, hU_sub, hU_disj, hQU_disj, hF⟩ :=
    exists_disjointClusterFlows_of_clusterPath (H := H₀)
      (π := π) (t := t) (C₀ := C₀) (ℓ := ℓ) (w := w) hℓ1 (by omega)
      P_cl stepF hP_nd hP_len hP_good hsteps hoverlap
  -- Quantitative bounds on `α₀` and `(α₀ / (2 * Δ_H)) ^ ℓ * (η * w)`.
  have hC₀w_ge : 4 ≤ 2 * (C₀ * w) := by
    have : 2 ≤ C₀ * w := by
      calc 2 ≤ 1 * 4 := by omega
        _ ≤ C₀ * w := Nat.mul_le_mul (by omega) hw4
    omega
  have hC₀w_le_k : 2 * (C₀ * w) ≤ 2 ^ (n + 1) := by
    have h1 : C₀ * w ≤ D_w * w :=
      Nat.mul_le_mul_right w (by
        have hdn : 1 ≤ Δ_cut * Nmax := Nat.mul_pos hΔ_cut_pos hNmax_pos
        dsimp only [D_w]
        calc C₀ = 1 * C₀ := (one_mul _).symm
          _ ≤ (Δ_cut * Nmax) * C₀ := Nat.mul_le_mul_right C₀ hdn)
    have h2 : C₀ * w ≤ k := h1.trans hparam_merge
    dsimp only [k] at h2
    rw [pow_succ']
    omega
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (2 * ((C₀ * w : ℕ) : ℝ)) := by
    have h4 : (4 : ℝ) ≤ 2 * ((C₀ * w : ℕ) : ℝ) := by exact_mod_cast hC₀w_ge
    have hexp : Real.exp 1 ≤ 2 * ((C₀ * w : ℕ) : ℝ) := by
      have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
        have := Real.add_one_le_exp (-1 / 2 : ℝ); linarith
      have h2 : Real.exp (1 / 2) ≤ 2 := by
        have hprod : Real.exp (1 / 2) * Real.exp (-1 / 2) = 1 := by
          rw [← Real.exp_add]; norm_num
        have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (1 / 2)).le
        linarith
      have h3 : Real.exp 1 ≤ 4 := by
        calc Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
              rw [← Real.exp_add]; norm_num
          _ ≤ 2 * 2 := mul_le_mul h2 h2 (Real.exp_pos _).le (by norm_num)
          _ = 4 := by norm_num
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (2 * ((C₀ * w : ℕ) : ℝ)) := Real.log_le_log (Real.exp_pos 1) hexp
  have hlog_le : Real.log (2 * ((C₀ * w : ℕ) : ℝ)) ≤ (n + 5 : ℝ) := by
    have hpos : (0 : ℝ) < 2 * ((C₀ * w : ℕ) : ℝ) := by
      have : (4 : ℝ) ≤ 2 * ((C₀ * w : ℕ) : ℝ) := by exact_mod_cast hC₀w_ge
      linarith
    have hle_pow : 2 * ((C₀ * w : ℕ) : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by exact_mod_cast hC₀w_le_k
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    calc Real.log (2 * ((C₀ * w : ℕ) : ℝ))
        ≤ Real.log ((2 : ℝ) ^ (n + 1)) := Real.log_le_log hpos hle_pow
      _ = ((n + 1 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (n + 1)
      _ ≤ ((n + 1 : ℕ) : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)
      _ ≤ (n + 5 : ℝ) := by push_cast; linarith
  have hα₀_pos : 0 < α₀ := by
    dsimp only [α₀]
    have hCpos : (0 : ℝ) < (C₀ : ℝ) := by exact_mod_cast (by omega : 0 < C₀)
    positivity
  have hα₀_le1 : α₀ ≤ 1 := by
    dsimp only [α₀]
    have hC1 : (1 : ℝ) ≤ (C₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ C₀)
    have hden : (1 : ℝ) ≤ 12 * (C₀ : ℝ) * Real.log (2 * ((C₀ * w : ℕ) : ℝ)) := by
      have h12C : (1 : ℝ) ≤ 12 * (C₀ : ℝ) := by linarith
      calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
        _ ≤ (12 * (C₀ : ℝ)) * Real.log (2 * ((C₀ * w : ℕ) : ℝ)) :=
          mul_le_mul h12C hlog_ge1 (by norm_num) (by linarith)
    exact div_le_one_of_le₀ hden (by linarith)
  have hW_pos : 0 < η * (w : ℝ) := by
    have hwpos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
    exact mul_pos hη_pos hwpos
  have hstitch_bound : (R : ℝ) + 2 ≤ (α₀ / (2 * (Δ_H : ℝ))) ^ ℓ * (η * (w : ℝ)) := by
    have hstep_lb : 1 / ((12288 * (C₀ : ℝ)) * ((n + 5 : ℝ) ^ 3)) ≤ α₀ / (2 * (Δ_H : ℝ)) := by
      dsimp only [α₀, Δ_H]
      have hCpos : (0 : ℝ) < (C₀ : ℝ) := by exact_mod_cast (by omega : 0 < C₀)
      have hn5pos : (0 : ℝ) < (n + 5 : ℝ) := by positivity
      have hden_le : 12 * (C₀ : ℝ) * Real.log (2 * ((C₀ * w : ℕ) : ℝ)) *
          (2 * ((512 * (n + 5) ^ 2 : ℕ) : ℝ)) ≤
          12288 * (C₀ : ℝ) * (n + 5 : ℝ) ^ 3 := by
        have hcast : ((512 * (n + 5) ^ 2 : ℕ) : ℝ) = 512 * (n + 5 : ℝ) ^ 2 := by push_cast; ring
        rw [hcast]
        have hmul := mul_le_mul_of_nonneg_left hlog_le
          (show (0 : ℝ) ≤ 12 * (C₀ : ℝ) * (2 * (512 * (n + 5 : ℝ) ^ 2)) by positivity)
        linarith
      rw [div_div]
      exact one_div_le_one_div_of_le (by positivity) hden_le
    have hpow_lb : 1 / (((12288 * C₀) ^ ℓ : ℕ) * ((n + 5 : ℝ) ^ (3 * ℓ))) ≤
        (α₀ / (2 * (Δ_H : ℝ))) ^ ℓ := by
      have h1 := pow_le_pow_left₀ (by positivity) hstep_lb ℓ
      have h2 : (1 / ((12288 * (C₀ : ℝ)) * (n + 5 : ℝ) ^ 3)) ^ ℓ =
          1 / (((12288 * C₀) ^ ℓ : ℕ) * ((n + 5 : ℝ) ^ (3 * ℓ))) := by
        rw [one_div_pow, mul_pow, ← pow_mul]
        congr 1; push_cast; ring
      rwa [h2] at h1
    have hw_lb : (k : ℝ) / ((2048 * Nmax * C₀ : ℕ) * ((n + 5 : ℝ) ^ 2)) ≤ (w : ℝ) := by
      have hkr : (k : ℝ) ≤ (2 * D_w : ℕ) * (w : ℝ) := by exact_mod_cast hk_le_two_Dw_w
      have hden_eq : ((2 * D_w : ℕ) : ℝ) =
          ((2048 * Nmax * C₀ : ℕ) : ℝ) * ((n + 5 : ℝ) ^ 2) := by
        dsimp only [D_w, Δ_cut]; push_cast; ring
      rw [hden_eq] at hkr
      have hpos_den : (0 : ℝ) < ((2048 * Nmax * C₀ : ℕ) : ℝ) * ((n + 5 : ℝ) ^ 2) := by
        have : (0 : ℝ) < ((2048 * Nmax * C₀ : ℕ) : ℝ) := by
          exact_mod_cast (show 0 < 2048 * Nmax * C₀ by positivity)
        positivity
      exact (div_le_iff₀ hpos_den).mpr (by linarith)
    have hmain_nat :
        (R + 2) * (12288 * C₀) ^ ℓ * K_η * (2048 * Nmax * C₀) * (n + 5) ^ (3 * ℓ + 2) ≤ k := by
      have hpow_n5 : (n + 5) ^ (3 * ℓ + 2) ≤ 2 ^ (3 * ℓ + 2) * n ^ (3 * ℓ + 2) := by
        calc (n + 5) ^ (3 * ℓ + 2) ≤ (2 * n) ^ (3 * ℓ + 2) := Nat.pow_le_pow_left hn5_le _
          _ = 2 ^ (3 * ℓ + 2) * n ^ (3 * ℓ + 2) := by rw [mul_pow]
      have hexp_le : n ^ (3 * ℓ + 2) ≤ n ^ E_big :=
        Nat.pow_le_pow_right hn1 (by dsimp only [E_big]; omega)
      calc (R + 2) * (12288 * C₀) ^ ℓ * K_η * (2048 * Nmax * C₀) * (n + 5) ^ (3 * ℓ + 2)
          ≤ (R + 2) * (12288 * C₀) ^ ℓ * K_η * (2048 * Nmax * C₀) *
              (2 ^ (3 * ℓ + 2) * n ^ (3 * ℓ + 2)) := Nat.mul_le_mul_left _ hpow_n5
        _ = A_stitch * n ^ (3 * ℓ + 2) := by dsimp only [A_stitch]; ring
        _ ≤ A_stitch * n ^ E_big := Nat.mul_le_mul_left _ hexp_le
        _ ≤ A_big * n ^ E_big := Nat.mul_le_mul_right _ (by
            dsimp only [A_big]; exact (le_max_left _ _).trans (Nat.le_add_right _ _))
        _ ≤ k := hn_pow
    have hmain_r : ((R : ℝ) + 2) *
        ((((12288 * C₀) ^ ℓ : ℕ) : ℝ) * (n + 5 : ℝ) ^ (3 * ℓ)) *
        (K_η : ℝ) *
        (((2048 * Nmax * C₀ : ℕ) : ℝ) * (n + 5 : ℝ) ^ 2) ≤ (k : ℝ) := by
      have hcast : (((R + 2) * (12288 * C₀) ^ ℓ * K_η * (2048 * Nmax * C₀) *
          (n + 5) ^ (3 * ℓ + 2) : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hmain_nat
      have heq : ((R : ℝ) + 2) *
          ((((12288 * C₀) ^ ℓ : ℕ) : ℝ) * (n + 5 : ℝ) ^ (3 * ℓ)) *
          (K_η : ℝ) *
          (((2048 * Nmax * C₀ : ℕ) : ℝ) * (n + 5 : ℝ) ^ 2) =
          (((R + 2) * (12288 * C₀) ^ ℓ * K_η * (2048 * Nmax * C₀) *
          (n + 5) ^ (3 * ℓ + 2) : ℕ) : ℝ) := by
        push_cast; rw [pow_add]; ring
      rwa [heq]
    have hprod_lb :
        (1 / ((((12288 * C₀) ^ ℓ : ℕ) : ℝ) * (n + 5 : ℝ) ^ (3 * ℓ))) *
        ((1 / (K_η : ℝ)) *
          ((k : ℝ) / (((2048 * Nmax * C₀ : ℕ) : ℝ) * (n + 5 : ℝ) ^ 2))) ≤
        (α₀ / (2 * (Δ_H : ℝ))) ^ ℓ * (η * (w : ℝ)) := by
      have hηw : (1 / (K_η : ℝ)) *
          ((k : ℝ) / (((2048 * Nmax * C₀ : ℕ) : ℝ) * (n + 5 : ℝ) ^ 2)) ≤ η * (w : ℝ) :=
        mul_le_mul hK_η_inv hw_lb (by positivity) hη_pos.le
      exact mul_le_mul hpow_lb hηw (by positivity) (by positivity)
    have hR_le : (R : ℝ) + 2 ≤
        (1 / ((((12288 * C₀) ^ ℓ : ℕ) : ℝ) * (n + 5 : ℝ) ^ (3 * ℓ))) *
        ((1 / (K_η : ℝ)) *
          ((k : ℝ) / (((2048 * Nmax * C₀ : ℕ) : ℝ) * (n + 5 : ℝ) ^ 2))) := by
      have hD1 : (0 : ℝ) < (((12288 * C₀) ^ ℓ : ℕ) : ℝ) * (n + 5 : ℝ) ^ (3 * ℓ) := by
        have : (0 : ℝ) < (((12288 * C₀) ^ ℓ : ℕ) : ℝ) := by
          exact_mod_cast (show 0 < (12288 * C₀) ^ ℓ by positivity)
        positivity
      have hD2 : (0 : ℝ) < (K_η : ℝ) := by exact_mod_cast (by omega : 0 < K_η)
      have hD3 : (0 : ℝ) < ((2048 * Nmax * C₀ : ℕ) : ℝ) * (n + 5 : ℝ) ^ 2 := by
        have : (0 : ℝ) < ((2048 * Nmax * C₀ : ℕ) : ℝ) := by
          exact_mod_cast (show 0 < 2048 * Nmax * C₀ by positivity)
        positivity
      have hfrac : ∀ (a b c d : ℝ),
          (1 / b) * ((1 / c) * (a / d)) = a / (b * c * d) := fun a b c d ↦ by
        simp only [div_eq_mul_inv, mul_inv]; ring
      rw [hfrac]
      rw [le_div_iff₀ (by positivity)]
      linarith
    exact hR_le.trans hprod_lb
  -- Stage 4b: Stitch `R` vertex-disjoint horizontal paths across `L = ℓ - 1` disjoint clusters.
  obtain ⟨C_cl, s_h, t_h, P_h, a_h, b_h, hC_disj, hC_conn, hP_path, hP_disj, hab, hord, hmem⟩ :=
    exists_orderedHorizontalPaths_of_disjointClusterFlows (H := H₀)
      (π := π) (ℓ := ℓ) (Δ := Δ_H) (R := R) (α₀ := α₀) (W := η * (w : ℝ))
      hℓ2 hH₀_conn hπ (fun C hC ↦ (hπ_props C hC).2.1) hα₀_pos hα₀_le1 hdeg_H₀ hΔ_H_pos
      hW_pos hQ_inj hQ_memπ hU_sub hU_disj hQU_disj
      (fun idx ↦ by
        obtain ⟨h1, h2, h3, h4⟩ := hF idx
        exact ⟨h1, h2, h3, fun pw hpw ↦
          ⟨(h4 pw hpw).1, (h4 pw hpw).2.1, (h4 pw hpw).2.2.2.2⟩⟩)
      hstitch_bound
  -- Stage 5: Extract `rectGridGraph r r` minor of `H₀`, contradicting `hnoGrid_H₀`.
  have hℓsub : ℓ - 1 = GridComb.combClustersNeeded r := by dsimp only [ℓ, L]; omega
  let eL : Fin (GridComb.combClustersNeeded r) ≃ Fin (ℓ - 1) := finCongr hℓsub.symm
  have hminor_H₀ : IsMinor (squareGridGraph r) H₀ :=
    GridComb.isMinor_rectGridGraph_of_orderedHorizontalPaths hr
      (C := fun j ↦ C_cl (eL j)) (s := s_h) (tEnd := t_h) P_h
      (fun i j ↦ a_h i (eL j)) (fun i j ↦ b_h i (eL j))
      (fun j₁ j₂ hne ↦ hC_disj (eL.injective.ne hne))
      (fun j ↦ hC_conn (eL j))
      hP_path hP_disj
      (fun i j ↦ hab i (eL j))
      (fun i j hj ↦ by
        have hj' : (eL j).1 + 1 < ℓ - 1 := by
          simp only [eL, finCongr_apply, Fin.val_cast]; omega
        have heq : (⟨(eL j).1 + 1, hj'⟩ : Fin (ℓ - 1)) = eL ⟨j.1 + 1, hj⟩ := by
          apply Fin.ext; simp only [eL, finCongr_apply, Fin.val_cast]
        simpa only [heq] using hord i (eL j) hj')
      (fun i j idx hidx ↦ hmem i (eL j) idx hidx)
  exact hnoGrid_H₀ hminor_H₀

end ExcludedGrid

end GridMinor

end Papers.arxiv_2407_07051.ExcludedGrid
