module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Krivelevich, Alan Lew, Peleg
   Michaeli, "Minimum degree conditions for graph rigidity", arXiv:2412.14364,
   https://arxiv.org/abs/2412.14364, DOI: https://doi.org/10.1112/blms.70279. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_14364.BipartiteAdjustment
public import Papers.arxiv_2412_14364.PseudocompleteColoring

/-!
# Strong Rigid Partitions for Graphs Close to Bipartite

This module proves Proposition 4.1 (`\label{prop:approx:close}`) of Krivelevich, Lew, and Michaeli,
*Minimum degree conditions for graph rigidity* (`arXiv:2412.14364`, Section 4.1) under standard Lean
axioms:

* `admitsStrongRigidPartition_of_isBetaCloseBipartite` (`\label{prop:approx:close}`): there exist
  constants $\beta > 0$, $c > 0$, and $n_0 \ge 2$ such that for all $n \ge n_0$ and
  $1 \le d \le c n / \log^2 n$, every $n$-vertex graph $G$ with $\delta(G) \ge (n + 2d)/2 - 1$
  that is $\beta$-close to being bipartite admits a strong $d$-rigid partition.

## Proof structure

1. For $d = 1$, `admitsStrongRigidPartition_one_of_minDegree_ge` handles the claim directly from
   connectivity.
2. For $d = d' + 1 \ge 2$, `exists_adjusted_bipartition_of_isBetaCloseBipartite` adjusts a witness
   bipartition to $(A', B')$ with $|B'| \le |A'|$, minimum cross-degree $\ge n / 4$, bounded
   low-cross-degree sets $A^*, B^*$, and $\delta(G[A']) \ge d'$.
3. Applying Lemma 4.3 (`exists_random_coloring_distribution`) on $G[A']$ with parameter $d'$ at
   failure threshold $\varepsilon = 1 / 4$, together with the uniform $d$-coloring on $B'$ and the
   union bounds of Claims 4.6 and 4.7 (`claim_close_common_neighbor_prob`,
   `claim_close_cross_neighbor_prob`), yields a joint realization whose merged classes
   $V_i = A_i \cup B_i$ form a strong $d$-rigid partition by
   `isStrongRigidPartition_union_of_close_events`.
-/

public section

open Finset MeasureTheory
open scoped ProbabilityTheory

namespace Papers.arxiv_2412_14364

private lemma log_ge_four_of_ge_thousand {n : ℕ} (hn : 1000 ≤ n) :
    (4 : ℝ) ≤ Real.log (n : ℝ) := by
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (1 / 2 : ℝ)).le
    rw [← Real.exp_add] at hmul
    norm_num at hmul
    linarith
  have hexp4 : Real.exp 4 ≤ (n : ℝ) := by
    have hpow : (Real.exp (1 / 2 : ℝ)) ^ 8 ≤ (2 : ℝ) ^ 8 :=
      pow_le_pow_left₀ (Real.exp_pos _).le hexp_half 8
    have h8 : Real.exp 4 = (Real.exp (1 / 2 : ℝ)) ^ 8 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hn_r : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith [show (2 : ℝ) ^ 8 = 256 by norm_num]
  exact (Real.le_log_iff_exp_le (by positivity)).mpr hexp4

private lemma exp_neg_div_ten_le_inv_pow_four {n d : ℕ} (hn : 1000 ≤ n) (hd1 : 1 ≤ d)
    (hd : (d : ℝ) ≤ (1 / 100 : ℝ) * (n : ℝ) / (Real.log (n : ℝ)) ^ 2) :
    Real.exp (-(n : ℝ) / (10 * (d : ℝ))) ≤ 1 / (n : ℝ) ^ 4 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  have hlog4 : (4 : ℝ) ≤ Real.log (n : ℝ) := log_ge_four_of_ge_thousand hn
  have h10d : 10 * (d : ℝ) ≤ (n : ℝ) / (10 * (Real.log (n : ℝ)) ^ 2) := by
    calc 10 * (d : ℝ)
        ≤ 10 * ((1 / 100 : ℝ) * (n : ℝ) / (Real.log (n : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hd (by norm_num)
      _ = (n : ℝ) / (10 * (Real.log (n : ℝ)) ^ 2) := by ring
  have hquot : 4 * Real.log (n : ℝ) ≤ (n : ℝ) / (10 * (d : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have hmul : 4 * Real.log (n : ℝ) * (10 * (d : ℝ)) ≤
        4 * Real.log (n : ℝ) * ((n : ℝ) / (10 * (Real.log (n : ℝ)) ^ 2)) :=
      mul_le_mul_of_nonneg_left h10d (by positivity)
    have hfrac : 4 * Real.log (n : ℝ) * ((n : ℝ) / (10 * (Real.log (n : ℝ)) ^ 2)) ≤ (n : ℝ) := by
      have hden_pos : (0 : ℝ) < 10 * (Real.log (n : ℝ)) ^ 2 := by positivity
      rw [show 4 * Real.log (n : ℝ) * ((n : ℝ) / (10 * (Real.log (n : ℝ)) ^ 2)) =
          (n : ℝ) * (4 * Real.log (n : ℝ) / (10 * (Real.log (n : ℝ)) ^ 2)) by ring]
      have hle1 : 4 * Real.log (n : ℝ) / (10 * (Real.log (n : ℝ)) ^ 2) ≤ 1 := by
        rw [div_le_one hden_pos]; nlinarith
      exact mul_le_of_le_one_right hn_pos.le hle1
    exact hmul.trans hfrac
  calc Real.exp (-(n : ℝ) / (10 * (d : ℝ)))
      ≤ Real.exp (Real.log (n : ℝ) * (-4 : ℝ)) :=
        Real.exp_le_exp.mpr (by
          linarith [show -(n : ℝ) / (10 * (d : ℝ)) = -((n : ℝ) / (10 * (d : ℝ))) by ring])
    _ = (n : ℝ) ^ (-4 : ℝ) := (Real.rpow_def_of_pos hn_pos (-4 : ℝ)).symm
    _ = 1 / (n : ℝ) ^ 4 := by
        rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn_pos.le,
          Real.rpow_natCast, one_div]

/-- **Proposition 4.1 (`\label{prop:approx:close}`):** there exist constants $\beta > 0$, $c > 0$,
and $n_0 \ge 2$ such that for all $n \ge n_0$ and $1 \le d \le c n / \log^2 n$, every $n$-vertex
graph $G$ with $\delta(G) \ge (n + 2d)/2 - 1$ that is $\beta$-close to being bipartite admits a
strong $d$-rigid partition. -/
theorem admitsStrongRigidPartition_of_isBetaCloseBipartite :
    ∃ β : ℝ, 0 < β ∧ ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, 2 ≤ n₀ ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ},
        n₀ ≤ Fintype.card V →
        1 ≤ d →
        (d : ℝ) ≤ c * (Fintype.card V : ℝ) / (Real.log (Fintype.card V : ℝ)) ^ 2 →
        ((Fintype.card V : ℝ) + 2 * (d : ℝ)) / 2 - 1 ≤ (G.minDegree : ℝ) →
        IsBetaCloseBipartite G β →
        AdmitsStrongRigidPartition G d := by
  obtain ⟨c_col, hc_col, hdist⟩ := exists_random_coloring_distribution
  obtain ⟨n_col, _, hcol⟩ := hdist (ε := 1 / 4) (by norm_num)
  let β : ℝ := 1 / 10 ^ 8
  have hβ_pos : 0 < β := by positivity
  obtain ⟨hβ_star, hβ_sum⟩ :=
    closeBetaStar_and_closeBetaOne_le (β := β) hβ_pos.le le_rfl
  let c : ℝ := min (c_col / 2) (1 / 100)
  have hc_pos : 0 < c := lt_min (by positivity) (by norm_num)
  let n₀ : ℕ := max (2 * n_col) 1000
  have hn₀_ge2 : 2 ≤ n₀ := le_trans (by norm_num) (le_max_right _ _)
  refine ⟨β, hβ_pos, c, hc_pos, n₀, hn₀_ge2, fun {V} _ _ G _ {d} hn₀ hd1 hdc hmin hclose ↦ ?_⟩
  set n := Fintype.card V
  have hn1000 : 1000 ≤ n := (le_max_right _ _).trans hn₀
  have hn2col : 2 * n_col ≤ n := (le_max_left _ _).trans hn₀
  have hn2 : 2 ≤ n := by omega
  have hmin_half : (n : ℝ) / 2 ≤ (G.minDegree : ℝ) := by
    have hd_r : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd1
    linarith
  rcases d with _ | _ | k₀
  · omega
  · exact admitsStrongRigidPartition_one_of_minDegree_ge G hn2 hmin_half
  · set d' := k₀ + 1
    -- Here `d = d' + 1 ≥ 2` definitionally!
    have hd'_ge1 : 1 ≤ d' := by omega
    have hlog4 : (4 : ℝ) ≤ Real.log (n : ℝ) := log_ge_four_of_ge_thousand hn1000
    have hd_100 : ((d' + 1 : ℕ) : ℝ) ≤ (1 / 100 : ℝ) * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
      refine hdc.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
      exact mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg n)
    have h20d : 20 * ((d' + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
      have hsq : (16 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
      have h1 : ((d' + 1 : ℕ) : ℝ) ≤ (1 / 100 : ℝ) * (n : ℝ) / 16 :=
        hd_100.trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) hsq)
      linarith
    have h12d : 12 * ((d' + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by linarith
    obtain ⟨A', B', hbip, hBA_card, ⟨_, hB'_card⟩, _, ⟨hdegA, hdegB⟩, ⟨_, hBstar_card⟩⟩ :=
      exists_adjusted_bipartition_of_isBetaCloseBipartite G hmin_half hclose
    have htot_card : A'.card + B'.card = n := hbip.card_add_card
    have hA'_ge_half : (n : ℝ) / 2 ≤ (A'.card : ℝ) := by
      have h2A : n ≤ 2 * A'.card := by omega
      have h2A_r : (n : ℝ) ≤ 2 * (A'.card : ℝ) := by exact_mod_cast h2A
      linarith
    have hA'_card_coe : Fintype.card ↥A' = A'.card := Fintype.card_coe A'
    have hn_col_A' : n_col ≤ Fintype.card ↥A' := by
      rw [hA'_card_coe]; omega
    have hmin_G' : d' ≤ (G.induce (A' : Set V)).minDegree := by
      simpa using minDegree_induce_ge_of_card_le G hbip hBA_card hmin
    have hd'_le_A' :
        (d' : ℝ) ≤ c_col * (Fintype.card ↥A' : ℝ) / (Real.log (Fintype.card ↥A' : ℝ)) ^ 2 := by
      rw [hA'_card_coe]
      have hA'_ge500 : (500 : ℝ) ≤ (A'.card : ℝ) := by
        have hn_r : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1000
        linarith
      have hlogA'_pos : 0 < Real.log (A'.card : ℝ) :=
        Real.log_pos (by linarith)
      have hA'_le_n : (A'.card : ℝ) ≤ (n : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_univ A')
      have hlog_le : Real.log (A'.card : ℝ) ≤ Real.log (n : ℝ) :=
        Real.log_le_log (by positivity) hA'_le_n
      have hsq_le : (Real.log (A'.card : ℝ)) ^ 2 ≤ (Real.log (n : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hlogA'_pos.le hlog_le 2
      have hc_le : c ≤ c_col / 2 := min_le_left _ _
      calc (d' : ℝ)
          ≤ ((d' + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ d'
        _ ≤ c * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := hdc
        _ ≤ (c_col / 2) * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hc_le (Nat.cast_nonneg n)) (sq_nonneg _)
        _ = c_col * ((n : ℝ) / 2) / (Real.log (n : ℝ)) ^ 2 := by ring
        _ ≤ c_col * (A'.card : ℝ) / (Real.log (n : ℝ)) ^ 2 :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hA'_ge_half hc_col.le) (sq_nonneg _)
        _ ≤ c_col * (A'.card : ℝ) / (Real.log (A'.card : ℝ)) ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hlogA'_pos) hsq_le
    obtain ⟨μ_A, hprob_A, ⟨V'_A, hV'_A_card, hV'_A_indep⟩, hpseudo_ge⟩ :=
      hcol (G.induce (A' : Set V)) hn_col_A' hd'_ge1 hmin_G' hd'_le_A'
    have hV'_A_ge : A'.card - ((d' + 1) - 1) ≤ V'_A.card := by
      simpa [hA'_card_coe] using hV'_A_card
    have hμ_A_disj : ∀ (i : Fin (d' + 1)) (S : Finset ↥A'), S ⊆ V'_A →
        μ_A.real {ω | Disjoint S (coloringOfAssign ω i)} ≤
          (1 - 1 / (2 * ((d' + 1 : ℕ) : ℝ))) ^ S.card := by
      intro i S hS
      refine measureReal_disjoint_le_of_iIndepSet (μ := μ_A) (V' := V'_A) (i := i)
        (p := 1 / (2 * ((d' + 1 : ℕ) : ℝ))) (fun v hv ↦ ?_) (hV'_A_indep i).2 hS
      have h1 : 1 / (2 * ((d' + 1 : ℕ) : ℝ)) ≤ 1 / (2 * (d' : ℝ)) := by
        refine one_div_le_one_div_of_le (by positivity) ?_
        have : (d' : ℝ) ≤ ((d' + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ d'
        linarith
      exact h1.trans ((hV'_A_indep i).1 v hv)
    let ν_B := uniformColMeasure ↥B' (d' + 1)
    let μ := μ_A.prod ν_B
    let E₀ : Set ((↥A' → Fin (d' + 1)) × (↥B' → Fin (d' + 1))) :=
      {p | ¬ IsPseudocompleteColoring (G.induce (A' : Set V)) (coloringOfAssign p.1)}
    let E₁ : Set ((↥A' → Fin (d' + 1)) × (↥B' → Fin (d' + 1))) :=
      {p | ¬ ∀ (i : Fin (d' + 1)), ∀ b₁ ∈ B' \ lowCrossDegSet G B' A' β,
        ∀ b₂ ∈ B' \ lowCrossDegSet G B' A' β,
          ∃ a ∈ (coloringOfAssign p.1 i).map ⟨Subtype.val, Subtype.val_injective⟩,
            G.Adj b₁ a ∧ G.Adj b₂ a}
    let E₂ : Set ((↥A' → Fin (d' + 1)) × (↥B' → Fin (d' + 1))) :=
      {p | ¬ ((∀ a ∈ A', ∀ j : Fin (d' + 1),
            ∃ b ∈ (coloringOfAssign p.2 j).map ⟨Subtype.val, Subtype.val_injective⟩ \
              lowCrossDegSet G B' A' β, G.Adj a b) ∧
          (∀ b ∈ B', ∀ i : Fin (d' + 1),
            ∃ a ∈ (coloringOfAssign p.1 i).map ⟨Subtype.val, Subtype.val_injective⟩,
              G.Adj b a))}
    have hE₀_le : μ.real E₀ ≤ 1 / 4 := by
      let S_bad : Set (↥(A' : Set V) → Fin (d' + 1)) :=
        {ω | ¬ IsPseudocompleteColoring (G.induce (A' : Set V)) (coloringOfAssign ω)}
      let S_good : Set (↥(A' : Set V) → Fin (d' + 1)) :=
        {ω | IsPseudocompleteColoring (G.induce (A' : Set V)) (coloringOfAssign ω)}
      have hprod_eq : E₀ = S_bad ×ˢ (Set.univ : Set (↥B' → Fin (d' + 1))) := by
        ext p; simp [E₀, S_bad]
      have heq_real : μ.real E₀ = μ_A.real S_bad := by
        rw [hprod_eq, MeasureTheory.measureReal_def, MeasureTheory.measureReal_def]
        dsimp only [μ]
        rw [Measure.prod_prod, MeasureTheory.measure_univ, mul_one]
      have hcompl : S_bad = S_goodᶜ := rfl
      rw [heq_real, hcompl, MeasureTheory.measureReal_compl MeasurableSet.of_discrete,
        MeasureTheory.probReal_univ]
      linarith
    have hexp10 : Real.exp (-(n : ℝ) / (10 * ((d' + 1 : ℕ) : ℝ))) ≤ 1 / (n : ℝ) ^ 4 :=
      exp_neg_div_ten_le_inv_pow_four hn1000 (by omega) hd_100
    have hexp8 : Real.exp (-(n : ℝ) / (8 * ((d' + 1 : ℕ) : ℝ))) ≤ 1 / (n : ℝ) ^ 4 := by
      refine (Real.exp_le_exp.mpr ?_).trans hexp10
      have hpos : (0 : ℝ) < ((d' + 1 : ℕ) : ℝ) := by positivity
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hle : (n : ℝ) / (10 * ((d' + 1 : ℕ) : ℝ)) ≤ (n : ℝ) / (8 * ((d' + 1 : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_left hn_nn (by positivity) (by linarith)
      linarith [show -(n : ℝ) / (8 * ((d' + 1 : ℕ) : ℝ)) =
          -((n : ℝ) / (8 * ((d' + 1 : ℕ) : ℝ))) by ring,
        show -(n : ℝ) / (10 * ((d' + 1 : ℕ) : ℝ)) =
          -((n : ℝ) / (10 * ((d' + 1 : ℕ) : ℝ))) by ring]
    have hexp5 : Real.exp (-(n : ℝ) / (5 * ((d' + 1 : ℕ) : ℝ))) ≤ 1 / (n : ℝ) ^ 4 := by
      refine (Real.exp_le_exp.mpr ?_).trans hexp10
      have hpos : (0 : ℝ) < ((d' + 1 : ℕ) : ℝ) := by positivity
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hle : (n : ℝ) / (10 * ((d' + 1 : ℕ) : ℝ)) ≤ (n : ℝ) / (5 * ((d' + 1 : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_left hn_nn (by positivity) (by linarith)
      linarith [show -(n : ℝ) / (5 * ((d' + 1 : ℕ) : ℝ)) =
          -((n : ℝ) / (5 * ((d' + 1 : ℕ) : ℝ))) by ring,
        show -(n : ℝ) / (10 * ((d' + 1 : ℕ) : ℝ)) =
          -((n : ℝ) / (10 * ((d' + 1 : ℕ) : ℝ))) by ring]
    have hn_r1000 : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1000
    have hd_le_n : ((d' + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by linarith
    have hE₁_le : μ.real E₁ ≤ 1 / 4 := by
      have hc1 := claim_close_common_neighbor_prob G hbip hB'_card hβ_sum h12d hV'_A_ge hμ_A_disj
      refine hc1.trans ?_
      calc ((d' + 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 * Real.exp (-(n : ℝ) / (8 * ((d' + 1 : ℕ) : ℝ)))
          ≤ (n : ℝ) * (n : ℝ) ^ 2 * (1 / (n : ℝ) ^ 4) := by
            refine mul_le_mul
              (mul_le_mul_of_nonneg_right hd_le_n (sq_nonneg _)) hexp8
              (Real.exp_pos _).le (by positivity)
        _ = 1 / (n : ℝ) := by field_simp [show (n : ℝ) ≠ 0 by positivity]
        _ ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hE₂_le : μ.real E₂ ≤ 1 / 4 := by
      have hc2 := claim_close_cross_neighbor_prob G hdegA hdegB hBstar_card hβ_star h20d
        hV'_A_ge hμ_A_disj
      refine hc2.trans ?_
      have hterm1 :
          ((d' + 1 : ℕ) : ℝ) * (n : ℝ) * Real.exp (-(n : ℝ) / (5 * ((d' + 1 : ℕ) : ℝ))) ≤
            (n : ℝ) * (n : ℝ) * (1 / (n : ℝ) ^ 4) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hd_le_n (Nat.cast_nonneg n)) hexp5
          (Real.exp_pos _).le (by positivity)
      have hterm2 :
          ((d' + 1 : ℕ) : ℝ) * (n : ℝ) * Real.exp (-(n : ℝ) / (10 * ((d' + 1 : ℕ) : ℝ))) ≤
            (n : ℝ) * (n : ℝ) * (1 / (n : ℝ) ^ 4) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hd_le_n (Nat.cast_nonneg n)) hexp10
          (Real.exp_pos _).le (by positivity)
      have hsum : 2 * ((n : ℝ) * (n : ℝ) * (1 / (n : ℝ) ^ 4)) = 2 / (n : ℝ) ^ 2 := by
        field_simp [show (n : ℝ) ≠ 0 by positivity]
      have h2div : 2 / (n : ℝ) ^ 2 ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      linarith
    have hunion_lt : μ.real (E₀ ∪ E₁ ∪ E₂) < 1 := by
      have hu1 := (MeasureTheory.measureReal_union_le (E₀ ∪ E₁) E₂ (μ := μ)).trans
        (add_le_add (MeasureTheory.measureReal_union_le E₀ E₁ (μ := μ)) le_rfl)
      linarith
    have hex_good : ∃ p : (↥A' → Fin (d' + 1)) × (↥B' → Fin (d' + 1)),
        p ∉ E₀ ∪ E₁ ∪ E₂ := by
      by_contra hall
      push Not at hall
      have heq : E₀ ∪ E₁ ∪ E₂ = Set.univ := Set.eq_univ_of_forall hall
      rw [heq, MeasureTheory.probReal_univ] at hunion_lt
      linarith
    obtain ⟨⟨ω_A, ω_B⟩, hgood⟩ := hex_good
    have hnot0 : ¬ (ω_A, ω_B) ∈ E₀ := fun h ↦ hgood (Or.inl (Or.inl h))
    have hnot1 : ¬ (ω_A, ω_B) ∈ E₁ := fun h ↦ hgood (Or.inl (Or.inr h))
    have hnot2 : ¬ (ω_A, ω_B) ∈ E₂ := fun h ↦ hgood (Or.inr h)
    dsimp only [E₀, E₁, E₂, Set.mem_ofPred_eq] at hnot0 hnot1 hnot2
    push Not at hnot0 hnot1 hnot2
    exact ⟨_, isStrongRigidPartition_union_of_close_events G hbip ω_A ω_B
      (lowCrossDegSet G B' A' β) hnot0 hnot1 hnot2⟩

end Papers.arxiv_2412_14364
