module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Sowa, Anand Srivastav, "A
   Constructive Winning Maker Strategy in the Maker-Breaker $C_4$-Game", arXiv:2405.04462,
   https://arxiv.org/abs/2405.04462, DOI: https://doi.org/10.37236/13003. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_04462.PartialMinDegree
public import Papers.arxiv_2405_04462.Threats
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dangerous Edges and Active Threats at a Stopping State

Analysis of dangerous edges, directly and indirectly deactivated edges, and active dangerous edges
at a stopping state of Maker's degree strategy in the Maker-Breaker $C_4$-game, from Sowa and
Srivastav, *A Constructive Winning Maker Strategy in the Maker-Breaker $C_4$-Game*
(`arXiv:2405.04462`), proved under standard Lean axioms.

## Main results

- `beta_ineq_of_gt_three_fifths`: the strict cubic inequality governing the threshold $\beta > 3/5$.
- `card_breaker_le_of_deg_le`: upper bound on Breaker's edge count from Maker's degree ceiling.
- `card_dangerousEdges_sdiff_ge`: lower bound on unclaimed dangerous edges from high-degree
  vertices in a $C_4$-free graph.
- `dangerousEdges_sdiff_directlyDeactivated_subset` and `card_dangerousEdges_sdiff_deactivated_ge`:
  decomposition and lower bound for dangerous edges outside the directly deactivated set.
- `double_count_indirectlyDeactivated` and `card_indirectlyDeactivated_bound`: double-counting
  identity and cardinality bound for indirectly deactivated dangerous edges.
- `lemma_dangerous_edges`: combined asymptotic bounds at a $C_4$-free stopping state, including
  the unweakened dangerous-edge lower bounds and the existence of an unclaimed active dangerous
  edge.

## Source correspondence

- `beta_ineq_of_gt_three_fifths`: cubic inequality (`C_4-Maker.tex:234-240`, `arXiv:2405.04462`).
- `lemma_dangerous_edges` and its supporting bounds: Lemma 2.7 `\label{lemma:dangerous edges}`
  (`C_4-Maker.tex:197-263`, `arXiv:2405.04462`).

## Formalization Notes

Under the unrestricted $(\delta n^{1/3})$-degree strategy, vertex degrees can reach
$\lceil \delta n^{1/3} \rceil$ rather than $\delta n^{1/3}$, introducing subleading ceiling terms
in parts (i) and (v) of `lemma_dangerous_edges`: the literal bound in (i) fails asymptotically
for every valid parameter tuple (`ErrataCounterexamples`), and the literal bound in (v) fails
asymptotically under valid standing parameters (`IncidenceCounterexample`). By contrast,
parts (ii) and (iv) hold unweakened for sufficiently large $n$ because
$\beta < 1 - \sqrt{c\delta}$ yields $\beta' \in (\beta, 1 - \sqrt{c\delta})$ whose quadratic
slack absorbs $|M|$ and the ceiling slack in $|B|$, repairing the missing $e \notin M$ check at
`C_4-Maker.tex:215`. Part (vi) is strengthened to guarantee an unclaimed active dangerous edge in
$D_a \setminus M$.
-/

public section

namespace Papers.arxiv_2405_04462

open SimpleGraph

/-! ### 1. Polynomial and Arithmetic Helpers -/

/-- For every `β ∈ (3 / 5, 1)`, the strict inequality
`(1 - β) ^ 2 < (β ^ 2 - (1 - β) ^ 2) * (1 - (1 - β) ^ 2)` holds. -/
theorem beta_ineq_of_gt_three_fifths {β : ℝ} (hβ0 : (6 : ℝ) / 10 < β) (hβ1 : β < 1) :
    (1 - β) ^ 2 < (β ^ 2 - (1 - β) ^ 2) * (1 - (1 - β) ^ 2) := by
  set x : ℝ := 1 - β
  have hx0 : 0 < x := by linarith
  have hx1 : x < 2 / 5 := by linarith
  have hFactor : 0 < 62 / 25 + 6 / 5 * x - 2 * x ^ 2 := by nlinarith
  have hId : (β ^ 2 - (1 - β) ^ 2) * (1 - (1 - β) ^ 2) - (1 - β) ^ 2 =
      1 / 125 + (2 / 5 - x) * (62 / 25 + 6 / 5 * x - 2 * x ^ 2) := by
    simp only [x]
    ring
  nlinarith

private theorem cast_div_two_le (a : ℕ) : ((a / 2 : ℕ) : ℝ) ≤ (a : ℝ) / 2 := by
  have h : (2 * (a / 2) : ℕ) ≤ a := Nat.mul_div_le a 2
  have hr : (2 : ℝ) * ((a / 2 : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast h
  linarith

private theorem cast_choose_two {k : ℕ} (hk : 1 ≤ k) :
    (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  have hnat : 2 * k.choose 2 = k * (k - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd]
  have hreal : (2 : ℝ) * (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
    have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) hk
    rw [← hsub]
    exact_mod_cast hnat
  linarith

private theorem tendsto_nat_rpow_neg {p : ℝ} (hp : 0 < p) :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-p)) Filter.atTop (nhds 0) :=
  (tendsto_rpow_neg_atTop hp).comp tendsto_natCast_atTop_atTop

/-! ### 2. Structural Bounds on Breaker Edges, Dangerous Edges, and Threats -/

/-- Upper bound on Breaker's edge count in terms of the bias cap `c * n ^ (2 / 3)` and Maker's
degree cap `⌈δ * n ^ (1 / 3)⌉₊`. -/
theorem card_breaker_le_of_deg_le {n q : ℕ} {c δ : ℝ} (hδ : 0 ≤ δ) (hc : 0 ≤ c)
    (hq : (q : ℝ) ≤ c * (n : ℝ) ^ ((2 : ℝ) / 3)) {M B : Finset (Sym2 (Fin n))}
    (hM : M ⊆ completeEdgeFinset n)
    (hDeg : ∀ v : Fin n, (edgeSetToGraph M).degree v ≤ ⌈δ * (n : ℝ) ^ ((1 : ℝ) / 3)⌉₊)
    (hBcard : B.card ≤ q * M.card) :
    (B.card : ℝ) ≤ (c * δ / 2) * (n : ℝ) ^ 2 + (c / 2) * (n : ℝ) ^ ((5 : ℝ) / 3) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hMempty : M = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      induction e using Sym2.ind with
      | _ u _ => exact Fin.elim0 u
    have hBzero : B.card = 0 := by
      rw [hMempty, Finset.card_empty, Nat.mul_zero] at hBcard
      exact Nat.le_zero.mp hBcard
    rw [hBzero, Nat.cast_zero]
    positivity
  · have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hMcard : M.card ≤ n * ⌈δ * (n : ℝ) ^ ((1 : ℝ) / 3)⌉₊ / 2 :=
      card_le_mul_div_two_of_forall_degree_le hM hDeg
    have hBnat : B.card ≤ q * (n * ⌈δ * (n : ℝ) ^ ((1 : ℝ) / 3)⌉₊ / 2) :=
      le_trans hBcard (Nat.mul_le_mul_left q hMcard)
    have hCeil : (⌈δ * (n : ℝ) ^ ((1 : ℝ) / 3)⌉₊ : ℝ) ≤ δ * (n : ℝ) ^ ((1 : ℝ) / 3) + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (by positivity))
    have hHalf : ((n * ⌈δ * (n : ℝ) ^ ((1 : ℝ) / 3)⌉₊ / 2 : ℕ) : ℝ) ≤
        (n : ℝ) * (δ * (n : ℝ) ^ ((1 : ℝ) / 3) + 1) / 2 := by
      calc
        ((n * ⌈δ * (n : ℝ) ^ ((1 : ℝ) / 3)⌉₊ / 2 : ℕ) : ℝ)
            ≤ ((n * ⌈δ * (n : ℝ) ^ ((1 : ℝ) / 3)⌉₊ : ℕ) : ℝ) / 2 := cast_div_two_le _
        _ = (n : ℝ) * (⌈δ * (n : ℝ) ^ ((1 : ℝ) / 3)⌉₊ : ℝ) / 2 := by push_cast; ring
        _ ≤ (n : ℝ) * (δ * (n : ℝ) ^ ((1 : ℝ) / 3) + 1) / 2 := by gcongr
    have hPow1 : (n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3) = (n : ℝ) := by
      rw [← Real.rpow_add hnPos]
      norm_num
    have hPow2 : (n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) = (n : ℝ) ^ ((5 : ℝ) / 3) := by
      rw [← Real.rpow_add_one (ne_of_gt hnPos)]
      norm_num
    calc
      (B.card : ℝ) ≤ ((q * (n * ⌈δ * (n : ℝ) ^ ((1 : ℝ) / 3)⌉₊ / 2) : ℕ) : ℝ) := by
            exact_mod_cast hBnat
      _ = (q : ℝ) * ((n * ⌈δ * (n : ℝ) ^ ((1 : ℝ) / 3)⌉₊ / 2 : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (c * (n : ℝ) ^ ((2 : ℝ) / 3)) * ((n : ℝ) * (δ * (n : ℝ) ^ ((1 : ℝ) / 3) + 1) / 2) := by
            gcongr
      _ = (c * δ / 2) * ((n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3)) * (n : ℝ) +
            (c / 2) * ((n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ)) := by ring
      _ = (c * δ / 2) * (n : ℝ) ^ 2 + (c / 2) * (n : ℝ) ^ ((5 : ℝ) / 3) := by
            rw [hPow1, hPow2]; ring

/-- In a $C_4$-free graph, every unclaimed edge joining two high-degree vertices is dangerous;
consequently, `(|X|).choose 2 ≤ |D \ M| + |M|`. -/
theorem card_dangerousEdges_sdiff_ge {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    {M : Finset (Sym2 (Fin n))} (hM : M ⊆ completeEdgeFinset n)
    (hFree : M ∉ c4WinningFamily n) :
    ((highDegSet n δ M).card).choose 2 ≤ (dangerousEdges n δ M \ M).card + M.card := by
  let X : Finset (Fin n) := highDegSet n δ M
  let E_X : Finset (Sym2 (Fin n)) :=
    ((⊤ : SimpleGraph X).edgeFinset).image (Sym2.map Subtype.val)
  have hEXcard : E_X.card = X.card.choose 2 := by
    rw [Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := X), Fintype.card_coe]
  have hSub : E_X \ M ⊆ dangerousEdges n δ M \ M := by
    intro e he
    rcases Finset.mem_sdiff.mp he with ⟨heEX, heNotM⟩
    rcases Finset.mem_image.mp heEX with ⟨e', he', rfl⟩
    induction e' using Sym2.ind with
    | _ u v =>
      rcases u with ⟨v₁, hv₁⟩
      rcases v with ⟨v₂, hv₂⟩
      have hneSub : (⟨v₁, hv₁⟩ : X) ≠ ⟨v₂, hv₂⟩ := by
        simpa [SimpleGraph.mem_edgeFinset] using he'
      have hv : v₁ ≠ v₂ := fun h ↦ hneSub (Subtype.ext h)
      have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Fin.pos v₁)
      have heComp : s(v₁, v₂) ∈ completeEdgeFinset n := mk_mem_completeEdgeFinset.mpr hv
      have hNotM : s(v₁, v₂) ∉ M := by simpa using heNotM
      have hDeg1 : δ * (n : ℝ) ^ ((1 : ℝ) / 3) ≤ ((edgeSetToGraph M).degree v₁ : ℝ) :=
        mem_highDegSet.mp hv₁
      have hDeg2 : δ * (n : ℝ) ^ ((1 : ℝ) / 3) ≤ ((edgeSetToGraph M).degree v₂ : ℝ) :=
        mem_highDegSet.mp hv₂
      have hCardEq := card_threats_eq_of_not_mem_c4 hM hFree hv
      have hCommon := card_inter_neighborFinset_le_one_of_not_mem_c4 hFree hv
      simp only [hNotM, ↓reduceIte, Nat.sub_zero] at hCardEq
      have hNatGe : (edgeSetToGraph M).degree v₁ * (edgeSetToGraph M).degree v₂ ≤
          (threats M s(v₁, v₂)).card + 1 := by omega
      have hRealGe : ((edgeSetToGraph M).degree v₁ : ℝ) * ((edgeSetToGraph M).degree v₂ : ℝ) ≤
          ((threats M s(v₁, v₂)).card : ℝ) + 1 := by exact_mod_cast hNatGe
      have hProd : (δ * (n : ℝ) ^ ((1 : ℝ) / 3)) * (δ * (n : ℝ) ^ ((1 : ℝ) / 3)) ≤
          ((edgeSetToGraph M).degree v₁ : ℝ) * ((edgeSetToGraph M).degree v₂ : ℝ) :=
        mul_le_mul hDeg1 hDeg2 (by positivity) (Nat.cast_nonneg _)
      have hPow : (n : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3) =
          (n : ℝ) ^ ((2 : ℝ) / 3) := by
        rw [← Real.rpow_add hnPos]
        norm_num
      have hThreatGe : δ ^ 2 * (n : ℝ) ^ ((2 : ℝ) / 3) - 1 ≤
          ((threats M s(v₁, v₂)).card : ℝ) := by
        have hEq : (δ * (n : ℝ) ^ ((1 : ℝ) / 3)) * (δ * (n : ℝ) ^ ((1 : ℝ) / 3)) =
            δ ^ 2 * (n : ℝ) ^ ((2 : ℝ) / 3) := by
          calc
            (δ * (n : ℝ) ^ ((1 : ℝ) / 3)) * (δ * (n : ℝ) ^ ((1 : ℝ) / 3))
                = δ ^ 2 * ((n : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3)) := by ring
            _ = δ ^ 2 * (n : ℝ) ^ ((2 : ℝ) / 3) := by rw [hPow]
        linarith
      exact Finset.mem_sdiff.mpr ⟨mem_dangerousEdges.mpr ⟨heComp, hThreatGe⟩, heNotM⟩
  have hCover : E_X ⊆ (E_X \ M) ∪ M := by
    intro e he
    by_cases hmem : e ∈ M
    · exact Finset.mem_union_right _ hmem
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he, hmem⟩)
  calc
    X.card.choose 2 = E_X.card := hEXcard.symm
    _ ≤ ((E_X \ M) ∪ M).card := Finset.card_le_card hCover
    _ ≤ (E_X \ M).card + M.card := Finset.card_union_le _ _
    _ ≤ (dangerousEdges n δ M \ M).card + M.card := by gcongr

/-- Every dangerous edge that is not directly deactivated is either indirectly deactivated or
active. -/
theorem dangerousEdges_sdiff_directlyDeactivated_subset (n : ℕ) (δ : ℝ) (q : ℕ)
    (M B : Finset (Sym2 (Fin n))) :
    dangerousEdges n δ M \ directlyDeactivated n δ M B ⊆
      indirectlyDeactivated n δ q M B ∪ activeDangerous n δ q M B := by
  intro e he
  rw [Finset.mem_sdiff, mem_directlyDeactivated] at he
  rcases he with ⟨heD, heNotDd⟩
  have heNotB : e ∉ B := fun hB ↦ heNotDd ⟨heD, hB⟩
  rw [Finset.mem_union, mem_indirectlyDeactivated, mem_activeDangerous]
  rcases le_or_gt (threats M e \ B).card q with hle | hgt
  · exact Or.inl ⟨heD, hle⟩
  · exact Or.inr ⟨heD, heNotB, hgt⟩

/-- Lower bound on the number of unclaimed dangerous edges that are not directly deactivated. -/
theorem card_dangerousEdges_sdiff_deactivated_ge {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    {M B : Finset (Sym2 (Fin n))} (hM : M ⊆ completeEdgeFinset n)
    (hFree : M ∉ c4WinningFamily n) :
    ((highDegSet n δ M).card).choose 2 ≤
      (dangerousEdges n δ M \ (directlyDeactivated n δ M B ∪ M)).card + B.card + M.card := by
  have hBase := card_dangerousEdges_sdiff_ge hδ hM hFree
  have hSub : dangerousEdges n δ M \ M ⊆
      (dangerousEdges n δ M \ (directlyDeactivated n δ M B ∪ M)) ∪
        directlyDeactivated n δ M B := by
    intro e he
    rcases Finset.mem_sdiff.mp he with ⟨heD, heNotM⟩
    by_cases heDd : e ∈ directlyDeactivated n δ M B
    · exact Finset.mem_union_right _ heDd
    · exact Finset.mem_union_left _
        (Finset.mem_sdiff.mpr ⟨heD, fun h ↦ (Finset.mem_union.mp h).elim heDd heNotM⟩)
  have hDdLeB : (directlyDeactivated n δ M B).card ≤ B.card :=
    Finset.card_le_card (fun _ h ↦ (mem_directlyDeactivated.mp h).2)
  have hSdiffLe : (dangerousEdges n δ M \ M).card ≤
      (dangerousEdges n δ M \ (directlyDeactivated n δ M B ∪ M)).card + B.card := by
    calc
      (dangerousEdges n δ M \ M).card
          ≤ ((dangerousEdges n δ M \ (directlyDeactivated n δ M B ∪ M)) ∪
              directlyDeactivated n δ M B).card := Finset.card_le_card hSub
      _ ≤ (dangerousEdges n δ M \ (directlyDeactivated n δ M B ∪ M)).card +
            (directlyDeactivated n δ M B).card := Finset.card_union_le _ _
      _ ≤ (dangerousEdges n δ M \ (directlyDeactivated n δ M B ∪ M)).card + B.card :=
            Nat.add_le_add_left hDdLeB _
  omega

/-- Double-counting identity between indirectly deactivated dangerous edges and their Breaker
threats, using symmetry of the threat relation. -/
theorem double_count_indirectlyDeactivated (n : ℕ) (δ : ℝ) (q : ℕ)
    {M B : Finset (Sym2 (Fin n))} (hB : B ⊆ completeEdgeFinset n) :
    ∑ e ∈ indirectlyDeactivated n δ q M B, (threats M e ∩ B).card =
      ∑ b ∈ B, (threats M b ∩ indirectlyDeactivated n δ q M B).card := by
  classical
  let Di := indirectlyDeactivated n δ q M B
  have hLHS : ∑ e ∈ Di, (threats M e ∩ B).card =
      ∑ e ∈ Di, ∑ b ∈ B, if b ∈ threats M e then 1 else 0 := by
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
  have hRHS : ∑ b ∈ B, (threats M b ∩ Di).card =
      ∑ b ∈ B, ∑ e ∈ Di, if e ∈ threats M b then 1 else 0 := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
  rw [hLHS, hRHS, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b hb ↦ Finset.sum_congr rfl fun e he ↦ ?_
  have heComp : e ∈ completeEdgeFinset n :=
    (mem_dangerousEdges.mp (mem_indirectlyDeactivated.mp he).1).1
  have hbComp : b ∈ completeEdgeFinset n := hB hb
  simp only [mem_threats_symm heComp hbComp]

/-- Double-counting inequality relating the number of indirectly deactivated dangerous edges to
Breaker's edge count and Maker's maximum degree `D`. -/
theorem card_indirectlyDeactivated_bound {n q : ℕ} {c δ : ℝ}
    (hq : (q : ℝ) ≤ c * (n : ℝ) ^ ((2 : ℝ) / 3)) {D : ℕ}
    {M B : Finset (Sym2 (Fin n))} (hB : B ⊆ completeEdgeFinset n)
    (hDeg : ∀ v : Fin n, (edgeSetToGraph M).degree v ≤ D) :
    ((indirectlyDeactivated n δ q M B).card : ℝ) *
        ((δ ^ 2 - c) * (n : ℝ) ^ ((2 : ℝ) / 3) - 1) ≤
      (B.card : ℝ) * (D : ℝ) ^ 2 := by
  let Di := indirectlyDeactivated n δ q M B
  have hTerm : ∀ e ∈ Di,
      (δ ^ 2 - c) * (n : ℝ) ^ ((2 : ℝ) / 3) - 1 ≤ ((threats M e ∩ B).card : ℝ) := by
    intro e he
    rcases mem_indirectlyDeactivated.mp he with ⟨heD, heSdiff⟩
    have hDanger : δ ^ 2 * (n : ℝ) ^ ((2 : ℝ) / 3) - 1 ≤ ((threats M e).card : ℝ) :=
      (mem_dangerousEdges.mp heD).2
    have hSplitNat : (threats M e ∩ B).card + (threats M e \ B).card = (threats M e).card :=
      Finset.card_inter_add_card_sdiff (threats M e) B
    have hSplitReal : ((threats M e ∩ B).card : ℝ) + ((threats M e \ B).card : ℝ) =
        ((threats M e).card : ℝ) := by exact_mod_cast hSplitNat
    have hSdiffReal : ((threats M e \ B).card : ℝ) ≤ (q : ℝ) := by exact_mod_cast heSdiff
    linarith
  have hUpper : ∀ b ∈ B, ((threats M b ∩ Di).card : ℝ) ≤ (D : ℝ) ^ 2 := by
    intro b _
    have hNat : (threats M b ∩ Di).card ≤ D ^ 2 :=
      (Finset.card_le_card Finset.inter_subset_left).trans
        (card_threats_le_sq_of_forall_degree_le hDeg b)
    exact_mod_cast hNat
  calc
    (Di.card : ℝ) * ((δ ^ 2 - c) * (n : ℝ) ^ ((2 : ℝ) / 3) - 1)
        = ∑ _e ∈ Di, ((δ ^ 2 - c) * (n : ℝ) ^ ((2 : ℝ) / 3) - 1) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ e ∈ Di, ((threats M e ∩ B).card : ℝ) := Finset.sum_le_sum hTerm
    _ = ((∑ e ∈ Di, (threats M e ∩ B).card : ℕ) : ℝ) := by push_cast; rfl
    _ = ((∑ b ∈ B, (threats M b ∩ Di).card : ℕ) : ℝ) := by
          rw [double_count_indirectlyDeactivated n δ q hB]
    _ = ∑ b ∈ B, ((threats M b ∩ Di).card : ℝ) := by push_cast; rfl
    _ ≤ ∑ _b ∈ B, (D : ℝ) ^ 2 := Finset.sum_le_sum hUpper
    _ = (B.card : ℝ) * (D : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]

/-! ### 3. Combined Stopping-State Analysis -/

private theorem rpow_neg_third_mul_sq {x : ℝ} (hx : 0 < x) :
    x ^ (-(1 : ℝ) / 3) * x ^ 2 = x ^ ((5 : ℝ) / 3) := by
  have h : x ^ (-(1 : ℝ) / 3) * x ^ (2 : ℝ) = x ^ ((5 : ℝ) / 3) := by
    rw [← Real.rpow_add hx]
    norm_num
  simpa [Real.rpow_two] using h

private theorem rpow_neg_two_thirds_mul_sq {x : ℝ} (hx : 0 < x) :
    x ^ (-(2 : ℝ) / 3) * x ^ 2 = x * x ^ ((1 : ℝ) / 3) := by
  have h : x ^ (-(2 : ℝ) / 3) * x ^ (2 : ℝ) = x ^ (1 : ℝ) * x ^ ((1 : ℝ) / 3) := by
    rw [← Real.rpow_add hx, ← Real.rpow_add hx]
    norm_num
  simpa [Real.rpow_two, Real.rpow_one] using h

private theorem rpow_neg_one_mul_sq {x : ℝ} (hx : 0 < x) :
    x ^ (-(1 : ℝ)) * x ^ 2 = x := by
  have h : x ^ (-(1 : ℝ)) * x ^ (2 : ℝ) = x := by
    rw [← Real.rpow_add hx]
    norm_num
  simpa [Real.rpow_two] using h

private theorem rpow_neg_two_thirds_mul_two_thirds {x : ℝ} (hx : 0 < x) :
    x ^ (-(2 : ℝ) / 3) * x ^ ((2 : ℝ) / 3) = 1 := by
  rw [← Real.rpow_add hx]
  norm_num

private theorem rpow_neg_third_mul_third {x : ℝ} (hx : 0 < x) :
    x ^ (-(1 : ℝ) / 3) * x ^ ((1 : ℝ) / 3) = 1 := by
  rw [← Real.rpow_add hx]
  norm_num

/-- At any $C_4$-free stopping state of Maker's `δ * n ^ (1 / 3)`-degree strategy for sufficiently
large `n`, Breaker's edge count, the dangerous edges, the indirectly deactivated edges, and the
unclaimed active dangerous edges satisfy all six structural bounds, culminating in the
nonemptiness of `activeDangerous n δ q M B \ M`. -/
theorem lemma_dangerous_edges {c δ β : ℝ} (hc0 : 0 < c) (hδ : 1 < δ)
    (hcδ : c * δ < (16 : ℝ) / 100) (hβ0 : (6 : ℝ) / 10 < β)
    (hβ1 : β < 1 - Real.sqrt (c * δ)) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ q : ℕ, (q : ℝ) ≤ c * (n : ℝ) ^ ((2 : ℝ) / 3) →
      ∀ M B : Finset (Sym2 (Fin n)),
        M ⊆ completeEdgeFinset n →
        B ⊆ completeEdgeFinset n →
        Disjoint M B →
        (∀ v : Fin n, (edgeSetToGraph M).degree v ≤ ⌈δ * (n : ℝ) ^ ((1 : ℝ) / 3)⌉₊) →
        B.card ≤ q * M.card →
        (∀ e ∈ completeEdgeFinset n \ (M ∪ B),
          ¬ IsDegStrategyMove n (δ * (n : ℝ) ^ ((1 : ℝ) / 3)) M B e) →
        M ∉ c4WinningFamily n →
        (B.card : ℝ) ≤ (c * δ / 2) * (n : ℝ) ^ 2 + (c / 2) * (n : ℝ) ^ ((5 : ℝ) / 3) ∧
        β * (n : ℝ) * (β * (n : ℝ) - 1) / 2 ≤ ((dangerousEdges n δ M).card : ℝ) ∧
        dangerousEdges n δ M \ directlyDeactivated n δ M B ⊆
          indirectlyDeactivated n δ q M B ∪ activeDangerous n δ q M B ∧
        β * (n : ℝ) * (β * (n : ℝ) - 1) / 2 - (c * δ / 2) * (n : ℝ) ^ 2 ≤
          ((dangerousEdges n δ M \ directlyDeactivated n δ M B).card : ℝ) ∧
        ((indirectlyDeactivated n δ q M B).card : ℝ) *
            ((δ ^ 2 - c) * (n : ℝ) ^ ((2 : ℝ) / 3) - 1) ≤
          (B.card : ℝ) * (⌈δ * (n : ℝ) ^ ((1 : ℝ) / 3)⌉₊ : ℝ) ^ 2 ∧
        (activeDangerous n δ q M B \ M).Nonempty := by
  have hδ0 : 0 < δ := by linarith
  have hcδ0 : 0 < c * δ := mul_pos hc0 hδ0
  have hSqrtPos : 0 < Real.sqrt (c * δ) := Real.sqrt_pos.mpr hcδ0
  have hβ_lt1 : β < 1 := by linarith
  let β' : ℝ := (β + (1 - Real.sqrt (c * δ))) / 2
  have hβ_lt_β' : β < β' := by dsimp [β']; linarith
  have hβ'_lt : β' < 1 - Real.sqrt (c * δ) := by dsimp [β']; linarith
  have hβ'_lt1 : β' < 1 := by linarith
  have hcδ_lt' : c * δ < (1 - β') ^ 2 := by
    have hlt : Real.sqrt (c * δ) < 1 - β' := by linarith
    have hsq := sq_lt_sq' (by linarith) hlt
    rwa [Real.sq_sqrt (le_of_lt hcδ0)] at hsq
  have hcδ_lt : c * δ < (1 - β) ^ 2 := by
    have hlt : Real.sqrt (c * δ) < 1 - β := by linarith
    have hsq := sq_lt_sq' (by linarith) hlt
    rwa [Real.sq_sqrt (le_of_lt hcδ0)] at hsq
  have hβ_ineq : (1 - β) ^ 2 < (β ^ 2 - (1 - β) ^ 2) * (1 - (1 - β) ^ 2) :=
    beta_ineq_of_gt_three_fifths hβ0 hβ_lt1
  have hδ2_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ0
  have hc_lt_δ2 : c < δ ^ 2 := by nlinarith
  have hc_div_lt : c / δ ^ 2 < c * δ := by
    rw [div_lt_iff₀ hδ2_pos]
    have h1 : 1 < δ ^ 3 := by nlinarith
    nlinarith
  have hMainGap : (c * δ / 2) * δ ^ 2 < ((β ^ 2 - c * δ) / 2) * (δ ^ 2 - c) := by
    have h1 : 0 < β ^ 2 - (1 - β) ^ 2 := by nlinarith
    have h2 : 0 < 1 - (1 - β) ^ 2 := by nlinarith
    have h3 : β ^ 2 - (1 - β) ^ 2 < β ^ 2 - c * δ := by linarith
    have h4 : 1 - (1 - β) ^ 2 < 1 - c / δ ^ 2 := by linarith
    have hProd : (β ^ 2 - (1 - β) ^ 2) * (1 - (1 - β) ^ 2) <
        (β ^ 2 - c * δ) * (1 - c / δ ^ 2) :=
      mul_lt_mul h3 (le_of_lt h4) h2 (by linarith)
    have hStrict : c * δ < (β ^ 2 - c * δ) * (1 - c / δ ^ 2) := by linarith
    have hEq : (β ^ 2 - c * δ) * (1 - c / δ ^ 2) * (δ ^ 2 / 2) =
        ((β ^ 2 - c * δ) / 2) * (δ ^ 2 - c) := by
      field_simp
    have hMul := mul_lt_mul_of_pos_right hStrict (show 0 < δ ^ 2 / 2 by positivity)
    linarith
  let t1 : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-(1 : ℝ) / 3)
  let t2 : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-(2 : ℝ) / 3)
  let t3 : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-(1 : ℝ))
  have ht1 : Filter.Tendsto t1 Filter.atTop (nhds 0) := by
    simpa [t1, neg_div] using tendsto_nat_rpow_neg (p := (1 : ℝ) / 3) (by norm_num)
  have ht2 : Filter.Tendsto t2 Filter.atTop (nhds 0) := by
    simpa [t2, neg_div] using tendsto_nat_rpow_neg (p := (2 : ℝ) / 3) (by norm_num)
  have ht3 : Filter.Tendsto t3 Filter.atTop (nhds 0) := tendsto_nat_rpow_neg zero_lt_one
  let pmdDiff : ℕ → ℝ := fun n ↦
    ((1 - β') ^ 2 / 2 - ((1 - β') / 2) * t3 n - ((1 - β') * δ / 2) * t2 n) -
      (c * δ / 2 + (c / 2) * t1 n)
  have hPmdTend : Filter.Tendsto pmdDiff Filter.atTop (nhds ((1 - β') ^ 2 / 2 - c * δ / 2)) := by
    have h1 := (tendsto_const_nhds (x := (1 - β') ^ 2 / 2)).sub (ht3.const_mul ((1 - β') / 2))
    have h2 := h1.sub (ht2.const_mul ((1 - β') * δ / 2))
    have h3 := (tendsto_const_nhds (x := c * δ / 2)).add (ht1.const_mul (c / 2))
    simpa [pmdDiff] using h2.sub h3
  have hEvPmd : ∀ᶠ n : ℕ in Filter.atTop, 0 < pmdDiff n :=
    hPmdTend.eventually (lt_mem_nhds (by linarith only [hcδ_lt']))
  let slackDiff : ℕ → ℝ := fun n ↦
    (β' ^ 2 - β ^ 2) / 2 - (c / 2) * t1 n - (δ / 2) * t2 n - ((β' - β + 1) / 2) * t3 n
  have hSlackTend : Filter.Tendsto slackDiff Filter.atTop (nhds ((β' ^ 2 - β ^ 2) / 2)) := by
    have h1 := (tendsto_const_nhds (x := (β' ^ 2 - β ^ 2) / 2)).sub (ht1.const_mul (c / 2))
    have h2 := (h1.sub (ht2.const_mul (δ / 2))).sub (ht3.const_mul ((β' - β + 1) / 2))
    simpa [slackDiff] using h2
  have hEvSlack : ∀ᶠ n : ℕ in Filter.atTop, 0 < slackDiff n :=
    hSlackTend.eventually (lt_mem_nhds (by nlinarith only [hβ0, hβ_lt_β']))
  let A : ℕ → ℝ := fun n ↦
    β ^ 2 / 2 - c * δ / 2 - (c / 2) * t1 n - (δ / 2) * t2 n - ((β + 1) / 2) * t3 n
  let F : ℕ → ℝ := fun n ↦ (δ ^ 2 - c) - t2 n
  let Bub : ℕ → ℝ := fun n ↦ c * δ / 2 + (c / 2) * t1 n
  let Dub : ℕ → ℝ := fun n ↦ (δ + t1 n) ^ 2
  have hAtend : Filter.Tendsto A Filter.atTop (nhds ((β ^ 2 - c * δ) / 2)) := by
    have h1 := (tendsto_const_nhds (x := β ^ 2 / 2 - c * δ / 2)).sub (ht1.const_mul (c / 2))
    have h2 := (h1.sub (ht2.const_mul (δ / 2))).sub (ht3.const_mul ((β + 1) / 2))
    simpa [A, sub_div] using h2
  have hFtend : Filter.Tendsto F Filter.atTop (nhds (δ ^ 2 - c)) := by
    simpa [F] using (tendsto_const_nhds.sub ht2)
  have hBtend : Filter.Tendsto Bub Filter.atTop (nhds (c * δ / 2)) := by
    simpa [Bub] using (tendsto_const_nhds.add (ht1.const_mul (c / 2)))
  have hDtend : Filter.Tendsto Dub Filter.atTop (nhds (δ ^ 2)) := by
    simpa [Dub] using (tendsto_const_nhds.add ht1).pow 2
  have hEvA : ∀ᶠ n : ℕ in Filter.atTop, 0 < A n :=
    hAtend.eventually (lt_mem_nhds (by nlinarith))
  have hEvF : ∀ᶠ n : ℕ in Filter.atTop, 0 < F n :=
    hFtend.eventually (lt_mem_nhds (by linarith))
  have hEvGap : ∀ᶠ n : ℕ in Filter.atTop, 0 < A n * F n - Bub n * Dub n :=
    ((hAtend.mul hFtend).sub (hBtend.mul hDtend)).eventually (lt_mem_nhds (by linarith))
  rw [← Filter.eventually_atTop]
  filter_upwards [Filter.eventually_ge_atTop 2, hEvPmd, hEvSlack, hEvA, hEvF, hEvGap] with
    n hn2 hPmd hSlack hApos hFpos hGap q hq M B hM hB _hDisj hDeg hBcard hStop hFree
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hPart1 : (B.card : ℝ) ≤ (c * δ / 2) * (n : ℝ) ^ 2 + (c / 2) * (n : ℝ) ^ ((5 : ℝ) / 3) :=
    card_breaker_le_of_deg_le (le_of_lt hδ0) (le_of_lt hc0) hq hM hDeg hBcard
  have hBbound : (B.card : ℝ) <
      ((1 - β') * (n : ℝ) / 2) * ((1 - β') * (n : ℝ) - 1 - δ * (n : ℝ) ^ ((1 : ℝ) / 3)) := by
    have hExpL : (c * δ / 2 + (c / 2) * t1 n) * (n : ℝ) ^ 2 =
        (c * δ / 2) * (n : ℝ) ^ 2 + (c / 2) * (n : ℝ) ^ ((5 : ℝ) / 3) := by
      dsimp only [t1]
      calc
        (c * δ / 2 + (c / 2) * (n : ℝ) ^ (-(1 : ℝ) / 3)) * (n : ℝ) ^ 2
            = (c * δ / 2) * (n : ℝ) ^ 2 +
              (c / 2) * ((n : ℝ) ^ (-(1 : ℝ) / 3) * (n : ℝ) ^ 2) := by ring
        _ = (c * δ / 2) * (n : ℝ) ^ 2 + (c / 2) * (n : ℝ) ^ ((5 : ℝ) / 3) := by
              rw [rpow_neg_third_mul_sq hnPos]
    have hExpR : ((1 - β') ^ 2 / 2 - ((1 - β') / 2) * t3 n - ((1 - β') * δ / 2) * t2 n) *
          (n : ℝ) ^ 2 =
        ((1 - β') * (n : ℝ) / 2) * ((1 - β') * (n : ℝ) - 1 - δ * (n : ℝ) ^ ((1 : ℝ) / 3)) := by
      dsimp only [t2, t3]
      calc
        ((1 - β') ^ 2 / 2 - ((1 - β') / 2) * (n : ℝ) ^ (-(1 : ℝ)) -
            ((1 - β') * δ / 2) * (n : ℝ) ^ (-(2 : ℝ) / 3)) * (n : ℝ) ^ 2
            = ((1 - β') ^ 2 / 2) * (n : ℝ) ^ 2 -
              ((1 - β') / 2) * ((n : ℝ) ^ (-(1 : ℝ)) * (n : ℝ) ^ 2) -
              ((1 - β') * δ / 2) * ((n : ℝ) ^ (-(2 : ℝ) / 3) * (n : ℝ) ^ 2) := by ring
        _ = ((1 - β') ^ 2 / 2) * (n : ℝ) ^ 2 - ((1 - β') / 2) * (n : ℝ) -
              ((1 - β') * δ / 2) * ((n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3)) := by
              rw [rpow_neg_one_mul_sq hnPos, rpow_neg_two_thirds_mul_sq hnPos]
        _ = _ := by ring
    have hCoef : c * δ / 2 + (c / 2) * t1 n <
        (1 - β') ^ 2 / 2 - ((1 - β') / 2) * t3 n - ((1 - β') * δ / 2) * t2 n := by
      dsimp only [pmdDiff] at hPmd
      linarith
    calc
      (B.card : ℝ) ≤ (c * δ / 2) * (n : ℝ) ^ 2 + (c / 2) * (n : ℝ) ^ ((5 : ℝ) / 3) := hPart1
      _ = (c * δ / 2 + (c / 2) * t1 n) * (n : ℝ) ^ 2 := hExpL.symm
      _ < ((1 - β') ^ 2 / 2 - ((1 - β') / 2) * t3 n - ((1 - β') * δ / 2) * t2 n) *
            (n : ℝ) ^ 2 := mul_lt_mul_of_pos_right hCoef (sq_pos_of_pos hnPos)
      _ = _ := hExpR
  have hWin : M ∈ partialMinDegFamily n β' (δ * (n : ℝ) ^ ((1 : ℝ) / 3)) :=
    pmd_stopping_state_win hβ'_lt1 hM hB hStop hBbound
  have hXge : β' * (n : ℝ) ≤ ((highDegSet n δ M).card : ℝ) := by
    rcases mem_partialMinDegFamily.mp hWin with ⟨X, hXcard, hXdeg⟩
    have hXsub : X ⊆ highDegSet n δ M := fun x hx ↦ mem_highDegSet.mpr (hXdeg x hx)
    exact hXcard.trans (Nat.cast_le.mpr (Finset.card_le_card hXsub))
  have hβnGe1 : (1 : ℝ) ≤ β * (n : ℝ) := by
    have hn2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hMul : ((6 : ℝ) / 10) * 2 ≤ β * (n : ℝ) :=
      mul_le_mul hβ0.le hn2r (by norm_num) (by linarith only [hβ0])
    linarith only [hMul]
  have hβ'nGe1 : (1 : ℝ) ≤ β' * (n : ℝ) :=
    le_trans hβnGe1 (mul_le_mul_of_nonneg_right hβ_lt_β'.le (le_of_lt hnPos))
  have hChooseGe : β' * (n : ℝ) * (β' * (n : ℝ) - 1) / 2 ≤
      (((highDegSet n δ M).card).choose 2 : ℝ) := by
    have hk1 : 1 ≤ (highDegSet n δ M).card := by
      have : (1 : ℝ) ≤ ((highDegSet n δ M).card : ℝ) := le_trans hβ'nGe1 hXge
      exact_mod_cast this
    rw [cast_choose_two hk1]
    have hMul : β' * (n : ℝ) * (β' * (n : ℝ) - 1) ≤
        ((highDegSet n δ M).card : ℝ) * (((highDegSet n δ M).card : ℝ) - 1) :=
      mul_le_mul hXge (by linarith only [hXge]) (by linarith only [hβ'nGe1]) (Nat.cast_nonneg _)
    linarith only [hMul]
  have hCeil : (⌈δ * (n : ℝ) ^ ((1 : ℝ) / 3)⌉₊ : ℝ) ≤ δ * (n : ℝ) ^ ((1 : ℝ) / 3) + 1 :=
    le_of_lt (Nat.ceil_lt_add_one (by positivity))
  have hMbound : (M.card : ℝ) ≤ (n : ℝ) * (δ * (n : ℝ) ^ ((1 : ℝ) / 3) + 1) / 2 := by
    have hMnat := card_le_mul_div_two_of_forall_degree_le hM hDeg
    calc
      (M.card : ℝ) ≤ ((n * ⌈δ * (n : ℝ) ^ ((1 : ℝ) / 3)⌉₊ / 2 : ℕ) : ℝ) := by
            exact_mod_cast hMnat
      _ ≤ ((n * ⌈δ * (n : ℝ) ^ ((1 : ℝ) / 3)⌉₊ : ℕ) : ℝ) / 2 := cast_div_two_le _
      _ = (n : ℝ) * (⌈δ * (n : ℝ) ^ ((1 : ℝ) / 3)⌉₊ : ℝ) / 2 := by push_cast; ring
      _ ≤ (n : ℝ) * (δ * (n : ℝ) ^ ((1 : ℝ) / 3) + 1) / 2 := by gcongr
  have hSlackEq : slackDiff n * (n : ℝ) ^ 2 =
      (β' * (n : ℝ) * (β' * (n : ℝ) - 1) / 2 -
        (n : ℝ) * (δ * (n : ℝ) ^ ((1 : ℝ) / 3) + 1) / 2) -
      (β * (n : ℝ) * (β * (n : ℝ) - 1) / 2) - (c / 2) * (n : ℝ) ^ ((5 : ℝ) / 3) := by
    dsimp only [slackDiff, t1, t2, t3]
    calc
      ((β' ^ 2 - β ^ 2) / 2 - (c / 2) * (n : ℝ) ^ (-(1 : ℝ) / 3) -
          (δ / 2) * (n : ℝ) ^ (-(2 : ℝ) / 3) -
          ((β' - β + 1) / 2) * (n : ℝ) ^ (-(1 : ℝ))) * (n : ℝ) ^ 2
          = ((β' ^ 2 - β ^ 2) / 2) * (n : ℝ) ^ 2 -
            (c / 2) * ((n : ℝ) ^ (-(1 : ℝ) / 3) * (n : ℝ) ^ 2) -
            (δ / 2) * ((n : ℝ) ^ (-(2 : ℝ) / 3) * (n : ℝ) ^ 2) -
            ((β' - β + 1) / 2) * ((n : ℝ) ^ (-(1 : ℝ)) * (n : ℝ) ^ 2) := by ring
      _ = ((β' ^ 2 - β ^ 2) / 2) * (n : ℝ) ^ 2 - (c / 2) * (n : ℝ) ^ ((5 : ℝ) / 3) -
            (δ / 2) * ((n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3)) -
            ((β' - β + 1) / 2) * (n : ℝ) := by
            rw [rpow_neg_third_mul_sq hnPos, rpow_neg_two_thirds_mul_sq hnPos,
              rpow_neg_one_mul_sq hnPos]
      _ = _ := by ring
  have hSlackPos : 0 < slackDiff n * (n : ℝ) ^ 2 := mul_pos hSlack (sq_pos_of_pos hnPos)
  have hC53Nonneg : 0 ≤ (c / 2) * (n : ℝ) ^ ((5 : ℝ) / 3) := by positivity
  have hQuadGap : β * (n : ℝ) * (β * (n : ℝ) - 1) / 2 ≤
      β' * (n : ℝ) * (β' * (n : ℝ) - 1) / 2 - (M.card : ℝ) -
        (c / 2) * (n : ℝ) ^ ((5 : ℝ) / 3) := by
    linarith only [hSlackEq, hSlackPos, hMbound]
  have hPart2Sdiff : β * (n : ℝ) * (β * (n : ℝ) - 1) / 2 ≤
      ((dangerousEdges n δ M \ M).card : ℝ) := by
    have h2nat := card_dangerousEdges_sdiff_ge (le_of_lt hδ0) hM hFree
    have h2real : (((highDegSet n δ M).card).choose 2 : ℝ) ≤
        ((dangerousEdges n δ M \ M).card : ℝ) + (M.card : ℝ) := by exact_mod_cast h2nat
    linarith only [hQuadGap, hChooseGe, h2real, hC53Nonneg]
  have hPart2 : β * (n : ℝ) * (β * (n : ℝ) - 1) / 2 ≤ ((dangerousEdges n δ M).card : ℝ) :=
    hPart2Sdiff.trans (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset))
  have hPart3 := dangerousEdges_sdiff_directlyDeactivated_subset n δ q M B
  have hPart4Sdiff' : β' * (n : ℝ) * (β' * (n : ℝ) - 1) / 2 - (M.card : ℝ) - (B.card : ℝ) ≤
      ((dangerousEdges n δ M \ (directlyDeactivated n δ M B ∪ M)).card : ℝ) := by
    have h4nat := card_dangerousEdges_sdiff_deactivated_ge (B := B) (le_of_lt hδ0) hM hFree
    have h4real : (((highDegSet n δ M).card).choose 2 : ℝ) ≤
        ((dangerousEdges n δ M \ (directlyDeactivated n δ M B ∪ M)).card : ℝ) +
          (B.card : ℝ) + (M.card : ℝ) := by exact_mod_cast h4nat
    linarith only [hChooseGe, h4real]
  have hQuadMono : β * (n : ℝ) * (β * (n : ℝ) - 1) / 2 ≤
      β' * (n : ℝ) * (β' * (n : ℝ) - 1) / 2 := by
    have hβnLe : β * (n : ℝ) ≤ β' * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hβ_lt_β'.le (le_of_lt hnPos)
    have hMul : β * (n : ℝ) * (β * (n : ℝ) - 1) ≤ β' * (n : ℝ) * (β' * (n : ℝ) - 1) :=
      mul_le_mul hβnLe (by linarith only [hβnLe]) (by linarith only [hβnGe1])
        (by linarith only [hβ'nGe1])
    linarith only [hMul]
  have hPart4Sdiff : β * (n : ℝ) * (β * (n : ℝ) - 1) / 2 - (M.card : ℝ) - (B.card : ℝ) ≤
      ((dangerousEdges n δ M \ (directlyDeactivated n δ M B ∪ M)).card : ℝ) := by
    linarith only [hPart4Sdiff', hQuadMono]
  have hSubDeact : dangerousEdges n δ M \ (directlyDeactivated n δ M B ∪ M) ⊆
      dangerousEdges n δ M \ directlyDeactivated n δ M B := by
    intro e he
    rcases Finset.mem_sdiff.mp he with ⟨heD, heNot⟩
    exact Finset.mem_sdiff.mpr ⟨heD, fun h ↦ heNot (Finset.mem_union_left _ h)⟩
  have hPart4 : β * (n : ℝ) * (β * (n : ℝ) - 1) / 2 - (c * δ / 2) * (n : ℝ) ^ 2 ≤
      ((dangerousEdges n δ M \ directlyDeactivated n δ M B).card : ℝ) := by
    have hLe := hPart4Sdiff'.trans (Nat.cast_le.mpr (Finset.card_le_card hSubDeact))
    linarith only [hLe, hSlackEq, hSlackPos, hMbound, hPart1]
  have hPart5 := card_indirectlyDeactivated_bound (δ := δ) hq hB hDeg
  have hPart6 : (activeDangerous n δ q M B \ M).Nonempty := by
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
    have hSsubDi : dangerousEdges n δ M \ (directlyDeactivated n δ M B ∪ M) ⊆
        indirectlyDeactivated n δ q M B := by
      intro e he
      rcases Finset.mem_sdiff.mp he with ⟨heD, heNot⟩
      rw [Finset.mem_union, not_or] at heNot
      have hMem := hPart3 (Finset.mem_sdiff.mpr ⟨heD, heNot.1⟩)
      rcases Finset.mem_union.mp hMem with hDi | hDa
      · exact hDi
      · exfalso
        have hIn : e ∈ activeDangerous n δ q M B \ M := Finset.mem_sdiff.mpr ⟨hDa, heNot.2⟩
        rw [hEmpty] at hIn
        exact Finset.notMem_empty e hIn
    have hDiGe : β * (n : ℝ) * (β * (n : ℝ) - 1) / 2 - (M.card : ℝ) - (B.card : ℝ) ≤
        ((indirectlyDeactivated n δ q M B).card : ℝ) :=
      hPart4Sdiff.trans (Nat.cast_le.mpr (Finset.card_le_card hSsubDi))
    have hAnEq : A n * (n : ℝ) ^ 2 =
        β * (n : ℝ) * (β * (n : ℝ) - 1) / 2 -
          (n : ℝ) * (δ * (n : ℝ) ^ ((1 : ℝ) / 3) + 1) / 2 -
          ((c * δ / 2) * (n : ℝ) ^ 2 + (c / 2) * (n : ℝ) ^ ((5 : ℝ) / 3)) := by
      dsimp only [A, t1, t2, t3]
      calc
        (β ^ 2 / 2 - c * δ / 2 - (c / 2) * (n : ℝ) ^ (-(1 : ℝ) / 3) -
            (δ / 2) * (n : ℝ) ^ (-(2 : ℝ) / 3) -
            ((β + 1) / 2) * (n : ℝ) ^ (-(1 : ℝ))) * (n : ℝ) ^ 2
            = (β ^ 2 / 2 - c * δ / 2) * (n : ℝ) ^ 2 -
              (c / 2) * ((n : ℝ) ^ (-(1 : ℝ) / 3) * (n : ℝ) ^ 2) -
              (δ / 2) * ((n : ℝ) ^ (-(2 : ℝ) / 3) * (n : ℝ) ^ 2) -
              ((β + 1) / 2) * ((n : ℝ) ^ (-(1 : ℝ)) * (n : ℝ) ^ 2) := by ring
        _ = (β ^ 2 / 2 - c * δ / 2) * (n : ℝ) ^ 2 -
              (c / 2) * (n : ℝ) ^ ((5 : ℝ) / 3) -
              (δ / 2) * ((n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3)) -
              ((β + 1) / 2) * (n : ℝ) := by
              rw [rpow_neg_third_mul_sq hnPos, rpow_neg_two_thirds_mul_sq hnPos,
                rpow_neg_one_mul_sq hnPos]
        _ = _ := by ring
    have hDiLower : A n * (n : ℝ) ^ 2 ≤ ((indirectlyDeactivated n δ q M B).card : ℝ) := by
      linarith
    have hFnEq : F n * (n : ℝ) ^ ((2 : ℝ) / 3) =
        (δ ^ 2 - c) * (n : ℝ) ^ ((2 : ℝ) / 3) - 1 := by
      dsimp only [F, t2]
      calc
        ((δ ^ 2 - c) - (n : ℝ) ^ (-(2 : ℝ) / 3)) * (n : ℝ) ^ ((2 : ℝ) / 3)
            = (δ ^ 2 - c) * (n : ℝ) ^ ((2 : ℝ) / 3) -
              (n : ℝ) ^ (-(2 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) := by ring
        _ = (δ ^ 2 - c) * (n : ℝ) ^ ((2 : ℝ) / 3) - 1 := by
              rw [rpow_neg_two_thirds_mul_two_thirds hnPos]
    have hBubEq : Bub n * (n : ℝ) ^ 2 =
        (c * δ / 2) * (n : ℝ) ^ 2 + (c / 2) * (n : ℝ) ^ ((5 : ℝ) / 3) := by
      dsimp only [Bub, t1]
      calc
        (c * δ / 2 + (c / 2) * (n : ℝ) ^ (-(1 : ℝ) / 3)) * (n : ℝ) ^ 2
            = (c * δ / 2) * (n : ℝ) ^ 2 +
              (c / 2) * ((n : ℝ) ^ (-(1 : ℝ) / 3) * (n : ℝ) ^ 2) := by ring
        _ = _ := by rw [rpow_neg_third_mul_sq hnPos]
    have hBupper : (B.card : ℝ) ≤ Bub n * (n : ℝ) ^ 2 := by linarith
    have hDubEq : Dub n * (n : ℝ) ^ ((2 : ℝ) / 3) = (δ * (n : ℝ) ^ ((1 : ℝ) / 3) + 1) ^ 2 := by
      dsimp only [Dub, t1]
      have hPow23 : (n : ℝ) ^ ((2 : ℝ) / 3) = ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 := by
        rw [sq, ← Real.rpow_add hnPos]
        norm_num
      rw [hPow23, ← mul_pow]
      congr 1
      calc
        (δ + (n : ℝ) ^ (-(1 : ℝ) / 3)) * (n : ℝ) ^ ((1 : ℝ) / 3)
            = δ * (n : ℝ) ^ ((1 : ℝ) / 3) +
              (n : ℝ) ^ (-(1 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3) := by ring
        _ = δ * (n : ℝ) ^ ((1 : ℝ) / 3) + 1 := by rw [rpow_neg_third_mul_third hnPos]
    have hDupper : (⌈δ * (n : ℝ) ^ ((1 : ℝ) / 3)⌉₊ : ℝ) ^ 2 ≤
        Dub n * (n : ℝ) ^ ((2 : ℝ) / 3) := by
      rw [hDubEq]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hCeil 2
    have hLHSle : (A n * F n) * ((n : ℝ) ^ 2 * (n : ℝ) ^ ((2 : ℝ) / 3)) ≤
        ((indirectlyDeactivated n δ q M B).card : ℝ) *
          ((δ ^ 2 - c) * (n : ℝ) ^ ((2 : ℝ) / 3) - 1) := by
      rw [← hFnEq]
      have hFnNonneg : 0 ≤ F n * (n : ℝ) ^ ((2 : ℝ) / 3) := by positivity
      have hMul := mul_le_mul_of_nonneg_right hDiLower hFnNonneg
      linarith
    have hRHSle : (B.card : ℝ) * (⌈δ * (n : ℝ) ^ ((1 : ℝ) / 3)⌉₊ : ℝ) ^ 2 ≤
        (Bub n * Dub n) * ((n : ℝ) ^ 2 * (n : ℝ) ^ ((2 : ℝ) / 3)) := by
      have hMul := mul_le_mul hBupper hDupper (sq_nonneg _) (by positivity)
      linarith
    have hScalePos : 0 < (n : ℝ) ^ 2 * (n : ℝ) ^ ((2 : ℝ) / 3) := by positivity
    have hContrad : (A n * F n) * ((n : ℝ) ^ 2 * (n : ℝ) ^ ((2 : ℝ) / 3)) ≤
        (Bub n * Dub n) * ((n : ℝ) ^ 2 * (n : ℝ) ^ ((2 : ℝ) / 3)) :=
      hLHSle.trans (hPart5.trans hRHSle)
    have hLe : A n * F n ≤ Bub n * Dub n := le_of_mul_le_mul_right hContrad hScalePos
    linarith
  exact ⟨hPart1, hPart2, hPart3, hPart4, hPart5, hPart6⟩

end Papers.arxiv_2405_04462
