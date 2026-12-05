module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Natalia Cardona-Tobón, Anja Sturm, Jan M. Swart, "A min-max random game on a graph that is not a
tree", arXiv:2409.02660v1, https://arxiv.org/abs/2409.02660v1. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2409_02660.PeierlsCount
public import Papers.arxiv_2409_02660.AutomatonBridge

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Toom's Peierls Estimates for Alice-Starts and Bob-Starts Random Games

Formalizes the Peierls series bounds and asymptotic winning-probability limits for the games
${\rm Ab}_n(p)$, ${\rm aB}_n(p)$, ${\rm ab}_n(p)$, ${\rm Ab}'_n(p)$, and ${\rm ab}'_n(p)$ from
Sections 1.1 and 2.5 of Cardona-Tobón–Sturm–Swart (`arXiv:2409.02660v1`):

1. **Cylinder and Toom-cycle presence probabilities** (`bernoulliHomMeasure_real_all_false`,
   `bernoulliHomMeasure_real_present`): under i.i.d. Bernoulli outcomes of intensity
   $p \in [0, 1]$, every Toom cycle visiting $m + 1$ distinct boundary outcomes is present with
   probability $(1 - p)^{m + 1}$.
2. **Unconditional `ℝ≥0∞` and convergent-regime `ℝ` Peierls series bounds**
   (`ennreal_one_sub_probAb_le_tsum`, `ennreal_one_sub_probab_le_tsum`,
   `ennreal_aliceWinProbAb'_le_tsum`, `ennreal_aliceWinProbab'_le_tsum`,
   `summable_peierls_Ab`, `one_sub_probAb_le_tsum`, `summable_peierls_ab`,
   `one_sub_probab_le_tsum`, `summable_peierls_Ab'`, `aliceWinProbAb'_le_tsum`,
   `summable_peierls_ab'`, `aliceWinProbab'_le_tsum`): union bounds over Toom cycles grouped by
   step-count parameter $m \ge n$ yield upper bounds $\sum_{m=n}^\infty 2^{km}(1 - p)^{m + 1}$
   with $k = 3, 4, 4, 6$.
3. **Asymptotic limit regimes** (`probAb_tendsto_one_of_gt_seven_eighths`,
   `probab_tendsto_one_of_gt_fifteen_sixteenths`, `probaB_tendsto_zero_of_lt_one_sixteenth`,
   `probab_tendsto_zero_of_lt_one_sixty_fourth`): geometric tail decay together with Bob-starts
   spin-flip duality implies $P^{\rm Ab}_n(p) \to 1$ for $p > 7/8$, $P^{\rm ab}_n(p) \to 1$ for
   $p > 15/16$, $P^{\rm aB}_n(p) \to 0$ for $p < 1/16$, and $P^{\rm ab}_n(p) \to 0$ for
   $p < 1/64$.

## Main declarations

- `Papers.arxiv_2409_02660.bernoulliHomMeasure_real_all_false`,
  `Papers.arxiv_2409_02660.bernoulliHomMeasure_real_present`
- `Papers.arxiv_2409_02660.ennreal_one_sub_probAb_le_tsum`,
  `Papers.arxiv_2409_02660.ennreal_one_sub_probab_le_tsum`,
  `Papers.arxiv_2409_02660.ennreal_aliceWinProbAb'_le_tsum`,
  `Papers.arxiv_2409_02660.ennreal_aliceWinProbab'_le_tsum`
- `Papers.arxiv_2409_02660.summable_peierls_Ab`,
  `Papers.arxiv_2409_02660.one_sub_probAb_le_tsum`,
  `Papers.arxiv_2409_02660.summable_peierls_ab`,
  `Papers.arxiv_2409_02660.one_sub_probab_le_tsum`,
  `Papers.arxiv_2409_02660.summable_peierls_Ab'`,
  `Papers.arxiv_2409_02660.aliceWinProbAb'_le_tsum`,
  `Papers.arxiv_2409_02660.summable_peierls_ab'`,
  `Papers.arxiv_2409_02660.aliceWinProbab'_le_tsum`
- `Papers.arxiv_2409_02660.probAb_tendsto_one_of_gt_seven_eighths`,
  `Papers.arxiv_2409_02660.probab_tendsto_one_of_gt_fifteen_sixteenths`,
  `Papers.arxiv_2409_02660.probaB_tendsto_zero_of_lt_one_sixteenth`,
  `Papers.arxiv_2409_02660.probab_tendsto_zero_of_lt_one_sixty_fourth`

## Source correspondence

- `minmax.tex` (`arXiv:2409.02660v1`):
  - §1.1 Proposition `P:ab` (`\label{P:ab}`, L413–421).
  - §2.5 Proposition `P:APei` (`\label{P:APei}`, L1148–1175).
  - §2.5 Proposition `P:BPei` (`\label{P:BPei}`, `\eqref{BPei}`, `\eqref{Alwin}`, L1179–1200).

## Formalization Notes

None in this module.
-/

public section
noncomputable section

namespace Papers.arxiv_2409_02660

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### Cylinder Events and Toom-Cycle Presence Probability -/

section CylinderProbabilities

/-- Under homogeneous Bernoulli product measure of parameter `p`, the probability that all
coordinates in a finite set `S` take value `false` equals `(1 - p) ^ S.card`. -/
theorem bernoulliHomMeasure_real_all_false {ι : Type*} (S : Finset ι) (p : unitInterval) :
    (bernoulliHomMeasure ι p).real {x | ∀ v ∈ S, x v = false} = (1 - (p : ℝ)) ^ S.card := by
  have hPre : {x : ι → Bool | ∀ v ∈ S, x v = false} =
      (↑S : Set ι).domRestrict ⁻¹'
        ({fun _ : (↑S : Set ι) ↦ false} : Set ((↑S : Set ι) → Bool)) := by
    ext x
    simp [funext_iff]
  have hDomMeas : Measurable ((↑S : Set ι).domRestrict : (ι → Bool) → ((↑S : Set ι) → Bool)) :=
    Measurable.of_eval fun v ↦ measurable_pi_apply v.1
  have hSingMeas :
      MeasurableSet ({fun _ : (↑S : Set ι) ↦ false} : Set ((↑S : Set ι) → Bool)) := by
    rw [measurableSpace_pi_bool_eq_top]
    trivial
  rw [hPre, MeasureTheory.measureReal_def, bernoulliHomMeasure_def,
    ← Measure.map_apply hDomMeas hSingMeas, map_domRestrict_bernoulliProdMeasure,
    ← MeasureTheory.measureReal_def, bernoulliProdMeasure_real_singleton]
  simp [Finset.prod_const]

/-- On any finite acyclic game-graph `G`, the probability that a Toom cycle `ψ` is present under
homogeneous Bernoulli outcomes of parameter `p` equals `(1 - p) ^ (ψ.boundarySet G bc).card`. -/
theorem bernoulliHomMeasure_real_present {V : Type*} (G : GameGraph V) [IsGameGraph G]
    (bc : V → ℕ × ℕ) (ψ : ToomCycle G bc) (p : unitInterval) :
    (bernoulliHomMeasure G.boundary p).real {x | ψ.Present G bc x} =
      (1 - (p : ℝ)) ^ (ψ.boundarySet G bc).card := by
  have hSet : {x : G.boundary → Bool | ψ.Present G bc x} =
      {x : G.boundary → Bool | ∀ v ∈ ψ.boundarySet G bc, x v = false} := by
    ext x
    exact ψ.present_iff_forall_mem_boundarySet G bc x
  rw [hSet, bernoulliHomMeasure_real_all_false]

end CylinderProbabilities

/-! ### General Finite-Sum, `ℝ≥0∞`, and `ℝ` Peierls Bounds -/

section GeneralPeierlsEngine

private lemma one_sub_coe_nonneg (p : unitInterval) : 0 ≤ 1 - (p : ℝ) :=
  sub_nonneg.mpr p.2.2

private lemma aliceWin_eq_one_sub_bobWin {V : Type*} (G : GameGraph V) [IsGameGraph G]
    (p : unitInterval) :
    1 - (bernoulliHomMeasure G.boundary p).real {x | G.booleanFn x = true} =
      (bernoulliHomMeasure G.boundary p).real {x | G.booleanFn x = false} := by
  have := G.finite_boundary
  have hMeas : MeasurableSet {x : G.boundary → Bool | G.booleanFn x = true} := by
    rw [measurableSpace_pi_bool_eq_top]
    trivial
  have hCompl : ({x : G.boundary → Bool | G.booleanFn x = true})ᶜ =
      {x : G.boundary → Bool | G.booleanFn x = false} := by
    ext x
    simp
  rw [← probReal_compl_eq_one_sub hMeas, hCompl]

private lemma one_sub_probAb_eq_aliceWin (n : ℕ) (p : unitInterval) :
    1 - probAb n (p : ℝ) =
      (bernoulliHomMeasure (gameAb n).boundary p).real {x | (gameAb n).booleanFn x = false} := by
  rw [probAb_def, Set.projIcc_val zero_le_one p, aliceWin_eq_one_sub_bobWin]

private lemma one_sub_probab_eq_aliceWin (n : ℕ) (p : unitInterval) :
    1 - probab n (p : ℝ) =
      (bernoulliHomMeasure (gameab n).boundary p).real {x | (gameab n).booleanFn x = false} := by
  rw [probab_def, Set.projIcc_val zero_le_one p, aliceWin_eq_one_sub_bobWin]

private lemma aliceWinProbAb'_eq_aliceWin (n : ℕ) (p : unitInterval) :
    aliceWinProbAb' n (p : ℝ) =
      (bernoulliHomMeasure (gameAb' n).boundary p).real
        {x | (gameAb' n).booleanFn x = false} := by
  rw [aliceWinProbAb'_def, Set.projIcc_val zero_le_one p]

private lemma aliceWinProbab'_eq_aliceWin (n : ℕ) (p : unitInterval) :
    aliceWinProbab' n (p : ℝ) =
      (bernoulliHomMeasure (gameab' n).boundary p).real
        {x | (gameab' n).booleanFn x = false} := by
  rw [aliceWinProbab'_def, Set.projIcc_val zero_le_one p]

private lemma peierls_finset_bound {V : Type*} (G : GameGraph V) [IsGameGraph G]
    (bc : V → ℕ × ℕ) [Finite (ToomCycle G bc)] {n k : ℕ}
    (hPresent : ∀ {x : G.boundary → Bool}, G.booleanFn x = false →
      ∃ ψ : ToomCycle G bc, ψ.Present G bc x)
    (hStep : ∀ ψ : ToomCycle G bc,
      n ≤ ψ.stepCount G bc .ru ∧ (ψ.boundarySet G bc).card = ψ.stepCount G bc .ru + 1)
    (hCard : ∀ m : ℕ, Nat.card {ψ : ToomCycle G bc // ψ.stepCount G bc .ru = m} ≤ 2 ^ (k * m))
    (p : unitInterval) :
    ∃ M : ℕ, (bernoulliHomMeasure G.boundary p).real {x | G.booleanFn x = false} ≤
      ∑ m ∈ Finset.Ico n M, (2 : ℝ) ^ (k * m) * (1 - (p : ℝ)) ^ (m + 1) := by
  classical
  have := G.finite_boundary
  let _ : Fintype G.boundary := Fintype.ofFinite G.boundary
  let _ : Fintype (ToomCycle G bc) := Fintype.ofFinite (ToomCycle G bc)
  let M := Fintype.card G.boundary
  refine ⟨M, ?_⟩
  have hMaps : ∀ ψ ∈ (Finset.univ : Finset (ToomCycle G bc)),
      ψ.stepCount G bc .ru ∈ Finset.Ico n M := fun ψ _ ↦ by
    obtain ⟨hGe, hBndCard⟩ := hStep ψ
    have hLe := Finset.card_le_univ (ψ.boundarySet G bc)
    rw [hBndCard] at hLe
    exact Finset.mem_Ico.mpr ⟨hGe, by omega⟩
  have hSub : {x : G.boundary → Bool | G.booleanFn x = false} ⊆
      ⋃ ψ ∈ (Finset.univ : Finset (ToomCycle G bc)), {x | ψ.Present G bc x} := by
    intro x hx
    obtain ⟨ψ, hψ⟩ := hPresent hx
    exact Set.mem_biUnion (Finset.mem_univ ψ) hψ
  calc (bernoulliHomMeasure G.boundary p).real {x | G.booleanFn x = false}
      ≤ (bernoulliHomMeasure G.boundary p).real
          (⋃ ψ ∈ (Finset.univ : Finset (ToomCycle G bc)), {x | ψ.Present G bc x}) :=
        measureReal_mono hSub (measure_ne_top _ _)
    _ ≤ ∑ ψ ∈ (Finset.univ : Finset (ToomCycle G bc)),
          (bernoulliHomMeasure G.boundary p).real {x | ψ.Present G bc x} :=
        measureReal_biUnion_finset_le _ _
    _ = ∑ ψ ∈ (Finset.univ : Finset (ToomCycle G bc)),
          (1 - (p : ℝ)) ^ (ψ.stepCount G bc .ru + 1) := by
        refine Finset.sum_congr rfl fun ψ _ ↦ ?_
        rw [bernoulliHomMeasure_real_present, (hStep ψ).2]
    _ = ∑ m ∈ Finset.Ico n M,
          ∑ ψ ∈ Finset.univ.filter (fun ψ : ToomCycle G bc ↦ ψ.stepCount G bc .ru = m),
            (1 - (p : ℝ)) ^ (ψ.stepCount G bc .ru + 1) :=
        (Finset.sum_fiberwise_of_maps_to hMaps _).symm
    _ ≤ ∑ m ∈ Finset.Ico n M, (2 : ℝ) ^ (k * m) * (1 - (p : ℝ)) ^ (m + 1) := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        have hConst :
            ∑ ψ ∈ Finset.univ.filter (fun ψ : ToomCycle G bc ↦ ψ.stepCount G bc .ru = m),
              (1 - (p : ℝ)) ^ (ψ.stepCount G bc .ru + 1) =
            ((Finset.univ.filter (fun ψ : ToomCycle G bc ↦ ψ.stepCount G bc .ru = m)).card : ℝ) *
              (1 - (p : ℝ)) ^ (m + 1) := by
          trans ∑ _ψ ∈ Finset.univ.filter (fun ψ : ToomCycle G bc ↦ ψ.stepCount G bc .ru = m),
              (1 - (p : ℝ)) ^ (m + 1)
          · exact Finset.sum_congr rfl fun ψ hψ ↦ by rw [(Finset.mem_filter.mp hψ).2]
          · rw [Finset.sum_const, nsmul_eq_mul]
        rw [hConst]
        have hCardEq :
            (Finset.univ.filter (fun ψ : ToomCycle G bc ↦ ψ.stepCount G bc .ru = m)).card =
              Nat.card {ψ : ToomCycle G bc // ψ.stepCount G bc .ru = m} := by
          rw [← Fintype.card_subtype, Nat.card_eq_fintype_card]
        have hCastLe :
            ((Finset.univ.filter (fun ψ : ToomCycle G bc ↦ ψ.stepCount G bc .ru = m)).card : ℝ) ≤
              (2 : ℝ) ^ (k * m) := by
          rw [hCardEq]
          exact_mod_cast hCard m
        exact mul_le_mul_of_nonneg_right hCastLe (pow_nonneg (one_sub_coe_nonneg p) _)

private def icoSubtypeFinset (n M : ℕ) : Finset {m : ℕ // n ≤ m} :=
  (Finset.Ico n M).attach.map
    ⟨fun x ↦ ⟨x.1, (Finset.mem_Ico.mp x.2).1⟩, by
      intro a b h; dsimp at h; exact Subtype.ext (Subtype.mk.inj h)⟩

private lemma sum_ico_eq_sum_icoSubtype {R : Type*} [AddCommMonoid R] (n M : ℕ) (g : ℕ → R) :
    ∑ m ∈ Finset.Ico n M, g m = ∑ m ∈ icoSubtypeFinset n M, g m.1 := by
  rw [icoSubtypeFinset, Finset.sum_map, ← Finset.sum_attach (s := Finset.Ico n M) (f := g)]
  rfl

private lemma ennreal_ofReal_peierls_term (k m : ℕ) (p : unitInterval) :
    ENNReal.ofReal ((2 : ℝ) ^ (k * m) * (1 - (p : ℝ)) ^ (m + 1)) =
      (2 : ℝ≥0∞) ^ (k * m) * ENNReal.ofReal (1 - (p : ℝ)) ^ (m + 1) := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_pow (one_sub_coe_nonneg p), ENNReal.ofReal_ofNat]

private lemma ennreal_tsum_bound_of_finset {n k : ℕ} {q : ℝ} (p : unitInterval)
    (hFin : ∃ M : ℕ, q ≤ ∑ m ∈ Finset.Ico n M, (2 : ℝ) ^ (k * m) * (1 - (p : ℝ)) ^ (m + 1)) :
    ENNReal.ofReal q ≤
      ∑' m : {m : ℕ // n ≤ m},
        (2 : ℝ≥0∞) ^ (k * (m : ℕ)) * ENNReal.ofReal (1 - (p : ℝ)) ^ ((m : ℕ) + 1) := by
  obtain ⟨M, hLe⟩ := hFin
  calc ENNReal.ofReal q
      ≤ ENNReal.ofReal (∑ m ∈ Finset.Ico n M, (2 : ℝ) ^ (k * m) * (1 - (p : ℝ)) ^ (m + 1)) :=
        ENNReal.ofReal_le_ofReal hLe
    _ = ∑ m ∈ Finset.Ico n M,
          (2 : ℝ≥0∞) ^ (k * m) * ENNReal.ofReal (1 - (p : ℝ)) ^ (m + 1) := by
        rw [ENNReal.ofReal_sum_of_nonneg
          (fun m _ ↦ mul_nonneg (by positivity) (pow_nonneg (one_sub_coe_nonneg p) _))]
        exact Finset.sum_congr rfl fun m _ ↦ ennreal_ofReal_peierls_term k m p
    _ = ∑ m ∈ icoSubtypeFinset n M,
          (2 : ℝ≥0∞) ^ (k * (m : ℕ)) * ENNReal.ofReal (1 - (p : ℝ)) ^ ((m : ℕ) + 1) :=
        sum_ico_eq_sum_icoSubtype n M _
    _ ≤ ∑' m : {m : ℕ // n ≤ m},
          (2 : ℝ≥0∞) ^ (k * (m : ℕ)) * ENNReal.ofReal (1 - (p : ℝ)) ^ ((m : ℕ) + 1) :=
        sum_le_tsum _

private lemma peierls_term_eq_geom (k m : ℕ) (p : unitInterval) :
    (2 : ℝ) ^ (k * m) * (1 - (p : ℝ)) ^ (m + 1) =
      (1 - (p : ℝ)) * ((2 : ℝ) ^ k * (1 - (p : ℝ))) ^ m := by
  rw [pow_mul, pow_succ, mul_pow]
  ring

private lemma summable_peierls_of_ratio_lt_one {k : ℕ} {p : unitInterval}
    (hr : (2 : ℝ) ^ k * (1 - (p : ℝ)) < 1) (n : ℕ) :
    Summable (fun m : {m : ℕ // n ≤ m} ↦
      (2 : ℝ) ^ (k * (m : ℕ)) * (1 - (p : ℝ)) ^ ((m : ℕ) + 1)) := by
  have hr0 : 0 ≤ (2 : ℝ) ^ k * (1 - (p : ℝ)) :=
    mul_nonneg (by positivity) (one_sub_coe_nonneg p)
  have hGeom : Summable (fun m : ℕ ↦ (1 - (p : ℝ)) * ((2 : ℝ) ^ k * (1 - (p : ℝ))) ^ m) :=
    (summable_geometric_of_lt_one hr0 hr).mul_left _
  have hNat : Summable (fun m : ℕ ↦ (2 : ℝ) ^ (k * m) * (1 - (p : ℝ)) ^ (m + 1)) :=
    hGeom.congr fun m ↦ (peierls_term_eq_geom k m p).symm
  exact hNat.comp_injective Subtype.val_injective

private lemma real_tsum_bound_of_finset {n k : ℕ} {q : ℝ} {p : unitInterval}
    (hr : (2 : ℝ) ^ k * (1 - (p : ℝ)) < 1)
    (hFin : ∃ M : ℕ, q ≤ ∑ m ∈ Finset.Ico n M, (2 : ℝ) ^ (k * m) * (1 - (p : ℝ)) ^ (m + 1)) :
    q ≤ ∑' m : {m : ℕ // n ≤ m}, (2 : ℝ) ^ (k * (m : ℕ)) * (1 - (p : ℝ)) ^ ((m : ℕ) + 1) := by
  obtain ⟨M, hLe⟩ := hFin
  calc q
      ≤ ∑ m ∈ Finset.Ico n M, (2 : ℝ) ^ (k * m) * (1 - (p : ℝ)) ^ (m + 1) := hLe
    _ = ∑ m ∈ icoSubtypeFinset n M, (2 : ℝ) ^ (k * (m : ℕ)) * (1 - (p : ℝ)) ^ ((m : ℕ) + 1) :=
        sum_ico_eq_sum_icoSubtype n M _
    _ ≤ ∑' m : {m : ℕ // n ≤ m}, (2 : ℝ) ^ (k * (m : ℕ)) * (1 - (p : ℝ)) ^ ((m : ℕ) + 1) :=
        (summable_peierls_of_ratio_lt_one hr n).sum_le_tsum _ fun m _ ↦
          mul_nonneg (by positivity) (pow_nonneg (one_sub_coe_nonneg p) _)

private def natAddEquivSubtypeGe (n : ℕ) : ℕ ≃ {m : ℕ // n ≤ m} where
  toFun d := ⟨n + d, Nat.le_add_right n d⟩
  invFun m := m.1 - n
  left_inv d := by dsimp; omega
  right_inv m := Subtype.ext (by dsimp; have := m.2; omega)

private lemma tsum_peierls_eq_geom_tail {k : ℕ} {p : unitInterval}
    (hr : (2 : ℝ) ^ k * (1 - (p : ℝ)) < 1) (n : ℕ) :
    (∑' m : {m : ℕ // n ≤ m}, (2 : ℝ) ^ (k * (m : ℕ)) * (1 - (p : ℝ)) ^ ((m : ℕ) + 1)) =
      (1 - (p : ℝ)) * ((2 : ℝ) ^ k * (1 - (p : ℝ))) ^ n *
        (1 - (2 : ℝ) ^ k * (1 - (p : ℝ)))⁻¹ := by
  set r : ℝ := (2 : ℝ) ^ k * (1 - (p : ℝ))
  have hr0 : 0 ≤ r := mul_nonneg (by positivity) (one_sub_coe_nonneg p)
  rw [← (natAddEquivSubtypeGe n).tsum_eq]
  have hRewrite : (fun d : ℕ ↦ (2 : ℝ) ^ (k * (n + d)) * (1 - (p : ℝ)) ^ (n + d + 1)) =
      fun d : ℕ ↦ ((1 - (p : ℝ)) * r ^ n) * r ^ d := by
    ext d
    rw [peierls_term_eq_geom k (n + d) p, pow_add]
    ring
  change (∑' d : ℕ, (2 : ℝ) ^ (k * (n + d)) * (1 - (p : ℝ)) ^ (n + d + 1)) = _
  rw [hRewrite, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr]

private lemma tendsto_zero_of_peierls_bound {k : ℕ} {p : unitInterval}
    (hr : (2 : ℝ) ^ k * (1 - (p : ℝ)) < 1) {u : ℕ → ℝ}
    (hu0 : ∀ n : ℕ, 1 ≤ n → 0 ≤ u n)
    (huBound : ∀ n : ℕ, 1 ≤ n →
      u n ≤ ∑' m : {m : ℕ // n ≤ m}, (2 : ℝ) ^ (k * (m : ℕ)) * (1 - (p : ℝ)) ^ ((m : ℕ) + 1)) :
    Tendsto u atTop (nhds 0) := by
  set r : ℝ := (2 : ℝ) ^ k * (1 - (p : ℝ))
  have hr0 : 0 ≤ r := mul_nonneg (by positivity) (one_sub_coe_nonneg p)
  have hTailZero : Tendsto (fun n : ℕ ↦ (1 - (p : ℝ)) * r ^ n * (1 - r)⁻¹) atTop (nhds 0) := by
    have hPow := tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr
    simpa using (hPow.const_mul (1 - (p : ℝ))).mul_const (1 - r)⁻¹
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hTailZero ?_ ?_
  · exact eventually_atTop.mpr ⟨1, fun n hn ↦ hu0 n hn⟩
  · refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    exact (huBound n hn).trans_eq (tsum_peierls_eq_geom_tail hr n)

private lemma finset_bound_Ab {n : ℕ} (hn : 1 ≤ n) (p : unitInterval) :
    ∃ M : ℕ, 1 - probAb n (p : ℝ) ≤
      ∑ m ∈ Finset.Ico n M, (2 : ℝ) ^ (3 * m) * (1 - (p : ℝ)) ^ (m + 1) := by
  have : Finite (ToomCycle (gameAb n) (bobCoordLtimes binTreeGraph (2 * n))) :=
    finite_toomCycle_gameAb n
  rw [one_sub_probAb_eq_aliceWin]
  refine peierls_finset_bound (gameAb n) (bobCoordLtimes binTreeGraph (2 * n))
    (exists_present_toomCycle_gameAb hn) (fun ψ ↦ ?_) (card_toomCycle_gameAb_le hn) p
  obtain ⟨m, hnm, hAll, hCard⟩ := toomCycle_step_counts_ltimes binTreeGraph hn ψ
  exact ⟨(hAll .ru).symm ▸ hnm, hCard.trans (congrArg (· + 1) (hAll .ru).symm)⟩

private lemma finset_bound_ab {n : ℕ} (hn : 1 ≤ n) (p : unitInterval) :
    ∃ M : ℕ, 1 - probab n (p : ℝ) ≤
      ∑ m ∈ Finset.Ico n M, (2 : ℝ) ^ (4 * m) * (1 - (p : ℝ)) ^ (m + 1) := by
  have : Finite (ToomCycle (gameab n) (bobCoordLtimes gridGraph (2 * n))) :=
    finite_toomCycle_gameab n
  rw [one_sub_probab_eq_aliceWin]
  refine peierls_finset_bound (gameab n) (bobCoordLtimes gridGraph (2 * n))
    (exists_present_toomCycle_gameab hn) (fun ψ ↦ ?_) (card_toomCycle_gameab_le hn) p
  obtain ⟨m, hnm, hAll, hCard⟩ := toomCycle_step_counts_ltimes gridGraph hn ψ
  exact ⟨(hAll .ru).symm ▸ hnm, hCard.trans (congrArg (· + 1) (hAll .ru).symm)⟩

private lemma finset_bound_Ab' {n : ℕ} (hn : 1 ≤ n) (p : unitInterval) :
    ∃ M : ℕ, aliceWinProbAb' n (p : ℝ) ≤
      ∑ m ∈ Finset.Ico n M, (2 : ℝ) ^ (4 * m) * (1 - (p : ℝ)) ^ (m + 1) := by
  have : Finite (ToomCycle (gameAb' n) (bobCoordRtimes binTreeGraph (2 * n))) :=
    finite_toomCycle_gameAb' n
  rw [aliceWinProbAb'_eq_aliceWin]
  refine peierls_finset_bound (gameAb' n) (bobCoordRtimes binTreeGraph (2 * n))
    (exists_present_toomCycle_gameAb' hn) (fun ψ ↦ ?_) (card_toomCycle_gameAb'_le hn) p
  obtain ⟨m, hnm, hRu, _, _, _, _, _, hCard⟩ := toomCycle_step_counts_rtimes binTreeGraph hn ψ
  exact ⟨hRu.symm ▸ hnm, hCard.trans (congrArg (· + 1) hRu.symm)⟩

private lemma finset_bound_ab' {n : ℕ} (hn : 1 ≤ n) (p : unitInterval) :
    ∃ M : ℕ, aliceWinProbab' n (p : ℝ) ≤
      ∑ m ∈ Finset.Ico n M, (2 : ℝ) ^ (6 * m) * (1 - (p : ℝ)) ^ (m + 1) := by
  have : Finite (ToomCycle (gameab' n) (bobCoordRtimes gridGraph (2 * n))) :=
    finite_toomCycle_gameab' n
  rw [aliceWinProbab'_eq_aliceWin]
  refine peierls_finset_bound (gameab' n) (bobCoordRtimes gridGraph (2 * n))
    (exists_present_toomCycle_gameab' hn) (fun ψ ↦ ?_) (card_toomCycle_gameab'_le hn) p
  obtain ⟨m, hnm, hRu, _, _, _, _, _, hCard⟩ := toomCycle_step_counts_rtimes gridGraph hn ψ
  exact ⟨hRu.symm ▸ hnm, hCard.trans (congrArg (· + 1) hRu.symm)⟩

end GeneralPeierlsEngine

/-! ### Unconditional `ℝ≥0∞` Peierls Series Bounds -/

section ENNRealSeriesBounds

/-- Unconditional `ℝ≥0∞` Peierls series bound for Alice's winning probability in ${\rm Ab}_n(p)$
for every $n \ge 1$ and $p \in [0, 1]$. -/
theorem ennreal_one_sub_probAb_le_tsum {n : ℕ} (hn : 1 ≤ n) (p : unitInterval) :
    ENNReal.ofReal (1 - probAb n (p : ℝ)) ≤
      ∑' m : {m : ℕ // n ≤ m},
        (2 : ℝ≥0∞) ^ (3 * (m : ℕ)) * ENNReal.ofReal (1 - (p : ℝ)) ^ ((m : ℕ) + 1) :=
  ennreal_tsum_bound_of_finset p (finset_bound_Ab hn p)

/-- Unconditional `ℝ≥0∞` Peierls series bound for Alice's winning probability in ${\rm ab}_n(p)$
for every $n \ge 1$ and $p \in [0, 1]$. -/
theorem ennreal_one_sub_probab_le_tsum {n : ℕ} (hn : 1 ≤ n) (p : unitInterval) :
    ENNReal.ofReal (1 - probab n (p : ℝ)) ≤
      ∑' m : {m : ℕ // n ≤ m},
        (2 : ℝ≥0∞) ^ (4 * (m : ℕ)) * ENNReal.ofReal (1 - (p : ℝ)) ^ ((m : ℕ) + 1) :=
  ennreal_tsum_bound_of_finset p (finset_bound_ab hn p)

/-- Unconditional `ℝ≥0∞` Peierls series bound for Alice's winning probability in ${\rm Ab}'_n(p)$
for every $n \ge 1$ and $p \in [0, 1]$. -/
theorem ennreal_aliceWinProbAb'_le_tsum {n : ℕ} (hn : 1 ≤ n) (p : unitInterval) :
    ENNReal.ofReal (aliceWinProbAb' n (p : ℝ)) ≤
      ∑' m : {m : ℕ // n ≤ m},
        (2 : ℝ≥0∞) ^ (4 * (m : ℕ)) * ENNReal.ofReal (1 - (p : ℝ)) ^ ((m : ℕ) + 1) :=
  ennreal_tsum_bound_of_finset p (finset_bound_Ab' hn p)

/-- Unconditional `ℝ≥0∞` Peierls series bound for Alice's winning probability in ${\rm ab}'_n(p)$
for every $n \ge 1$ and $p \in [0, 1]$. -/
theorem ennreal_aliceWinProbab'_le_tsum {n : ℕ} (hn : 1 ≤ n) (p : unitInterval) :
    ENNReal.ofReal (aliceWinProbab' n (p : ℝ)) ≤
      ∑' m : {m : ℕ // n ≤ m},
        (2 : ℝ≥0∞) ^ (6 * (m : ℕ)) * ENNReal.ofReal (1 - (p : ℝ)) ^ ((m : ℕ) + 1) :=
  ennreal_tsum_bound_of_finset p (finset_bound_ab' hn p)

end ENNRealSeriesBounds

/-! ### Convergent-Regime `ℝ` Peierls Series Bounds and Summability Witnesses -/

section RealSeriesBounds

/-- Summability of the Peierls geometric series $\sum_{m = n}^\infty 2^{3m}(1 - p)^{m + 1}$ for
$p > 7 / 8$. -/
theorem summable_peierls_Ab {p : unitInterval} (hp : 7 / 8 < (p : ℝ)) (n : ℕ) :
    Summable
      (fun m : {m : ℕ // n ≤ m} ↦ (2 : ℝ) ^ (3 * (m : ℕ)) * (1 - (p : ℝ)) ^ ((m : ℕ) + 1)) :=
  summable_peierls_of_ratio_lt_one (by linarith) n

/-- Real-valued Peierls upper bound
$1 - P^{\rm Ab}_n(p) \le \sum_{m = n}^\infty 2^{3m}(1 - p)^{m + 1}$ for $n \ge 1$ and
$p > 7 / 8$. -/
theorem one_sub_probAb_le_tsum {n : ℕ} (hn : 1 ≤ n) {p : unitInterval} (hp : 7 / 8 < (p : ℝ)) :
    1 - probAb n (p : ℝ) ≤
      ∑' m : {m : ℕ // n ≤ m}, (2 : ℝ) ^ (3 * (m : ℕ)) * (1 - (p : ℝ)) ^ ((m : ℕ) + 1) :=
  real_tsum_bound_of_finset (by linarith) (finset_bound_Ab hn p)

/-- Summability of the Peierls geometric series $\sum_{m = n}^\infty 2^{4m}(1 - p)^{m + 1}$ for
$p > 15 / 16$. -/
theorem summable_peierls_ab {p : unitInterval} (hp : 15 / 16 < (p : ℝ)) (n : ℕ) :
    Summable
      (fun m : {m : ℕ // n ≤ m} ↦ (2 : ℝ) ^ (4 * (m : ℕ)) * (1 - (p : ℝ)) ^ ((m : ℕ) + 1)) :=
  summable_peierls_of_ratio_lt_one (by linarith) n

/-- Real-valued Peierls upper bound
$1 - P^{\rm ab}_n(p) \le \sum_{m = n}^\infty 2^{4m}(1 - p)^{m + 1}$ for $n \ge 1$ and
$p > 15 / 16$. -/
theorem one_sub_probab_le_tsum {n : ℕ} (hn : 1 ≤ n) {p : unitInterval} (hp : 15 / 16 < (p : ℝ)) :
    1 - probab n (p : ℝ) ≤
      ∑' m : {m : ℕ // n ≤ m}, (2 : ℝ) ^ (4 * (m : ℕ)) * (1 - (p : ℝ)) ^ ((m : ℕ) + 1) :=
  real_tsum_bound_of_finset (by linarith) (finset_bound_ab hn p)

/-- Summability of the Bob-starts Peierls geometric series
$\sum_{m = n}^\infty 2^{4m}(1 - p)^{m + 1}$ for $p > 15 / 16$. -/
theorem summable_peierls_Ab' {p : unitInterval} (hp : 15 / 16 < (p : ℝ)) (n : ℕ) :
    Summable
      (fun m : {m : ℕ // n ≤ m} ↦ (2 : ℝ) ^ (4 * (m : ℕ)) * (1 - (p : ℝ)) ^ ((m : ℕ) + 1)) :=
  summable_peierls_ab hp n

/-- Real-valued Peierls upper bound on Alice's winning probability in ${\rm Ab}'_n(p)$ for
$n \ge 1$ and $p > 15 / 16$. -/
theorem aliceWinProbAb'_le_tsum {n : ℕ} (hn : 1 ≤ n) {p : unitInterval} (hp : 15 / 16 < (p : ℝ)) :
    aliceWinProbAb' n (p : ℝ) ≤
      ∑' m : {m : ℕ // n ≤ m}, (2 : ℝ) ^ (4 * (m : ℕ)) * (1 - (p : ℝ)) ^ ((m : ℕ) + 1) :=
  real_tsum_bound_of_finset (by linarith) (finset_bound_Ab' hn p)

/-- Summability of the Bob-starts Peierls geometric series
$\sum_{m = n}^\infty 2^{6m}(1 - p)^{m + 1}$ for $p > 63 / 64$. -/
theorem summable_peierls_ab' {p : unitInterval} (hp : 63 / 64 < (p : ℝ)) (n : ℕ) :
    Summable
      (fun m : {m : ℕ // n ≤ m} ↦ (2 : ℝ) ^ (6 * (m : ℕ)) * (1 - (p : ℝ)) ^ ((m : ℕ) + 1)) :=
  summable_peierls_of_ratio_lt_one (by linarith) n

/-- Real-valued Peierls upper bound on Alice's winning probability in ${\rm ab}'_n(p)$ for
$n \ge 1$ and $p > 63 / 64$. -/
theorem aliceWinProbab'_le_tsum {n : ℕ} (hn : 1 ≤ n) {p : unitInterval} (hp : 63 / 64 < (p : ℝ)) :
    aliceWinProbab' n (p : ℝ) ≤
      ∑' m : {m : ℕ // n ≤ m}, (2 : ℝ) ^ (6 * (m : ℕ)) * (1 - (p : ℝ)) ^ ((m : ℕ) + 1) :=
  real_tsum_bound_of_finset (by linarith) (finset_bound_ab' hn p)

end RealSeriesBounds

/-! ### Asymptotic Winning-Probability Limits -/

section AsymptoticLimits

/-- For every $p \in (7 / 8, 1]$, Bob's winning probability $P^{\rm Ab}_n(p)$ tends to $1$ as
$n \to \infty$. -/
theorem probAb_tendsto_one_of_gt_seven_eighths {p : unitInterval} (hp : 7 / 8 < (p : ℝ)) :
    Tendsto (fun n ↦ probAb n (p : ℝ)) atTop (nhds 1) := by
  have hSub : Tendsto (fun n ↦ 1 - probAb n (p : ℝ)) atTop (nhds 0) :=
    tendsto_zero_of_peierls_bound (k := 3) (by linarith)
      (fun n _ ↦ by rw [one_sub_probAb_eq_aliceWin]; exact measureReal_nonneg)
      (fun n hn ↦ one_sub_probAb_le_tsum hn hp)
  have hOne : Tendsto (fun n ↦ 1 - (1 - probAb n (p : ℝ))) atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub hSub
  simpa using hOne

/-- For every $p \in (15 / 16, 1]$, Bob's winning probability $P^{\rm ab}_n(p)$ tends to $1$ as
$n \to \infty$. -/
theorem probab_tendsto_one_of_gt_fifteen_sixteenths {p : unitInterval} (hp : 15 / 16 < (p : ℝ)) :
    Tendsto (fun n ↦ probab n (p : ℝ)) atTop (nhds 1) := by
  have hSub : Tendsto (fun n ↦ 1 - probab n (p : ℝ)) atTop (nhds 0) :=
    tendsto_zero_of_peierls_bound (k := 4) (by linarith)
      (fun n _ ↦ by rw [one_sub_probab_eq_aliceWin]; exact measureReal_nonneg)
      (fun n hn ↦ one_sub_probab_le_tsum hn hp)
  have hOne : Tendsto (fun n ↦ 1 - (1 - probab n (p : ℝ))) atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub hSub
  simpa using hOne

/-- For every $p \in [0, 1 / 16)$, Bob's winning probability $P^{\rm aB}_n(p)$ tends to $0$ as
$n \to \infty$. -/
theorem probaB_tendsto_zero_of_lt_one_sixteenth {p : unitInterval} (hp : (p : ℝ) < 1 / 16) :
    Tendsto (fun n ↦ probaB n (p : ℝ)) atTop (nhds 0) := by
  let q : unitInterval := unitInterval.symm p
  have hqVal : (q : ℝ) = 1 - (p : ℝ) := unitInterval.coe_symm_eq p
  have hqGt : 15 / 16 < (q : ℝ) := by rw [hqVal]; linarith
  have hAb' : Tendsto (fun n ↦ aliceWinProbAb' n (q : ℝ)) atTop (nhds 0) :=
    tendsto_zero_of_peierls_bound (k := 4) (by linarith)
      (fun n _ ↦ by rw [aliceWinProbAb'_eq_aliceWin]; exact measureReal_nonneg)
      (fun n hn ↦ aliceWinProbAb'_le_tsum hn hqGt)
  refine hAb'.congr fun n ↦ ?_
  rw [hqVal, ← probaB_eq_aliceWinProbAb' n p]

/-- For every $p \in [0, 1 / 64)$, Bob's winning probability $P^{\rm ab}_n(p)$ tends to $0$ as
$n \to \infty$. -/
theorem probab_tendsto_zero_of_lt_one_sixty_fourth {p : unitInterval} (hp : (p : ℝ) < 1 / 64) :
    Tendsto (fun n ↦ probab n (p : ℝ)) atTop (nhds 0) := by
  let q : unitInterval := unitInterval.symm p
  have hqVal : (q : ℝ) = 1 - (p : ℝ) := unitInterval.coe_symm_eq p
  have hqGt : 63 / 64 < (q : ℝ) := by rw [hqVal]; linarith
  have hab' : Tendsto (fun n ↦ aliceWinProbab' n (q : ℝ)) atTop (nhds 0) :=
    tendsto_zero_of_peierls_bound (k := 6) (by linarith)
      (fun n _ ↦ by rw [aliceWinProbab'_eq_aliceWin]; exact measureReal_nonneg)
      (fun n hn ↦ aliceWinProbab'_le_tsum hn hqGt)
  refine hab'.congr fun n ↦ ?_
  rw [hqVal, ← probab_eq_aliceWinProbab' n p]

end AsymptoticLimits

end Papers.arxiv_2409_02660
