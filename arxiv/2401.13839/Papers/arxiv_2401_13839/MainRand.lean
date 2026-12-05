module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukasz Kowalik, "Edge-coloring sparse
   graphs with $\Delta$ colors in quasilinear time", arXiv:2401.13839,
   https://arxiv.org/abs/2401.13839. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_13839.RandLevel
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Randomized Quasilinear $\Delta$-Edge-Coloring Algorithm (Lemma 13, Theorem 1, Appendix A)

Formalization of the randomized parts of Lemma 13 (`lem:main`, `main.tex:724-757`),
Theorem 1 (`thm:main`, `main.tex:193-200, 780-793`), and Appendix A (`sec:whp`,
`main.tex:819-842`) of Łukasz Kowalik,
*Edge-coloring sparse graphs with $\Delta$ colors in quasilinear time* (`arXiv:2401.13839`):

- Randomized recursive algorithm `recursiveColorRandM` (`lem:main` part 1) achieving Las Vegas
  correctness, expected time `O(m * D * M^2 * log n)` (`recursiveColorRandM_spec`), and
  high-probability time `O(m * D * M^2 * log n)` (`recursiveColorRandM_whp`).
- Randomized main algorithm `mainColorRandM` (`thm:main` part 1) achieving Las Vegas correctness
  and `O(m * mad(G)^3 * log n)` expected (`mainColorRandM_expectedTime_le`) and high-probability
  time (`mainColorRandM_whp`, failure probability at most `n ^ (-κ)` for every `κ > 0`).
-/

public section

namespace Papers.arxiv_2401_13839

open SimpleGraph Cslib Cslib.Algorithms.Lean Cslib.Probability.PMF
open scoped ENNReal BigOperators

section RandomizedRecursive

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private theorem randWeak_subset_edges (H : SimpleGraph V) [DecidableRel H.Adj] (D : ℕ) :
    weakEdgeFinset H D ⊆ H.edgeFinset := by
  intro e he
  have hwk := (mem_weakEdgeFinset H).mp he
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_edgeFinset]
    rcases (isWeakEdge_mk_iff H D u v).mp hwk with h1 | h2
    · exact h1.1
    · exact (H.adj_comm u v).mpr h2.1

omit [DecidableEq V] in
private theorem randMaxDegree_le_of_le {H' H : SimpleGraph V}
    [DecidableRel H'.Adj] [DecidableRel H.Adj] (hle : H' ≤ H) :
    H'.maxDegree ≤ H.maxDegree := by
  classical
  by_cases hV : Nonempty V
  · obtain ⟨v, hv⟩ := H'.exists_maximal_degree_vertex
    rw [hv]
    have hdeg : H'.degree v ≤ H.degree v := by
      rw [← H'.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree]
      exact Finset.card_le_card fun u hu ↦
        (H.mem_neighborFinset v u).mpr (hle ((H'.mem_neighborFinset v u).mp hu))
    exact hdeg.trans (H.degree_le_maxDegree v)
  · rw [not_nonempty_iff] at hV
    have h0 : H'.maxDegree = 0 := by
      rw [SimpleGraph.maxDegree_eq_zero_iff]
      ext a b; exact hV.elim a
    omega

private theorem randMaxDegree_graphOfEdges_congr {E₁ E₂ : Finset (Sym2 V)} (h : E₁ = E₂) :
    (graphOfEdges E₁).maxDegree = (graphOfEdges E₂).maxDegree := by
  subst h; rfl

private noncomputable def randPeelEdges (H : SimpleGraph V) [DecidableRel H.Adj]
    (D : ℕ) (M : ℝ) : Finset (Sym2 V) :=
  if H.maxDegree < D then H.edgeFinset
  else ((weakEdgeFinset H D).toList.take
    (Nat.ceil ((H.edgeFinset.card : ℝ) / (2 * M ^ 2)))).toFinset

private theorem randPeelEdges_subset_weak (H : SimpleGraph V) [DecidableRel H.Adj]
    (D : ℕ) (M : ℝ) : randPeelEdges H D M ⊆ weakEdgeFinset H D := by
  dsimp only [randPeelEdges]
  split_ifs with hlt
  · rw [weakEdgeFinset_eq_edgeFinset_of_maxDegree_lt H hlt]
  · intro e he
    exact Finset.mem_toList.mp (List.mem_of_mem_take (List.mem_toFinset.mp he))

private theorem randPeelEdges_subset_edges (H : SimpleGraph V) [DecidableRel H.Adj]
    (D : ℕ) (M : ℝ) : randPeelEdges H D M ⊆ H.edgeFinset :=
  (randPeelEdges_subset_weak H D M).trans (randWeak_subset_edges H D)

private theorem randRecH'_maxDegree_le (H : SimpleGraph V) [DecidableRel H.Adj]
    {D : ℕ} (M : ℝ) (hHD : H.maxDegree ≤ D) :
    (graphOfEdges (H.edgeFinset \ randPeelEdges H D M)).maxDegree ≤ D :=
  (randMaxDegree_le_of_le (graphOfEdges_le_of_subset Finset.sdiff_subset)).trans hHD

private theorem randRecH'_maxAverageDegree_le (H : SimpleGraph V) [DecidableRel H.Adj]
    (D : ℕ) {M : ℝ} (hHM : H.maxAverageDegree ≤ M) :
    (graphOfEdges (H.edgeFinset \ randPeelEdges H D M)).maxAverageDegree ≤ M :=
  (SimpleGraph.maxAverageDegree_mono (graphOfEdges_le_of_subset Finset.sdiff_subset)).trans hHM

/-- **Randomized recursive algorithm (Lemma 13, part 1)** (`lem:main`, `main.tex:724-757`):
given a subgraph `H` (`H.maxDegree ≤ D`, `H.maxAverageDegree ≤ M`, `2 * M ≤ D`), peels `Ew`
(all of `H` when `H.maxDegree < D`, else `⌈|E(H)| / (2 * M^2)⌉` weak edges), recursively colors
`H' = H - Ew`, and colors `Ew` in random order using `randColorRemainingM`. -/
noncomputable def recursiveColorRandM (D : ℕ) (M : ℝ) :
    (fuel : ℕ) → (H : SimpleGraph V) → [DecidableRel H.Adj] →
    (hHD : H.maxDegree ≤ D) → (hHM : H.maxAverageDegree ≤ M) → (hMD : 2 * M ≤ (D : ℝ)) →
    ProbComp (TimeM ℕ (PartialEdgeColoring H D))
  | 0, H, _, _, _, _ => pure (pure (PartialEdgeColoring.empty H D))
  | fuel + 1, H, _, hHD, hHM, hMD =>
    if _hne : H.edgeFinset.Nonempty then
      let Ew := randPeelEdges H D M
      let H' := graphOfEdges (H.edgeFinset \ Ew)
      probTimeTick (4 * H.edgeFinset.card + 1)
        (probTimeBind
          (recursiveColorRandM D M fuel H' (randRecH'_maxDegree_le H M hHD)
            (randRecH'_maxAverageDegree_le H D hHM) hMD)
          fun π' ↦
            let π_lift := liftPartialColoring (graphOfEdges_le_of_subset Finset.sdiff_subset) π'
            if π'.uncoloredEdges = ∅ then
              randColorRemainingM H hHD π_lift
            else
              pure (pure π_lift))
    else
      pure (pure (PartialEdgeColoring.empty H D))

/-- **Lemma 13 (part 1, Las Vegas correctness and expected time)** (`lem:main`, `main.tex:724-757`):
for every finite simple graph `H` (`H.maxDegree ≤ D`, `H.maxAverageDegree ≤ M`, `2 * M ≤ D`,
`H.edgeFinset.card ≤ fuel`, and `1 ≤ log |V|`), every output in the support of
`recursiveColorRandM` is a total `D`-edge-coloring (`uncoloredEdges = ∅`), and its expected
running time is at most `60 * |E(H)| * D * M^2 * log |V|`. -/
theorem recursiveColorRandM_spec (D : ℕ) (M : ℝ) :
    ∀ (fuel : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj]
      (hHD : H.maxDegree ≤ D) (hHM : H.maxAverageDegree ≤ M) (hMD : 2 * M ≤ (D : ℝ)),
      H.edgeFinset.card ≤ fuel →
      (1 : ℝ) ≤ Real.log (Fintype.card V : ℝ) →
      (∀ r ∈ (ProbComp.eval (recursiveColorRandM D M fuel H hHD hHM hMD)).support,
        r.ret.uncoloredEdges = ∅) ∧
      expectedTime (recursiveColorRandM D M fuel H hHD hHM hMD) ≤
        ENNReal.ofReal (60 * (H.edgeFinset.card : ℝ) * (D : ℝ) * M ^ 2 *
          Real.log (Fintype.card V : ℝ)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro H _ hHD hHM hMD hle _
    have h0 : H.edgeFinset = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hle)
    refine ⟨fun r hr ↦ ?_, ?_⟩
    · rw [recursiveColorRandM, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hr
      subst hr
      rw [TimeM.ret_pure, PartialEdgeColoring.uncoloredEdges_empty, h0]
    · rw [recursiveColorRandM, expectedTime_pure]; simp
  | succ fuel ih =>
    intro H _ hHD hHM hMD hle hlog
    by_cases hne : H.edgeFinset.Nonempty
    · have hmad1 : (1 : ℝ) ≤ H.maxAverageDegree :=
        one_le_maxAverageDegree_of_edgeFinset_nonempty hne
      have hM1 : (1 : ℝ) ≤ M := hmad1.trans hHM
      have hD2 : 2 ≤ D := by
        have : (2 : ℝ) ≤ (D : ℝ) := by linarith
        exact_mod_cast this
      have hD2_r : (2 : ℝ) ≤ (D : ℝ) := by linarith
      have hm_pos : 1 ≤ H.edgeFinset.card := Finset.card_pos.mpr hne
      set allWeak := weakEdgeFinset H D
      have hweak_ge := card_weakEdgeFinset_subgraph_ge hne hHD hHM hMD
      set cap : ℕ := Nat.ceil ((H.edgeFinset.card : ℝ) / (2 * M ^ 2))
      have hcap_le_weak : cap ≤ allWeak.card := Nat.ceil_le.mpr hweak_ge
      have hcap_pos : 1 ≤ cap :=
        Nat.ceil_pos.mpr (div_pos (Nat.cast_pos.mpr hm_pos) (by positivity))
      set Ew : Finset (Sym2 V) := randPeelEdges H D M
      have hEw_sub_weak : Ew ⊆ allWeak := randPeelEdges_subset_weak H D M
      have hEw_sub_edges : Ew ⊆ H.edgeFinset := randPeelEdges_subset_edges H D M
      have hEw_pos : 1 ≤ Ew.card := by
        dsimp only [Ew, randPeelEdges]
        split_ifs with hlt
        · exact hm_pos
        · rw [List.toFinset_card_of_nodup
            ((Finset.nodup_toList allWeak).sublist (List.take_sublist _ _)),
            List.length_take, Finset.length_toList]
          omega
      set H' := graphOfEdges (H.edgeFinset \ Ew)
      have hH'_edges : H'.edgeFinset.card + Ew.card = H.edgeFinset.card := by
        rw [edgeFinset_graphOfEdges Finset.sdiff_subset]
        exact Finset.card_sdiff_add_card_eq_card hEw_sub_edges
      set recP := recursiveColorRandM D M fuel H' (randRecH'_maxDegree_le H M hHD)
        (randRecH'_maxAverageDegree_le H D hHM) hMD
      have hrun : recursiveColorRandM D M (fuel + 1) H hHD hHM hMD =
          probTimeTick (4 * H.edgeFinset.card + 1)
            (probTimeBind recP fun π' ↦
              let π_lift := liftPartialColoring (graphOfEdges_le_of_subset Finset.sdiff_subset) π'
              if π'.uncoloredEdges = ∅ then
                randColorRemainingM H hHD π_lift
              else
                pure (pure π_lift)) := by
        conv_lhs => unfold recursiveColorRandM
        exact dite_eq_left hne
      rw [hrun]
      have hih := ih H' (randRecH'_maxDegree_le H M hHD)
        (randRecH'_maxAverageDegree_le H D hHM) hMD (by omega) hlog
      have hH'_r : (H'.edgeFinset.card : ℝ) + (Ew.card : ℝ) = (H.edgeFinset.card : ℝ) := by
        exact_mod_cast hH'_edges
      have hm_le_tele : (H.edgeFinset.card : ℝ) ≤ 2 * M ^ 2 * (Ew.card : ℝ) := by
        by_cases hlt : H.maxDegree < D
        · have hEq : Ew = H.edgeFinset := by simp only [Ew, randPeelEdges, hlt, ↓reduceIte]
          have hm_nn : (0 : ℝ) ≤ (H.edgeFinset.card : ℝ) := Nat.cast_nonneg _
          have hM2 : (1 : ℝ) ≤ 2 * M ^ 2 := by nlinarith only [hM1]
          rw [hEq]; nlinarith only [hM2, hm_nn]
        · have hEw_eq : Ew.card = cap := by
            have hEw_def : Ew = (allWeak.toList.take cap).toFinset := by
              simp only [Ew, randPeelEdges, hlt, ↓reduceIte, allWeak, cap]
            rw [hEw_def, List.toFinset_card_of_nodup
              ((Finset.nodup_toList allWeak).sublist (List.take_sublist _ _)),
              List.length_take, Finset.length_toList]
            omega
          rw [hEw_eq]
          have h := (div_le_iff₀ (show (0 : ℝ) < 2 * M ^ 2 by positivity)).mp
            (Nat.le_ceil ((H.edgeFinset.card : ℝ) / (2 * M ^ 2)))
          linarith only [h]
      refine ⟨?_, ?_⟩
      · intro r hr
        rw [mem_support_probTimeTick_iff] at hr
        obtain ⟨r₀, hr₀, rfl⟩ := hr
        rw [mem_support_probTimeBind_iff] at hr₀
        obtain ⟨r₁, hr₁, r₂, hr₂, rfl⟩ := hr₀
        have hfull' := hih.1 r₁ hr₁
        simp only [hfull', ↓reduceIte] at hr₂
        have hu_eq := uncoloredEdges_liftPartialColoring hEw_sub_edges r₁.ret hfull'
        dsimp only
        exact randColorRemainingM_support H hHD _
          (fun e he ↦ (mem_weakEdgeFinset H).mp (hEw_sub_weak (hu_eq ▸ he))) hr₂
      · rw [expectedTime_probTimeTick]
        let cont : PartialEdgeColoring H' D → ProbComp (TimeM ℕ (PartialEdgeColoring H D)) :=
          fun π' ↦
            let π_lift := liftPartialColoring (graphOfEdges_le_of_subset Finset.sdiff_subset) π'
            if π'.uncoloredEdges = ∅ then
              randColorRemainingM H hHD π_lift
            else
              pure (pure π_lift)
        have hcont : ∀ r₁ ∈ (ProbComp.eval recP).support,
            expectedTime (cont r₁.ret) ≤
            ENNReal.ofReal (25 * (D : ℝ) * (H.edgeFinset.card : ℝ) *
              Real.log (Fintype.card V : ℝ)) := by
          intro r₁ hr₁
          dsimp only [cont]
          have hfull' := hih.1 r₁ hr₁
          simp only [hfull', ↓reduceIte]
          have hu_eq := uncoloredEdges_liftPartialColoring hEw_sub_edges r₁.ret hfull'
          exact expectedTime_randColorRemainingM_le H hHD hD2 _
            (fun e he ↦ (mem_weakEdgeFinset H).mp (hEw_sub_weak (hu_eq ▸ he))) hlog
        have hbind := expectedTime_probTimeBind_le recP cont hcont
        have hcast_prep : ((4 * H.edgeFinset.card + 1 : ℕ) : ℝ≥0∞) =
            ENNReal.ofReal (4 * (H.edgeFinset.card : ℝ) + 1) := by
          rw [← ENNReal.ofReal_natCast]; push_cast; rfl
        calc ((4 * H.edgeFinset.card + 1 : ℕ) : ℝ≥0∞) +
              expectedTime (probTimeBind recP _)
            ≤ ENNReal.ofReal (4 * (H.edgeFinset.card : ℝ) + 1) +
              (ENNReal.ofReal (60 * (H'.edgeFinset.card : ℝ) * (D : ℝ) * M ^ 2 *
                  Real.log (Fintype.card V : ℝ)) +
                ENNReal.ofReal (25 * (D : ℝ) * (H.edgeFinset.card : ℝ) *
                  Real.log (Fintype.card V : ℝ))) := by
                rw [hcast_prep]
                exact add_le_add_right (hbind.trans (add_le_add_left hih.2 _)) _
          _ = ENNReal.ofReal ((4 * (H.edgeFinset.card : ℝ) + 1) +
                60 * (H'.edgeFinset.card : ℝ) * (D : ℝ) * M ^ 2 * Real.log (Fintype.card V : ℝ) +
                25 * (D : ℝ) * (H.edgeFinset.card : ℝ) * Real.log (Fintype.card V : ℝ)) := by
                rw [← ENNReal.ofReal_add (by positivity) (by positivity),
                  ← ENNReal.ofReal_add (by positivity) (by positivity)]
                congr 1; ring
          _ ≤ ENNReal.ofReal (60 * (H.edgeFinset.card : ℝ) * (D : ℝ) * M ^ 2 *
                Real.log (Fintype.card V : ℝ)) := by
                refine ENNReal.ofReal_le_ofReal ?_
                have hprep_le : 4 * (H.edgeFinset.card : ℝ) + 1 ≤
                    5 * (D : ℝ) * (H.edgeFinset.card : ℝ) * Real.log (Fintype.card V : ℝ) := by
                  have hm1_r : (1 : ℝ) ≤ (H.edgeFinset.card : ℝ) := Nat.one_le_cast.mpr hm_pos
                  have hDlog : (2 : ℝ) ≤ (D : ℝ) * Real.log (Fintype.card V : ℝ) := by
                    nlinarith only [hD2_r, hlog]
                  nlinarith only [hm1_r, hDlog]
                have hlevel : 30 * (D : ℝ) * (H.edgeFinset.card : ℝ) *
                      Real.log (Fintype.card V : ℝ) ≤
                    60 * (Ew.card : ℝ) * (D : ℝ) * M ^ 2 * Real.log (Fintype.card V : ℝ) := by
                  have h1 := mul_le_mul_of_nonneg_left hm_le_tele
                    (show 0 ≤ 30 * (D : ℝ) * Real.log (Fintype.card V : ℝ) by positivity)
                  linarith only [h1]
                have htele : 60 * (H'.edgeFinset.card : ℝ) * (D : ℝ) * M ^ 2 *
                      Real.log (Fintype.card V : ℝ) +
                    60 * (Ew.card : ℝ) * (D : ℝ) * M ^ 2 * Real.log (Fintype.card V : ℝ) =
                    60 * (H.edgeFinset.card : ℝ) * (D : ℝ) * M ^ 2 *
                      Real.log (Fintype.card V : ℝ) := by
                  rw [← hH'_r]; ring
                linarith only [hprep_le, hlevel, htele]
    · have hrun : recursiveColorRandM D M (fuel + 1) H hHD hHM hMD =
          pure (pure (PartialEdgeColoring.empty H D)) := by
        conv_lhs => unfold recursiveColorRandM
        exact dite_eq_right hne
      rw [hrun]
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨fun r hr ↦ ?_, ?_⟩
      · rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hr
        subst hr
        rw [TimeM.ret_pure, PartialEdgeColoring.uncoloredEdges_empty, hne]
      · rw [expectedTime_pure]; simp

/-- Monotonicity of exceedance tail probability in the threshold `B`. -/
private theorem toOuterMeasure_gt_mono {α : Type*} (m : ProbComp (TimeM ℕ α)) {B₁ B₂ : ℝ}
    (hle : B₁ ≤ B₂) :
    ((ProbComp.eval m).toOuterMeasure {r | B₂ < (r.time : ℝ)}).toReal ≤
      ((ProbComp.eval m).toOuterMeasure {r | B₁ < (r.time : ℝ)}).toReal :=
  ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
    ((ProbComp.eval m).toOuterMeasure.mono fun _ hr ↦ lt_of_le_of_lt hle hr)

/-- **Lemma 13 (part 1, Appendix A high-probability bound)** (`lem:main`, `sec:whp`,
`main.tex:724-731, 819-842`): for every `κ > 0`, `recursiveColorRandM` exceeds time
`(56 * κ + 232) * |E(H)| * D * M^2 * log |V|` with probability at most
`|E(H)| * |V| ^ (-(κ + 3))`. -/
theorem recursiveColorRandM_whp (D : ℕ) (M : ℝ) :
    ∀ (fuel : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj]
      (hHD : H.maxDegree ≤ D) (hHM : H.maxAverageDegree ≤ M) (hMD : 2 * M ≤ (D : ℝ)),
      H.edgeFinset.card ≤ fuel →
      (1 : ℝ) ≤ Real.log (Fintype.card V : ℝ) →
      ∀ {κ : ℝ}, 0 < κ →
        ((ProbComp.eval (recursiveColorRandM D M fuel H hHD hHM hMD)).toOuterMeasure
          {r | (56 * κ + 232) * (H.edgeFinset.card : ℝ) * (D : ℝ) * M ^ 2 *
            Real.log (Fintype.card V : ℝ) < (r.time : ℝ)}).toReal ≤
          (H.edgeFinset.card : ℝ) * (Fintype.card V : ℝ) ^ (-(κ + 3)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro H _ hHD hHM hMD hle _ κ _
    have h0 : H.edgeFinset = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hle)
    rw [recursiveColorRandM, ProbComp.eval_pure, h0, Finset.card_empty, Nat.cast_zero, zero_mul]
    simp only [mul_zero, zero_mul, PMF.toOuterMeasure_pure_apply]
    have hnot : (pure (PartialEdgeColoring.empty H D) : TimeM ℕ (PartialEdgeColoring H D)) ∉
        {r : TimeM ℕ (PartialEdgeColoring H D) | (0 : ℝ) < (r.time : ℝ)} := by
      simp [TimeM.time_pure]
    simp only [hnot, ↓reduceIte, ENNReal.toReal_zero]
    exact le_rfl
  | succ fuel ih =>
    intro H _ hHD hHM hMD hle hlog κ hκ
    have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
      by_contra hle0; push Not at hle0
      have h0 : Fintype.card V = 0 := by exact_mod_cast le_antisymm hle0 (Nat.cast_nonneg _)
      rw [h0] at hlog; norm_num at hlog
    by_cases hne : H.edgeFinset.Nonempty
    · have hmad1 : (1 : ℝ) ≤ H.maxAverageDegree :=
        one_le_maxAverageDegree_of_edgeFinset_nonempty hne
      have hM1 : (1 : ℝ) ≤ M := hmad1.trans hHM
      have hD2 : 2 ≤ D := by
        have : (2 : ℝ) ≤ (D : ℝ) := by linarith
        exact_mod_cast this
      have hD2_r : (2 : ℝ) ≤ (D : ℝ) := by linarith
      have hm_pos : 1 ≤ H.edgeFinset.card := Finset.card_pos.mpr hne
      set allWeak := weakEdgeFinset H D
      have hweak_ge := card_weakEdgeFinset_subgraph_ge hne hHD hHM hMD
      set cap : ℕ := Nat.ceil ((H.edgeFinset.card : ℝ) / (2 * M ^ 2))
      have hcap_le_weak : cap ≤ allWeak.card := Nat.ceil_le.mpr hweak_ge
      have hcap_pos : 1 ≤ cap :=
        Nat.ceil_pos.mpr (div_pos (Nat.cast_pos.mpr hm_pos) (by positivity))
      set Ew : Finset (Sym2 V) := randPeelEdges H D M
      have hEw_sub_weak : Ew ⊆ allWeak := randPeelEdges_subset_weak H D M
      have hEw_sub_edges : Ew ⊆ H.edgeFinset := randPeelEdges_subset_edges H D M
      have hEw_pos : 1 ≤ Ew.card := by
        dsimp only [Ew, randPeelEdges]
        split_ifs with hlt
        · exact hm_pos
        · rw [List.toFinset_card_of_nodup
            ((Finset.nodup_toList allWeak).sublist (List.take_sublist _ _)),
            List.length_take, Finset.length_toList]
          omega
      set H' := graphOfEdges (H.edgeFinset \ Ew)
      have hH'_edges : H'.edgeFinset.card + Ew.card = H.edgeFinset.card := by
        rw [edgeFinset_graphOfEdges Finset.sdiff_subset]
        exact Finset.card_sdiff_add_card_eq_card hEw_sub_edges
      have hH'_r : (H'.edgeFinset.card : ℝ) + (Ew.card : ℝ) = (H.edgeFinset.card : ℝ) := by
        exact_mod_cast hH'_edges
      have hm_le_tele : (H.edgeFinset.card : ℝ) ≤ 2 * M ^ 2 * (Ew.card : ℝ) := by
        by_cases hlt : H.maxDegree < D
        · have hEq : Ew = H.edgeFinset := by simp only [Ew, randPeelEdges, hlt, ↓reduceIte]
          have hm_nn : (0 : ℝ) ≤ (H.edgeFinset.card : ℝ) := Nat.cast_nonneg _
          have hM2 : (1 : ℝ) ≤ 2 * M ^ 2 := by nlinarith only [hM1]
          rw [hEq]; nlinarith only [hM2, hm_nn]
        · have hEw_eq : Ew.card = cap := by
            have hEw_def : Ew = (allWeak.toList.take cap).toFinset := by
              simp only [Ew, randPeelEdges, hlt, ↓reduceIte, allWeak, cap]
            rw [hEw_def, List.toFinset_card_of_nodup
              ((Finset.nodup_toList allWeak).sublist (List.take_sublist _ _)),
              List.length_take, Finset.length_toList]
            omega
          rw [hEw_eq]
          have h := (div_le_iff₀ (show (0 : ℝ) < 2 * M ^ 2 by positivity)).mp
            (Nat.le_ceil ((H.edgeFinset.card : ℝ) / (2 * M ^ 2)))
          linarith only [h]
      set recP := recursiveColorRandM D M fuel H' (randRecH'_maxDegree_le H M hHD)
        (randRecH'_maxAverageDegree_le H D hHM) hMD
      have hrun : recursiveColorRandM D M (fuel + 1) H hHD hHM hMD =
          probTimeTick (4 * H.edgeFinset.card + 1)
            (probTimeBind recP fun π' ↦
              let π_lift := liftPartialColoring (graphOfEdges_le_of_subset Finset.sdiff_subset) π'
              if π'.uncoloredEdges = ∅ then
                randColorRemainingM H hHD π_lift
              else
                pure (pure π_lift)) := by
        conv_lhs => unfold recursiveColorRandM
        exact dite_eq_left hne
      rw [hrun]
      have hih_rec := ih H' (randRecH'_maxDegree_le H M hHD)
        (randRecH'_maxAverageDegree_le H D hHM) hMD (by omega) hlog hκ
      have hspec_rec := recursiveColorRandM_spec D M fuel H' (randRecH'_maxDegree_le H M hHD)
        (randRecH'_maxAverageDegree_le H D hHM) hMD (by omega) hlog
      set B_rec : ℝ := (56 * κ + 232) * (H'.edgeFinset.card : ℝ) * (D : ℝ) * M ^ 2 *
        Real.log (Fintype.card V : ℝ)
      set B_lvl : ℝ := (28 * κ + 111) * (D : ℝ) * (H.edgeFinset.card : ℝ) *
        Real.log (Fintype.card V : ℝ)
      set B_tot : ℝ := (56 * κ + 232) * (H.edgeFinset.card : ℝ) * (D : ℝ) * M ^ 2 *
        Real.log (Fintype.card V : ℝ)
      have hB_le : ((4 * H.edgeFinset.card + 1 : ℕ) : ℝ) + (B_rec + B_lvl) ≤ B_tot := by
        push_cast
        have hprep_le : 4 * (H.edgeFinset.card : ℝ) + 1 ≤
            5 * (D : ℝ) * (H.edgeFinset.card : ℝ) * Real.log (Fintype.card V : ℝ) := by
          have hm1_r : (1 : ℝ) ≤ (H.edgeFinset.card : ℝ) := Nat.one_le_cast.mpr hm_pos
          have hDlog : (2 : ℝ) ≤ (D : ℝ) * Real.log (Fintype.card V : ℝ) := by
            nlinarith only [hD2_r, hlog]
          nlinarith only [hm1_r, hDlog]
        have hstep_le : (28 * κ + 116) * (D : ℝ) * (H.edgeFinset.card : ℝ) *
              Real.log (Fintype.card V : ℝ) ≤
            (56 * κ + 232) * (Ew.card : ℝ) * (D : ℝ) * M ^ 2 * Real.log (Fintype.card V : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_left hm_le_tele
            (show 0 ≤ (28 * κ + 116) * (D : ℝ) * Real.log (Fintype.card V : ℝ) by positivity)
          linarith only [h1]
        have htele : B_rec + (56 * κ + 232) * (Ew.card : ℝ) * (D : ℝ) * M ^ 2 *
              Real.log (Fintype.card V : ℝ) = B_tot := by
          dsimp only [B_rec, B_tot]
          rw [← hH'_r]; ring
        dsimp only [B_lvl]
        linarith only [hprep_le, hstep_le, htele]
      have hprob_sum :
          (H'.edgeFinset.card : ℝ) * (Fintype.card V : ℝ) ^ (-(κ + 3)) +
            (Fintype.card V : ℝ) ^ (-(κ + 3)) ≤
          (H.edgeFinset.card : ℝ) * (Fintype.card V : ℝ) ^ (-(κ + 3)) := by
        have hle1 : (H'.edgeFinset.card : ℝ) + 1 ≤ (H.edgeFinset.card : ℝ) := by
          have : H'.edgeFinset.card + 1 ≤ H.edgeFinset.card := by omega
          exact_mod_cast this
        have hnn := Real.rpow_nonneg hn_pos.le (-(κ + 3))
        have h1 := mul_le_mul_of_nonneg_right hle1 hnn
        linarith only [h1]
      refine (toOuterMeasure_gt_mono _ hB_le).trans ?_
      refine (toOuterMeasure_probTimeTick_gt_le _ _).trans ?_
      refine (toOuterMeasure_probTimeBind_gt_le recP _
        (Real.rpow_nonneg hn_pos.le _) hih_rec fun r₁ hr₁ ↦ ?_).trans hprob_sum
      dsimp only
      have hfull' := hspec_rec.1 r₁ hr₁
      simp only [hfull', ↓reduceIte]
      have hu_eq := uncoloredEdges_liftPartialColoring hEw_sub_edges r₁.ret hfull'
      have hge := randColorRemainingM_whp H hHD hD2 _
        (fun e he ↦ (mem_weakEdgeFinset H).mp (hEw_sub_weak (hu_eq ▸ he))) hne hlog hκ
      refine (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
        ((ProbComp.eval _).toOuterMeasure.mono fun _ h ↦
          le_of_lt (show B_lvl < _ from h))).trans hge
    · have hrun : recursiveColorRandM D M (fuel + 1) H hHD hHM hMD =
          pure (pure (PartialEdgeColoring.empty H D)) := by
        conv_lhs => unfold recursiveColorRandM
        exact dite_eq_right hne
      rw [hrun]
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [ProbComp.eval_pure, hne, Finset.card_empty, Nat.cast_zero, zero_mul]
      simp only [mul_zero, zero_mul, PMF.toOuterMeasure_pure_apply]
      have hnot : (pure (PartialEdgeColoring.empty H D) : TimeM ℕ (PartialEdgeColoring H D)) ∉
          {r : TimeM ℕ (PartialEdgeColoring H D) | (0 : ℝ) < (r.time : ℝ)} := by
        simp [TimeM.time_pure]
      simp only [hnot, ↓reduceIte, ENNReal.toReal_zero, le_rfl]

end RandomizedRecursive

section RandomizedMain

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Helper: color a list of subgraphs `Es` sequentially using `recursiveColorRandM`, returning
the dependent array of total `Δ(H_i)`-edge-colorings and the total tick count. -/
private noncomputable def colorPartListRandM (G : SimpleGraph V) [DecidableRel G.Adj]
    (hlog : (1 : ℝ) ≤ Real.log (Fintype.card V : ℝ)) :
    (Es : List (Finset (Sym2 V))) →
    (hsub : ∀ E ∈ Es, E ⊆ G.edgeFinset) →
    (hΔ : ∀ E ∈ Es, 2 * G.maxAverageDegree ≤ ((graphOfEdges E).maxDegree : ℝ)) →
    ProbComp (TimeM ℕ (∀ i : Fin Es.length,
      (graphOfEdges (Es[i.1]'i.2)).EdgeColoring (Fin (graphOfEdges (Es[i.1]'i.2)).maxDegree)))
  | [], _, _ => pure (pure fun i ↦ Fin.elim0 i)
  | E :: rest, hsub, hΔ =>
    let H := graphOfEdges E
    have hH_le : H ≤ G := graphOfEdges_le_of_subset (hsub E List.mem_cons_self)
    have hH_mad : H.maxAverageDegree ≤ G.maxAverageDegree := SimpleGraph.maxAverageDegree_mono hH_le
    have hH_Δ : 2 * G.maxAverageDegree ≤ (H.maxDegree : ℝ) := hΔ E List.mem_cons_self
    let runH := recursiveColorRandM H.maxDegree G.maxAverageDegree H.edgeFinset.card
      H le_rfl hH_mad hH_Δ
    let runRest := colorPartListRandM G hlog rest
      (fun E' hE' ↦ hsub E' (List.mem_cons_of_mem E hE'))
      (fun E' hE' ↦ hΔ E' (List.mem_cons_of_mem E hE'))
    probTimeBind runH fun πH ↦
      probTimeBind runRest fun colsRest ↦
        if hfull : πH.uncoloredEdges = ∅ then
          let colH : H.EdgeColoring (Fin H.maxDegree) :=
            πH.toEdgeColoring fun e he ↦ by
              by_contra hns
              have hmem : e ∈ πH.uncoloredEdges :=
                πH.mem_uncoloredEdges.mpr ⟨he, Option.not_isSome_iff_eq_none.mp hns⟩
              rw [hfull] at hmem
              exact Finset.notMem_empty e hmem
          pure (pure fun i ↦
            match i with
            | ⟨0, _⟩ => colH
            | ⟨j + 1, hj⟩ => colsRest ⟨j, Nat.lt_of_succ_lt_succ hj⟩)
        else
          -- Unreachable on support (by `recursiveColorRandM_spec`); return deterministic coloring.
          let πDet := (recursiveColorDetM H.maxDegree G.maxAverageDegree H.edgeFinset.card
            H le_rfl hH_mad hH_Δ).ret
          have hdet_full := (recursiveColorDetM_spec H.maxDegree G.maxAverageDegree
            H.edgeFinset.card H le_rfl hH_mad hH_Δ le_rfl hlog).1
          let colH : H.EdgeColoring (Fin H.maxDegree) :=
            πDet.toEdgeColoring fun e he ↦ by
              by_contra hns
              have hmem : e ∈ πDet.uncoloredEdges :=
                πDet.mem_uncoloredEdges.mpr ⟨he, Option.not_isSome_iff_eq_none.mp hns⟩
              rw [hdet_full] at hmem
              exact Finset.notMem_empty e hmem
          pure (pure fun i ↦
            match i with
            | ⟨0, _⟩ => colH
            | ⟨j + 1, hj⟩ => colsRest ⟨j, Nat.lt_of_succ_lt_succ hj⟩)

/-- Expected time bound for `colorPartListRandM` across a list of parts `Es` with
`Δ(H_i) ≤ 6 * mad(G)`. -/
private theorem expectedTime_colorPartListRandM_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (hlog : (1 : ℝ) ≤ Real.log (Fintype.card V : ℝ)) :
    ∀ (Es : List (Finset (Sym2 V)))
      (hsub : ∀ E ∈ Es, E ⊆ G.edgeFinset)
      (hΔ : ∀ E ∈ Es, 2 * G.maxAverageDegree ≤ ((graphOfEdges E).maxDegree : ℝ)),
      (∀ E ∈ Es, ((graphOfEdges E).maxDegree : ℝ) ≤ 6 * G.maxAverageDegree) →
      expectedTime (colorPartListRandM G hlog Es hsub hΔ) ≤
        ENNReal.ofReal (360 * ((Es.map fun E ↦ (graphOfEdges E).edgeFinset.card).sum : ℝ) *
          G.maxAverageDegree ^ 3 * Real.log (Fintype.card V : ℝ))
  | [], _, _, _ => by
    rw [colorPartListRandM, expectedTime_pure]; simp
  | E :: rest, hsub, hΔ, hΔ_le => by
    unfold colorPartListRandM
    set H := graphOfEdges E
    have hH_le : H ≤ G := graphOfEdges_le_of_subset (hsub E List.mem_cons_self)
    have hH_mad : H.maxAverageDegree ≤ G.maxAverageDegree := SimpleGraph.maxAverageDegree_mono hH_le
    have hH_Δ : 2 * G.maxAverageDegree ≤ (H.maxDegree : ℝ) := hΔ E List.mem_cons_self
    have hspecH := (recursiveColorRandM_spec H.maxDegree G.maxAverageDegree H.edgeFinset.card
      H le_rfl hH_mad hH_Δ le_rfl hlog).2
    have hmad_nn : 0 ≤ G.maxAverageDegree := by
      have h1 : 0 ≤ (H.maxDegree : ℝ) := Nat.cast_nonneg _
      have h2 := hΔ_le E List.mem_cons_self
      linarith
    have hH_bound : expectedTime (recursiveColorRandM H.maxDegree G.maxAverageDegree
        H.edgeFinset.card H le_rfl hH_mad hH_Δ) ≤
        ENNReal.ofReal (360 * (H.edgeFinset.card : ℝ) * G.maxAverageDegree ^ 3 *
          Real.log (Fintype.card V : ℝ)) := by
      refine hspecH.trans (ENNReal.ofReal_le_ofReal ?_)
      have hD6 := hΔ_le E List.mem_cons_self
      have h1 : 60 * (H.edgeFinset.card : ℝ) * (H.maxDegree : ℝ) * G.maxAverageDegree ^ 2 *
            Real.log (Fintype.card V : ℝ) ≤
          60 * (H.edgeFinset.card : ℝ) * (6 * G.maxAverageDegree) * G.maxAverageDegree ^ 2 *
            Real.log (Fintype.card V : ℝ) := by
        have hnn : 0 ≤ 60 * (H.edgeFinset.card : ℝ) * G.maxAverageDegree ^ 2 *
            Real.log (Fintype.card V : ℝ) := by positivity
        have := mul_le_mul_of_nonneg_right hD6 hnn
        linarith
      linarith
    have ih := expectedTime_colorPartListRandM_le G hlog rest
      (fun E' hE' ↦ hsub E' (List.mem_cons_of_mem E hE'))
      (fun E' hE' ↦ hΔ E' (List.mem_cons_of_mem E hE'))
      (fun E' hE' ↦ hΔ_le E' (List.mem_cons_of_mem E hE'))
    dsimp only
    have hsum_eq :
        ENNReal.ofReal (360 * (H.edgeFinset.card : ℝ) * G.maxAverageDegree ^ 3 *
            Real.log (Fintype.card V : ℝ)) +
          ENNReal.ofReal (360 * ((rest.map fun E ↦ (graphOfEdges E).edgeFinset.card).sum : ℝ) *
            G.maxAverageDegree ^ 3 * Real.log (Fintype.card V : ℝ)) =
        ENNReal.ofReal (360 *
            (((E :: rest).map fun E ↦ (graphOfEdges E).edgeFinset.card).sum : ℝ) *
            G.maxAverageDegree ^ 3 * Real.log (Fintype.card V : ℝ)) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      simp only [List.map_cons, List.sum_cons, Nat.cast_add]
      ring
    refine (expectedTime_probTimeBind_le _ _ fun r₁ _ ↦ ?_).trans
      ((add_le_add_left hH_bound _).trans hsum_eq.le)
    refine (expectedTime_probTimeBind_le _ _ fun r₂ _ ↦ ?_).trans (by rw [add_zero]; exact ih)
    split_ifs <;> rw [expectedTime_pure] <;> simp

private theorem toOuterMeasure_pure_pure_gt_zero {α : Type*} (a : α) :
    ((ProbComp.eval (pure (pure a) : ProbComp (TimeM ℕ α))).toOuterMeasure
      {r | (0 : ℝ) < (r.time : ℝ)}).toReal ≤ 0 := by
  rw [ProbComp.eval_pure, PMF.toOuterMeasure_pure_apply]
  have hnot : (pure a : TimeM ℕ α) ∉ {r : TimeM ℕ α | (0 : ℝ) < (r.time : ℝ)} := by
    simp [TimeM.time_pure]
  simp only [hnot, ↓reduceIte, ENNReal.toReal_zero, le_rfl]

/-- High-probability bound for `colorPartListRandM` across a list of parts `Es` with
`Δ(H_i) ≤ 6 * mad(G)`. -/
private theorem colorPartListRandM_whp (G : SimpleGraph V) [DecidableRel G.Adj]
    (hlog : (1 : ℝ) ≤ Real.log (Fintype.card V : ℝ)) {κ : ℝ} (hκ : 0 < κ) :
    ∀ (Es : List (Finset (Sym2 V)))
      (hsub : ∀ E ∈ Es, E ⊆ G.edgeFinset)
      (hΔ : ∀ E ∈ Es, 2 * G.maxAverageDegree ≤ ((graphOfEdges E).maxDegree : ℝ)),
      (∀ E ∈ Es, ((graphOfEdges E).maxDegree : ℝ) ≤ 6 * G.maxAverageDegree) →
      ((ProbComp.eval (colorPartListRandM G hlog Es hsub hΔ)).toOuterMeasure
        {r | (336 * κ + 1392) * ((Es.map fun E ↦ (graphOfEdges E).edgeFinset.card).sum : ℝ) *
          G.maxAverageDegree ^ 3 * Real.log (Fintype.card V : ℝ) < (r.time : ℝ)}).toReal ≤
        ((Es.map fun E ↦ (graphOfEdges E).edgeFinset.card).sum : ℝ) *
          (Fintype.card V : ℝ) ^ (-(κ + 3))
  | [], _, _, _ => by
    rw [colorPartListRandM]
    simp only [List.map_nil, List.sum_nil, Nat.cast_zero, mul_zero, zero_mul]
    exact toOuterMeasure_pure_pure_gt_zero _
  | E :: rest, hsub, hΔ, hΔ_le => by
    have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
      by_contra hle0; push Not at hle0
      have h0 : Fintype.card V = 0 := by exact_mod_cast le_antisymm hle0 (Nat.cast_nonneg _)
      rw [h0] at hlog; norm_num at hlog
    unfold colorPartListRandM
    dsimp only
    set H := graphOfEdges E
    have hH_le : H ≤ G := graphOfEdges_le_of_subset (hsub E List.mem_cons_self)
    have hH_mad : H.maxAverageDegree ≤ G.maxAverageDegree := SimpleGraph.maxAverageDegree_mono hH_le
    have hH_Δ : 2 * G.maxAverageDegree ≤ (H.maxDegree : ℝ) := hΔ E List.mem_cons_self
    have hmad_nn : 0 ≤ G.maxAverageDegree := by linarith [hΔ_le E List.mem_cons_self,
      (Nat.cast_nonneg H.maxDegree : (0 : ℝ) ≤ (H.maxDegree : ℝ))]
    have hwhpH := recursiveColorRandM_whp H.maxDegree G.maxAverageDegree H.edgeFinset.card
      H le_rfl hH_mad hH_Δ le_rfl hlog hκ
    set B_H : ℝ := (336 * κ + 1392) * (H.edgeFinset.card : ℝ) * G.maxAverageDegree ^ 3 *
      Real.log (Fintype.card V : ℝ)
    set B_rest : ℝ := (336 * κ + 1392) *
      ((rest.map fun E ↦ (graphOfEdges E).edgeFinset.card).sum : ℝ) *
      G.maxAverageDegree ^ 3 * Real.log (Fintype.card V : ℝ)
    have hBH_ge : (56 * κ + 232) * (H.edgeFinset.card : ℝ) * (H.maxDegree : ℝ) *
        G.maxAverageDegree ^ 2 * Real.log (Fintype.card V : ℝ) ≤ B_H := by
      have hD6 := hΔ_le E List.mem_cons_self
      have hnn : 0 ≤ (56 * κ + 232) * (H.edgeFinset.card : ℝ) * G.maxAverageDegree ^ 2 *
          Real.log (Fintype.card V : ℝ) := by positivity
      have := mul_le_mul_of_nonneg_right hD6 hnn
      dsimp only [B_H]; linarith
    have hH_tail : ((ProbComp.eval (recursiveColorRandM H.maxDegree G.maxAverageDegree
        H.edgeFinset.card H le_rfl hH_mad hH_Δ)).toOuterMeasure
        {r₁ | B_H < (r₁.time : ℝ)}).toReal ≤
        (H.edgeFinset.card : ℝ) * (Fintype.card V : ℝ) ^ (-(κ + 3)) :=
      (toOuterMeasure_gt_mono _ hBH_ge).trans hwhpH
    have ih := colorPartListRandM_whp G hlog hκ rest
      (fun E' hE' ↦ hsub E' (List.mem_cons_of_mem E hE'))
      (fun E' hE' ↦ hΔ E' (List.mem_cons_of_mem E hE'))
      (fun E' hE' ↦ hΔ_le E' (List.mem_cons_of_mem E hE'))
    have hsum_eq : B_H + B_rest = (336 * κ + 1392) *
        (((E :: rest).map fun E ↦ (graphOfEdges E).edgeFinset.card).sum : ℝ) *
        G.maxAverageDegree ^ 3 * Real.log (Fintype.card V : ℝ) := by
      dsimp only [B_H, B_rest]
      simp only [List.map_cons, List.sum_cons, Nat.cast_add]
      ring
    have hprob_eq :
        (H.edgeFinset.card : ℝ) * (Fintype.card V : ℝ) ^ (-(κ + 3)) +
          ((rest.map fun E ↦ (graphOfEdges E).edgeFinset.card).sum : ℝ) *
            (Fintype.card V : ℝ) ^ (-(κ + 3)) =
        (((E :: rest).map fun E ↦ (graphOfEdges E).edgeFinset.card).sum : ℝ) *
          (Fintype.card V : ℝ) ^ (-(κ + 3)) := by
      simp only [List.map_cons, List.sum_cons, Nat.cast_add]
      ring
    rw [← hsum_eq, ← hprob_eq]
    refine toOuterMeasure_probTimeBind_gt_le _ _
      (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hn_pos.le _)) hH_tail fun r₁ _ ↦ ?_
    have hB0 : B_rest = B_rest + 0 := (add_zero _).symm
    have hP0 : ((rest.map fun E ↦ (graphOfEdges E).edgeFinset.card).sum : ℝ) *
        (Fintype.card V : ℝ) ^ (-(κ + 3)) =
        ((rest.map fun E ↦ (graphOfEdges E).edgeFinset.card).sum : ℝ) *
          (Fintype.card V : ℝ) ^ (-(κ + 3)) + 0 := (add_zero _).symm
    conv_lhs => rw [hB0]
    rw [hP0]
    refine toOuterMeasure_probTimeBind_gt_le _ _ le_rfl ih fun r₂ _ ↦ ?_
    split_ifs <;> exact toOuterMeasure_pure_pure_gt_zero _

/-- **Theorem 1 (part 1, randomized Las Vegas algorithm)** (`thm:main`, `main.tex:193-200,
780-793`): for every finite simple graph `G` with `2 * G.maxAverageDegree ≤ G.maxDegree`,
partitions `G` via `deltaCPartitionM` with `c = ⌈2 mad(G)⌉`, colors each part with
`recursiveColorRandM`, and combines the colorings into a valid `G.EdgeColoring (Fin G.maxDegree)`.
Because the return type is `ProbComp (TimeM ℕ (G.EdgeColoring (Fin G.maxDegree)))`, Las Vegas
correctness holds unconditionally on 100% of execution paths. -/
noncomputable def mainColorRandM (G : SimpleGraph V) [DecidableRel G.Adj]
    (hΔ : 2 * G.maxAverageDegree ≤ (G.maxDegree : ℝ)) :
    ProbComp (TimeM ℕ (G.EdgeColoring (Fin G.maxDegree))) :=
  if hne : G.edgeFinset.Nonempty then
    let c : ℕ := Nat.ceil (2 * G.maxAverageDegree)
    have hmad1 : (1 : ℝ) ≤ G.maxAverageDegree :=
      one_le_maxAverageDegree_of_edgeFinset_nonempty hne
    have hc1 : 1 ≤ c := Nat.ceil_pos.mpr (by linarith)
    have hcΔ : c ≤ G.maxDegree := Nat.ceil_le.mpr hΔ
    have hdeg_le : G.degeneracy ≤ c :=
      (SimpleGraph.degeneracy_le_of_maxAverageDegree_le (Nat.le_ceil _)).trans
        (Nat.ceil_mono (by linarith))
    have hlog : (1 : ℝ) ≤ Real.log (Fintype.card V : ℝ) :=
      (card_ge_three_and_one_le_log hne hΔ).2.2
    let partM := deltaCPartitionM G hc1 hcΔ
    let Es := partM.ret
    have hP := (deltaCPartitionM_spec G hdeg_le hc1 hcΔ).1
    have hEs_Δ : ∀ E ∈ Es, 2 * G.maxAverageDegree ≤ ((graphOfEdges E).maxDegree : ℝ) := by
      intro E hE
      rw [List.mem_iff_getElem] at hE
      obtain ⟨i, hi, rfl⟩ := hE
      have hc_le : c ≤ (graphOfEdges (Es[i]'hi)).maxDegree := by
        by_cases hlast : i + 1 < Es.length
        · rw [hP.init_maxDegree i hlast]
        · have hieq : Es[i]'hi = Es.getLast hP.nonempty := by
            rw [List.getLast_eq_getElem]; congr 1; omega
          rw [randMaxDegree_graphOfEdges_congr hieq]; exact hP.last_maxDegree.1
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hc_le)
    probTimeTick (partM.time + G.edgeFinset.card + 1)
      (PFunctor.FreeM.map
        (fun r ↦ ⟨combinePartitionColorings Es hP.subset_edges hP.cover hP.sum_maxDegree r.ret,
          r.time⟩)
        (colorPartListRandM G hlog Es hP.subset_edges hEs_Δ))
  else
    pure (pure (SimpleGraph.EdgeColoring.mk
      (fun e ↦ False.elim (Finset.notMem_empty e.1 ((Finset.not_nonempty_iff_eq_empty.mp hne) ▸
        mem_edgeFinset.mpr e.2)))
      (fun e _ _ _ _ _ ↦ False.elim (Finset.notMem_empty e.1
        ((Finset.not_nonempty_iff_eq_empty.mp hne) ▸ mem_edgeFinset.mpr e.2)))))

/-- Helper: for a `(Δ, c)`-partition `Es` of `G` with `c = ⌈2 mad(G)⌉`, every part satisfies
`Δ(H_i) ≤ 6 * mad(G)` and the sum of edge counts across parts equals `|E(G)|`. -/
private theorem partition_parts_degree_and_sum (G : SimpleGraph V) [DecidableRel G.Adj]
    (hne : G.edgeFinset.Nonempty) (hΔ : 2 * G.maxAverageDegree ≤ (G.maxDegree : ℝ)) :
    let c := Nat.ceil (2 * G.maxAverageDegree)
    let hc1 : 1 ≤ c :=
      Nat.ceil_pos.mpr (by linarith [one_le_maxAverageDegree_of_edgeFinset_nonempty hne])
    let hcΔ : c ≤ G.maxDegree := Nat.ceil_le.mpr hΔ
    let Es := (deltaCPartitionM G hc1 hcΔ).ret
    (∀ E ∈ Es, ((graphOfEdges E).maxDegree : ℝ) ≤ 6 * G.maxAverageDegree) ∧
    (Es.map fun E ↦ (graphOfEdges E).edgeFinset.card).sum = G.edgeFinset.card := by
  intro c hc1 hcΔ Es
  have hmad1 : (1 : ℝ) ≤ G.maxAverageDegree := one_le_maxAverageDegree_of_edgeFinset_nonempty hne
  have hdeg_le : G.degeneracy ≤ c :=
    (SimpleGraph.degeneracy_le_of_maxAverageDegree_le (Nat.le_ceil _)).trans
      (Nat.ceil_mono (by linarith))
  have hP := (deltaCPartitionM_spec G hdeg_le hc1 hcΔ).1
  have hc_lt : (c : ℝ) < 2 * G.maxAverageDegree + 1 := Nat.ceil_lt_add_one (by linarith)
  refine ⟨?_, ?_⟩
  · intro E hE
    rw [List.mem_iff_getElem] at hE
    obtain ⟨i, hi, rfl⟩ := hE
    have hlt2c : (graphOfEdges (Es[i]'hi)).maxDegree < 2 * c := by
      by_cases hlast : i + 1 < Es.length
      · rw [hP.init_maxDegree i hlast]; omega
      · have hieq : Es[i]'hi = Es.getLast hP.nonempty := by
          rw [List.getLast_eq_getElem]; congr 1; omega
        rw [randMaxDegree_graphOfEdges_congr hieq]; exact hP.last_maxDegree.2
    have hlt_r : ((graphOfEdges (Es[i]'hi)).maxDegree : ℝ) < 2 * (c : ℝ) := by exact_mod_cast hlt2c
    linarith
  · have hsum_fin : (Es.map fun E ↦ (graphOfEdges E).edgeFinset.card).sum =
        ∑ i : Fin Es.length, (graphOfEdges (Es[i.1]'i.2)).edgeFinset.card := by
      rw [(List.sum_ofFn (f := fun i : Fin Es.length ↦
        (graphOfEdges (Es[i.1]'i.2)).edgeFinset.card)).symm]
      congr 1
      apply List.ext_getElem
      · simp
      · intro i hi₁ hi₂; simp
    rw [hsum_fin]
    have heq : ∀ i : Fin Es.length, (graphOfEdges (Es[i.1]'i.2)).edgeFinset = Es[i.1]'i.2 :=
      fun i ↦ edgeFinset_graphOfEdges (hP.subset_edges _ (List.getElem_mem i.2))
    simp_rw [heq]
    have hdisj : Set.PairwiseDisjoint
        (↑(Finset.univ : Finset (Fin Es.length)) : Set (Fin Es.length))
        (fun i : Fin Es.length ↦ Es[i.1]'i.2) := by
      intro i _ j _ hne_ij
      rcases lt_or_gt_of_ne (fun h ↦ hne_ij (Fin.ext h)) with hlt | hgt
      · exact List.pairwise_iff_getElem.mp hP.pairwise_disjoint i.1 j.1 i.2 j.2 hlt
      · exact (List.pairwise_iff_getElem.mp hP.pairwise_disjoint j.1 i.1 j.2 i.2 hgt).symm
    rw [← Finset.card_biUnion hdisj]
    congr 1; ext e
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩; exact hP.subset_edges _ (List.getElem_mem i.2) hi
    · intro he
      obtain ⟨E, hE, heE⟩ := hP.cover e he
      rw [List.mem_iff_getElem] at hE
      obtain ⟨i, hi, rfl⟩ := hE
      exact ⟨⟨i, hi⟩, heE⟩

private theorem expectedTime_map_ret {α β : Type*} (f : α → β) (m : ProbComp (TimeM ℕ α)) :
    expectedTime (PFunctor.FreeM.map (fun r : TimeM ℕ α ↦ (⟨f r.ret, r.time⟩ : TimeM ℕ β)) m) =
      expectedTime m := by
  rw [expectedTime_eq_tsum, expectedTime_eq_tsum, ProbComp.eval_freeMMap, tsum_map_mul]

private theorem toOuterMeasure_map_ret_gt_le {α β : Type*} (f : α → β) (m : ProbComp (TimeM ℕ α))
    (B : ℝ) :
    ((ProbComp.eval (PFunctor.FreeM.map
        (fun r : TimeM ℕ α ↦ (⟨f r.ret, r.time⟩ : TimeM ℕ β)) m)).toOuterMeasure
      {r | B < (r.time : ℝ)}).toReal ≤
    ((ProbComp.eval m).toOuterMeasure {r | B < (r.time : ℝ)}).toReal := by
  rw [ProbComp.eval_freeMMap]
  refine ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) ?_
  rw [PMF.toOuterMeasure_map_apply]
  exact (ProbComp.eval m).toOuterMeasure.mono fun _ h ↦ h

/-- **Theorem 1 (part 1, expected running time, general graphs)** (`thm:main`, `main.tex:193-200`):
for every finite simple graph `G` with at least one edge and `2 * mad(G) ≤ Δ(G)`, `mainColorRandM`
produces a `G.EdgeColoring (Fin Δ(G))` with expected running time at most
`5 * n + 370 * m * mad(G)^3 * log n`. -/
theorem mainColorRandM_expectedTime_le_general (G : SimpleGraph V) [DecidableRel G.Adj]
    (hne : G.edgeFinset.Nonempty) (hΔ : 2 * G.maxAverageDegree ≤ (G.maxDegree : ℝ)) :
    expectedTime (mainColorRandM G hΔ) ≤
      ENNReal.ofReal (5 * (Fintype.card V : ℝ) +
        370 * (G.edgeFinset.card : ℝ) * G.maxAverageDegree ^ 3 *
          Real.log (Fintype.card V : ℝ)) := by
  unfold mainColorRandM
  rw [dite_eq_left hne]
  dsimp only
  rw [expectedTime_probTimeTick, expectedTime_map_ret]
  have hmad1 : (1 : ℝ) ≤ G.maxAverageDegree := one_le_maxAverageDegree_of_edgeFinset_nonempty hne
  have hlog : (1 : ℝ) ≤ Real.log (Fintype.card V : ℝ) := (card_ge_three_and_one_le_log hne hΔ).2.2
  have hm1 : (1 : ℝ) ≤ (G.edgeFinset.card : ℝ) := Nat.one_le_cast.mpr (Finset.card_pos.mpr hne)
  set c := Nat.ceil (2 * G.maxAverageDegree)
  have hc1 : 1 ≤ c := Nat.ceil_pos.mpr (by linarith)
  have hcΔ : c ≤ G.maxDegree := Nat.ceil_le.mpr hΔ
  have hdeg_le : G.degeneracy ≤ c :=
    (SimpleGraph.degeneracy_le_of_maxAverageDegree_le (Nat.le_ceil _)).trans
      (Nat.ceil_mono (by linarith))
  have hpart_t : ((deltaCPartitionM G hc1 hcΔ).time : ℝ) ≤
      5 * (Fintype.card V : ℝ) + 5 * (G.edgeFinset.card : ℝ) + 1 := by
    exact_mod_cast (deltaCPartitionM_spec G hdeg_le hc1 hcΔ).2
  have ⟨hΔ_le, hsum_edges⟩ := partition_parts_degree_and_sum G hne hΔ
  refine (add_le_add_right (expectedTime_colorPartListRandM_le G hlog _ _ _ hΔ_le) _).trans ?_
  rw [hsum_edges]
  have hcast : (((deltaCPartitionM G hc1 hcΔ).time + G.edgeFinset.card + 1 : ℕ) : ℝ≥0∞) =
      ENNReal.ofReal (((deltaCPartitionM G hc1 hcΔ).time : ℝ) + (G.edgeFinset.card : ℝ) + 1) := by
    rw [← ENNReal.ofReal_natCast]; push_cast; rfl
  rw [hcast, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hmad3 : (1 : ℝ) ≤ G.maxAverageDegree ^ 3 := one_le_pow₀ hmad1
  have h1 : (1 : ℝ) ≤ G.maxAverageDegree ^ 3 * Real.log (Fintype.card V : ℝ) := by nlinarith
  nlinarith

/-- **Theorem 1 (part 1, exact `O(m * mad(G)^3 * log n)` expected time)** (`thm:main`,
`main.tex:196`): when `G` has no isolated vertices and `2 * mad(G) ≤ Δ(G)`, `mainColorRandM`
produces a `G.EdgeColoring (Fin Δ(G))` with expected running time at most
`380 * m * mad(G)^3 * log n`. -/
theorem mainColorRandM_expectedTime_le (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V]
    (hno_iso : ∀ v : V, 0 < G.degree v) (hΔ : 2 * G.maxAverageDegree ≤ (G.maxDegree : ℝ)) :
    expectedTime (mainColorRandM G hΔ) ≤
      ENNReal.ofReal (380 * (G.edgeFinset.card : ℝ) * G.maxAverageDegree ^ 3 *
        Real.log (Fintype.card V : ℝ)) := by
  have hne : G.edgeFinset.Nonempty := by
    obtain ⟨v⟩ := ‹Nonempty V›
    have hdeg := hno_iso v
    rw [← G.card_neighborFinset_eq_degree v, Finset.card_pos] at hdeg
    obtain ⟨u, hu⟩ := hdeg
    exact ⟨s(v, u), mem_edgeFinset.mpr ((G.mem_neighborFinset v u).mp hu)⟩
  have hact : activeVerts G = Finset.univ := by ext v; simp [hno_iso v]
  have hn_le : (Fintype.card V : ℝ) ≤ 2 * (G.edgeFinset.card : ℝ) := by
    have := card_activeVerts_le_two_mul_edges G
    rw [hact, Finset.card_univ] at this
    exact_mod_cast this
  have hmad1 : (1 : ℝ) ≤ G.maxAverageDegree := one_le_maxAverageDegree_of_edgeFinset_nonempty hne
  have hmad3 : (1 : ℝ) ≤ G.maxAverageDegree ^ 3 := one_le_pow₀ hmad1
  have hlog : (1 : ℝ) ≤ Real.log (Fintype.card V : ℝ) := (card_ge_three_and_one_le_log hne hΔ).2.2
  have h1 : (1 : ℝ) ≤ G.maxAverageDegree ^ 3 * Real.log (Fintype.card V : ℝ) := by nlinarith
  exact (mainColorRandM_expectedTime_le_general G hne hΔ).trans
    (ENNReal.ofReal_le_ofReal (by nlinarith))

/-- **Theorem 1 (part 1) & Appendix A (high-probability time, general graphs)** (`thm:main`,
`sec:whp`, `main.tex:196, 819-842`): for every exponent `κ > 0`, `mainColorRandM` exceeds time
`5 * n + (336 * κ + 1400) * m * mad(G)^3 * log n` with probability at most `n ^ (-κ)`. -/
theorem mainColorRandM_whp_general (G : SimpleGraph V) [DecidableRel G.Adj]
    (hne : G.edgeFinset.Nonempty) (hΔ : 2 * G.maxAverageDegree ≤ (G.maxDegree : ℝ))
    {κ : ℝ} (hκ : 0 < κ) :
    ((ProbComp.eval (mainColorRandM G hΔ)).toOuterMeasure
      {r | 5 * (Fintype.card V : ℝ) +
        (336 * κ + 1400) * (G.edgeFinset.card : ℝ) * G.maxAverageDegree ^ 3 *
          Real.log (Fintype.card V : ℝ) < (r.time : ℝ)}).toReal ≤
      (Fintype.card V : ℝ) ^ (-κ) := by
  unfold mainColorRandM
  rw [dite_eq_left hne]
  dsimp only
  have hmad1 : (1 : ℝ) ≤ G.maxAverageDegree := one_le_maxAverageDegree_of_edgeFinset_nonempty hne
  have hcard3 : 3 ≤ Fintype.card V := (card_ge_three_and_one_le_log hne hΔ).2.1
  have hlog : (1 : ℝ) ≤ Real.log (Fintype.card V : ℝ) := (card_ge_three_and_one_le_log hne hΔ).2.2
  have hm1 : (1 : ℝ) ≤ (G.edgeFinset.card : ℝ) := Nat.one_le_cast.mpr (Finset.card_pos.mpr hne)
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
  set c := Nat.ceil (2 * G.maxAverageDegree)
  have hc1 : 1 ≤ c := Nat.ceil_pos.mpr (by linarith)
  have hcΔ : c ≤ G.maxDegree := Nat.ceil_le.mpr hΔ
  have hdeg_le : G.degeneracy ≤ c :=
    (SimpleGraph.degeneracy_le_of_maxAverageDegree_le (Nat.le_ceil _)).trans
      (Nat.ceil_mono (by linarith))
  have hpart_t : ((deltaCPartitionM G hc1 hcΔ).time : ℝ) ≤
      5 * (Fintype.card V : ℝ) + 5 * (G.edgeFinset.card : ℝ) + 1 := by
    exact_mod_cast (deltaCPartitionM_spec G hdeg_le hc1 hcΔ).2
  have ⟨hΔ_le, hsum_edges⟩ := partition_parts_degree_and_sum G hne hΔ
  set B_list : ℝ := (336 * κ + 1392) * (G.edgeFinset.card : ℝ) * G.maxAverageDegree ^ 3 *
    Real.log (Fintype.card V : ℝ)
  have hB_le : (((deltaCPartitionM G hc1 hcΔ).time + G.edgeFinset.card + 1 : ℕ) : ℝ) + B_list ≤
      5 * (Fintype.card V : ℝ) + (336 * κ + 1400) * (G.edgeFinset.card : ℝ) *
        G.maxAverageDegree ^ 3 * Real.log (Fintype.card V : ℝ) := by
    push_cast
    have hmad3 : (1 : ℝ) ≤ G.maxAverageDegree ^ 3 := one_le_pow₀ hmad1
    have h1 : (1 : ℝ) ≤ G.maxAverageDegree ^ 3 * Real.log (Fintype.card V : ℝ) := by nlinarith
    dsimp only [B_list]
    nlinarith
  refine (toOuterMeasure_gt_mono _ hB_le).trans ?_
  refine (toOuterMeasure_probTimeTick_gt_le _ _).trans ?_
  refine (toOuterMeasure_map_ret_gt_le _ _ _).trans ?_
  have hB_eq : B_list = (336 * κ + 1392) *
      (((deltaCPartitionM G hc1 hcΔ).ret.map fun E ↦ (graphOfEdges E).edgeFinset.card).sum : ℝ) *
      G.maxAverageDegree ^ 3 * Real.log (Fintype.card V : ℝ) := by
    dsimp only [B_list]; rw [hsum_edges]
  rw [hB_eq]
  refine (colorPartListRandM_whp G hlog hκ _ _ _ hΔ_le).trans ?_
  rw [hsum_edges]
  have hm_le_sq : (G.edgeFinset.card : ℝ) ≤ (Fintype.card V : ℝ) ^ (2 : ℝ) := by
    have h1 : 2 * G.edgeFinset.card ≤ Fintype.card V * Fintype.card V := by
      rw [← G.sum_degrees_eq_twice_card_edges]
      calc ∑ v : V, G.degree v ≤ ∑ _v : V, Fintype.card V :=
            Finset.sum_le_sum fun v _ ↦ (G.degree_lt_card_verts v).le
        _ = Fintype.card V * Fintype.card V := by simp
    have h2 : (G.edgeFinset.card : ℝ) ≤ (Fintype.card V : ℝ) ^ (2 : ℕ) := by
      have : G.edgeFinset.card ≤ Fintype.card V ^ 2 := by rw [sq]; omega
      exact_mod_cast this
    simpa [Real.rpow_natCast] using h2
  calc (G.edgeFinset.card : ℝ) * (Fintype.card V : ℝ) ^ (-(κ + 3))
      ≤ (Fintype.card V : ℝ) ^ (2 : ℝ) * (Fintype.card V : ℝ) ^ (-(κ + 3)) :=
        mul_le_mul_of_nonneg_right hm_le_sq (Real.rpow_nonneg hn_pos.le _)
    _ = (Fintype.card V : ℝ) ^ (2 + -(κ + 3)) := (Real.rpow_add hn_pos _ _).symm
    _ ≤ (Fintype.card V : ℝ) ^ (-κ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ Fintype.card V by omega))
          (by linarith)

/-- **Theorem 1 (part 1, exact `O(m * mad(G)^3 * log n)` high-probability bound)** (`thm:main`,
`sec:whp`, `main.tex:196, 819-842`): when `G` has no isolated vertices and `2 * mad(G) ≤ Δ(G)`,
for every `κ > 0`, `mainColorRandM` exceeds time `(336 * κ + 1410) * m * mad(G)^3 * log n`
with probability at most `n ^ (-κ)`. -/
theorem mainColorRandM_whp (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V]
    (hno_iso : ∀ v : V, 0 < G.degree v) (hΔ : 2 * G.maxAverageDegree ≤ (G.maxDegree : ℝ))
    {κ : ℝ} (hκ : 0 < κ) :
    ((ProbComp.eval (mainColorRandM G hΔ)).toOuterMeasure
      {r | (336 * κ + 1410) * (G.edgeFinset.card : ℝ) * G.maxAverageDegree ^ 3 *
        Real.log (Fintype.card V : ℝ) < (r.time : ℝ)}).toReal ≤
      (Fintype.card V : ℝ) ^ (-κ) := by
  have hne : G.edgeFinset.Nonempty := by
    obtain ⟨v⟩ := ‹Nonempty V›
    have hdeg := hno_iso v
    rw [← G.card_neighborFinset_eq_degree v, Finset.card_pos] at hdeg
    obtain ⟨u, hu⟩ := hdeg
    exact ⟨s(v, u), mem_edgeFinset.mpr ((G.mem_neighborFinset v u).mp hu)⟩
  have hact : activeVerts G = Finset.univ := by ext v; simp [hno_iso v]
  have hn_le : (Fintype.card V : ℝ) ≤ 2 * (G.edgeFinset.card : ℝ) := by
    have := card_activeVerts_le_two_mul_edges G
    rw [hact, Finset.card_univ] at this
    exact_mod_cast this
  have hmad1 : (1 : ℝ) ≤ G.maxAverageDegree := one_le_maxAverageDegree_of_edgeFinset_nonempty hne
  have hmad3 : (1 : ℝ) ≤ G.maxAverageDegree ^ 3 := one_le_pow₀ hmad1
  have hlog : (1 : ℝ) ≤ Real.log (Fintype.card V : ℝ) := (card_ge_three_and_one_le_log hne hΔ).2.2
  have h1 : (1 : ℝ) ≤ G.maxAverageDegree ^ 3 * Real.log (Fintype.card V : ℝ) := by nlinarith
  have hB : 5 * (Fintype.card V : ℝ) + (336 * κ + 1400) * (G.edgeFinset.card : ℝ) *
        G.maxAverageDegree ^ 3 * Real.log (Fintype.card V : ℝ) ≤
      (336 * κ + 1410) * (G.edgeFinset.card : ℝ) * G.maxAverageDegree ^ 3 *
        Real.log (Fintype.card V : ℝ) := by
    nlinarith
  exact (toOuterMeasure_gt_mono _ hB).trans (mainColorRandM_whp_general G hne hΔ hκ)

end RandomizedMain

end Papers.arxiv_2401_13839
