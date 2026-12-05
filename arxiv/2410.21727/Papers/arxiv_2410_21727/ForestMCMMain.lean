module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianle Jiang, Yuhao Zhang, "Edge Arrival
   Online Matching: The Power of Free Disposal on Acyclic Graphs", arXiv:2410.21727,
   https://arxiv.org/abs/2410.21727. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_21727.ForestMCMMerge
public import Papers.arxiv_2410_21727.ForestRounding

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Online MCM on Forests: Main Competitiveness Theorem & Literal Algorithm 4 Counterexample

Completes Section 5 of Jiang–Zhang (`arXiv:2410.21727`):
* proves full inductive invariant preservation for `forestMCMRun` (`stepWith_preserves`,
  `forestMCMRun_inv`),
* constructs the fractional online algorithm `forestMCMFracAlg` and proves **Lemma `lem_frac5/8`**
  (`forestMCMFracAlg_isCompetitive`, `main.tex:881-900`),
* applies Lemma `lem:rounding2` (`rounding_forest`) to prove **Theorem 3** (`thm_forest_mcm_alg`,
  `thm:forestealg`, `main.tex:904-915`): there exists a `5/8`-competitive randomized integral
  online algorithm with free disposal for MCM on Forests, and
* commits a self-contained counterexample theorem (`literal_alg4_counterexample`) on an 8-edge
  forest on `Fin 9` demonstrating that the literal branch ordering of Algorithm 4
  (`alg:FracMCMmerge`, `main.tex:712-716`, checking `α(u) + α(v) ≥ 3/8` before leaf disposal)
  violates `inv:stableB` (2), `inv:unsafe`, and primal fractional matching feasibility (`9/8 > 1`),
  confirming the necessity of the pre-branch leaf disposal repair formalized in
  `stepNonTrivialMerge`.

## Main definitions

* `Papers.arxiv_2410_21727.forestMCMFracAlg`: the `5/8`-competitive fractional online matching
  algorithm on Forests (Algorithms 2, 3, and repaired Algorithm 4).
* `Papers.arxiv_2410_21727.ForestMCMState.stepNonTrivialMergeLiteral`: literal transcription of
  `alg:FracMCMmerge` (`main.tex:712-741`) without pre-branch leaf disposal.

## Main results

* `Papers.arxiv_2410_21727.forestMCMFracAlg_isCompetitive`: Lemma `lem_frac5/8`.
* `Papers.arxiv_2410_21727.thm_forest_mcm_alg`: Theorem 3 (`thm:forestealg`).
* `Papers.arxiv_2410_21727.literal_alg4_counterexample`: Case-1 counterexample to literal
  `alg:FracMCMmerge` (`main.tex:712-716`) together with verification that the repaired algorithm
  preserves `ForestMCMInv` on the exact same 8-edge forest.
-/

open scoped BigOperators

public section

namespace Papers.arxiv_2410_21727

section ForestMCMMain

variable {V : Type*}

/-! ### Unified Step & Run Preservation -/

theorem stepWith_preserves [DecidableEq V] {L : List (Sym2 V)} {u v : V}
    (hL : IsForestArrival (L ++ [s(u, v)])) {st : ForestMCMState V} (hinv : ForestMCMInv L st) :
    ForestMCMInv (L ++ [s(u, v)]) (st.stepWith u v) ∧
    (∀ e ∈ L, (st.stepWith u v).x e ≤ st.x e) ∧
    (IsNonTrivialMerge L u v →
      (st.stepWith u v).x s(u, v) ≤
        (1 - incidentSum L (st.stepWith u v).x u) *
        (1 - incidentSum L (st.stepWith u v).x v)) := by
  classical
  rw [ForestMCMState.stepWith_eq]
  by_cases h1 : st.vtype u = .inactive ∧ st.vtype v = .inactive
  · rw [ite_eq_left h1]
    have hu : u ∉ activeVerts L := (hinv.vtype_inactive u).mp h1.1
    have hv : v ∉ activeVerts L := (hinv.vtype_inactive v).mp h1.2
    obtain ⟨hi, hle⟩ := stepIsolated_preserves hL hinv hu hv
    exact ⟨hi, hle, fun hntm ↦ absurd hntm.u_active hu⟩
  · rw [ite_eq_right h1]
    by_cases h2 : st.vtype v = .inactive
    · rw [ite_eq_left h2]
      have hv : v ∉ activeVerts L := (hinv.vtype_inactive v).mp h2
      have hu : u ∈ activeVerts L := by
        by_contra hna; exact h1 ⟨(hinv.vtype_inactive u).mpr hna, h2⟩
      obtain ⟨hi, _, hle⟩ := stepGrowing_preserves hL hinv hu hv
      exact ⟨hi, hle, fun hntm ↦ absurd hntm.v_active hv⟩
    · rw [ite_eq_right h2]
      by_cases h3 : st.vtype u = .inactive
      · rw [ite_eq_left h3]
        have hu : u ∉ activeVerts L := (hinv.vtype_inactive u).mp h3
        have hv : v ∈ activeVerts L := by
          by_contra hna; exact h2 ((hinv.vtype_inactive v).mpr hna)
        have hL' : IsForestArrival (L ++ [s(v, u)]) := by rwa [Sym2.eq_swap]
        obtain ⟨hi, _, hle⟩ := stepGrowing_preserves hL' hinv hv hu
        exact ⟨by rwa [Sym2.eq_swap] at hi, hle, fun hntm ↦ absurd hntm.u_active hu⟩
      · rw [ite_eq_right h3]
        have hu_act : u ∈ activeVerts L := by
          by_contra hna; exact h3 ((hinv.vtype_inactive u).mpr hna)
        have hv_act : v ∈ activeVerts L := by
          by_contra hna; exact h2 ((hinv.vtype_inactive v).mpr hna)
        by_cases h4 : st.vtype u = .isolated ∧ st.vtype v = .isolated
        · rw [ite_eq_left h4]
          obtain ⟨a, hau, haL, hiso_u, huniq_u⟩ :=
            isolated_unique_neighbor hL.of_append_singleton hinv h4.1
          obtain ⟨b, hbv, hbL, hiso_v, huniq_v⟩ :=
            isolated_unique_neighbor hL.of_append_singleton hinv h4.2
          have hex1 : ∃ a', a' ≠ u ∧ s(a', u) ∈ st.edges := ⟨a, hau, hinv.edges_eq ▸ haL⟩
          have hex2 : ∃ b', b' ≠ v ∧ s(v, b') ∈ st.edges :=
            ⟨b, hbv, hinv.edges_eq ▸ by simpa [Sym2.eq_swap] using hbL⟩
          rw [dite_eq_left hex1, dite_eq_left hex2]
          have ha_eq : hex1.choose = a :=
            huniq_u hex1.choose hex1.choose_spec.1 (hinv.edges_eq ▸ hex1.choose_spec.2)
          have hb_eq : hex2.choose = b :=
            huniq_v hex2.choose hex2.choose_spec.1
              (hinv.edges_eq ▸ by simpa [Sym2.eq_swap] using hex2.choose_spec.2)
          rw [ha_eq, hb_eq]
          obtain ⟨hi, hle⟩ := stepTrivialMerge2_preserves hL hinv hau hiso_u hbv.symm
            (by simpa [Sym2.eq_swap] using hiso_v)
          exact ⟨hi, hle, fun hntm ↦ absurd ⟨s(a, u), by simp, hiso_u⟩ hntm.u_not_isolated⟩
        · rw [ite_eq_right h4]
          by_cases h5 : st.vtype u = .isolated
          · rw [ite_eq_left h5]
            have hv_ni : st.vtype v ≠ .isolated := fun h ↦ h4 ⟨h5, h⟩
            obtain ⟨a, hau, haL, hiso_u, huniq_u⟩ :=
              isolated_unique_neighbor hL.of_append_singleton hinv h5
            have hex1 : ∃ a', a' ≠ u ∧ s(a', u) ∈ st.edges := ⟨a, hau, hinv.edges_eq ▸ haL⟩
            rw [dite_eq_left hex1]
            have ha_eq : hex1.choose = a :=
              huniq_u hex1.choose hex1.choose_spec.1 (hinv.edges_eq ▸ hex1.choose_spec.2)
            rw [ha_eq]
            obtain ⟨hi, hle⟩ := stepTrivialMerge1_preserves hL hinv hau hiso_u hv_act hv_ni
            exact ⟨hi, hle, fun hntm ↦ absurd ⟨s(a, u), by simp, hiso_u⟩ hntm.u_not_isolated⟩
          · rw [ite_eq_right h5]
            by_cases h6 : st.vtype v = .isolated
            · rw [ite_eq_left h6]
              obtain ⟨b, hbv, hbL, hiso_v, huniq_v⟩ :=
                isolated_unique_neighbor hL.of_append_singleton hinv h6
              have hex2 : ∃ b', b' ≠ v ∧ s(b', v) ∈ st.edges := ⟨b, hbv, hinv.edges_eq ▸ hbL⟩
              rw [dite_eq_left hex2]
              have hb_eq : hex2.choose = b :=
                huniq_v hex2.choose hex2.choose_spec.1 (hinv.edges_eq ▸ hex2.choose_spec.2)
              rw [hb_eq]
              have hL' : IsForestArrival (L ++ [s(v, u)]) := by rwa [Sym2.eq_swap]
              obtain ⟨hi, hle⟩ := stepTrivialMerge1_preserves hL' hinv hbv hiso_v hu_act h5
              exact ⟨by rwa [Sym2.eq_swap] at hi, hle,
                fun hntm ↦ absurd ⟨s(b, v), by simp, hiso_v⟩ hntm.v_not_isolated⟩
            · rw [ite_eq_right h6]
              obtain ⟨hi, hle, hmul⟩ := stepNonTrivialMerge_preserves hL hinv hu_act hv_act h5 h6
              exact ⟨hi, hle, fun _ ↦ hmul⟩

theorem forestMCMRun_inv [DecidableEq V] {L : List (Sym2 V)} (hL : IsForestArrival L) :
    ForestMCMInv L (forestMCMRun L) := by
  induction L using List.reverseRecOn with
  | nil => rw [forestMCMRun_nil]; exact forestMCMInv_nil
  | append_singleton L e ih =>
    obtain ⟨u, v, heq, _, _, _, hstep⟩ := forestMCMRun_append_step hL
    subst heq
    rw [hstep]
    exact (stepWith_preserves hL (ih hL.of_append_singleton)).1

/-! ### Fractional Algorithm, Lemma `lem_frac5/8`, and Theorem 3 (`thm:forestealg`) -/

/-- The `5/8`-competitive fractional online matching algorithm with free disposal on Forests
(Section 5, Algorithms 2, 3, and repaired Algorithm 4). -/
noncomputable def forestMCMFracAlg [DecidableEq V] : FracOnlineAlg V IsForestArrival where
  frac L := (forestMCMRun L).x
  feasible _ hL := (forestMCMRun_inv hL).feasible
  disposal L e hLe := by
    obtain ⟨u, v, heq, _, _, _, hstep⟩ := forestMCMRun_append_step hLe
    subst heq
    rw [hstep]
    exact (stepWith_preserves hLe (forestMCMRun_inv hLe.of_append_singleton)).2.1

theorem forestMCMFracAlg_frac [DecidableEq V] (L : List (Sym2 V)) :
    (forestMCMFracAlg (V := V)).frac L = (forestMCMRun L).x := by rfl

/-- **Lemma `lem_frac5/8`** (`main.tex:881-900`): `forestMCMFracAlg` is `5/8`-competitive on all
forest edge-arrival instances. -/
theorem forestMCMFracAlg_isCompetitive [DecidableEq V] :
    (forestMCMFracAlg (V := V)).IsCompetitive (5 / 8) := by
  classical
  rw [FracOnlineAlg.isCompetitive_iff]
  intro L hL M hM
  set st := forestMCMRun L
  have hinv : ForestMCMInv L st := forestMCMRun_inv hL
  let α_tilde : V → ℝ := fun w ↦
    (if st.vtype w = .isolated then (1 / 2 : ℝ) else st.α w) +
      (1 / 2 : ℝ) * ∑ e ∈ L.toFinset.filter (w ∈ ·), st.β e
  have hβ_nn : ∀ e ∈ L, 0 ≤ st.β e := fun e he ↦ by
    rcases hinv.β_spec e he with h | h
    · linarith
    · linarith [h.1]
  have hα_nn : ∀ w, 0 ≤ α_tilde w := fun w ↦ by
    dsimp only [α_tilde]
    have h1 : 0 ≤ (if st.vtype w = .isolated then (1 / 2 : ℝ) else st.α w) := by
      split_ifs
      · norm_num
      · exact isEighthGrid_nonneg (hinv.α_grid w)
    have h2 : 0 ≤ ∑ e ∈ L.toFinset.filter (w ∈ ·), st.β e :=
      Finset.sum_nonneg fun e he ↦ hβ_nn e (List.mem_toFinset.mp (Finset.mem_filter.mp he).1)
    linarith
  have hdual : ∀ e ∈ L, ∀ u v, e = s(u, v) → 5 / 8 ≤ α_tilde u + α_tilde v := by
    intro e he u v heq
    dsimp only [α_tilde]
    have hsum_nn : ∀ w, 0 ≤ ∑ e' ∈ L.toFinset.filter (w ∈ ·), st.β e' := fun w ↦
      Finset.sum_nonneg fun e' he' ↦ hβ_nn e' (List.mem_toFinset.mp (Finset.mem_filter.mp he').1)
    by_cases hiso : IsIsolatedEdge L e
    · have hu_iso : st.vtype u = .isolated := (hinv.vtype_isolated u).mpr ⟨e, heq ▸ by simp, hiso⟩
      have hv_iso : st.vtype v = .isolated := (hinv.vtype_isolated v).mpr ⟨e, heq ▸ by simp, hiso⟩
      rw [ite_eq_left hu_iso, ite_eq_left hv_iso]
      linarith [hsum_nn u, hsum_nn v]
    · have hu_ni : st.vtype u ≠ .isolated := fun h ↦ by
        obtain ⟨e₀, hue₀, hi₀⟩ := (hinv.vtype_isolated u).mp h
        have hne : e ≠ e₀ := fun h' ↦ hiso (h' ▸ hi₀)
        exact hi₀.disjoint_other e he hne u hue₀ (heq ▸ by simp)
      have hv_ni : st.vtype v ≠ .isolated := fun h ↦ by
        obtain ⟨e₀, hve₀, hi₀⟩ := (hinv.vtype_isolated v).mp h
        have hne : e ≠ e₀ := fun h' ↦ hiso (h' ▸ hi₀)
        exact hi₀.disjoint_other e he hne v hve₀ (heq ▸ by simp)
      rw [ite_eq_right hu_ni, ite_eq_right hv_ni]
      have hβu : st.β e ≤ ∑ e' ∈ L.toFinset.filter (u ∈ ·), st.β e' :=
        Finset.single_le_sum (f := st.β)
          (fun e' he' ↦ hβ_nn e' (List.mem_toFinset.mp (Finset.mem_filter.mp he').1))
          (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr he, heq ▸ by simp⟩)
      have hβv : st.β e ≤ ∑ e' ∈ L.toFinset.filter (v ∈ ·), st.β e' :=
        Finset.single_le_sum (f := st.β)
          (fun e' he' ↦ hβ_nn e' (List.mem_toFinset.mp (Finset.mem_filter.mp he').1))
          (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr he, heq ▸ by simp⟩)
      linarith [hinv.dual_feas e he hiso u v heq]
  -- Sum identity: `∑_{w ∈ activeVertsFinset L} α_tilde w = ∑ α + |isolatedEdges| + ∑ β`
  have hsum_α_tilde : ∑ w ∈ activeVertsFinset L, α_tilde w ≤ fracCard L st.x := by
    dsimp only [α_tilde]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    -- Part 1: isolated vertices contribute `1/2` each, and there are `2 * |isolatedEdges|` of them
    have hpart1 : ∑ w ∈ activeVertsFinset L,
        (if st.vtype w = .isolated then (1 / 2 : ℝ) else st.α w) =
        (∑ w ∈ activeVertsFinset L, st.α w) + ((isolatedEdgesFinset L).card : ℝ) := by
      have hrew : ∀ w ∈ activeVertsFinset L,
          (if st.vtype w = .isolated then (1 / 2 : ℝ) else st.α w) =
          st.α w + (if st.vtype w = .isolated then (1 / 2 : ℝ) else 0) := by
        intro w _
        by_cases hi : st.vtype w = .isolated
        · rw [ite_eq_left hi, ite_eq_left hi, (hinv.iso_vert_props w hi).1, zero_add]
        · rw [ite_eq_right hi, ite_eq_right hi, add_zero]
      rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib]
      congr 1
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hbi : (activeVertsFinset L).filter (fun w ↦ st.vtype w = .isolated) =
          (isolatedEdgesFinset L).biUnion Sym2.toFinset := by
        ext w
        simp only [Finset.mem_filter, mem_activeVertsFinset_iff, Finset.mem_biUnion,
          mem_isolatedEdgesFinset, Sym2.mem_toFinset]
        constructor
        · rintro ⟨_, hi⟩
          obtain ⟨e, hwe, hiso⟩ := (hinv.vtype_isolated w).mp hi
          exact ⟨e, hiso, hwe⟩
        · rintro ⟨e, hiso, hwe⟩
          exact ⟨mem_activeVerts_iff.mpr ⟨e, hiso.mem, hwe⟩,
            (hinv.vtype_isolated w).mpr ⟨e, hwe, hiso⟩⟩
      have hdisj : Set.PairwiseDisjoint (isolatedEdgesFinset L : Set (Sym2 V)) Sym2.toFinset := by
        intro e₁ h1 e₂ h2 hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        rw [Sym2.mem_toFinset] at hw1 hw2
        exact (mem_isolatedEdgesFinset.mp h1).disjoint_other e₂
          (mem_isolatedEdgesFinset.mp h2).mem hne.symm w hw1 hw2
      have hcard_bi : ((activeVertsFinset L).filter (fun w ↦ st.vtype w = .isolated)).card =
          2 * (isolatedEdgesFinset L).card := by
        rw [hbi, Finset.card_biUnion hdisj]
        have h2 : ∀ e ∈ isolatedEdgesFinset L, e.toFinset.card = 2 := by
          intro e he
          have hnd : ¬ e.IsDiag := hL.simple.not_isDiag e (mem_isolatedEdgesFinset.mp he).mem
          induction e using Sym2.ind with
          | _ x y =>
            have hxy : x ≠ y := by simpa [Sym2.mk_isDiag_iff] using hnd
            have htf : s(x, y).toFinset = {x, y} := by
              ext z; simp [Sym2.mem_toFinset, Sym2.mem_iff]
            rw [htf, Finset.card_pair hxy]
        rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
      rw [hcard_bi]; push_cast; ring
    -- Part 2: double sum of `β` equals `2 * ∑_{e ∈ L.toFinset} st.β e`
    have hpart2 : ∑ w ∈ activeVertsFinset L, ∑ e ∈ L.toFinset.filter (w ∈ ·), st.β e =
        2 * ∑ e ∈ L.toFinset, st.β e := by
      have hswap : ∑ w ∈ activeVertsFinset L, ∑ e ∈ L.toFinset.filter (w ∈ ·), st.β e =
          ∑ e ∈ L.toFinset, ∑ w ∈ (activeVertsFinset L).filter (· ∈ e), st.β e := by
        trans ∑ w ∈ activeVertsFinset L, ∑ e ∈ L.toFinset, if w ∈ e then st.β e else 0
        · refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_filter _ _
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun e _ ↦ (Finset.sum_filter _ _).symm
      rw [hswap, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have heL : e ∈ L := List.mem_toFinset.mp he
      have hnd : ¬ e.IsDiag := hL.simple.not_isDiag e heL
      induction e using Sym2.ind with
      | _ x y =>
        have hxy : x ≠ y := by simpa [Sym2.mk_isDiag_iff] using hnd
        have hf : (activeVertsFinset L).filter (· ∈ s(x, y)) = {x, y} := by
          ext w
          simp only [Finset.mem_filter, mem_activeVertsFinset_iff, Sym2.mem_iff,
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · exact fun h ↦ h.2
          · rintro (rfl | rfl)
            · exact ⟨mem_activeVerts_iff.mpr ⟨s(w, y), heL, by simp⟩, Or.inl rfl⟩
            · exact ⟨mem_activeVerts_iff.mpr ⟨s(x, w), heL, by simp⟩, Or.inr rfl⟩
        rw [hf, Finset.sum_pair hxy]; ring
    rw [hpart1, hpart2]
    have hreps_nn : (0 : ℝ) ≤ (2 / 8 : ℝ) * (st.nonTrivReps.card : ℝ) := by positivity
    linarith [hinv.surplus]
  rw [forestMCMFracAlg_frac]
  exact primalDual_unweighted hL.simple hM hα_nn hsum_α_tilde hdual

/-- **Theorem 3** (`thm:forestealg`, `main.tex:904-915`): For Edge Arrival Online MCM with free
disposal on Forests, there exists a `5/8`-competitive randomized integral online algorithm. -/
theorem thm_forest_mcm_alg [DecidableEq V] :
    ∃ R : RandOnlineAlg V IsForestArrival, R.IsCompetitive (5 / 8) := by
  refine rounding_forest (forestMCMFracAlg (V := V)) forestMCMFracAlg_isCompetitive ?_ ?_
  · intro L hL e hiso
    rw [forestMCMFracAlg_frac]
    exact ((forestMCMRun_inv hL).iso_edge_x e hiso).1
  · intro L u v hLe hntm
    obtain ⟨u', v', heq, _, _, _, hstep⟩ := forestMCMRun_append_step hLe
    rw [forestMCMFracAlg_frac, hstep]
    have hpres := (stepWith_preserves (heq ▸ hLe) (forestMCMRun_inv hLe.of_append_singleton)).2.2
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hpres hntm
    · rw [Sym2.eq_swap]
      have hntm' : IsNonTrivialMerge L v u :=
        ⟨hntm.v_active, hntm.u_active, hntm.v_not_isolated, hntm.u_not_isolated⟩
      have h1 := hpres hntm'
      linarith

/-! ### Case-1 Counterexample to Literal Algorithm 4 (`alg:FracMCMmerge`, `main.tex:712-716`) -/

/-- Literal transcription of Algorithm 4 (`alg:FracMCMmerge`, `main.tex:712-741`): checks
`α(u) + α(v) ≥ 3/8` BEFORE disposing unstable parent edges of leaves among `{u, v}`. -/
noncomputable def ForestMCMState.stepNonTrivialMergeLiteral [DecidableEq V]
    (st : ForestMCMState V) (u v : V) : ForestMCMState V := by
  classical
  exact
    let reps' :=
      if h : ∃ r ∈ st.nonTrivReps, (graphOfEdges st.edges).Reachable v r then
        st.nonTrivReps.erase h.choose
      else st.nonTrivReps
    if 3 / 8 ≤ st.α u + st.α v then
      -- Literal `main.tex:712-716`: NO leaf parent-edge disposal performed!
      let αu := if st.vtype u = .leaf then 2 / 8
                else if st.vtype u = .typeB ∧ st.α u = 2 / 8 then 3 / 8 else st.α u
      let αv := if st.vtype v = .leaf then 2 / 8
                else if st.vtype v = .typeB ∧ st.α v = 2 / 8 then 3 / 8 else st.α v
      let tu := if st.vtype u = .leaf then .typeB else st.vtype u
      let tv := if st.vtype v = .leaf then .typeB else st.vtype v
      { st with
        edges := st.edges ++ [s(u, v)]
        x := Function.update st.x s(u, v) 0
        α := Function.update (Function.update st.α u αu) v αv
        vtype := Function.update (Function.update st.vtype u tu) v tv
        isGrowing := Function.update st.isGrowing s(u, v) false
        nonTrivReps := reps' }
    else
      st.stepNonTrivialMerge u v

theorem ForestMCMState.stepNonTrivialMergeLiteral_eq [DecidableEq V]
    (st : ForestMCMState V) (u v : V) :
    st.stepNonTrivialMergeLiteral u v = by
      classical
      exact
        let reps' :=
          if h : ∃ r ∈ st.nonTrivReps, (graphOfEdges st.edges).Reachable v r then
            st.nonTrivReps.erase h.choose
          else st.nonTrivReps
        if 3 / 8 ≤ st.α u + st.α v then
          let αu := if st.vtype u = .leaf then 2 / 8
                    else if st.vtype u = .typeB ∧ st.α u = 2 / 8 then 3 / 8 else st.α u
          let αv := if st.vtype v = .leaf then 2 / 8
                    else if st.vtype v = .typeB ∧ st.α v = 2 / 8 then 3 / 8 else st.α v
          let tu := if st.vtype u = .leaf then .typeB else st.vtype u
          let tv := if st.vtype v = .leaf then .typeB else st.vtype v
          { st with
            edges := st.edges ++ [s(u, v)]
            x := Function.update st.x s(u, v) 0
            α := Function.update (Function.update st.α u αu) v αv
            vtype := Function.update (Function.update st.vtype u tu) v tv
            isGrowing := Function.update st.isGrowing s(u, v) false
            nonTrivReps := reps' }
        else
          st.stepNonTrivialMerge u v := by rfl

/-- Explicit 6-edge forest prefix on `Fin 9` producing leaf `4` with unstable parent edge
`x(3, 4) = 6/8` and a separate tree with Type A root `5` (`α(5) = 6/8`). -/
def alg4CexPrefix : List (Sym2 (Fin 9)) :=
  [s(0, 1), s(0, 2), s(0, 3), s(3, 4), s(5, 6), s(5, 7)]

/-- Explicit 8-edge forest arrival sequence on `Fin 9` refuting literal `alg:FracMCMmerge`. -/
def alg4CexFull : List (Sym2 (Fin 9)) :=
  alg4CexPrefix ++ [s(4, 5), s(4, 8)]

private theorem alg4CexFull_isForest : IsForestArrival alg4CexFull := by
  have htree : IsGrowingTreeArrival
      [s((0 : Fin 9), 1), s(0, 2), s(0, 3), s(3, 4), s(4, 5), s(5, 6), s(5, 7), s(4, 8)] := by
    have h1 : IsGrowingTreeArrival [s((0 : Fin 9), 1)] :=
      IsGrowingTreeArrival.singleton (by decide)
    have h2 := h1.append_singleton (u := (0 : Fin 9)) (v := 2) (by decide)
      (Or.inr ⟨mem_activeVerts_iff.mpr ⟨s(0, 1), by simp, by simp⟩, by
        simp [mem_activeVerts_iff]⟩)
    have h3 := h2.append_singleton (u := (0 : Fin 9)) (v := 3) (by decide)
      (Or.inr ⟨mem_activeVerts_iff.mpr ⟨s(0, 1), by simp, by simp⟩, by
        simp [mem_activeVerts_iff]⟩)
    have h4 := h3.append_singleton (u := (3 : Fin 9)) (v := 4) (by decide)
      (Or.inr ⟨mem_activeVerts_iff.mpr ⟨s(0, 3), by simp, by simp⟩, by
        simp [mem_activeVerts_iff]⟩)
    have h5 := h4.append_singleton (u := (4 : Fin 9)) (v := 5) (by decide)
      (Or.inr ⟨mem_activeVerts_iff.mpr ⟨s(3, 4), by simp, by simp⟩, by
        simp [mem_activeVerts_iff]⟩)
    have h6 := h5.append_singleton (u := (5 : Fin 9)) (v := 6) (by decide)
      (Or.inr ⟨mem_activeVerts_iff.mpr ⟨s(4, 5), by simp, by simp⟩, by
        simp [mem_activeVerts_iff]⟩)
    have h7 := h6.append_singleton (u := (5 : Fin 9)) (v := 7) (by decide)
      (Or.inr ⟨mem_activeVerts_iff.mpr ⟨s(4, 5), by simp, by simp⟩, by
        simp [mem_activeVerts_iff]⟩)
    exact h7.append_singleton (u := (4 : Fin 9)) (v := 8) (by decide)
      (Or.inr ⟨mem_activeVerts_iff.mpr ⟨s(3, 4), by simp, by simp⟩, by
        simp [mem_activeVerts_iff]⟩)
  have hperm : alg4CexFull.Perm
      [s((0 : Fin 9), 1), s(0, 2), s(0, 3), s(3, 4), s(4, 5), s(5, 6), s(5, 7), s(4, 8)] := by
    dsimp only [alg4CexFull, alg4CexPrefix]
    refine List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ ?_)))
    have hsw1 : [s((5 : Fin 9), 6), s(5, 7), s(4, 5), s(4, 8)].Perm
        [s(5, 6), s(4, 5), s(5, 7), s(4, 8)] :=
      List.Perm.cons _ (List.Perm.swap _ _ _)
    have hsw2 : [s((5 : Fin 9), 6), s(4, 5), s(5, 7), s(4, 8)].Perm
        [s(4, 5), s(5, 6), s(5, 7), s(4, 8)] :=
      List.Perm.swap _ _ _
    exact hsw1.trans hsw2
  have hf := htree.isForestArrival
  exact ⟨⟨hperm.nodup_iff.mpr hf.simple.nodup, fun e he ↦ hf.simple.not_isDiag e (hperm.subset he)⟩,
    hf.acyclic.anti (graphOfEdges_mono hperm.subset)⟩

private theorem alg4CexPrefix_state :
    let st₆ := forestMCMRun alg4CexPrefix
    st₆.edges = alg4CexPrefix ∧
    st₆.vtype 4 = .leaf ∧ st₆.vtype 5 = .typeA ∧
    st₆.α 4 = 0 ∧ st₆.α 5 = 6 / 8 ∧
    st₆.x s(3, 4) = 6 / 8 ∧ st₆.isGrowing s(3, 4) = true ∧
    incidentSum alg4CexPrefix st₆.x 4 = 6 / 8 ∧
    ∀ e ∈ alg4CexPrefix, st₆.β e = 0 := by
  classical
  have hF8 : IsForestArrival alg4CexFull := alg4CexFull_isForest
  have hF8' : IsForestArrival ((alg4CexPrefix ++ [s(4, 5)]) ++ [s(4, 8)]) := by
    simpa [alg4CexFull, List.append_assoc] using hF8
  have hF7 : IsForestArrival (alg4CexPrefix ++ [s(4, 5)]) := hF8'.of_append_singleton
  have hF6 : IsForestArrival alg4CexPrefix := hF7.of_append_singleton
  have hF5 : IsForestArrival [s((0 : Fin 9), 1), s(0, 2), s(0, 3), s(3, 4), s(5, 6)] :=
    (show IsForestArrival ([s((0 : Fin 9), 1), s(0, 2), s(0, 3), s(3, 4), s(5, 6)] ++ [s(5, 7)])
      from hF6).of_append_singleton
  have hF4 : IsForestArrival [s((0 : Fin 9), 1), s(0, 2), s(0, 3), s(3, 4)] :=
    (show IsForestArrival ([s((0 : Fin 9), 1), s(0, 2), s(0, 3), s(3, 4)] ++ [s(5, 6)])
      from hF5).of_append_singleton
  have hF3 : IsForestArrival [s((0 : Fin 9), 1), s(0, 2), s(0, 3)] :=
    (show IsForestArrival ([s((0 : Fin 9), 1), s(0, 2), s(0, 3)] ++ [s(3, 4)])
      from hF4).of_append_singleton
  have hF2 : IsForestArrival [s((0 : Fin 9), 1), s(0, 2)] :=
    (show IsForestArrival ([s((0 : Fin 9), 1), s(0, 2)] ++ [s(0, 3)])
      from hF3).of_append_singleton
  have hF1 : IsForestArrival [s((0 : Fin 9), 1)] :=
    (show IsForestArrival ([s((0 : Fin 9), 1)] ++ [s(0, 2)])
      from hF2).of_append_singleton
  have hinv6 := forestMCMRun_inv hF6
  -- Step 1: `s(0, 1)` -> isolated edge `x(0, 1) = 1`, `vtype 0 = vtype 1 = .isolated`, `β = 0`
  have hst1 : ∀ w, (forestMCMRun [s((0 : Fin 9), 1)]).vtype w =
      if w = 0 ∨ w = 1 then .isolated else .inactive := by
    have hinv1 := forestMCMRun_inv hF1
    intro w
    by_cases hw : w = 0 ∨ w = 1
    · rw [ite_eq_left hw]
      exact (hinv1.vtype_isolated w).mpr ⟨s(0, 1), Sym2.mem_iff.mpr hw,
        ⟨by simp, fun e' he' hne ↦ absurd (List.mem_singleton.mp he') hne⟩⟩
    · rw [ite_eq_right hw]
      exact (hinv1.vtype_inactive w).mpr (by simp [mem_activeVerts_iff, Sym2.mem_iff, hw])
  have hβ1 : ∀ e, (forestMCMRun [s((0 : Fin 9), 1)]).β e = 0 := by
    obtain ⟨u, v, heq, _, _, _, hstep⟩ := forestMCMRun_append_step (L := []) hF1
    dsimp only [List.nil_append] at hstep
    rw [hstep, forestMCMRun_nil, ForestMCMState.stepWith_eq]
    have hnil := forestMCMInv_nil (V := Fin 9)
    have hi : (ForestMCMState.empty (Fin 9)).vtype u = .inactive ∧
        (ForestMCMState.empty (Fin 9)).vtype v = .inactive :=
      ⟨(hnil.vtype_inactive u).mpr (by simp), (hnil.vtype_inactive v).mpr (by simp)⟩
    rw [ite_eq_left hi, ForestMCMState.stepIsolated_eq]
    intro e; exact hnil.β_zero_notMem e (by simp)
  -- Step 2: `s(0, 2)` -> `stepGrowFromIsolated 0 2 1`
  have hst2_eq : forestMCMRun [s((0 : Fin 9), 1), s(0, 2)] =
      (forestMCMRun [s((0 : Fin 9), 1)]).stepGrowFromIsolated 0 2 1 := by
    obtain ⟨u, v, heq, _, _, _, hstep⟩ :=
      forestMCMRun_append_step (L := [s((0 : Fin 9), 1)]) hF2
    dsimp only [List.cons_append, List.nil_append] at hstep
    rw [hstep, ForestMCMState.stepWith_eq]
    have h0 : (forestMCMRun [s((0 : Fin 9), 1)]).vtype 0 = .isolated := by simp [hst1]
    have h2 : (forestMCMRun [s((0 : Fin 9), 1)]).vtype 2 = .inactive := by simp [hst1]
    have hed1 : (forestMCMRun [s((0 : Fin 9), 1)]).edges = [s(0, 1)] :=
      (forestMCMRun_inv hF1).edges_eq
    have step_02 : (forestMCMRun [s((0 : Fin 9), 1)]).stepGrowing 0 2 =
        (forestMCMRun [s((0 : Fin 9), 1)]).stepGrowFromIsolated 0 2 1 := by
      rw [ForestMCMState.stepGrowing_eq, h0]
      have hex : ∃ a, a ≠ (0 : Fin 9) ∧ s(a, 0) ∈ (forestMCMRun [s((0 : Fin 9), 1)]).edges :=
        ⟨1, by decide, by rw [hed1]; simp [Sym2.eq_swap]⟩
      rw [dite_eq_left hex]
      have hch : hex.choose = 1 := by
        have hm : s(hex.choose, 0) ∈ [s((0 : Fin 9), 1)] :=
          Eq.mp (congrArg (s(hex.choose, 0) ∈ ·) hed1) hex.choose_spec.2
        rw [List.mem_singleton] at hm
        rcases Sym2.eq_iff.mp hm with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd h1 hex.choose_spec.1
        · exact h1
      rw [hch]
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [h0, h2, reduceCtorEq, false_and, ↓reduceIte, step_02]
    · simp only [h0, h2, reduceCtorEq, and_false, ↓reduceIte, step_02]
  -- Step 3: `s(0, 3)` -> `stepGrowTypeA 0 3`, producing `x(0, 3) = 2/8`, `vtype 3 = .leaf`
  have hst3_eq : forestMCMRun [s((0 : Fin 9), 1), s(0, 2), s(0, 3)] =
      (forestMCMRun [s((0 : Fin 9), 1), s(0, 2)]).stepGrowTypeA 0 3 := by
    obtain ⟨u, v, heq, _, _, _, hstep⟩ :=
      forestMCMRun_append_step (L := [s((0 : Fin 9), 1), s(0, 2)]) hF3
    dsimp only [List.cons_append, List.nil_append] at hstep
    rw [hstep, ForestMCMState.stepWith_eq]
    have h0 : (forestMCMRun [s((0 : Fin 9), 1), s(0, 2)]).vtype 0 = .typeA := by
      rw [hst2_eq, ForestMCMState.stepGrowFromIsolated_eq]; dsimp only
      rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
        Function.update_self]
    have h3 : (forestMCMRun [s((0 : Fin 9), 1), s(0, 2)]).vtype 3 = .inactive := by
      rw [hst2_eq, ForestMCMState.stepGrowFromIsolated_eq]; dsimp only
      rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
        Function.update_of_ne (by decide), hst1]; simp
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [h0, h3, reduceCtorEq, false_and, ↓reduceIte, ForestMCMState.stepGrowing_eq]
    · simp only [h0, h3, reduceCtorEq, and_false, ↓reduceIte, ForestMCMState.stepGrowing_eq]
  have hx03 : (forestMCMRun [s((0 : Fin 9), 1), s(0, 2), s(0, 3)]).x s(0, 3) = 2 / 8 := by
    rw [hst3_eq, ForestMCMState.stepGrowTypeA_eq]; dsimp only
    rw [Function.update_self]
    have hed2 : (forestMCMRun [s((0 : Fin 9), 1), s(0, 2)]).edges = [s(0, 1), s(0, 2)] :=
      (forestMCMRun_inv hF2).edges_eq
    have hg01 : (forestMCMRun [s((0 : Fin 9), 1), s(0, 2)]).isGrowing s(0, 1) = true := by
      rw [hst2_eq, ForestMCMState.stepGrowFromIsolated_eq]; dsimp only
      rw [Function.update_of_ne (by decide), Sym2.eq_swap (a := (0 : Fin 9)) (b := 1),
        Function.update_self]
    have hg02 : (forestMCMRun [s((0 : Fin 9), 1), s(0, 2)]).isGrowing s(0, 2) = true := by
      rw [hst2_eq, ForestMCMState.stepGrowFromIsolated_eq]; dsimp only; rw [Function.update_self]
    have hx01 : (forestMCMRun [s((0 : Fin 9), 1), s(0, 2)]).x s(0, 1) = 4 / 8 := by
      rw [hst2_eq, ForestMCMState.stepGrowFromIsolated_eq]; dsimp only
      rw [Function.update_of_ne (by decide), Sym2.eq_swap (a := (0 : Fin 9)) (b := 1),
        Function.update_self]
    have hx02 : (forestMCMRun [s((0 : Fin 9), 1), s(0, 2)]).x s(0, 2) = 4 / 8 := by
      rw [hst2_eq, ForestMCMState.stepGrowFromIsolated_eq]; dsimp only; rw [Function.update_self]
    rw [hed2, incidentSum_eq_sum]
    have hfilt : ([s((0 : Fin 9), 1), s(0, 2)].toFinset).filter ((0 : Fin 9) ∈ ·) =
        {s(0, 1), s(0, 2)} := by
      ext e; simp only [Finset.mem_filter, List.mem_toFinset, List.mem_cons, List.not_mem_nil,
        or_false, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rcases h with rfl | rfl <;> simp⟩⟩
    rw [hfilt, Finset.sum_pair (by decide)]
    have hm1 : s((0 : Fin 9), 1) ∈ ([s((0 : Fin 9), 1), s(0, 2)].toFinset).filter
        (fun e' ↦ (forestMCMRun [s(0, 1), s(0, 2)]).isGrowing e' = true ∧ (0 : Fin 9) ∈ e' ∧
          4 / 8 ≤ (forestMCMRun [s(0, 1), s(0, 2)]).x e') := by
      rw [Finset.mem_filter]; exact ⟨by simp, hg01, by simp, by linarith⟩
    have hm2 : s((0 : Fin 9), 2) ∈ ([s((0 : Fin 9), 1), s(0, 2)].toFinset).filter
        (fun e' ↦ (forestMCMRun [s(0, 1), s(0, 2)]).isGrowing e' = true ∧ (0 : Fin 9) ∈ e' ∧
          4 / 8 ≤ (forestMCMRun [s(0, 1), s(0, 2)]).x e') := by
      rw [Finset.mem_filter]; exact ⟨by simp, hg02, by simp, by linarith⟩
    rw [ite_eq_left hm1, ite_eq_left hm2]; norm_num
  -- Step 4: `s(3, 4)` -> `stepGrowLeaf 3 4`, producing `x(3, 4) = 6/8`, `vtype 4 = .leaf`
  have hst4_eq : forestMCMRun [s((0 : Fin 9), 1), s(0, 2), s(0, 3), s(3, 4)] =
      (forestMCMRun [s((0 : Fin 9), 1), s(0, 2), s(0, 3)]).stepGrowLeaf 3 4 := by
    obtain ⟨u, v, heq, _, _, _, hstep⟩ :=
      forestMCMRun_append_step (L := [s((0 : Fin 9), 1), s(0, 2), s(0, 3)]) hF4
    dsimp only [List.cons_append, List.nil_append] at hstep
    rw [hstep, ForestMCMState.stepWith_eq]
    have h3 : (forestMCMRun [s((0 : Fin 9), 1), s(0, 2), s(0, 3)]).vtype 3 = .leaf := by
      rw [hst3_eq, ForestMCMState.stepGrowTypeA_eq]; dsimp only; rw [Function.update_self]
    have h4 : (forestMCMRun [s((0 : Fin 9), 1), s(0, 2), s(0, 3)]).vtype 4 = .inactive :=
      ((forestMCMRun_inv hF3).vtype_inactive 4).mpr (by simp [mem_activeVerts_iff])
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [h3, h4, reduceCtorEq, false_and, ↓reduceIte, ForestMCMState.stepGrowing_eq]
    · simp only [h3, h4, reduceCtorEq, and_false, ↓reduceIte, ForestMCMState.stepGrowing_eq]
  have hx34_4 :
      (forestMCMRun [s((0 : Fin 9), 1), s(0, 2), s(0, 3), s(3, 4)]).x s(3, 4) = 6 / 8 := by
    have hinv3 := forestMCMRun_inv hF3
    have h3l : (forestMCMRun [s((0 : Fin 9), 1), s(0, 2), s(0, 3)]).vtype 3 = .leaf := by
      rw [hst3_eq, ForestMCMState.stepGrowTypeA_eq]; dsimp only; rw [Function.update_self]
    have hp3 : (forestMCMRun [s((0 : Fin 9), 1), s(0, 2), s(0, 3)]).parent 3 = some 0 := by
      rw [hst3_eq, ForestMCMState.stepGrowTypeA_eq]; dsimp only; rw [Function.update_self]
    have hdisp3 : (forestMCMRun [s((0 : Fin 9), 1), s(0, 2), s(0, 3)]).disposeLeafEdge 3 =
        forestMCMRun [s((0 : Fin 9), 1), s(0, 2), s(0, 3)] := by
      rw [ForestMCMState.disposeLeafEdge_eq, hp3]; dsimp only
      rw [ite_eq_right (by linarith)]
    rw [hst4_eq, ForestMCMState.stepGrowLeaf_eq]; dsimp only
    rw [Function.update_self, hdisp3, hinv3.edges_eq, incidentSum_leaf_eq hinv3 h3l hp3, hx03]
    norm_num
  have hβ4 : ∀ e, (forestMCMRun [s((0 : Fin 9), 1), s(0, 2), s(0, 3), s(3, 4)]).β e = 0 := by
    intro e
    have hβ3 : (forestMCMRun [s((0 : Fin 9), 1), s(0, 2), s(0, 3)]).β e = 0 := by
      rw [hst3_eq, ForestMCMState.stepGrowTypeA_eq]; dsimp only
      rw [hst2_eq, ForestMCMState.stepGrowFromIsolated_eq]; dsimp only
      exact hβ1 e
    rw [hst4_eq, ForestMCMState.stepGrowLeaf_eq]; dsimp only
    have hp3 : (forestMCMRun [s((0 : Fin 9), 1), s(0, 2), s(0, 3)]).parent 3 = some 0 := by
      rw [hst3_eq, ForestMCMState.stepGrowTypeA_eq]; dsimp only; rw [Function.update_self]
    rw [ForestMCMState.disposeLeafEdge_eq, hp3]; dsimp only
    rw [ite_eq_right (by linarith)]; exact hβ3
  -- Step 5: `s(5, 6)` -> `stepIsolated` (both 5 and 6 inactive)
  have hst5_x34 : (forestMCMRun [s((0 : Fin 9), 1), s(0, 2), s(0, 3), s(3, 4), s(5, 6)]).x
      s(3, 4) = 6 / 8 := by
    obtain ⟨u, v, heq, _, _, _, hstep⟩ :=
      forestMCMRun_append_step (L := [s((0 : Fin 9), 1), s(0, 2), s(0, 3), s(3, 4)]) hF5
    have hinv4 := forestMCMRun_inv hF4
    have h5i : (forestMCMRun [s((0 : Fin 9), 1), s(0, 2), s(0, 3), s(3, 4)]).vtype 5 = .inactive :=
      (hinv4.vtype_inactive 5).mpr (by simp [mem_activeVerts_iff])
    have h6i : (forestMCMRun [s((0 : Fin 9), 1), s(0, 2), s(0, 3), s(3, 4)]).vtype 6 = .inactive :=
      (hinv4.vtype_inactive 6).mpr (by simp [mem_activeVerts_iff])
    dsimp only [List.cons_append, List.nil_append] at hstep
    rw [hstep, ForestMCMState.stepWith_eq]
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [ite_eq_left ⟨h5i, h6i⟩, ForestMCMState.stepIsolated_eq]; dsimp only
      rw [Function.update_of_ne (by decide)]; exact hx34_4
    · rw [ite_eq_left ⟨h6i, h5i⟩, ForestMCMState.stepIsolated_eq]; dsimp only
      rw [Function.update_of_ne (by decide)]; exact hx34_4
  have hst5_v4 : (forestMCMRun [s((0 : Fin 9), 1), s(0, 2), s(0, 3), s(3, 4), s(5, 6)]).vtype 4 =
      .leaf := by
    obtain ⟨u, v, heq, _, _, _, hstep⟩ :=
      forestMCMRun_append_step (L := [s((0 : Fin 9), 1), s(0, 2), s(0, 3), s(3, 4)]) hF5
    have hinv4 := forestMCMRun_inv hF4
    have h5i : (forestMCMRun [s((0 : Fin 9), 1), s(0, 2), s(0, 3), s(3, 4)]).vtype 5 = .inactive :=
      (hinv4.vtype_inactive 5).mpr (by simp [mem_activeVerts_iff])
    have h6i : (forestMCMRun [s((0 : Fin 9), 1), s(0, 2), s(0, 3), s(3, 4)]).vtype 6 = .inactive :=
      (hinv4.vtype_inactive 6).mpr (by simp [mem_activeVerts_iff])
    have h4l : (forestMCMRun [s((0 : Fin 9), 1), s(0, 2), s(0, 3), s(3, 4)]).vtype 4 = .leaf := by
      rw [hst4_eq, ForestMCMState.stepGrowLeaf_eq]; dsimp only; rw [Function.update_self]
    dsimp only [List.cons_append, List.nil_append] at hstep
    rw [hstep, ForestMCMState.stepWith_eq]
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [ite_eq_left ⟨h5i, h6i⟩, ForestMCMState.stepIsolated_eq]; dsimp only
      rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact h4l
    · rw [ite_eq_left ⟨h6i, h5i⟩, ForestMCMState.stepIsolated_eq]; dsimp only
      rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact h4l
  have hβ5 :
      ∀ e, (forestMCMRun [s((0 : Fin 9), 1), s(0, 2), s(0, 3), s(3, 4), s(5, 6)]).β e = 0 := by
    intro e
    obtain ⟨u, v, heq, _, _, _, hstep⟩ :=
      forestMCMRun_append_step (L := [s((0 : Fin 9), 1), s(0, 2), s(0, 3), s(3, 4)]) hF5
    have hinv4 := forestMCMRun_inv hF4
    have h5i : (forestMCMRun [s((0 : Fin 9), 1), s(0, 2), s(0, 3), s(3, 4)]).vtype 5 = .inactive :=
      (hinv4.vtype_inactive 5).mpr (by simp [mem_activeVerts_iff])
    have h6i : (forestMCMRun [s((0 : Fin 9), 1), s(0, 2), s(0, 3), s(3, 4)]).vtype 6 = .inactive :=
      (hinv4.vtype_inactive 6).mpr (by simp [mem_activeVerts_iff])
    dsimp only [List.cons_append, List.nil_append] at hstep
    rw [hstep, ForestMCMState.stepWith_eq]
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [ite_eq_left ⟨h5i, h6i⟩, ForestMCMState.stepIsolated_eq]; exact hβ4 e
    · rw [ite_eq_left ⟨h6i, h5i⟩, ForestMCMState.stepIsolated_eq]; exact hβ4 e
  -- Step 6: `s(5, 7)` -> `stepGrowFromIsolated 5 7 6`
  have hst6_eq : forestMCMRun alg4CexPrefix =
      (forestMCMRun [s((0 : Fin 9), 1), s(0, 2), s(0, 3), s(3, 4), s(5, 6)]).stepGrowFromIsolated
        5 7 6 := by
    obtain ⟨u, v, heq, _, _, _, hstep⟩ :=
      forestMCMRun_append_step (L := [s((0 : Fin 9), 1), s(0, 2), s(0, 3), s(3, 4), s(5, 6)]) hF6
    have hinv5 := forestMCMRun_inv hF5
    have h5iso : (forestMCMRun [s((0 : Fin 9), 1), s(0, 2), s(0, 3), s(3, 4), s(5, 6)]).vtype 5 =
        .isolated := (hinv5.vtype_isolated 5).mpr ⟨s(5, 6), by simp,
      ⟨by simp, fun e' he' hne w hwe hwe' ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
        rcases he' with rfl | rfl | rfl | rfl | rfl
        · rw [Sym2.mem_iff] at hwe hwe'; rcases hwe with rfl | rfl <;> simp at hwe'
        · rw [Sym2.mem_iff] at hwe hwe'; rcases hwe with rfl | rfl <;> simp at hwe'
        · rw [Sym2.mem_iff] at hwe hwe'; rcases hwe with rfl | rfl <;> simp at hwe'
        · rw [Sym2.mem_iff] at hwe hwe'; rcases hwe with rfl | rfl <;> simp at hwe'
        · exact hne rfl⟩⟩
    have h7ina : (forestMCMRun [s((0 : Fin 9), 1), s(0, 2), s(0, 3), s(3, 4), s(5, 6)]).vtype 7 =
        .inactive := (hinv5.vtype_inactive 7).mpr (by simp [mem_activeVerts_iff])
    have step_57 :
        (forestMCMRun [s((0 : Fin 9), 1), s(0, 2), s(0, 3), s(3, 4), s(5, 6)]).stepGrowing 5 7 =
        (forestMCMRun [s((0 : Fin 9), 1), s(0, 2), s(0, 3), s(3, 4), s(5, 6)]).stepGrowFromIsolated
          5 7 6 := by
      rw [ForestMCMState.stepGrowing_eq, h5iso]
      have hex : ∃ a, a ≠ (5 : Fin 9) ∧
          s(a, 5) ∈ (forestMCMRun [s((0 : Fin 9), 1), s(0, 2), s(0, 3), s(3, 4), s(5, 6)]).edges :=
        ⟨6, by decide, by rw [hinv5.edges_eq]; simp [Sym2.eq_swap]⟩
      rw [dite_eq_left hex]
      have hch : hex.choose = 6 := by
        have hm : s(hex.choose, 5) ∈ [s((0 : Fin 9), 1), s(0, 2), s(0, 3), s(3, 4), s(5, 6)] :=
          Eq.mp (congrArg (s(hex.choose, 5) ∈ ·) hinv5.edges_eq) hex.choose_spec.2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h | h | h | h | h
        · exfalso; have h5 : (5 : Fin 9) ∈ s(0, 1) := h ▸ (by simp); simp at h5
        · exfalso; have h5 : (5 : Fin 9) ∈ s(0, 2) := h ▸ (by simp); simp at h5
        · exfalso; have h5 : (5 : Fin 9) ∈ s(0, 3) := h ▸ (by simp); simp at h5
        · exfalso; have h5 : (5 : Fin 9) ∈ s(3, 4) := h ▸ (by simp); simp at h5
        · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact absurd h1 hex.choose_spec.1
          · exact h1
      rw [hch]
    change forestMCMRun alg4CexPrefix = _ at hstep
    rw [hstep, ForestMCMState.stepWith_eq]
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [h5iso, h7ina, reduceCtorEq, false_and, ↓reduceIte, step_57]
    · simp only [h5iso, h7ina, reduceCtorEq, and_false, ↓reduceIte, step_57]
  -- Extract all desired properties of `st₆ = forestMCMRun alg4CexPrefix`
  have h4l6 : (forestMCMRun alg4CexPrefix).vtype 4 = .leaf := by
    rw [hst6_eq, ForestMCMState.stepGrowFromIsolated_eq]; dsimp only
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
      Function.update_of_ne (by decide)]; exact hst5_v4
  have h5A6 : (forestMCMRun alg4CexPrefix).vtype 5 = .typeA := by
    rw [hst6_eq, ForestMCMState.stepGrowFromIsolated_eq]; dsimp only
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_self]
  have hα5 : (forestMCMRun alg4CexPrefix).α 5 = 6 / 8 := by
    rw [hst6_eq, ForestMCMState.stepGrowFromIsolated_eq]; dsimp only; rw [Function.update_self]
  have hx34_6 : (forestMCMRun alg4CexPrefix).x s(3, 4) = 6 / 8 := by
    rw [hst6_eq, ForestMCMState.stepGrowFromIsolated_eq]; dsimp only
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact hst5_x34
  obtain ⟨hα4, _, p4, hp4, hmem4, hgr4, huniq4⟩ := hinv6.leaf_props 4 h4l6
  have hp4_eq : p4 = 3 := by
    have heq := huniq4 s(3, 4) (by simp [alg4CexPrefix]) (by simp)
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact h1.symm
    · exact absurd h1 (by decide)
  subst hp4_eq
  have hinc4 : incidentSum alg4CexPrefix (forestMCMRun alg4CexPrefix).x 4 = 6 / 8 := by
    rw [incidentSum_leaf_eq hinv6 h4l6 hp4, hx34_6]
  have hβ6 : ∀ e ∈ alg4CexPrefix, (forestMCMRun alg4CexPrefix).β e = 0 := fun e _ ↦ by
    rw [hst6_eq, ForestMCMState.stepGrowFromIsolated_eq]; exact hβ5 e
  exact ⟨hinv6.edges_eq, h4l6, h5A6, hα4, hα5, hx34_6, hgr4, hinc4, hβ6⟩

/-- **Case-1 Counterexample to Literal Algorithm 4** (`alg:FracMCMmerge`, `main.tex:712-716`):
on the valid 8-edge forest `alg4CexFull` on `Fin 9`:
1. Running literal `alg:FracMCMmerge` on the 7th edge `s(4, 5)` violates Invariant `inv:stableB` (2)
   (`x(3, 4) = 6/8 > 3/8` on a growing edge incident to Type B vertex `4`) and Invariant
   `inv:unsafe` (`α(4) + 1 - x(4) = 4/8 < 5/8` with zero uncertain dual edge `β = 0`).
2. Running Algorithm 3 (`stepGrowTypeB`) on the 8th edge `s(4, 8)` then assigns `x(4, 8) = 3/8`,
   yielding `incidentSum 4 = 9/8 > 1` and violating primal fractional matching feasibility!
3. On the exact same 8-edge forest `alg4CexFull`, the repaired algorithm `forestMCMRun` (which
   disposes unstable leaf edges before branching on `α(u) + α(v) ≥ 3/8`) preserves `ForestMCMInv`
   and primal feasibility. -/
theorem literal_alg4_counterexample :
    IsForestArrival alg4CexFull ∧
    (let st₆ := forestMCMRun alg4CexPrefix
     let st₇ := st₆.stepNonTrivialMergeLiteral 4 5
     let st₈ := st₇.stepGrowTypeB 4 8
     st₇.vtype 4 = .typeB ∧
     s((3 : Fin 9), 4) ∈ st₇.edges ∧
     st₇.isGrowing s(3, 4) = true ∧
     3 / 8 < st₇.x s(3, 4) ∧
     st₇.α 4 + 1 - incidentSum st₇.edges st₇.x 4 < 5 / 8 ∧
     (∀ e ∈ st₇.edges, st₇.β e = 0) ∧
     incidentSum st₈.edges st₈.x 4 = 9 / 8 ∧
     ¬ IsFractionalMatching st₈.edges st₈.x) ∧
    ForestMCMInv alg4CexFull (forestMCMRun alg4CexFull) := by
  classical
  have hF8 : IsForestArrival alg4CexFull := alg4CexFull_isForest
  obtain ⟨hed6, h4l, h5A, hα4, hα5, hx34, hgr34, hinc4_6, hβ6⟩ := alg4CexPrefix_state
  set st₆ := forestMCMRun alg4CexPrefix
  set st₇ := st₆.stepNonTrivialMergeLiteral 4 5
  set st₈ := st₇.stepGrowTypeB 4 8
  have hsum38 : 3 / 8 ≤ st₆.α 4 + st₆.α 5 := by linarith
  have hst7_eq : st₇ =
      { st₆ with
        edges := alg4CexPrefix ++ [s(4, 5)]
        x := Function.update st₆.x s(4, 5) 0
        α := Function.update (Function.update st₆.α 4 (2 / 8)) 5 (st₆.α 5)
        vtype := Function.update (Function.update st₆.vtype 4 .typeB) 5 .typeA
        isGrowing := Function.update st₆.isGrowing s(4, 5) false
        nonTrivReps :=
          if h : ∃ r ∈ st₆.nonTrivReps, (graphOfEdges st₆.edges).Reachable 5 r then
            st₆.nonTrivReps.erase h.choose
          else st₆.nonTrivReps } := by
    dsimp only [st₇]
    rw [ForestMCMState.stepNonTrivialMergeLiteral_eq]; dsimp only
    simp only [ite_eq_left hsum38, h4l, h5A, reduceCtorEq, false_and, ↓reduceIte, hed6]
  have hed7 : st₇.edges = alg4CexPrefix ++ [s(4, 5)] := by rw [hst7_eq]
  have hvt7_4 : st₇.vtype 4 = .typeB := by
    rw [hst7_eq]; dsimp only; rw [Function.update_of_ne (by decide), Function.update_self]
  have hα7_4 : st₇.α 4 = 2 / 8 := by
    rw [hst7_eq]; dsimp only; rw [Function.update_of_ne (by decide), Function.update_self]
  have hx7_34 : st₇.x s(3, 4) = 6 / 8 := by
    rw [hst7_eq]; dsimp only; rw [Function.update_of_ne (by decide)]; exact hx34
  have hgr7_34 : st₇.isGrowing s(3, 4) = true := by
    rw [hst7_eq]; dsimp only; rw [Function.update_of_ne (by decide)]; exact hgr34
  have hF8' : IsForestArrival ((alg4CexPrefix ++ [s(4, 5)]) ++ [s(4, 8)]) := by
    simpa [alg4CexFull, List.append_assoc] using hF8
  have hF6 : IsForestArrival alg4CexPrefix := hF8'.of_append_singleton.of_append_singleton
  have hβ7 : ∀ e ∈ st₇.edges, st₇.β e = 0 := by
    intro e he; rw [hst7_eq] at he ⊢; dsimp only at he ⊢
    rcases List.mem_append.mp he with heL | heS
    · exact hβ6 e heL
    · rw [List.mem_singleton.mp heS]
      exact (forestMCMRun_inv hF6).β_zero_notMem s(4, 5)
        (by simp [alg4CexPrefix])
  have hinc7_4 : incidentSum st₇.edges st₇.x 4 = 6 / 8 := by
    rw [hed7, hst7_eq]; dsimp only
    have htoF : (alg4CexPrefix ++ [s((4 : Fin 9), 5)]).toFinset =
        insert s(4, 5) alg4CexPrefix.toFinset := by ext e; simp
    rw [incidentSum_eq_sum, htoF, Finset.filter_insert, ite_eq_left (by simp)]
    have hnot : s((4 : Fin 9), 5) ∉ alg4CexPrefix.toFinset.filter ((4 : Fin 9) ∈ ·) := by
      simp [alg4CexPrefix]
    rw [Finset.sum_insert hnot, Function.update_self, zero_add]
    have hcongr : ∑ e ∈ alg4CexPrefix.toFinset.filter ((4 : Fin 9) ∈ ·),
        Function.update st₆.x s(4, 5) 0 e = incidentSum alg4CexPrefix st₆.x 4 := by
      rw [incidentSum_eq_sum]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have hne : e ≠ s(4, 5) := fun h ↦ hnot (h ▸ he)
      exact Function.update_of_ne hne 0 st₆.x
    rw [hcongr, hinc4_6]
  -- Now run `stepGrowTypeB 4 8`: since all `β = 0`, `makeSafeIfUnsafe 4` is a no-op!
  have hms7 : st₇.makeSafeIfUnsafe 4 = st₇ := by
    rw [ForestMCMState.makeSafeIfUnsafe_eq]
    rw [dite_eq_right (fun h ↦ by
      obtain ⟨e, he, _, hb⟩ := h.2
      rw [hβ7 e he] at hb; norm_num at hb)]
  have hinc8_4 : incidentSum st₈.edges st₈.x 4 = 9 / 8 := by
    have hst8_eq : st₈ =
        { st₇ with
          edges := st₇.edges ++ [s(4, 8)]
          x := Function.update st₇.x s(4, 8) (3 / 8)
          α := Function.update st₇.α 4 (5 / 8)
          vtype := Function.update st₇.vtype 8 .leaf
          parent := Function.update st₇.parent 8 (some 4)
          isGrowing := Function.update st₇.isGrowing s(4, 8) true } := by
      dsimp only [st₈]
      rw [ForestMCMState.stepGrowTypeB_eq]; dsimp only
      rw [hms7, hα7_4]
      have hm : max (5 / 8 - 2 / 8 : ℝ) 0 = 3 / 8 := by norm_num
      have ha : (2 / 8 + 3 / 8 : ℝ) = 5 / 8 := by norm_num
      simp only [hm, ha]
    rw [hst8_eq]; dsimp only
    have hnot : s((4 : Fin 9), 8) ∉ st₇.edges.toFinset.filter ((4 : Fin 9) ∈ ·) := by
      rw [hed7]; simp [alg4CexPrefix]
    have htoF : (st₇.edges ++ [s((4 : Fin 9), 8)]).toFinset =
        insert s(4, 8) st₇.edges.toFinset := by ext e; simp
    rw [incidentSum_eq_sum, htoF, Finset.filter_insert, ite_eq_left (by simp),
      Finset.sum_insert hnot, Function.update_self]
    have hcongr : ∑ e ∈ st₇.edges.toFinset.filter ((4 : Fin 9) ∈ ·),
        Function.update st₇.x s(4, 8) (3 / 8) e = incidentSum st₇.edges st₇.x 4 := by
      rw [incidentSum_eq_sum]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have hne : e ≠ s(4, 8) := fun h ↦ hnot (h ▸ he)
      exact Function.update_of_ne hne (3 / 8) st₇.x
    rw [hcongr, hinc7_4]; norm_num
  refine ⟨hF8, ⟨hvt7_4, by rw [hed7]; simp [alg4CexPrefix], hgr7_34, by linarith,
    by linarith, hβ7, hinc8_4, fun hfeas ↦ by linarith [hfeas.incident_le_one 4]⟩,
    forestMCMRun_inv hF8⟩

end ForestMCMMain

end Papers.arxiv_2410_21727

end
