module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frederik Brüning, Anne Driemel, Alperen
   Ergür, Heiko Röglin, "On the number of iterations of the DBA algorithm", arXiv:2401.05841,
   https://arxiv.org/abs/2401.05841. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_05841.VattaniDBAAssign

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Center Perturbation, Nearest-Center Gaps, and Steal-Cost Bounds (`arXiv:2401.05841`, Section 4)

This module proves the quantitative geometric estimates relating the DBA centers of
`vattaniDBAAssign cfg` to the exact `k`-means centroids `cfgCenter cfg` for Section 4 of
Frederik Brüning, Anne Driemel, Alperen Ergür, and Heiko Röglin, *On the number of iterations of
the DBA algorithm* (`main.tex:477-524`).

## Main results

* `meanCenter_bal_eq`: far-left balancing centers `c < b` remain stationary at `balPos g b c`.
* `norm_vattaniDBACenter_sub_cfgCenter_le`: every Vattani DBA center differs from the exact
  `k`-means centroid `cfgCenter cfg j` by at most `(vattaniAlpha / M) * vRad (centerGadgetIdx j)`
  (handling all four steal states `{S2, S3, S4, S5}` via the `IsValidConfig` no-overlap property).
* `perturbed_nearest_center_gap` (`main.tex:488`): linear nearest-center gap under `±(α/M)` shifts.
* `steal_excess_le_competitor_and_bound`: for every steal state `cfg' i ∈ {S2, S3, S4, S5}`,
  stealing the chosen boundary point costs no more excess than stealing the adjacent boundary
  competitor and costs at most `4 * vattaniAlpha ^ 2 * (vRad (i.val + 1)) ^ 2`.
-/

public section

namespace Papers.arxiv_2401_05841

open scoped BigOperators

/-! ### Part 1: Center Index Helper and Cluster-Shift Identities -/

/-- Gadget index associated with center `j : Fin (2 * g + 1)`: `0` for `G_0`, `i + 1` for
`c_e(G_{i+1}) = 2*i + 1` and `c_a(G_{i+1}) = 2*i + 2`. -/
@[expose]
def centerGadgetIdx {g : ℕ} (j : Fin (2 * g + 1)) : ℕ :=
  (j.val + 1) / 2

theorem centerGadgetIdx_eq {g : ℕ} (j : Fin (2 * g + 1)) :
    centerGadgetIdx j = (j.val + 1) / 2 := rfl

/-- Perturbation identity for adding a single point `p` to a cluster of size `W` and mean `c`:
`‖c - (W • c + p) / (W + 1)‖ = ‖c - p‖ / (W + 1)` (`main.tex:479-481`). -/
private theorem norm_centroid_add_one {d : ℕ} {W : ℝ} (hW : 0 < W)
    (c p : EuclideanSpace ℝ (Fin d)) :
    ‖c - (W + 1)⁻¹ • (W • c + p)‖ = (W + 1)⁻¹ * ‖c - p‖ := by
  have hW1 : 0 < W + 1 := by linarith
  have heq : c - (W + 1)⁻¹ • (W • c + p) = (W + 1)⁻¹ • (c - p) := by
    have h1 : c = (W + 1)⁻¹ • ((W + 1) • c) := by
      rw [smul_smul, inv_mul_cancel₀ hW1.ne', one_smul]
    conv_lhs => enter [1]; rw [h1]
    rw [← smul_sub, add_smul, one_smul]
    congr 1; abel
  rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hW1.le)]

/-- Perturbation identity for removing a single point `p` from a cluster of size `W > 1` and mean
`c`: `‖c - (W • c - p) / (W - 1)‖ = ‖c - p‖ / (W - 1)`. -/
private theorem norm_centroid_sub_one {d : ℕ} {W : ℝ} (hW : 1 < W)
    (c p : EuclideanSpace ℝ (Fin d)) :
    ‖c - (W - 1)⁻¹ • (W • c - p)‖ = (W - 1)⁻¹ * ‖c - p‖ := by
  have hW1 : 0 < W - 1 := by linarith
  have heq : c - (W - 1)⁻¹ • (W • c - p) = (W - 1)⁻¹ • (p - c) := by
    have h1 : c = (W - 1)⁻¹ • ((W - 1) • c) := by
      rw [smul_smul, inv_mul_cancel₀ hW1.ne', one_smul]
    conv_lhs => enter [1]; rw [h1]
    rw [← smul_sub, sub_smul, one_smul]
    congr 1; abel
  rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hW1.le), norm_sub_rev]

private theorem vattani_cluster_weight_ge {g : ℕ} (cfg : Fin g → GadgetState)
    (j : Fin (2 * g + 1)) :
    (if j.val = 0 then 5000 else if j.val % 2 = 1 then 27400 else 400) ≤
      ∑ p ∈ Finset.univ.filter (fun p : VattaniPt g ↦ cfgOwner cfg p = j), p.weight := by
  by_cases hj0 : j.val = 0
  · have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj0
    simp only [hj0, ↓reduceIte]
    have hmem : VattaniPt.ptF ∈ Finset.univ.filter (fun p : VattaniPt g ↦ cfgOwner cfg p = j) := by
      simp [hjeq]
    calc (5000 : ℕ) = (VattaniPt.ptF (g := g)).weight := rfl
      _ ≤ _ := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
  · by_cases hodd : j.val % 2 = 1
    · simp only [hj0, hodd, ↓reduceIte]
      let i : Fin g := ⟨(j.val - 1) / 2, by omega⟩
      have hmem : VattaniPt.gadget i .E ∈
          Finset.univ.filter (fun p : VattaniPt g ↦ cfgOwner cfg p = j) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, cfgOwner_gadget_val',
          localOwner_E, i]; omega
      calc (27400 : ℕ) = (VattaniPt.gadget i .E).weight := rfl
        _ ≤ _ := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
    · simp only [hj0, hodd, ↓reduceIte]
      let i : Fin g := ⟨(j.val - 2) / 2, by omega⟩
      have hmem : VattaniPt.gadget i .A ∈
          Finset.univ.filter (fun p : VattaniPt g ↦ cfgOwner cfg p = j) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, cfgOwner_gadget_val',
          localOwner_A, i]; omega
      calc (400 : ℕ) = (VattaniPt.gadget i .A).weight := rfl
        _ ≤ _ := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem

/-- Balancing centers `c < b` never move: `meanCenter X (vattaniDBAAssign cfg) c = balPos g b c`. -/
theorem meanCenter_bal_eq {g b M : ℕ} (hb : 1 ≤ b) (hM : 1 ≤ M) (cfg : Fin g → GadgetState)
    (r : Fin b) :
    meanCenter (vattaniDBAInstance g b M hb hM) (vattaniDBAAssign hb hM cfg)
      ⟨r.val, by rw [vattaniCenterCount_eq]; omega⟩ = balPos g b r := by
  let X := vattaniDBAInstance g b M hb hM
  let π := vattaniDBAAssign hb hM cfg
  let c : Fin (vattaniCenterCount g b) := ⟨r.val, by rw [vattaniCenterCount_eq]; omega⟩
  have hpos_eq : ∀ p ∈ clusterIndices π c, X p.1 p.2 = balPos g b r := by
    intro ⟨q, t⟩ hp
    rw [mem_clusterIndices_iff] at hp
    fin_cases q
    · change (t, c) ∈ (vattaniDBAAssign hb hM cfg 0).toList at hp
      rw [mem_vattaniDBAAssign_zero_iff] at hp
      have htag : seq1Tag hM t = .bal r :=
        seq1Tag_eq_bal_of_fullOwner hM cfg (congrArg Fin.val hp.symm)
      simp [X, htag]
    · change (t, c) ∈ (vattaniDBAAssign hb hM cfg 1).toList at hp
      rw [mem_vattaniDBAAssign_one_iff] at hp
      have htag : seq2Tag hb hM t = .bal r :=
        seq2Tag_eq_bal_of_seq2Owner hb hM cfg (congrArg Fin.val hp.symm)
      simp [X, htag]
  have hne : (clusterIndices π c).Nonempty :=
    Finset.card_pos.mp (lt_of_lt_of_le (by norm_num : 0 < 2) (le_card_clusterIndices π c))
  have hcard : ((clusterIndices π c).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne).ne'
  rw [meanCenter_eq_smul_sum, Finset.sum_congr rfl hpos_eq, Finset.sum_const,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hcard, one_smul]

/-- Exact sum of `X p.1 p.2` and cardinality of the un-stolen `k`-means fiber over
`j : Fin (2 * g + 1)`. -/
private theorem kmeans_fiber_card_and_sum {g b M : ℕ} (hb : 1 ≤ b) (hM : 1 ≤ M)
    (cfg : Fin g → GadgetState) (j : Fin (2 * g + 1)) :
    let S_full : Finset (Fin 2 × Fin (vattaniSeqLen g b M)) :=
      Finset.univ.filter fun p ↦
        (match p.1 with | 0 => fullOwner cfg (seq1Tag hM p.2)
                        | 1 => fullOwner cfg (seq2Tag hb hM p.2)) =
          ⟨b + j.val, by rw [vattaniCenterCount_eq]; omega⟩
    let S_vat : Finset (VattaniPt g) := Finset.univ.filter fun p ↦ cfgOwner cfg p = j
    S_full.card = (∑ p ∈ S_vat, p.weight) * M ∧
      ∑ p ∈ S_full, vattaniDBAInstance g b M hb hM p.1 p.2 =
        ((M : ℝ) • ∑ p ∈ S_vat, (p.weight : ℝ) • p.pos) := by
  intro S_full S_vat
  let c : Fin (vattaniCenterCount g b) := ⟨b + j.val, by rw [vattaniCenterCount_eq]; omega⟩
  let S1 := Finset.univ.filter fun t : Fin (vattaniSeqLen g b M) ↦ fullOwner cfg (seq1Tag hM t) = c
  let S2 := Finset.univ.filter fun t : Fin (vattaniSeqLen g b M) ↦
    fullOwner cfg (seq2Tag hb hM t) = c
  have hS_split : ∀ {α : Type} [AddCommMonoid α] (f : Fin 2 × Fin (vattaniSeqLen g b M) → α),
      ∑ p ∈ S_full, f p = (∑ t ∈ S1, f (0, t)) + (∑ t ∈ S2, f (1, t)) := by
    intro α _ f
    simp only [S_full, S1, S2, c, Finset.sum_filter, Fintype.sum_prod_type, Fin.sum_univ_two]
  have htag_iff : ∀ (tag : DBAPointTag g b),
      fullOwner cfg tag = c ↔ ∃ p ∈ S_vat, tag = .vat p := by
    intro tag
    cases tag with
    | bal r =>
      simp only [fullOwner_bal, c, Fin.ext_iff, reduceCtorEq]
      constructor
      · intro h; have := r.isLt; omega
      · rintro ⟨_, _, h⟩; cases h
    | vat p =>
      simp only [fullOwner_vat, c, Fin.ext_iff, DBAPointTag.vat.injEq, S_vat, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · intro h; exact ⟨p, by omega, rfl⟩
      · rintro ⟨p', hp', rfl⟩; omega
  have hS1_eq : S1 = S_vat.biUnion fun p ↦ Finset.univ.filter fun t ↦ seq1Tag hM t = .vat p := by
    ext t; simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      htag_iff]
  have hS2_eq :
      S2 = S_vat.biUnion fun p ↦ Finset.univ.filter fun t ↦ seq2Tag hb hM t = .vat p := by
    ext t; simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      htag_iff]
  have hdisj1 : Set.PairwiseDisjoint (↑S_vat : Set (VattaniPt g))
      (fun p ↦ Finset.univ.filter fun t : Fin (vattaniSeqLen g b M) ↦ seq1Tag hM t = .vat p) := by
    intro p₁ _ p₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]; intro t ht1 ht2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht1 ht2
    exact hne (by injection (ht1.symm.trans ht2))
  have hdisj2 : Set.PairwiseDisjoint (↑S_vat : Set (VattaniPt g))
      (fun p ↦ Finset.univ.filter fun t : Fin (vattaniSeqLen g b M) ↦
        seq2Tag hb hM t = .vat p) := by
    intro p₁ _ p₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]; intro t ht1 ht2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht1 ht2
    exact hne (by injection (ht1.symm.trans ht2))
  constructor
  · have hc := hS_split (fun _ ↦ (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hc
    rw [hc, hS1_eq, Finset.card_biUnion hdisj1, hS2_eq, Finset.card_biUnion hdisj2]
    rw [Finset.sum_congr rfl fun p _ ↦ card_seq1Tag_eq hM (.vat p),
      Finset.sum_congr rfl fun p _ ↦ card_seq2Tag_eq hb hM (.vat p),
      ← Finset.sum_add_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ ↦ seq1Count_add_seq2Count_vat g b M p
  · rw [hS_split]
    have hsum1 : ∑ t ∈ S1, vattaniDBAInstance g b M hb hM 0 t =
        ∑ p ∈ S_vat, (seq1Count g b M (.vat p) : ℝ) • p.pos := by
      rw [hS1_eq, Finset.sum_biUnion hdisj1]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hconst : ∀ t ∈ Finset.univ.filter (fun t : Fin (vattaniSeqLen g b M) ↦
          seq1Tag hM t = .vat p), vattaniDBAInstance g b M hb hM 0 t = p.pos := by
        intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        simp [ht]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_seq1Tag_eq hM (.vat p),
        ← Nat.cast_smul_eq_nsmul ℝ]
    have hsum2 : ∑ t ∈ S2, vattaniDBAInstance g b M hb hM 1 t =
        ∑ p ∈ S_vat, (seq2Count g b M (.vat p) : ℝ) • p.pos := by
      rw [hS2_eq, Finset.sum_biUnion hdisj2]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hconst : ∀ t ∈ Finset.univ.filter (fun t : Fin (vattaniSeqLen g b M) ↦
          seq2Tag hb hM t = .vat p), vattaniDBAInstance g b M hb hM 1 t = p.pos := by
        intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        simp [ht]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_seq2Tag_eq hb hM (.vat p),
        ← Nat.cast_smul_eq_nsmul ℝ]
    rw [hsum1, hsum2, ← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← add_smul, smul_smul]
    congr 1
    have hcnt : ((seq1Count g b M (.vat p) + seq2Count g b M (.vat p) : ℕ) : ℝ) =
        ((p.weight * M : ℕ) : ℝ) := congrArg Nat.cast (seq1Count_add_seq2Count_vat g b M p)
    push_cast at hcnt; linarith

/-- Distance from any stolen point `stealGadgetPt (cfg i)` (`P_i` or `Q_i`) to `ce(G_{i+1})`,
and to the center from which it was stolen (`lc` for `S2, S4, S5`; `ca` for `S3`), is at most
`2 * vRad (i.val + 1)`. -/
private theorem norm_stealPt_sub_centers {g : ℕ} {cfg : Fin g → GadgetState}
    (hcfg : IsValidConfig cfg) (i : Fin g) (_hst : isStealState (cfg i) = true) :
    let pt := stealGadgetPt (cfg i)
    ‖(VattaniPt.gadget i pt).pos - cfgCenter cfg ⟨2 * i.val + 1, by omega⟩‖ ≤
      2 * vRad (i.val + 1) ∧
    (isLeftStealState (cfg i) = true →
      ‖(VattaniPt.gadget i pt).pos - cfgCenter cfg ⟨2 * i.val, by omega⟩‖ ≤
        2 * vRad (i.val + 1)) ∧
    (cfg i = .S3 →
      ‖(VattaniPt.gadget i pt).pos - cfgCenter cfg ⟨2 * i.val + 2, by omega⟩‖ ≤
        2 * vRad (i.val + 1)) := by
  intro pt
  have hsq_le : ∀ (u : ℚ × ℚ), sqDistQ pt.locPosQ u ≤ 4 →
      ‖(VattaniPt.gadget i pt).pos -
        pt2Q ((vAnchorPQ i.val).1 + vRadQ (i.val + 1) * u.1,
              (vAnchorPQ i.val).2 + vRadQ (i.val + 1) * u.2)‖ ≤ 2 * vRad (i.val + 1) := by
    intro u hu
    have hsqQ : sqDistQ (VattaniPt.gadget i pt).posQ
        ((vAnchorPQ i.val).1 + vRadQ (i.val + 1) * u.1,
         (vAnchorPQ i.val).2 + vRadQ (i.val + 1) * u.2) ≤ 4 * (vRadQ (i.val + 1)) ^ 2 := by
      have heq : sqDistQ (VattaniPt.gadget i pt).posQ
          ((vAnchorPQ i.val).1 + vRadQ (i.val + 1) * u.1,
           (vAnchorPQ i.val).2 + vRadQ (i.val + 1) * u.2) =
          (vRadQ (i.val + 1)) ^ 2 * sqDistQ pt.locPosQ u := by
        rw [VattaniPt.posQ_gadget, sqDistQ_scale_shift]
      rw [heq]; nlinarith [sq_nonneg (vRadQ (i.val + 1))]
    have hsqR : ‖(VattaniPt.gadget i pt).pos -
        pt2Q ((vAnchorPQ i.val).1 + vRadQ (i.val + 1) * u.1,
              (vAnchorPQ i.val).2 + vRadQ (i.val + 1) * u.2)‖ ^ 2 ≤ (2 * vRad (i.val + 1)) ^ 2 := by
      rw [← sqEuclidDist_eq_norm_sq, VattaniPt.pos_eq_pt2Q, sqEuclidDist_pt2Q, vRad_eq_cast]
      have h' := (Rat.cast_le (K := ℝ)).mpr hsqQ
      push_cast at h'; linarith
    nlinarith [norm_nonneg ((VattaniPt.gadget i pt).pos -
      pt2Q ((vAnchorPQ i.val).1 + vRadQ (i.val + 1) * u.1,
            (vAnchorPQ i.val).2 + vRadQ (i.val + 1) * u.2)), vRad_pos (i.val + 1)]
  refine ⟨?_, ?_, ?_⟩
  · rw [cfgCenter_eq_pt2Q, cfgCenterQ_ce_eq]
    refine hsq_le _ ?_
    have hce := ceLocQ_caLocQ_bounds (cfg i)
    have hpt : pt = .P ∨ pt = .Q := stealGadgetPt_eq_P_or_Q (cfg i)
    rcases hpt with h | h <;> rw [h] <;>
      simp only [GadgetPt.locPosQ_P, GadgetPt.locPosQ_Q, vqOffQ_val, sqDistQ_eq] <;> nlinarith
  · intro hleft
    rw [cfgCenter_eq_pt2Q, cfgCenterQ_prev_eq]
    refine hsq_le _ ?_
    have hci : cfg i = .S2 ∨ cfg i = .S4 ∨ cfg i = .S5 := (isLeftStealState_eq_true_iff _).mp hleft
    rcases hci with h2 | h4 | h5
    · have hsp8 : prevGadgetState cfg i = .S8 := by
        by_cases hi0 : i.val = 0
        · rw [prevGadgetState_zero cfg i hi0, h2]; simp
        · rw [prevGadgetState_ne_zero cfg i hi0]
          have hlt : i.val - 1 + 1 < g := by omega
          have hpair := hcfg.adj ⟨i.val - 1, by omega⟩ hlt
          have heq : (⟨i.val - 1 + 1, hlt⟩ : Fin g) = i := Fin.ext (by dsimp; omega)
          rw [heq, h2] at hpair
          exact hpair.2.mpr (Or.inl rfl)
      have hptQ : pt = .Q := by simp [pt, h2]
      rw [hsp8, hptQ]
      exact leftCaLocQ_S8_Q_le_four
    · have hsp7 : prevGadgetState cfg i = .S7 := by
        by_cases hi0 : i.val = 0
        · rw [prevGadgetState_zero cfg i hi0, h4]; simp
        · rw [prevGadgetState_ne_zero cfg i hi0]
          have hlt : i.val - 1 + 1 < g := by omega
          have hpair := hcfg.adj ⟨i.val - 1, by omega⟩ hlt
          have heq : (⟨i.val - 1 + 1, hlt⟩ : Fin g) = i := Fin.ext (by dsimp; omega)
          rw [heq, h4] at hpair
          exact hpair.1.mpr (Or.inr rfl)
      have hptP : pt = .P := by simp [pt, h4]
      rw [hsp7, hptP]
      have hloc := local_winner_le_maxWinSq (sp := .S7) (si := .S4) (by decide) .P
      have hnext : localOwner (localNextState .S7 .S4) .P = 0 := by decide
      rw [hnext] at hloc
      exact hloc.trans (by rw [maxWinSqQ_P]; norm_num)
    · have hsp8 : prevGadgetState cfg i = .S8 := by
        by_cases hi0 : i.val = 0
        · rw [prevGadgetState_zero cfg i hi0, h5]; simp
        · rw [prevGadgetState_ne_zero cfg i hi0]
          have hlt : i.val - 1 + 1 < g := by omega
          have hpair := hcfg.adj ⟨i.val - 1, by omega⟩ hlt
          have heq : (⟨i.val - 1 + 1, hlt⟩ : Fin g) = i := Fin.ext (by dsimp; omega)
          rw [heq, h5] at hpair
          exact hpair.2.mpr (Or.inr rfl)
      have hptQ : pt = .Q := by simp [pt, h5]
      rw [hsp8, hptQ]
      exact leftCaLocQ_S8_Q_le_four
  · intro h3
    rw [cfgCenter_eq_pt2Q, cfgCenterQ_ca_eq]
    refine hsq_le _ ?_
    have hptP : pt = .P := by simp [pt, h3]
    rw [h3, hptP]
    have hloc := local_winner_le_maxWinSq (sp := .S0) (si := .S3) (by decide) .P
    have hnext : localOwner (localNextState .S0 .S3) .P = 2 := by decide
    rw [hnext] at hloc
    exact hloc.trans (by rw [maxWinSqQ_P]; norm_num)

/-- Exact `±1`-point center perturbation bound (`main.tex:477-483`): for every valid configuration
`cfg` and every Vattani center `j : Fin (2 * g + 1)`, the DBA center
`meanCenter X (vattaniDBAAssign cfg) (b + j)` differs from the `k`-means center `cfgCenter cfg j`
by at most `(vattaniAlpha / M) * vRad (centerGadgetIdx j)`. -/
theorem norm_vattaniDBACenter_sub_cfgCenter_le {g b M : ℕ} (hb : 1 ≤ b) (hM : 2 ≤ M)
    {cfg : Fin g → GadgetState} (hcfg : IsValidConfig cfg) (j : Fin (2 * g + 1)) :
    ‖meanCenter (vattaniDBAInstance g b M hb (by omega))
        (vattaniDBAAssign hb (by omega) cfg)
        ⟨b + j.val, by rw [vattaniCenterCount_eq]; omega⟩ - cfgCenter cfg j‖ ≤
      (vattaniAlpha / (M : ℝ)) * vRad (centerGadgetIdx j) := by
  have hM1 : 1 ≤ M := by omega
  let X := vattaniDBAInstance g b M hb hM1
  let π := vattaniDBAAssign hb hM1 cfg
  let c : Fin (vattaniCenterCount g b) := ⟨b + j.val, by rw [vattaniCenterCount_eq]; omega⟩
  let S_full : Finset (Fin 2 × Fin (vattaniSeqLen g b M)) :=
    Finset.univ.filter fun p ↦
      (match p.1 with | 0 => fullOwner cfg (seq1Tag hM1 p.2)
                      | 1 => fullOwner cfg (seq2Tag hb hM1 p.2)) = c
  let S_vat : Finset (VattaniPt g) := Finset.univ.filter fun p ↦ cfgOwner cfg p = j
  obtain ⟨hcard_full, hsum_full⟩ := kmeans_fiber_card_and_sum hb hM1 cfg j
  have hW_ge := vattani_cluster_weight_ge cfg j
  set W0 : ℕ := ∑ p ∈ S_vat, p.weight
  have hW0_ge400 : 400 ≤ W0 := by
    by_cases h0 : j.val = 0
    · simp only [h0, ↓reduceIte] at hW_ge; omega
    · by_cases h1 : j.val % 2 = 1
      · simp only [h0, h1, ↓reduceIte] at hW_ge; omega
      · simp only [h0, h1, ↓reduceIte] at hW_ge; omega
  have hW0_pos : 0 < W0 := by omega
  have hW_pos : (0 : ℝ) < (W0 * M : ℕ) := Nat.cast_pos.mpr (Nat.mul_pos hW0_pos hM1)
  have hcfg_eq : ((W0 * M : ℕ) : ℝ) • cfgCenter cfg j = ∑ p ∈ S_full, X p.1 p.2 := by
    rw [hsum_full, ← vattaniWeightedCentroid_eq_cfgCenter hcfg j, vattaniWeightedCentroid_eq]
    have hW0R : (∑ p ∈ S_vat, (p.weight : ℝ)) = (W0 : ℝ) := by dsimp only [W0]; push_cast; rfl
    change ((W0 * M : ℕ) : ℝ) • ((∑ p ∈ S_vat, (p.weight : ℝ))⁻¹ •
        ∑ p ∈ S_vat, (p.weight : ℝ) • p.pos) = _
    rw [hW0R]
    have hW0ne : (W0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hW0_pos.ne'
    push_cast
    rw [smul_smul, mul_comm (W0 : ℝ) (M : ℝ), mul_assoc, mul_inv_cancel₀ hW0ne, mul_one]
  have hmem_pi : ∀ p : Fin 2 × Fin (vattaniSeqLen g b M),
      p ∈ clusterIndices π c ↔
        (match p.1 with | 0 => fullOwner cfg (seq1Tag hM1 p.2)
                        | 1 => seq2Owner hb hM1 cfg p.2) = c := by
    intro ⟨q, t⟩
    rw [mem_clusterIndices_iff]
    fin_cases q
    · simpa [π, eq_comm] using mem_vattaniDBAAssign_zero_iff hb hM1 cfg (t := t) (c := c)
    · simpa [π, eq_comm] using mem_vattaniDBAAssign_one_iff hb hM1 cfg (t := t) (c := c)
  -- Helper: if `clusterIndices π c = S_full`, the shift is `0`.
  have hzero_of_eq : clusterIndices π c = S_full →
      ‖meanCenter X π c - cfgCenter cfg j‖ ≤
        (vattaniAlpha / (M : ℝ)) * vRad (centerGadgetIdx j) := by
    intro hclus_eq
    have hmc : meanCenter X π c = cfgCenter cfg j := by
      rw [meanCenter_eq_smul_sum, hclus_eq, hcard_full, ← hcfg_eq, smul_smul,
        inv_mul_cancel₀ hW_pos.ne', one_smul]
    rw [hmc, sub_self, norm_zero]
    exact mul_nonneg (div_nonneg vattaniAlpha_pos.le (Nat.cast_nonneg _))
      (vRad_pos _).le
  -- Helper: for any stolen slot `t` from gadget `i'`, compute `seq2Owner` and `fullOwner` values.
  have hsteal_vals : ∀ (i' : Fin g) (hst' : isStealState (cfg i') = true),
      let t' : Fin (vattaniSeqLen g b M) :=
        ⟨stealSlot g b M i' (cfg i'), stealSlot_lt hM1 i' (cfg i')⟩
      (seq2Owner hb hM1 cfg t').val = b + (2 * i'.val + 1) ∧
      (fullOwner cfg (seq2Tag hb hM1 t')).val =
        b + 2 * i'.val + if isLeftStealState (cfg i') = true then 0 else 2 := by
    intro i' hst' t'
    constructor
    · exact congrArg Fin.val (seq2Owner_stealSlot_eq hb hM1 cfg i' hst')
    · rw [show seq2Tag hb hM1 t' = .vat (.gadget i' (stealGadgetPt (cfg i'))) from
        seq2Tag_stealSlot hb hM1 i' hst']
      simp only [fullOwner_vat, cfgOwner_gadget_val', localOwner_stealGadgetPt (cfg i') hst']
      omega
  have hsub_one_bound : ∀ (t0 : Fin (vattaniSeqLen g b M)) (hin : ((1 : Fin 2), t0) ∈ S_full)
      (hclus : clusterIndices π c = S_full.erase ((1 : Fin 2), t0))
      (hdist : ‖X 1 t0 - cfgCenter cfg j‖ ≤ 100 * vRad (centerGadgetIdx j)),
      ‖meanCenter X π c - cfgCenter cfg j‖ ≤
        (vattaniAlpha / (M : ℝ)) * vRad (centerGadgetIdx j) := by
    intro t0 hin hclus hdist
    have hW_gt1 : (1 : ℝ) < ((W0 * M : ℕ) : ℝ) := by
      have : 1 < W0 * M := by nlinarith
      exact_mod_cast this
    have hcard_er : (clusterIndices π c).card = W0 * M - 1 := by
      rw [hclus, Finset.card_erase_of_mem hin, hcard_full]
    have hsum_er : ∑ p ∈ clusterIndices π c, X p.1 p.2 =
        ((W0 * M : ℕ) : ℝ) • cfgCenter cfg j - X 1 t0 := by
      rw [hclus, Finset.sum_erase_eq_sub hin, hcfg_eq]
    have hcast_sub : ((W0 * M - 1 : ℕ) : ℝ) = ((W0 * M : ℕ) : ℝ) - 1 := by
      have : 1 ≤ W0 * M := by nlinarith
      rw [Nat.cast_sub this, Nat.cast_one]
    have hmc : meanCenter X π c = (((W0 * M : ℕ) : ℝ) - 1)⁻¹ •
        (((W0 * M : ℕ) : ℝ) • cfgCenter cfg j - X 1 t0) := by
      rw [meanCenter_eq_smul_sum, hcard_er, hsum_er, hcast_sub]
    rw [hmc, norm_sub_rev, norm_centroid_sub_one hW_gt1, norm_sub_rev]
    have hW_big : (200 * M : ℝ) ≤ ((W0 * M : ℕ) : ℝ) - 1 := by
      have : 200 * M + 1 ≤ W0 * M := by nlinarith
      have hcast : ((200 * M + 1 : ℕ) : ℝ) ≤ ((W0 * M : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at hcast ⊢; linarith
    have hinv_le : (((W0 * M : ℕ) : ℝ) - 1)⁻¹ ≤ (200 * (M : ℝ))⁻¹ :=
      inv_anti₀ (by positivity) hW_big
    calc (((W0 * M : ℕ) : ℝ) - 1)⁻¹ * ‖X 1 t0 - cfgCenter cfg j‖
        ≤ (200 * (M : ℝ))⁻¹ * (100 * vRad (centerGadgetIdx j)) :=
          mul_le_mul hinv_le hdist (norm_nonneg _) (inv_nonneg.mpr (by positivity))
      _ ≤ (vattaniAlpha / (M : ℝ)) * vRad (centerGadgetIdx j) := by
          rw [div_eq_mul_inv, vattaniAlpha_eq, mul_inv]
          have hMnn : (0 : ℝ) ≤ (M : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
          nlinarith [vRad_pos (centerGadgetIdx j)]
  by_cases hodd : j.val % 2 = 1
  · -- Odd center `j = 2 * i + 1`: gains `stealSlot i (cfg i)` iff `isStealState (cfg i) = true`.
    let i : Fin g := ⟨(j.val - 1) / 2, by omega⟩
    have hj_eq : j.val = 2 * i.val + 1 := by simp [i]; omega
    have hidx : centerGadgetIdx j = i.val + 1 := by unfold centerGadgetIdx; omega
    by_cases hst : isStealState (cfg i) = true
    · let tS : Fin (vattaniSeqLen g b M) :=
        ⟨stealSlot g b M i (cfg i), stealSlot_lt hM1 i (cfg i)⟩
      have hnot_in : ((1 : Fin 2), tS) ∉ S_full := by
        simp only [S_full, Finset.mem_filter, Finset.mem_univ, true_and]
        intro h
        have hv := congrArg Fin.val h
        rw [(hsteal_vals i hst).2] at hv
        dsimp [c] at hv; split_ifs at hv <;> omega
      have hclus_eq : clusterIndices π c = insert ((1 : Fin 2), tS) S_full := by
        ext ⟨q, t⟩
        rw [hmem_pi, Finset.mem_insert]
        fin_cases q
        · simp [S_full]
        · simp only [S_full, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq,
            Fin.mk_one, true_and]
          by_cases hne : seq2Owner hb hM1 cfg t = fullOwner cfg (seq2Tag hb hM1 t)
          · rw [hne]
            constructor
            · intro h; right; exact h
            · rintro (rfl | h)
              · exfalso
                exact (seq2Owner_eq_fullOwner_iff hb hM1 cfg tS).mpr ⟨i, rfl, hst⟩ hne
              · exact h
          · obtain ⟨i', hi', hst'⟩ := (seq2Owner_eq_fullOwner_iff hb hM1 cfg t).mp hne
            have ht_eq : t = ⟨stealSlot g b M i' (cfg i'), stealSlot_lt hM1 i' (cfg i')⟩ :=
              Fin.ext hi'
            have hv := hsteal_vals i' hst'
            rw [← ht_eq] at hv
            have hnot_full : fullOwner cfg (seq2Tag hb hM1 t) ≠ c := by
              intro h; have := congrArg Fin.val h; rw [hv.2] at this
              dsimp [c] at this; split_ifs at this <;> omega
            simp only [hnot_full, or_false]
            constructor
            · intro h
              have := congrArg Fin.val h; rw [hv.1] at this; dsimp [c] at this
              have hii : i' = i := Fin.ext (by omega)
              exact Fin.ext (by rw [hi', hii])
            · rintro rfl
              have hii : i' = i := stealSlot_injective hM1 cfg hi'.symm
              exact Fin.ext (by rw [hv.1, hii]; dsimp [c]; omega)
      have hpos_tS : X 1 tS = (VattaniPt.gadget i (stealGadgetPt (cfg i))).pos := by
        simp [X, tS, seq2Tag_stealSlot hb hM1 i hst]
      have hmc : meanCenter X π c = (((W0 * M : ℕ) : ℝ) + 1)⁻¹ •
          (((W0 * M : ℕ) : ℝ) • cfgCenter cfg j +
            (VattaniPt.gadget i (stealGadgetPt (cfg i))).pos) := by
        rw [meanCenter_eq_smul_sum, hclus_eq, Finset.card_insert_of_notMem hnot_in,
          Finset.sum_insert hnot_in, hcard_full, ← hcfg_eq, hpos_tS,
          add_comm ((VattaniPt.gadget i (stealGadgetPt (cfg i))).pos), Nat.cast_add, Nat.cast_one]
      rw [hmc, norm_sub_rev, norm_centroid_add_one hW_pos]
      have hdist := (norm_stealPt_sub_centers hcfg i hst).1
      have hjeq : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * g + 1)) = j := Fin.ext hj_eq.symm
      rw [hjeq, norm_sub_rev] at hdist
      rw [hidx]
      have hW_big : (M : ℝ) ≤ ((W0 * M : ℕ) : ℝ) + 1 := by
        push_cast; have : (1 : ℝ) ≤ (W0 : ℝ) := by exact_mod_cast hW0_pos
        nlinarith [Nat.cast_nonneg (α := ℝ) M]
      have hinv_le : (((W0 * M : ℕ) : ℝ) + 1)⁻¹ ≤ (M : ℝ)⁻¹ :=
        inv_anti₀ (by positivity) hW_big
      calc (((W0 * M : ℕ) : ℝ) + 1)⁻¹ *
            ‖cfgCenter cfg j - (VattaniPt.gadget i (stealGadgetPt (cfg i))).pos‖
          ≤ (M : ℝ)⁻¹ * (2 * vRad (i.val + 1)) :=
            mul_le_mul hinv_le hdist (norm_nonneg _) (inv_nonneg.mpr (by positivity))
        _ ≤ (vattaniAlpha / (M : ℝ)) * vRad (i.val + 1) := by
            rw [div_eq_mul_inv, vattaniAlpha_eq]
            nlinarith [vRad_pos (i.val + 1), inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) M)]
    · apply hzero_of_eq
      ext ⟨q, t⟩
      rw [hmem_pi]
      fin_cases q
      · simp [S_full]
      · simp only [S_full, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hne : seq2Owner hb hM1 cfg t = fullOwner cfg (seq2Tag hb hM1 t)
        · rw [hne]
        · obtain ⟨i', hi', hst'⟩ := (seq2Owner_eq_fullOwner_iff hb hM1 cfg t).mp hne
          have hii : i' ≠ i := fun h ↦ hst (h ▸ hst')
          have ht_eq : t = ⟨stealSlot g b M i' (cfg i'), stealSlot_lt hM1 i' (cfg i')⟩ :=
            Fin.ext hi'
          have hv := hsteal_vals i' hst'
          rw [← ht_eq] at hv
          have hnot_full : fullOwner cfg (seq2Tag hb hM1 t) ≠ c := by
            intro h; have := congrArg Fin.val h; rw [hv.2] at this
            dsimp [c] at this; split_ifs at this <;> omega
          have hnot_own : seq2Owner hb hM1 cfg t ≠ c := by
            intro h; have := congrArg Fin.val h; rw [hv.1] at this
            dsimp [c] at this; exact hii (Fin.ext (by omega))
          simp [hnot_full, hnot_own]
  · -- Even center `j = 2 * m` (`0 ≤ m ≤ g`): loses at most 1 stolen copy (never 2 by `hcfg.adj`!).
    have heven : j.val % 2 = 0 := by omega
    set m : ℕ := j.val / 2
    have hj_eq : j.val = 2 * m := by omega
    have hidx : centerGadgetIdx j = m := by unfold centerGadgetIdx; omega
    -- Check the two mutually exclusive single-loss cases:
    by_cases hR : ∃ hm : m < g, isLeftStealState (cfg ⟨m, hm⟩) = true
    · obtain ⟨hm, hleft⟩ := hR
      let i : Fin g := ⟨m, hm⟩
      have hst : isStealState (cfg i) = true := (isStealState_eq_or _).mpr (Or.inl hleft)
      let tS : Fin (vattaniSeqLen g b M) :=
        ⟨stealSlot g b M i (cfg i), stealSlot_lt hM1 i (cfg i)⟩
      have hin_full : ((1 : Fin 2), tS) ∈ S_full := by
        simp only [S_full, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Fin.ext (by rw [(hsteal_vals i hst).2]; simp [hleft, c, hj_eq, i])
      have hclus_eq : clusterIndices π c = S_full.erase ((1 : Fin 2), tS) := by
        ext ⟨q, t⟩
        rw [hmem_pi, Finset.mem_erase]
        fin_cases q
        · simp [S_full]
        · simp only [S_full, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Prod.mk.injEq,
            Fin.mk_one, true_and]
          by_cases hne : seq2Owner hb hM1 cfg t = fullOwner cfg (seq2Tag hb hM1 t)
          · rw [hne]
            constructor
            · intro h
              refine ⟨?_, h⟩
              rintro rfl
              exact (seq2Owner_eq_fullOwner_iff hb hM1 cfg tS).mpr ⟨i, rfl, hst⟩ hne
            · exact And.right
          · obtain ⟨i', hi', hst'⟩ := (seq2Owner_eq_fullOwner_iff hb hM1 cfg t).mp hne
            have ht_eq : t = ⟨stealSlot g b M i' (cfg i'), stealSlot_lt hM1 i' (cfg i')⟩ :=
              Fin.ext hi'
            have hv := hsteal_vals i' hst'
            rw [← ht_eq] at hv
            have hnot_own : seq2Owner hb hM1 cfg t ≠ c := by
              intro h; have := congrArg Fin.val h; rw [hv.1] at this; dsimp [c] at this; omega
            simp only [hnot_own, false_iff, not_and]
            intro hne_t hfull
            have hfv := congrArg Fin.val hfull; rw [hv.2] at hfv; dsimp [c] at hfv
            split_ifs at hfv with hleft'
            · have hii : i' = i := Fin.ext (by dsimp [i]; omega)
              exact hne_t (Fin.ext (by rw [hi', hii]))
            · -- Impossible: `i'.val + 1 = m`, `cfg i' = S3`, contradicting `hcfg.adj` with `hleft`!
              have hs3 : cfg i' = .S3 := by
                rcases (isStealState_eq_or (cfg i')).mp hst' with h | h
                · exact absurd h hleft'
                · exact h
              have hsucc : i'.val + 1 < g := by omega
              have hpair := hcfg.adj i' hsucc
              have hi_eq : (⟨i'.val + 1, hsucc⟩ : Fin g) = i := Fin.ext (by dsimp [i]; omega)
              rw [hi_eq, hs3] at hpair
              have hci : cfg i = .S2 ∨ cfg i = .S4 ∨ cfg i = .S5 :=
                (isLeftStealState_eq_true_iff _).mp hleft
              rcases hci with h2 | h4 | h5
              · have := hpair.2.mpr (Or.inl h2); simp at this
              · have := hpair.1.mpr (Or.inr h4); simp at this
              · have := hpair.2.mpr (Or.inr h5); simp at this
      refine hsub_one_bound tS hin_full hclus_eq ?_
      have hdist := (norm_stealPt_sub_centers hcfg i hst).2.1 hleft
      have hjeq : (⟨2 * i.val, by omega⟩ : Fin (2 * g + 1)) = j := Fin.ext (by dsimp [i]; omega)
      rw [hjeq] at hdist
      have hpos_eq : X 1 tS = (VattaniPt.gadget i (stealGadgetPt (cfg i))).pos := by
        simp [X, tS, seq2Tag_stealSlot hb hM1 i hst]
      rw [hpos_eq, hidx]
      have hrad : vRad (i.val + 1) ≤ (493 / 10 : ℝ) * vRad m := by
        change vRad (m + 1) ≤ _
        rw [vRad_succ]
        have hrho : (vRhoQ : ℝ) ≤ (493 / 10 : ℚ) := Rat.cast_le.mpr vRhoQ_bounds.2
        push_cast at hrho
        nlinarith [vRad_pos m]
      nlinarith [vRad_pos m]
    · by_cases hL : ∃ hm : 0 < m, cfg ⟨m - 1, by omega⟩ = .S3
      · obtain ⟨hm, hs3⟩ := hL
        let i : Fin g := ⟨m - 1, by omega⟩
        have hst : isStealState (cfg i) = true := by rw [hs3]; decide
        have hnotleft : ¬(isLeftStealState (cfg i) = true) := by rw [hs3]; decide
        let tS : Fin (vattaniSeqLen g b M) :=
          ⟨stealSlot g b M i (cfg i), stealSlot_lt hM1 i (cfg i)⟩
        have hin_full : ((1 : Fin 2), tS) ∈ S_full := by
          simp only [S_full, Finset.mem_filter, Finset.mem_univ, true_and]
          exact Fin.ext (by rw [(hsteal_vals i hst).2]; simp [hnotleft, c, hj_eq, i]; omega)
        have hclus_eq : clusterIndices π c = S_full.erase ((1 : Fin 2), tS) := by
          ext ⟨q, t⟩
          rw [hmem_pi, Finset.mem_erase]
          fin_cases q
          · simp [S_full]
          · simp only [S_full, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Prod.mk.injEq,
              Fin.mk_one, true_and]
            by_cases hne : seq2Owner hb hM1 cfg t = fullOwner cfg (seq2Tag hb hM1 t)
            · rw [hne]
              constructor
              · intro h
                refine ⟨?_, h⟩
                rintro rfl
                exact (seq2Owner_eq_fullOwner_iff hb hM1 cfg tS).mpr ⟨i, rfl, hst⟩ hne
              · exact And.right
            · obtain ⟨i', hi', hst'⟩ := (seq2Owner_eq_fullOwner_iff hb hM1 cfg t).mp hne
              have ht_eq : t = ⟨stealSlot g b M i' (cfg i'), stealSlot_lt hM1 i' (cfg i')⟩ :=
                Fin.ext hi'
              have hv := hsteal_vals i' hst'
              rw [← ht_eq] at hv
              have hnot_own : seq2Owner hb hM1 cfg t ≠ c := by
                intro h; have := congrArg Fin.val h; rw [hv.1] at this; dsimp [c] at this; omega
              simp only [hnot_own, false_iff, not_and]
              intro hne_t hfull
              have hfv := congrArg Fin.val hfull; rw [hv.2] at hfv; dsimp [c] at hfv
              rw [hj_eq] at hfv
              split_ifs at hfv with hleft'
              · apply hR
                have hmg : m < g := by have := i'.isLt; omega
                have hmeq : (⟨m, hmg⟩ : Fin g) = i' := Fin.ext (by dsimp only; omega)
                exact ⟨hmg, hmeq ▸ hleft'⟩
              · have hii : i' = i := Fin.ext (by dsimp [i]; omega)
                exact hne_t (Fin.ext (by rw [hi', hii]))
        refine hsub_one_bound tS hin_full hclus_eq ?_
        have hdist := (norm_stealPt_sub_centers hcfg i hst).2.2 hs3
        have hjeq : (⟨2 * i.val + 2, by omega⟩ : Fin (2 * g + 1)) = j :=
          Fin.ext (by dsimp [i]; omega)
        rw [hjeq] at hdist
        have hpos_eq : X 1 tS = (VattaniPt.gadget i (stealGadgetPt (cfg i))).pos := by
          simp [X, tS, seq2Tag_stealSlot hb hM1 i hst]
        rw [hpos_eq, hidx]
        have hi_eq : i.val + 1 = m := by dsimp [i]; omega
        rw [hi_eq] at hdist
        nlinarith [vRad_pos m]
      · -- Neither right left-steal nor left `S3`-steal: cluster equals `S_full`, shift is `0`.
        apply hzero_of_eq
        ext ⟨q, t⟩
        rw [hmem_pi]
        fin_cases q
        · simp [S_full]
        · simp only [S_full, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hne : seq2Owner hb hM1 cfg t = fullOwner cfg (seq2Tag hb hM1 t)
          · rw [hne]
          · obtain ⟨i', hi', hst'⟩ := (seq2Owner_eq_fullOwner_iff hb hM1 cfg t).mp hne
            have ht_eq : t = ⟨stealSlot g b M i' (cfg i'), stealSlot_lt hM1 i' (cfg i')⟩ :=
              Fin.ext hi'
            have hv := hsteal_vals i' hst'
            rw [← ht_eq] at hv
            have hnot_own : seq2Owner hb hM1 cfg t ≠ c := by
              intro h; have := congrArg Fin.val h; rw [hv.1] at this; dsimp [c] at this; omega
            have hnot_full : fullOwner cfg (seq2Tag hb hM1 t) ≠ c := by
              intro h; have hfv := congrArg Fin.val h; rw [hv.2] at hfv; dsimp [c] at hfv
              rw [hj_eq] at hfv
              split_ifs at hfv with hleft'
              · apply hR
                have hmg : m < g := by have := i'.isLt; omega
                have hmeq : (⟨m, hmg⟩ : Fin g) = i' := Fin.ext (by dsimp only; omega)
                exact ⟨hmg, hmeq ▸ hleft'⟩
              · apply hL
                have hm0 : 0 < m := by omega
                have hs3' : cfg i' = .S3 := by
                  rcases (isStealState_eq_or (cfg i')).mp hst' with h' | h'
                  · exact absurd h' hleft'
                  · exact h'
                have hmeq : (⟨m - 1, by have := i'.isLt; omega⟩ : Fin g) = i' :=
                  Fin.ext (by dsimp only; omega)
                exact ⟨hm0, hmeq ▸ hs3'⟩
            simp [hnot_full, hnot_own]

/-! ### Part 2: Perturbed Nearest-Center Gap (`main.tex:488`) -/

theorem vattaniPt_x_bounds {g : ℕ} (p : VattaniPt g) :
    0 ≤ p.pos 0 ∧ p.pos 0 ≤ 3 * vRad p.gadgetIdx := by
  cases p with
  | ptF =>
    simp
  | gadget i pt =>
    have hP := vAnchorPQ_bounds i.val
    have hr := vRadQ_pos (i.val + 1)
    have hloc := GadgetPt.locPosQ_fst_bounds pt
    have hQ : (0 : ℚ) ≤ (VattaniPt.gadget i pt).posQ.1 ∧
        (VattaniPt.gadget i pt).posQ.1 ≤ 3 * vRadQ (i.val + 1) := by
      simp only [VattaniPt.posQ_gadget]
      constructor <;> nlinarith
    simp only [VattaniPt.pos_zero, VattaniPt.gadgetIdx_gadget, vRad_eq_cast]
    exact ⟨by exact_mod_cast hQ.1, by exact_mod_cast hQ.2⟩

theorem cfgCenter_x_bounds {g : ℕ} (cfg : Fin g → GadgetState) (j : Fin (2 * g + 1)) :
    (if j.val = 0 then (0 : ℝ) else vRad (centerGadgetIdx j)) ≤ cfgCenter cfg j 0 := by
  by_cases hj0 : j.val = 0
  · simp only [hj0, ↓reduceIte]
    have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj0
    rw [hjeq, cfgCenter_zero_coord]
    by_cases hg : 0 < g
    · have h0 := cfgCenterQ_prev_eq cfg ⟨0, hg⟩
      simp only [Nat.mul_zero] at h0
      rw [h0]
      have hw := (leftCaLocQ_zero_weighted_sum (cfg ⟨0, hg⟩)).2.2.1
      have : (0 : ℚ) ≤
          ((vAnchorPQ 0).1 + vRadQ 1 * (leftCaLocQ (prevGadgetState cfg ⟨0, hg⟩)).1) := by
        simpa [prevGadgetState_zero cfg ⟨0, hg⟩ rfl] using hw
      exact_mod_cast this
    · rw [cfgCenterQ_zero_of_not_pos cfg hg _ rfl]; simp
  · simp only [hj0, ↓reduceIte]
    rw [cfgCenter_zero_coord, vRad_eq_cast]
    by_cases hodd : j.val % 2 = 1
    · let k : Fin g := ⟨(j.val - 1) / 2, by omega⟩
      have hjk : j = ⟨2 * k.val + 1, by omega⟩ := Fin.ext (by simp [k]; omega)
      have hidx : centerGadgetIdx j = k.val + 1 := by unfold centerGadgetIdx; simp [k]; omega
      rw [hidx, hjk, cfgCenterQ_ce_eq]
      have hP := vAnchorPQ_bounds k.val
      have hloc := ceLocQ_caLocQ_bounds (cfg k)
      have hr := vRadQ_pos (k.val + 1)
      have hQ : vRadQ (k.val + 1) ≤ (vAnchorPQ k.val).1 + vRadQ (k.val + 1) * (ceLocQ (cfg k)).1 :=
        by nlinarith
      exact_mod_cast hQ
    · let k : Fin g := ⟨(j.val - 2) / 2, by omega⟩
      have hjk : j = ⟨2 * k.val + 2, by omega⟩ := Fin.ext (by simp [k]; omega)
      have hidx : centerGadgetIdx j = k.val + 1 := by unfold centerGadgetIdx; simp [k]; omega
      rw [hidx, hjk, cfgCenterQ_ca_eq]
      have hP := vAnchorPQ_bounds k.val
      have hloc := ceLocQ_caLocQ_bounds (cfg k)
      have hr := vRadQ_pos (k.val + 1)
      have hQ : vRadQ (k.val + 1) ≤ (vAnchorPQ k.val).1 + vRadQ (k.val + 1) * (caLocQ (cfg k)).1 :=
        by nlinarith
      exact_mod_cast hQ

private theorem centerGadgetIdx_winner_le {g : ℕ} (cfg : Fin g → GadgetState) (p : VattaniPt g) :
    centerGadgetIdx (cfgOwner cfg p) ≤ p.gadgetIdx := by
  cases p with
  | ptF => simp [centerGadgetIdx]
  | gadget i pt =>
    simp only [centerGadgetIdx, cfgOwner_gadget_val', VattaniPt.gadgetIdx_gadget]
    have := (localOwner (cfg i) pt).isLt
    omega

/-- Bound `‖p.pos - cfgCenter cfg (cfgOwner (vattaniStep cfg) p)‖ ≤ 2 * vRad p.gadgetIdx`. -/
theorem norm_vattaniPt_sub_winner_le_two {g : ℕ} {cfg : Fin g → GadgetState}
    (hcfg : IsValidConfig cfg) (p : VattaniPt g) :
    ‖p.pos - cfgCenter cfg (cfgOwner (vattaniStep cfg) p)‖ ≤ 2 * vRad p.gadgetIdx := by
  cases p with
  | ptF =>
    have hw0 : cfgOwner (vattaniStep cfg) .ptF = ⟨0, by omega⟩ := rfl
    rw [hw0]
    have hsqQ : sqDistQ (VattaniPt.ptF (g := g)).posQ (cfgCenterQ cfg ⟨0, by omega⟩) ≤
        4 * (vRadQ 0) ^ 2 := by
      by_cases hg : 0 < g
      · have h0' := cfgCenterQ_prev_eq cfg ⟨0, hg⟩
        simp only [Nat.mul_zero] at h0'
        rw [h0']
        have hw' := (leftCaLocQ_zero_weighted_sum (cfg ⟨0, hg⟩)).2.2
        have hr1 : vRadQ 1 = vRhoQ := vRadQ_one
        have hrho := vRhoQ_bounds
        rw [hr1] at hw'
        rw [VattaniPt.posQ_ptF, vRadQ_zero, zero_add, vRadQ_one, sqDistQ_eq,
          prevGadgetState_zero cfg ⟨0, hg⟩ rfl, hw'.2.2]
        nlinarith
      · rw [VattaniPt.posQ_ptF, cfgCenterQ_zero_of_not_pos cfg hg _ rfl, sqDistQ_eq, vRadQ_zero]
        norm_num
    have hsqR : ‖(VattaniPt.ptF (g := g)).pos - cfgCenter cfg ⟨0, by omega⟩‖ ^ 2 ≤
        (2 * vRad 0) ^ 2 := by
      rw [← sqEuclidDist_eq_norm_sq, VattaniPt.pos_eq_pt2Q, cfgCenter_eq_pt2Q, sqEuclidDist_pt2Q,
        vRad_eq_cast]
      have h' := (Rat.cast_le (K := ℝ)).mpr hsqQ
      push_cast at h'; linarith
    simp only [VattaniPt.gadgetIdx_ptF]
    nlinarith [norm_nonneg ((VattaniPt.ptF (g := g)).pos - cfgCenter cfg ⟨0, by omega⟩), vRad_pos 0]
  | gadget i pt =>
    set w := cfgOwner (vattaniStep cfg) (.gadget i pt)
    have hv := validAdjPair_prevGadgetState hcfg i
    have hnext : localOwner (vattaniStep cfg i) pt =
        localOwner (localNextState (prevGadgetState cfg i) (cfg i)) pt :=
      localOwner_vattaniStep_eq cfg i pt
    have hloc := local_winner_le_maxWinSq hv pt
    have hmax : maxWinSqQ pt ≤ 4 := (maxWinSqQ_le pt).trans (by norm_num)
    have hsqQ : sqDistQ (VattaniPt.gadget i pt).posQ (cfgCenterQ cfg w) ≤
        4 * (vRadQ (i.val + 1)) ^ 2 := by
      have hwin_eq : sqDistQ (VattaniPt.gadget i pt).posQ (cfgCenterQ cfg w) =
          (vRadQ (i.val + 1)) ^ 2 * sqDistQ pt.locPosQ
            (localCenterQ (prevGadgetState cfg i) (cfg i)
              (localOwner (localNextState (prevGadgetState cfg i) (cfg i)) pt)) := by
        have hw_def : w = cfgOwner (vattaniStep cfg) (.gadget i pt) := rfl
        rcases hlo_val : localOwner (localNextState (prevGadgetState cfg i) (cfg i)) pt
          with ⟨v, hv'⟩
        interval_cases v
        · have hwe : w = ⟨2 * i.val, by omega⟩ :=
            Fin.ext (by rw [hw_def, cfgOwner_gadget_val', hnext, hlo_val]; simp)
          rw [hwe, cfgCenterQ_prev_eq, VattaniPt.posQ_gadget, sqDistQ_scale_shift]; rfl
        · have hwe : w = ⟨2 * i.val + 1, by omega⟩ :=
            Fin.ext (by rw [hw_def, cfgOwner_gadget_val', hnext, hlo_val])
          rw [hwe, cfgCenterQ_ce_eq, VattaniPt.posQ_gadget, sqDistQ_scale_shift]; rfl
        · have hwe : w = ⟨2 * i.val + 2, by omega⟩ :=
            Fin.ext (by rw [hw_def, cfgOwner_gadget_val', hnext, hlo_val])
          rw [hwe, cfgCenterQ_ca_eq, VattaniPt.posQ_gadget, sqDistQ_scale_shift]; rfl
      rw [hwin_eq]; nlinarith [sq_nonneg (vRadQ (i.val + 1))]
    have hsqR : ‖(VattaniPt.gadget i pt).pos - cfgCenter cfg w‖ ^ 2 ≤
        (2 * vRad (i.val + 1)) ^ 2 := by
      rw [← sqEuclidDist_eq_norm_sq, VattaniPt.pos_eq_pt2Q, cfgCenter_eq_pt2Q, sqEuclidDist_pt2Q,
        vRad_eq_cast]
      have h' := (Rat.cast_le (K := ℝ)).mpr hsqQ
      push_cast at h'; linarith
    simp only [VattaniPt.gadgetIdx_gadget]
    nlinarith [norm_nonneg ((VattaniPt.gadget i pt).pos - cfgCenter cfg w), vRad_pos (i.val + 1)]

/-- Stronger linear-distance gap for a Vattani point `p` against any strictly rightward center
`c = b + j` (`centerGadgetIdx j > p.gadgetIdx`): at least `(8 / 10) * vRad (centerGadgetIdx j)`. -/
theorem perturbed_rightward_center_gap {g b M : ℕ} (hb : 1 ≤ b) (hM : 2 ≤ M)
    (hM_big : 4 * vattaniAlpha / vattaniBeta < (M : ℝ))
    {cfg : Fin g → GadgetState} (hcfg : IsValidConfig cfg) (p : VattaniPt g)
    (j : Fin (2 * g + 1)) (hj : p.gadgetIdx < centerGadgetIdx j) :
    let C := meanSeq (vattaniDBAInstance g b M hb (by omega)) (vattaniDBAAssign hb (by omega) cfg)
    (8 / 10 : ℝ) * vRad (centerGadgetIdx j) ≤
      ‖p.pos - C ⟨b + j.val, by rw [vattaniCenterCount_eq]; omega⟩‖ -
        ‖p.pos - C (fullOwner (vattaniStep cfg) (.vat p))‖ := by
  intro C
  have hM1 : 1 ≤ M := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hβpos : (0 : ℝ) < vattaniBeta := vattaniBeta_pos
  have hαM_small : vattaniAlpha / (M : ℝ) < 1 / 10000 := by
    have h1 := (div_lt_iff₀ hβpos).mp hM_big
    have h2 : vattaniBeta < 1 / 10000 := vattaniBeta_lt
    rw [div_lt_iff₀ hMpos]; nlinarith
  have hcoord0 : ∀ u v : EuclideanSpace ℝ (Fin 2), |u 0 - v 0| ≤ ‖u - v‖ := fun u v ↦ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u - v) (0 : Fin 2)
  set w := cfgOwner (vattaniStep cfg) p
  have hsh_w := norm_vattaniDBACenter_sub_cfgCenter_le hb hM hcfg w
  have hsh_j := norm_vattaniDBACenter_sub_cfgCenter_le hb hM hcfg j
  rw [← meanSeq_apply] at hsh_w hsh_j
  have hw_idx : centerGadgetIdx w ≤ p.gadgetIdx := centerGadgetIdx_winner_le (vattaniStep cfg) p
  have hrad_w : vRad (centerGadgetIdx w) ≤ vRad p.gadgetIdx := vRad_mono hw_idx
  have htri_w : ‖p.pos - C (fullOwner (vattaniStep cfg) (.vat p))‖ ≤
      ‖p.pos - cfgCenter cfg w‖ + (vattaniAlpha / (M : ℝ)) * vRad p.gadgetIdx := by
    have h1 : p.pos - C ⟨b + w.val, by rw [vattaniCenterCount_eq]; omega⟩ =
        (p.pos - cfgCenter cfg w) -
          (C ⟨b + w.val, by rw [vattaniCenterCount_eq]; omega⟩ - cfgCenter cfg w) := by abel
    have h2 := norm_sub_le (p.pos - cfgCenter cfg w)
      (C ⟨b + w.val, by rw [vattaniCenterCount_eq]; omega⟩ - cfgCenter cfg w)
    rw [← h1] at h2
    have h3 : (vattaniAlpha / (M : ℝ)) * vRad (centerGadgetIdx w) ≤
        (vattaniAlpha / (M : ℝ)) * vRad p.gadgetIdx :=
      mul_le_mul_of_nonneg_left hrad_w (div_nonneg vattaniAlpha_pos.le hMpos.le)
    change ‖p.pos - C ⟨b + w.val, by rw [vattaniCenterCount_eq]; omega⟩‖ ≤ _
    linarith
  have htri_j : ‖p.pos - cfgCenter cfg j‖ - (vattaniAlpha / (M : ℝ)) * vRad (centerGadgetIdx j) ≤
      ‖p.pos - C ⟨b + j.val, by rw [vattaniCenterCount_eq]; omega⟩‖ := by
    have h1 : p.pos - cfgCenter cfg j =
        (p.pos - C ⟨b + j.val, by rw [vattaniCenterCount_eq]; omega⟩) +
          (C ⟨b + j.val, by rw [vattaniCenterCount_eq]; omega⟩ - cfgCenter cfg j) := by abel
    have h2 := norm_add_le (p.pos - C ⟨b + j.val, by rw [vattaniCenterCount_eq]; omega⟩)
      (C ⟨b + j.val, by rw [vattaniCenterCount_eq]; omega⟩ - cfgCenter cfg j)
    rw [← h1] at h2; linarith
  have hj0 : j.val ≠ 0 := by intro h; simp [centerGadgetIdx, h] at hj
  have hcx := cfgCenter_x_bounds cfg j
  simp only [hj0, ↓reduceIte] at hcx
  have hpx := (vattaniPt_x_bounds p).2
  have hrad_step : 49 * vRad p.gadgetIdx ≤ vRad (centerGadgetIdx j) := by
    have h1 : vRad (p.gadgetIdx + 1) ≤ vRad (centerGadgetIdx j) := vRad_mono hj
    rw [vRad_succ] at h1
    have hrho : (49 : ℝ) ≤ (vRhoQ : ℝ) := by exact_mod_cast vRhoQ_bounds.1
    nlinarith [vRad_pos p.gadgetIdx]
  have hdist_j : (93 / 100 : ℝ) * vRad (centerGadgetIdx j) ≤ ‖p.pos - cfgCenter cfg j‖ := by
    have h1 := hcoord0 p.pos (cfgCenter cfg j)
    rw [abs_of_neg (by nlinarith [vRad_pos p.gadgetIdx, vRad_pos (centerGadgetIdx j)])] at h1
    nlinarith [vRad_pos p.gadgetIdx, vRad_pos (centerGadgetIdx j)]
  have hwin2 := norm_vattaniPt_sub_winner_le_two hcfg p
  nlinarith [vRad_pos p.gadgetIdx, vRad_pos (centerGadgetIdx j)]

/-- Equation `(eq:Mdiffnn)` (`main.tex:488`): for `M > 4 * α / β` and every valid configuration
`cfg`, every tagged point `tag` has unique nearest center `fullOwner (vattaniStep cfg) tag` in the
DBA center sequence `C = meanSeq X (vattaniDBAAssign cfg)`, with linear-distance gap at least
`(β - 2 * α / M) * r_{gadget(p)}` for Vattani points and `≥ 500 * r_g` for balancing points. -/
theorem perturbed_nearest_center_gap {g b M : ℕ} (hb : 1 ≤ b) (hM : 2 ≤ M)
    (hM_big : 4 * vattaniAlpha / vattaniBeta < (M : ℝ))
    {cfg : Fin g → GadgetState} (hcfg : IsValidConfig cfg) (tag : DBAPointTag g b)
    (c : Fin (vattaniCenterCount g b)) (hc : c ≠ fullOwner (vattaniStep cfg) tag) :
    let C := meanSeq (vattaniDBAInstance g b M hb (by omega)) (vattaniDBAAssign hb (by omega) cfg)
    (match tag with
      | .bal _ => 500 * vRad g
      | .vat p => (vattaniBeta - 2 * vattaniAlpha / (M : ℝ)) * vRad p.gadgetIdx) ≤
      ‖tag.pos - C c‖ - ‖tag.pos - C (fullOwner (vattaniStep cfg) tag)‖ := by
  intro C
  have hM1 : 1 ≤ M := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hβpos : (0 : ℝ) < vattaniBeta := vattaniBeta_pos
  have hαM_small : vattaniAlpha / (M : ℝ) < 1 / 10000 := by
    have h1 := (div_lt_iff₀ hβpos).mp hM_big
    have h2 : vattaniBeta < 1 / 10000 := vattaniBeta_lt
    rw [div_lt_iff₀ hMpos]; nlinarith
  have hcoord0 : ∀ u v : EuclideanSpace ℝ (Fin 2), |u 0 - v 0| ≤ ‖u - v‖ := fun u v ↦ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u - v) (0 : Fin 2)
  have hbal_step_ge : 1000 * vRad g ≤ balStep g := by
    rw [balStep_eq]
    have : (1 : ℝ) ≤ 2 * (g : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) g]
    nlinarith [vRad_pos g]
  cases tag with
  | bal r =>
    dsimp only
    have hown : fullOwner (vattaniStep cfg) (.bal r) =
        ⟨r.val, by rw [vattaniCenterCount_eq]; omega⟩ := rfl
    rw [hown] at hc ⊢
    have hC0 : C ⟨r.val, by rw [vattaniCenterCount_eq]; omega⟩ = balPos g b r := by
      dsimp only [C]; rw [meanSeq_apply]; exact meanCenter_bal_eq hb hM1 cfg r
    rw [DBAPointTag.pos_bal, hC0, sub_self, norm_zero, sub_zero]
    by_cases hcb : c.val < b
    · let r' : Fin b := ⟨c.val, hcb⟩
      have hce : c = ⟨r'.val, by rw [vattaniCenterCount_eq]; omega⟩ := Fin.ext rfl
      rw [hce]
      have hC1 : C ⟨r'.val, by rw [vattaniCenterCount_eq]; omega⟩ = balPos g b r' := by
        dsimp only [C]; rw [meanSeq_apply]; exact meanCenter_bal_eq hb hM1 cfg r'
      rw [hC1]
      have hne : r'.val ≠ r.val := fun h ↦ hc (Fin.ext h)
      have hdx : balStep g ≤ |balPos g b r 0 - balPos g b r' 0| := by
        simp only [balPos_zero]
        have hdiff : -(((b - r.val : ℕ) : ℝ) * balStep g) -
            -(((b - r'.val : ℕ) : ℝ) * balStep g) = ((r.val : ℝ) - (r'.val : ℝ)) * balStep g := by
          rw [Nat.cast_sub r.isLt.le, Nat.cast_sub r'.isLt.le]; ring
        rw [hdiff, abs_mul, abs_of_pos (a := balStep g) (by linarith [hbal_step_ge, vRad_pos g])]
        have habs : (1 : ℝ) ≤ |(r.val : ℝ) - (r'.val : ℝ)| := by
          rcases lt_or_gt_of_ne hne with h | h
          · have : (r'.val : ℝ) + 1 ≤ (r.val : ℝ) := by exact_mod_cast h
            rw [abs_of_pos (by linarith)]; linarith
          · have : (r.val : ℝ) + 1 ≤ (r'.val : ℝ) := by exact_mod_cast h
            rw [abs_of_neg (by linarith)]; linarith
        nlinarith [hbal_step_ge, vRad_pos g]
      linarith [hcoord0 (balPos g b r) (balPos g b r'), hbal_step_ge, vRad_pos g]
    · let j : Fin (2 * g + 1) := ⟨c.val - b, by
        have := lt_of_lt_of_eq c.isLt (vattaniCenterCount_eq g b); omega⟩
      have hce : c = ⟨b + j.val, by rw [vattaniCenterCount_eq]; omega⟩ :=
        Fin.ext (by simp [j]; omega)
      rw [hce]
      have hsh := norm_vattaniDBACenter_sub_cfgCenter_le hb hM hcfg j
      rw [← meanSeq_apply] at hsh
      have hjg : centerGadgetIdx j ≤ g := by unfold centerGadgetIdx; omega
      have hrad_j : vRad (centerGadgetIdx j) ≤ vRad g := vRad_mono hjg
      have hCx : -vRad g ≤ C ⟨b + j.val, by rw [vattaniCenterCount_eq]; omega⟩ 0 := by
        have h1 : 0 ≤ cfgCenter cfg j 0 := by
          have := cfgCenter_x_bounds cfg j
          split_ifs at this
          · exact this
          · exact le_trans (vRad_pos _).le this
        have h2 := hcoord0 (C ⟨b + j.val, by rw [vattaniCenterCount_eq]; omega⟩) (cfgCenter cfg j)
        have h3 := (abs_le.mp (h2.trans hsh)).1
        have h4 : (vattaniAlpha / (M : ℝ)) * vRad (centerGadgetIdx j) ≤ vRad g := by
          nlinarith [hαM_small, hrad_j, vRad_pos g, vRad_pos (centerGadgetIdx j)]
        linarith
      have hbx : balPos g b r 0 ≤ -balStep g := by
        simp only [balPos_zero]
        have : (1 : ℝ) ≤ ((b - r.val : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ b - r.val by omega)
        nlinarith [vRad_pos g]
      have hdx : balStep g - vRad g ≤
          |balPos g b r 0 - C ⟨b + j.val, by rw [vattaniCenterCount_eq]; omega⟩ 0| := by
        rw [abs_of_neg (by linarith [vRad_pos g])]; linarith
      linarith [hcoord0 (balPos g b r) (C ⟨b + j.val, by rw [vattaniCenterCount_eq]; omega⟩),
        vRad_pos g]
  | vat p =>
    dsimp only
    rw [DBAPointTag.pos_vat]
    set w := cfgOwner (vattaniStep cfg) p
    have hown : fullOwner (vattaniStep cfg) (.vat p) =
        (⟨b + w.val, by rw [vattaniCenterCount_eq]; have := w.isLt; omega⟩ :
          Fin (vattaniCenterCount g b)) := fullOwner_vat (vattaniStep cfg) p
    rw [hown] at hc ⊢
    by_cases hcb : c.val < b
    · let r' : Fin b := ⟨c.val, hcb⟩
      have hce : c = ⟨r'.val, by rw [vattaniCenterCount_eq]; omega⟩ := Fin.ext rfl
      rw [hce]
      have hC1 : C ⟨r'.val, by rw [vattaniCenterCount_eq]; omega⟩ = balPos g b r' := by
        dsimp only [C]; rw [meanSeq_apply]; exact meanCenter_bal_eq hb hM1 cfg r'
      rw [hC1]
      have hsh_w := norm_vattaniDBACenter_sub_cfgCenter_le hb hM hcfg w
      rw [← meanSeq_apply] at hsh_w
      have hw_idx : centerGadgetIdx w ≤ p.gadgetIdx := centerGadgetIdx_winner_le (vattaniStep cfg) p
      have hrad_w : vRad (centerGadgetIdx w) ≤ vRad p.gadgetIdx := vRad_mono hw_idx
      have htri_w : ‖p.pos - C ⟨b + w.val, by rw [vattaniCenterCount_eq]; omega⟩‖ ≤
          ‖p.pos - cfgCenter cfg w‖ + (vattaniAlpha / (M : ℝ)) * vRad p.gadgetIdx := by
        have h1 : p.pos - C ⟨b + w.val, by rw [vattaniCenterCount_eq]; omega⟩ =
            (p.pos - cfgCenter cfg w) -
              (C ⟨b + w.val, by rw [vattaniCenterCount_eq]; omega⟩ - cfgCenter cfg w) := by abel
        have h2 := norm_sub_le (p.pos - cfgCenter cfg w)
          (C ⟨b + w.val, by rw [vattaniCenterCount_eq]; omega⟩ - cfgCenter cfg w)
        rw [← h1] at h2
        have h3 : (vattaniAlpha / (M : ℝ)) * vRad (centerGadgetIdx w) ≤
            (vattaniAlpha / (M : ℝ)) * vRad p.gadgetIdx :=
          mul_le_mul_of_nonneg_left hrad_w (div_nonneg vattaniAlpha_pos.le hMpos.le)
        linarith
      have hwin_le : ‖p.pos - cfgCenter cfg w‖ ≤ vattaniAlpha * vRad p.gadgetIdx :=
        vattani_instance_prop_one p w (by omega)
      have hpx := (vattaniPt_x_bounds p).1
      have hbx : balPos g b r' 0 ≤ -balStep g := by
        simp only [balPos_zero]
        have : (1 : ℝ) ≤ ((b - r'.val : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ b - r'.val by omega)
        nlinarith [vRad_pos g]
      have hdist_c : balStep g ≤ ‖p.pos - balPos g b r'‖ := by
        have h1 := hcoord0 p.pos (balPos g b r')
        rw [abs_of_pos (by linarith [vRad_pos g])] at h1; linarith
      have hpg : p.gadgetIdx ≤ g := by
        cases p with
        | ptF => simp
        | gadget i _ => simp
      have hrad_p : vRad p.gadgetIdx ≤ vRad g := vRad_mono hpg
      have hβ1 : vattaniBeta ≤ 1 := vattaniBeta_lt.le.trans (by norm_num)
      have hα80 : vattaniAlpha = 80 := vattaniAlpha_eq
      have hαM_nn : 0 ≤ vattaniAlpha / (M : ℝ) := div_nonneg vattaniAlpha_pos.le hMpos.le
      rw [hα80] at hwin_le
      have hrhs : (vattaniBeta - 2 * vattaniAlpha / (M : ℝ)) * vRad p.gadgetIdx =
          vattaniBeta * vRad p.gadgetIdx - 2 * ((vattaniAlpha / (M : ℝ)) * vRad p.gadgetIdx) := by
        ring
      rw [hrhs]
      nlinarith [vRad_pos p.gadgetIdx, vRad_pos g, hbal_step_ge, hrad_p, hαM_small, hαM_nn, hβ1]
    · let j : Fin (2 * g + 1) := ⟨c.val - b, by
        have := lt_of_lt_of_eq c.isLt (vattaniCenterCount_eq g b); omega⟩
      have hce : c = ⟨b + j.val, by rw [vattaniCenterCount_eq]; omega⟩ :=
        Fin.ext (by simp [j]; omega)
      have hjw : j ≠ w := fun h ↦ hc (hce.trans (Fin.ext (by simp [h])))
      rw [hce]
      by_cases hj_le : centerGadgetIdx j ≤ p.gadgetIdx
      · have hsh_w := norm_vattaniDBACenter_sub_cfgCenter_le hb hM hcfg w
        have hsh_j := norm_vattaniDBACenter_sub_cfgCenter_le hb hM hcfg j
        rw [← meanSeq_apply] at hsh_w hsh_j
        have hw_idx : centerGadgetIdx w ≤ p.gadgetIdx :=
          centerGadgetIdx_winner_le (vattaniStep cfg) p
        have hrad_w : vRad (centerGadgetIdx w) ≤ vRad p.gadgetIdx := vRad_mono hw_idx
        have hrad_j : vRad (centerGadgetIdx j) ≤ vRad p.gadgetIdx := vRad_mono hj_le
        have htri_w : ‖p.pos - C ⟨b + w.val, by rw [vattaniCenterCount_eq]; omega⟩‖ ≤
            ‖p.pos - cfgCenter cfg w‖ + (vattaniAlpha / (M : ℝ)) * vRad p.gadgetIdx := by
          have h1 : p.pos - C ⟨b + w.val, by rw [vattaniCenterCount_eq]; omega⟩ =
              (p.pos - cfgCenter cfg w) -
                (C ⟨b + w.val, by rw [vattaniCenterCount_eq]; omega⟩ - cfgCenter cfg w) := by abel
          have h2 := norm_sub_le (p.pos - cfgCenter cfg w)
            (C ⟨b + w.val, by rw [vattaniCenterCount_eq]; omega⟩ - cfgCenter cfg w)
          rw [← h1] at h2
          have h3 : (vattaniAlpha / (M : ℝ)) * vRad (centerGadgetIdx w) ≤
              (vattaniAlpha / (M : ℝ)) * vRad p.gadgetIdx :=
            mul_le_mul_of_nonneg_left hrad_w (div_nonneg vattaniAlpha_pos.le hMpos.le)
          linarith
        have htri_j : ‖p.pos - cfgCenter cfg j‖ -
            (vattaniAlpha / (M : ℝ)) * vRad p.gadgetIdx ≤
            ‖p.pos - C ⟨b + j.val, by rw [vattaniCenterCount_eq]; omega⟩‖ := by
          have h1 : p.pos - cfgCenter cfg j =
              (p.pos - C ⟨b + j.val, by rw [vattaniCenterCount_eq]; omega⟩) +
                (C ⟨b + j.val, by rw [vattaniCenterCount_eq]; omega⟩ - cfgCenter cfg j) := by abel
          have h2 := norm_add_le (p.pos - C ⟨b + j.val, by rw [vattaniCenterCount_eq]; omega⟩)
            (C ⟨b + j.val, by rw [vattaniCenterCount_eq]; omega⟩ - cfgCenter cfg j)
          rw [← h1] at h2
          have h3 : (vattaniAlpha / (M : ℝ)) * vRad (centerGadgetIdx j) ≤
              (vattaniAlpha / (M : ℝ)) * vRad p.gadgetIdx :=
            mul_le_mul_of_nonneg_left hrad_j (div_nonneg vattaniAlpha_pos.le hMpos.le)
          linarith
        have hgap := vattani_instance_prop_two hcfg p.gadgetIdx p ⟨by omega, by omega⟩ j hjw
        change vattaniBeta * vRad p.gadgetIdx ≤
            ‖p.pos - cfgCenter cfg j‖ - ‖p.pos - cfgCenter cfg w‖ at hgap
        have hrhs : (vattaniBeta - 2 * vattaniAlpha / (M : ℝ)) * vRad p.gadgetIdx =
            vattaniBeta * vRad p.gadgetIdx -
              2 * ((vattaniAlpha / (M : ℝ)) * vRad p.gadgetIdx) := by ring
        rw [hrhs]; linarith
      · have hgt : p.gadgetIdx < centerGadgetIdx j := by omega
        have hrg := perturbed_rightward_center_gap hb hM hM_big hcfg p j hgt
        have hrad : vRad p.gadgetIdx ≤ vRad (centerGadgetIdx j) := vRad_mono hgt.le
        have hβ1 : vattaniBeta ≤ 8 / 10 := vattaniBeta_lt.le.trans (by norm_num)
        have hαnn : 0 ≤ 2 * vattaniAlpha / (M : ℝ) :=
          div_nonneg (mul_nonneg (by norm_num) vattaniAlpha_pos.le) hMpos.le
        change _ ≤ ‖p.pos - C ⟨b + j.val, by rw [vattaniCenterCount_eq]; omega⟩‖ -
          ‖p.pos - C (fullOwner (vattaniStep cfg) (.vat p))‖
        nlinarith [vRad_pos p.gadgetIdx, vRad_pos (centerGadgetIdx j)]

/-! ### Part 3: Four-State Steal-Cost Comparison and Upper Bound -/

/-- Squared-distance perturbation bound: if `‖a - b‖ ≤ δ` and `‖b‖ ≤ 2 * R`, `0 ≤ δ ≤ R`,
then `|‖a‖² - ‖b‖²| ≤ 5 * δ * R`. -/
private theorem abs_norm_sq_sub_le {d : ℕ} {a b : EuclideanSpace ℝ (Fin d)} {δ R : ℝ}
    (hδ : 0 ≤ δ) (hδR : δ ≤ R) (hab : ‖a - b‖ ≤ δ) (hb : ‖b‖ ≤ 2 * R) :
    |‖a‖ ^ 2 - ‖b‖ ^ 2| ≤ 5 * δ * R := by
  have h1 : |‖a‖ - ‖b‖| ≤ δ := (abs_norm_sub_norm_le a b).trans hab
  have ha : ‖a‖ ≤ 3 * R := by
    have := (abs_le.mp h1).2; linarith
  have hfac : ‖a‖ ^ 2 - ‖b‖ ^ 2 = (‖a‖ - ‖b‖) * (‖a‖ + ‖b‖) := by ring
  rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg a) (norm_nonneg b))]
  have hsum : ‖a‖ + ‖b‖ ≤ 5 * R := by linarith
  have hmul := mul_le_mul h1 hsum (add_nonneg (norm_nonneg a) (norm_nonneg b)) hδ
  nlinarith

/-- For every gadget `i` entering a steal state `cfg' i ∈ {S2, S3, S4, S5}`:
1. For `S2, S5`, stealing `Q_i` (from `jprev`) beats stealing `A_i` (from `jnext`).
2. For `S4`, stealing `P_i` (from `jprev`) beats stealing `Q_i` (from `jnext`).
3. For `S3`, stealing `P_i` (from `jnext`) beats stealing `pPrev` (`F` if `i = 0`, `A_{i-1}` if
   `i > 0`, from `jprev`).
4. In all four cases, the stolen copy's excess is at most `4 * α² * r_{i+1}²`. -/
theorem steal_excess_le_competitor_and_bound {g b M : ℕ} (hb : 1 ≤ b) (hM : 2 ≤ M)
    (hM_big : 4 * vattaniAlpha / vattaniBeta < (M : ℝ))
    {cfg : Fin g → GadgetState} (hcfg : IsValidConfig cfg) (i : Fin g)
    (hst : isStealState (vattaniStep cfg i) = true) :
    let X := vattaniDBAInstance g b M hb (by omega)
    let C := meanSeq X (vattaniDBAAssign hb (by omega) cfg)
    let j : Fin (vattaniCenterCount g b) :=
      ⟨b + (2 * i.val + 1), by rw [vattaniCenterCount_eq]; omega⟩
    let jprev : Fin (vattaniCenterCount g b) :=
      ⟨b + 2 * i.val, by rw [vattaniCenterCount_eq]; omega⟩
    let jnext : Fin (vattaniCenterCount g b) :=
      ⟨b + (2 * i.val + 2), by rw [vattaniCenterCount_eq]; omega⟩
    let s' := vattaniStep cfg i
    let pSteal : VattaniPt g := .gadget i (stealGadgetPt s')
    let cFrom : Fin (vattaniCenterCount g b) :=
      if isLeftStealState s' = true then jprev else jnext
    let pComp : VattaniPt g :=
      if s' = .S2 ∨ s' = .S5 then .gadget i .A
      else if s' = .S4 then .gadget i .Q
      else if _h0 : i.val = 0 then .ptF else .gadget ⟨i.val - 1, by omega⟩ .A
    let cComp : Fin (vattaniCenterCount g b) :=
      if isLeftStealState s' = true then jnext else jprev
    sqEuclidDist pSteal.pos (C j) - sqEuclidDist pSteal.pos (C cFrom) ≤
      sqEuclidDist pComp.pos (C j) - sqEuclidDist pComp.pos (C cComp) ∧
    sqEuclidDist pSteal.pos (C j) - sqEuclidDist pSteal.pos (C cFrom) ≤
      4 * vattaniAlpha ^ 2 * (vRad (i.val + 1)) ^ 2 := by
  intro X C j jprev jnext s' pSteal cFrom pComp cComp
  have hM1 : 1 ≤ M := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hβpos : (0 : ℝ) < vattaniBeta := vattaniBeta_pos
  have hαM_lt : vattaniAlpha / (M : ℝ) < 1 / 100000000 := by
    have h1 := (div_lt_iff₀ hβpos).mp hM_big
    have h2 : vattaniBeta = 5 / 1000000000 := by rw [vattaniBeta_eq]; norm_num
    rw [h2] at h1
    rw [div_lt_iff₀ hMpos]; linarith
  have hαM_nn : 0 ≤ vattaniAlpha / (M : ℝ) := div_nonneg vattaniAlpha_pos.le hMpos.le
  have hsh_ce := norm_vattaniDBACenter_sub_cfgCenter_le hb hM hcfg ⟨2 * i.val + 1, by omega⟩
  have hsh_ca := norm_vattaniDBACenter_sub_cfgCenter_le hb hM hcfg ⟨2 * i.val + 2, by omega⟩
  have hsh_lc := norm_vattaniDBACenter_sub_cfgCenter_le hb hM hcfg ⟨2 * i.val, by omega⟩
  rw [← meanSeq_apply] at hsh_ce hsh_ca hsh_lc
  have hidx0 : centerGadgetIdx (⟨2 * i.val, by omega⟩ : Fin (2 * g + 1)) = i.val := by
    unfold centerGadgetIdx; dsimp only; omega
  have hidx1 : centerGadgetIdx (⟨2 * i.val + 1, by omega⟩ : Fin (2 * g + 1)) = i.val + 1 := by
    unfold centerGadgetIdx; dsimp only; omega
  have hidx2 : centerGadgetIdx (⟨2 * i.val + 2, by omega⟩ : Fin (2 * g + 1)) = i.val + 1 := by
    unfold centerGadgetIdx; dsimp only; omega
  rw [hidx0] at hsh_lc
  rw [hidx1] at hsh_ce
  rw [hidx2] at hsh_ca
  have hsh_lc' : ‖C jprev - cfgCenter cfg ⟨2 * i.val, by omega⟩‖ ≤
      (vattaniAlpha / (M : ℝ)) * vRad (i.val + 1) :=
    hsh_lc.trans (mul_le_mul_of_nonneg_left (vRad_mono (Nat.le_succ i.val)) hαM_nn)
  have hR_pos := vRad_pos (i.val + 1)
  have hα80 : vattaniAlpha = 80 := vattaniAlpha_eq
  -- Split on the 4 possible values of `s' = vattaniStep cfg i ∈ {S2, S3, S4, S5}`!
  have hs'_cases : (s' = .S2 ∨ s' = .S5) ∨ s' = .S4 ∨ s' = .S3 := by
    rcases (isStealState_eq_true_iff s').mp hst with h | h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl (Or.inr h)
  rcases hs'_cases with hs25 | hs4 | hs3
  · -- Cases `s' = S2` (`cfg i = S1`) and `s' = S5` (`cfg i = S4`):
    have hsi : cfg i = .S1 ∨ cfg i = .S4 := by
      dsimp only [s'] at hs25; rw [vattaniStep_apply] at hs25
      rcases hs25 with hs2 | hs5
      · left; cases h : cfg i <;> simp [h] at hs2 ⊢
        all_goals split_ifs at hs2
      · right; cases h : cfg i <;> simp [h] at hs5 ⊢
        all_goals split_ifs at hs5
    have hsp : prevGadgetState cfg i = .S7 := by
      by_cases hi0 : i.val = 0
      · rw [prevGadgetState_zero cfg i hi0]
        rcases hsi with h | h <;> simp [h]
      · rw [prevGadgetState_ne_zero cfg i hi0]
        have hlt : i.val - 1 + 1 < g := by omega
        have hpair := hcfg.adj ⟨i.val - 1, by omega⟩ hlt
        have heq : (⟨i.val - 1 + 1, hlt⟩ : Fin g) = i := Fin.ext (by dsimp; omega)
        rw [heq] at hpair
        exact hpair.1.mpr hsi
    have hscale : ∀ (pt : GadgetPt) (u : ℚ × ℚ) (c' : Fin (2 * g + 1)),
        cfgCenterQ cfg c' =
          ((vAnchorPQ i.val).1 + vRadQ (i.val + 1) * u.1,
           (vAnchorPQ i.val).2 + vRadQ (i.val + 1) * u.2) →
        ‖(VattaniPt.gadget i pt).pos - cfgCenter cfg c'‖ ^ 2 =
          (vRad (i.val + 1)) ^ 2 * (sqDistQ pt.locPosQ u : ℝ) := by
      intro pt u c' hceq
      rw [← sqEuclidDist_eq_norm_sq, VattaniPt.pos_eq_pt2Q, cfgCenter_eq_pt2Q, hceq,
        sqEuclidDist_pt2Q, vRad_eq_cast, VattaniPt.posQ_gadget, sqDistQ_scale_shift]
      push_cast; rfl
    have hQce0 := hscale .Q (ceLocQ (cfg i)) ⟨2 * i.val + 1, by omega⟩ (cfgCenterQ_ce_eq cfg i)
    have hQlc0 := hscale .Q (leftCaLocQ .S7) ⟨2 * i.val, by omega⟩
      (by rw [cfgCenterQ_prev_eq, hsp])
    have hAce0 := hscale .A (ceLocQ (cfg i)) ⟨2 * i.val + 1, by omega⟩ (cfgCenterQ_ce_eq cfg i)
    have hAca0 := hscale .A (caLocQ (cfg i)) ⟨2 * i.val + 2, by omega⟩ (cfgCenterQ_ca_eq cfg i)
    obtain ⟨hb1, hb2, hb3, hb4⟩ := local_S25_sqDist_le_four (cfg i) hsi
    have hnorm2 : ∀ (v : EuclideanSpace ℝ (Fin 2)) (q : ℚ),
        ‖v‖ ^ 2 = (vRad (i.val + 1)) ^ 2 * (q : ℝ) → q ≤ 4 → ‖v‖ ≤ 2 * vRad (i.val + 1) := by
      intro v q heq hq
      have hqR : (q : ℝ) ≤ 4 := by exact_mod_cast hq
      nlinarith [norm_nonneg v, sq_nonneg (vRad (i.val + 1))]
    set δ := (vattaniAlpha / (M : ℝ)) * vRad (i.val + 1)
    have hδ_nn : 0 ≤ δ := mul_nonneg hαM_nn hR_pos.le
    have hδ_le : δ ≤ vRad (i.val + 1) := by dsimp only [δ]; nlinarith only [hαM_lt, hR_pos]
    have hdiff_pt : ∀ (pt : GadgetPt) (c1 : Fin (vattaniCenterCount g b)) (c2 : Fin (2 * g + 1))
        (q : ℚ),
        ‖(VattaniPt.gadget i pt).pos - cfgCenter cfg c2‖ ^ 2 = (vRad (i.val + 1)) ^ 2 * (q : ℝ) →
        q ≤ 4 → ‖C c1 - cfgCenter cfg c2‖ ≤ δ →
        |‖(VattaniPt.gadget i pt).pos - C c1‖ ^ 2 -
          ‖(VattaniPt.gadget i pt).pos - cfgCenter cfg c2‖ ^ 2| ≤ 5 * δ * vRad (i.val + 1) := by
      intro pt c1 c2 q heq hq hsh
      refine abs_norm_sq_sub_le hδ_nn hδ_le ?_ (hnorm2 _ _ heq hq)
      have hsub : ((VattaniPt.gadget i pt).pos - C c1) -
          ((VattaniPt.gadget i pt).pos - cfgCenter cfg c2) = -(C c1 - cfgCenter cfg c2) := by abel
      rw [hsub, norm_neg]; exact hsh
    have hdiff_Qce := hdiff_pt .Q j ⟨2 * i.val + 1, by omega⟩ _ hQce0 hb1 hsh_ce
    have hdiff_Qlc := hdiff_pt .Q jprev ⟨2 * i.val, by omega⟩ _ hQlc0 hb2 hsh_lc'
    have hdiff_Ace := hdiff_pt .A j ⟨2 * i.val + 1, by omega⟩ _ hAce0 hb3 hsh_ce
    have hdiff_Aca := hdiff_pt .A jnext ⟨2 * i.val + 2, by omega⟩ _ hAca0 hb4 hsh_ca
    have hgapR : (sqDistQ GadgetPt.Q.locPosQ (ceLocQ (cfg i)) : ℝ) -
        (sqDistQ GadgetPt.Q.locPosQ (leftCaLocQ .S7) : ℝ) + (1 / 2 : ℝ) ≤
        (sqDistQ GadgetPt.A.locPosQ (ceLocQ (cfg i)) : ℝ) -
        (sqDistQ GadgetPt.A.locPosQ (caLocQ (cfg i)) : ℝ) := by
      have h' := (Rat.cast_le (K := ℝ)).mpr (local_excess_S25_gap (cfg i) hsi)
      push_cast at h'; exact h'
    have hδ_tiny : 20 * δ * vRad (i.val + 1) ≤ (1 / 2 : ℝ) * (vRad (i.val + 1)) ^ 2 := by
      dsimp only [δ]; nlinarith only [hαM_lt, sq_pos_of_pos hR_pos]
    have hsteal_pt : stealGadgetPt s' = .Q := by
      rcases hs25 with h | h <;> rw [h] <;> rfl
    have hleft_st : isLeftStealState s' = true := by
      rcases hs25 with h | h <;> rw [h] <;> decide
    simp only [pSteal, cFrom, pComp, cComp, hsteal_pt, hleft_st, hs25, ↓reduceIte,
      sqEuclidDist_eq_norm_sq]
    have h1 := abs_le.mp hdiff_Qce
    have h2 := abs_le.mp hdiff_Qlc
    have h3 := abs_le.mp hdiff_Ace
    have h4 := abs_le.mp hdiff_Aca
    have hb1R : (sqDistQ GadgetPt.Q.locPosQ (ceLocQ (cfg i)) : ℝ) ≤ 4 := by exact_mod_cast hb1
    constructor
    · nlinarith only [hQce0, hQlc0, hAce0, hAca0, h1.2, h2.1, h3.1, h4.2, hgapR, hδ_tiny,
        sq_nonneg (vRad (i.val + 1))]
    · rw [hα80]; nlinarith only [hQce0, hb1R, h1.2, hδ_tiny,
        sq_nonneg ‖(VattaniPt.gadget i .Q).pos - C jprev‖, sq_nonneg (vRad (i.val + 1))]
  · -- Case `s' = S4` (so `cfg i = S3` and `prevGadgetState cfg i = S5`):
    have hsi : cfg i = .S3 := by
      dsimp only [s'] at hs4; rw [vattaniStep_apply] at hs4
      cases h : cfg i <;> simp [h] at hs4 ⊢
      all_goals split_ifs at hs4
    have hsp : prevGadgetState cfg i = .S5 := by
      dsimp only [s'] at hs4; rw [vattaniStep_apply, hsi] at hs4
      by_cases hi0 : i.val = 0
      · rw [prevGadgetState_zero cfg i hi0, hsi]; simp
      · rw [prevGadgetState_ne_zero cfg i hi0]
        simp only [hi0, ↓reduceDIte] at hs4
        split_ifs at hs4 with h5
        · exact of_decide_eq_true h5
    -- Exact unperturbed squared distances via `vRad (i.val + 1) ^ 2 * sqDistQ`:
    have hscale : ∀ (pt : GadgetPt) (u : ℚ × ℚ) (c' : Fin (2 * g + 1)),
        cfgCenterQ cfg c' =
          ((vAnchorPQ i.val).1 + vRadQ (i.val + 1) * u.1,
           (vAnchorPQ i.val).2 + vRadQ (i.val + 1) * u.2) →
        ‖(VattaniPt.gadget i pt).pos - cfgCenter cfg c'‖ ^ 2 =
          (vRad (i.val + 1)) ^ 2 * (sqDistQ pt.locPosQ u : ℝ) := by
      intro pt u c' hceq
      rw [← sqEuclidDist_eq_norm_sq, VattaniPt.pos_eq_pt2Q, cfgCenter_eq_pt2Q, hceq,
        sqEuclidDist_pt2Q, vRad_eq_cast, VattaniPt.posQ_gadget, sqDistQ_scale_shift]
      push_cast; rfl
    have hPce0 := hscale .P (ceLocQ .S3) ⟨2 * i.val + 1, by omega⟩
      (by rw [cfgCenterQ_ce_eq, hsi])
    have hPlc0 := hscale .P (leftCaLocQ .S5) ⟨2 * i.val, by omega⟩
      (by rw [cfgCenterQ_prev_eq, hsp])
    have hQce0 := hscale .Q (ceLocQ .S3) ⟨2 * i.val + 1, by omega⟩
      (by rw [cfgCenterQ_ce_eq, hsi])
    have hQca0 := hscale .Q (caLocQ .S3) ⟨2 * i.val + 2, by omega⟩
      (by rw [cfgCenterQ_ca_eq, hsi])
    obtain ⟨hb1, hb2, hb3, hb4⟩ := local_S4_sqDist_le_two
    have hnorm2 : ∀ (v : EuclideanSpace ℝ (Fin 2)) (q : ℚ),
        ‖v‖ ^ 2 = (vRad (i.val + 1)) ^ 2 * (q : ℝ) → q ≤ 2 → ‖v‖ ≤ 2 * vRad (i.val + 1) := by
      intro v q heq hq
      have hqR : (q : ℝ) ≤ 2 := by exact_mod_cast hq
      nlinarith [norm_nonneg v, sq_nonneg (vRad (i.val + 1))]
    set δ := (vattaniAlpha / (M : ℝ)) * vRad (i.val + 1)
    have hδ_nn : 0 ≤ δ := mul_nonneg hαM_nn hR_pos.le
    have hδ_le : δ ≤ vRad (i.val + 1) := by dsimp only [δ]; nlinarith
    have hdiff_pt : ∀ (pt : GadgetPt) (c1 : Fin (vattaniCenterCount g b)) (c2 : Fin (2 * g + 1))
        (q : ℚ),
        ‖(VattaniPt.gadget i pt).pos - cfgCenter cfg c2‖ ^ 2 = (vRad (i.val + 1)) ^ 2 * (q : ℝ) →
        q ≤ 2 → ‖C c1 - cfgCenter cfg c2‖ ≤ δ →
        |‖(VattaniPt.gadget i pt).pos - C c1‖ ^ 2 -
          ‖(VattaniPt.gadget i pt).pos - cfgCenter cfg c2‖ ^ 2| ≤ 5 * δ * vRad (i.val + 1) := by
      intro pt c1 c2 q heq hq hsh
      refine abs_norm_sq_sub_le hδ_nn hδ_le ?_ (hnorm2 _ _ heq hq)
      have hsub : ((VattaniPt.gadget i pt).pos - C c1) -
          ((VattaniPt.gadget i pt).pos - cfgCenter cfg c2) = -(C c1 - cfgCenter cfg c2) := by abel
      rw [hsub, norm_neg]; exact hsh
    have hdiff_Pce := hdiff_pt .P j ⟨2 * i.val + 1, by omega⟩ _ hPce0 hb1 hsh_ce
    have hdiff_Plc := hdiff_pt .P jprev ⟨2 * i.val, by omega⟩ _ hPlc0 hb2 hsh_lc'
    have hdiff_Qce := hdiff_pt .Q j ⟨2 * i.val + 1, by omega⟩ _ hQce0 hb3 hsh_ce
    have hdiff_Qca := hdiff_pt .Q jnext ⟨2 * i.val + 2, by omega⟩ _ hQca0 hb4 hsh_ca
    have hgapR : (sqDistQ GadgetPt.P.locPosQ (ceLocQ .S3) : ℝ) -
        (sqDistQ GadgetPt.P.locPosQ (leftCaLocQ .S5) : ℝ) + (1 / 100000 : ℝ) ≤
        (sqDistQ GadgetPt.Q.locPosQ (ceLocQ .S3) : ℝ) -
        (sqDistQ GadgetPt.Q.locPosQ (caLocQ .S3) : ℝ) := by
      have h' : ((sqDistQ GadgetPt.P.locPosQ (ceLocQ .S3) -
          sqDistQ GadgetPt.P.locPosQ (leftCaLocQ .S5) + (1 / 100000 : ℚ) : ℚ) : ℝ) ≤
          ((sqDistQ GadgetPt.Q.locPosQ (ceLocQ .S3) -
            sqDistQ GadgetPt.Q.locPosQ (caLocQ .S3) : ℚ) : ℝ) := by
        exact_mod_cast local_excess_S4_gap
      push_cast at h'; exact h'
    have hδ_tiny : 20 * δ * vRad (i.val + 1) ≤ (1 / 100000 : ℝ) * (vRad (i.val + 1)) ^ 2 := by
      dsimp only [δ]; nlinarith only [hαM_lt, sq_pos_of_pos hR_pos]
    simp only [pSteal, cFrom, pComp, cComp, hs4, stealGadgetPt_S4, isLeftStealState_S4,
      reduceCtorEq, or_self, ↓reduceIte, sqEuclidDist_eq_norm_sq]
    have h1 := abs_le.mp hdiff_Pce
    have h2 := abs_le.mp hdiff_Plc
    have h3 := abs_le.mp hdiff_Qce
    have h4 := abs_le.mp hdiff_Qca
    have hb1R : (sqDistQ GadgetPt.P.locPosQ (ceLocQ .S3) : ℝ) ≤ 2 := by exact_mod_cast hb1
    constructor
    · nlinarith only [hPce0, hPlc0, hQce0, hQca0, h1.2, h2.1, h3.1, h4.2, hgapR, hδ_tiny,
        sq_nonneg (vRad (i.val + 1))]
    · rw [hα80]; nlinarith only [hPce0, hb1R, h1.2, hδ_tiny,
        sq_nonneg ‖(VattaniPt.gadget i .P).pos - C jprev‖, sq_nonneg (vRad (i.val + 1))]
  · -- Case `s' = S3` (so `cfg i ∈ {S2, S3}`):
    have hsi : cfg i = .S2 ∨ cfg i = .S3 := by
      dsimp only [s'] at hs3; rw [vattaniStep_apply] at hs3
      cases h : cfg i <;> simp [h] at hs3 ⊢
      all_goals split_ifs at hs3
    obtain ⟨hPceQ, hPcaQ⟩ := local_excess_S3_bounds (cfg i) hsi
    have hPce : ‖(VattaniPt.gadget i .P).pos - cfgCenter cfg ⟨2 * i.val + 1, by omega⟩‖ ^ 2 ≤
        (11 / 10 : ℝ) * (vRad (i.val + 1)) ^ 2 := by
      rw [← sqEuclidDist_eq_norm_sq, VattaniPt.pos_eq_pt2Q, cfgCenter_eq_pt2Q, cfgCenterQ_ce_eq,
        sqEuclidDist_pt2Q, vRad_eq_cast, VattaniPt.posQ_gadget, sqDistQ_scale_shift]
      push_cast
      have h' := (Rat.cast_le (K := ℝ)).mpr hPceQ
      push_cast at h'
      nlinarith [sq_nonneg (vRadQ (i.val + 1) : ℝ)]
    have hPca : (vRad (i.val + 1)) ^ 2 ≤
        ‖(VattaniPt.gadget i .P).pos - cfgCenter cfg ⟨2 * i.val + 2, by omega⟩‖ ^ 2 := by
      rw [← sqEuclidDist_eq_norm_sq, VattaniPt.pos_eq_pt2Q, cfgCenter_eq_pt2Q, cfgCenterQ_ca_eq,
        sqEuclidDist_pt2Q, vRad_eq_cast, VattaniPt.posQ_gadget, sqDistQ_scale_shift]
      push_cast
      have h' : (1 : ℝ) ≤ (sqDistQ GadgetPt.P.locPosQ (caLocQ (cfg i)) : ℝ) := by
        exact_mod_cast hPcaQ
      nlinarith [sq_nonneg (vRadQ (i.val + 1) : ℝ)]
    have hPce' : ‖(VattaniPt.gadget i .P).pos - C j‖ ≤ (11 / 10 : ℝ) * vRad (i.val + 1) := by
      have h0 : ‖(VattaniPt.gadget i .P).pos - cfgCenter cfg ⟨2 * i.val + 1, by omega⟩‖ ≤
          (105 / 100 : ℝ) * vRad (i.val + 1) := by
        nlinarith [norm_nonneg ((VattaniPt.gadget i .P).pos -
          cfgCenter cfg ⟨2 * i.val + 1, by omega⟩)]
      have h1 : (VattaniPt.gadget i .P).pos - C j =
          ((VattaniPt.gadget i .P).pos - cfgCenter cfg ⟨2 * i.val + 1, by omega⟩) -
            (C j - cfgCenter cfg ⟨2 * i.val + 1, by omega⟩) := by abel
      have h2 := norm_sub_le ((VattaniPt.gadget i .P).pos - cfgCenter cfg ⟨2 * i.val + 1, by omega⟩)
        (C j - cfgCenter cfg ⟨2 * i.val + 1, by omega⟩)
      rw [← h1] at h2; nlinarith only [h2, h0, hsh_ce, hαM_lt, hR_pos]
    have hPca' : (9 / 10 : ℝ) * vRad (i.val + 1) ≤ ‖(VattaniPt.gadget i .P).pos - C jnext‖ := by
      have h0 : vRad (i.val + 1) ≤
          ‖(VattaniPt.gadget i .P).pos - cfgCenter cfg ⟨2 * i.val + 2, by omega⟩‖ := by
        nlinarith [norm_nonneg ((VattaniPt.gadget i .P).pos -
          cfgCenter cfg ⟨2 * i.val + 2, by omega⟩)]
      have h1 : (VattaniPt.gadget i .P).pos - cfgCenter cfg ⟨2 * i.val + 2, by omega⟩ =
          ((VattaniPt.gadget i .P).pos - C jnext) +
            (C jnext - cfgCenter cfg ⟨2 * i.val + 2, by omega⟩) := by abel
      have h2 := norm_add_le ((VattaniPt.gadget i .P).pos - C jnext)
        (C jnext - cfgCenter cfg ⟨2 * i.val + 2, by omega⟩)
      rw [← h1] at h2; nlinarith only [h2, h0, hsh_ca, hαM_lt, hR_pos]
    have hPsq_ub : ‖(VattaniPt.gadget i .P).pos - C j‖ ^ 2 -
        ‖(VattaniPt.gadget i .P).pos - C jnext‖ ^ 2 ≤ (4 / 10 : ℝ) * (vRad (i.val + 1)) ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hPce' 2
      have h2 := pow_le_pow_left₀ (by positivity) hPca' 2
      nlinarith only [h1, h2]
    -- Competitor `pPrev` (`F` if `i = 0`, `A_{i-1}` if `i > 0`) has `gadgetIdx = i.val < i + 1`,
    -- so `perturbed_rightward_center_gap` gives excess `≥ (8 / 10)^2 * r_{i+1}^2 = 0.64 r^2`!
    let pPrev : VattaniPt g :=
      if h0 : i.val = 0 then .ptF else .gadget ⟨i.val - 1, by omega⟩ .A
    have hpPrev_idx : pPrev.gadgetIdx = i.val := by
      dsimp only [pPrev]; split_ifs with h0
      · simp [h0]
      · simp; omega
    have hpPrev_own : fullOwner (vattaniStep cfg) (.vat pPrev) = jprev := by
      dsimp only [pPrev, jprev]; split_ifs with h0
      · exact Fin.ext (by simp [h0])
      · exact Fin.ext (by simp [cfgOwner_gadget_val', localOwner_A]; omega)
    have hrg := perturbed_rightward_center_gap hb hM hM_big hcfg pPrev ⟨2 * i.val + 1, by omega⟩
      (by rw [hpPrev_idx, hidx1]; omega)
    rw [hidx1, hpPrev_own] at hrg
    have hcomp_lb : ((8 / 10 : ℝ) * vRad (i.val + 1)) ^ 2 ≤
        ‖pPrev.pos - C j‖ ^ 2 - ‖pPrev.pos - C jprev‖ ^ 2 := by
      have hnn : 0 ≤ (8 / 10 : ℝ) * vRad (i.val + 1) := by positivity
      have h1 := pow_le_pow_left₀ hnn hrg 2
      have h2 : (‖pPrev.pos - C j‖ - ‖pPrev.pos - C jprev‖) ^ 2 ≤
          ‖pPrev.pos - C j‖ ^ 2 - ‖pPrev.pos - C jprev‖ ^ 2 := by
        nlinarith only [hrg, hnn, norm_nonneg (pPrev.pos - C jprev)]
      exact h1.trans h2
    simp only [pSteal, cFrom, pComp, cComp, hs3, stealGadgetPt_S3, isLeftStealState_S3,
      reduceCtorEq, or_self, Bool.false_eq_true, ↓reduceIte, sqEuclidDist_eq_norm_sq]
    change ‖(VattaniPt.gadget i .P).pos - C j‖ ^ 2 -
        ‖(VattaniPt.gadget i .P).pos - C jnext‖ ^ 2 ≤
        ‖pPrev.pos - C j‖ ^ 2 - ‖pPrev.pos - C jprev‖ ^ 2 ∧
      ‖(VattaniPt.gadget i .P).pos - C j‖ ^ 2 -
        ‖(VattaniPt.gadget i .P).pos - C jnext‖ ^ 2 ≤
        4 * vattaniAlpha ^ 2 * (vRad (i.val + 1)) ^ 2
    constructor
    · nlinarith only [hPsq_ub, hcomp_lb, sq_nonneg (vRad (i.val + 1))]
    · rw [hα80]; nlinarith only [hPsq_ub, sq_nonneg (vRad (i.val + 1))]

end Papers.arxiv_2401_05841
