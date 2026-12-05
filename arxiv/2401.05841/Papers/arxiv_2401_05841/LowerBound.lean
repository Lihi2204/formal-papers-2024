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

public import Papers.arxiv_2401_05841.VattaniDBACenters

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential Worst-Case Lower Bound for DBA (`arXiv:2401.05841`, Section 4)

This module proves Theorem `thm:assignopt` (`vattani_dba_assignment_optimal`) and Theorem
`thm:lowerbound` (`dba_exponential_lower_bound`) from Section 4 of Frederik Brüning, Anne Driemel,
Alperen Ergür, and Heiko Röglin, *On the number of iterations of the DBA algorithm*
(`main.tex:471-530`).

## Main results

* `vattani_dba_assignment_optimal` (**Theorem `thm:assignopt`**, `main.tex:471-473`): for
  `M > 4 α / β + 4 α² / β²` and every reachable configuration `cfg`, `vattaniDBAAssign` of the
  successor state `vattaniStep cfg` is an optimal DBA assignment map for the current DBA center
  sequence `meanSeq X (vattaniDBAAssign cfg)`.
* `vattani_dba_strict_decrease`: whenever `vattaniStep cfg ≠ cfg`, stepping from
  `vattaniDBAAssign cfg` to `vattaniDBAAssign (vattaniStep cfg)` strictly decreases the total
  warping distance.
* `dba_exponential_lower_bound` (**Theorem `thm:lowerbound`**, `main.tex:528-530`): there exist
  constants `c₁, c₂ > 0` such that for every `k ≥ 4`, there is a planar two-sequence instance of
  length `m ∈ [c₁ * k, c₂ * k]` admitting a converged, irredundant DBA run of at least
  `2 ^ (k / 2)` iterations.
-/

public section

namespace Papers.arxiv_2401_05841

open scoped BigOperators

/-! ### Part 1: Warping-Path Monotonicity and Per-Slot Decomposition -/

/-- Along any warping path `w`, strictly smaller first coordinates force weakly smaller second
coordinates. -/
private theorem warpingPath_snd_le_of_fst_lt {m k : ℕ} (w : WarpingPath m k)
    {t₁ t₂ : Fin m} {c₁ c₂ : Fin k}
    (h₁ : (t₁, c₁) ∈ w.toList) (h₂ : (t₂, c₂) ∈ w.toList) (hlt : t₁.val < t₂.val) :
    c₁.val ≤ c₂.val := by
  obtain ⟨r₁, hr₁, heq₁⟩ := List.getElem_of_mem h₁
  obtain ⟨r₂, hr₂, heq₂⟩ := List.getElem_of_mem h₂
  have hrle : r₁ ≤ r₂ := by
    by_contra hgt
    have hmono := (w.coord_mono hr₂ hr₁ (by omega)).1
    rw [heq₁, heq₂] at hmono
    dsimp only at hmono
    omega
  have hmono := (w.coord_mono hr₁ hr₂ hrle).2
  rw [heq₁, heq₂] at hmono
  exact hmono

/-- Decomposition of `warpingCost γ C w` grouped by the first coordinate `t : Fin m`. -/
private theorem warpingCost_eq_sum_by_fst {d m k : ℕ} (γ : PointSeq d m) (C : PointSeq d k)
    (w : WarpingPath m k) :
    warpingCost γ C w =
      ∑ t : Fin m, ∑ p ∈ w.toFinset.filter (fun p ↦ p.1 = t), sqEuclidDist (γ t) (C p.2) := by
  have hset : w.toFinset = w.toList.toFinset := by
    ext p; simp [WarpingPath.mem_toFinset]
  rw [warpingCost_eq_list_sum, ← List.sum_toFinset _ w.nodup, ← hset]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun p hp ↦ ?_
  rw [(Finset.mem_filter.mp hp).2]

/-- Squared-distance gap from linear-distance gap: if `0 ≤ δ ≤ a - b` and `0 ≤ b`, then
`δ² ≤ a² - b²` (note `main.tex:516` reverses the inequality sign in prose). -/
private theorem sq_le_sq_sub_sq {a b δ : ℝ} (hδ : 0 ≤ δ) (hb : 0 ≤ b) (hgap : δ ≤ a - b) :
    δ ^ 2 ≤ a ^ 2 - b ^ 2 := by
  have h1 : δ ^ 2 ≤ (a - b) ^ 2 := pow_le_pow_left₀ hδ hgap 2
  nlinarith

/-- Positivity of the perturbed margin `β - 2α / M` when `M > 4α / β`. -/
private theorem vattani_gap_pos_of_M_gt {M : ℕ} (hM : 1 ≤ M)
    (hM_big1 : 4 * vattaniAlpha / vattaniBeta < (M : ℝ)) :
    0 < vattaniBeta - 2 * vattaniAlpha / (M : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have h1 := (div_lt_iff₀ vattaniBeta_pos).mp hM_big1
  have h2 : 2 * vattaniAlpha / (M : ℝ) < vattaniBeta :=
    (div_lt_iff₀ hMpos).mpr (by linarith [vattaniAlpha_pos])
  linarith

/-- Derive `4α / β < M` and `0 < β - 2α / M` from the quadratic threshold on `M`. -/
private theorem vattani_M_big_bounds {M : ℕ} (hM : 1 ≤ M)
    (hM_big : 4 * vattaniAlpha / vattaniBeta + 4 * vattaniAlpha ^ 2 / vattaniBeta ^ 2 < (M : ℝ)) :
    4 * vattaniAlpha / vattaniBeta < (M : ℝ) ∧
    0 < vattaniBeta - 2 * vattaniAlpha / (M : ℝ) := by
  have hαpos : (0 : ℝ) < vattaniAlpha := vattaniAlpha_pos
  have hβpos : (0 : ℝ) < vattaniBeta := vattaniBeta_pos
  have hM_big1 : 4 * vattaniAlpha / vattaniBeta < (M : ℝ) := by
    have : 0 < 4 * vattaniAlpha ^ 2 / vattaniBeta ^ 2 := by positivity
    linarith
  exact ⟨hM_big1, vattani_gap_pos_of_M_gt hM hM_big1⟩

/-- Squared-distance gap for perturbed centers (`bal` and `vat` tags). -/
private theorem perturbed_nearest_center_sq_gap {g b M : ℕ} (hb : 1 ≤ b) (hM : 2 ≤ M)
    (hM_big1 : 4 * vattaniAlpha / vattaniBeta < (M : ℝ))
    {cfg : Fin g → GadgetState} (hcfg : IsValidConfig cfg)
    (tag : DBAPointTag g b) (c : Fin (vattaniCenterCount g b))
    (hc : c ≠ fullOwner (vattaniStep cfg) tag) :
    let X := vattaniDBAInstance g b M hb (by omega)
    let C := meanSeq X (vattaniDBAAssign hb (by omega) cfg)
    (match tag with
      | .bal _ => (500 * vRad g) ^ 2
      | .vat p => ((vattaniBeta - 2 * vattaniAlpha / (M : ℝ)) * vRad p.gadgetIdx) ^ 2) ≤
      ‖tag.pos - C c‖ ^ 2 - ‖tag.pos - C (fullOwner (vattaniStep cfg) tag)‖ ^ 2 := by
  intro X C
  have hgap_pos := vattani_gap_pos_of_M_gt (by omega) hM_big1
  have hlin := perturbed_nearest_center_gap hb hM hM_big1 hcfg tag c hc
  cases tag with
  | bal r =>
    exact sq_le_sq_sub_sq (mul_nonneg (by norm_num) (vRad_pos g).le) (norm_nonneg _) hlin
  | vat p =>
    exact sq_le_sq_sub_sq (mul_nonneg hgap_pos.le (vRad_pos _).le) (norm_nonneg _) hlin

/-- Specialization of `perturbed_nearest_center_sq_gap` to `.vat p` tags (avoids `match` in
dependent rewrites). -/
private theorem perturbed_nearest_center_sq_gap_vat {g b M : ℕ} (hb : 1 ≤ b) (hM : 2 ≤ M)
    (hM_big1 : 4 * vattaniAlpha / vattaniBeta < (M : ℝ))
    {cfg : Fin g → GadgetState} (hcfg : IsValidConfig cfg)
    (p : VattaniPt g) (c : Fin (vattaniCenterCount g b))
    (hc : c ≠ fullOwner (vattaniStep cfg) (.vat p)) :
    let X := vattaniDBAInstance g b M hb (by omega)
    let C := meanSeq X (vattaniDBAAssign hb (by omega) cfg)
    ((vattaniBeta - 2 * vattaniAlpha / (M : ℝ)) * vRad p.gadgetIdx) ^ 2 ≤
      ‖p.pos - C c‖ ^ 2 - ‖p.pos - C (fullOwner (vattaniStep cfg) (.vat p))‖ ^ 2 :=
  perturbed_nearest_center_sq_gap hb hM hM_big1 hcfg (.vat p) c hc

/-- Non-negative squared-distance optimality of `fullOwner (vattaniStep cfg) tag` at perturbed
centers `C`. -/
private theorem perturbed_nearest_center_sq_lt {g b M : ℕ} (hb : 1 ≤ b) (hM : 2 ≤ M)
    (hM_big1 : 4 * vattaniAlpha / vattaniBeta < (M : ℝ))
    {cfg : Fin g → GadgetState} (hcfg : IsValidConfig cfg)
    (tag : DBAPointTag g b) (c : Fin (vattaniCenterCount g b))
    (hc : c ≠ fullOwner (vattaniStep cfg) tag) :
    let X := vattaniDBAInstance g b M hb (by omega)
    let C := meanSeq X (vattaniDBAAssign hb (by omega) cfg)
    sqEuclidDist tag.pos (C (fullOwner (vattaniStep cfg) tag)) < sqEuclidDist tag.pos (C c) := by
  intro X C
  have hgap_pos := vattani_gap_pos_of_M_gt (by omega) hM_big1
  have hsq := perturbed_nearest_center_sq_gap hb hM hM_big1 hcfg tag c hc
  simp only [sqEuclidDist_eq_norm_sq]
  cases tag with
  | bal r =>
    have hpos : 0 < 500 * vRad g := mul_pos (by norm_num) (vRad_pos g)
    nlinarith [sq_pos_of_pos hpos]
  | vat p =>
    have hpos : 0 < (vattaniBeta - 2 * vattaniAlpha / (M : ℝ)) * vRad p.gadgetIdx :=
      mul_pos hgap_pos (vRad_pos _)
    nlinarith [sq_pos_of_pos hpos]

/-! ### Part 2: Uniform `2 * M`-Slot Verification Blocks and Theorem `thm:assignopt` -/

/-- Boundary index `splitPt g b M i s` on `γ₂` separating the left `M`-block `B_-(i)` from the
right `M`-block `B_+(i)` for gadget `i` in steal state `s ∈ {S2, S3, S4, S5}`:
* `S2, S5`: `base + i * (301 * M) + 101 * M` (`B_-` = `Q_i`, `B_+` = first `M` of `A_i`),
* `S4`: `base + i * (301 * M) + 100 * M` (`B_-` = last `M` of `P_i`, `B_+` = `Q_i`),
* `S3`: `base + i * (301 * M)` (`B_-` = last `M` of `F`/`A_{i-1}`, `B_+` = first `M` of `P_i`). -/
private def splitPt (g b M : ℕ) (i : Fin g) (s : GadgetState) : ℕ :=
  let base := vattaniBalLen2 g b M + 2500 * M
  match s with
  | .S2 | .S5 => base + i.val * (301 * M) + 101 * M
  | .S4 => base + i.val * (301 * M) + 100 * M
  | _ => base + i.val * (301 * M)

private theorem splitPt_bounds {g b M : ℕ} (i : Fin g) (s : GadgetState) :
    vattaniBalLen2 g b M + 2500 * M + i.val * (301 * M) ≤ splitPt g b M i s ∧
    splitPt g b M i s ≤ vattaniBalLen2 g b M + 2500 * M + i.val * (301 * M) + 101 * M := by
  cases s <;> unfold splitPt <;> dsimp only <;> omega

/-- The `2 * M`-slot verification block `[splitPt - M, splitPt + M)` on `γ₂` for gadget `i`. -/
private def stealBlock (g b M : ℕ) (cfg' : Fin g → GadgetState) (i : Fin g) :
    Finset (Fin (vattaniSeqLen g b M)) :=
  Finset.univ.filter fun t ↦
    splitPt g b M i (cfg' i) - M ≤ t.val ∧ t.val < splitPt g b M i (cfg' i) + M

private theorem stealBlock_disjoint {g b M : ℕ} (cfg' : Fin g → GadgetState)
    {i₁ i₂ : Fin g} (hne : i₁ ≠ i₂) :
    Disjoint (stealBlock g b M cfg' i₁) (stealBlock g b M cfg' i₂) := by
  rw [Finset.disjoint_left]
  intro t ht1 ht2
  simp only [stealBlock, Finset.mem_filter, Finset.mem_univ, true_and] at ht1 ht2
  have hb1 := splitPt_bounds (g := g) (b := b) (M := M) i₁ (cfg' i₁)
  have hb2 := splitPt_bounds (g := g) (b := b) (M := M) i₂ (cfg' i₂)
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · have hmul := Nat.mul_le_mul_right (301 * M) hlt
    rw [Nat.succ_mul] at hmul; omega
  · have hmul := Nat.mul_le_mul_right (301 * M) hlt
    rw [Nat.succ_mul] at hmul; omega

/-- Tag and `cfg'`-owner of every slot in the left half `[splitPt - M, splitPt)` and right half
`[splitPt, splitPt + M)` of `stealBlock g b M cfg' i` when `isStealState (cfg' i) = true`. -/
private theorem stealBlock_halves_spec {g b M : ℕ} (hb : 1 ≤ b) (hM : 1 ≤ M)
    (cfg' : Fin g → GadgetState) (i : Fin g) (hst : isStealState (cfg' i) = true) :
    let sp := splitPt g b M i (cfg' i)
    let s' := cfg' i
    let pLeft : VattaniPt g :=
      if s' = .S2 ∨ s' = .S5 then .gadget i .Q
      else if s' = .S4 then .gadget i .P
      else if _h0 : i.val = 0 then .ptF else .gadget ⟨i.val - 1, by omega⟩ .A
    let pRight : VattaniPt g :=
      if s' = .S2 ∨ s' = .S5 then .gadget i .A
      else if s' = .S4 then .gadget i .Q
      else .gadget i .P
    let jprev : Fin (vattaniCenterCount g b) :=
      ⟨b + 2 * i.val, by rw [vattaniCenterCount_eq]; omega⟩
    let jnext : Fin (vattaniCenterCount g b) :=
      ⟨b + (2 * i.val + 2), by rw [vattaniCenterCount_eq]; omega⟩
    (∀ t : Fin (vattaniSeqLen g b M), sp - M ≤ t.val → t.val < sp →
      seq2Tag hb hM t = .vat pLeft ∧ fullOwner cfg' (seq2Tag hb hM t) = jprev) ∧
    (∀ t : Fin (vattaniSeqLen g b M), sp ≤ t.val → t.val < sp + M →
      seq2Tag hb hM t = .vat pRight ∧ fullOwner cfg' (seq2Tag hb hM t) = jnext) := by
  intro sp s' pLeft pRight jprev jnext
  have hs'_cases : (s' = .S2 ∨ s' = .S5) ∨ s' = .S4 ∨ s' = .S3 := by
    rcases (isStealState_eq_true_iff s').mp hst with h | h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl (Or.inr h)
  rcases hs'_cases with hs25 | hs4 | hs3
  · have hsp : sp = vattaniBalLen2 g b M + 2500 * M + i.val * (301 * M) + 101 * M := by
      rcases hs25 with h | h <;> simp [sp, splitPt, s', h]
    have hpL : pLeft = .gadget i .Q := by simp [pLeft, hs25]
    have hpR : pRight = .gadget i .A := by simp [pRight, hs25]
    have hloQ : (localOwner (cfg' i) .Q).val = 0 := by
      rcases hs25 with h | h <;> rw [show cfg' i = _ from h] <;> decide
    constructor
    · intro t ht1 ht2
      let r := t.val - (vattaniBalLen2 g b M + 2500 * M + i.val * (301 * M))
      have htag := seq2Tag_gadget_offset hb hM i (r := r) (by omega) t (by omega)
      have hQ : seq2Tag hb hM t = .vat (.gadget i .Q) := by
        rw [htag]; simp only [show ¬(r < 100 * M) by omega, show r < 101 * M by omega, ↓reduceIte]
      refine ⟨hpL ▸ hQ, Fin.ext ?_⟩
      rw [hQ]; simp only [fullOwner_vat, cfgOwner_gadget_val', hloQ, jprev]; omega
    · intro t ht1 ht2
      let r := t.val - (vattaniBalLen2 g b M + 2500 * M + i.val * (301 * M))
      have htag := seq2Tag_gadget_offset hb hM i (r := r) (by omega) t (by omega)
      have hA : seq2Tag hb hM t = .vat (.gadget i .A) := by
        rw [htag]
        simp only [show ¬(r < 100 * M) by omega, show ¬(r < 101 * M) by omega, ↓reduceIte]
      refine ⟨hpR ▸ hA, Fin.ext ?_⟩
      rw [hA]; simp only [fullOwner_vat, cfgOwner_gadget_val', localOwner_A, jnext]
  · have hsp : sp = vattaniBalLen2 g b M + 2500 * M + i.val * (301 * M) + 100 * M := by
      simp [sp, splitPt, s', hs4]
    have hpL : pLeft = .gadget i .P := by simp [pLeft, hs4]
    have hpR : pRight = .gadget i .Q := by simp [pRight, hs4]
    have hloP : (localOwner (cfg' i) .P).val = 0 := by rw [show cfg' i = .S4 from hs4]; decide
    have hloQ : (localOwner (cfg' i) .Q).val = 2 := by rw [show cfg' i = .S4 from hs4]; decide
    constructor
    · intro t ht1 ht2
      let r := t.val - (vattaniBalLen2 g b M + 2500 * M + i.val * (301 * M))
      have htag := seq2Tag_gadget_offset hb hM i (r := r) (by omega) t (by omega)
      have hP : seq2Tag hb hM t = .vat (.gadget i .P) := by
        rw [htag]; simp only [show r < 100 * M by omega, ↓reduceIte]
      refine ⟨hpL ▸ hP, Fin.ext ?_⟩
      rw [hP]; simp only [fullOwner_vat, cfgOwner_gadget_val', hloP, jprev]; omega
    · intro t ht1 ht2
      let r := t.val - (vattaniBalLen2 g b M + 2500 * M + i.val * (301 * M))
      have htag := seq2Tag_gadget_offset hb hM i (r := r) (by omega) t (by omega)
      have hQ : seq2Tag hb hM t = .vat (.gadget i .Q) := by
        rw [htag]; simp only [show ¬(r < 100 * M) by omega, show r < 101 * M by omega, ↓reduceIte]
      refine ⟨hpR ▸ hQ, Fin.ext ?_⟩
      rw [hQ]; simp only [fullOwner_vat, cfgOwner_gadget_val', hloQ, jnext]
  · have hsp : sp = vattaniBalLen2 g b M + 2500 * M + i.val * (301 * M) := by
      simp [sp, splitPt, s', hs3]
    have hpL : pLeft = if h0 : i.val = 0 then .ptF else .gadget ⟨i.val - 1, by omega⟩ .A := by
      simp [pLeft, hs3]
    have hpR : pRight = .gadget i .P := by simp [pRight, hs3]
    have hloP : (localOwner (cfg' i) .P).val = 2 := by rw [show cfg' i = .S3 from hs3]; decide
    constructor
    · intro t ht1 ht2
      by_cases hi0 : i.val = 0
      · have hpF : pLeft = .ptF := by rw [hpL]; simp only [hi0, ↓reduceDIte]
        have htag : seq2Tag hb hM t = .vat .ptF :=
          seq2Tag_ptF_of_range hb hM (by rw [hsp, hi0] at ht1; omega)
            (by rw [hsp, hi0] at ht2; omega)
        refine ⟨hpF ▸ htag, Fin.ext ?_⟩
        rw [htag]; simp only [fullOwner_vat, cfgOwner_ptF, jprev, hi0]
      · let ip : Fin g := ⟨i.val - 1, by omega⟩
        have hpA : pLeft = .gadget ip .A := by rw [hpL]; simp only [hi0, ↓reduceDIte]; rfl
        have himul : i.val * (301 * M) = ip.val * (301 * M) + 301 * M := by
          dsimp only [ip]
          have : i.val = (i.val - 1) + 1 := by omega
          conv_lhs => rw [this, Nat.succ_mul]
        let r := t.val - (vattaniBalLen2 g b M + 2500 * M + ip.val * (301 * M))
        have htag := seq2Tag_gadget_offset hb hM ip (r := r) (by omega) t (by omega)
        have hA : seq2Tag hb hM t = .vat (.gadget ip .A) := by
          rw [htag]; simp only [show ¬(r < 100 * M) by omega, show ¬(r < 101 * M) by omega,
            ↓reduceIte]
        refine ⟨hpA ▸ hA, Fin.ext ?_⟩
        rw [hA]; simp only [fullOwner_vat, cfgOwner_gadget_val', localOwner_A, jprev, ip]; omega
    · intro t ht1 ht2
      let r := t.val - (vattaniBalLen2 g b M + 2500 * M + i.val * (301 * M))
      have htag := seq2Tag_gadget_offset hb hM i (r := r) (by omega) t (by omega)
      have hP : seq2Tag hb hM t = .vat (.gadget i .P) := by
        rw [htag]; simp only [show r < 100 * M by omega, ↓reduceIte]
      refine ⟨hpR ▸ hP, Fin.ext ?_⟩
      rw [hP]; simp only [fullOwner_vat, cfgOwner_gadget_val', hloP, jnext]

/-- Core per-block lower bound on `γ₂`: for every warping path `w`, the sum of per-slot excess
costs over `stealBlock g b M (vattaniStep cfg) i` is at least the stolen copy's excess cost. -/
private theorem stealBlock_excess_ge {g b M : ℕ} (hb : 1 ≤ b) (hM : 2 ≤ M)
    (hM_big : 4 * vattaniAlpha / vattaniBeta + 4 * vattaniAlpha ^ 2 / vattaniBeta ^ 2 < (M : ℝ))
    {cfg : Fin g → GadgetState} (hcfg : IsValidConfig cfg) (i : Fin g)
    (hst : isStealState (vattaniStep cfg i) = true)
    (w : WarpingPath (vattaniSeqLen g b M) (vattaniCenterCount g b)) :
    let X := vattaniDBAInstance g b M hb (by omega)
    let C := meanSeq X (vattaniDBAAssign hb (by omega) cfg)
    let cfg' := vattaniStep cfg
    let opt2 : Fin (vattaniSeqLen g b M) → Fin (vattaniCenterCount g b) :=
      fun t ↦ fullOwner cfg' (seq2Tag hb (by omega) t)
    let slotExcess : Fin (vattaniSeqLen g b M) → ℝ := fun t ↦
      (∑ p ∈ w.toFinset.filter (fun p ↦ p.1 = t), sqEuclidDist (X 1 t) (C p.2)) -
        sqEuclidDist (X 1 t) (C (opt2 t))
    let j : Fin (vattaniCenterCount g b) :=
      ⟨b + (2 * i.val + 1), by rw [vattaniCenterCount_eq]; omega⟩
    let cFrom : Fin (vattaniCenterCount g b) :=
      if isLeftStealState (cfg' i) = true then
        ⟨b + 2 * i.val, by rw [vattaniCenterCount_eq]; omega⟩
      else ⟨b + (2 * i.val + 2), by rw [vattaniCenterCount_eq]; omega⟩
    let pSteal : VattaniPt g := .gadget i (stealGadgetPt (cfg' i))
    sqEuclidDist pSteal.pos (C j) - sqEuclidDist pSteal.pos (C cFrom) ≤
      ∑ t ∈ stealBlock g b M cfg' i, slotExcess t := by
  intro X C cfg' opt2 slotExcess j cFrom pSteal
  have hM1 : 1 ≤ M := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hαpos : (0 : ℝ) < vattaniAlpha := vattaniAlpha_pos
  have hβpos : (0 : ℝ) < vattaniBeta := vattaniBeta_pos
  obtain ⟨hM_big1, hgap_pos⟩ := vattani_M_big_bounds hM1 hM_big
  have hM_quad : 4 * vattaniAlpha ^ 2 ≤ (M : ℝ) * (vattaniBeta - 2 * vattaniAlpha / (M : ℝ)) ^ 2 :=
    by
      have h1 : 4 * vattaniAlpha * vattaniBeta + 4 * vattaniAlpha ^ 2 <
          (M : ℝ) * vattaniBeta ^ 2 := by
        have hm := mul_lt_mul_of_pos_right hM_big (sq_pos_of_pos hβpos)
        have hlhs : (4 * vattaniAlpha / vattaniBeta + 4 * vattaniAlpha ^ 2 / vattaniBeta ^ 2) *
            vattaniBeta ^ 2 = 4 * vattaniAlpha * vattaniBeta + 4 * vattaniAlpha ^ 2 := by
          field_simp
        linarith
      have hexp : (M : ℝ) * (vattaniBeta - 2 * vattaniAlpha / (M : ℝ)) ^ 2 =
          (M : ℝ) * vattaniBeta ^ 2 - 4 * vattaniAlpha * vattaniBeta +
            4 * vattaniAlpha ^ 2 / (M : ℝ) := by
        field_simp; ring
      have hpos3 : 0 < 4 * vattaniAlpha ^ 2 / (M : ℝ) := by positivity
      linarith
  -- Every `slotExcess t ≥ 0` because `opt2 t` is the unique nearest center to `X 1 t`.
  have hslot_ge : ∀ (t : Fin (vattaniSeqLen g b M)) (c : Fin (vattaniCenterCount g b)),
      (t, c) ∈ w.toList →
        sqEuclidDist (X 1 t) (C c) - sqEuclidDist (X 1 t) (C (opt2 t)) ≤ slotExcess t := by
    intro t c htc
    dsimp only [slotExcess]
    have hmem : (t, c) ∈ w.toFinset.filter (fun p ↦ p.1 = t) :=
      Finset.mem_filter.mpr ⟨(WarpingPath.mem_toFinset w _).mpr htc, rfl⟩
    have hle : sqEuclidDist (X 1 t) (C c) ≤
        ∑ p ∈ w.toFinset.filter (fun p ↦ p.1 = t), sqEuclidDist (X 1 t) (C p.2) :=
      Finset.single_le_sum (f := fun p : Fin (vattaniSeqLen g b M) × Fin (vattaniCenterCount g b) ↦
        sqEuclidDist (X 1 t) (C p.2)) (fun p _ ↦ sqEuclidDist_nonneg _ _) hmem
    linarith
  have hslot_nn : ∀ t : Fin (vattaniSeqLen g b M), 0 ≤ slotExcess t := by
    intro t
    obtain ⟨c, htc⟩ := w.exists_snd_mem t
    refine le_trans ?_ (hslot_ge t c htc)
    by_cases hce : c = opt2 t
    · rw [hce, sub_self]
    · have hlt := perturbed_nearest_center_sq_lt hb hM hM_big1 hcfg (seq2Tag hb hM1 t) c hce
      exact sub_nonneg.mpr (by simpa [X, opt2, C] using hlt.le)
  -- Unpack competitor comparison, upper bound, and half-block specifications!
  have hcomp := steal_excess_le_competitor_and_bound hb hM hM_big1 hcfg i hst
  have hhalves := stealBlock_halves_spec hb hM1 cfg' i hst
  set sp := splitPt g b M i (cfg' i)
  have hsp_b := splitPt_bounds (g := g) (b := b) (M := M) i (cfg' i)
  have hsp_geM : M ≤ sp := by omega
  have hsp_le : sp + M ≤ vattaniSeqLen g b M := by
    rw [vattaniSeqLen_eq]
    rw [vattaniBalLen2_eq] at hsp_b
    have h1 : (i.val + 1) * (301 * M) ≤ g * (301 * M) := Nat.mul_le_mul_right _ i.isLt
    nlinarith
  -- Pick `tj` with `(tj, j) ∈ w.toList` and split into 3 cases relative to `[sp - M, sp + M)`.
  obtain ⟨tj, htj⟩ := w.exists_fst_mem j
  by_cases hltL : tj.val < sp - M
  · -- Case B (`tj < sp - M`): all `M` slots in `B_- = [sp - M, sp)` must pair with `c ≥ j > jprev`!
    let Bminus : Finset (Fin (vattaniSeqLen g b M)) :=
      Finset.univ.filter fun t ↦ sp - M ≤ t.val ∧ t.val < sp
    have hBsub : Bminus ⊆ stealBlock g b M cfg' i := fun t ht ↦ by
      simp only [Bminus, stealBlock, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; omega
    have hBcard : Bminus.card = M := by
      have hc := card_filter_fin_Ico (m := vattaniSeqLen g b M) (sp - M) sp (by omega) (by omega)
      simpa [Bminus, show sp - (sp - M) = M by omega] using hc
    have hper : ∀ t ∈ Bminus,
        ((vattaniBeta - 2 * vattaniAlpha / (M : ℝ)) * vRad (i.val + 1)) ^ 2 ≤ slotExcess t := by
      intro t ht
      obtain ⟨ht1, ht2⟩ := (Finset.mem_filter.mp ht).2
      obtain ⟨c, htc⟩ := w.exists_snd_mem t
      have hcj : j.val ≤ c.val := warpingPath_snd_le_of_fst_lt w htj htc (by omega)
      obtain ⟨htag, hown⟩ := hhalves.1 t ht1 ht2
      have hne : c ≠ opt2 t := by
        intro heq
        have h1 : c.val = (opt2 t).val := congrArg Fin.val heq
        have h2 : (opt2 t).val = b + 2 * i.val := congrArg Fin.val hown
        dsimp only [j] at hcj; omega
      refine le_trans ?_ (hslot_ge t c htc)
      simp only [X, vattaniDBAInstance_one, sqEuclidDist_eq_norm_sq]
      by_cases hleft : isLeftStealState (cfg' i) = true
      · let pL : VattaniPt g :=
          if cfg' i = .S2 ∨ cfg' i = .S5 then VattaniPt.gadget i .Q
          else if cfg' i = .S4 then VattaniPt.gadget i .P
          else if h0 : i.val = 0 then .ptF
          else .gadget ⟨i.val - 1, by omega⟩ .A
        have hne_p : c ≠ fullOwner (vattaniStep cfg) (.vat pL) := by
          simpa [opt2, cfg', htag, pL] using hne
        have hsq := perturbed_nearest_center_sq_gap_vat hb hM hM_big1 hcfg pL c hne_p
        have hidx : pL.gadgetIdx = i.val + 1 := by
          rcases (isLeftStealState_eq_true_iff _).mp hleft with h | h | h <;> simp [pL, h]
        rw [hidx] at hsq
        simpa [htag, pL, opt2, C, X] using hsq
      · have hs3 : cfg' i = .S3 := by
          rcases (isStealState_eq_or (cfg' i)).mp hst with h | h
          · exact absurd h hleft
          · exact h
        let pPrev : VattaniPt g :=
          if h0 : i.val = 0 then .ptF else .gadget ⟨i.val - 1, by omega⟩ .A
        have htagP : seq2Tag hb hM1 t = .vat pPrev := by
          simpa [pPrev, hs3] using htag
        have hpPrev_idx : pPrev.gadgetIdx = i.val := by
          dsimp only [pPrev]; split_ifs with h0
          · simp [h0]
          · simp; omega
        let jc : Fin (2 * g + 1) := ⟨c.val - b, by
          have := lt_of_lt_of_eq c.isLt (vattaniCenterCount_eq g b); dsimp [j] at hcj; omega⟩
        have hceq : c = ⟨b + jc.val, by rw [vattaniCenterCount_eq]; omega⟩ :=
          Fin.ext (by dsimp [jc, j] at hcj ⊢; omega)
        have hjc_ge : i.val + 1 ≤ centerGadgetIdx jc := by
          rw [centerGadgetIdx_eq]; dsimp [jc, j] at hcj ⊢; omega
        have hrg := perturbed_rightward_center_gap hb hM hM_big1 hcfg pPrev jc
          (by rw [hpPrev_idx]; omega)
        have hlin : (vattaniBeta - 2 * vattaniAlpha / (M : ℝ)) * vRad (i.val + 1) ≤
            ‖pPrev.pos - C c‖ - ‖pPrev.pos - C (fullOwner cfg' (.vat pPrev))‖ := by
          rw [hceq]
          have hβ1 : vattaniBeta - 2 * vattaniAlpha / (M : ℝ) ≤ 8 / 10 := by
            have : vattaniBeta ≤ 8 / 10 := vattaniBeta_lt.le.trans (by norm_num)
            have : 0 ≤ 2 * vattaniAlpha / (M : ℝ) := by positivity
            linarith
          have hrad := vRad_mono hjc_ge
          have : (vattaniBeta - 2 * vattaniAlpha / (M : ℝ)) * vRad (i.val + 1) ≤
              (8 / 10 : ℝ) * vRad (centerGadgetIdx jc) :=
            mul_le_mul hβ1 hrad (vRad_pos _).le (by norm_num)
          exact this.trans hrg
        exact sq_le_sq_sub_sq (mul_nonneg hgap_pos.le (vRad_pos _).le) (norm_nonneg _)
          (by simpa [htagP, opt2] using hlin)
    calc sqEuclidDist pSteal.pos (C j) - sqEuclidDist pSteal.pos (C cFrom)
        ≤ 4 * vattaniAlpha ^ 2 * (vRad (i.val + 1)) ^ 2 := hcomp.2
      _ ≤ (M : ℝ) * ((vattaniBeta - 2 * vattaniAlpha / (M : ℝ)) * vRad (i.val + 1)) ^ 2 := by
          rw [mul_pow, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right hM_quad (sq_nonneg _)
      _ = ∑ _t ∈ Bminus, ((vattaniBeta - 2 * vattaniAlpha / (M : ℝ)) * vRad (i.val + 1)) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, hBcard]
      _ ≤ ∑ t ∈ Bminus, slotExcess t := Finset.sum_le_sum hper
      _ ≤ ∑ t ∈ stealBlock g b M cfg' i, slotExcess t :=
          Finset.sum_le_sum_of_subset_of_nonneg hBsub fun t _ _ ↦ hslot_nn t
  · by_cases hgeR : sp + M ≤ tj.val
    · -- Case C (`sp + M ≤ tj`): all `M` slots in `B_+ = [sp, sp + M)` pair with `c ≤ j < jnext`!
      let Bplus : Finset (Fin (vattaniSeqLen g b M)) :=
        Finset.univ.filter fun t ↦ sp ≤ t.val ∧ t.val < sp + M
      have hBsub : Bplus ⊆ stealBlock g b M cfg' i := fun t ht ↦ by
        simp only [Bplus, stealBlock, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; omega
      have hBcard : Bplus.card = M := by
        have hc := card_filter_fin_Ico (m := vattaniSeqLen g b M) sp (sp + M) (by omega) hsp_le
        simpa [Bplus] using hc
      have hper : ∀ t ∈ Bplus,
          ((vattaniBeta - 2 * vattaniAlpha / (M : ℝ)) * vRad (i.val + 1)) ^ 2 ≤ slotExcess t := by
        intro t ht
        obtain ⟨ht1, ht2⟩ := (Finset.mem_filter.mp ht).2
        obtain ⟨c, htc⟩ := w.exists_snd_mem t
        have hcj : c.val ≤ j.val := warpingPath_snd_le_of_fst_lt w htc htj (by omega)
        obtain ⟨htag, hown⟩ := hhalves.2 t ht1 ht2
        have hne : c ≠ opt2 t := by
          intro heq
          have h1 : c.val = (opt2 t).val := congrArg Fin.val heq
          have h2 : (opt2 t).val = b + (2 * i.val + 2) := congrArg Fin.val hown
          dsimp only [j] at hcj; omega
        refine le_trans ?_ (hslot_ge t c htc)
        simp only [X, vattaniDBAInstance_one, sqEuclidDist_eq_norm_sq]
        let pR : VattaniPt g :=
          if cfg' i = .S2 ∨ cfg' i = .S5 then VattaniPt.gadget i .A
          else if cfg' i = .S4 then VattaniPt.gadget i .Q
          else VattaniPt.gadget i .P
        have hne_p : c ≠ fullOwner (vattaniStep cfg) (.vat pR) := by
          simpa [opt2, cfg', htag, pR] using hne
        have hsq := perturbed_nearest_center_sq_gap_vat hb hM hM_big1 hcfg pR c hne_p
        have hidx : pR.gadgetIdx = i.val + 1 := by
          dsimp only [pR]; split_ifs <;> rfl
        rw [hidx] at hsq
        simpa [htag, pR, opt2, C, X] using hsq
      calc sqEuclidDist pSteal.pos (C j) - sqEuclidDist pSteal.pos (C cFrom)
          ≤ 4 * vattaniAlpha ^ 2 * (vRad (i.val + 1)) ^ 2 := hcomp.2
        _ ≤ (M : ℝ) * ((vattaniBeta - 2 * vattaniAlpha / (M : ℝ)) * vRad (i.val + 1)) ^ 2 := by
            rw [mul_pow, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right hM_quad (sq_nonneg _)
        _ = ∑ _t ∈ Bplus, ((vattaniBeta - 2 * vattaniAlpha / (M : ℝ)) * vRad (i.val + 1)) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul, hBcard]
        _ ≤ ∑ t ∈ Bplus, slotExcess t := Finset.sum_le_sum hper
        _ ≤ ∑ t ∈ stealBlock g b M cfg' i, slotExcess t :=
            Finset.sum_le_sum_of_subset_of_nonneg hBsub fun t _ _ ↦ hslot_nn t
    · -- Case A (`tj ∈ stealBlock i`): single slot `tj` already pays `≥ excess(pSteal)`!
      have htj_mem : tj ∈ stealBlock g b M cfg' i :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩
      have hsingle := Finset.single_le_sum (fun t _ ↦ hslot_nn t) htj_mem
      refine le_trans ?_ ((hslot_ge tj j htj).trans hsingle)
      by_cases hlt_sp : tj.val < sp
      · obtain ⟨htag, hown⟩ := hhalves.1 tj (by omega) hlt_sp
        simp only [X, vattaniDBAInstance_one, htag, DBAPointTag.pos_vat, show opt2 tj = _ from hown]
        by_cases hleft : isLeftStealState (cfg' i) = true
        · have heq : (if cfg' i = .S2 ∨ cfg' i = .S5 then VattaniPt.gadget i .Q
              else if cfg' i = .S4 then VattaniPt.gadget i .P
              else if _h0 : i.val = 0 then .ptF else .gadget ⟨i.val - 1, by omega⟩ .A) = pSteal :=
            by rcases (isLeftStealState_eq_true_iff _).mp hleft with h | h | h <;> simp [h, pSteal]
          rw [heq]; simp [cFrom, hleft]
        · have hs3 : cfg' i = .S3 := by
            rcases (isStealState_eq_or (cfg' i)).mp hst with h | h
            · exact absurd h hleft
            · exact h
          have hcomp1 := hcomp.1
          change sqEuclidDist pSteal.pos (C j) - sqEuclidDist pSteal.pos (C cFrom) ≤ _ at hcomp1
          have hs3' : vattaniStep cfg i = .S3 := hs3
          simpa [hs3, hs3', pSteal, cFrom, cfg', j, C, X] using hcomp1
      · obtain ⟨htag, hown⟩ := hhalves.2 tj (by omega) (by omega)
        simp only [X, vattaniDBAInstance_one, htag, DBAPointTag.pos_vat, show opt2 tj = _ from hown]
        by_cases hleft : isLeftStealState (cfg' i) = true
        · have hcomp1 := hcomp.1
          have hleft' : isLeftStealState (vattaniStep cfg i) = true := hleft
          have heq : (if cfg' i = .S2 ∨ cfg' i = .S5 then VattaniPt.gadget i .A
              else if cfg' i = .S4 then VattaniPt.gadget i .Q
              else VattaniPt.gadget i .P) =
              (if cfg' i = .S2 ∨ cfg' i = .S5 then VattaniPt.gadget i .A
              else if cfg' i = .S4 then VattaniPt.gadget i .Q
              else if _h0 : i.val = 0 then .ptF else .gadget ⟨i.val - 1, by omega⟩ .A) := by
            rcases (isLeftStealState_eq_true_iff _).mp hleft with h | h | h <;> simp [h]
          rw [heq]
          simpa [cFrom, pSteal, hleft, hleft', cfg', j, C, X] using hcomp1
        · have hs3 : cfg' i = .S3 := by
            rcases (isStealState_eq_or (cfg' i)).mp hst with h | h
            · exact absurd h hleft
            · exact h
          simp [hs3, pSteal, cFrom]

/-- Single-gadget excess squared distance paid by the stolen copy of gadget `i`. -/
private noncomputable def stealExcessTerm {g b : ℕ} (C : PointSeq 2 (vattaniCenterCount g b))
    (cfg' : Fin g → GadgetState) (i : Fin g) : ℝ :=
  sqEuclidDist (VattaniPt.gadget i (stealGadgetPt (cfg' i))).pos
      (C ⟨b + (2 * i.val + 1), by rw [vattaniCenterCount_eq]; omega⟩) -
    sqEuclidDist (VattaniPt.gadget i (stealGadgetPt (cfg' i))).pos
      (C (if isLeftStealState (cfg' i) = true then
            ⟨b + 2 * i.val, by rw [vattaniCenterCount_eq]; omega⟩
          else ⟨b + (2 * i.val + 2), by rw [vattaniCenterCount_eq]; omega⟩))

/-- Exact excess cost of `vattaniDBAAssign cfg'` on `γ₂` relative to the nearest-center baseline. -/
private theorem vattaniDBAAssign_seq2_excess {g b M : ℕ} (hb : 1 ≤ b) (hM : 1 ≤ M)
    (cfg cfg' : Fin g → GadgetState) :
    let X := vattaniDBAInstance g b M hb hM
    let C := meanSeq X (vattaniDBAAssign hb hM cfg)
    let opt2 : Fin (vattaniSeqLen g b M) → Fin (vattaniCenterCount g b) :=
      fun t ↦ fullOwner cfg' (seq2Tag hb hM t)
    let stealIdx : Finset (Fin g) := Finset.univ.filter fun i ↦ isStealState (cfg' i) = true
    warpingCost (X 1) C (vattaniDBAAssign hb hM cfg' 1) -
      ∑ t : Fin (vattaniSeqLen g b M), sqEuclidDist (X 1 t) (C (opt2 t)) =
      ∑ i ∈ stealIdx, stealExcessTerm C cfg' i := by
  intro X C opt2 stealIdx
  have hwc : warpingCost (X 1) C (vattaniDBAAssign hb hM cfg' 1) =
      ∑ t : Fin (vattaniSeqLen g b M), sqEuclidDist (X 1 t) (C (seq2Owner hb hM cfg' t)) :=
    warpingCost_vattaniDBAAssign_one hb hM cfg' (X 1) C
  rw [hwc, ← Finset.sum_sub_distrib]
  let f : Fin g → Fin (vattaniSeqLen g b M) :=
    fun i ↦ ⟨stealSlot g b M i (cfg' i), stealSlot_lt hM i (cfg' i)⟩
  have hf_inj : Function.Injective f := fun i₁ i₂ h ↦
    stealSlot_injective hM cfg' (congrArg Fin.val h)
  have hzero : ∀ t : Fin (vattaniSeqLen g b M), t ∉ stealIdx.image f →
      sqEuclidDist (X 1 t) (C (seq2Owner hb hM cfg' t)) -
        sqEuclidDist (X 1 t) (C (opt2 t)) = 0 := by
    intro t ht
    have heq : seq2Owner hb hM cfg' t = opt2 t := by
      by_contra hne
      obtain ⟨i, hi, hst⟩ := (seq2Owner_eq_fullOwner_iff hb hM cfg' t).mp hne
      apply ht
      exact Finset.mem_image.mpr
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst⟩, Fin.ext hi.symm⟩
    rw [heq, sub_self]
  rw [← Finset.sum_subset (Finset.subset_univ (stealIdx.image f)) (fun t _ ht ↦ hzero t ht),
    Finset.sum_image (fun i₁ _ i₂ _ h ↦ hf_inj h)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hst : isStealState (cfg' i) = true := (Finset.mem_filter.mp hi).2
  have hown := seq2Owner_stealSlot_eq hb hM cfg' i hst
  have htag := seq2Tag_stealSlot hb hM i hst
  have hlo := localOwner_stealGadgetPt (cfg' i) hst
  have hopt : opt2 (f i) = if isLeftStealState (cfg' i) = true then
      ⟨b + 2 * i.val, by rw [vattaniCenterCount_eq]; omega⟩
    else ⟨b + (2 * i.val + 2), by rw [vattaniCenterCount_eq]; omega⟩ := by
    dsimp only [opt2, f]; rw [htag]
    refine Fin.ext ?_
    simp only [fullOwner_vat, cfgOwner_gadget_val', hlo]
    by_cases hleft : isLeftStealState (cfg' i) = true <;> simp [hleft]
  have hpos : X 1 (f i) = (VattaniPt.gadget i (stealGadgetPt (cfg' i))).pos := by
    simp [X, f, htag]
  rw [hpos, hown, hopt, stealExcessTerm]

/-- **Theorem `thm:assignopt`** (`main.tex:471-473`): for `M > 4 α / β + 4 α² / β²` and every
valid configuration `cfg`, `vattaniDBAAssign (vattaniStep cfg)` is an optimal DBA assignment map
for the planar instance `vattaniDBAInstance g b M` and the current DBA center sequence
`meanSeq X (vattaniDBAAssign cfg)`. -/
theorem vattani_dba_assignment_optimal {g b M : ℕ} (hb : 1 ≤ b) (hM : 2 ≤ M)
    (hM_big : 4 * vattaniAlpha / vattaniBeta + 4 * vattaniAlpha ^ 2 / vattaniBeta ^ 2 < (M : ℝ))
    {cfg : Fin g → GadgetState} (hcfg : IsValidConfig cfg) :
    IsOptimalAssignment (vattaniDBAInstance g b M hb (by omega))
      (meanSeq (vattaniDBAInstance g b M hb (by omega)) (vattaniDBAAssign hb (by omega) cfg))
      (vattaniDBAAssign hb (by omega) (vattaniStep cfg)) := by
  have hM1 : 1 ≤ M := by omega
  obtain ⟨hM_big1, _⟩ := vattani_M_big_bounds hM1 hM_big
  let X := vattaniDBAInstance g b M hb hM1
  let C := meanSeq X (vattaniDBAAssign hb hM1 cfg)
  let cfg' := vattaniStep cfg
  rw [isOptimalAssignment_iff]
  intro q
  rw [isOptimalWarpingPath_iff]
  intro w
  fin_cases q
  · -- Sequence `γ₁`: every point is assigned to its unique nearest center!
    change warpingCost (X 0) C (vattaniDBAAssign hb hM1 cfg' 0) ≤ warpingCost (X 0) C w
    have hwc0 : warpingCost (X 0) C (vattaniDBAAssign hb hM1 cfg' 0) =
        ∑ t : Fin (vattaniSeqLen g b M),
          sqEuclidDist (X 0 t) (C (fullOwner cfg' (seq1Tag hM1 t))) :=
      warpingCost_vattaniDBAAssign_zero hb hM1 cfg' (X 0) C
    rw [hwc0, warpingCost_eq_sum_by_fst]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    obtain ⟨c, htc⟩ := w.exists_snd_mem t
    have hmem : (t, c) ∈ w.toFinset.filter (fun p ↦ p.1 = t) :=
      Finset.mem_filter.mpr ⟨(WarpingPath.mem_toFinset w _).mpr htc, rfl⟩
    have hle_sum : sqEuclidDist (X 0 t) (C c) ≤
        ∑ p ∈ w.toFinset.filter (fun p ↦ p.1 = t), sqEuclidDist (X 0 t) (C p.2) :=
      Finset.single_le_sum (f := fun p : Fin (vattaniSeqLen g b M) × Fin (vattaniCenterCount g b) ↦
        sqEuclidDist (X 0 t) (C p.2)) (fun _ _ ↦ sqEuclidDist_nonneg _ _) hmem
    refine le_trans ?_ hle_sum
    by_cases hce : c = fullOwner cfg' (seq1Tag hM1 t)
    · rw [hce]
    · have hlt := perturbed_nearest_center_sq_lt hb hM hM_big1 hcfg (seq1Tag hM1 t) c hce
      simpa [X, C, cfg'] using hlt.le
  · -- Sequence `γ₂`: sum the disjoint `stealBlock` lower bounds!
    change warpingCost (X 1) C (vattaniDBAAssign hb hM1 cfg' 1) ≤ warpingCost (X 1) C w
    let opt2 : Fin (vattaniSeqLen g b M) → Fin (vattaniCenterCount g b) :=
      fun t ↦ fullOwner cfg' (seq2Tag hb hM1 t)
    let slotExcess : Fin (vattaniSeqLen g b M) → ℝ := fun t ↦
      (∑ p ∈ w.toFinset.filter (fun p ↦ p.1 = t), sqEuclidDist (X 1 t) (C p.2)) -
        sqEuclidDist (X 1 t) (C (opt2 t))
    let stealIdx : Finset (Fin g) := Finset.univ.filter fun i ↦ isStealState (cfg' i) = true
    have hslot_nn : ∀ t : Fin (vattaniSeqLen g b M), 0 ≤ slotExcess t := by
      intro t
      obtain ⟨c, htc⟩ := w.exists_snd_mem t
      have hmem : (t, c) ∈ w.toFinset.filter (fun p ↦ p.1 = t) :=
        Finset.mem_filter.mpr ⟨(WarpingPath.mem_toFinset w _).mpr htc, rfl⟩
      have hle_sum : sqEuclidDist (X 1 t) (C c) ≤
          ∑ p ∈ w.toFinset.filter (fun p ↦ p.1 = t), sqEuclidDist (X 1 t) (C p.2) :=
        Finset.single_le_sum
          (f := fun p : Fin (vattaniSeqLen g b M) × Fin (vattaniCenterCount g b) ↦
            sqEuclidDist (X 1 t) (C p.2)) (fun _ _ ↦ sqEuclidDist_nonneg _ _) hmem
      have hopt : sqEuclidDist (X 1 t) (C (opt2 t)) ≤ sqEuclidDist (X 1 t) (C c) := by
        by_cases hce : c = opt2 t
        · rw [hce]
        · have hlt := perturbed_nearest_center_sq_lt hb hM hM_big1 hcfg (seq2Tag hb hM1 t) c hce
          simpa [X, C, opt2, cfg'] using hlt.le
      dsimp only [slotExcess]; linarith
    have hex_pi := vattaniDBAAssign_seq2_excess hb hM1 cfg cfg'
    have hex_w : warpingCost (X 1) C w -
        ∑ t : Fin (vattaniSeqLen g b M), sqEuclidDist (X 1 t) (C (opt2 t)) =
        ∑ t : Fin (vattaniSeqLen g b M), slotExcess t := by
      rw [warpingCost_eq_sum_by_fst, ← Finset.sum_sub_distrib]
    have hdisj : Set.PairwiseDisjoint (↑stealIdx : Set (Fin g)) (stealBlock g b M cfg') :=
      fun _ _ _ _ hne ↦ stealBlock_disjoint cfg' hne
    have hge : warpingCost (X 1) C (vattaniDBAAssign hb hM1 cfg' 1) -
        ∑ t : Fin (vattaniSeqLen g b M), sqEuclidDist (X 1 t) (C (opt2 t)) ≤
        warpingCost (X 1) C w -
        ∑ t : Fin (vattaniSeqLen g b M), sqEuclidDist (X 1 t) (C (opt2 t)) := by
      rw [hex_pi, hex_w]
      calc ∑ i ∈ stealIdx, stealExcessTerm C cfg' i
          ≤ ∑ i ∈ stealIdx, ∑ t ∈ stealBlock g b M cfg' i, slotExcess t :=
            Finset.sum_le_sum fun i hi ↦
              stealBlock_excess_ge hb hM hM_big hcfg i (Finset.mem_filter.mp hi).2 w
        _ = ∑ t ∈ stealIdx.biUnion (stealBlock g b M cfg'), slotExcess t :=
            (Finset.sum_biUnion hdisj).symm
        _ ≤ ∑ t : Fin (vattaniSeqLen g b M), slotExcess t :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun t _ _ ↦ hslot_nn t
    linarith

/-! ### Part 3: Strict Objective Decrease on Every Non-Fixed Step -/

/-- Whenever `vattaniStep cfg ≠ cfg` for a valid configuration `cfg`, some gadget either changes a
`γ₁`-point owner (`B`, `C`, or `D`) or changes `P`'s owner while landing in a state `≠ S3`. -/
private theorem exists_owner_change_of_vattaniStep_ne {g : ℕ} {cfg : Fin g → GadgetState}
    (hcfg : IsValidConfig cfg) (hne : vattaniStep cfg ≠ cfg) :
    (∃ (i : Fin g) (pt : GadgetPt), (pt = .B ∨ pt = .C ∨ pt = .D) ∧
      localOwner (cfg i) pt ≠ localOwner (vattaniStep cfg i) pt) ∨
    (∃ i : Fin g, vattaniStep cfg i ≠ .S3 ∧
      localOwner (cfg i) .P ≠ localOwner (vattaniStep cfg i) .P) := by
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin g, vattaniStep cfg i ≠ cfg i := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  cases hci : cfg i₀ with
  | S0 =>
    have hs1 : vattaniStep cfg i₀ = .S1 := by
      rw [vattaniStep_apply, hci] at hi₀ ⊢; split_ifs at hi₀ ⊢ <;> simp_all
    exact Or.inr ⟨i₀, by rw [hs1]; decide, by rw [hci, hs1]; decide⟩
  | S1 =>
    have hs2 : vattaniStep cfg i₀ = .S2 := by rw [vattaniStep_apply, hci]
    exact Or.inl ⟨i₀, .B, Or.inl rfl, by rw [hci, hs2]; decide⟩
  | S2 =>
    have hs3 : vattaniStep cfg i₀ = .S3 := by rw [vattaniStep_apply, hci]
    exact Or.inl ⟨i₀, .C, Or.inr (Or.inl rfl), by rw [hci, hs3]; decide⟩
  | S3 =>
    have hs4 : vattaniStep cfg i₀ = .S4 := by
      rw [vattaniStep_apply, hci] at hi₀ ⊢; split_ifs at hi₀ ⊢ <;> simp_all
    exact Or.inr ⟨i₀, by rw [hs4]; decide, by rw [hci, hs4]; decide⟩
  | S4 =>
    have hs5 : vattaniStep cfg i₀ = .S5 := by rw [vattaniStep_apply, hci]
    exact Or.inl ⟨i₀, .D, Or.inr (Or.inr rfl), by rw [hci, hs5]; decide⟩
  | S5 =>
    have hs67 : vattaniStep cfg i₀ = .S6 ∨ vattaniStep cfg i₀ = .S7 := by
      rw [vattaniStep_apply, hci]; split_ifs <;> simp
    rcases hs67 with h6 | h7
    · exact Or.inr ⟨i₀, by rw [h6]; decide, by rw [hci, h6]; decide⟩
    · exact Or.inr ⟨i₀, by rw [h7]; decide, by rw [hci, h7]; decide⟩
  | S6 =>
    exfalso; apply hi₀; rw [vattaniStep_apply, hci]
  | S7 =>
    have hlt : i₀.val + 1 < g := by
      by_contra hge
      exact (hcfg.last_ne i₀ (by omega)).1 hci
    let i₁ : Fin g := ⟨i₀.val + 1, hlt⟩
    rcases (hcfg.adj i₀ hlt).1.mp hci with h1 | h4
    · have hs2 : vattaniStep cfg i₁ = .S2 := by rw [vattaniStep_apply, h1]
      exact Or.inl ⟨i₁, .B, Or.inl rfl, by rw [h1, hs2]; decide⟩
    · have hs5 : vattaniStep cfg i₁ = .S5 := by rw [vattaniStep_apply, h4]
      exact Or.inl ⟨i₁, .D, Or.inr (Or.inr rfl), by rw [h4, hs5]; decide⟩
  | S8 =>
    have hlt : i₀.val + 1 < g := by
      by_contra hge
      exact (hcfg.last_ne i₀ (by omega)).2 hci
    let i₁ : Fin g := ⟨i₀.val + 1, hlt⟩
    rcases (hcfg.adj i₀ hlt).2.mp hci with h2 | h5
    · have hs3 : vattaniStep cfg i₁ = .S3 := by rw [vattaniStep_apply, h2]
      exact Or.inl ⟨i₁, .C, Or.inr (Or.inl rfl), by rw [h2, hs3]; decide⟩
    · have hs67 : vattaniStep cfg i₁ = .S6 ∨ vattaniStep cfg i₁ = .S7 := by
        rw [vattaniStep_apply, h5]; split_ifs <;> simp
      rcases hs67 with h6 | h7
      · exact Or.inr ⟨i₁, by rw [h6]; decide, by rw [h5, h6]; decide⟩
      · exact Or.inr ⟨i₁, by rw [h7]; decide, by rw [h5, h7]; decide⟩

/-- Strict total-warping-distance decrease whenever `vattaniStep cfg ≠ cfg`. -/
theorem vattani_dba_strict_decrease {g b M : ℕ} (hb : 1 ≤ b) (hM : 2 ≤ M)
    (hM_big : 4 * vattaniAlpha / vattaniBeta + 4 * vattaniAlpha ^ 2 / vattaniBeta ^ 2 < (M : ℝ))
    {cfg : Fin g → GadgetState} (hcfg : IsValidConfig cfg) (hne : vattaniStep cfg ≠ cfg) :
    let X := vattaniDBAInstance g b M hb (by omega)
    let π := vattaniDBAAssign hb (by omega) cfg
    let π' := vattaniDBAAssign hb (by omega) (vattaniStep cfg)
    totalWarpingDist X π' (meanSeq X π) < totalWarpingDist X π (meanSeq X π) := by
  intro X π π'
  have hM1 : 1 ≤ M := by omega
  obtain ⟨hM_big1, _⟩ := vattani_M_big_bounds hM1 hM_big
  let C := meanSeq X π
  let cfg' := vattaniStep cfg
  have hopt := vattani_dba_assignment_optimal hb hM hM_big hcfg
  have hle0 : warpingCost (X 0) C (π' 0) ≤ warpingCost (X 0) C (π 0) :=
    isOptimalWarpingPath_iff.mp (isOptimalAssignment_iff.mp hopt 0) (π 0)
  have hle1 : warpingCost (X 1) C (π' 1) ≤ warpingCost (X 1) C (π 1) :=
    isOptimalWarpingPath_iff.mp (isOptimalAssignment_iff.mp hopt 1) (π 1)
  have hstrict_gap : ∀ (tag : DBAPointTag g b) (c : Fin (vattaniCenterCount g b)),
      c ≠ fullOwner cfg' tag →
        sqEuclidDist tag.pos (C (fullOwner cfg' tag)) < sqEuclidDist tag.pos (C c) := fun tag c hc ↦
    perturbed_nearest_center_sq_lt hb hM hM_big1 hcfg tag c hc
  rw [totalWarpingDist_eq_sum, Fin.sum_univ_two, totalWarpingDist_eq_sum, Fin.sum_univ_two]
  rcases exists_owner_change_of_vattaniStep_ne hcfg hne with ⟨i₀, pt, hpt, hlo_ne⟩ |
    ⟨i₀, hneS3, hlo_ne⟩
  · -- Case 1: `γ₁` strictly decreases at a copy of `(i₀, pt)` (`pt ∈ {B, C, D}`).
    have hlt0 : warpingCost (X 0) C (π' 0) < warpingCost (X 0) C (π 0) := by
      have hw1 : warpingCost (X 0) C (π' 0) =
          ∑ t : Fin (vattaniSeqLen g b M),
            sqEuclidDist (X 0 t) (C (fullOwner cfg' (seq1Tag hM1 t))) :=
        warpingCost_vattaniDBAAssign_zero hb hM1 cfg' (X 0) C
      have hw0 : warpingCost (X 0) C (π 0) =
          ∑ t : Fin (vattaniSeqLen g b M),
            sqEuclidDist (X 0 t) (C (fullOwner cfg (seq1Tag hM1 t))) :=
        warpingCost_vattaniDBAAssign_zero hb hM1 cfg (X 0) C
      rw [hw1, hw0]
      have hcard := card_seq1Tag_eq (g := g) (b := b) hM1 (.vat (.gadget i₀ pt))
      have hpos_cnt : 0 < seq1Count g b M (.vat (.gadget i₀ pt)) :=
        seq1Count_pos_of_BCD hM1 i₀ hpt
      obtain ⟨t₀, ht₀⟩ := Finset.card_pos.mp (hcard.symm ▸ hpos_cnt)
      have htag0 : seq1Tag hM1 t₀ = .vat (.gadget i₀ pt) := (Finset.mem_filter.mp ht₀).2
      refine Finset.sum_lt_sum (fun t _ ↦ ?_) ⟨t₀, Finset.mem_univ _, ?_⟩
      · by_cases heq : fullOwner cfg (seq1Tag hM1 t) = fullOwner cfg' (seq1Tag hM1 t)
        · rw [heq]
        · exact (hstrict_gap (seq1Tag hM1 t) _ heq).le
      · have hne_own : fullOwner cfg (seq1Tag hM1 t₀) ≠ fullOwner cfg' (seq1Tag hM1 t₀) := by
          rw [htag0]; intro heq
          have hv := congrArg Fin.val heq
          simp only [fullOwner_vat, cfgOwner_gadget_val', cfg'] at hv
          exact hlo_ne (Fin.ext (by omega))
        simpa [X] using hstrict_gap (seq1Tag hM1 t₀) _ hne_own
    linarith
  · -- Case 2: `γ₂` strictly decreases at slot `tP := base + i₀ * (301 * M) + 1` (offset `1`),
    -- which is never stolen under `cfg` and lies outside `stealIdx.biUnion (stealBlock cfg')`!
    have hlt1 : warpingCost (X 1) C (π' 1) < warpingCost (X 1) C (π 1) := by
      let opt2 : Fin (vattaniSeqLen g b M) → Fin (vattaniCenterCount g b) :=
        fun t ↦ fullOwner cfg' (seq2Tag hb hM1 t)
      let slotExcess : Fin (vattaniSeqLen g b M) → ℝ := fun t ↦
        (∑ p ∈ (π 1).toFinset.filter (fun p ↦ p.1 = t), sqEuclidDist (X 1 t) (C p.2)) -
          sqEuclidDist (X 1 t) (C (opt2 t))
      let stealIdx : Finset (Fin g) := Finset.univ.filter fun i ↦ isStealState (cfg' i) = true
      have hslot_eq : ∀ t : Fin (vattaniSeqLen g b M),
          slotExcess t = sqEuclidDist (X 1 t) (C (seq2Owner hb hM1 cfg t)) -
            sqEuclidDist (X 1 t) (C (opt2 t)) := by
        intro t
        have hfilt : (π 1).toFinset.filter (fun p ↦ p.1 = t) = {(t, seq2Owner hb hM1 cfg t)} := by
          ext ⟨t', c'⟩
          simp only [π, Finset.mem_filter, WarpingPath.mem_toFinset,
            mem_vattaniDBAAssign_one_iff, Finset.mem_singleton, Prod.mk.injEq]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h2 ▸ h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h1 ▸ h2, h1⟩⟩
        simp only [slotExcess, hfilt, Finset.sum_singleton]
      have hslot_nn : ∀ t : Fin (vattaniSeqLen g b M), 0 ≤ slotExcess t := by
        intro t; rw [hslot_eq t]
        by_cases heq : seq2Owner hb hM1 cfg t = opt2 t
        · rw [heq, sub_self]
        · exact sub_nonneg.mpr (by simpa [X] using (hstrict_gap (seq2Tag hb hM1 t) _ heq).le)
      let tP_val := vattaniBalLen2 g b M + 2500 * M + i₀.val * (301 * M) + 1
      have htP_lt : tP_val < vattaniSeqLen g b M := by
        dsimp only [tP_val]; rw [vattaniSeqLen_eq, vattaniBalLen2_eq]
        have h1 : (i₀.val + 1) * (301 * M) ≤ g * (301 * M) := Nat.mul_le_mul_right _ i₀.isLt
        nlinarith
      let tP : Fin (vattaniSeqLen g b M) := ⟨tP_val, htP_lt⟩
      have htagP : seq2Tag hb hM1 tP = .vat (.gadget i₀ .P) := by
        rw [seq2Tag_gadget_offset hb hM1 i₀ (r := 1) (by omega) tP rfl]
        simp only [show (1 : ℕ) < 100 * M by omega, ↓reduceIte]
      have htP_not_stolen : seq2Owner hb hM1 cfg tP = fullOwner cfg (seq2Tag hb hM1 tP) := by
        by_contra hne_s
        obtain ⟨i, hi, hst⟩ := (seq2Owner_eq_fullOwner_iff hb hM1 cfg tP).mp hne_s
        dsimp only [tP, tP_val] at hi; rw [stealSlot_eq] at hi
        have hoff := stealOffset_lt hM1 (cfg i)
        have hmul : i.val = i₀.val := by
          rcases lt_trichotomy i.val i₀.val with h | h | h
          · have : (i.val + 1) * (301 * M) ≤ i₀.val * (301 * M) := Nat.mul_le_mul_right _ h
            nlinarith
          · exact h
          · have : (i₀.val + 1) * (301 * M) ≤ i.val * (301 * M) := Nat.mul_le_mul_right _ h
            nlinarith
        rw [hmul] at hi
        have hoff1 : stealOffset M (cfg i) = 1 := by omega
        exact stealOffset_ne_one hM (cfg i) hoff1
      have hslot_tP_pos : 0 < slotExcess tP := by
        rw [hslot_eq tP, htP_not_stolen]
        have hne_own : fullOwner cfg (seq2Tag hb hM1 tP) ≠ opt2 tP := by
          dsimp only [opt2]; rw [htagP]; intro heq
          have hv := congrArg Fin.val heq
          simp only [fullOwner_vat, cfgOwner_gadget_val', cfg'] at hv
          exact hlo_ne (Fin.ext (by omega))
        exact sub_pos.mpr (by simpa [X] using hstrict_gap (seq2Tag hb hM1 tP) _ hne_own)
      have htP_not_mem : tP ∉ stealIdx.biUnion (stealBlock g b M cfg') := by
        intro hmem
        obtain ⟨i, hi, htb⟩ := Finset.mem_biUnion.mp hmem
        have hst_i : isStealState (cfg' i) = true := (Finset.mem_filter.mp hi).2
        obtain ⟨hb1, hb2⟩ := (Finset.mem_filter.mp htb).2
        dsimp only [tP, tP_val] at hb1 hb2
        have hsb := splitPt_bounds (g := g) (b := b) (M := M) i (cfg' i)
        rcases lt_trichotomy i.val i₀.val with hlt | heq | hgt
        · have hmul := Nat.mul_le_mul_right (301 * M) hlt
          rw [Nat.succ_mul] at hmul; omega
        · have hii : i = i₀ := Fin.ext heq
          subst hii
          rcases (isStealState_eq_true_iff (cfg' i)).mp hst_i with hci | hci | hci | hci
          · simp only [hci, splitPt] at hb1; omega
          · exact absurd hci hneS3
          · simp only [hci, splitPt] at hb1; omega
          · simp only [hci, splitPt] at hb1; omega
        · have hmul := Nat.mul_le_mul_right (301 * M) hgt
          rw [Nat.succ_mul] at hmul; omega
      have hdisj : Set.PairwiseDisjoint (↑stealIdx : Set (Fin g)) (stealBlock g b M cfg') :=
        fun _ _ _ _ hne' ↦ stealBlock_disjoint cfg' hne'
      have hex_pi := vattaniDBAAssign_seq2_excess hb hM1 cfg cfg'
      have hex_w : warpingCost (X 1) C (π 1) -
          ∑ t : Fin (vattaniSeqLen g b M), sqEuclidDist (X 1 t) (C (opt2 t)) =
          ∑ t : Fin (vattaniSeqLen g b M), slotExcess t := by
        rw [warpingCost_eq_sum_by_fst, ← Finset.sum_sub_distrib]
      have hsub_ins : insert tP (stealIdx.biUnion (stealBlock g b M cfg')) ⊆ Finset.univ :=
        Finset.subset_univ _
      have hlt_ex : warpingCost (X 1) C (π' 1) -
          ∑ t : Fin (vattaniSeqLen g b M), sqEuclidDist (X 1 t) (C (opt2 t)) <
          warpingCost (X 1) C (π 1) -
          ∑ t : Fin (vattaniSeqLen g b M), sqEuclidDist (X 1 t) (C (opt2 t)) := by
        rw [hex_pi, hex_w]
        calc ∑ i ∈ stealIdx, stealExcessTerm C cfg' i
            ≤ ∑ i ∈ stealIdx, ∑ t ∈ stealBlock g b M cfg' i, slotExcess t :=
              Finset.sum_le_sum fun i hi ↦
                stealBlock_excess_ge hb hM hM_big hcfg i (Finset.mem_filter.mp hi).2 (π 1)
          _ = ∑ t ∈ stealIdx.biUnion (stealBlock g b M cfg'), slotExcess t :=
              (Finset.sum_biUnion hdisj).symm
          _ < slotExcess tP + ∑ t ∈ stealIdx.biUnion (stealBlock g b M cfg'), slotExcess t := by
              linarith
          _ = ∑ t ∈ insert tP (stealIdx.biUnion (stealBlock g b M cfg')), slotExcess t :=
              (Finset.sum_insert htP_not_mem).symm
          _ ≤ ∑ t : Fin (vattaniSeqLen g b M), slotExcess t :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_ins fun t _ _ ↦ hslot_nn t
      linarith
    linarith

/-! ### Part 4: Theorem `thm:lowerbound` (`main.tex:528-530`) and Ground Witness -/

/-- Explicit universal integer scaling factor `M = 2 * 10^21 > 4 α / β + 4 α² / β²`. -/
def vattaniScaleM : ℕ :=
  2 * 10 ^ 21

private theorem vattaniScaleM_spec :
    2 ≤ vattaniScaleM ∧
      4 * vattaniAlpha / vattaniBeta + 4 * vattaniAlpha ^ 2 / vattaniBeta ^ 2 <
        (vattaniScaleM : ℝ) := by
  unfold vattaniScaleM
  rw [vattaniAlpha_eq, vattaniBeta_eq]
  constructor
  · norm_num
  · norm_num

private theorem cast_dbaRun {d n m k₁ k₂ T : ℕ} (h : k₁ = k₂)
    {X : PointSeqInstance d n m} (r : DBARun X k₁ T)
    (hirr : ∀ t, (r.assign t).IsIrredundant) (hconv : r.IsConverged) :
    ∃ r' : DBARun X k₂ T, (∀ t, (r'.assign t).IsIrredundant) ∧ r'.IsConverged := by
  subst h
  exact ⟨r, hirr, hconv⟩

/-- **Theorem `thm:lowerbound`** (`main.tex:528-530`): there exist universal positive constants
`c₁, c₂ > 0` such that for every `k ≥ 4`, there is a planar (`d = 2`) two-sequence (`n = 2`)
DBA instance `X` of length `m` satisfying `c₁ * k ≤ m ≤ c₂ * k` and a converged, irredundant DBA
run on `X` performing `T ≥ 2 ^ (k / 2)` iterations. -/
theorem dba_exponential_lower_bound :
    ∃ (c₁ c₂ : ℕ), 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ k : ℕ, 4 ≤ k →
        ∃ (m : ℕ) (X : PointSeqInstance 2 2 m) (T : ℕ) (run : DBARun X k T),
          c₁ * k ≤ m ∧ m ≤ c₂ * k ∧
          2 ^ (k / 2) ≤ T ∧
          (∀ t, (run.assign t).IsIrredundant) ∧
          run.IsConverged := by
  refine ⟨6000 * vattaniScaleM, 20000 * vattaniScaleM, by unfold vattaniScaleM; omega,
    by unfold vattaniScaleM; omega, ?_⟩
  intro k hk
  let g : ℕ := (k - 2) / 2
  let b : ℕ := k - (2 * g + 1)
  have hg : 1 ≤ g := by omega
  have hb : 1 ≤ b := by omega
  have hb_le : b ≤ 2 := by omega
  have hck : vattaniCenterCount g b = k := by rw [vattaniCenterCount_eq]; omega
  obtain ⟨hM2, hMbig⟩ := vattaniScaleM_spec
  have hM1 : 1 ≤ vattaniScaleM := by omega
  let m : ℕ := vattaniSeqLen g b vattaniScaleM
  let X : PointSeqInstance 2 2 m := vattaniDBAInstance g b vattaniScaleM hb hM1
  let T : ℕ := 2 ^ (g + 3) - 10
  let rawRun : DBARun X (vattaniCenterCount g b) T :=
    { assign := fun t ↦ vattaniDBAAssign hb hM1 (expectedCfg g t.val)
      optimal_step := fun j ↦ by
        have hstep := vattaniStep_expectedCfg g j.val
        have hval := isValidConfig_expectedCfg g j.val
        simpa [hstep] using vattani_dba_assignment_optimal hb hM2 hMbig hval
      strict_decrease := fun j ↦ by
        have hstep := vattaniStep_expectedCfg g j.val
        have hval := isValidConfig_expectedCfg g j.val
        have hne := vattaniStep_ne_self_of_lt hg j.isLt
        simpa [hstep] using vattani_dba_strict_decrease hb hM2 hMbig hval hne }
  have hirr : ∀ t : Fin (T + 1), (rawRun.assign t).IsIrredundant := fun t ↦
    vattaniDBAAssign_isIrredundant hb hM1 (expectedCfg g t.val)
  have hconv : rawRun.IsConverged := by
    rw [DBARun.isConverged_iff]
    have hval := isValidConfig_expectedCfg g T
    have hfix : vattaniStep (expectedCfg g T) = expectedCfg g T := by
      rw [expectedCfg_converged g, vattaniStep_finalCfg]
    simpa [rawRun, hfix] using vattani_dba_assignment_optimal hb hM2 hMbig hval
  -- Cast `vattaniCenterCount g b` to `k` via `cast_dbaRun`.
  obtain ⟨run, hrun_irr, hrun_conv⟩ := cast_dbaRun hck rawRun hirr hconv
  refine ⟨m, X, T, run, ?_, ?_, ?_, hrun_irr, hrun_conv⟩
  · -- `6000 * M * k ≤ m`
    dsimp only [m]; rw [vattaniSeqLen_eq]
    have h5g : k ≤ 5 * g := by omega
    have hmul : 6000 * vattaniScaleM * k ≤ 6000 * vattaniScaleM * (5 * g) :=
      Nat.mul_le_mul_left _ h5g
    have hmul2 : 6000 * vattaniScaleM * (5 * g) = 30000 * vattaniScaleM * g := by ring
    have hmul3 : 30000 * vattaniScaleM * g ≤ 32200 * vattaniScaleM * g := by
      exact Nat.mul_le_mul_right g (by omega)
    omega
  · -- `m ≤ 20000 * M * k`
    dsimp only [m]; rw [vattaniSeqLen_eq]
    have h2g : 2 * g ≤ k := by omega
    have hmul1 : 32200 * vattaniScaleM * g = 16100 * vattaniScaleM * (2 * g) := by ring
    have hmul2 : 16100 * vattaniScaleM * (2 * g) ≤ 16100 * vattaniScaleM * k :=
      Nat.mul_le_mul_left _ h2g
    have h4 : 2500 * vattaniScaleM + b ≤ 3900 * vattaniScaleM * k := by
      have : 4 ≤ k := hk
      have hMpos : 1 ≤ vattaniScaleM := hM1
      nlinarith
    have hsum : 16100 * vattaniScaleM * k + 3900 * vattaniScaleM * k =
        20000 * vattaniScaleM * k := by ring
    omega
  · -- `2 ^ (k / 2) ≤ 2 ^ (g + 3) - 10`
    dsimp only [T]
    have hk2 : k / 2 = g + 1 := by omega
    rw [hk2]
    have hpow : 2 ^ (g + 3) = 4 * 2 ^ (g + 1) := by
      rw [show g + 3 = (g + 1) + 2 by omega, pow_add]; ring
    have hge4 : 4 ≤ 2 ^ (g + 1) := by
      have := Nat.pow_le_pow_right (n := 2) (by norm_num) (show 2 ≤ g + 1 by omega)
      omega
    omega

/-- Unconditional ground witness instantiating `dba_exponential_lower_bound` at `k = 4`
(with `g = 1`, `b = 1`, and a converged irredundant planar two-sequence DBA run of `6 ≥ 4`
iterations). -/
theorem exists_nontrivial_lowerbound_dbaRun_k4 :
    ∃ (m : ℕ) (X : PointSeqInstance 2 2 m) (T : ℕ) (run : DBARun X 4 T),
      0 < m ∧ 4 ≤ T ∧ (∀ t, (run.assign t).IsIrredundant) ∧ run.IsConverged := by
  obtain ⟨c₁, _, hc₁, _, hlb⟩ := dba_exponential_lower_bound
  obtain ⟨m, X, T, run, hm_lo, _, hT, hirr, hconv⟩ := hlb 4 (by omega)
  exact ⟨m, X, T, run, by nlinarith, by norm_num at hT; exact hT, hirr, hconv⟩

end Papers.arxiv_2401_05841
