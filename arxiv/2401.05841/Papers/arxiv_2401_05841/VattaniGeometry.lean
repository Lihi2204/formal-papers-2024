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

public import Papers.arxiv_2401_05841.VattaniLocalGap

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact 2D Geometry of Vattani's Exponential `k`-Means Construction (`arXiv:2401.05841`)

This module combines the local exact-rational gap verification from `VattaniLocalGap.lean` with
global anchor bounds across all `g` gadgets `G_1, ..., G_g` and `G_0 = {F}` (`k = 2g + 1` centers
in `EuclideanSpace ℝ (Fin 2)`), proves that each Lloyd `k`-means iteration matches the
combinatorial automaton `vattaniStep` from `VattaniAutomaton.lean` (yielding `2^(g + 3) - 10`
iterations), and proves **Observation `obs:instanceprop`** (`main.tex:452-462`) with explicit
constants `α = 80` and `β = 5 * 10⁻⁹` independent of `i`, `p`, and `g`.

## Main definitions

* `cfgOwner`, `cfgCenter`, `vattaniWeightedCentroid`: cluster assignments and exact centroids.
* `vattaniAlpha`, `vattaniBeta`: explicit constants `α = 80` and `β = 5 * 10⁻⁹`.

## Main results

* `vattaniWeightedCentroid_eq_cfgCenter`: weighted cluster centroids match `cfgCenter`.
* `vattani_kmeans_step_sound`: every point's unique nearest center under `cfg` is its owner in
  `vattaniStep cfg`, with squared-distance gap at least `2 * 10⁻⁶ * r_i²`.
* `vattani_instance_prop_one`: Observation `obs:instanceprop` part 1 (`α = 80`).
* `vattani_instance_prop_two`: Observation `obs:instanceprop` part 2 (`β = 5 * 10⁻⁹`).
-/

public section

namespace Papers.arxiv_2401_05841

open scoped BigOperators

/-! ### Global Cluster Assignment and Exact Weighted Centroids -/

/-- The cluster owner `Fin (2 * g + 1)` of every point in `VattaniPt g` under configuration `cfg`.
Center `0` corresponds to `G_0 = {F}`; for `i : Fin g`, center `2 * i + 1` is `c_e(G_{i+1})` and
center `2 * i + 2` is `c_a(G_{i+1})`. -/
@[expose]
def cfgOwner {g : ℕ} (cfg : Fin g → GadgetState) : VattaniPt g → Fin (2 * g + 1)
  | .ptF => ⟨0, by omega⟩
  | .gadget i pt =>
    match localOwner (cfg i) pt with
    | 0 => ⟨2 * i.val, by omega⟩
    | 1 => ⟨2 * i.val + 1, by omega⟩
    | 2 => ⟨2 * i.val + 2, by omega⟩

@[simp]
theorem cfgOwner_ptF {g : ℕ} (cfg : Fin g → GadgetState) :
    cfgOwner cfg .ptF = ⟨0, by omega⟩ := rfl

/-- Virtual left-neighbor state for gadget `i : Fin g`: for `i = 0`, `G_0` behaves identically to
`S7` when `cfg 0 ∈ {S1, S4}`, `S8` when `cfg 0 ∈ {S2, S5}`, and `S5` otherwise. -/
@[expose]
def prevGadgetState {g : ℕ} (cfg : Fin g → GadgetState) (i : Fin g) : GadgetState :=
  if h : i.val = 0 then zeroPrevState (cfg i) else cfg ⟨i.val - 1, by omega⟩

theorem prevGadgetState_zero {g : ℕ} (cfg : Fin g → GadgetState) (i : Fin g) (hi : i.val = 0) :
    prevGadgetState cfg i = zeroPrevState (cfg i) := by
  simp [prevGadgetState, hi]

theorem prevGadgetState_ne_zero {g : ℕ} (cfg : Fin g → GadgetState) (i : Fin g)
    (hi : i.val ≠ 0) :
    prevGadgetState cfg i = cfg ⟨i.val - 1, by omega⟩ := by
  simp [prevGadgetState, hi]

/-- Under `IsValidConfig cfg`, `(prevGadgetState cfg i, cfg i)` is always a valid adjacent pair. -/
theorem validAdjPair_prevGadgetState {g : ℕ} {cfg : Fin g → GadgetState}
    (hcfg : IsValidConfig cfg) (i : Fin g) :
    validAdjPair (prevGadgetState cfg i) (cfg i) = true := by
  unfold prevGadgetState
  by_cases hi0 : i.val = 0
  · simp only [hi0, ↓reduceDIte]
    cases cfg i <;> decide
  · simp only [hi0, ↓reduceDIte]
    have hlt : i.val - 1 + 1 < g := by omega
    have hpair := hcfg.adj ⟨i.val - 1, by omega⟩ hlt
    have h6 := hcfg.propagates_S6 ⟨i.val - 1, by omega⟩ hlt
    have heq : (⟨i.val - 1 + 1, hlt⟩ : Fin g) = i := Fin.ext (by dsimp; omega)
    rw [heq] at hpair h6
    exact (validAdjPair_eq_true_iff _ _).mpr ⟨hpair.1, hpair.2, h6⟩

/-- Exact rational coordinates of center `j : Fin (2 * g + 1)` under configuration `cfg`. -/
@[expose]
def cfgCenterQ {g : ℕ} (cfg : Fin g → GadgetState) (j : Fin (2 * g + 1)) : ℚ × ℚ :=
  if hj0 : j.val = 0 then
    if hg : 0 < g then
      let sp := prevGadgetState cfg ⟨0, hg⟩
      let p := vAnchorPQ 0
      let r := vRadQ 1
      let lc := leftCaLocQ sp
      (p.1 + r * lc.1, p.2 + r * lc.2)
    else (0, 0)
  else if hodd : j.val % 2 = 1 then
    let i : Fin g := ⟨(j.val - 1) / 2, by omega⟩
    let p := vAnchorPQ i.val
    let r := vRadQ (i.val + 1)
    let c := ceLocQ (cfg i)
    (p.1 + r * c.1, p.2 + r * c.2)
  else
    let i : Fin g := ⟨(j.val - 2) / 2, by omega⟩
    let p := vAnchorPQ i.val
    let r := vRadQ (i.val + 1)
    let c := caLocQ (cfg i)
    (p.1 + r * c.1, p.2 + r * c.2)

/-- Euclidean coordinates of center `j` under configuration `cfg`. -/
@[expose]
noncomputable def cfgCenter {g : ℕ} (cfg : Fin g → GadgetState) (j : Fin (2 * g + 1)) :
    EuclideanSpace ℝ (Fin 2) :=
  pt2Q (cfgCenterQ cfg j)

theorem cfgCenter_eq_pt2Q {g : ℕ} (cfg : Fin g → GadgetState) (j : Fin (2 * g + 1)) :
    cfgCenter cfg j = pt2Q (cfgCenterQ cfg j) := rfl

@[simp]
theorem cfgCenter_zero_coord {g : ℕ} (cfg : Fin g → GadgetState) (j : Fin (2 * g + 1)) :
    cfgCenter cfg j 0 = ((cfgCenterQ cfg j).1 : ℝ) := pt2Q_zero _

theorem cfgCenterQ_zero_of_not_pos {g : ℕ} (cfg : Fin g → GadgetState) (hg : ¬0 < g)
    (j : Fin (2 * g + 1)) (hj0 : j.val = 0) :
    cfgCenterQ cfg j = (0, 0) := by
  simp [cfgCenterQ, hj0, hg]

/-- Exact weighted centroid of all points in `VattaniPt g` assigned to center `j` by `owner`. -/
@[expose]
noncomputable def vattaniWeightedCentroid {g : ℕ} (owner : VattaniPt g → Fin (2 * g + 1))
    (j : Fin (2 * g + 1)) : EuclideanSpace ℝ (Fin 2) :=
  let S := Finset.univ.filter fun p : VattaniPt g ↦ owner p = j
  let W : ℝ := ∑ p ∈ S, (p.weight : ℝ)
  W⁻¹ • ∑ p ∈ S, (p.weight : ℝ) • p.pos

theorem vattaniWeightedCentroid_eq {g : ℕ} (owner : VattaniPt g → Fin (2 * g + 1))
    (j : Fin (2 * g + 1)) :
    vattaniWeightedCentroid owner j =
      (∑ p ∈ Finset.univ.filter (fun p : VattaniPt g ↦ owner p = j), (p.weight : ℝ))⁻¹ •
        ∑ p ∈ Finset.univ.filter (fun p : VattaniPt g ↦ owner p = j), (p.weight : ℝ) • p.pos :=
  rfl

/-- Helper: `cfgCenterQ` at `j = 2*i` equals `vAnchorPQ i + vRadQ (i+1) * leftCaLocQ (prev i)`. -/
theorem cfgCenterQ_prev_eq {g : ℕ} (cfg : Fin g → GadgetState) (i : Fin g) :
    cfgCenterQ cfg ⟨2 * i.val, by omega⟩ =
      let p := vAnchorPQ i.val
      let r := vRadQ (i.val + 1)
      let lc := leftCaLocQ (prevGadgetState cfg i)
      (p.1 + r * lc.1, p.2 + r * lc.2) := by
  by_cases hi0 : i.val = 0
  · have hg : 0 < g := lt_of_le_of_lt (Nat.zero_le _) i.isLt
    have hi_eq : i = ⟨0, hg⟩ := Fin.ext hi0
    subst hi_eq
    simp [cfgCenterQ, hg]
  · unfold cfgCenterQ
    have hne0 : 2 * i.val ≠ 0 := by omega
    have heven : ¬(2 * i.val % 2 = 1) := by omega
    simp only [hne0, heven, ↓reduceDIte]
    have hidx : (2 * i.val - 2) / 2 = i.val - 1 := by omega
    have hp : prevGadgetState cfg i = cfg ⟨i.val - 1, by omega⟩ := by
      simp [prevGadgetState, hi0]
    rw [hp]
    have hfin : (⟨(2 * i.val - 2) / 2, by omega⟩ : Fin g) = ⟨i.val - 1, by omega⟩ :=
      Fin.ext hidx
    rw [hfin]
    have hi_succ : i.val = (i.val - 1) + 1 := by omega
    have hP : vAnchorPQ i.val = vAnchorPQ ((i.val - 1) + 1) := congrArg vAnchorPQ hi_succ
    have hR : vRadQ (i.val + 1) = vRadQ ((i.val - 1) + 2) :=
      congrArg (fun k ↦ vRadQ (k + 1)) hi_succ
    rw [hP, hR, hidx]
    exact (leftCaLocQ_frame_eq (cfg ⟨i.val - 1, by omega⟩) (i.val - 1)).symm

/-- Helper: `cfgCenterQ` at `j = 2*i + 1` is `ceLocQ (cfg i)` in gadget `i`'s frame. -/
theorem cfgCenterQ_ce_eq {g : ℕ} (cfg : Fin g → GadgetState) (i : Fin g) :
    cfgCenterQ cfg ⟨2 * i.val + 1, by omega⟩ =
      let p := vAnchorPQ i.val
      let r := vRadQ (i.val + 1)
      let c := ceLocQ (cfg i)
      (p.1 + r * c.1, p.2 + r * c.2) := by
  unfold cfgCenterQ
  have hne0 : 2 * i.val + 1 ≠ 0 := by omega
  have hodd : (2 * i.val + 1) % 2 = 1 := by omega
  have hval : (2 * i.val + 1 - 1) / 2 = i.val := by omega
  simp only [hne0, hodd, ↓reduceDIte, hval]

/-- Helper: `cfgCenterQ` at `j = 2*i + 2` is `caLocQ (cfg i)` in gadget `i`'s frame. -/
theorem cfgCenterQ_ca_eq {g : ℕ} (cfg : Fin g → GadgetState) (i : Fin g) :
    cfgCenterQ cfg ⟨2 * i.val + 2, by omega⟩ =
      let p := vAnchorPQ i.val
      let r := vRadQ (i.val + 1)
      let c := caLocQ (cfg i)
      (p.1 + r * c.1, p.2 + r * c.2) := by
  unfold cfgCenterQ
  have hne0 : 2 * i.val + 2 ≠ 0 := by omega
  have heven : ¬((2 * i.val + 2) % 2 = 1) := by omega
  have hval : (2 * i.val + 2 - 2) / 2 = i.val := by omega
  simp only [hne0, heven, ↓reduceDIte, hval]

/-- Helper: `.val` of `cfgOwner cfg (.gadget i pt)` is `2 * i.val + (localOwner (cfg i) pt).val`. -/
theorem cfgOwner_gadget_val {g : ℕ} (cfg : Fin g → GadgetState) (i : Fin g)
    (pt : GadgetPt) :
    (cfgOwner cfg (.gadget i pt)).val = 2 * i.val + (localOwner (cfg i) pt).val := by
  dsimp only [cfgOwner]
  rcases h : localOwner (cfg i) pt with ⟨v, hv⟩
  interval_cases v <;> rfl

/-- Helper for finite sums over `VattaniPt g`. -/
private theorem sum_vattaniPt {g : ℕ} {α : Type*} [AddCommMonoid α] (f : VattaniPt g → α) :
    ∑ p : VattaniPt g, f p =
      f .ptF + ∑ i : Fin g, ∑ pt ∈ allGadgetPts, f (.gadget i pt) := by
  rw [← Equiv.sum_comp (vattaniPtEquiv g).symm, Fintype.sum_sum_type, Fintype.sum_unique,
    Fintype.sum_prod_type]
  rfl

/-- For every valid configuration `cfg`, `vattaniWeightedCentroid (cfgOwner cfg) j` equals the
closed-form center `cfgCenter cfg j`. -/
theorem vattaniWeightedCentroid_eq_cfgCenter {g : ℕ} {cfg : Fin g → GadgetState}
    (hcfg : IsValidConfig cfg) (j : Fin (2 * g + 1)) :
    vattaniWeightedCentroid (cfgOwner cfg) j = cfgCenter cfg j := by
  have hsum_eval : ∀ (T : Finset (VattaniPt g)) (k : Fin 2),
      (∑ p ∈ T, (p.weight : ℝ) • p.pos) k = ∑ p ∈ T, (p.weight : ℝ) * p.pos k := by
    intro T k
    induction T using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ih]
  have hcoord : ∀ (S : Finset (VattaniPt g)) (c : ℚ × ℚ),
      (0 : ℚ) < (∑ p ∈ S, (p.weight : ℚ)) →
      (∑ p ∈ S, (p.weight : ℚ) * p.posQ.1) = (∑ p ∈ S, (p.weight : ℚ)) * c.1 →
      (∑ p ∈ S, (p.weight : ℚ) * p.posQ.2) = (∑ p ∈ S, (p.weight : ℚ)) * c.2 →
      (∑ p ∈ S, (p.weight : ℝ))⁻¹ • (∑ p ∈ S, (p.weight : ℝ) • p.pos) = pt2Q c := by
    intro S c hW hx hy
    have hWR : (0 : ℝ) < ∑ p ∈ S, (p.weight : ℝ) := by exact_mod_cast hW
    have hWR0 : (∑ p ∈ S, (p.weight : ℝ)) ≠ 0 := hWR.ne'
    ext k
    rw [PiLp.smul_apply, smul_eq_mul, hsum_eval S k]
    fin_cases k
    · simp only [Fin.zero_eta, VattaniPt.pos_zero, pt2Q_zero]
      have hxR : (∑ p ∈ S, (p.weight : ℝ) * (p.posQ.1 : ℝ)) =
          (∑ p ∈ S, (p.weight : ℝ)) * (c.1 : ℝ) := by exact_mod_cast hx
      rw [hxR, inv_mul_cancel_left₀ hWR0]
    · simp only [Fin.mk_one, VattaniPt.pos_one, pt2Q_one]
      have hyR : (∑ p ∈ S, (p.weight : ℝ) * (p.posQ.2 : ℝ)) =
          (∑ p ∈ S, (p.weight : ℝ)) * (c.2 : ℝ) := by exact_mod_cast hy
      rw [hyR, inv_mul_cancel_left₀ hWR0]
  unfold vattaniWeightedCentroid cfgCenter
  let S := Finset.univ.filter fun p : VattaniPt g ↦ cfgOwner cfg p = j
  have hsum_split : ∀ (f : VattaniPt g → ℚ),
      ∑ p ∈ S, f p =
        (if cfgOwner cfg .ptF = j then f .ptF else 0) +
        ∑ i : Fin g, ∑ pt ∈ allGadgetPts,
          if cfgOwner cfg (.gadget i pt) = j then f (.gadget i pt) else 0 := by
    intro f
    change ∑ p ∈ Finset.univ.filter (fun p : VattaniPt g ↦ cfgOwner cfg p = j), f p = _
    rw [Finset.sum_filter, sum_vattaniPt]
  by_cases hj0 : j.val = 0
  · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
    by_cases hg : 0 < g
    · have hi0 : ∀ i : Fin g, i ≠ ⟨0, hg⟩ →
          ∀ pt : GadgetPt, cfgOwner cfg (.gadget i pt) ≠ j := by
        intro i hi pt h
        have hiv : 0 < i.val := Nat.pos_of_ne_zero fun h0 ↦ hi (Fin.ext h0)
        have hv := congrArg Fin.val h
        rw [cfgOwner_gadget_val, hj_eq] at hv; dsimp at hv; omega
      have h0iff : ∀ pt : GadgetPt,
          (cfgOwner cfg (.gadget ⟨0, hg⟩ pt) = j) ↔ localOwner (cfg ⟨0, hg⟩) pt = 0 := by
        intro pt
        rw [Fin.ext_iff, Fin.ext_iff, cfgOwner_gadget_val, hj_eq]
        dsimp; omega
      have hsum0 : ∀ f : VattaniPt g → ℚ,
          ∑ p ∈ S, f p = f .ptF +
            ∑ pt ∈ allGadgetPts,
              if localOwner (cfg ⟨0, hg⟩) pt = 0 then f (.gadget ⟨0, hg⟩ pt) else 0 := by
        intro f
        rw [hsum_split]
        have hF : cfgOwner cfg .ptF = j := hj_eq.symm
        simp only [hF, ↓reduceIte]
        congr 1
        rw [Finset.sum_eq_single ⟨0, hg⟩]
        · refine Finset.sum_congr rfl fun pt _ ↦ ?_
          simp only [h0iff pt]
        · intro i _ hne
          exact Finset.sum_eq_zero fun pt _ ↦ by
            simp only [hi0 i hne pt, ↓reduceIte]
        · intro h; exact absurd (Finset.mem_univ _) h
      apply hcoord S (cfgCenterQ cfg j)
      · rw [hsum0]
        have hnonneg : (0 : ℚ) ≤ ∑ pt ∈ allGadgetPts,
            if localOwner (cfg ⟨0, hg⟩) pt = 0 then ((VattaniPt.gadget ⟨0, hg⟩ pt).weight : ℚ)
            else 0 := Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
        have hFw : ((VattaniPt.ptF (g := g)).weight : ℚ) = 5000 := by simp
        rw [hFw]; linarith
      · rw [hsum0, hsum0, hj_eq]
        have h0eq := cfgCenterQ_prev_eq cfg ⟨0, hg⟩
        simp only [Nat.mul_zero] at h0eq
        rw [h0eq]
        have hw := (leftCaLocQ_zero_weighted_sum (cfg ⟨0, hg⟩)).1
        simpa [prevGadgetState] using hw
      · rw [hsum0, hsum0, hj_eq]
        have h0eq := cfgCenterQ_prev_eq cfg ⟨0, hg⟩
        simp only [Nat.mul_zero] at h0eq
        rw [h0eq]
        have hw := (leftCaLocQ_zero_weighted_sum (cfg ⟨0, hg⟩)).2.1
        simpa [prevGadgetState] using hw
    · have hg0 : g = 0 := by omega
      subst hg0
      apply hcoord S (cfgCenterQ cfg j)
      · rw [hsum_split]; simp [hj_eq, cfgOwner]
      · rw [hsum_split, hsum_split]; simp [hj_eq, cfgOwner, cfgCenterQ]
      · rw [hsum_split, hsum_split]; simp [hj_eq, cfgOwner, cfgCenterQ]
  · by_cases hodd : j.val % 2 = 1
    · let i0 : Fin g := ⟨(j.val - 1) / 2, by omega⟩
      have hj_eq : j = ⟨2 * i0.val + 1, by omega⟩ := Fin.ext (by simp [i0]; omega)
      have hne_F : cfgOwner cfg .ptF ≠ j := by
        rw [hj_eq]; simp [cfgOwner, Fin.ext_iff]
      have hne_other : ∀ i : Fin g, i ≠ i0 →
          ∀ pt : GadgetPt, cfgOwner cfg (.gadget i pt) ≠ j := by
        intro i hi pt h
        have hne : i.val ≠ i0.val := fun h0 ↦ hi (Fin.ext h0)
        have hv := congrArg Fin.val h
        rw [cfgOwner_gadget_val, hj_eq] at hv; dsimp at hv
        have hlt := (localOwner (cfg i) pt).isLt; omega
      have h1iff : ∀ pt : GadgetPt,
          (cfgOwner cfg (.gadget i0 pt) = j) ↔ localOwner (cfg i0) pt = 1 := by
        intro pt
        rw [Fin.ext_iff, Fin.ext_iff, cfgOwner_gadget_val, hj_eq]
        dsimp; omega
      have hsum_ce : ∀ f : VattaniPt g → ℚ,
          ∑ p ∈ S, f p = ∑ pt ∈ allGadgetPts,
            if localOwner (cfg i0) pt = 1 then f (.gadget i0 pt) else 0 := by
        intro f
        rw [hsum_split]
        simp only [hne_F, ↓reduceIte, zero_add]
        rw [Finset.sum_eq_single i0]
        · exact Finset.sum_congr rfl fun pt _ ↦ by simp [h1iff pt]
        · intro i _ hne
          exact Finset.sum_eq_zero fun pt _ ↦ by simp [hne_other i hne pt]
        · intro h; exact absurd (Finset.mem_univ _) h
      obtain ⟨hW, hx, hy⟩ := ceLocQ_weighted_sum (cfg i0)
      apply hcoord S (cfgCenterQ cfg j)
      · rw [hsum_ce]; simpa using hW
      · rw [hsum_ce, hsum_ce, hj_eq, cfgCenterQ_ce_eq]
        simp only [VattaniPt.weight_gadget, VattaniPt.posQ_gadget]
        have hlin : (∑ pt ∈ allGadgetPts, if localOwner (cfg i0) pt = 1 then
            (pt.weight : ℚ) * ((vAnchorPQ i0.val).1 + vRadQ (i0.val + 1) * pt.locPosQ.1) else 0) =
            (vAnchorPQ i0.val).1 *
              (∑ pt ∈ allGadgetPts, if localOwner (cfg i0) pt = 1 then (pt.weight : ℚ) else 0) +
            vRadQ (i0.val + 1) *
              (∑ pt ∈ allGadgetPts, if localOwner (cfg i0) pt = 1 then
                (pt.weight : ℚ) * pt.locPosQ.1 else 0) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun pt _ ↦ by split_ifs <;> ring
        rw [hlin, hx]; ring
      · rw [hsum_ce, hsum_ce, hj_eq, cfgCenterQ_ce_eq]
        simp only [VattaniPt.weight_gadget, VattaniPt.posQ_gadget]
        have hlin : (∑ pt ∈ allGadgetPts, if localOwner (cfg i0) pt = 1 then
            (pt.weight : ℚ) * ((vAnchorPQ i0.val).2 + vRadQ (i0.val + 1) * pt.locPosQ.2) else 0) =
            (vAnchorPQ i0.val).2 *
              (∑ pt ∈ allGadgetPts, if localOwner (cfg i0) pt = 1 then (pt.weight : ℚ) else 0) +
            vRadQ (i0.val + 1) *
              (∑ pt ∈ allGadgetPts, if localOwner (cfg i0) pt = 1 then
                (pt.weight : ℚ) * pt.locPosQ.2 else 0) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun pt _ ↦ by split_ifs <;> ring
        rw [hlin, hy]; ring
    · let i0 : Fin g := ⟨(j.val - 2) / 2, by omega⟩
      have hj_eq : j = ⟨2 * i0.val + 2, by omega⟩ := Fin.ext (by simp [i0]; omega)
      have hne_F : cfgOwner cfg .ptF ≠ j := by
        rw [hj_eq]; simp [cfgOwner, Fin.ext_iff]
      have hne_other : ∀ i : Fin g, i ≠ i0 → i.val ≠ i0.val + 1 →
          ∀ pt : GadgetPt, cfgOwner cfg (.gadget i pt) ≠ j := by
        intro i hi1 hi2 pt h
        have h1 : i.val ≠ i0.val := fun h0 ↦ hi1 (Fin.ext h0)
        have hv := congrArg Fin.val h
        rw [cfgOwner_gadget_val, hj_eq] at hv; dsimp at hv
        have hlt := (localOwner (cfg i) pt).isLt; omega
      have h2iff : ∀ pt : GadgetPt,
          (cfgOwner cfg (.gadget i0 pt) = j) ↔ localOwner (cfg i0) pt = 2 := by
        intro pt
        rw [Fin.ext_iff, Fin.ext_iff, cfgOwner_gadget_val, hj_eq]
        dsimp; omega
      have hnextP : vAnchorPQ (i0.val + 1) =
          ((vAnchorPQ i0.val).1 + vRadQ (i0.val + 1) * nextPLocQ.1,
            (vAnchorPQ i0.val).2 + vRadQ (i0.val + 1) * nextPLocQ.2) :=
        vAnchorPQ_succ_eq_nextPLocQ i0.val
      have hnextQ : ∀ (hsucc : i0.val + 1 < g),
          (VattaniPt.gadget ⟨i0.val + 1, hsucc⟩ .Q).posQ =
            ((vAnchorPQ i0.val).1 + vRadQ (i0.val + 1) * nextQLocQ.1,
              (vAnchorPQ i0.val).2 + vRadQ (i0.val + 1) * nextQLocQ.2) :=
        posQ_gadget_Q_succ_eq_nextQLocQ i0
      obtain ⟨hW, hx, hy⟩ := caLocQ_weighted_sum (cfg i0)
      by_cases hsucc : i0.val + 1 < g
      · let i1 : Fin g := ⟨i0.val + 1, hsucc⟩
        have hi01 : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; simp [i1] at this
        have hrel := hcfg.adj i0 hsucc
        have hP_own : (cfgOwner cfg (.gadget i1 .P) = j) ↔ (cfg i0 = .S7 ∨ cfg i0 = .S8) := by
          rw [hj_eq, Fin.ext_iff, cfgOwner_gadget_val, hrel.1, hrel.2]
          dsimp [i1]
          have h0 : localOwner (cfg ⟨i0.val + 1, hsucc⟩) .P = 0 ↔
              (localOwner (cfg ⟨i0.val + 1, hsucc⟩) .P).val = 0 := Fin.ext_iff
          rw [show (2 * (i0.val + 1) + (localOwner (cfg ⟨i0.val + 1, hsucc⟩) .P).val =
              2 * i0.val + 2) ↔ localOwner (cfg ⟨i0.val + 1, hsucc⟩) .P = 0 by
            rw [h0]; omega, localOwner_P_eq_zero_iff]
          tauto
        have hQ_own : (cfgOwner cfg (.gadget i1 .Q) = j) ↔ (cfg i0 = .S8) := by
          rw [hj_eq, Fin.ext_iff, cfgOwner_gadget_val, hrel.2]
          dsimp [i1]
          have h0 : localOwner (cfg ⟨i0.val + 1, hsucc⟩) .Q = 0 ↔
              (localOwner (cfg ⟨i0.val + 1, hsucc⟩) .Q).val = 0 := Fin.ext_iff
          rw [show (2 * (i0.val + 1) + (localOwner (cfg ⟨i0.val + 1, hsucc⟩) .Q).val =
              2 * i0.val + 2) ↔ localOwner (cfg ⟨i0.val + 1, hsucc⟩) .Q = 0 by
            rw [h0]; omega, localOwner_Q_eq_zero_iff]
        have hother_i1 : ∀ pt : GadgetPt, pt ≠ .P → pt ≠ .Q →
            cfgOwner cfg (.gadget i1 pt) ≠ j := by
          intro pt hP hQ h
          have hv := congrArg Fin.val h
          rw [hj_eq, cfgOwner_gadget_val] at hv
          dsimp [i1] at hv
          exact localOwner_ne_zero_of_ne_PQ (cfg ⟨i0.val + 1, hsucc⟩) pt hP hQ
            (Fin.ext (by omega))
        have hsum_ca : ∀ f : VattaniPt g → ℚ,
            ∑ p ∈ S, f p =
              (∑ pt ∈ allGadgetPts,
                if localOwner (cfg i0) pt = 2 then f (.gadget i0 pt) else 0) +
              (if cfg i0 = .S7 ∨ cfg i0 = .S8 then f (.gadget i1 .P) else 0) +
              (if cfg i0 = .S8 then f (.gadget i1 .Q) else 0) := by
          intro f
          rw [hsum_split]
          simp only [hne_F, ↓reduceIte, zero_add]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩)]
          have hrest : (∑ i ∈ (Finset.univ.erase i0).erase i1,
              ∑ pt ∈ allGadgetPts,
                if cfgOwner cfg (.gadget i pt) = j then f (.gadget i pt) else 0) = 0 := by
            refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun pt _ ↦ ?_
            have h1 : i ≠ i1 := (Finset.mem_erase.mp hi).1
            have h2 : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
            have h3 : i.val ≠ i0.val + 1 := fun h ↦ h1 (Fin.ext h)
            simp [hne_other i h2 h3 pt]
          rw [hrest, add_zero, add_assoc]
          congr 1
          · exact Finset.sum_congr rfl fun pt _ ↦ by simp [h2iff pt]
          · simp only [allGadgetPts_eq, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
              Finset.sum_singleton, reduceCtorEq, or_self, not_false_eq_true, hP_own, hQ_own,
              hother_i1 .A (by decide) (by decide), hother_i1 .B (by decide) (by decide),
              hother_i1 .C (by decide) (by decide), hother_i1 .D (by decide) (by decide),
              hother_i1 .E (by decide) (by decide), ↓reduceIte, add_zero]
        apply hcoord S (cfgCenterQ cfg j)
        · rw [hsum_ca]
          simpa using hW
        · rw [hsum_ca, hsum_ca, hj_eq, cfgCenterQ_ca_eq]
          have hPpos : (VattaniPt.gadget i1 .P).posQ.1 =
              (vAnchorPQ i0.val).1 + vRadQ (i0.val + 1) * nextPLocQ.1 := by
            simp [i1, hnextP]
          have hQpos : (VattaniPt.gadget i1 .Q).posQ.1 =
              (vAnchorPQ i0.val).1 + vRadQ (i0.val + 1) * nextQLocQ.1 := by
            simpa [i1] using congrArg Prod.fst (hnextQ hsucc)
          rw [hPpos, hQpos]
          have hPw : ((VattaniPt.gadget i1 .P).weight : ℚ) = 100 := rfl
          have hQw : ((VattaniPt.gadget i1 .Q).weight : ℚ) = 1 := rfl
          rw [hPw, hQw]
          simp only [VattaniPt.weight_gadget, VattaniPt.posQ_gadget]
          have hlin : (∑ pt ∈ allGadgetPts, if localOwner (cfg i0) pt = 2 then
              (pt.weight : ℚ) * ((vAnchorPQ i0.val).1 + vRadQ (i0.val + 1) * pt.locPosQ.1)
              else 0) =
              (vAnchorPQ i0.val).1 *
                (∑ pt ∈ allGadgetPts, if localOwner (cfg i0) pt = 2 then (pt.weight : ℚ) else 0) +
              vRadQ (i0.val + 1) *
                (∑ pt ∈ allGadgetPts, if localOwner (cfg i0) pt = 2 then
                  (pt.weight : ℚ) * pt.locPosQ.1 else 0) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun pt _ ↦ by split_ifs <;> ring
          rw [hlin]
          have hlin2 :
              (if cfg i0 = .S7 ∨ cfg i0 = .S8 then
                (100 : ℚ) * ((vAnchorPQ i0.val).1 + vRadQ (i0.val + 1) * nextPLocQ.1) else 0) +
              (if cfg i0 = .S8 then
                (1 : ℚ) * ((vAnchorPQ i0.val).1 + vRadQ (i0.val + 1) * nextQLocQ.1) else 0) =
              (vAnchorPQ i0.val).1 * ((if cfg i0 = .S7 ∨ cfg i0 = .S8 then (100 : ℚ) else 0) +
                (if cfg i0 = .S8 then (1 : ℚ) else 0)) +
              vRadQ (i0.val + 1) *
                ((if cfg i0 = .S7 ∨ cfg i0 = .S8 then (100 : ℚ) * nextPLocQ.1 else 0) +
                (if cfg i0 = .S8 then (1 : ℚ) * nextQLocQ.1 else 0)) := by
            split_ifs <;> ring
          have hcast : ∀ (a b c d : ℚ), (a + b) + c + d = a + b + (c + d) := fun _ _ _ _ ↦ by ring
          rw [hcast, hlin2]
          have hfact :
              (vAnchorPQ i0.val).1 *
                (∑ pt ∈ allGadgetPts, if localOwner (cfg i0) pt = 2 then (pt.weight : ℚ) else 0) +
              vRadQ (i0.val + 1) *
                (∑ pt ∈ allGadgetPts, if localOwner (cfg i0) pt = 2 then
                  (pt.weight : ℚ) * pt.locPosQ.1 else 0) +
              ((vAnchorPQ i0.val).1 *
                  ((if cfg i0 = .S7 ∨ cfg i0 = .S8 then (100 : ℚ) else 0) +
                    if cfg i0 = .S8 then (1 : ℚ) else 0) +
                vRadQ (i0.val + 1) *
                  ((if cfg i0 = .S7 ∨ cfg i0 = .S8 then (100 : ℚ) * nextPLocQ.1 else 0) +
                    if cfg i0 = .S8 then (1 : ℚ) * nextQLocQ.1 else 0)) =
              (vAnchorPQ i0.val).1 *
                ((∑ pt ∈ allGadgetPts, if localOwner (cfg i0) pt = 2 then (pt.weight : ℚ) else 0) +
                  (if cfg i0 = .S7 ∨ cfg i0 = .S8 then 100 else 0) +
                  (if cfg i0 = .S8 then 1 else 0)) +
              vRadQ (i0.val + 1) *
                ((∑ pt ∈ allGadgetPts, if localOwner (cfg i0) pt = 2 then
                    (pt.weight : ℚ) * pt.locPosQ.1 else 0) +
                  (if cfg i0 = .S7 ∨ cfg i0 = .S8 then 100 * nextPLocQ.1 else 0) +
                  (if cfg i0 = .S8 then 1 * nextQLocQ.1 else 0)) := by ring
          rw [hfact, hx]; ring
        · rw [hsum_ca, hsum_ca, hj_eq, cfgCenterQ_ca_eq]
          have hPpos : (VattaniPt.gadget i1 .P).posQ.2 =
              (vAnchorPQ i0.val).2 + vRadQ (i0.val + 1) * nextPLocQ.2 := by
            simp [i1, hnextP]
          have hQpos : (VattaniPt.gadget i1 .Q).posQ.2 =
              (vAnchorPQ i0.val).2 + vRadQ (i0.val + 1) * nextQLocQ.2 := by
            simpa [i1] using congrArg Prod.snd (hnextQ hsucc)
          rw [hPpos, hQpos]
          have hPw : ((VattaniPt.gadget i1 .P).weight : ℚ) = 100 := rfl
          have hQw : ((VattaniPt.gadget i1 .Q).weight : ℚ) = 1 := rfl
          rw [hPw, hQw]
          simp only [VattaniPt.weight_gadget, VattaniPt.posQ_gadget]
          have hlin : (∑ pt ∈ allGadgetPts, if localOwner (cfg i0) pt = 2 then
              (pt.weight : ℚ) * ((vAnchorPQ i0.val).2 + vRadQ (i0.val + 1) * pt.locPosQ.2)
              else 0) =
              (vAnchorPQ i0.val).2 *
                (∑ pt ∈ allGadgetPts, if localOwner (cfg i0) pt = 2 then (pt.weight : ℚ) else 0) +
              vRadQ (i0.val + 1) *
                (∑ pt ∈ allGadgetPts, if localOwner (cfg i0) pt = 2 then
                  (pt.weight : ℚ) * pt.locPosQ.2 else 0) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun pt _ ↦ by split_ifs <;> ring
          rw [hlin]
          have hlin2 :
              (if cfg i0 = .S7 ∨ cfg i0 = .S8 then
                (100 : ℚ) * ((vAnchorPQ i0.val).2 + vRadQ (i0.val + 1) * nextPLocQ.2) else 0) +
              (if cfg i0 = .S8 then
                (1 : ℚ) * ((vAnchorPQ i0.val).2 + vRadQ (i0.val + 1) * nextQLocQ.2) else 0) =
              (vAnchorPQ i0.val).2 * ((if cfg i0 = .S7 ∨ cfg i0 = .S8 then (100 : ℚ) else 0) +
                (if cfg i0 = .S8 then (1 : ℚ) else 0)) +
              vRadQ (i0.val + 1) *
                ((if cfg i0 = .S7 ∨ cfg i0 = .S8 then (100 : ℚ) * nextPLocQ.2 else 0) +
                (if cfg i0 = .S8 then (1 : ℚ) * nextQLocQ.2 else 0)) := by
            split_ifs <;> ring
          have hcast : ∀ (a b c d : ℚ), (a + b) + c + d = a + b + (c + d) := fun _ _ _ _ ↦ by ring
          rw [hcast, hlin2]
          have hfact :
              (vAnchorPQ i0.val).2 *
                (∑ pt ∈ allGadgetPts, if localOwner (cfg i0) pt = 2 then (pt.weight : ℚ) else 0) +
              vRadQ (i0.val + 1) *
                (∑ pt ∈ allGadgetPts, if localOwner (cfg i0) pt = 2 then
                  (pt.weight : ℚ) * pt.locPosQ.2 else 0) +
              ((vAnchorPQ i0.val).2 *
                  ((if cfg i0 = .S7 ∨ cfg i0 = .S8 then (100 : ℚ) else 0) +
                    if cfg i0 = .S8 then (1 : ℚ) else 0) +
                vRadQ (i0.val + 1) *
                  ((if cfg i0 = .S7 ∨ cfg i0 = .S8 then (100 : ℚ) * nextPLocQ.2 else 0) +
                    if cfg i0 = .S8 then (1 : ℚ) * nextQLocQ.2 else 0)) =
              (vAnchorPQ i0.val).2 *
                ((∑ pt ∈ allGadgetPts, if localOwner (cfg i0) pt = 2 then (pt.weight : ℚ) else 0) +
                  (if cfg i0 = .S7 ∨ cfg i0 = .S8 then 100 else 0) +
                  (if cfg i0 = .S8 then 1 else 0)) +
              vRadQ (i0.val + 1) *
                ((∑ pt ∈ allGadgetPts, if localOwner (cfg i0) pt = 2 then
                    (pt.weight : ℚ) * pt.locPosQ.2 else 0) +
                  (if cfg i0 = .S7 ∨ cfg i0 = .S8 then 100 * nextPLocQ.2 else 0) +
                  (if cfg i0 = .S8 then 1 * nextQLocQ.2 else 0)) := by ring
          rw [hfact, hy]; ring
      · obtain ⟨hnot7, hnot8⟩ := hcfg.last_ne i0 (by omega)
        simp only [hnot7, hnot8, or_self, ↓reduceIte, add_zero] at hW hx hy
        have hsum_last : ∀ f : VattaniPt g → ℚ,
            ∑ p ∈ S, f p = ∑ pt ∈ allGadgetPts,
              if localOwner (cfg i0) pt = 2 then f (.gadget i0 pt) else 0 := by
          intro f
          rw [hsum_split]
          simp only [hne_F, ↓reduceIte, zero_add]
          rw [Finset.sum_eq_single i0]
          · exact Finset.sum_congr rfl fun pt _ ↦ by simp [h2iff pt]
          · intro i _ hne
            exact Finset.sum_eq_zero fun pt _ ↦ by simp [hne_other i hne (by omega) pt]
          · intro h; exact absurd (Finset.mem_univ _) h
        apply hcoord S (cfgCenterQ cfg j)
        · rw [hsum_last]; simpa using hW
        · rw [hsum_last, hsum_last, hj_eq, cfgCenterQ_ca_eq]
          simp only [VattaniPt.weight_gadget, VattaniPt.posQ_gadget]
          have hlin : (∑ pt ∈ allGadgetPts, if localOwner (cfg i0) pt = 2 then
              (pt.weight : ℚ) * ((vAnchorPQ i0.val).1 + vRadQ (i0.val + 1) * pt.locPosQ.1)
              else 0) =
              (vAnchorPQ i0.val).1 *
                (∑ pt ∈ allGadgetPts, if localOwner (cfg i0) pt = 2 then (pt.weight : ℚ) else 0) +
              vRadQ (i0.val + 1) *
                (∑ pt ∈ allGadgetPts, if localOwner (cfg i0) pt = 2 then
                  (pt.weight : ℚ) * pt.locPosQ.1 else 0) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun pt _ ↦ by split_ifs <;> ring
          rw [hlin, hx]; ring
        · rw [hsum_last, hsum_last, hj_eq, cfgCenterQ_ca_eq]
          simp only [VattaniPt.weight_gadget, VattaniPt.posQ_gadget]
          have hlin : (∑ pt ∈ allGadgetPts, if localOwner (cfg i0) pt = 2 then
              (pt.weight : ℚ) * ((vAnchorPQ i0.val).2 + vRadQ (i0.val + 1) * pt.locPosQ.2)
              else 0) =
              (vAnchorPQ i0.val).2 *
                (∑ pt ∈ allGadgetPts, if localOwner (cfg i0) pt = 2 then (pt.weight : ℚ) else 0) +
              vRadQ (i0.val + 1) *
                (∑ pt ∈ allGadgetPts, if localOwner (cfg i0) pt = 2 then
                  (pt.weight : ℚ) * pt.locPosQ.2 else 0) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun pt _ ↦ by split_ifs <;> ring
          rw [hlin, hy]; ring

/-! ### Global Center Bounds, Nearest-Center Soundness, and Observation `obs:instanceprop` -/

private theorem cfgCenterQ_zero_bounds {g : ℕ} (cfg : Fin g → GadgetState) :
    0 ≤ (cfgCenterQ cfg ⟨0, by omega⟩).1 ∧
    (cfgCenterQ cfg ⟨0, by omega⟩).1 ≤ (3 / 100 : ℚ) * vRadQ 1 ∧
    (cfgCenterQ cfg ⟨0, by omega⟩).2 = 0 := by
  by_cases hg : 0 < g
  · have h0 := cfgCenterQ_prev_eq cfg ⟨0, hg⟩
    simp only [Nat.mul_zero] at h0
    rw [h0]
    simpa [prevGadgetState] using (leftCaLocQ_zero_weighted_sum (cfg ⟨0, hg⟩)).2.2
  · simp only [cfgCenterQ, hg, ↓reduceDIte, le_refl, true_and, and_true]
    have := vRadQ_pos 1; linarith

private theorem cfgCenterQ_ce_bounds {g : ℕ} (cfg : Fin g → GadgetState) (j : Fin g) :
    (10249 / 10000 : ℚ) * vRadQ (j.val + 1) ≤ (cfgCenterQ cfg ⟨2 * j.val + 1, by omega⟩).1 ∧
    (cfgCenterQ cfg ⟨2 * j.val + 1, by omega⟩).1 ≤ (308 / 100 : ℚ) * vRadQ (j.val + 1) ∧
    (-1 / 2 : ℚ) * vRadQ (j.val + 1) ≤ (cfgCenterQ cfg ⟨2 * j.val + 1, by omega⟩).2 ∧
    (cfgCenterQ cfg ⟨2 * j.val + 1, by omega⟩).2 ≤ (108 / 100 : ℚ) * vRadQ (j.val + 1) := by
  have hP := vAnchorPQ_bounds j.val
  have hloc := ceLocQ_caLocQ_bounds (cfg j)
  have hr := vRadQ_pos (j.val + 1)
  rw [cfgCenterQ_ce_eq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

private theorem cfgCenterQ_ca_bounds {g : ℕ} (cfg : Fin g → GadgetState) (j : Fin g) :
    (10249 / 10000 : ℚ) * vRadQ (j.val + 1) ≤ (cfgCenterQ cfg ⟨2 * j.val + 2, by omega⟩).1 ∧
    (cfgCenterQ cfg ⟨2 * j.val + 2, by omega⟩).1 ≤ (308 / 100 : ℚ) * vRadQ (j.val + 1) ∧
    (-1 / 2 : ℚ) * vRadQ (j.val + 1) ≤ (cfgCenterQ cfg ⟨2 * j.val + 2, by omega⟩).2 ∧
    (cfgCenterQ cfg ⟨2 * j.val + 2, by omega⟩).2 ≤ (108 / 100 : ℚ) * vRadQ (j.val + 1) := by
  have hP := vAnchorPQ_bounds j.val
  have hloc := ceLocQ_caLocQ_bounds (cfg j)
  have hr := vRadQ_pos (j.val + 1)
  rw [cfgCenterQ_ca_eq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

private def localCenterIdx {g : ℕ} (i : Fin g) : Fin 3 → Fin (2 * g + 1)
  | 0 => ⟨2 * i.val, by omega⟩
  | 1 => ⟨2 * i.val + 1, by omega⟩
  | 2 => ⟨2 * i.val + 2, by omega⟩

private theorem sqDistQ_affine (p u v : ℚ × ℚ) (r : ℚ) :
    sqDistQ (p.1 + r * u.1, p.2 + r * u.2) (p.1 + r * v.1, p.2 + r * v.2) =
      r ^ 2 * sqDistQ u v :=
  sqDistQ_scale_shift p r u v

/-- Exact agreement between `localOwner (vattaniStep cfg i) pt` and
`localOwner (localNextState (prevGadgetState cfg i) (cfg i)) pt`. -/
theorem localOwner_vattaniStep_eq {g : ℕ} (cfg : Fin g → GadgetState)
    (i : Fin g) (pt : GadgetPt) :
    localOwner (vattaniStep cfg i) pt =
      localOwner (localNextState (prevGadgetState cfg i) (cfg i)) pt := by
  rw [vattaniStep_apply]
  by_cases hi0 : i.val = 0
  · rw [prevGadgetState_zero cfg i hi0, localNextState_zeroPrev_eq]
    simp only [hi0, ↓reduceDIte]
    cases cfg i with
    | S5 => dsimp only; split_ifs <;> rfl
    | S0 | S1 | S2 | S3 | S4 | S6 | S7 | S8 => rfl
  · rw [prevGadgetState_ne_zero cfg i hi0, localOwner_localNextState_eq]
    simp only [hi0, ↓reduceDIte]
    cases cfg i with
    | S0 | S3 => cases cfg ⟨i.val - 1, by omega⟩ <;> rfl
    | S5 => dsimp only; split_ifs <;> rfl
    | S1 | S2 | S4 | S6 | S7 | S8 => rfl

/-- Exact equivalence between `localOwner (localNextState (prev i) (cfg i)) pt` and
`cfgOwner (vattaniStep cfg) (.gadget i pt)`. -/
private theorem cfgOwner_vattaniStep_gadget {g : ℕ} (cfg : Fin g → GadgetState)
    (i : Fin g) (pt : GadgetPt) :
    cfgOwner (vattaniStep cfg) (.gadget i pt) =
      localCenterIdx i (localOwner (localNextState (prevGadgetState cfg i) (cfg i)) pt) := by
  dsimp only [cfgOwner, localCenterIdx]
  rw [localOwner_vattaniStep_eq]

/-- Core rational squared-distance gap theorem: under any valid configuration `cfg`, every point
`p : VattaniPt g` strictly prefers its next-step owner `cfgOwner (vattaniStep cfg) p` over every
other center `j` by at least `(2 / 1000000) * (vRadQ p.gadgetIdx)^2`. -/
theorem vattani_kmeans_step_gapQ {g : ℕ} {cfg : Fin g → GadgetState}
    (hcfg : IsValidConfig cfg) (p : VattaniPt g) (j : Fin (2 * g + 1))
    (hj : j ≠ cfgOwner (vattaniStep cfg) p) :
    sqDistQ p.posQ (cfgCenterQ cfg (cfgOwner (vattaniStep cfg) p)) +
      (2 / 1000000 : ℚ) * (vRadQ p.gadgetIdx) ^ 2 ≤
      sqDistQ p.posQ (cfgCenterQ cfg j) := by
  cases p with
  | ptF =>
    have hown : cfgOwner (vattaniStep cfg) .ptF = ⟨0, by omega⟩ := rfl
    rw [hown] at hj ⊢
    have hjpos : 0 < j.val := Nat.pos_of_ne_zero fun h ↦ hj (Fin.ext h)
    have h0 := cfgCenterQ_zero_bounds cfg
    have hr1 : vRadQ 1 = vRhoQ := vRadQ_one
    have hrho := vRhoQ_bounds
    have hd0 : sqDistQ (0, 0) (cfgCenterQ cfg ⟨0, by omega⟩) ≤ 3 := by
      rw [sqDistQ_eq]; dsimp only; rw [h0.2.2]; rw [hr1] at h0; nlinarith
    have hcx : (50 : ℚ) ≤ (cfgCenterQ cfg j).1 := by
      by_cases hodd : j.val % 2 = 1
      · let k : Fin g := ⟨(j.val - 1) / 2, by omega⟩
        have hjk : j = ⟨2 * k.val + 1, by omega⟩ := Fin.ext (by simp [k]; omega)
        rw [hjk]
        have hb := cfgCenterQ_ce_bounds cfg k
        have hrm := vRadQ_mono (show 1 ≤ k.val + 1 by omega)
        nlinarith
      · let k : Fin g := ⟨(j.val - 2) / 2, by omega⟩
        have hjk : j = ⟨2 * k.val + 2, by omega⟩ := Fin.ext (by simp [k]; omega)
        rw [hjk]
        have hb := cfgCenterQ_ca_bounds cfg k
        have hrm := vRadQ_mono (show 1 ≤ k.val + 1 by omega)
        nlinarith
    have hdj : (2500 : ℚ) ≤ sqDistQ (0, 0) (cfgCenterQ cfg j) := by
      rw [sqDistQ_eq]; dsimp only; nlinarith [sq_nonneg ((0 : ℚ) - (cfgCenterQ cfg j).2)]
    simp only [VattaniPt.posQ_ptF, VattaniPt.gadgetIdx_ptF, vRadQ_zero]
    linarith
  | gadget i pt =>
    have hv := validAdjPair_prevGadgetState hcfg i
    have hown := cfgOwner_vattaniStep_gadget cfg i pt
    rw [hown] at hj ⊢
    have hr := vRadQ_pos (i.val + 1)
    have hwin_eq_gen : ∀ w : Fin 3,
        sqDistQ (VattaniPt.gadget i pt).posQ (cfgCenterQ cfg (localCenterIdx i w)) =
          (vRadQ (i.val + 1)) ^ 2 * sqDistQ pt.locPosQ
            (localCenterQ (prevGadgetState cfg i) (cfg i) w) := by
      intro w
      fin_cases w
      · simp only [VattaniPt.posQ_gadget, localCenterIdx]
        rw [cfgCenterQ_prev_eq, sqDistQ_affine]; rfl
      · simp only [VattaniPt.posQ_gadget, localCenterIdx]
        rw [cfgCenterQ_ce_eq, sqDistQ_affine]; rfl
      · simp only [VattaniPt.posQ_gadget, localCenterIdx]
        rw [cfgCenterQ_ca_eq, sqDistQ_affine]; rfl
    set w := localOwner (localNextState (prevGadgetState cfg i) (cfg i)) pt
    have hwin_eq := hwin_eq_gen w
    by_cases hjloc : j.val = 2 * i.val ∨ j.val = 2 * i.val + 1 ∨ j.val = 2 * i.val + 2
    · rcases hjloc with h0 | h1 | h2
      · have hjeq : j = ⟨2 * i.val, by omega⟩ := Fin.ext h0
        have hcne : (0 : Fin 3) ≠ w := fun heq ↦ hj (by rw [hjeq, ← heq]; rfl)
        have hgap := local_competitor_gap hv pt 0 hcne
        rw [hwin_eq, hjeq]; simp only [VattaniPt.posQ_gadget, VattaniPt.gadgetIdx_gadget]
        rw [cfgCenterQ_prev_eq, sqDistQ_affine]
        change (vRadQ (i.val + 1)) ^ 2 * _ + _ ≤
          (vRadQ (i.val + 1)) ^ 2 * sqDistQ pt.locPosQ
            (localCenterQ (prevGadgetState cfg i) (cfg i) 0)
        nlinarith [sq_nonneg (vRadQ (i.val + 1))]
      · have hjeq : j = ⟨2 * i.val + 1, by omega⟩ := Fin.ext h1
        have hcne : (1 : Fin 3) ≠ w := fun heq ↦ hj (by rw [hjeq, ← heq]; rfl)
        have hgap := local_competitor_gap hv pt 1 hcne
        rw [hwin_eq, hjeq]; simp only [VattaniPt.posQ_gadget, VattaniPt.gadgetIdx_gadget]
        rw [cfgCenterQ_ce_eq, sqDistQ_affine]
        change (vRadQ (i.val + 1)) ^ 2 * _ + _ ≤
          (vRadQ (i.val + 1)) ^ 2 * sqDistQ pt.locPosQ
            (localCenterQ (prevGadgetState cfg i) (cfg i) 1)
        nlinarith [sq_nonneg (vRadQ (i.val + 1))]
      · have hjeq : j = ⟨2 * i.val + 2, by omega⟩ := Fin.ext h2
        have hcne : (2 : Fin 3) ≠ w := fun heq ↦ hj (by rw [hjeq, ← heq]; rfl)
        have hgap := local_competitor_gap hv pt 2 hcne
        rw [hwin_eq, hjeq]; simp only [VattaniPt.posQ_gadget, VattaniPt.gadgetIdx_gadget]
        rw [cfgCenterQ_ca_eq, sqDistQ_affine]
        change (vRadQ (i.val + 1)) ^ 2 * _ + _ ≤
          (vRadQ (i.val + 1)) ^ 2 * sqDistQ pt.locPosQ
            (localCenterQ (prevGadgetState cfg i) (cfg i) 2)
        nlinarith [sq_nonneg (vRadQ (i.val + 1))]
    · have hwin_le : sqDistQ (VattaniPt.gadget i pt).posQ (cfgCenterQ cfg (localCenterIdx i w)) ≤
          maxWinSqQ pt * (vRadQ (i.val + 1)) ^ 2 := by
        rw [hwin_eq]
        have hle := local_winner_le_maxWinSq hv pt
        nlinarith [sq_nonneg (vRadQ (i.val + 1))]
      simp only [VattaniPt.gadgetIdx_gadget]
      have hmax_le : maxWinSqQ pt ≤ 324 / 100 := maxWinSqQ_le pt
      have hpt_x_le : (VattaniPt.gadget i pt).posQ.1 ≤ (207 / 100 : ℚ) * vRadQ (i.val + 1) := by
        have hP := vAnchorPQ_bounds i.val
        have hlocx : pt.locPosQ.1 ≤ 1 := (GadgetPt.locPosQ_fst_bounds pt).2
        simp only [VattaniPt.posQ_gadget]; nlinarith
      by_cases hright : 2 * i.val + 3 ≤ j.val
      · have hcx : (49 : ℚ) * vRadQ (i.val + 1) ≤ (cfgCenterQ cfg j).1 := by
          have hrho := vRhoQ_bounds
          have hsucc := vRadQ_succ (i.val + 1)
          by_cases hodd : j.val % 2 = 1
          · let k : Fin g := ⟨(j.val - 1) / 2, by omega⟩
            have hjk : j = ⟨2 * k.val + 1, by omega⟩ := Fin.ext (by simp [k]; omega)
            rw [hjk]
            have hb := cfgCenterQ_ce_bounds cfg k
            have hrm := vRadQ_mono (show i.val + 2 ≤ k.val + 1 by simp [k]; omega)
            nlinarith
          · let k : Fin g := ⟨(j.val - 2) / 2, by omega⟩
            have hjk : j = ⟨2 * k.val + 2, by omega⟩ := Fin.ext (by simp [k]; omega)
            rw [hjk]
            have hb := cfgCenterQ_ca_bounds cfg k
            have hrm := vRadQ_mono (show i.val + 2 ≤ k.val + 1 by simp [k]; omega)
            nlinarith
        have hdj : (46 : ℚ) ^ 2 * (vRadQ (i.val + 1)) ^ 2 ≤
            sqDistQ (VattaniPt.gadget i pt).posQ (cfgCenterQ cfg j) := by
          rw [sqDistQ_eq]
          nlinarith [sq_nonneg ((VattaniPt.gadget i pt).posQ.2 - (cfgCenterQ cfg j).2)]
        nlinarith [sq_nonneg (vRadQ (i.val + 1))]
      · have hjlt : j.val < 2 * i.val := by omega
        have hi1 : 1 ≤ i.val := by omega
        have hrho := vRhoQ_bounds
        have hri_pos := vRadQ_pos i.val
        have hri_succ : vRadQ (i.val + 1) = vRhoQ * vRadQ i.val := vRadQ_succ i.val
        have hS_prev : (vAnchorSQ i.val).1 = (vAnchorPQ (i.val - 1)).1 + vRadQ i.val := by
          have hi_eq : i.val = (i.val - 1) + 1 := by omega
          conv_lhs => rw [hi_eq, vAnchorSQ_succ]
          rw [← hi_eq]
        have hcx_le : (cfgCenterQ cfg j).1 ≤
            (vAnchorSQ i.val).1 - (85 / 100 : ℚ) * vRadQ i.val := by
          by_cases hj0 : j.val = 0
          · have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj0
            rw [hjeq]
            have h0 := cfgCenterQ_zero_bounds cfg
            have hPprev := vAnchorPQ_bounds (i.val - 1)
            have hrm := vRadQ_mono (show 1 ≤ i.val by omega)
            rw [show i.val - 1 + 1 = i.val by omega] at hPprev
            nlinarith
          · by_cases hj_ce : j.val = 2 * i.val - 1
            · let k : Fin g := ⟨i.val - 1, by omega⟩
              have hjk : j = ⟨2 * k.val + 1, by omega⟩ := Fin.ext (by simp [k]; omega)
              rw [hjk, cfgCenterQ_ce_eq]
              have hloc := ceLocQ_caLocQ_bounds (cfg k)
              have hk1 : k.val + 1 = i.val := by simp [k]; omega
              rw [hk1]; nlinarith
            · have hPprev := vAnchorPQ_bounds (i.val - 1)
              rw [show i.val - 1 + 1 = i.val by omega] at hPprev
              have hprev_succ : vRadQ i.val = vRhoQ * vRadQ (i.val - 1) := by
                have := vRadQ_succ (i.val - 1)
                rwa [show i.val - 1 + 1 = i.val by omega] at this
              by_cases hodd : j.val % 2 = 1
              · let k : Fin g := ⟨(j.val - 1) / 2, by omega⟩
                have hjk : j = ⟨2 * k.val + 1, by omega⟩ := Fin.ext (by simp [k]; omega)
                rw [hjk]
                have hb := cfgCenterQ_ce_bounds cfg k
                have hrm := vRadQ_mono (show k.val + 1 ≤ i.val - 1 by simp [k]; omega)
                nlinarith
              · let k : Fin g := ⟨(j.val - 2) / 2, by omega⟩
                have hjk : j = ⟨2 * k.val + 2, by omega⟩ := Fin.ext (by simp [k]; omega)
                rw [hjk]
                have hb := cfgCenterQ_ca_bounds cfg k
                have hrm := vRadQ_mono (show k.val + 1 ≤ i.val - 1 by simp [k]; omega)
                nlinarith
        have hsf := vStepFactor_bounds
        have hgapP : (10419 / 10000 : ℚ) * vRadQ (i.val + 1) ≤
            (vAnchorPQ i.val).1 - (cfgCenterQ cfg j).1 := by
          have hPeq : (vAnchorPQ i.val).1 =
              (vAnchorSQ i.val).1 + (1 - vEpsQ) * vRfacQ * vRadQ (i.val + 1) := rfl
          have h493 : vRadQ (i.val + 1) ≤ (493 / 10 : ℚ) * vRadQ i.val := by
            rw [hri_succ]; nlinarith
          nlinarith
        have hlocx0 : (0 : ℚ) ≤ pt.locPosQ.1 := (GadgetPt.locPosQ_fst_bounds pt).1
        have hdx_lin : (10419 / 10000 + pt.locPosQ.1) * vRadQ (i.val + 1) ≤
            (VattaniPt.gadget i pt).posQ.1 - (cfgCenterQ cfg j).1 := by
          simp only [VattaniPt.posQ_gadget]; linarith
        have hdx_sq : ((10419 / 10000 + pt.locPosQ.1) * vRadQ (i.val + 1)) ^ 2 ≤
            ((VattaniPt.gadget i pt).posQ.1 - (cfgCenterQ cfg j).1) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hdx_lin 2
        have hgap_pt : (maxWinSqQ pt + (2 / 1000000 : ℚ)) * (vRadQ (i.val + 1)) ^ 2 ≤
            ((10419 / 10000 + pt.locPosQ.1) * vRadQ (i.val + 1)) ^ 2 := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (local_left_gap_sq pt) (sq_nonneg _)
        have hdj : ((VattaniPt.gadget i pt).posQ.1 - (cfgCenterQ cfg j).1) ^ 2 ≤
            sqDistQ (VattaniPt.gadget i pt).posQ (cfgCenterQ cfg j) := by
          rw [sqDistQ_eq]
          linarith only [sq_nonneg ((VattaniPt.gadget i pt).posQ.2 - (cfgCenterQ cfg j).2)]
        linarith only [hwin_le, hgap_pt, hdx_sq, hdj]

/-- Soundness of one Lloyd `k`-means step in `ℝ²`: under every valid configuration `cfg`, each
point's unique nearest center in `cfgCenter cfg` is `cfgOwner (vattaniStep cfg) p`, with squared
Euclidean distance gap at least `(2 / 1000000) * (vRad p.gadgetIdx)^2`. -/
theorem vattani_kmeans_step_sound {g : ℕ} {cfg : Fin g → GadgetState}
    (hcfg : IsValidConfig cfg) (p : VattaniPt g) (j : Fin (2 * g + 1))
    (hj : j ≠ cfgOwner (vattaniStep cfg) p) :
    sqEuclidDist p.pos (cfgCenter cfg (cfgOwner (vattaniStep cfg) p)) +
      (2 / 1000000 : ℝ) * (vRad p.gadgetIdx) ^ 2 ≤
      sqEuclidDist p.pos (cfgCenter cfg j) := by
  have hQ := vattani_kmeans_step_gapQ hcfg p j hj
  simp only [VattaniPt.pos_eq_pt2Q, cfgCenter, sqEuclidDist_pt2Q, vRad_eq_cast]
  have hR : ((sqDistQ p.posQ (cfgCenterQ cfg (cfgOwner (vattaniStep cfg) p)) +
      (2 / 1000000 : ℚ) * (vRadQ p.gadgetIdx) ^ 2 : ℚ) : ℝ) ≤
      (sqDistQ p.posQ (cfgCenterQ cfg j) : ℝ) := by exact_mod_cast hQ
  push_cast at hR
  exact hR

/-- Explicit constant `α = 80` for Observation `obs:instanceprop` part 1. -/
@[expose]
def vattaniAlpha : ℝ := 80

theorem vattaniAlpha_eq : vattaniAlpha = 80 := rfl
theorem vattaniAlpha_pos : (0 : ℝ) < vattaniAlpha := by unfold vattaniAlpha; norm_num

/-- Explicit constant `β = 5 * 10⁻⁹` for Observation `obs:instanceprop` part 2. -/
@[expose]
noncomputable def vattaniBeta : ℝ := 1 / 200000000

theorem vattaniBeta_eq : vattaniBeta = 1 / 200000000 := rfl
theorem vattaniBeta_pos : (0 : ℝ) < vattaniBeta := by unfold vattaniBeta; norm_num
theorem vattaniBeta_lt : vattaniBeta < 1 / 10000 := by unfold vattaniBeta; norm_num

/-- Observation `obs:instanceprop` part 1 (`main.tex:455-457`): for any valid configuration `cfg`,
any point `p ∈ G_i`, and any center `c_{j'}` with `|j' - j| ≤ 1` (where `j` is the unique nearest
center to `p`), `‖p - c_{j'}‖ ≤ α * r_i` with `α = 80`. -/
theorem vattani_instance_prop_one {g : ℕ} {cfg : Fin g → GadgetState}
    (p : VattaniPt g) (j' : Fin (2 * g + 1))
    (hadj : (cfgOwner (vattaniStep cfg) p).val ≤ j'.val + 1 ∧
            j'.val ≤ (cfgOwner (vattaniStep cfg) p).val + 1) :
    ‖p.pos - cfgCenter cfg j'‖ ≤ vattaniAlpha * vRad p.gadgetIdx := by
  have hsq : sqDistQ p.posQ (cfgCenterQ cfg j') ≤ (80 : ℚ) ^ 2 * (vRadQ p.gadgetIdx) ^ 2 := by
    have hrho := vRhoQ_bounds
    cases p with
    | ptF =>
      have hown : (cfgOwner (vattaniStep cfg) .ptF).val = 0 := rfl
      rw [hown] at hadj
      simp only [VattaniPt.posQ_ptF, VattaniPt.gadgetIdx_ptF, vRadQ_zero]
      by_cases hj0 : j'.val = 0
      · have hjeq : j' = ⟨0, by omega⟩ := Fin.ext hj0
        rw [hjeq]
        have h0 := cfgCenterQ_zero_bounds cfg
        have hr1 : vRadQ 1 = vRhoQ := vRadQ_one
        rw [hr1] at h0; rw [sqDistQ_eq]; dsimp only; rw [h0.2.2]; nlinarith
      · have hj1 : j'.val = 1 := by omega
        have hg : 0 < g := by omega
        have hjeq : j' = ⟨2 * (⟨0, hg⟩ : Fin g).val + 1, by omega⟩ := Fin.ext (by simp [hj1])
        rw [hjeq, cfgCenterQ_ce_eq]
        have hP0 := vAnchorPQ_zero_eq
        have hsf := vStepFactor_bounds
        have hloc := ceLocQ_caLocQ_bounds (cfg ⟨0, hg⟩)
        have hr1 : vRadQ 1 = vRhoQ := vRadQ_one
        rw [hP0, hr1, sqDistQ_eq]; dsimp only
        have hx : 0 ≤ (1 - vEpsQ) * vRfacQ * vRhoQ + vRhoQ * (ceLocQ (cfg ⟨0, hg⟩)).1 ∧
            (1 - vEpsQ) * vRfacQ * vRhoQ + vRhoQ * (ceLocQ (cfg ⟨0, hg⟩)).1 ≤ 59 := by
          constructor <;> nlinarith
        have hy : 0 ≤ 0 + vRhoQ * (ceLocQ (cfg ⟨0, hg⟩)).2 ∧
            0 + vRhoQ * (ceLocQ (cfg ⟨0, hg⟩)).2 ≤ 53 := by
          constructor <;> nlinarith
        nlinarith
    | gadget i pt =>
      have hown := cfgOwner_vattaniStep_gadget cfg i pt
      have hown_le : (cfgOwner (vattaniStep cfg) (.gadget i pt)).val ≤ 2 * i.val + 2 := by
        rw [hown]
        generalize localOwner (localNextState (prevGadgetState cfg i) (cfg i)) pt = w
        fin_cases w <;> simp [localCenterIdx]
      have hP := vAnchorPQ_bounds i.val
      have hr := vRadQ_pos (i.val + 1)
      have hptx : (10249 / 10000 : ℚ) * vRadQ (i.val + 1) ≤ (VattaniPt.gadget i pt).posQ.1 ∧
          (VattaniPt.gadget i pt).posQ.1 ≤ (207 / 100 : ℚ) * vRadQ (i.val + 1) := by
        have hlocx := GadgetPt.locPosQ_fst_bounds pt
        simp only [VattaniPt.posQ_gadget]; constructor <;> nlinarith
      have hpty : (-1 / 2 : ℚ) * vRadQ (i.val + 1) ≤ (VattaniPt.gadget i pt).posQ.2 ∧
          (VattaniPt.gadget i pt).posQ.2 ≤ (143 / 100 : ℚ) * vRadQ (i.val + 1) := by
        have hlocy := GadgetPt.locPosQ_snd_bounds pt
        simp only [VattaniPt.posQ_gadget]; constructor <;> nlinarith
      simp only [VattaniPt.gadgetIdx_gadget]
      by_cases hj_big : j'.val = 2 * i.val + 3
      · let k : Fin g := ⟨i.val + 1, by omega⟩
        have hjk : j' = ⟨2 * k.val + 1, by omega⟩ := Fin.ext (by simp [k]; omega)
        rw [hjk, cfgCenterQ_ce_eq]
        have hPk := vAnchorPQ_bounds (i.val + 1)
        have hloc := ceLocQ_caLocQ_bounds (cfg k)
        have hrk : vRadQ (k.val + 1) = vRhoQ * vRadQ (i.val + 1) := vRadQ_succ (i.val + 1)
        have hkval : k.val = i.val + 1 := rfl
        rw [hkval, hrk]
        have hrk' : vRadQ (i.val + 1 + 1) = vRhoQ * vRadQ (i.val + 1) := vRadQ_succ (i.val + 1)
        rw [hrk'] at hPk
        have hcx : 0 ≤ (vAnchorPQ (i.val + 1)).1 + vRhoQ * vRadQ (i.val + 1) * (ceLocQ (cfg k)).1 ∧
            (vAnchorPQ (i.val + 1)).1 + vRhoQ * vRadQ (i.val + 1) * (ceLocQ (cfg k)).1 ≤
              (602 / 10 : ℚ) * vRadQ (i.val + 1) := by
          constructor <;> nlinarith
        have hcy : 0 ≤ (vAnchorPQ (i.val + 1)).2 + vRhoQ * vRadQ (i.val + 1) * (ceLocQ (cfg k)).2 ∧
            (vAnchorPQ (i.val + 1)).2 + vRhoQ * vRadQ (i.val + 1) * (ceLocQ (cfg k)).2 ≤
              (533 / 10 : ℚ) * vRadQ (i.val + 1) := by
          constructor <;> nlinarith
        rw [sqDistQ_eq]; dsimp only
        have hdx : |(VattaniPt.gadget i pt).posQ.1 -
            ((vAnchorPQ (i.val + 1)).1 + vRhoQ * vRadQ (i.val + 1) * (ceLocQ (cfg k)).1)| ≤
            (592 / 10 : ℚ) * vRadQ (i.val + 1) :=
          abs_le.mpr ⟨by linarith only [hptx.1, hcx.2, hr], by linarith only [hptx.2, hcx.1, hr]⟩
        have hdy : |(VattaniPt.gadget i pt).posQ.2 -
            ((vAnchorPQ (i.val + 1)).2 + vRhoQ * vRadQ (i.val + 1) * (ceLocQ (cfg k)).2)| ≤
            (538 / 10 : ℚ) * vRadQ (i.val + 1) :=
          abs_le.mpr ⟨by linarith only [hpty.1, hcy.2, hr], by linarith only [hpty.2, hcy.1, hr]⟩
        have hdx2 : ((VattaniPt.gadget i pt).posQ.1 -
            ((vAnchorPQ (i.val + 1)).1 + vRhoQ * vRadQ (i.val + 1) * (ceLocQ (cfg k)).1)) ^ 2 ≤
            ((592 / 10 : ℚ) * vRadQ (i.val + 1)) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdx 2
        have hdy2 : ((VattaniPt.gadget i pt).posQ.2 -
            ((vAnchorPQ (i.val + 1)).2 + vRhoQ * vRadQ (i.val + 1) * (ceLocQ (cfg k)).2)) ^ 2 ≤
            ((538 / 10 : ℚ) * vRadQ (i.val + 1)) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdy 2
        nlinarith only [hdx2, hdy2, sq_nonneg (vRadQ (i.val + 1))]
      · have hcb : 0 ≤ (cfgCenterQ cfg j').1 ∧
            (cfgCenterQ cfg j').1 ≤ (308 / 100 : ℚ) * vRadQ (i.val + 1) ∧
            (-1 / 2 : ℚ) * vRadQ (i.val + 1) ≤ (cfgCenterQ cfg j').2 ∧
            (cfgCenterQ cfg j').2 ≤ (108 / 100 : ℚ) * vRadQ (i.val + 1) := by
          by_cases hj0 : j'.val = 0
          · have hjeq : j' = ⟨0, by omega⟩ := Fin.ext hj0
            rw [hjeq]
            have h0 := cfgCenterQ_zero_bounds cfg
            have hrm := vRadQ_mono (show 1 ≤ i.val + 1 by omega)
            rw [h0.2.2]
            refine ⟨h0.1, by linarith only [h0.2.1, hrm, hr], by linarith only [hr],
              by linarith only [hr]⟩
          · by_cases hodd : j'.val % 2 = 1
            · let k : Fin g := ⟨(j'.val - 1) / 2, by omega⟩
              have hjk : j' = ⟨2 * k.val + 1, by omega⟩ := Fin.ext (by simp [k]; omega)
              rw [hjk]
              have hb := cfgCenterQ_ce_bounds cfg k
              have hrm := vRadQ_mono (show k.val + 1 ≤ i.val + 1 by simp [k]; omega)
              have hrk := vRadQ_pos (k.val + 1)
              refine ⟨by linarith only [hb.1, hrk], by linarith only [hb.2.1, hrm],
                by linarith only [hb.2.2.1, hrm], by linarith only [hb.2.2.2, hrm]⟩
            · let k : Fin g := ⟨(j'.val - 2) / 2, by omega⟩
              have hjk : j' = ⟨2 * k.val + 2, by omega⟩ := Fin.ext (by simp [k]; omega)
              rw [hjk]
              have hb := cfgCenterQ_ca_bounds cfg k
              have hrm := vRadQ_mono (show k.val + 1 ≤ i.val + 1 by simp [k]; omega)
              have hrk := vRadQ_pos (k.val + 1)
              refine ⟨by linarith only [hb.1, hrk], by linarith only [hb.2.1, hrm],
                by linarith only [hb.2.2.1, hrm], by linarith only [hb.2.2.2, hrm]⟩
        rw [sqDistQ_eq]
        have hdx : |(VattaniPt.gadget i pt).posQ.1 - (cfgCenterQ cfg j').1| ≤
            (4 : ℚ) * vRadQ (i.val + 1) :=
          abs_le.mpr ⟨by linarith only [hptx.1, hcb.2.1, hr], by linarith only [hptx.2, hcb.1, hr]⟩
        have hdy : |(VattaniPt.gadget i pt).posQ.2 - (cfgCenterQ cfg j').2| ≤
            (4 : ℚ) * vRadQ (i.val + 1) :=
          abs_le.mpr ⟨by linarith only [hpty.1, hcb.2.2.2, hr],
            by linarith only [hpty.2, hcb.2.2.1, hr]⟩
        have hdx2 : ((VattaniPt.gadget i pt).posQ.1 - (cfgCenterQ cfg j').1) ^ 2 ≤
            ((4 : ℚ) * vRadQ (i.val + 1)) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdx 2
        have hdy2 : ((VattaniPt.gadget i pt).posQ.2 - (cfgCenterQ cfg j').2) ^ 2 ≤
            ((4 : ℚ) * vRadQ (i.val + 1)) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdy 2
        nlinarith only [hdx2, hdy2, sq_nonneg (vRadQ (i.val + 1))]
  have hsqR : ‖p.pos - cfgCenter cfg j'‖ ^ 2 ≤ (vattaniAlpha * vRad p.gadgetIdx) ^ 2 := by
    have h1 : sqEuclidDist p.pos (cfgCenter cfg j') = (sqDistQ p.posQ (cfgCenterQ cfg j') : ℝ) := by
      simp [VattaniPt.pos_eq_pt2Q, cfgCenter, sqEuclidDist_pt2Q]
    rw [← sqEuclidDist_eq_norm_sq, h1, vattaniAlpha, vRad_eq_cast]
    have hQ' : (sqDistQ p.posQ (cfgCenterQ cfg j') : ℝ) ≤
        ((80 : ℚ) ^ 2 * (vRadQ p.gadgetIdx) ^ 2 : ℚ) := by exact_mod_cast hsq
    push_cast at hQ'; linarith
  nlinarith [norm_nonneg (p.pos - cfgCenter cfg j'),
    mul_nonneg vattaniAlpha_pos.le (vRad_pos p.gadgetIdx).le]

/-- Upper bound `‖p - c*‖ ≤ 2 * r_{gadget(p)}` on the distance to the unique nearest center. -/
private theorem vattani_winner_dist_le {g : ℕ} {cfg : Fin g → GadgetState}
    (hcfg : IsValidConfig cfg) (p : VattaniPt g) :
    ‖p.pos - cfgCenter cfg (cfgOwner (vattaniStep cfg) p)‖ ≤ 2 * vRad p.gadgetIdx := by
  have hsqQ : sqDistQ p.posQ (cfgCenterQ cfg (cfgOwner (vattaniStep cfg) p)) ≤
      4 * (vRadQ p.gadgetIdx) ^ 2 := by
    cases p with
    | ptF =>
      have h0 := cfgCenterQ_zero_bounds cfg
      have hr1 : vRadQ 1 = vRhoQ := vRadQ_one
      have hrho := vRhoQ_bounds
      rw [hr1] at h0
      simp only [VattaniPt.posQ_ptF, VattaniPt.gadgetIdx_ptF, cfgOwner, vRadQ_zero]
      rw [sqDistQ_eq]; dsimp only; rw [h0.2.2]; nlinarith
    | gadget i pt =>
      have hv := validAdjPair_prevGadgetState hcfg i
      rw [cfgOwner_vattaniStep_gadget]
      have hwin_eq_gen : ∀ w : Fin 3,
          sqDistQ (VattaniPt.gadget i pt).posQ (cfgCenterQ cfg (localCenterIdx i w)) =
            (vRadQ (i.val + 1)) ^ 2 * sqDistQ pt.locPosQ
              (localCenterQ (prevGadgetState cfg i) (cfg i) w) := by
        intro w
        fin_cases w
        · simp only [VattaniPt.posQ_gadget, localCenterIdx]
          rw [cfgCenterQ_prev_eq, sqDistQ_affine]; rfl
        · simp only [VattaniPt.posQ_gadget, localCenterIdx]
          rw [cfgCenterQ_ce_eq, sqDistQ_affine]; rfl
        · simp only [VattaniPt.posQ_gadget, localCenterIdx]
          rw [cfgCenterQ_ca_eq, sqDistQ_affine]; rfl
      rw [hwin_eq_gen]; simp only [VattaniPt.gadgetIdx_gadget]
      have hle := local_winner_le_maxWinSq hv pt
      have hmax : maxWinSqQ pt ≤ 4 := (maxWinSqQ_le pt).trans (by norm_num)
      nlinarith [sq_nonneg (vRadQ (i.val + 1))]
  have hsqR : ‖p.pos - cfgCenter cfg (cfgOwner (vattaniStep cfg) p)‖ ^ 2 ≤
      (2 * vRad p.gadgetIdx) ^ 2 := by
    have h1 : sqEuclidDist p.pos (cfgCenter cfg (cfgOwner (vattaniStep cfg) p)) =
        (sqDistQ p.posQ (cfgCenterQ cfg (cfgOwner (vattaniStep cfg) p)) : ℝ) := by
      simp [VattaniPt.pos_eq_pt2Q, cfgCenter, sqEuclidDist_pt2Q]
    rw [← sqEuclidDist_eq_norm_sq, h1, vRad_eq_cast]
    have hQ' : (sqDistQ p.posQ (cfgCenterQ cfg (cfgOwner (vattaniStep cfg) p)) : ℝ) ≤
        (4 * (vRadQ p.gadgetIdx) ^ 2 : ℚ) := by exact_mod_cast hsqQ
    push_cast at hQ'; linarith
  nlinarith [norm_nonneg (p.pos - cfgCenter cfg (cfgOwner (vattaniStep cfg) p)),
    vRad_pos p.gadgetIdx]

/-- Observation `obs:instanceprop` part 2 (`main.tex:458-460`): for any valid configuration `cfg`,
any index `i`, any point `p` lying in `G_{i-1}`, `G_i`, or `G_{i+1}`, and any center `j` distinct
from the unique nearest center `c*` of `p`, `‖p - c_j‖ - ‖p - c*‖ ≥ β * r_i` with `β = 5 * 10⁻⁹`. -/
theorem vattani_instance_prop_two {g : ℕ} {cfg : Fin g → GadgetState}
    (hcfg : IsValidConfig cfg) (i : ℕ) (p : VattaniPt g)
    (hnear : i ≤ p.gadgetIdx + 1 ∧ p.gadgetIdx ≤ i + 1)
    (j : Fin (2 * g + 1)) (hj : j ≠ cfgOwner (vattaniStep cfg) p) :
    vattaniBeta * vRad i ≤
      ‖p.pos - cfgCenter cfg j‖ - ‖p.pos - cfgCenter cfg (cfgOwner (vattaniStep cfg) p)‖ := by
  have hgap := vattani_kmeans_step_sound hcfg p j hj
  rw [sqEuclidDist_eq_norm_sq, sqEuclidDist_eq_norm_sq] at hgap
  have hwin := vattani_winner_dist_le hcfg p
  have hrp := vRad_pos p.gadgetIdx
  have hri_le : vRad i ≤ 50 * vRad p.gadgetIdx := by
    by_cases hle : i ≤ p.gadgetIdx
    · have hmR : vRad i ≤ vRad p.gadgetIdx := vRad_mono hle
      linarith
    · have hi_eq : i = p.gadgetIdx + 1 := by omega
      rw [hi_eq, vRad_succ]
      have hrho : (vRhoQ : ℝ) ≤ 50 := by exact_mod_cast (by linarith [vRhoQ_bounds.2] : vRhoQ ≤ 50)
      nlinarith
  set d1 := ‖p.pos - cfgCenter cfg (cfgOwner (vattaniStep cfg) p)‖
  set d2 := ‖p.pos - cfgCenter cfg j‖
  have hd1 : 0 ≤ d1 := norm_nonneg _
  have hd2 : 0 ≤ d2 := norm_nonneg _
  have hdiff_rp : (1 / 3000000 : ℝ) * vRad p.gadgetIdx ≤ d2 - d1 := by
    by_cases hbig : 4 * vRad p.gadgetIdx ≤ d2
    · linarith
    · have hsum : d2 + d1 ≤ 6 * vRad p.gadgetIdx := by linarith
      have hprod : (d2 - d1) * (d2 + d1) ≥ (2 / 1000000 : ℝ) * (vRad p.gadgetIdx) ^ 2 := by
        nlinarith
      nlinarith
  unfold vattaniBeta; linarith

end Papers.arxiv_2401_05841
