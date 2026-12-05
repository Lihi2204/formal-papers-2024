module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Béla Csaba, Judit Nagy-György, "On the
   Advice Complexity of Online Matching on the Line", arXiv:2408.11161,
   https://arxiv.org/abs/2408.11161, DOI: https://doi.org/10.46298/dmtcs.14125. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_11161.DivideCore

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

/-!
# Causal Online Routing and Advice Construction for `DIVIDE_k`

Online routing rules, canonical advice construction (`buildDivideAdvice`), and exact per-`(b, c)`
cardinality conservation for Algorithm `DIVIDE_k` in Section 3 (`main.tex:194-251`) of Csaba and
Nagy-György, *On the Advice Complexity of Online Matching on the Line* (`arXiv:2408.11161`).

## Main definitions

- `Papers.arxiv_2408_11161.unmarkedQuota`, `routedUnmarkedPrefix`, `isRoutedUnmarked`:
  causal online routing between block subroutines `A` and the marked subroutine `LR`.
- `Papers.arxiv_2408_11161.routedUnmarkedReq`, `routedMarkedReq`: routed request subsets.
- `Papers.arxiv_2408_11161.buildDivideAdvice`: canonical bounded advice payload for `(s, r)`.

## Main results

- `Papers.arxiv_2408_11161.orderEmbOfFin_initial_segment`: prefix agreement of sorted embeddings.
- `Papers.arxiv_2408_11161.buildDivideAdvice_bounded`: fixed-width validity of all advice fields.
- `Papers.arxiv_2408_11161.qL_le_qR`: within any block, `q_{b,L} ≤ q_{b,R}`.
- `Papers.arxiv_2408_11161.card_routedUnmarked_clampNat_eq`,
  `Papers.arxiv_2408_11161.card_routedUnmarked_eq_inside`,
  `Papers.arxiv_2408_11161.card_routedMarked_eq_outAll`,
  `Papers.arxiv_2408_11161.card_routedMarked_clampNat_eq`: exact cardinality conservation.
-/

public section

namespace Papers.arxiv_2408_11161

/-! ### Causal online routing and initial-segment embedding lemma -/

/-- Quota of requests in block `b : Fin k` with clamped value `c : ℕ` routed to the unmarked block
subroutine `A` (remaining requests at `(b, c)` are routed to `M`). -/
def unmarkedQuota (n k : ℕ) (adv : DivideAdvice k) (b : Fin k) (c : ℕ) : ℕ :=
  if hL : 0 < b.1 then
    if 0 < adv.mL ⟨b.1 - 1, by omega⟩ ∧ c < adv.qL ⟨b.1 - 1, by omega⟩ then 0
    else if hR : b.1 < k - 1 then
      if 0 < adv.mR ⟨b.1, hR⟩ ∧ adv.qR ⟨b.1, hR⟩ < c then 0
      else if 0 < adv.mL ⟨b.1 - 1, by omega⟩ ∧ c = adv.qL ⟨b.1 - 1, by omega⟩ then
        adv.dL ⟨b.1 - 1, by omega⟩
      else if 0 < adv.mR ⟨b.1, hR⟩ ∧ c = adv.qR ⟨b.1, hR⟩ then adv.dR ⟨b.1, hR⟩
      else n
    else if 0 < adv.mL ⟨b.1 - 1, by omega⟩ ∧ c = adv.qL ⟨b.1 - 1, by omega⟩ then
      adv.dL ⟨b.1 - 1, by omega⟩
    else n
  else if hR : b.1 < k - 1 then
    if 0 < adv.mR ⟨b.1, hR⟩ ∧ adv.qR ⟨b.1, hR⟩ < c then 0
    else if 0 < adv.mR ⟨b.1, hR⟩ ∧ c = adv.qR ⟨b.1, hR⟩ then adv.dR ⟨b.1, hR⟩
    else n
  else n

/-- Online routing decision at step `t ≤ i` using only the prefix `reqPrefix : Fin (i + 1) → ℝ`:
returns `true` if request `t` is routed to unmarked block `A`, and `false` if routed to `M`. -/
noncomputable def routedUnmarkedPrefix {n : ℕ} (s : Fin n → ℝ) (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (N : ℕ) (adv : DivideAdvice k) (i : Fin n) (reqPrefix : Fin (i.1 + 1) → ℝ)
    (t : Fin (i.1 + 1)) : Bool := by
  classical
  let b := requestBlock s k hk hkn (reqPrefix t)
  let c := clampRealNat N (reqPrefix t)
  let seen := (Finset.univ.filter fun u : Fin (i.1 + 1) ↦
    u.1 < t.1 ∧ requestBlock s k hk hkn (reqPrefix u) = b ∧
    clampRealNat N (reqPrefix u) = c).card
  exact decide (seen < unmarkedQuota n k adv b c)

/-- Global routing decision on full request array `r : Fin n → ℝ` (agrees identically with
`routedUnmarkedPrefix` on every prefix). -/
noncomputable def isRoutedUnmarked {n : ℕ} (s : Fin n → ℝ) (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (N : ℕ) (adv : DivideAdvice k) (r : Fin n → ℝ) (t : Fin n) : Bool := by
  classical
  let b := requestBlock s k hk hkn (r t)
  let c := clampRealNat N (r t)
  let seen := (Finset.univ.filter fun u : Fin n ↦
    u.1 < t.1 ∧ requestBlock s k hk hkn (r u) = b ∧ clampRealNat N (r u) = c).card
  exact decide (seen < unmarkedQuota n k adv b c)

/-- Causality agreement: `routedUnmarkedPrefix` on the prefix of `r` agrees identically with
`isRoutedUnmarked`. -/
theorem routedUnmarkedPrefix_eq_isRoutedUnmarked {n : ℕ} (s : Fin n → ℝ) {k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (N : ℕ) (adv : DivideAdvice k) (r : Fin n → ℝ)
    (i : Fin n) (t : Fin (i.1 + 1)) :
    routedUnmarkedPrefix s k hk hkn N adv i (fun u ↦ r ⟨u.1, by omega⟩) t =
      isRoutedUnmarked s k hk hkn N adv r ⟨t.1, by omega⟩ := by
  classical
  unfold routedUnmarkedPrefix isRoutedUnmarked
  dsimp only
  congr 1
  have hcard :
      (Finset.univ.filter fun u : Fin (i.1 + 1) ↦
        u.1 < t.1 ∧ requestBlock s k hk hkn (r ⟨u.1, by omega⟩) =
          requestBlock s k hk hkn (r ⟨t.1, by omega⟩) ∧
        clampRealNat N (r ⟨u.1, by omega⟩) = clampRealNat N (r ⟨t.1, by omega⟩)).card =
      (Finset.univ.filter fun u : Fin n ↦
        u.1 < t.1 ∧ requestBlock s k hk hkn (r u) =
          requestBlock s k hk hkn (r ⟨t.1, by omega⟩) ∧
        clampRealNat N (r u) = clampRealNat N (r ⟨t.1, by omega⟩)).card := by
    refine Finset.card_bij (fun u _ ↦ (⟨u.1, by omega⟩ : Fin n)) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact hu
    · intro a _ b _ hab
      have hval := congrArg Fin.val hab
      dsimp only at hval
      exact Fin.ext hval
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      refine ⟨⟨u.1, by omega⟩, ?_, Fin.ext rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hu
  simp only [hcard]

/-- Set of requests routed to unmarked block `b : Fin k`. -/
noncomputable def routedUnmarkedReq {n : ℕ} (s : Fin n → ℝ) (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (N : ℕ) (adv : DivideAdvice k) (r : Fin n → ℝ) (b : Fin k) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun t : Fin n ↦
    isRoutedUnmarked s k hk hkn N adv r t = true ∧ requestBlock s k hk hkn (r t) = b

/-- Membership in `routedUnmarkedReq`. -/
theorem mem_routedUnmarkedReq {n : ℕ} {s : Fin n → ℝ} {k : ℕ} {hk : 1 ≤ k} {hkn : k ≤ n}
    {N : ℕ} {adv : DivideAdvice k} {r : Fin n → ℝ} {b : Fin k} {t : Fin n} :
    t ∈ routedUnmarkedReq s k hk hkn N adv r b ↔
      isRoutedUnmarked s k hk hkn N adv r t = true ∧ requestBlock s k hk hkn (r t) = b := by
  classical
  simp [routedUnmarkedReq]

/-- Set of requests routed to the marked pool `M`. -/
noncomputable def routedMarkedReq {n : ℕ} (s : Fin n → ℝ) (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (N : ℕ) (adv : DivideAdvice k) (r : Fin n → ℝ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun t : Fin n ↦ isRoutedUnmarked s k hk hkn N adv r t = false

/-- Membership in `routedMarkedReq`. -/
theorem mem_routedMarkedReq {n : ℕ} {s : Fin n → ℝ} {k : ℕ} {hk : 1 ≤ k} {hkn : k ≤ n}
    {N : ℕ} {adv : DivideAdvice k} {r : Fin n → ℝ} {t : Fin n} :
    t ∈ routedMarkedReq s k hk hkn N adv r ↔
      isRoutedUnmarked s k hk hkn N adv r t = false := by
  classical
  simp [routedMarkedReq]

/-- Initial-segment lemma for `Finset.orderEmbOfFin`: if `A` is a downward-closed subset of
`B ⊆ Fin n`, then `A.orderEmbOfFin` agrees with the initial prefix of `B.orderEmbOfFin`. -/
theorem orderEmbOfFin_initial_segment {n : ℕ} {A B : Finset (Fin n)} (hAB : A ⊆ B)
    (hdown : ∀ x ∈ B, ∀ y ∈ A, x ≤ y → x ∈ A)
    (v : Fin A.card) :
    A.orderEmbOfFin rfl v =
      B.orderEmbOfFin rfl ⟨v.1, lt_of_lt_of_le v.2 (Finset.card_le_card hAB)⟩ := by
  let g : Fin A.card ↪o Fin n :=
    (Fin.castLEOrderEmb (Finset.card_le_card hAB)).trans (B.orderEmbOfFin rfl)
  have hg_mem : ∀ u : Fin A.card, g u ∈ A := by
    intro u
    by_contra hnot
    have hsub : A ⊆ (Finset.univ.filter fun w : Fin B.card ↦ w.1 < u.1).image
        (B.orderEmbOfFin rfl) := by
      intro y hy
      have hyB : y ∈ B := hAB hy
      have hy_range : y ∈ Set.range (B.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact hyB
      rcases hy_range with ⟨w, rfl⟩
      refine Finset.mem_image.mpr ⟨w, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hge
      push Not at hge
      have hle : g u ≤ B.orderEmbOfFin rfl w :=
        (B.orderEmbOfFin rfl).monotone (Fin.mk_le_mk.mpr hge)
      have hguB : g u ∈ B := Finset.orderEmbOfFin_mem B rfl _
      exact hnot (hdown (g u) hguB _ hy hle)
    have hcard := Finset.card_le_card hsub
    have huB : u.1 ≤ B.card := le_trans (le_of_lt u.2) (Finset.card_le_card hAB)
    have hflt := card_filter_fin_lt huB
    have hle2 := Finset.card_image_le (f := B.orderEmbOfFin rfl)
      (s := Finset.univ.filter fun w : Fin B.card ↦ w.1 < u.1)
    omega
  have heq : ⇑g = ⇑(A.orderEmbOfFin rfl) :=
    Finset.orderEmbOfFin_unique rfl hg_mem g.strictMono
  exact (congrFun heq v).symm

/-! ### Construction of canonical `DivideAdvice` from an integer-request instance -/

/-- Phase-1 advice (all fields except `eOverlap` and `bRightZero`), which already determines
online routing and `markedServers`. -/
noncomputable def buildDivideAdviceBase {n : ℕ} (s : Fin n → ℝ) (k : ℕ) (hk : 1 ≤ k)
    (hkn : k ≤ n) (N : ℕ) (r : Fin n → ℤ) : DivideAdvice k := by
  classical
  let rR : Fin n → ℝ := fun i ↦ (r i : ℝ)
  let qR (b : Fin (k - 1)) : ℕ :=
    let S := (outRightBlock s k hk hkn rR b).image (fun i ↦ clampNat N (r i))
    if h : S.Nonempty then S.min' h else 0
  let qL (b : Fin (k - 1)) : ℕ :=
    let S := (outLeftBlock s k hk hkn rR b).image (fun i ↦ clampNat N (r i))
    if h : S.Nonempty then S.max' h else 0
  exact
    { qR := qR
      qL := qL
      dR := fun b ↦ ((insideBlock s k hk hkn rR ⟨b.1, by omega⟩).filter
          fun i ↦ clampNat N (r i) = qR b).card
      mR := fun b ↦ (outRightBlock s k hk hkn rR b).card
      dL := fun b ↦ ((insideBlock s k hk hkn rR ⟨b.1 + 1, by omega⟩).filter
          fun i ↦ clampNat N (r i) = qL b).card
      mL := fun b ↦ (outLeftBlock s k hk hkn rR b).card
      eOverlap := fun _ ↦ 0
      bRightZero := fun _ ↦ false }

/-- Full canonical advice payload for `DIVIDE_k`, filling in `eOverlap` and `bRightZero` from the
marked subinstance `(s_M, r_M)` determined by `buildDivideAdviceBase`. -/
noncomputable def buildDivideAdvice {n : ℕ} (s : Fin n → ℝ) (k : ℕ) (hk : 1 ≤ k)
    (hkn : k ≤ n) (N : ℕ) (r : Fin n → ℤ) : DivideAdvice k := by
  classical
  let rR : Fin n → ℝ := fun i ↦ (r i : ℝ)
  let base := buildDivideAdviceBase s k hk hkn N r
  let M_srv := markedServers n k base
  let M_req := routedMarkedReq s k hk hkn N base rR
  let m := M_srv.card
  let sM : Fin m → ℝ := fun t ↦ s (M_srv.orderEmbOfFin rfl t)
  let rM : Fin m → ℝ := fun t ↦
    if ht : t.1 < M_req.card then rR (M_req.orderEmbOfFin rfl ⟨t.1, ht⟩) else 0
  exact
    { qR := base.qR
      qL := base.qL
      dR := base.dR
      mR := base.mR
      dL := base.dL
      mL := base.mL
      eOverlap := fun b ↦
        if lrRightCount sM rM (base.qL b : ℝ) = 0 then n else lrLeftCount sM rM (base.qL b : ℝ)
      bRightZero := fun b ↦ decide (lrRightCount sM rM (boundaryMid s k hk hkn b) = 0) }

/-- `mR` field of `buildDivideAdvice`. -/
theorem buildDivideAdvice_mR {n : ℕ} (s : Fin n → ℝ) {k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) (N : ℕ) (r : Fin n → ℤ) (b : Fin (k - 1)) :
    (buildDivideAdvice s k hk hkn N r).mR b =
      (outRightBlock s k hk hkn (fun i ↦ (r i : ℝ)) b).card := by
  rfl

/-- `mL` field of `buildDivideAdvice`. -/
theorem buildDivideAdvice_mL {n : ℕ} (s : Fin n → ℝ) {k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) (N : ℕ) (r : Fin n → ℤ) (b : Fin (k - 1)) :
    (buildDivideAdvice s k hk hkn N r).mL b =
      (outLeftBlock s k hk hkn (fun i ↦ (r i : ℝ)) b).card := by
  rfl

/-- `markedServers` is identical for `buildDivideAdvice` and `buildDivideAdviceBase`. -/
theorem markedServers_buildDivideAdvice {n : ℕ} (s : Fin n → ℝ) {k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) (N : ℕ) (r : Fin n → ℤ) :
    markedServers n k (buildDivideAdvice s k hk hkn N r) =
      markedServers n k (buildDivideAdviceBase s k hk hkn N r) :=
  markedServers_congr rfl rfl

/-- `routedMarkedReq` is identical for `buildDivideAdvice` and `buildDivideAdviceBase`. -/
theorem routedMarkedReq_buildDivideAdvice {n : ℕ} (s : Fin n → ℝ) {k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) (N : ℕ) (r : Fin n → ℤ) :
    routedMarkedReq s k hk hkn N (buildDivideAdvice s k hk hkn N r) (fun i ↦ (r i : ℝ)) =
      routedMarkedReq s k hk hkn N (buildDivideAdviceBase s k hk hkn N r) (fun i ↦ (r i : ℝ)) := by
  rfl

/-- Every right-crossing request in block `b` has clamped value `≥ qR b`. -/
theorem buildDivideAdvice_qR_le {n : ℕ} (s : Fin n → ℝ) {k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) (N : ℕ) (r : Fin n → ℤ) {b : Fin (k - 1)} {i : Fin n}
    (hi : i ∈ outRightBlock s k hk hkn (fun j ↦ (r j : ℝ)) b) :
    0 < (buildDivideAdvice s k hk hkn N r).mR b ∧
      (buildDivideAdvice s k hk hkn N r).qR b ≤ clampNat N (r i) := by
  classical
  refine ⟨Finset.card_pos.mpr ⟨i, hi⟩, ?_⟩
  have hne : ((outRightBlock s k hk hkn (fun j ↦ (r j : ℝ)) b).image
      (fun j ↦ clampNat N (r j))).Nonempty :=
    ⟨clampNat N (r i), Finset.mem_image_of_mem (fun j ↦ clampNat N (r j)) hi⟩
  change (buildDivideAdviceBase s k hk hkn N r).qR b ≤ clampNat N (r i)
  unfold buildDivideAdviceBase
  dsimp only
  rw [dite_eq_left hne]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem (fun j ↦ clampNat N (r j)) hi)

/-- Every left-crossing request in block `b + 1` has clamped value `≤ qL b`. -/
theorem buildDivideAdvice_le_qL {n : ℕ} (s : Fin n → ℝ) {k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) (N : ℕ) (r : Fin n → ℤ) {b : Fin (k - 1)} {i : Fin n}
    (hi : i ∈ outLeftBlock s k hk hkn (fun j ↦ (r j : ℝ)) b) :
    0 < (buildDivideAdvice s k hk hkn N r).mL b ∧
      clampNat N (r i) ≤ (buildDivideAdvice s k hk hkn N r).qL b := by
  classical
  refine ⟨Finset.card_pos.mpr ⟨i, hi⟩, ?_⟩
  have hne : ((outLeftBlock s k hk hkn (fun j ↦ (r j : ℝ)) b).image
      (fun j ↦ clampNat N (r j))).Nonempty :=
    ⟨clampNat N (r i), Finset.mem_image_of_mem (fun j ↦ clampNat N (r j)) hi⟩
  change clampNat N (r i) ≤ (buildDivideAdviceBase s k hk hkn N r).qL b
  unfold buildDivideAdviceBase
  dsimp only
  rw [dite_eq_left hne]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem (fun j ↦ clampNat N (r j)) hi)

/-- `eOverlap` field of `buildDivideAdvice` in terms of `(sM, rM)`. -/
theorem buildDivideAdvice_eOverlap {n : ℕ} (s : Fin n → ℝ) {k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) (N : ℕ) (r : Fin n → ℤ)
    (hM : (routedMarkedReq s k hk hkn N (buildDivideAdvice s k hk hkn N r)
        (fun i ↦ (r i : ℝ))).card =
      (markedServers n k (buildDivideAdvice s k hk hkn N r)).card)
    (b : Fin (k - 1)) :
    let rR : Fin n → ℝ := fun i ↦ (r i : ℝ)
    let adv := buildDivideAdvice s k hk hkn N r
    let sM := s ∘ (markedServers n k adv).orderEmbOfFin rfl
    let rM := rR ∘ (routedMarkedReq s k hk hkn N adv rR).orderEmbOfFin hM
    adv.eOverlap b =
      if lrRightCount sM rM (adv.qL b : ℝ) = 0 then n else lrLeftCount sM rM (adv.qL b : ℝ) := by
  classical
  intro rR adv sM rM
  have hMsrv : markedServers n k (buildDivideAdviceBase s k hk hkn N r) = markedServers n k adv :=
    (markedServers_buildDivideAdvice s hk hkn N r).symm
  have hMreq : routedMarkedReq s k hk hkn N (buildDivideAdviceBase s k hk hkn N r) rR =
      routedMarkedReq s k hk hkn N adv rR :=
    (routedMarkedReq_buildDivideAdvice s hk hkn N r).symm
  have hcast : ∀ (S₁ S₂ : Finset (Fin n)) (R₁ R₂ : Finset (Fin n))
      (hS : S₁ = S₂) (hR : R₁ = R₂) (hcard : R₂.card = S₂.card) (x : ℝ),
      (let s₁ : Fin S₁.card → ℝ := fun t ↦ s (S₁.orderEmbOfFin rfl t)
       let r₁ : Fin S₁.card → ℝ := fun t ↦
         if ht : t.1 < R₁.card then rR (R₁.orderEmbOfFin rfl ⟨t.1, ht⟩) else 0
       if lrRightCount s₁ r₁ x = 0 then n else lrLeftCount s₁ r₁ x) =
      (let s₂ := s ∘ S₂.orderEmbOfFin rfl
       let r₂ := rR ∘ R₂.orderEmbOfFin hcard
       if lrRightCount s₂ r₂ x = 0 then n else lrLeftCount s₂ r₂ x) := by
    rintro S _ R _ rfl rfl hcard x
    dsimp only
    have hr_eq : (fun t : Fin S.card ↦
        if ht : t.1 < R.card then rR (R.orderEmbOfFin rfl ⟨t.1, ht⟩) else 0) =
        rR ∘ R.orderEmbOfFin hcard := by
      ext t
      have ht : t.1 < R.card := by omega
      rw [dite_eq_left ht]
      have hord : ∀ (m₁ m₂ : ℕ) (h1 : R.card = m₁) (h2 : R.card = m₂) (hm : m₁ = m₂)
          (a : Fin m₁), R.orderEmbOfFin h1 a = R.orderEmbOfFin h2 ⟨a.1, by omega⟩ := by
        rintro m _ h1 h2 rfl a; rfl
      exact congrArg rR (hord R.card S.card rfl hcard hcard ⟨t.1, ht⟩)
    rw [hr_eq]
    rfl
  exact hcast _ _ _ _ hMsrv hMreq hM (adv.qL b : ℝ)

/-- `bRightZero` field of `buildDivideAdvice` in terms of `(sM, rM)`. -/
theorem buildDivideAdvice_bRightZero {n : ℕ} (s : Fin n → ℝ) {k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) (N : ℕ) (r : Fin n → ℤ)
    (hM : (routedMarkedReq s k hk hkn N (buildDivideAdvice s k hk hkn N r)
        (fun i ↦ (r i : ℝ))).card =
      (markedServers n k (buildDivideAdvice s k hk hkn N r)).card)
    (b : Fin (k - 1)) :
    let rR : Fin n → ℝ := fun i ↦ (r i : ℝ)
    let adv := buildDivideAdvice s k hk hkn N r
    let sM := s ∘ (markedServers n k adv).orderEmbOfFin rfl
    let rM := rR ∘ (routedMarkedReq s k hk hkn N adv rR).orderEmbOfFin hM
    adv.bRightZero b = decide (lrRightCount sM rM (boundaryMid s k hk hkn b) = 0) := by
  classical
  intro rR adv sM rM
  have hMsrv : markedServers n k (buildDivideAdviceBase s k hk hkn N r) = markedServers n k adv :=
    (markedServers_buildDivideAdvice s hk hkn N r).symm
  have hMreq : routedMarkedReq s k hk hkn N (buildDivideAdviceBase s k hk hkn N r) rR =
      routedMarkedReq s k hk hkn N adv rR :=
    (routedMarkedReq_buildDivideAdvice s hk hkn N r).symm
  have hcast : ∀ (S₁ S₂ : Finset (Fin n)) (R₁ R₂ : Finset (Fin n))
      (hS : S₁ = S₂) (hR : R₁ = R₂) (hcard : R₂.card = S₂.card) (x : ℝ),
      (let s₁ : Fin S₁.card → ℝ := fun t ↦ s (S₁.orderEmbOfFin rfl t)
       let r₁ : Fin S₁.card → ℝ := fun t ↦
         if ht : t.1 < R₁.card then rR (R₁.orderEmbOfFin rfl ⟨t.1, ht⟩) else 0
       decide (lrRightCount s₁ r₁ x = 0)) =
      (let s₂ := s ∘ S₂.orderEmbOfFin rfl
       let r₂ := rR ∘ R₂.orderEmbOfFin hcard
       decide (lrRightCount s₂ r₂ x = 0)) := by
    rintro S _ R _ rfl rfl hcard x
    dsimp only
    have hr_eq : (fun t : Fin S.card ↦
        if ht : t.1 < R.card then rR (R.orderEmbOfFin rfl ⟨t.1, ht⟩) else 0) =
        rR ∘ R.orderEmbOfFin hcard := by
      ext t
      have ht : t.1 < R.card := by omega
      rw [dite_eq_left ht]
      have hord : ∀ (m₁ m₂ : ℕ) (h1 : R.card = m₁) (h2 : R.card = m₂) (hm : m₁ = m₂)
          (a : Fin m₁), R.orderEmbOfFin h1 a = R.orderEmbOfFin h2 ⟨a.1, by omega⟩ := by
        rintro m _ h1 h2 rfl a; rfl
      exact congrArg rR (hord R.card S.card rfl hcard hcard ⟨t.1, ht⟩)
    rw [hr_eq]
    rfl
  exact hcast _ _ _ _ hMsrv hMreq hM (boundaryMid s k hk hkn b)

/-- `buildDivideAdvice` satisfies `DivideAdvice.Bounded n N`. -/
theorem buildDivideAdvice_bounded {n : ℕ} (s : Fin n → ℝ) {k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) (N : ℕ) (r : Fin n → ℤ) :
    (buildDivideAdvice s k hk hkn N r).Bounded n N := by
  classical
  rw [DivideAdvice.bounded_iff]
  intro b
  have hcard_le : ∀ S : Finset (Fin n), S.card ≤ n := fun S ↦ by
    calc S.card ≤ Finset.univ.card := Finset.card_le_univ S
      _ = n := Fintype.card_fin n
  have hqR : (buildDivideAdvice s k hk hkn N r).qR b ≤ N := by
    change (buildDivideAdviceBase s k hk hkn N r).qR b ≤ N
    unfold buildDivideAdviceBase
    dsimp only
    split_ifs with h
    · have hmem := Finset.min'_mem _ h
      rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
      rw [← hi]
      exact clampNat_le N (r i)
    · exact Nat.zero_le N
  have hqL : (buildDivideAdvice s k hk hkn N r).qL b ≤ N := by
    change (buildDivideAdviceBase s k hk hkn N r).qL b ≤ N
    unfold buildDivideAdviceBase
    dsimp only
    split_ifs with h
    · have hmem := Finset.max'_mem _ h
      rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
      rw [← hi]
      exact clampNat_le N (r i)
    · exact Nat.zero_le N
  have heO : (buildDivideAdvice s k hk hkn N r).eOverlap b ≤ n := by
    unfold buildDivideAdvice
    dsimp only
    split_ifs
    · exact le_rfl
    · exact le_trans (lrLeftCount_le_card _ _ _) (hcard_le _)
  exact ⟨hqR, hqL, hcard_le _, hcard_le _, hcard_le _, hcard_le _, heO⟩

/-- Within any interior block `b`, if both left-crossing and right-crossing requests exist, then
`qL ≤ qR`. -/
theorem qL_le_qR {n : ℕ} (s : Fin n → ℝ) {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (N : ℕ)
    (r : Fin n → ℤ) {b : Fin k} (hL : 0 < b.1) (hR : b.1 < k - 1)
    (hmL : 0 < (buildDivideAdvice s k hk hkn N r).mL ⟨b.1 - 1, by omega⟩)
    (hmR : 0 < (buildDivideAdvice s k hk hkn N r).mR ⟨b.1, hR⟩) :
    (buildDivideAdvice s k hk hkn N r).qL ⟨b.1 - 1, by omega⟩ ≤
      (buildDivideAdvice s k hk hkn N r).qR ⟨b.1, hR⟩ := by
  classical
  let rR : Fin n → ℝ := fun i ↦ (r i : ℝ)
  have hneL : ((outLeftBlock s k hk hkn rR ⟨b.1 - 1, by omega⟩).image
      (fun i ↦ clampNat N (r i))).Nonempty :=
    (Finset.card_pos.mp hmL).image _
  have hneR : ((outRightBlock s k hk hkn rR ⟨b.1, hR⟩).image
      (fun i ↦ clampNat N (r i))).Nonempty :=
    (Finset.card_pos.mp hmR).image _
  have hmemL := Finset.max'_mem _ hneL
  have hmemR := Finset.min'_mem _ hneR
  rcases Finset.mem_image.mp hmemL with ⟨iL, hiL, hqL_eq⟩
  rcases Finset.mem_image.mp hmemR with ⟨iR, hiR, hqR_eq⟩
  change (buildDivideAdviceBase s k hk hkn N r).qL ⟨b.1 - 1, by omega⟩ ≤
    (buildDivideAdviceBase s k hk hkn N r).qR ⟨b.1, hR⟩
  unfold buildDivideAdviceBase
  dsimp only
  rw [dite_eq_left hneL, dite_eq_left hneR, ← hqL_eq, ← hqR_eq]
  rw [mem_outLeftBlock] at hiL
  rw [mem_outRightBlock] at hiR
  dsimp only at hiL hiR
  by_contra hgt
  push Not at hgt
  have hlt_r : rR iR < rR iL := by dsimp [rR]; exact_mod_cast lt_of_clampNat_lt hgt
  have hlt_π : monotoneMatching rR iR < monotoneMatching rR iL := monotoneMatching_lt_of_lt hlt_r
  have hblk_le := serverBlock_monotone hk hkn (le_of_lt hlt_π)
  have h1 : (serverBlock n k hk hkn (monotoneMatching rR iR)).1 ≤
      (serverBlock n k hk hkn (monotoneMatching rR iL)).1 := hblk_le
  omega

/-! ### Exact per-`(b, c)` cardinality conservation under online routing -/

/-- Helper: counting how many elements of `S : Finset (Fin n)` have strictly fewer than `q`
predecessors in `S` gives `min q S.card`. -/
private theorem card_filter_lt_prev_count {n : ℕ} (S : Finset (Fin n)) (q : ℕ) :
    (S.filter fun t ↦ (S.filter fun u ↦ u.1 < t.1).card < q).card = min q S.card := by
  classical
  let e := S.orderEmbOfFin rfl
  have hprev : ∀ v : Fin S.card, (S.filter fun u ↦ u.1 < (e v).1).card = v.1 := by
    intro v
    have hset : S.filter (fun u ↦ u.1 < (e v).1) =
        (Finset.univ.filter fun w : Fin S.card ↦ w.1 < v.1).image e := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨huS, hlt⟩
        have hu_range : u ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact huS
        rcases hu_range with ⟨w, rfl⟩
        refine ⟨w, ?_, rfl⟩
        by_contra hge
        push Not at hge
        have : (e v).1 ≤ (e w).1 := e.monotone (Fin.mk_le_mk.mpr hge)
        omega
      · rintro ⟨w, hlt, rfl⟩
        exact ⟨Finset.orderEmbOfFin_mem S rfl w, e.strictMono (Fin.mk_lt_mk.mpr hlt)⟩
    rw [hset, Finset.card_image_of_injective _ e.injective]
    exact card_filter_fin_lt (le_of_lt v.2)
  have himg : S.filter (fun t ↦ (S.filter fun u ↦ u.1 < t.1).card < q) =
      (Finset.univ.filter fun v : Fin S.card ↦ v.1 < q).image e := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨htS, hlt⟩
      have ht_range : t ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact htS
      rcases ht_range with ⟨v, rfl⟩
      exact ⟨v, by rwa [hprev v] at hlt, rfl⟩
    · rintro ⟨v, hlt, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem S rfl v, by rwa [hprev v]⟩
  rw [himg, Finset.card_image_of_injective _ e.injective]
  have hmin : (Finset.univ.filter fun v : Fin S.card ↦ v.1 < q) =
      Finset.univ.filter fun v : Fin S.card ↦ v.1 < min q S.card := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hv := v.2
    omega
  rw [hmin]
  exact card_filter_fin_lt (min_le_right q S.card)

/-- For every block `b` and clamped value `c`, `unmarkedQuota` routes the exact same number of
`(b, c)`-requests to unmarked block `b` as `monotoneMatching` matches inside `S_b`. -/
theorem card_routedUnmarked_clampNat_eq {n : ℕ} (s : Fin n → ℝ) {k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) (N : ℕ) (r : Fin n → ℤ) (b : Fin k) (c : ℕ) :
    let rR : Fin n → ℝ := fun i ↦ (r i : ℝ)
    let adv := buildDivideAdvice s k hk hkn N r
    ((routedUnmarkedReq s k hk hkn N adv rR b).filter fun i ↦ clampNat N (r i) = c).card =
      ((insideBlock s k hk hkn rR b).filter fun i ↦ clampNat N (r i) = c).card := by
  classical
  intro rR adv
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦
    requestBlock s k hk hkn (rR i) = b ∧ clampNat N (r i) = c
  have hS_eq : ((routedUnmarkedReq s k hk hkn N adv rR b).filter fun i ↦ clampNat N (r i) = c) =
      S.filter fun t ↦ (S.filter fun u ↦ u.1 < t.1).card < unmarkedQuota n k adv b c := by
    ext t
    simp only [routedUnmarkedReq, S, isRoutedUnmarked, Finset.mem_filter, Finset.mem_univ,
      true_and, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨hlt, hb⟩, hc⟩
      refine ⟨⟨hb, hc⟩, ?_⟩
      have hfilt : (S.filter fun u ↦ u.1 < t.1) =
          Finset.univ.filter fun u : Fin n ↦ u.1 < t.1 ∧
            requestBlock s k hk hkn (rR u) = requestBlock s k hk hkn (rR t) ∧
            clampRealNat N (rR u) = clampRealNat N (rR t) := by
        ext u
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, rR, clampRealNat_intCast, hb,
          hc]
        tauto
      rw [hfilt, ← hb, ← hc]
      simpa only [rR, clampRealNat_intCast, hb, hc] using hlt
    · rintro ⟨⟨hb, hc⟩, hlt⟩
      refine ⟨⟨?_, hb⟩, hc⟩
      have hfilt : (Finset.univ.filter fun u : Fin n ↦ u.1 < t.1 ∧
            requestBlock s k hk hkn (rR u) = requestBlock s k hk hkn (rR t) ∧
            clampRealNat N (rR u) = clampRealNat N (rR t)) = S.filter fun u ↦ u.1 < t.1 := by
        ext u
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, rR, clampRealNat_intCast, hb,
          hc]
        tauto
      rw [hfilt]
      simpa only [rR, clampRealNat_intCast, hb, hc] using hlt
  rw [hS_eq, card_filter_lt_prev_count]
  let Ins := (insideBlock s k hk hkn rR b).filter fun i ↦ clampNat N (r i) = c
  have hIns_sub : Ins ⊆ S := by
    intro i hi
    simp only [Ins, S, Finset.mem_filter, Finset.mem_univ, true_and, mem_insideBlock] at hi ⊢
    exact ⟨hi.1.1, hi.2⟩
  have hIns_le : Ins.card ≤ S.card := Finset.card_le_card hIns_sub
  have hS_le_n : S.card ≤ n := by
    calc S.card ≤ Finset.univ.card := Finset.card_le_univ S
      _ = n := Fintype.card_fin n
  have hlt_qL : ∀ (hL : 0 < b.1),
      0 < adv.mL ⟨b.1 - 1, by omega⟩ → c < adv.qL ⟨b.1 - 1, by omega⟩ → Ins.card = 0 := by
    intro hL hmL hc
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i hi hci
    have hneL : ((outLeftBlock s k hk hkn rR ⟨b.1 - 1, by omega⟩).image
        (fun j ↦ clampNat N (r j))).Nonempty := (Finset.card_pos.mp hmL).image _
    have hmem := Finset.max'_mem _ hneL
    rcases Finset.mem_image.mp hmem with ⟨iL, hiL, hqL_eq⟩
    have hqL_val : adv.qL ⟨b.1 - 1, by omega⟩ = clampNat N (r iL) := by
      change (buildDivideAdviceBase s k hk hkn N r).qL ⟨b.1 - 1, by omega⟩ = clampNat N (r iL)
      unfold buildDivideAdviceBase; dsimp only; rw [dite_eq_left hneL, hqL_eq]
    rw [hqL_val, ← hci] at hc
    have hlt_r : rR i < rR iL := by dsimp [rR]; exact_mod_cast lt_of_clampNat_lt hc
    have hlt_π := monotoneMatching_lt_of_lt hlt_r
    have hle_sb := serverBlock_monotone hk hkn (le_of_lt hlt_π)
    rw [mem_insideBlock] at hi
    rw [mem_outLeftBlock] at hiL
    dsimp only at hiL
    have h1 : (serverBlock n k hk hkn (monotoneMatching rR i)).1 ≤
        (serverBlock n k hk hkn (monotoneMatching rR iL)).1 := hle_sb
    rw [hi.2] at h1
    omega
  have hgt_qR : ∀ (hR : b.1 < k - 1),
      0 < adv.mR ⟨b.1, hR⟩ → adv.qR ⟨b.1, hR⟩ < c → Ins.card = 0 := by
    intro hR hmR hc
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i hi hci
    have hneR : ((outRightBlock s k hk hkn rR ⟨b.1, hR⟩).image
        (fun j ↦ clampNat N (r j))).Nonempty := (Finset.card_pos.mp hmR).image _
    have hmem := Finset.min'_mem _ hneR
    rcases Finset.mem_image.mp hmem with ⟨iR, hiR, hqR_eq⟩
    have hqR_val : adv.qR ⟨b.1, hR⟩ = clampNat N (r iR) := by
      change (buildDivideAdviceBase s k hk hkn N r).qR ⟨b.1, hR⟩ = clampNat N (r iR)
      unfold buildDivideAdviceBase; dsimp only; rw [dite_eq_left hneR, hqR_eq]
    rw [hqR_val, ← hci] at hc
    have hlt_r : rR iR < rR i := by dsimp [rR]; exact_mod_cast lt_of_clampNat_lt hc
    have hlt_π := monotoneMatching_lt_of_lt hlt_r
    have hle_sb := serverBlock_monotone hk hkn (le_of_lt hlt_π)
    rw [mem_insideBlock] at hi
    rw [mem_outRightBlock] at hiR
    dsimp only at hiR
    have h1 : (serverBlock n k hk hkn (monotoneMatching rR iR)).1 ≤
        (serverBlock n k hk hkn (monotoneMatching rR i)).1 := hle_sb
    rw [hi.2] at h1
    omega
  have hall_ins :
      (∀ (hL : 0 < b.1), 0 < adv.mL ⟨b.1 - 1, by omega⟩ → adv.qL ⟨b.1 - 1, by omega⟩ < c) →
      (∀ (hR : b.1 < k - 1), 0 < adv.mR ⟨b.1, hR⟩ → c < adv.qR ⟨b.1, hR⟩) →
      S.card = Ins.card := by
    intro hnoL hnoR
    congr 1
    apply Finset.Subset.antisymm _ hIns_sub
    intro i hi
    simp only [S, Ins, Finset.mem_filter, Finset.mem_univ, true_and, mem_insideBlock] at hi ⊢
    refine ⟨⟨hi.1, ?_⟩, hi.2⟩
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hL : 0 < b.1 := by omega
      have hiL : i ∈ outLeftBlock s k hk hkn rR ⟨b.1 - 1, by omega⟩ := by
        rw [mem_outLeftBlock]; dsimp only; rw [hi.1]; omega
      obtain ⟨hmL, hle⟩ := buildDivideAdvice_le_qL s hk hkn N r hiL
      change clampNat N (r i) ≤ adv.qL ⟨b.1 - 1, by omega⟩ at hle
      have hlt' := hnoL hL hmL
      omega
    · have hR : b.1 < k - 1 := by
        have := (serverBlock n k hk hkn (monotoneMatching rR i)).2; omega
      have hiR : i ∈ outRightBlock s k hk hkn rR ⟨b.1, hR⟩ := by
        rw [mem_outRightBlock]; dsimp only; rw [hi.1]; exact ⟨rfl, hgt⟩
      obtain ⟨hmR, hge⟩ := buildDivideAdvice_qR_le s hk hkn N r hiR
      change adv.qR ⟨b.1, hR⟩ ≤ clampNat N (r i) at hge
      have hlt' := hnoR hR hmR
      omega
  have hdL_eq : ∀ (hL : 0 < b.1), c = adv.qL ⟨b.1 - 1, by omega⟩ →
      adv.dL ⟨b.1 - 1, by omega⟩ = Ins.card := by
    intro hL hc
    have hbeq : (⟨b.1 - 1 + 1, by omega⟩ : Fin k) = b := Fin.ext (by dsimp only; omega)
    change ((insideBlock s k hk hkn rR ⟨b.1 - 1 + 1, by omega⟩).filter
      fun i ↦ clampNat N (r i) = adv.qL ⟨b.1 - 1, by omega⟩).card = Ins.card
    rw [hbeq, ← hc]
  have hdR_eq : ∀ (hR : b.1 < k - 1), c = adv.qR ⟨b.1, hR⟩ →
      adv.dR ⟨b.1, hR⟩ = Ins.card := by
    intro hR hc
    have hbeq : (⟨b.1, by omega⟩ : Fin k) = b := Fin.ext rfl
    change ((insideBlock s k hk hkn rR ⟨b.1, by omega⟩).filter
      fun i ↦ clampNat N (r i) = adv.qR ⟨b.1, hR⟩).card = Ins.card
    rw [hbeq, ← hc]
  unfold unmarkedQuota
  by_cases hL : 0 < b.1
  · rw [dite_eq_left hL]
    by_cases h1 : 0 < adv.mL ⟨b.1 - 1, by omega⟩ ∧ c < adv.qL ⟨b.1 - 1, by omega⟩
    · rw [ite_eq_left h1, min_eq_left (Nat.zero_le _), hlt_qL hL h1.1 h1.2]
    · rw [ite_eq_right h1]
      by_cases hR : b.1 < k - 1
      · rw [dite_eq_left hR]
        by_cases h2 : 0 < adv.mR ⟨b.1, hR⟩ ∧ adv.qR ⟨b.1, hR⟩ < c
        · rw [ite_eq_left h2, min_eq_left (Nat.zero_le _), hgt_qR hR h2.1 h2.2]
        · rw [ite_eq_right h2]
          by_cases h3 : 0 < adv.mL ⟨b.1 - 1, by omega⟩ ∧ c = adv.qL ⟨b.1 - 1, by omega⟩
          · rw [ite_eq_left h3, hdL_eq hL h3.2, min_eq_left hIns_le]
          · rw [ite_eq_right h3]
            by_cases h4 : 0 < adv.mR ⟨b.1, hR⟩ ∧ c = adv.qR ⟨b.1, hR⟩
            · rw [ite_eq_left h4, hdR_eq hR h4.2, min_eq_left hIns_le]
            · rw [ite_eq_right h4, min_eq_right hS_le_n]
              exact hall_ins (fun _ hmL ↦ by omega) (fun _ hmR ↦ by omega)
      · rw [dite_eq_right hR]
        by_cases h5 : 0 < adv.mL ⟨b.1 - 1, by omega⟩ ∧ c = adv.qL ⟨b.1 - 1, by omega⟩
        · rw [ite_eq_left h5, hdL_eq hL h5.2, min_eq_left hIns_le]
        · rw [ite_eq_right h5, min_eq_right hS_le_n]
          exact hall_ins (fun _ hmL ↦ by omega) (fun hR' _ ↦ absurd hR' hR)
  · rw [dite_eq_right hL]
    by_cases hR : b.1 < k - 1
    · rw [dite_eq_left hR]
      by_cases h2 : 0 < adv.mR ⟨b.1, hR⟩ ∧ adv.qR ⟨b.1, hR⟩ < c
      · rw [ite_eq_left h2, min_eq_left (Nat.zero_le _), hgt_qR hR h2.1 h2.2]
      · rw [ite_eq_right h2]
        by_cases h4 : 0 < adv.mR ⟨b.1, hR⟩ ∧ c = adv.qR ⟨b.1, hR⟩
        · rw [ite_eq_left h4, hdR_eq hR h4.2, min_eq_left hIns_le]
        · rw [ite_eq_right h4, min_eq_right hS_le_n]
          exact hall_ins (fun hL' _ ↦ absurd hL' hL) (fun _ hmR ↦ by omega)
    · rw [dite_eq_right hR, min_eq_right hS_le_n]
      exact hall_ins (fun hL' _ ↦ absurd hL' hL) (fun hR' _ ↦ absurd hR' hR)

/-- For every block `b` and clamped value `c`, the routed marked requests in `(b, c)` have the
exact same count as `outAll` in `(b, c)`. -/
theorem card_routedMarked_block_clampNat_eq {n : ℕ} (s : Fin n → ℝ) {k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) (N : ℕ) (r : Fin n → ℤ) (b : Fin k) (c : ℕ) :
    let rR : Fin n → ℝ := fun i ↦ (r i : ℝ)
    let adv := buildDivideAdvice s k hk hkn N r
    ((routedMarkedReq s k hk hkn N adv rR).filter fun i ↦
        requestBlock s k hk hkn (rR i) = b ∧ clampNat N (r i) = c).card =
      ((outAll s k hk hkn rR).filter fun i ↦
        requestBlock s k hk hkn (rR i) = b ∧ clampNat N (r i) = c).card := by
  classical
  intro rR adv
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦
    requestBlock s k hk hkn (rR i) = b ∧ clampNat N (r i) = c
  have h1 : (S.filter fun i ↦ isRoutedUnmarked s k hk hkn N adv rR i = true).card +
      (S.filter fun i ↦ ¬ (isRoutedUnmarked s k hk hkn N adv rR i = true)).card = S.card := by
    have := Finset.sum_filter_add_sum_filter_not S
      (fun i ↦ isRoutedUnmarked s k hk hkn N adv rR i = true) (fun _ ↦ (1 : ℕ))
    simpa using this
  have h2 : (S.filter fun i ↦ serverBlock n k hk hkn (monotoneMatching rR i) = b).card +
      (S.filter fun i ↦ ¬ (serverBlock n k hk hkn (monotoneMatching rR i) = b)).card = S.card := by
    have := Finset.sum_filter_add_sum_filter_not S
      (fun i ↦ serverBlock n k hk hkn (monotoneMatching rR i) = b) (fun _ ↦ (1 : ℕ))
    simpa using this
  have hA : S.filter (fun i ↦ isRoutedUnmarked s k hk hkn N adv rR i = true) =
      (routedUnmarkedReq s k hk hkn N adv rR b).filter fun i ↦ clampNat N (r i) = c := by
    ext i; simp only [S, routedUnmarkedReq, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  have hB : S.filter (fun i ↦ ¬ (isRoutedUnmarked s k hk hkn N adv rR i = true)) =
      (routedMarkedReq s k hk hkn N adv rR).filter fun i ↦
        requestBlock s k hk hkn (rR i) = b ∧ clampNat N (r i) = c := by
    ext i
    simp only [S, routedMarkedReq, Finset.mem_filter, Finset.mem_univ, true_and,
      Bool.not_eq_true]
    tauto
  have hC : S.filter (fun i ↦ serverBlock n k hk hkn (monotoneMatching rR i) = b) =
      (insideBlock s k hk hkn rR b).filter fun i ↦ clampNat N (r i) = c := by
    ext i; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, mem_insideBlock]; tauto
  have hD : S.filter (fun i ↦ ¬ (serverBlock n k hk hkn (monotoneMatching rR i) = b)) =
      (outAll s k hk hkn rR).filter fun i ↦
        requestBlock s k hk hkn (rR i) = b ∧ clampNat N (r i) = c := by
    ext i
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, mem_outAll]
    constructor
    · rintro ⟨⟨hb, hc⟩, hne⟩; exact ⟨by rw [hb]; exact hne, hb, hc⟩
    · rintro ⟨hne, hb, hc⟩; exact ⟨⟨hb, hc⟩, by rwa [← hb]⟩
  rw [hA, hB] at h1
  rw [hC, hD] at h2
  have hU : ((routedUnmarkedReq s k hk hkn N adv rR b).filter fun i ↦ clampNat N (r i) = c).card =
      ((insideBlock s k hk hkn rR b).filter fun i ↦ clampNat N (r i) = c).card :=
    card_routedUnmarked_clampNat_eq s hk hkn N r b c
  omega

/-- Exact cardinality equality `|routedUnmarkedReq b| = |insideBlock b|`. -/
theorem card_routedUnmarked_eq_inside {n : ℕ} (s : Fin n → ℝ) {k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) (N : ℕ) (r : Fin n → ℤ) (b : Fin k) :
    let rR : Fin n → ℝ := fun i ↦ (r i : ℝ)
    let adv := buildDivideAdvice s k hk hkn N r
    (routedUnmarkedReq s k hk hkn N adv rR b).card = (insideBlock s k hk hkn rR b).card := by
  classical
  intro rR adv
  have hpart : ∀ A : Finset (Fin n),
      A.card = ∑ c ∈ Finset.range (N + 1), (A.filter fun i ↦ clampNat N (r i) = c).card := by
    intro A
    rw [← Finset.card_biUnion]
    · congr 1
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      exact ⟨fun hi ↦ ⟨clampNat N (r i), Nat.lt_succ_of_le (clampNat_le N (r i)), hi, rfl⟩,
        fun ⟨_, _, hi, _⟩ ↦ hi⟩
    · intro c₁ _ c₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro i h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  rw [hpart, hpart]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  exact card_routedUnmarked_clampNat_eq s hk hkn N r b c

/-- Exact cardinality equality `|routedMarkedReq| = |outAll|`. -/
theorem card_routedMarked_eq_outAll {n : ℕ} (s : Fin n → ℝ) {k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) (N : ℕ) (r : Fin n → ℤ) :
    let rR : Fin n → ℝ := fun i ↦ (r i : ℝ)
    let adv := buildDivideAdvice s k hk hkn N r
    (routedMarkedReq s k hk hkn N adv rR).card = (outAll s k hk hkn rR).card := by
  classical
  intro rR adv
  have h1 : (routedMarkedReq s k hk hkn N adv rR).card +
      ∑ b : Fin k, (routedUnmarkedReq s k hk hkn N adv rR b).card = n := by
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin k)) : Set (Fin k))
        (fun b ↦ routedUnmarkedReq s k hk hkn N adv rR b) := by
      intro b₁ _ b₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro i h1 h2
      simp only [routedUnmarkedReq, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
    rw [← Finset.card_biUnion hdisj]
    have hdisj2 : Disjoint (routedMarkedReq s k hk hkn N adv rR)
        (Finset.univ.biUnion fun b : Fin k ↦ routedUnmarkedReq s k hk hkn N adv rR b) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      rcases Finset.mem_biUnion.mp h2 with ⟨b, _, hb⟩
      simp only [routedMarkedReq, routedUnmarkedReq, Finset.mem_filter, Finset.mem_univ,
        true_and] at h1 hb
      rw [h1] at hb
      exact Bool.false_ne_true hb.1
    rw [← Finset.card_union_of_disjoint hdisj2]
    have hunion : routedMarkedReq s k hk hkn N adv rR ∪
        (Finset.univ.biUnion fun b : Fin k ↦ routedUnmarkedReq s k hk hkn N adv rR b) =
        Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true,
        routedMarkedReq, routedUnmarkedReq, Finset.mem_filter]
      cases h : isRoutedUnmarked s k hk hkn N adv rR i
      · exact Or.inl rfl
      · exact Or.inr ⟨requestBlock s k hk hkn (rR i), rfl, rfl⟩
    rw [hunion, Finset.card_univ, Fintype.card_fin]
  have h2 : (outAll s k hk hkn rR).card +
      ∑ b : Fin k, (insideBlock s k hk hkn rR b).card = n := by
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin k)) : Set (Fin k))
        (fun b ↦ insideBlock s k hk hkn rR b) := by
      intro b₁ _ b₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro i h1 h2
      rw [mem_insideBlock] at h1 h2
      exact hne (h1.1.symm.trans h2.1)
    rw [← Finset.card_biUnion hdisj]
    have hdisj2 : Disjoint (outAll s k hk hkn rR)
        (Finset.univ.biUnion fun b : Fin k ↦ insideBlock s k hk hkn rR b) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      rcases Finset.mem_biUnion.mp h2 with ⟨b, _, hb⟩
      rw [mem_outAll] at h1
      rw [mem_insideBlock] at hb
      exact h1 (hb.2.trans hb.1.symm)
    rw [← Finset.card_union_of_disjoint hdisj2]
    have hunion : outAll s k hk hkn rR ∪
        (Finset.univ.biUnion fun b : Fin k ↦ insideBlock s k hk hkn rR b) = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true,
        mem_outAll, mem_insideBlock]
      by_cases h : serverBlock n k hk hkn (monotoneMatching rR i) = requestBlock s k hk hkn (rR i)
      · exact Or.inr ⟨requestBlock s k hk hkn (rR i), rfl, h⟩
      · exact Or.inl h
    rw [hunion, Finset.card_univ, Fintype.card_fin]
  have hsum : ∑ b : Fin k, (routedUnmarkedReq s k hk hkn N adv rR b).card =
      ∑ b : Fin k, (insideBlock s k hk hkn rR b).card :=
    Finset.sum_congr rfl fun b _ ↦ card_routedUnmarked_eq_inside s hk hkn N r b
  omega

/-- Per-`c` cardinality conservation for `routedMarkedReq` vs `outAll`. -/
theorem card_routedMarked_clampNat_eq {n : ℕ} (s : Fin n → ℝ) {k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) (N : ℕ) (r : Fin n → ℤ) (c : ℕ) :
    let rR : Fin n → ℝ := fun i ↦ (r i : ℝ)
    let adv := buildDivideAdvice s k hk hkn N r
    ((routedMarkedReq s k hk hkn N adv rR).filter fun i ↦ clampNat N (r i) = c).card =
      ((outAll s k hk hkn rR).filter fun i ↦ clampNat N (r i) = c).card := by
  classical
  intro rR adv
  have hpart : ∀ A : Finset (Fin n),
      (A.filter fun i ↦ clampNat N (r i) = c).card =
        ∑ b : Fin k, (A.filter fun i ↦
          requestBlock s k hk hkn (rR i) = b ∧ clampNat N (r i) = c).card := by
    intro A
    rw [← Finset.card_biUnion]
    · congr 1
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun ⟨hA, hc⟩ ↦ ⟨requestBlock s k hk hkn (rR i), hA, rfl, hc⟩,
        fun ⟨_, hA, _, hc⟩ ↦ ⟨hA, hc⟩⟩
    · intro b₁ _ b₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro i h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact hne (h1.2.1.symm.trans h2.2.1)
  rw [hpart, hpart]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  exact card_routedMarked_block_clampNat_eq s hk hkn N r b c

/-- Exact cardinality equality `|routedMarkedReq| = |markedServers|`. -/
theorem card_routedMarked_eq_markedServers {n : ℕ} {s : Fin n → ℝ} (hs : Monotone s)
    {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (N : ℕ) (r : Fin n → ℤ) :
    let rR : Fin n → ℝ := fun i ↦ (r i : ℝ)
    let adv := buildDivideAdvice s k hk hkn N r
    (routedMarkedReq s k hk hkn N adv rR).card = (markedServers n k adv).card := by
  intro rR adv
  rw [card_routedMarked_eq_outAll s hk hkn N r,
    markedServers_eq_image_outAll hs hk hkn rR
      (buildDivideAdvice_mR s hk hkn N r) (buildDivideAdvice_mL s hk hkn N r),
    Finset.card_image_of_injective _ (monotoneMatching rR).injective]

/-- Exact cardinality equality `|routedUnmarkedReq b| = |unmarkedServers b|`. -/
theorem card_routedUnmarked_eq_unmarkedServers {n : ℕ} {s : Fin n → ℝ} (hs : Monotone s)
    {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (N : ℕ) (r : Fin n → ℤ) (b : Fin k) :
    let rR : Fin n → ℝ := fun i ↦ (r i : ℝ)
    let adv := buildDivideAdvice s k hk hkn N r
    (routedUnmarkedReq s k hk hkn N adv rR b).card =
      (unmarkedServers n k hk hkn adv b).card := by
  intro rR adv
  rw [card_routedUnmarked_eq_inside s hk hkn N r b,
    unmarkedServers_eq_image_inside hs hk hkn rR
      (buildDivideAdvice_mR s hk hkn N r) (buildDivideAdvice_mL s hk hkn N r) b,
    Finset.card_image_of_injective _ (monotoneMatching rR).injective]

end Papers.arxiv_2408_11161
