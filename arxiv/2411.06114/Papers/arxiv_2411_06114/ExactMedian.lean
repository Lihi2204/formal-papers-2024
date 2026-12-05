module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirhossein Mashghdoust, Stephane Durocher,
   "Hyperplane Distance Depth", arXiv:2411.06114, https://arxiv.org/abs/2411.06114. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_06114.Defs
public import Papers.arxiv_2411_06114.Properties
public import Papers.arxiv_2411_06114.MedianIntersections
public import Papers.arxiv_2411_06114.RealRAM
public import Papers.arxiv_2411_06114.RealRAMLinAlg

import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact HDD Median Algorithm in `O(d n^{d^2} log n)` Real-RAM Time

Formalizes Theorem `\label{thm:medianExact}` (`main.tex:320-335`) from *Hyperplane Distance Depth*
(Amirhossein Mashghdoust and Stephane Durocher, `arXiv:2411.06114`):

## Main definitions

- `kSublists`: deterministic enumeration of all `k`-element order-preserving sublists.
- `rHyperplanesOfList`: `O(d^3 C(n, d))` real-RAM construction of unit-normal representations of
  all hyperplanes in `H_P`.
- `rEvalHddOnList`: `O(d |H|)` direct real-RAM evaluation of `D_P(q)`.
- `rFindExactHddMedian`: `O(d n^{d^2} log n)` real-RAM algorithm finding an exact HDD median in
  `ℝ^d` by minimizing along every intersection line of `d - 1` hyperplanes in `H_P`.

## Main results

- `ramEval_rFindExactHddMedian_isHddMedian`: exact correctness of `rFindExactHddMedian` under
  general position (`1 ≤ d`, `d + 1 ≤ P.length`).
- `ramSteps_rFindExactHddMedian_le`: unconditional step-count bound
  `≤ 100 * d * n ^ (d ^ 2) * (Nat.clog 2 n + 1)` (Theorem `\label{thm:medianExact}`).
-/

public section

namespace Papers.arxiv_2411_06114

/-! ### Order-Preserving `k`-Element Sublists -/

/-- All `k`-element order-preserving sublists of `xs`. -/
public def kSublists {α : Type} : ℕ → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: xs => (kSublists k xs).map (x :: ·) ++ kSublists (k + 1) xs

public theorem length_kSublists {α : Type} :
    ∀ (k : ℕ) (xs : List α), (kSublists k xs).length = xs.length.choose k
  | 0, _ => by simp [kSublists]
  | k + 1, [] => by simp [kSublists]
  | k + 1, x :: xs => by
      simp only [kSublists, List.length_append, List.length_map, List.length_cons,
        Nat.choose_succ_succ]
      rw [length_kSublists k xs, length_kSublists (k + 1) xs]

public theorem mem_kSublists_length {α : Type} :
    ∀ {k : ℕ} {xs s : List α}, s ∈ kSublists k xs → s.length = k
  | 0, _, s, hs => by simp [kSublists] at hs; simp [hs]
  | _ + 1, [], _, hs => by simp [kSublists] at hs
  | k + 1, x :: xs, s, hs => by
      simp only [kSublists, List.mem_append, List.mem_map] at hs
      rcases hs with ⟨t, ht, rfl⟩ | hs
      · simp [mem_kSublists_length ht]
      · exact mem_kSublists_length hs

public theorem mem_kSublists_sublist {α : Type} :
    ∀ {k : ℕ} {xs s : List α}, s ∈ kSublists k xs → s.Sublist xs
  | 0, _, s, hs => by
      simp only [kSublists, List.mem_singleton] at hs
      rw [hs]
      exact List.nil_sublist _
  | _ + 1, [], _, hs => by simp [kSublists] at hs
  | k + 1, x :: xs, s, hs => by
      simp only [kSublists, List.mem_append, List.mem_map] at hs
      rcases hs with ⟨t, ht, rfl⟩ | hs
      · exact List.Sublist.cons_cons x (mem_kSublists_sublist ht)
      · exact List.Sublist.cons x (mem_kSublists_sublist hs)

public theorem map_toFinset_kSublists_nodup {α : Type} [DecidableEq α] :
    ∀ {k : ℕ} {xs : List α}, xs.Nodup → ((kSublists k xs).map List.toFinset).Nodup
  | 0, _, _ => by simp [kSublists]
  | _ + 1, [], _ => by simp [kSublists]
  | k + 1, x :: xs, hnd => by
      rw [List.nodup_cons] at hnd
      obtain ⟨hx_not, hxs_nd⟩ := hnd
      simp only [kSublists, List.map_append, List.map_map, List.nodup_append]
      refine ⟨?_, map_toFinset_kSublists_nodup hxs_nd, ?_⟩
      · have ih := map_toFinset_kSublists_nodup (k := k) hxs_nd
        rw [List.nodup_map_iff_inj_on (List.Nodup.of_map _ ih)]
        intro s₁ hs₁ s₂ hs₂ hEq
        dsimp only [Function.comp_apply] at hEq
        have hx1 : x ∉ s₁ := fun h => hx_not ((mem_kSublists_sublist hs₁).subset h)
        have hx2 : x ∉ s₂ := fun h => hx_not ((mem_kSublists_sublist hs₂).subset h)
        have hfeq : s₁.toFinset = s₂.toFinset := by
          have := congrArg (fun S : Finset α => S.erase x) hEq
          simp only [List.toFinset_cons] at this
          rwa [Finset.erase_insert (by simpa [List.mem_toFinset] using hx1),
            Finset.erase_insert (by simpa [List.mem_toFinset] using hx2)] at this
        exact (List.nodup_map_iff_inj_on (List.Nodup.of_map _ ih)).mp ih s₁ hs₁ s₂ hs₂ hfeq
      · intro S₁ hS₁ S₂ hS₂ hEq
        subst hEq
        rw [List.mem_map] at hS₁ hS₂
        obtain ⟨s₁, _, rfl⟩ := hS₁
        obtain ⟨s₂, hs₂, hEq'⟩ := hS₂
        have hx_in : x ∈ (x :: s₁).toFinset := by simp
        have hx_in2 : x ∈ s₂.toFinset := hEq' ▸ hx_in
        exact hx_not ((mem_kSublists_sublist hs₂).subset (List.mem_toFinset.mp hx_in2))

public theorem exists_kSublists_of_subset {α : Type} [DecidableEq α] :
    ∀ {xs : List α}, xs.Nodup →
      ∀ {k : ℕ} {S : Finset α}, (∀ a ∈ S, a ∈ xs) → S.card = k →
        ∃ s ∈ kSublists k xs, s.toFinset = S
  | [], _, k, S, hsub, hcard => by
      have hS0 : S = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro a ha; exact List.not_mem_nil (hsub a ha)
      subst hS0
      simp only [Finset.card_empty] at hcard
      subst hcard
      exact ⟨[], by simp [kSublists], by simp⟩
  | x :: xs, hnd, k, S, hsub, hcard => by
      rw [List.nodup_cons] at hnd
      obtain ⟨hx_not, hxs_nd⟩ := hnd
      by_cases hxS : x ∈ S
      · have hk_pos : 1 ≤ k := by
          rw [← hcard]; exact Finset.card_pos.mpr ⟨x, hxS⟩
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        have hsub' : ∀ a ∈ S.erase x, a ∈ xs := by
          intro a ha
          have hmem := hsub a (Finset.mem_of_mem_erase ha)
          rw [List.mem_cons] at hmem
          exact hmem.resolve_left (Finset.ne_of_mem_erase ha)
        have hcard' : (S.erase x).card = k' := by
          rw [Finset.card_erase_of_mem hxS, hcard]; omega
        obtain ⟨t, ht_mem, ht_fin⟩ := exists_kSublists_of_subset hxs_nd hsub' hcard'
        refine ⟨x :: t, ?_, ?_⟩
        · simp only [kSublists, List.mem_append, List.mem_map]
          exact Or.inl ⟨t, ht_mem, rfl⟩
        · rw [List.toFinset_cons, ht_fin, Finset.insert_erase hxS]
      · cases k with
        | zero =>
          have hS0 : S = ∅ := Finset.card_eq_zero.mp hcard
          subst hS0
          exact ⟨[], by simp [kSublists], by simp⟩
        | succ k' =>
          have hsub' : ∀ a ∈ S, a ∈ xs := by
            intro a ha
            have hmem := hsub a ha
            rw [List.mem_cons] at hmem
            exact hmem.resolve_left (fun h => hxS (h ▸ ha))
          obtain ⟨t, ht_mem, ht_fin⟩ := exists_kSublists_of_subset hxs_nd hsub' hcard
          refine ⟨t, ?_, ht_fin⟩
          simp only [kSublists, List.mem_append]
          exact Or.inr ht_mem

/-! ### Building and Evaluating `H_P` in `RealRAM` -/

/-- Build unit-normal representations of all hyperplanes spanned by `d`-element sublists of `P`
in `O(d^3 C(n, d))` real-RAM steps. -/
public noncomputable def rHyperplanesOfList {d : ℕ} (hd : 1 ≤ d) (P : List (Point d)) :
    RealRAM (List (HyperplaneRep d)) :=
  rFoldl (fun acc sub =>
    if hlen : sub.length = d then do
      let opt ← rHyperplaneOfPoints hd (fun i : Fin d => sub[i.1]'(by omega))
      match opt with
      | some rep => pure (rep :: acc)
      | none => pure acc
    else
      pure acc) [] (kSublists d P)

public theorem ramSteps_rHyperplanesOfList_le {d : ℕ} (hd : 1 ≤ d) (P : List (Point d)) :
    ramSteps (rHyperplanesOfList hd P) ≤
      P.length.choose d * (d * (2 * d * d + 7 * d + 8) + 5) := by
  unfold rHyperplanesOfList
  rw [← length_kSublists d P]
  apply ramSteps_rFoldl_le
  intro acc sub
  split_ifs with hlen
  · simp only [ramSteps_bind]
    have h1 := ramSteps_rHyperplaneOfPoints_le hd (fun i : Fin d => sub[i.1]'(by omega))
    cases ramEval (rHyperplaneOfPoints hd (fun i : Fin d => sub[i.1]'(by omega))) <;>
      simp <;> omega
  · simp

/-- Exact characterization of `rHyperplanesOfList` under general position: the output list `H`
has length `C(|P|, d)`, represents `hyperplanesOf P.toFinset` without duplicates, and computes
`hdd P.toFinset q` as a direct sum of `|h.signedDist q|`. -/
public theorem ramEval_rHyperplanesOfList_spec {d : ℕ} (hd : 1 ≤ d) {P : List (Point d)}
    (hnd : P.Nodup) (hgp : InGeneralPosition (d := d) (by classical exact P.toFinset)) :
    let H := ramEval (rHyperplanesOfList hd P)
    H.length = P.length.choose d ∧
    (H.map HyperplaneRep.toAffineSubspace).Nodup ∧
    (∀ S : AffineSubspace ℝ (Point d),
      S ∈ H.map HyperplaneRep.toAffineSubspace ↔
        S ∈ hyperplanesOf (d := d) (by classical exact P.toFinset)) ∧
    (∀ q : Point d,
      hdd (d := d) (by classical exact P.toFinset) q =
        (H.map (fun h => |h.signedDist q|)).sum) := by
  classical
  -- Step 1: every `sub ∈ kSublists d P` yields `some rep` spanning `aff(sub)`.
  have hsub_rep : ∀ sub ∈ kSublists d P,
      ∃ (hlen : sub.length = d) (rep : HyperplaneRep d),
        ramEval (rHyperplaneOfPoints hd (fun i : Fin d => sub[i.1]'(by omega))) = some rep ∧
        rep.toAffineSubspace = affineSpan ℝ (sub.toFinset : Set (Point d)) := by
    intro sub hsub
    have hlen : sub.length = d := mem_kSublists_length hsub
    have hsublist : sub.Sublist P := mem_kSublists_sublist hsub
    have hsub_nd : sub.Nodup := hnd.sublist hsublist
    have hsub_fin_sub : sub.toFinset ⊆ P.toFinset := by
      intro x hx; rw [List.mem_toFinset] at hx ⊢; exact hsublist.subset hx
    have hsub_card : sub.toFinset.card = d := by
      rw [List.toFinset_card_of_nodup hsub_nd, hlen]
    have hind_fin := (inGeneralPosition_iff.mp hgp) sub.toFinset hsub_fin_sub (by omega)
    let pts : Fin d → Point d := fun i => sub[i.1]'(by omega)
    have hpts_inj : Function.Injective pts := by
      intro i j hEq
      exact Fin.ext ((List.Nodup.getElem_inj_iff hsub_nd).mp hEq)
    have hrange : Set.range pts = (sub.toFinset : Set (Point d)) := by
      ext x
      simp only [Set.mem_range, Finset.mem_coe, List.mem_toFinset, pts]
      constructor
      · rintro ⟨i, rfl⟩; exact List.getElem_mem _
      · intro hx
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
        exact ⟨⟨k, by omega⟩, rfl⟩
    let e : Fin d ≃ sub.toFinset :=
      { toFun := fun i => ⟨pts i, by rw [List.mem_toFinset]; exact List.getElem_mem _⟩
        invFun := fun x => ⟨sub.idxOf x.1, by
          have := List.idxOf_lt_length_of_mem (List.mem_toFinset.mp x.2); omega⟩
        left_inv := fun i => by
          apply Fin.ext
          dsimp [pts]
          exact List.Nodup.idxOf_getElem hsub_nd i.1 (by omega)
        right_inv := fun ⟨x, hx⟩ => by
          apply Subtype.ext
          dsimp [pts]
          exact List.getElem_idxOf (by
            have := List.idxOf_lt_length_of_mem (List.mem_toFinset.mp hx); omega) }
    have hpts_comp : pts = (Subtype.val : sub.toFinset → Point d) ∘ e := by
      funext i; rfl
    have hind_pts : AffineIndependent ℝ pts := by
      rw [hpts_comp]
      exact hind_fin.comp_embedding e.toEmbedding
    obtain ⟨rep, hrep_eval, hrep_span⟩ := ramEval_rHyperplaneOfPoints_of_indep hd hind_pts
    rw [hrange] at hrep_span
    exact ⟨hlen, rep, hrep_eval, hrep_span⟩
  -- Step 2: characterize `foldl` over any suffix `ls` of `kSublists d P`.
  let step : List (HyperplaneRep d) → List (Point d) → List (HyperplaneRep d) :=
    fun acc sub =>
      if hlen : sub.length = d then
        match ramEval (rHyperplaneOfPoints hd (fun i : Fin d => sub[i.1]'(by omega))) with
        | some rep => rep :: acc
        | none => acc
      else acc
  have hfold_eval : ramEval (rHyperplanesOfList hd P) = (kSublists d P).foldl step [] := by
    unfold rHyperplanesOfList
    rw [ramEval_rFoldl]
    congr 1
    funext acc sub
    dsimp [step]
    split_ifs with hlen
    · simp only [ramEval_bind]
      cases ramEval (rHyperplaneOfPoints hd (fun i : Fin d => sub[i.1]'(by omega))) <;> simp
    · simp
  have hfold_map : ∀ (ls : List (List (Point d))) (acc : List (HyperplaneRep d)),
      (∀ sub ∈ ls, sub ∈ kSublists d P) →
      (ls.foldl step acc).map HyperplaneRep.toAffineSubspace =
        (ls.reverse.map (fun sub => affineSpan ℝ (sub.toFinset : Set (Point d)))) ++
          acc.map HyperplaneRep.toAffineSubspace := by
    intro ls
    induction ls with
    | nil => intro acc _; simp
    | cons sub rest ih =>
      intro acc hls
      simp only [List.foldl_cons, List.reverse_cons, List.map_append, List.map_singleton,
        List.append_assoc, List.singleton_append]
      obtain ⟨hlen, rep, hrep_eval, hrep_span⟩ := hsub_rep sub (hls sub List.mem_cons_self)
      have hstep_eq : step acc sub = rep :: acc := by
        simp [step, hlen, hrep_eval]
      rw [hstep_eq, ih (rep :: acc) (fun s hs => hls s (List.mem_cons_of_mem _ hs))]
      simp [hrep_span]
  set H := ramEval (rHyperplanesOfList hd P)
  have hmap_eq : H.map HyperplaneRep.toAffineSubspace =
      (kSublists d P).reverse.map (fun sub => affineSpan ℝ (sub.toFinset : Set (Point d))) := by
    rw [hfold_eval, hfold_map (kSublists d P) [] (fun _ h => h)]
    simp
  have hlen_H : H.length = P.length.choose d := by
    have := congrArg List.length hmap_eq
    simp only [List.length_map, List.length_reverse, length_kSublists] at this
    exact this
  have hnodup_H : (H.map HyperplaneRep.toAffineSubspace).Nodup := by
    rw [hmap_eq, List.map_reverse, List.nodup_reverse]
    have hfin_nd : ((kSublists d P).map List.toFinset).Nodup :=
      map_toFinset_kSublists_nodup hnd
    have hcomp :
        (kSublists d P).map (fun sub => affineSpan ℝ (sub.toFinset : Set (Point d))) =
        ((kSublists d P).map List.toFinset).map
          (fun S : Finset (Point d) => affineSpan ℝ (S : Set (Point d))) := by
      rw [List.map_map]; rfl
    rw [hcomp, List.nodup_map_iff_inj_on hfin_nd]
    intro S₁ hS₁ S₂ hS₂ hEq
    rw [List.mem_map] at hS₁ hS₂
    obtain ⟨s₁, hs₁, rfl⟩ := hS₁
    obtain ⟨s₂, hs₂, rfl⟩ := hS₂
    have h1_mem : s₁.toFinset ∈ P.toFinset.powersetCard d := by
      rw [Finset.mem_powersetCard]
      refine ⟨fun x hx => List.mem_toFinset.mpr ((mem_kSublists_sublist hs₁).subset
        (List.mem_toFinset.mp hx)), ?_⟩
      rw [List.toFinset_card_of_nodup (hnd.sublist (mem_kSublists_sublist hs₁)),
        mem_kSublists_length hs₁]
    have h2_mem : s₂.toFinset ∈ P.toFinset.powersetCard d := by
      rw [Finset.mem_powersetCard]
      refine ⟨fun x hx => List.mem_toFinset.mpr ((mem_kSublists_sublist hs₂).subset
        (List.mem_toFinset.mp hx)), ?_⟩
      rw [List.toFinset_card_of_nodup (hnd.sublist (mem_kSublists_sublist hs₂)),
        mem_kSublists_length hs₂]
    exact affineSpan_injOn_powersetCard_of_generalPosition hgp h1_mem h2_mem hEq
  have hmem_iff : ∀ S : AffineSubspace ℝ (Point d),
      S ∈ H.map HyperplaneRep.toAffineSubspace ↔ S ∈ hyperplanesOf P.toFinset := by
    intro S
    rw [hmap_eq, List.mem_map, mem_hyperplanesOf_iff]
    constructor
    · rintro ⟨sub, hsub_rev, rfl⟩
      have hsub := List.mem_reverse.mp hsub_rev
      have hsub_nd := hnd.sublist (mem_kSublists_sublist hsub)
      have hsub_fin : sub.toFinset ⊆ P.toFinset := fun x hx =>
        List.mem_toFinset.mpr ((mem_kSublists_sublist hsub).subset (List.mem_toFinset.mp hx))
      have hcard : sub.toFinset.card = d := by
        rw [List.toFinset_card_of_nodup hsub_nd, mem_kSublists_length hsub]
      exact ⟨sub.toFinset, hsub_fin, hcard,
        (inGeneralPosition_iff.mp hgp) sub.toFinset hsub_fin (by omega), rfl⟩
    · rintro ⟨T, hTsub, hTcard, _, rfl⟩
      have hsub_mem : ∀ a ∈ T, a ∈ P := fun a ha => List.mem_toFinset.mp (hTsub ha)
      obtain ⟨sub, hsub, hsub_fin⟩ := exists_kSublists_of_subset hnd hsub_mem hTcard
      exact ⟨sub, List.mem_reverse.mpr hsub, by rw [hsub_fin]⟩
  have hhdd_eq : ∀ q : Point d,
      hdd P.toFinset q = (H.map (fun h => |h.signedDist q|)).sum := by
    intro q
    rw [hdd_eq_sum]
    have hfin_eq : (H.map HyperplaneRep.toAffineSubspace).toFinset = hyperplanesOf P.toFinset := by
      ext S; rw [List.mem_toFinset, hmem_iff]
    rw [← hfin_eq, List.sum_toFinset _ hnodup_H, List.map_map]
    congr 1
    apply List.map_congr_left
    intro h _
    exact h.infDist_eq_abs_signedDist q
  exact ⟨hlen_H, hnodup_H, hmem_iff, hhdd_eq⟩

/-- Direct real-RAM evaluation of `∑_{h ∈ H} |⟪h.normal, q⟫ - h.offset|` in `O(d |H|)` steps. -/
public def rEvalHddOnList {d : ℕ} (H : List (HyperplaneRep d)) (q : Point d) : RealRAM ℝ :=
  rFoldl (fun acc h => do
    let dot ← rDot h.normal q
    let sd ← rSub dot h.offset
    let ad ← rAbs sd
    rAdd acc ad) 0 H

public theorem ramSteps_rEvalHddOnList_le {d : ℕ} (H : List (HyperplaneRep d)) (q : Point d) :
    ramSteps (rEvalHddOnList H q) ≤ H.length * (2 * d + 4) := by
  unfold rEvalHddOnList
  apply ramSteps_rFoldl_le
  intro acc h
  simp only [ramSteps_bind, ramSteps_rDot, ramSteps_rSub, ramSteps_rAdd, ramEval_rSub]
  have habs := ramSteps_rAbs_le (ramEval (rDot h.normal q) - h.offset)
  omega

public theorem ramEval_rEvalHddOnList {d : ℕ} (H : List (HyperplaneRep d)) (q : Point d) :
    ramEval (rEvalHddOnList H q) = (H.map (fun h => |h.signedDist q|)).sum := by
  unfold rEvalHddOnList
  rw [ramEval_rFoldl]
  have hstep : (fun a (h : HyperplaneRep d) => ramEval (do
      let dot ← rDot h.normal q
      let sd ← rSub dot h.offset
      let ad ← rAbs sd
      rAdd a ad)) = (fun a h => a + |h.signedDist q|) := by
    funext a h
    simp only [ramEval_bind, ramEval_rDot_inner, ramEval_rSub, ramEval_rAbs, ramEval_rAdd,
      HyperplaneRep.signedDist_eq]
  rw [hstep]
  have hgen : ∀ (acc : ℝ) (ls : List (HyperplaneRep d)),
      ls.foldl (fun a h => a + |h.signedDist q|) acc =
        acc + (ls.map (fun h => |h.signedDist q|)).sum := by
    intro acc ls
    induction ls generalizing acc with
    | nil => simp
    | cons h rest ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih (acc + |h.signedDist q|)]
      ring
  rw [hgen 0 H, zero_add]

/-! ### Exact HDD Median Algorithm (Theorem `\label{thm:medianExact}`, `main.tex:333-335`) -/

/-- Exact real-RAM algorithm finding an HDD median of `P ⊂ ℝ^d` (`1 ≤ d`) in
`O(d n^{d^2} log n)` time (`main.tex:325-335`). -/
public noncomputable def rFindExactHddMedian {d : ℕ} (hd : 1 ≤ d) (P : List (Point d)) :
    RealRAM (Point d) := do
  let H ← rHyperplanesOfList hd P
  let initVal ← rEvalHddOnList H 0
  let best ← rFoldl (fun (best : Point d × ℝ) (sub : List (HyperplaneRep d)) =>
    if hlen : sub.length = d - 1 then do
      let lineOpt ← rLineOfSystem (d := d)
        (fun r j => (sub[r.1]'(by omega)).normal j)
        (fun r => (sub[r.1]'(by omega)).offset)
      match lineOpt with
      | none => pure best
      | some (p₀, v) =>
        let terms ← rMap (fun h : HyperplaneRep d => do
          let a ← rDot h.normal v
          let dp ← rDot h.normal p₀
          let b ← rSub dp h.offset
          pure (a, b)) H
        let res ← rMinLinearAbsSum1D 0 0 terms
        match res with
        | .minAt tStar =>
          let candFun ← rTabulate d (fun j => do
            let tv ← rMul tStar (v j)
            rAdd (p₀ j) tv)
          let cand : Point d := WithLp.toLp 2 candFun
          let candVal ← rEvalHddOnList H cand
          let better ← rLe candVal best.2
          if better then pure (cand, candVal) else pure best
        | _ => pure best
    else
      pure best) (0, initVal) (kSublists (d - 1) H)
  pure best.1

/-- **Correctness of Theorem `\label{thm:medianExact}` (`main.tex:333-335`)**: for every
general-position finite set `P ⊂ ℝ^d` (`1 ≤ d`, `d + 1 ≤ P.length`), `rFindExactHddMedian hd P`
returns an exact global HDD median of `P`. -/
public theorem ramEval_rFindExactHddMedian_isHddMedian {d : ℕ} (hd : 1 ≤ d)
    {P : List (Point d)} (hnd : P.Nodup) (hcard : d + 1 ≤ P.length)
    (hgp : InGeneralPosition (d := d) (by classical exact P.toFinset)) :
    IsHddMedian (d := d) (by classical exact P.toFinset)
      (ramEval (rFindExactHddMedian hd P)) := by
  classical
  set Pfin : Finset (Point d) := P.toFinset
  have hPfin_card : Pfin.card = P.length := List.toFinset_card_of_nodup hnd
  have hspan : HyperplanesSpanning Pfin :=
    hyperplanesSpanning_of_affineSpan_eq_top hd
      (affineSpan_eq_top_of_generalPosition hgp (by omega))
  obtain ⟨qMed, f, hqMed_med, hf_mem, hf_inter⟩ := exists_hddMedian_on_intersection hd hspan
  obtain ⟨_, hH_nd, hH_mem, hH_hdd⟩ := ramEval_rHyperplanesOfList_spec hd hnd hgp
  set H := ramEval (rHyperplanesOfList hd P)
  -- For each `i : Fin d`, find the unique `rep_i ∈ H` with `rep_i.toAffineSubspace = f i`.
  have hrep_ex : ∀ i : Fin d, ∃ h ∈ H, h.toAffineSubspace = f i := by
    intro i
    have hm : f i ∈ H.map HyperplaneRep.toAffineSubspace := (hH_mem (f i)).mpr (hf_mem i)
    exact List.mem_map.mp hm
  let repF : Fin d → HyperplaneRep d := fun i => (hrep_ex i).choose
  have hrepF_mem : ∀ i : Fin d, repF i ∈ H := fun i => (hrep_ex i).choose_spec.1
  have hrepF_eq : ∀ i : Fin d, (repF i).toAffineSubspace = f i :=
    fun i => (hrep_ex i).choose_spec.2
  -- Show the `d` normals `(repF i).normal` are linearly independent (hence distinct).
  have hnormals_indep :
      RowsLinearIndependent (fun i : Fin d => fun j : Fin d => (repF i).normal j) := by
    -- The `d` normals span `ℝ^d` because `⋂ i, (f i).direction = ⊥`.
    have hdir_bot : ⨅ i : Fin d, (f i).direction = ⊥ := by
      rw [eq_bot_iff]
      intro v hv
      rw [Submodule.mem_bot]
      have hq_in : ∀ i : Fin d, qMed ∈ f i := by
        intro i
        have hm : qMed ∈ ⋂ j : Fin d, (f j : Set (Point d)) := by rw [hf_inter]; rfl
        exact Set.mem_iInter.mp hm i
      have hv_in : ∀ i : Fin d, v + qMed ∈ f i := by
        intro i
        exact AffineSubspace.vadd_mem_of_mem_direction
          ((Submodule.mem_iInf _).mp hv i) (hq_in i)
      have hvq_eq : v + qMed = qMed := by
        have hm : v + qMed ∈ ⋂ j : Fin d, (f j : Set (Point d)) := Set.mem_iInter.mpr hv_in
        rw [hf_inter, Set.mem_singleton_iff] at hm
        exact hm
      exact add_right_cancel (hvq_eq.trans (zero_add qMed).symm)
    have hspan_top : Submodule.span ℝ (Set.range (fun i : Fin d => (repF i).normal)) = ⊤ := by
      have horth : (Submodule.span ℝ (Set.range (fun i : Fin d => (repF i).normal)))ᗮ = ⊥ := by
        rw [eq_bot_iff]
        intro v hv
        rw [Submodule.mem_bot]
        have hv_dir : v ∈ ⨅ i : Fin d, (f i).direction := by
          rw [Submodule.mem_iInf]
          intro i
          rw [← hrepF_eq i, (repF i).mem_direction_iff]
          exact (Submodule.mem_orthogonal _ _).mp hv _ (Submodule.subset_span ⟨i, rfl⟩)
        rwa [hdir_bot, Submodule.mem_bot] at hv_dir
      rw [← Submodule.orthogonal_orthogonal (Submodule.span ℝ _), horth,
        Submodule.bot_orthogonal_eq_top]
    have hlin : LinearIndependent ℝ (fun i : Fin d => (repF i).normal) :=
      linearIndependent_of_top_le_span_of_card_eq_finrank (le_of_eq hspan_top.symm)
        (by rw [finrank_euclideanSpace, Fintype.card_fin])
    rw [rowsLinearIndependent_iff]
    intro c hc
    rw [Fintype.linearIndependent_iff] at hlin
    funext i
    apply hlin c
    ext j
    rw [WithLp.ofLp_sum, Finset.sum_apply, PiLp.zero_apply]
    simpa [PiLp.smul_apply, smul_eq_mul] using hc j
  have hrepF_inj : Function.Injective repF := by
    intro i₁ i₂ hEq
    by_contra hne
    let c : Fin d → ℝ := fun i => if i = i₁ then 1 else if i = i₂ then -1 else 0
    have hc0 : c = 0 := by
      apply (rowsLinearIndependent_iff.mp hnormals_indep) c
      intro j
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ i₂⟩)]
      have hrest : ∑ r ∈ (Finset.univ.erase i₁).erase i₂, c r * (repF r).normal j = 0 := by
        apply Finset.sum_eq_zero
        intro r hr
        have h1 : r ≠ i₂ := (Finset.mem_erase.mp hr).1
        have h2 : r ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
        simp [c, h1, h2]
      rw [hrest, add_zero]
      simp [c, Ne.symm hne, hEq]
    have h1 := congrFun hc0 i₁
    simp [c] at h1
  -- Take the `(d - 1)`-element Finset `S = {repF 0, ..., repF (d - 2)} ⊆ H` in `kSublists`.
  let S : Finset (HyperplaneRep d) :=
    Finset.univ.image (fun r : Fin (d - 1) => repF ⟨r.1, by omega⟩)
  have hS_card : S.card = d - 1 := by
    rw [Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
      have h' : (⟨a.1, by omega⟩ : Fin d) = ⟨b.1, by omega⟩ := hrepF_inj h
      exact congrArg (Fin.val : Fin d → ℕ) h')), Finset.card_univ, Fintype.card_fin]
  have hS_sub : ∀ h ∈ S, h ∈ H := by
    intro h hh
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hh
    exact hrepF_mem _
  have hH_nodup : H.Nodup := List.Nodup.of_map _ hH_nd
  obtain ⟨subStar, hsubStar_mem, hsubStar_fin⟩ :=
    exists_kSublists_of_subset hH_nodup hS_sub hS_card
  -- Define the fold step function cleanly.
  let stepFn : (Point d × ℝ) → List (HyperplaneRep d) → RealRAM (Point d × ℝ) :=
    fun best sub =>
      if hlen : sub.length = d - 1 then do
        let lineOpt ← rLineOfSystem (d := d)
          (fun r j => (sub[r.1]'(by omega)).normal j)
          (fun r => (sub[r.1]'(by omega)).offset)
        match lineOpt with
        | none => pure best
        | some (p₀, v) =>
          let terms ← rMap (fun h : HyperplaneRep d => do
            let a ← rDot h.normal v
            let dp ← rDot h.normal p₀
            let b ← rSub dp h.offset
            pure (a, b)) H
          let res ← rMinLinearAbsSum1D 0 0 terms
          match res with
          | .minAt tStar =>
            let candFun ← rTabulate d (fun j => do
              let tv ← rMul tStar (v j)
              rAdd (p₀ j) tv)
            let cand : Point d := WithLp.toLp 2 candFun
            let candVal ← rEvalHddOnList H cand
            let better ← rLe candVal best.2
            if better then pure (cand, candVal) else pure best
          | _ => pure best
      else
        pure best
  -- Invariant of `stepFn`: preserves `best.2 = hdd Pfin best.1` and never increases `best.2`.
  have hstep_inv : ∀ best sub, best.2 = hdd Pfin best.1 →
      let best' := ramEval (stepFn best sub)
      best'.2 = hdd Pfin best'.1 ∧ best'.2 ≤ best.2 := by
    intro best sub hinv
    dsimp [stepFn]
    split_ifs with hlen
    · simp only [ramEval_bind]
      cases ramEval (rLineOfSystem (d := d)
        (fun r j => (sub[r.1]'(by omega)).normal j)
        (fun r => (sub[r.1]'(by omega)).offset)) with
      | none =>
        simp only [ramEval_pure]
        exact ⟨hinv, le_rfl⟩
      | some pv =>
        simp only [ramEval_bind]
        cases ramEval (rMinLinearAbsSum1D 0 0 (ramEval (rMap (fun h : HyperplaneRep d => do
          let a ← rDot h.normal pv.2
          let dp ← rDot h.normal pv.1
          let b ← rSub dp h.offset
          pure (a, b)) H))) with
        | minAt tStar =>
          simp only [ramEval_bind, ramEval_rEvalHddOnList]
          set cand : Point d := WithLp.toLp 2 (ramEval (rTabulate d (fun j => do
            let tv ← rMul tStar (pv.2 j)
            rAdd (pv.1 j) tv)))
          have hval : (H.map (fun h => |h.signedDist cand|)).sum = hdd Pfin cand :=
            (hH_hdd cand).symm
          split_ifs with hbet
          · simp only [ramEval_pure]
            have hle := (ramEval_rLe_eq_true _ _).mp hbet
            exact ⟨hval, hle⟩
          · simp only [ramEval_pure]
            exact ⟨hinv, le_rfl⟩
        | unboundedPos =>
          simp only [ramEval_pure]
          exact ⟨hinv, le_rfl⟩
        | unboundedNeg =>
          simp only [ramEval_pure]
          exact ⟨hinv, le_rfl⟩
    · simp only [ramEval_pure]
      exact ⟨hinv, le_rfl⟩
  -- At `subStar`, `stepFn` achieves `best'.2 ≤ hdd Pfin qMed`.
  have hstep_star : ∀ best, best.2 = hdd Pfin best.1 →
      (ramEval (stepFn best subStar)).2 ≤ hdd Pfin qMed := by
    intro best hinv
    have hlen : subStar.length = d - 1 := mem_kSublists_length hsubStar_mem
    have hsubStar_nd : subStar.Nodup := hH_nodup.sublist (mem_kSublists_sublist hsubStar_mem)
    -- Every entry of `subStar` is `repF (idx r)` for an injective map `idx : Fin (d - 1) → Fin d`.
    have hidx_ex : ∀ r : Fin (d - 1), ∃ i : Fin d, subStar[r.1]'(by omega) = repF i := by
      intro r
      have hm : subStar[r.1]'(by omega) ∈ S := by
        rw [← hsubStar_fin, List.mem_toFinset]; exact List.getElem_mem _
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
      exact ⟨⟨j.1, by omega⟩, hj.symm⟩
    let idx : Fin (d - 1) → Fin d := fun r => (hidx_ex r).choose
    have hidx_eq : ∀ r : Fin (d - 1), subStar[r.1]'(by omega) = repF (idx r) :=
      fun r => (hidx_ex r).choose_spec
    have hidx_inj : Function.Injective idx := by
      intro r₁ r₂ hEq
      have h1 : subStar[r₁.1]'(by omega) = subStar[r₂.1]'(by omega) := by
        rw [hidx_eq r₁, hidx_eq r₂, hEq]
      exact Fin.ext ((List.Nodup.getElem_inj_iff hsubStar_nd).mp h1)
    have hrows : RowsLinearIndependent
        (fun r : Fin (d - 1) => fun j : Fin d => (subStar[r.1]'(by omega)).normal j) := by
      rw [rowsLinearIndependent_iff]
      intro c hc
      let cFull : Fin d → ℝ := fun i =>
        if h : ∃ r : Fin (d - 1), idx r = i then c h.choose else 0
      have hcFull0 : cFull = 0 := by
        apply (rowsLinearIndependent_iff.mp hnormals_indep) cFull
        intro j
        rw [← hc j]
        rw [← Finset.sum_subset (s₁ := Finset.univ.image idx) (Finset.subset_univ _)]
        · rw [Finset.sum_image (fun a _ b _ h => hidx_inj h)]
          apply Finset.sum_congr rfl
          intro r _
          have hex : ∃ r' : Fin (d - 1), idx r' = idx r := ⟨r, rfl⟩
          have hch : hex.choose = r := hidx_inj hex.choose_spec
          simp [cFull, hex, hch, hidx_eq r]
        · intro i _ hnot
          have hno : ¬ ∃ r : Fin (d - 1), idx r = i := by
            rintro ⟨r, rfl⟩; exact hnot (Finset.mem_image_of_mem _ (Finset.mem_univ r))
          simp [cFull, hno]
      funext r
      have hr0 := congrFun hcFull0 (idx r)
      have hex : ∃ r' : Fin (d - 1), idx r' = idx r := ⟨r, rfl⟩
      have hch : hex.choose = r := hidx_inj hex.choose_spec
      simpa [cFull, hex, hch] using hr0
    obtain ⟨p₀, v, hline, _, hline_spec⟩ := ramEval_rLineOfSystem_of_rowsIndep hd
      (b := fun r => (subStar[r.1]'(by omega)).offset) hrows
    -- `qMed` lies on every `f (idx r)`, so `qMed = p₀ + tMed • v` for some `tMed : ℝ`.
    have hqMed_sol : ∀ r : Fin (d - 1),
        ∑ j : Fin d, (subStar[r.1]'(by omega)).normal j * qMed j =
          (subStar[r.1]'(by omega)).offset := by
      intro r
      have hm : qMed ∈ f (idx r) := by
        have hmem : qMed ∈ ⋂ i : Fin d, (f i : Set (Point d)) := by rw [hf_inter]; rfl
        exact Set.mem_iInter.mp hmem (idx r)
      rw [← hrepF_eq (idx r), HyperplaneRep.mem_toAffineSubspace_iff] at hm
      rw [hidx_eq r, ← hm, PiLp.inner_apply]
      apply Finset.sum_congr rfl; intro j _
      simp only [RCLike.inner_apply, conj_trivial]; ring
    obtain ⟨tMed, hqMed_eq⟩ := (hline_spec qMed).mp hqMed_sol
    let terms := ramEval (rMap (fun h : HyperplaneRep d => do
      let a ← rDot h.normal v
      let dp ← rDot h.normal p₀
      let b ← rSub dp h.offset
      pure (a, b)) H)
    have hterms_eval : ∀ t : ℝ,
        (terms.map (fun ab => |ab.1 * t + ab.2|)).sum = hdd Pfin (p₀ + t • v) := by
      intro t
      rw [hH_hdd (p₀ + t • v)]
      dsimp [terms]
      rw [ramEval_rMap, List.map_map]
      congr 1
      apply List.map_congr_left
      intro h _
      simp only [Function.comp_apply, ramEval_bind, ramEval_pure, ramEval_rDot_inner, ramEval_rSub,
        HyperplaneRep.signedDist_eq, inner_add_right, inner_smul_right]
      congr 1
      ring
    obtain ⟨tStar, hmin_eq, hmin_opt⟩ := ramEval_rMinLinearAbsSum1D_zero terms
    have hcand_eq : WithLp.toLp 2 (ramEval (rTabulate d (fun j => do
        let tv ← rMul tStar (v j)
        rAdd (p₀ j) tv))) = p₀ + tStar • v := by
      ext j
      simp [ramEval_rTabulate, ramEval_rMul, ramEval_rAdd]
    have hcand_le : hdd Pfin (p₀ + tStar • v) ≤ hdd Pfin qMed := by
      rw [hqMed_eq, ← hterms_eval tStar, ← hterms_eval tMed]
      exact hmin_opt tMed
    dsimp [stepFn]
    simp only [hlen, ↓reduceDIte, ramEval_bind, hline]
    dsimp only [terms] at hmin_eq
    rw [hmin_eq]
    simp only [ramEval_bind, hcand_eq, ramEval_rEvalHddOnList, ← hH_hdd]
    split_ifs with hbet
    · simp only [ramEval_pure]
      exact hcand_le
    · simp only [ramEval_pure]
      have hgt : best.2 < hdd Pfin (p₀ + tStar • v) := (ramEval_rLe_eq_false _ _).mp
        (Bool.eq_false_iff.mpr hbet)
      linarith
  -- Fold induction: after folding over `kSublists (d - 1) H`, `best.2 = hdd Pfin best.1` and
  -- `best.2 ≤ hdd Pfin qMed`.
  have hfold_spec : ∀ (ls : List (List (HyperplaneRep d))) (init : Point d × ℝ),
      init.2 = hdd Pfin init.1 →
      let out := ramEval (rFoldl stepFn init ls)
      out.2 = hdd Pfin out.1 ∧ out.2 ≤ init.2 ∧
        (subStar ∈ ls → out.2 ≤ hdd Pfin qMed) := by
    intro ls
    induction ls with
    | nil =>
      intro init hinit
      dsimp only
      rw [ramEval_rFoldl, List.foldl_nil]
      exact ⟨hinit, le_rfl, fun h => absurd h (List.not_mem_nil)⟩
    | cons s rest ih =>
      intro init hinit
      dsimp only
      rw [ramEval_rFoldl, List.foldl_cons]
      obtain ⟨h1_inv, h1_le⟩ := hstep_inv init s hinit
      obtain ⟨h2_inv, h2_le, h2_mem⟩ := ih (ramEval (stepFn init s)) h1_inv
      rw [ramEval_rFoldl] at h2_inv h2_le h2_mem
      refine ⟨h2_inv, le_trans h2_le h1_le, ?_⟩
      intro hmem
      rw [List.mem_cons] at hmem
      rcases hmem with rfl | hrest
      · exact le_trans h2_le (hstep_star init hinit)
      · exact h2_mem hrest
  have hinit_eq : ramEval (rEvalHddOnList H 0) = hdd Pfin 0 := by
    rw [ramEval_rEvalHddOnList, hH_hdd 0]
  obtain ⟨hout_inv, _, hout_le⟩ :=
    hfold_spec (kSublists (d - 1) H) (0, ramEval (rEvalHddOnList H 0)) hinit_eq
  have hout_med : (ramEval (rFoldl stepFn (0, ramEval (rEvalHddOnList H 0))
      (kSublists (d - 1) H))).2 ≤ hdd Pfin qMed := hout_le hsubStar_mem
  have heval_out : ramEval (rFindExactHddMedian hd P) =
      (ramEval (rFoldl stepFn (0, ramEval (rEvalHddOnList H 0)) (kSublists (d - 1) H))).1 := by
    simp [rFindExactHddMedian, stepFn, H]
  rw [isHddMedian_iff]
  intro q
  rw [heval_out, ← hout_inv]
  exact le_trans hout_med ((isHddMedian_iff.mp hqMed_med) q)

/-! ### `O(d n^{d^2} log n)` Running-Time Bound (Theorem `\label{thm:medianExact}`) -/

private lemma choose_le_pow (n k : ℕ) : n.choose k ≤ n ^ k := by
  calc
    n.choose k ≤ n.descFactorial k := Nat.choose_le_descFactorial n k
    _ ≤ n ^ k := Nat.descFactorial_le_pow n k

private lemma clog_two_pow_le (n d : ℕ) : Nat.clog 2 (n ^ d) ≤ d * Nat.clog 2 n := by
  by_cases hn : n = 0
  · subst hn
    cases d with
    | zero => simp
    | succ d' => simp
  · by_cases hn1 : n = 1
    · subst hn1; simp
    · apply Nat.clog_le_of_le_pow
      rw [mul_comm, pow_mul]
      exact Nat.pow_le_pow_left (Nat.le_pow_clog (b := 2) (by norm_num) n) d

private lemma sq_le_pow_of_ge {d n : ℕ} (hd : 1 ≤ d) (hn : d + 1 ≤ n) : d ^ 2 ≤ n ^ d := by
  match d with
  | 0 => omega
  | 1 => simp; omega
  | 2 =>
    have : 3 ≤ n := by omega
    nlinarith
  | 3 =>
    calc
      3 ^ 2 ≤ 4 ^ 3 := by norm_num
      _ ≤ n ^ 3 := Nat.pow_le_pow_left (by omega) 3
  | k + 4 =>
    have h2 : 2 ≤ k + 4 := by omega
    have hpow : n ^ 2 ≤ n ^ (k + 4) := Nat.pow_le_pow_right (by omega) h2
    have hsq : (k + 4) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left (by omega) 2
    exact le_trans hsq hpow

/-- **Time complexity of Theorem `\label{thm:medianExact}` (`main.tex:333-335`)**: for every
general-position set `P ⊂ ℝ^d` (`1 ≤ d`, `d + 1 ≤ n`), `rFindExactHddMedian hd P` executes at most
`100 * d * n ^ (d ^ 2) * (Nat.clog 2 n + 1)` real-RAM operations. -/
public theorem ramSteps_rFindExactHddMedian_le {d : ℕ} (hd : 1 ≤ d)
    {P : List (Point d)} (hnd : P.Nodup) (hcard : d + 1 ≤ P.length)
    (hgp : InGeneralPosition (d := d) (by classical exact P.toFinset)) :
    ramSteps (rFindExactHddMedian hd P) ≤
      100 * d * P.length ^ (d ^ 2) * (Nat.clog 2 P.length + 1) := by
  classical
  set n := P.length
  set H := ramEval (rHyperplanesOfList hd P)
  obtain ⟨hH_len, _, _, _⟩ := ramEval_rHyperplanesOfList_spec hd hnd hgp
  have hH_le : H.length ≤ n ^ d := by
    rw [hH_len]; exact choose_le_pow n d
  have hn_ge2 : 2 ≤ n := by omega
  have hnd_pos : 1 ≤ n ^ d := Nat.one_le_pow d n (by omega)
  have hd2_le : d ^ 2 ≤ n ^ d := sq_le_pow_of_ge hd hcard
  have hd3_le : d ^ 3 ≤ d * n ^ d := by
    calc
      d ^ 3 = d * d ^ 2 := by ring
      _ ≤ d * n ^ d := Nat.mul_le_mul_left d hd2_le
  -- Bound Step 1: `rHyperplanesOfList`.
  have hstep1 : ramSteps (rHyperplanesOfList hd P) ≤ 25 * d * n ^ (d ^ 2) := by
    have h1 := ramSteps_rHyperplanesOfList_le hd P
    have hpoly : d * (2 * d * d + 7 * d + 8) + 5 ≤ 22 * d ^ 3 := by
      have : 1 ≤ d ^ 2 := by nlinarith
      have : d ≤ d ^ 2 := by nlinarith
      nlinarith
    have h1' : ramSteps (rHyperplanesOfList hd P) ≤ n ^ d * (22 * d ^ 3) :=
      le_trans h1 (Nat.mul_le_mul (choose_le_pow n d) hpoly)
    by_cases hd1 : d = 1
    · subst hd1
      simp only [pow_one, one_pow, mul_one] at h1' ⊢
      omega
    · have hd2 : 2 ≤ d := by omega
      have h2d_le : 2 * d ≤ d ^ 2 := by nlinarith
      have hpow_le : n ^ (2 * d) ≤ n ^ (d ^ 2) := Nat.pow_le_pow_right (by omega) h2d_le
      calc
        ramSteps (rHyperplanesOfList hd P) ≤ n ^ d * (22 * d ^ 3) := h1'
        _ ≤ n ^ d * (22 * (d * n ^ d)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 22 hd3_le)
        _ = 22 * d * n ^ (2 * d) := by rw [two_mul, pow_add]; ring
        _ ≤ 22 * d * n ^ (d ^ 2) := Nat.mul_le_mul_left (22 * d) hpow_le
        _ ≤ 25 * d * n ^ (d ^ 2) := Nat.mul_le_mul_right _ (by omega)
  -- Bound Step 2: `rEvalHddOnList H 0`.
  have hstep2 : ramSteps (rEvalHddOnList H 0) ≤ 6 * d * n ^ d := by
    have h2 := ramSteps_rEvalHddOnList_le H 0
    have : 2 * d + 4 ≤ 6 * d := by omega
    calc
      ramSteps (rEvalHddOnList H 0) ≤ H.length * (2 * d + 4) := h2
      _ ≤ n ^ d * (6 * d) := Nat.mul_le_mul hH_le this
      _ = 6 * d * n ^ d := by ring
  -- Bound each iteration of the main loop over `kSublists (d - 1) H`.
  have hper_iter : ∀ (best : Point d × ℝ) (sub : List (HyperplaneRep d)),
      ramSteps (if hlen : sub.length = d - 1 then do
        let lineOpt ← rLineOfSystem (d := d)
          (fun r j => (sub[r.1]'(by omega)).normal j)
          (fun r => (sub[r.1]'(by omega)).offset)
        match lineOpt with
        | none => pure best
        | some (p₀, v) =>
          let terms ← rMap (fun h : HyperplaneRep d => do
            let a ← rDot h.normal v
            let dp ← rDot h.normal p₀
            let b ← rSub dp h.offset
            pure (a, b)) H
          let res ← rMinLinearAbsSum1D 0 0 terms
          match res with
          | .minAt tStar =>
            let candFun ← rTabulate d (fun j => do
              let tv ← rMul tStar (v j)
              rAdd (p₀ j) tv)
            let cand : Point d := WithLp.toLp 2 candFun
            let candVal ← rEvalHddOnList H cand
            let better ← rLe candVal best.2
            if better then pure (cand, candVal) else pure best
          | _ => pure best
      else pure best) ≤ 60 * d * n ^ d * (Nat.clog 2 n + 1) := by
    intro best sub
    set M := d * n ^ d
    set L := Nat.clog 2 n + 1
    have hM_pos : 1 ≤ M := Nat.mul_pos hd hnd_pos
    have hL_pos : 1 ≤ L := Nat.succ_pos _
    have hM_le_ML : M ≤ M * L := Nat.le_mul_of_pos_right M hL_pos
    split_ifs with hlen
    · simp only [ramSteps_bind]
      have hline := ramSteps_rLineOfSystem_le (d := d)
        (fun r j => (sub[r.1]'(by omega)).normal j)
        (fun r => (sub[r.1]'(by omega)).offset)
      have hline' : ramSteps (rLineOfSystem (d := d)
          (fun r j => (sub[r.1]'(by omega)).normal j)
          (fun r => (sub[r.1]'(by omega)).offset)) ≤ 11 * M := by
        have hpoly : d * (2 * d * d + 6 * d + 2) + 1 ≤ 11 * d ^ 3 := by
          have : 1 ≤ d ^ 2 := by nlinarith
          have : d ≤ d ^ 2 := by nlinarith
          nlinarith
        exact le_trans hline (le_trans hpoly (by
          calc 11 * d ^ 3 ≤ 11 * M := Nat.mul_le_mul_left 11 hd3_le))
      cases ramEval (rLineOfSystem (d := d)
        (fun r j => (sub[r.1]'(by omega)).normal j)
        (fun r => (sub[r.1]'(by omega)).offset)) with
      | none =>
        simp only [ramSteps_pure, add_zero]
        have h60 : 60 * d * n ^ d * L = 60 * (M * L) := by dsimp [M]; ring
        have h11 : 11 * M ≤ 11 * (M * L) := Nat.mul_le_mul_left 11 hM_le_ML
        omega
      | some pv =>
        simp only [ramSteps_bind]
        have hmap : ramSteps (rMap (fun h : HyperplaneRep d => do
            let a ← rDot h.normal pv.2
            let dp ← rDot h.normal pv.1
            let b ← rSub dp h.offset
            pure (a, b)) H) ≤ 5 * M := by
          have hm : ramSteps (rMap (fun h : HyperplaneRep d => do
              let a ← rDot h.normal pv.2
              let dp ← rDot h.normal pv.1
              let b ← rSub dp h.offset
              pure (a, b)) H) ≤ H.length * (4 * d + 1) := by
            apply ramSteps_rMap_le (c := 4 * d + 1)
            intro h
            simp only [ramSteps_bind, ramSteps_pure, ramSteps_rDot, ramSteps_rSub]
            omega
          have h41 : 4 * d + 1 ≤ 5 * d := by omega
          calc
            _ ≤ H.length * (4 * d + 1) := hm
            _ ≤ n ^ d * (5 * d) := Nat.mul_le_mul hH_le h41
            _ = 5 * M := by dsimp [M]; ring
        set terms := ramEval (rMap (fun h : HyperplaneRep d => do
          let a ← rDot h.normal pv.2
          let dp ← rDot h.normal pv.1
          let b ← rSub dp h.offset
          pure (a, b)) H)
        have hterms_len : terms.length = H.length := by
          dsimp [terms]; rw [ramEval_rMap, List.length_map]
        have hmin : ramSteps (rMinLinearAbsSum1D 0 0 terms) ≤ 21 * M * L := by
          have hm := ramSteps_rMinLinearAbsSum1D_le 0 0 terms
          rw [hterms_len] at hm
          have hclog : Nat.clog 2 H.length ≤ d * Nat.clog 2 n :=
            le_trans (Nat.clog_mono_right 2 hH_le) (clog_two_pow_le n d)
          have h1 : H.length * Nat.clog 2 H.length ≤ M * Nat.clog 2 n := by
            calc
              H.length * Nat.clog 2 H.length ≤ n ^ d * (d * Nat.clog 2 n) :=
                Nat.mul_le_mul hH_le hclog
              _ = M * Nat.clog 2 n := by dsimp [M]; ring
          have h2 : 10 * H.length + 10 ≤ 20 * M := by
            have hH_M : H.length ≤ M := by
              calc
                H.length ≤ n ^ d := hH_le
                _ = 1 * n ^ d := (one_mul _).symm
                _ ≤ d * n ^ d := Nat.mul_le_mul_right _ hd
            omega
          have h1' : H.length * Nat.clog 2 H.length ≤ M * L :=
            le_trans h1 (Nat.mul_le_mul_left M (Nat.le_succ _))
          have h2' : 10 * H.length + 10 ≤ 20 * (M * L) :=
            le_trans h2 (Nat.mul_le_mul_left 20 hM_le_ML)
          have h21 : M * L + 20 * (M * L) = 21 * M * L := by ring
          omega
        cases ramEval (rMinLinearAbsSum1D 0 0 terms) with
        | minAt tStar =>
          simp only [ramSteps_bind]
          have htab : ramSteps (rTabulate d (fun j => do
              let tv ← rMul tStar (pv.2 j)
              rAdd (pv.1 j) tv)) ≤ 2 * M := by
            have ht : ramSteps (rTabulate d (fun j => do
                let tv ← rMul tStar (pv.2 j)
                rAdd (pv.1 j) tv)) ≤ d * 2 := by
              apply ramSteps_rTabulate_le (c := 2)
              intro _
              simp [ramSteps_rMul, ramSteps_rAdd]
            calc
              _ ≤ d * 2 := ht
              _ = 2 * (d * 1) := by ring
              _ ≤ 2 * (d * n ^ d) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left d hnd_pos)
          have hev : ∀ q : Point d, ramSteps (rEvalHddOnList H q) ≤ 6 * M := by
            intro q
            have he := ramSteps_rEvalHddOnList_le H q
            have : 2 * d + 4 ≤ 6 * d := by omega
            calc
              _ ≤ H.length * (2 * d + 4) := he
              _ ≤ n ^ d * (6 * d) := Nat.mul_le_mul hH_le this
              _ = 6 * M := by dsimp [M]; ring
          have hev_cand := hev (WithLp.toLp 2 (ramEval (rTabulate d (fun j => do
            let tv ← rMul tStar (pv.2 j)
            rAdd (pv.1 j) tv))))
          rw [ramSteps_rLe]
          have hlast : ∀ (b : Bool) (c : Point d × ℝ),
              ramSteps (if b then pure c else pure best) = 0 := fun b c => by cases b <;> simp
          rw [hlast]
          have h11 : 11 * M ≤ 11 * (M * L) := Nat.mul_le_mul_left 11 hM_le_ML
          have h5 : 5 * M ≤ 5 * (M * L) := Nat.mul_le_mul_left 5 hM_le_ML
          have h2 : 2 * M ≤ 2 * (M * L) := Nat.mul_le_mul_left 2 hM_le_ML
          have h6 : 6 * M ≤ 6 * (M * L) := Nat.mul_le_mul_left 6 hM_le_ML
          have h1 : 1 ≤ M * L := le_trans hM_pos hM_le_ML
          have h60 : 60 * d * n ^ d * L = 60 * (M * L) := by dsimp [M]; ring
          have h21 : 21 * M * L = 21 * (M * L) := by ring
          omega
        | unboundedPos =>
          simp only [ramSteps_pure, add_zero]
          have h11 : 11 * M ≤ 11 * (M * L) := Nat.mul_le_mul_left 11 hM_le_ML
          have h5 : 5 * M ≤ 5 * (M * L) := Nat.mul_le_mul_left 5 hM_le_ML
          have h60 : 60 * d * n ^ d * L = 60 * (M * L) := by dsimp [M]; ring
          have h21 : 21 * M * L = 21 * (M * L) := by ring
          omega
        | unboundedNeg =>
          simp only [ramSteps_pure, add_zero]
          have h11 : 11 * M ≤ 11 * (M * L) := Nat.mul_le_mul_left 11 hM_le_ML
          have h5 : 5 * M ≤ 5 * (M * L) := Nat.mul_le_mul_left 5 hM_le_ML
          have h60 : 60 * d * n ^ d * L = 60 * (M * L) := by dsimp [M]; ring
          have h21 : 21 * M * L = 21 * (M * L) := by ring
          omega
    · simp
  -- Combine all steps.
  have hfold_steps := ramSteps_rFoldl_le hper_iter (0, ramEval (rEvalHddOnList H 0))
    (kSublists (d - 1) H)
  rw [length_kSublists] at hfold_steps
  have houter_count : H.length.choose (d - 1) ≤ n ^ (d ^ 2 - d) := by
    calc
      H.length.choose (d - 1) ≤ H.length ^ (d - 1) := choose_le_pow H.length (d - 1)
      _ ≤ (n ^ d) ^ (d - 1) := Nat.pow_le_pow_left hH_le (d - 1)
      _ = n ^ (d * (d - 1)) := (pow_mul n d (d - 1)).symm
      _ = n ^ (d ^ 2 - d) := by
          congr 1
          rw [Nat.mul_sub_left_distrib, mul_one, sq]
  have hpow_comb : n ^ (d ^ 2 - d) * n ^ d = n ^ (d ^ 2) := by
    rw [← pow_add]
    congr 1
    have : d ≤ d ^ 2 := by nlinarith
    omega
  have hstep3 :
      H.length.choose (d - 1) * (60 * d * n ^ d * (Nat.clog 2 n + 1)) ≤
        60 * d * n ^ (d ^ 2) * (Nat.clog 2 n + 1) := by
    calc
      H.length.choose (d - 1) * (60 * d * n ^ d * (Nat.clog 2 n + 1))
          ≤ n ^ (d ^ 2 - d) * (60 * d * n ^ d * (Nat.clog 2 n + 1)) :=
            Nat.mul_le_mul_right _ houter_count
      _ = 60 * d * (n ^ (d ^ 2 - d) * n ^ d) * (Nat.clog 2 n + 1) := by ring
      _ = 60 * d * n ^ (d ^ 2) * (Nat.clog 2 n + 1) := by rw [hpow_comb]
  have hnd_le_nd2 : n ^ d ≤ n ^ (d ^ 2) :=
    Nat.pow_le_pow_right (by omega) (by nlinarith : d ≤ d ^ 2)
  simp only [rFindExactHddMedian, ramSteps_bind, ramSteps_pure, add_zero]
  set K := d * n ^ (d ^ 2)
  set L := Nat.clog 2 n + 1
  have hL : 1 ≤ L := Nat.succ_pos _
  have hK_le : K ≤ K * L := Nat.le_mul_of_pos_right K hL
  have hstep1' : ramSteps (rHyperplanesOfList hd P) ≤ 25 * (K * L) :=
    le_trans hstep1 (by rw [mul_assoc]; exact Nat.mul_le_mul_left 25 hK_le)
  have hstep2' : ramSteps (rEvalHddOnList H 0) ≤ 6 * (K * L) := by
    have h2' : ramSteps (rEvalHddOnList H 0) ≤ 6 * K := by
      calc
        ramSteps (rEvalHddOnList H 0) ≤ 6 * d * n ^ d := hstep2
        _ = 6 * (d * n ^ d) := by ring
        _ ≤ 6 * (d * n ^ (d ^ 2)) := Nat.mul_le_mul_left 6 (Nat.mul_le_mul_left d hnd_le_nd2)
    exact le_trans h2' (Nat.mul_le_mul_left 6 hK_le)
  have hfold' := le_trans hfold_steps hstep3
  have h60 : 60 * d * n ^ (d ^ 2) * L = 60 * (K * L) := by dsimp [K]; ring
  have h100 : 100 * d * n ^ (d ^ 2) * L = 100 * (K * L) := by dsimp [K]; ring
  dsimp only [H] at hstep2' hfold'
  omega

end Papers.arxiv_2411_06114
