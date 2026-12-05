module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ariel Edery, "Two types of series
   expansions valid at strong coupling", arXiv:2406.01454 (v1),
   https://arxiv.org/abs/2406.01454, DOI: https://doi.org/10.1007/JHEP09(2024)063. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_01454.SecondSeriesPartitions

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# General `B̂^{2r}` and `Â^m B̂^{2r}` Expansions for the Second Series

Formalization of the general `B̂^{2r}` `f`-table master theorem, explicit `B̂^6` expansion and
small-`N` polynomial discrepancy counterexample, and the general `Â^m B̂^{2r}` indexed-position
transfer theorem (with repeated-entries counterexample) of Ariel Edery, *Two types of series
expansions valid at strong coupling* (`arXiv:2406.01454v1`), proven under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2406_01454

open MeasureTheory

/-! ### 1. General `B̂^{2r}` Expansion via `f`-Tables and Explicit `B̂^6` Formula -/

private lemma multiset_map_univ_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) :
    Multiset.map e Finset.univ.val = Finset.univ.val :=
  (Finset.map_val e.toEmbedding Finset.univ).symm.trans
    (congrArg Finset.val (Finset.map_univ_equiv e))

private def placedEdgeMult {N t : ℕ} (L : Nat.Partition t) (a : Fin t → ℕ)
    (s : Fin L.parts.card → Fin (N - 1)) (j : Fin (N - 2)) : ℕ :=
  ∑ p ∈ Finset.univ.filter (fun p : Fin L.parts.card ↦
    (s p).val ≤ j.val ∧ j.val < (s p).val + sortedPartsFun L p),
    if hlt : prefixSumFin (sortedPartsFun L) p.val + (j.val - (s p).val) < t then
      a ⟨prefixSumFin (sortedPartsFun L) p.val + (j.val - (s p).val), hlt⟩
    else 0

private lemma prefixSumFin_sorted_lt {t : ℕ} (L : Nat.Partition t) (p : Fin L.parts.card)
    {d : ℕ} (hd : d < sortedPartsFun L p) :
    prefixSumFin (sortedPartsFun L) p.val + d < t := by
  have h := prefixSumFin_add_lt (sortedPartsFun L) p hd; rwa [sortedPartsFun_sum L] at h

private lemma block_slice_bijective {t : ℕ} (L : Nat.Partition t) :
    Function.Bijective (fun q : Σ p : Fin L.parts.card, Fin (sortedPartsFun L p) ↦
      (⟨prefixSumFin (sortedPartsFun L) q.1.val + q.2.val,
        prefixSumFin_sorted_lt L q.1 q.2.isLt⟩ : Fin t)) := by
  simpa [sortedPartsFun_sum L] using
    (finCongr (sortedPartsFun_sum L)).bijective.comp (block_slice_bijective_gen (sortedPartsFun L))

private def placedEdgeEmb {N t : ℕ} (L : Nat.Partition t) {s : Fin L.parts.card → Fin (N - 1)}
    (hs : IsVertexDisjointPlacement (N := N) (sortedPartsFun L) s) :
    (Σ p : Fin L.parts.card, Fin (sortedPartsFun L p)) ↪ Fin (N - 2) :=
  ⟨fun x ↦ ⟨(s x.1).val + x.2.val, by
      have := (isVertexDisjointPlacement_iff.mp hs).1 x.1; have := x.2.isLt; omega⟩,
    fun ⟨p₁, d₁⟩ ⟨p₂, d₂⟩ h ↦ by
      have hv : (s p₁).val + d₁.val = (s p₂).val + d₂.val := congrArg Fin.val h
      have hp : p₁ = p₂ := by_contra fun hne ↦ by
        rcases (isVertexDisjointPlacement_iff.mp hs).2 p₁ p₂ hne with h1 | h2 <;>
          [(have := d₁.isLt; omega); (have := d₂.isLt; omega)]
      subst hp; exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))⟩

private def runLenAux (M : ℕ) (w : Fin M → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, j =>
    if hj : j < M then if w ⟨j, hj⟩ ≠ 0 then 1 + runLenAux M w fuel (j + 1) else 0 else 0

private lemma runLenAux_spec {M : ℕ} (w : Fin M → ℕ) {fuel j d : ℕ} (hf : M - j ≤ fuel) :
    d < runLenAux M w fuel j ↔
      j + d < M ∧ ∀ k ≤ d, ∃ hk : j + k < M, w ⟨j + k, hk⟩ ≠ 0 := by
  induction fuel generalizing j d with
  | zero => exact ⟨by simp [runLenAux], fun ⟨hjd, _⟩ ↦ by omega⟩
  | succ fuel ih =>
    rw [runLenAux]; split_ifs with hj hw
    · cases d with
      | zero =>
        exact ⟨fun _ ↦ ⟨by omega, fun k hk ↦ ⟨by omega, by
          convert hw using 2; exact Fin.ext (by dsimp only; omega)⟩⟩, fun _ ↦ by omega⟩
      | succ d =>
        rw [show 1 + runLenAux M w fuel (j + 1) = runLenAux M w fuel (j + 1) + 1 by omega,
          Nat.succ_lt_succ_iff, ih (by omega)]
        refine ⟨fun ⟨h1, h2⟩ ↦ ⟨by omega, fun k hk ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨by omega, fun k hk ↦ ?_⟩⟩
        · cases k with
          | zero => exact ⟨hj, hw⟩
          | succ k => rcases h2 k (by omega) with ⟨hk1, hwk⟩
                      exact ⟨by omega, by convert hwk using 2; exact Fin.ext (by dsimp only; omega)⟩
        · rcases h2 (k + 1) (by omega) with ⟨hk1, hwk⟩
          exact ⟨by omega, by convert hwk using 2; exact Fin.ext (by dsimp only; omega)⟩
    · exact ⟨by simp, fun ⟨_, h⟩ ↦ by rcases h 0 (by omega) with ⟨_, h0⟩; exact absurd h0 hw⟩
    · exact ⟨by simp, fun ⟨hjd, _⟩ ↦ by omega⟩

private def runStarts {M : ℕ} (w : Fin M → ℕ) : Finset (Fin M) :=
  (Finset.univ.filter fun j ↦ w j ≠ 0).filter
    fun j ↦ j.val = 0 ∨ ¬ ∃ h : j.val - 1 < M, w ⟨j.val - 1, h⟩ ≠ 0

private lemma run_decomp_props {M : ℕ} (w : Fin M → ℕ) :
    let starts := runStarts w; let xStart := starts.orderEmbOfFin rfl
    let runLen : Fin starts.card → ℕ := fun p ↦ runLenAux M w M (xStart p).val
    (∀ p, 0 < runLen p) ∧ (∀ p₁ p₂, p₁ < p₂ → (xStart p₁).val + runLen p₁ < (xStart p₂).val) ∧
    (∑ p : Fin starts.card, runLen p = (Finset.univ.filter fun j : Fin M ↦ w j ≠ 0).card) := by
  intro starts xStart runLen
  have hrun_pos : ∀ p, 0 < runLen p := fun p ↦ (runLenAux_spec w (by omega)).mpr
    ⟨(xStart p).isLt, fun k hk ↦ ⟨by omega, by
      have hp : w (xStart p) ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp
        (Finset.orderEmbOfFin_mem starts rfl p)).1).2
      convert hp using 2; exact Fin.ext (by dsimp only; omega)⟩⟩
  have hrun_gap : ∀ p₁ p₂, p₁ < p₂ → (xStart p₁).val + runLen p₁ < (xStart p₂).val := by
    intro p₁ p₂ hlt; have hxlt := xStart.strictMono hlt; have hx2 := (xStart p₂).isLt
    by_contra hge; push Not at hge
    rcases (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem starts rfl p₂)).2 with h0 | hprev
    · change (xStart p₂).val = 0 at h0; omega
    · rcases ((runLenAux_spec w (by omega)).mp
        (show (xStart p₂).val - 1 - (xStart p₁).val < runLen p₁ by omega)).2 _ le_rfl with ⟨_, hwk⟩
      exact hprev ⟨by omega, by
        have : (⟨(xStart p₂).val - 1, by omega⟩ : Fin M) =
            ⟨(xStart p₁).val + ((xStart p₂).val - 1 - (xStart p₁).val), by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rwa [this]⟩
  have hsupp_iff : ∀ j : Fin M, w j ≠ 0 ↔
      ∃ (p : Fin starts.card) (d : Fin (runLen p)), j.val = (xStart p).val + d.val := by
    intro ⟨jv, hjv⟩; refine ⟨?_, fun ⟨p, d, hjd⟩ ↦ ?_⟩
    · induction jv with
      | zero =>
        intro hj0
        rcases (Finset.range_orderEmbOfFin starts rfl ▸ Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0⟩, Or.inl rfl⟩ :
          (⟨0, hjv⟩ : Fin M) ∈ Set.range xStart) with ⟨p, hp⟩
        exact ⟨p, ⟨0, hrun_pos p⟩, (congrArg Fin.val hp).symm.trans (Nat.add_zero _).symm⟩
      | succ j ih =>
        intro hj1; by_cases hprev : w ⟨j, by omega⟩ = 0
        · rcases (Finset.range_orderEmbOfFin starts rfl ▸ Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1⟩, Or.inr fun ⟨_, hw'⟩ ↦ hw' hprev⟩ :
              (⟨j + 1, hjv⟩ : Fin M) ∈ Set.range xStart) with ⟨p, hp⟩
          exact ⟨p, ⟨0, hrun_pos p⟩, (congrArg Fin.val hp).symm.trans (Nat.add_zero _).symm⟩
        · rcases ih (by omega) hprev with ⟨p, d, hjd⟩
          have hd_spec := (runLenAux_spec w (by omega)).mp d.isLt
          have hjd_eq : j = (xStart p).val + d.val := hjd
          have hj_lt : (xStart p).val + (d.val + 1) < M := by omega
          have hd1 : d.val + 1 < runLen p := (runLenAux_spec w (by omega)).mpr
            ⟨hj_lt, fun k hk ↦ (eq_or_lt_of_le hk).elim
              (fun h ↦ ⟨by omega, by
                convert hj1 using 2; exact Fin.ext (by dsimp only; omega)⟩)
              (fun h ↦ ((runLenAux_spec w (by omega)).mp
                (show k < runLen p by have := d.isLt; omega)).2 k le_rfl)⟩
          exact ⟨p, ⟨d.val + 1, hd1⟩, by dsimp only; omega⟩
    · rcases ((runLenAux_spec w (by omega)).mp d.isLt).2 d.val le_rfl with ⟨_, hwk⟩
      convert hwk using 2; exact Fin.ext hjd
  let embRun : (Σ p : Fin starts.card, Fin (runLen p)) ↪ Fin M :=
    ⟨fun x ↦ ⟨(xStart x.1).val + x.2.val, ((runLenAux_spec w (by omega)).mp x.2.isLt).1⟩,
      fun ⟨p₁, d₁⟩ ⟨p₂, d₂⟩ h ↦ by
        have hv : (xStart p₁).val + d₁.val = (xStart p₂).val + d₂.val := congrArg Fin.val h
        have hp : p₁ = p₂ := by_contra fun hne ↦ (lt_or_gt_of_ne hne).elim
          (fun h1 ↦ by have := hrun_gap _ _ h1; have := d₁.isLt; omega)
          (fun h2 ↦ by have := hrun_gap _ _ h2; have := d₂.isLt; omega)
        subst hp; exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))⟩
  have hsupp_map : (Finset.univ.filter fun j : Fin M ↦ w j ≠ 0) = Finset.univ.map embRun := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, hsupp_iff j]
    exact ⟨fun ⟨p, d, h⟩ ↦ ⟨⟨p, d⟩, Fin.ext h.symm⟩,
      fun ⟨⟨p, d⟩, h⟩ ↦ ⟨p, d, (congrArg Fin.val h).symm⟩⟩
  refine ⟨hrun_pos, hrun_gap, ?_⟩
  simpa [Fintype.card_sigma] using (congrArg Finset.card hsupp_map).symm

private def runPartition {M : ℕ} (w : Fin M → ℕ) :
    Nat.Partition (Finset.univ.filter fun j : Fin M ↦ w j ≠ 0).card where
  parts := Multiset.map (fun p : Fin (runStarts w).card ↦
    runLenAux M w M ((runStarts w).orderEmbOfFin rfl p).val) Finset.univ.val
  parts_pos := by
    intro _ hl; rcases Multiset.mem_map.mp hl with ⟨p, _, rfl⟩; exact (run_decomp_props w).1 p
  parts_sum := (run_decomp_props w).2.2

private lemma partition_cast_parts {a b : ℕ} (h : a = b) (P : Nat.Partition a) :
    (h ▸ P : Nat.Partition b).parts = P.parts := by subst h; rfl

private lemma placedEdgeMult_bij_val {N t : ℕ} (L : Nat.Partition t)
    {s : Fin L.parts.card → Fin (N - 1)}
    (hs : IsVertexDisjointPlacement (N := N) (sortedPartsFun L) s) (a : Fin t → ℕ)
    (p : Fin L.parts.card) (d : Fin (sortedPartsFun L p)) :
    placedEdgeMult L a s ⟨(s p).val + d.val, by
        have := (isVertexDisjointPlacement_iff.mp hs).1 p; have := d.isLt; omega⟩ =
      a ⟨prefixSumFin (sortedPartsFun L) p.val + d.val, prefixSumFin_sorted_lt L p d.isLt⟩ := by
  dsimp only [placedEdgeMult]
  rw [show Finset.univ.filter (fun p' : Fin L.parts.card ↦
      (s p').val ≤ (s p).val + d.val ∧
        (s p).val + d.val < (s p').val + sortedPartsFun L p') = {p} by
    ext p'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun ⟨h1, h2⟩ ↦ by_contra fun hne ↦ ?_,
      fun h ↦ by subst h; exact ⟨by omega, by have := d.isLt; omega⟩⟩
    rcases (isVertexDisjointPlacement_iff.mp hs).2 p' p hne with hlt1 | hlt2 <;>
      [omega; (have := d.isLt; omega)],
    Finset.sum_singleton]
  simp [prefixSumFin_sorted_lt L p d.isLt]

private lemma placedEdgeMult_props {N t r : ℕ} (L : Nat.Partition t)
    {a : Fin t → ℕ} (ha : a ∈ evenTupleFinset t r)
    {s : Fin L.parts.card → Fin (N - 1)}
    (hs : IsVertexDisjointPlacement (N := N) (sortedPartsFun L) s) :
    let w := placedEdgeMult L a s
    (∀ j : Fin (N - 2), w j ≠ 0 ↔ ∃ (p : Fin L.parts.card) (d : Fin (sortedPartsFun L p)),
      j.val = (s p).val + d.val) ∧
    (Finset.univ.filter fun j : Fin (N - 2) ↦ w j ≠ 0).card = t ∧ (∑ j : Fin (N - 2), w j = 2 * r) ∧
    (∏ j : Fin (N - 2), (w j).factorial = ∏ i : Fin t, (a i).factorial) ∧
    runStarts w = Finset.univ.image (fun p : Fin L.parts.card ↦
      (⟨(s p).val, by
        have := (isVertexDisjointPlacement_iff.mp hs).1 p; have := sortedPartsFun_pos L p
        omega⟩ : Fin (N - 2))) ∧
    (∀ p : Fin L.parts.card, runLenAux (N - 2) w (N - 2) (s p).val = sortedPartsFun L p) := by
  intro w; rcases isVertexDisjointPlacement_iff.mp hs with ⟨hs1, hs2⟩
  have ha' := ha; rw [evenTupleFinset_def] at ha'
  have hlp_pos (p : Fin L.parts.card) : 0 < sortedPartsFun L p := sortedPartsFun_pos L p
  have ha_pos (i : Fin t) : 0 < a i :=
    (Finset.mem_Icc.mp (Finset.mem_filter.mp
      (Fintype.mem_piFinset.mp (Finset.mem_filter.mp ha').1 i)).1).1
  have hsupp : ∀ j : Fin (N - 2), w j ≠ 0 ↔ ∃ (p : Fin L.parts.card) (d : Fin (sortedPartsFun L p)),
      j.val = (s p).val + d.val := fun j ↦
    ⟨fun hj ↦ by_contra fun hno ↦ hj <| Finset.sum_eq_zero fun p hp ↦ by
      push Not at hno; rcases Finset.mem_filter.mp hp with ⟨_, h1, h2⟩
      exact absurd (by dsimp only; omega) (hno p ⟨j.val - (s p).val, by omega⟩),
     fun ⟨p, d, hjd⟩ ↦ by
      rw [show j = ⟨(s p).val + d.val, by have := hs1 p; have := d.isLt; omega⟩ from Fin.ext hjd]
      dsimp only [w]; rw [placedEdgeMult_bij_val L hs a p d]; exact (ha_pos _).ne'⟩
  have hmap : (Finset.univ.filter fun j : Fin (N - 2) ↦ w j ≠ 0) =
      Finset.univ.map (placedEdgeEmb L hs) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, hsupp j]
    exact ⟨fun ⟨p, d, h⟩ ↦ ⟨⟨p, d⟩, Fin.ext h.symm⟩,
      fun ⟨⟨p, d⟩, h⟩ ↦ ⟨p, d, (congrArg Fin.val h).symm⟩⟩
  refine ⟨hsupp, by simpa [Fintype.card_sigma, sortedPartsFun_sum] using congrArg Finset.card hmap,
    by rw [← Finset.sum_filter_ne_zero, hmap, Finset.sum_map, ← (Finset.mem_filter.mp ha').2]
       exact Fintype.sum_bijective _ (block_slice_bijective L) _ _ fun ⟨p, d⟩ ↦
         placedEdgeMult_bij_val L hs a p d,
    by rw [prod_factorial_eq_filter_ne_zero w, hmap, Finset.map_val, Multiset.map_map]
       change (∏ q : Σ p : Fin L.parts.card, Fin (sortedPartsFun L p),
         (w (placedEdgeEmb L hs q)).factorial) = _
       exact Fintype.prod_bijective _ (block_slice_bijective L) _ _ fun ⟨p, d⟩ ↦
         congrArg Nat.factorial (placedEdgeMult_bij_val L hs a p d),
    ?_, fun p ↦ le_antisymm ?_ ?_⟩
  · ext j; simp only [runStarts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      hsupp]
    refine ⟨fun ⟨⟨p, d, hjd⟩, hst⟩ ↦ ?_, fun ⟨p, hpj⟩ ↦ ?_⟩
    · by_cases hd0 : d.val = 0
      · exact ⟨p, Fin.ext (by dsimp only; omega)⟩
      · rcases hst with hj0 | hno; · omega
        exact absurd ⟨by have := j.isLt; omega, p, ⟨d.val - 1, by omega⟩, by dsimp only; omega⟩ hno
    · have hjv : j.val = (s p).val := (congrArg Fin.val hpj).symm
      refine ⟨⟨p, ⟨0, hlp_pos p⟩, by omega⟩, (eq_or_ne j.val 0).imp_right fun hj0 ↦ ?_⟩
      rintro ⟨_, p', d', hp'⟩
      have hne : p' ≠ p := fun h ↦ by subst h; omega
      rcases hs2 p' p hne with h1 | h2 <;> [omega; (have := d'.isLt; omega)]
  · by_contra hgt; push Not at hgt
    rcases ((runLenAux_spec w (by omega)).mp hgt).2 (sortedPartsFun L p) le_rfl with ⟨hk, hwk⟩
    rcases (hsupp ⟨(s p).val + sortedPartsFun L p, hk⟩).mp hwk with ⟨p', d', hp'⟩
    have hne : p' ≠ p := fun h ↦ by subst h; dsimp only at hp'; omega
    rcases hs2 p' p hne with h1 | h2 <;>
      [(dsimp only at hp'; omega); (have := d'.isLt; dsimp only at hp'; omega)]
  · by_contra hlt; push Not at hlt; have hp_pos := hlp_pos p; have hsp := hs1 p
    exact ((runLenAux_spec w (fuel := N - 2) (j := (s p).val)
      (d := sortedPartsFun L p - 1) (by omega)).not.mp (by omega))
      ⟨by omega, fun k hk ↦
        ⟨by omega, (hsupp ⟨(s p).val + k, by omega⟩).mpr ⟨p, ⟨k, by omega⟩, rfl⟩⟩⟩

private lemma sum_piAntidiag_even_eq_ftable_placement_sum {N r : ℕ} (hr : 1 ≤ r)
    (Ψ : (Fin (N - 1) → ℕ) → ℝ) :
    ∑ w ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin (N - 2))) (2 * r)).filter
        (fun w ↦ ∀ j, Even (w j)),
        (Nat.multinomial Finset.univ w : ℝ) * Ψ (edgeVertexFromMult w) =
      ∑ t ∈ Finset.Icc 1 r, ∑ L : Nat.Partition t, ∑ a ∈ evenTupleFinset t r,
        ftableFactor (2 * r) L a *
          ∑ s ∈ Finset.univ.filter (IsVertexDisjointPlacement (N := N) (sortedPartsFun L)),
            Ψ (edgeVertexFromMult (placedEdgeMult L a s)) := by
  set W := (Finset.piAntidiag (Finset.univ : Finset (Fin (N - 2))) (2 * r)).filter
    fun w ↦ ∀ j, Even (w j)
  have hw_supp_Icc : ∀ w ∈ W,
      (Finset.univ.filter fun j : Fin (N - 2) ↦ w j ≠ 0).card ∈ Finset.Icc 1 r := fun w hw ↦ by
    rcases Finset.mem_filter.mp hw with ⟨hw_pi, hw_ev⟩
    have hw_sum := (Finset.mem_piAntidiag.mp hw_pi).1
    set suppW := Finset.univ.filter fun j : Fin (N - 2) ↦ w j ≠ 0
    have hss : ∑ j ∈ suppW, w j = 2 * r := by rwa [Finset.sum_filter_ne_zero]
    have ht_pos : 1 ≤ suppW.card := Finset.card_pos.mpr <| by_contra fun hemp ↦ by
      rw [Finset.not_nonempty_iff_eq_empty] at hemp; rw [hemp, Finset.sum_empty] at hss; omega
    have h2 : suppW.card * 2 ≤ ∑ j ∈ suppW, w j := by
      rw [← show ∑ _j ∈ suppW, (2 : ℕ) = suppW.card * 2 by simp]
      exact Finset.sum_le_sum fun j hj ↦ by
        have := (Finset.mem_filter.mp hj).2; rcases hw_ev j with ⟨m, hm⟩; omega
    exact Finset.mem_Icc.mpr ⟨ht_pos, by omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to (s := W) (t := Finset.Icc 1 r)
    (g := fun w ↦ (Finset.univ.filter fun j : Fin (N - 2) ↦ w j ≠ 0).card) hw_supp_Icc]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  set Wt := W.filter fun w ↦ (Finset.univ.filter fun j : Fin (N - 2) ↦ w j ≠ 0).card = t
  let wPart : (Fin (N - 2) → ℕ) → Nat.Partition t := fun w ↦
    if h : (Finset.univ.filter fun j : Fin (N - 2) ↦ w j ≠ 0).card = t then h ▸ runPartition w
    else Nat.Partition.indiscrete t
  rw [← Finset.sum_fiberwise_of_maps_to (s := Wt) (t := Finset.univ) (g := wPart)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun L _ ↦ ?_
  set WL := Wt.filter fun w ↦ wPart w = L
  set PairL := (evenTupleFinset t r) ×ˢ
    (Finset.univ.filter (IsVertexDisjointPlacement (N := N) (sortedPartsFun L)))
  rw [show (∑ a ∈ evenTupleFinset t r, ftableFactor (2 * r) L a *
      ∑ s ∈ Finset.univ.filter (IsVertexDisjointPlacement (N := N) (sortedPartsFun L)),
        Ψ (edgeVertexFromMult (placedEdgeMult L a s))) =
    ∑ p ∈ PairL, ftableFactor (2 * r) L p.1 * Ψ (edgeVertexFromMult (placedEdgeMult L p.1 p.2)) by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_product]]
  have hlp_pos (p : Fin L.parts.card) : 0 < sortedPartsFun L p := sortedPartsFun_pos L p
  have hstarts_equiv : ∀ {w : Fin (N - 2) → ℕ} {s : Fin L.parts.card → Fin (N - 1)}
      (hs : IsVertexDisjointPlacement (N := N) (sortedPartsFun L) s),
      runStarts w = Finset.univ.image (fun p : Fin L.parts.card ↦
        (⟨(s p).val, by have := (isVertexDisjointPlacement_iff.mp hs).1 p; have := hlp_pos p
                        omega⟩ : Fin (N - 2))) →
      ∃ ρ : Fin L.parts.card ≃ Fin (runStarts w).card,
        ∀ p, ((runStarts w).orderEmbOfFin rfl (ρ p)).val = (s p).val := fun {w s} hs hst ↦ by
    rcases isVertexDisjointPlacement_iff.mp hs with ⟨hs1, hs2⟩
    let fS : Fin L.parts.card ↪ Fin (N - 2) :=
      ⟨fun p ↦ ⟨(s p).val, by have := hs1 p; have := hlp_pos p; omega⟩, fun p₁ p₂ h ↦
        by_contra fun hne ↦ by
          have : (s p₁).val = (s p₂).val := by simpa using congrArg Fin.val h
          rcases hs2 p₁ p₂ hne with _ | _ <;> omega⟩
    have hcard_st : (runStarts w).card = L.parts.card := by
      rw [show runStarts w = Finset.univ.image fS from hst,
        Finset.card_image_of_injective _ fS.injective]; simp
    let τ := Tuple.sort s
    have hsm : StrictMono (fun q : Fin (runStarts w).card ↦ fS (τ (finCongr hcard_st q))) :=
      fun q₁ q₂ hlt ↦ by
        have hlt' : finCongr hcard_st q₁ < finCongr hcard_st q₂ := hlt
        have hle := Tuple.monotone_sort s hlt'.le
        rcases hs2 (τ _) (τ _) (τ.injective.ne hlt'.ne) with h1 | h2
        · exact show (s _).val < (s _).val by omega
        · have : (s (τ (finCongr hcard_st q₁))).val ≤ (s (τ (finCongr hcard_st q₂))).val := hle
          omega
    have huniq := Finset.orderEmbOfFin_unique (s := runStarts w) rfl (fun q ↦
      Eq.mpr (congrArg (fun S ↦ fS (τ (finCongr hcard_st q)) ∈ S) hst)
        (Finset.mem_image_of_mem fS (Finset.mem_univ _))) hsm
    refine ⟨τ.symm.trans (finCongr hcard_st.symm), fun p ↦ ?_⟩
    have hq := congrFun huniq (finCongr hcard_st.symm (τ.symm p))
    exact (congrArg Fin.val hq).symm.trans (by simp [fS]; rfl)
  have hpair_map : ∀ p ∈ PairL, placedEdgeMult L p.1 p.2 ∈ WL := by
    rintro ⟨a, s⟩ hp; rcases Finset.mem_product.mp hp with ⟨ha, hs_mem⟩
    have ha_ev := ha; rw [evenTupleFinset_def] at ha_ev
    have hs : IsVertexDisjointPlacement (N := N) (sortedPartsFun L) s :=
      (Finset.mem_filter.mp hs_mem).2
    rcases placedEdgeMult_props L ha hs with ⟨hsupp, hcard, hsum, _, hstarts, hrl⟩
    set w := placedEdgeMult L a s
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_piAntidiag.mpr ⟨hsum, fun _ _ ↦ Finset.mem_univ _⟩, fun j ↦ by
        by_cases hj : w j = 0; · rw [hj]; exact Even.zero
        rcases (hsupp j).mp hj with ⟨p, d, hjd⟩
        have hjeq : j = ⟨(s p).val + d.val, by
            have := (isVertexDisjointPlacement_iff.mp hs).1 p; have := d.isLt; omega⟩ :=
          Fin.ext hjd
        dsimp only [w]; rw [hjeq, placedEdgeMult_bij_val L hs a p d]
        exact (Finset.mem_filter.mp (Fintype.mem_piFinset.mp
          (Finset.mem_filter.mp ha_ev).1 _)).2⟩,
      hcard⟩, ?_⟩
    rcases hstarts_equiv hs hstarts with ⟨τe, hτe⟩; apply Nat.Partition.ext
    rw [show (wPart w).parts = (runPartition w).parts by
      dsimp only [wPart]; simp only [hcard, ↓reduceDIte]; exact partition_cast_parts _ _]
    have hrun : (runPartition w).parts = Multiset.map (fun q : Fin (runStarts w).card ↦
        runLenAux (N - 2) w (N - 2) ((runStarts w).orderEmbOfFin rfl q).val) Finset.univ.val := rfl
    rw [hrun, ← (multiset_map_sortedPart L).1, ← multiset_map_univ_equiv τe, Multiset.map_map]
    congr 1; ext p; dsimp only [Function.comp_apply]; rw [hτe p, hrl p]
  rw [← Finset.sum_fiberwise_of_maps_to (s := PairL) (t := WL)
    (g := fun p ↦ placedEdgeMult L p.1 p.2) hpair_map]
  refine Finset.sum_congr rfl fun w hwWL ↦ ?_
  rcases Finset.mem_filter.mp hwWL with ⟨hwWt, hwL⟩
  rcases Finset.mem_filter.mp hwWt with ⟨hwW, hcard_w⟩
  rcases Finset.mem_filter.mp hwW with ⟨hw_pi, hw_ev⟩
  have hw_sum := (Finset.mem_piAntidiag.mp hw_pi).1
  let xStart : Fin (runStarts w).card ↪o Fin (N - 2) := (runStarts w).orderEmbOfFin rfl
  let runLen : Fin (runStarts w).card → ℕ := fun q ↦ runLenAux (N - 2) w (N - 2) (xStart q).val
  have hparts_eq : Multiset.map runLen Finset.univ.val = L.parts := by
    rw [← hwL, show (wPart w).parts = (runPartition w).parts by
      dsimp only [wPart]; simp only [hcard_w, ↓reduceDIte]; exact partition_cast_parts _ _]; rfl
  have hcard_eq : L.parts.card = (runStarts w).card := by rw [← hparts_eq, Multiset.card_map]; simp
  let eCard : Fin L.parts.card ≃ Fin (runStarts w).card := finCongr hcard_eq
  rcases exists_perm_of_multiset_map_eq L (by
    rw [← Multiset.map_map, multiset_map_univ_equiv eCard]; exact hparts_eq) with ⟨τ₀, hτ₀⟩
  let ρ₀ : Fin L.parts.card ≃ Fin (runStarts w).card := τ₀.symm.trans eCard
  have hρ₀_len (p : Fin L.parts.card) : sortedPartsFun L p = runLen (ρ₀ p) := by
    simpa [ρ₀] using congrFun hτ₀ (τ₀.symm p)
  let slice₀ := Equiv.ofBijective _ (block_slice_bijective L)
  let wNat : ℕ → ℕ := fun k ↦ if hk : k < N - 2 then w ⟨k, hk⟩ else 0
  let sOf : (Fin L.parts.card ≃ Fin (runStarts w).card) → Fin L.parts.card → Fin (N - 1) :=
    fun ρ p ↦ ⟨(xStart (ρ p)).val, by have := (xStart (ρ p)).isLt; omega⟩
  let aOf : (Fin L.parts.card ≃ Fin (runStarts w).card) → Fin t → ℕ :=
    fun ρ i ↦ wNat ((sOf ρ (slice₀.symm i).1).val + (slice₀.symm i).2.val)
  have hρ_ok : ∀ ρ : Fin L.parts.card ≃ Fin (runStarts w).card,
      (∀ p, sortedPartsFun L p = runLen (ρ p)) →
      (aOf ρ, sOf ρ) ∈ PairL ∧ placedEdgeMult L (aOf ρ) (sOf ρ) = w := fun ρ hρ_len ↦ by
    have hsρ : IsVertexDisjointPlacement (N := N) (sortedPartsFun L) (sOf ρ) :=
      isVertexDisjointPlacement_iff.mpr
        ⟨fun p ↦ by
          have hpos : 0 < runLen (ρ p) := hρ_len p ▸ hlp_pos p
          have hltM := ((runLenAux_spec w (by omega)).mp (show runLen (ρ p) - 1 < runLen (ρ p) by
            omega)).1
          change (xStart (ρ p)).val + sortedPartsFun L p < N - 1; rw [hρ_len p]; omega,
         fun p₁ p₂ hne ↦ (lt_or_gt_of_ne (ρ.injective.ne hne)).imp
          (fun h ↦ by change (xStart (ρ p₁)).val + _ < _; rw [hρ_len p₁]
                      exact (run_decomp_props w).2.1 _ _ h)
          (fun h ↦ by change (xStart (ρ p₂)).val + _ < _; rw [hρ_len p₂]
                      exact (run_decomp_props w).2.1 _ _ h)⟩
    have hsρ1 := (isVertexDisjointPlacement_iff.mp hsρ).1
    have haρ_app (p : Fin L.parts.card) (d : Fin (sortedPartsFun L p)) :
        aOf ρ ⟨prefixSumFin (sortedPartsFun L) p.val + d.val, prefixSumFin_sorted_lt L p d.isLt⟩ =
          w ⟨(sOf ρ p).val + d.val, by have := hsρ1 p; have := d.isLt; omega⟩ := by
      change aOf ρ (slice₀ ⟨p, d⟩) = _; dsimp only [aOf, wNat]; rw [Equiv.symm_apply_apply]
      simp [show (sOf ρ p).val + d.val < N - 2 by have := hsρ1 p; have := d.isLt; omega]
    have hw_nz (p : Fin L.parts.card) (d : Fin (sortedPartsFun L p)) :
        w ⟨(sOf ρ p).val + d.val, by have := hsρ1 p; have := d.isLt; omega⟩ ≠ 0 := by
      have hd_lt : d.val < runLen (ρ p) := hρ_len p ▸ d.isLt
      rcases ((runLenAux_spec w (by omega)).mp hd_lt).2 d.val le_rfl with ⟨_, hwk⟩
      convert hwk using 2
    have hsupp_eq : Finset.univ.map (placedEdgeEmb L hsρ) =
        Finset.univ.filter (fun j : Fin (N - 2) ↦ w j ≠ 0) :=
      Finset.eq_of_subset_of_card_le
        (fun j hj ↦ by rcases Finset.mem_map.mp hj with ⟨⟨p, d⟩, _, rfl⟩
                       exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_nz p d⟩)
        (by simp [hcard_w, Fintype.card_sigma, sortedPartsFun_sum])
    refine ⟨Finset.mem_product.mpr ⟨evenTupleFinset_def t r ▸
      Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_, ?_⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsρ⟩⟩, funext fun j ↦ ?_⟩
    · obtain ⟨⟨p, d⟩, rfl⟩ := slice₀.surjective i
      change aOf ρ ⟨prefixSumFin (sortedPartsFun L) p.val + d.val, _⟩ ∈ _
      rw [haρ_app p d, Finset.mem_filter, Finset.mem_Icc]
      have hnz := hw_nz p d
      have hle := Finset.single_le_sum (f := w) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ (⟨(sOf ρ p).val + d.val, by have := hsρ1 p; have := d.isLt; omega⟩ :
          Fin (N - 2)))
      rw [hw_sum] at hle; exact ⟨⟨by omega, hle⟩, hw_ev _⟩
    · rw [← Fintype.sum_bijective _ (block_slice_bijective L)
        (fun q : Σ p : Fin L.parts.card, Fin (sortedPartsFun L p) ↦ w (placedEdgeEmb L hsρ q))
        (aOf ρ) (fun ⟨p, d⟩ ↦ (haρ_app p d).symm),
        ← Finset.sum_map Finset.univ (placedEdgeEmb L hsρ) w, hsupp_eq, Finset.sum_filter_ne_zero]
      exact hw_sum
    · by_cases hj : w j = 0
      · rw [hj]; refine Finset.sum_eq_zero fun p hp ↦ ?_
        rcases Finset.mem_filter.mp hp with ⟨_, h1, h2⟩
        have hnz := hw_nz p ⟨j.val - (sOf ρ p).val, by omega⟩
        rw [show (⟨(sOf ρ p).val + (j.val - (sOf ρ p).val), by have := hsρ1 p; omega⟩ :
          Fin (N - 2)) = j from Fin.ext (by dsimp only; omega)] at hnz
        exact absurd hj hnz
      · rcases Finset.mem_map.mp
          (hsupp_eq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩) with ⟨⟨p, d⟩, _, rfl⟩
        exact (placedEdgeMult_bij_val L hsρ (aOf ρ) p d).trans (haρ_app p d)
  rw [Finset.sum_congr rfl fun p hp ↦ show
      ftableFactor (2 * r) L p.1 * Ψ (edgeVertexFromMult (placedEdgeMult L p.1 p.2)) =
      (((2 * r).factorial : ℝ) /
        (((∏ j : Fin (N - 2), (w j).factorial : ℕ) : ℝ) * (ftableSymmetryFactor L : ℝ))) *
        Ψ (edgeVertexFromMult w) by
      rcases Finset.mem_filter.mp hp with ⟨hpP, heq⟩
      rcases Finset.mem_product.mp hpP with ⟨ha, hsm⟩
      rw [heq, ftableFactor_def,
        ← (placedEdgeMult_props L ha (Finset.mem_filter.mp hsm).2).2.2.2.1, heq],
    Finset.sum_const, nsmul_eq_mul]
  have hfib_card : (PairL.filter (fun p ↦ placedEdgeMult L p.1 p.2 = w)).card =
      ftableSymmetryFactor L := by
    rw [ftableSymmetryFactor_def, ← card_perm_stabilizer_sort L]; symm
    refine Finset.card_bij
      (fun (σ : Equiv.Perm (Fin L.parts.card)) _ ↦ (aOf (σ.trans ρ₀), sOf (σ.trans ρ₀)))
      (fun σ hσ ↦ Finset.mem_filter.mpr <| hρ_ok (σ.trans ρ₀) fun p ↦ by
        have hs := congrFun (Finset.mem_filter.mp hσ).2 p
        dsimp only [Function.comp_apply, Equiv.trans_apply] at hs ⊢; rw [← hs, hρ₀_len])
      (fun σ₁ _ σ₂ _ heq ↦ Equiv.ext fun p ↦ by
        have hv : (sOf (σ₁.trans ρ₀) p).val = (sOf (σ₂.trans ρ₀) p).val :=
          congrArg Fin.val (congrFun (Prod.mk.inj heq).2 p)
        exact ρ₀.injective (xStart.injective (Fin.ext hv)))
      (fun ⟨a, s⟩ hp ↦ ?_)
    rcases Finset.mem_filter.mp hp with ⟨hpP, heq⟩; rcases Finset.mem_product.mp hpP with ⟨ha, hsm⟩
    have ha' : a ∈ evenTupleFinset t r := ha
    have hs : IsVertexDisjointPlacement (N := N) (sortedPartsFun L) s :=
      (Finset.mem_filter.mp hsm).2
    have heq' : placedEdgeMult L a s = w := heq
    rcases placedEdgeMult_props L ha' hs with ⟨_, _, _, _, hstarts, hrl⟩
    rcases hstarts_equiv hs (heq' ▸ hstarts) with ⟨ρ, hρ⟩
    let σ : Equiv.Perm (Fin L.parts.card) := ρ.trans ρ₀.symm
    have hσρ : σ.trans ρ₀ = ρ := by ext p; simp [σ]
    have hs_fn : sOf (σ.trans ρ₀) = s := funext fun p ↦ Fin.ext (by rw [hσρ]; exact hρ p)
    refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun p ↦ ?_⟩,
      Prod.ext (funext fun i ↦ by
        obtain ⟨⟨p, d⟩, rfl⟩ := slice₀.surjective i
        change aOf (σ.trans ρ₀) (slice₀ ⟨p, d⟩) = _
        dsimp only [aOf, wNat]; rw [Equiv.symm_apply_apply, hs_fn]
        have hlt : (s p).val + d.val < N - 2 := by
          have := (isVertexDisjointPlacement_iff.mp hs).1 p; have := d.isLt; omega
        simp only [hlt, ↓reduceDIte, ← heq']; exact placedEdgeMult_bij_val L hs a p d) hs_fn⟩
    have h2 := hrl p; rw [heq', ← congrArg Fin.val (congrFun hs_fn p)] at h2
    dsimp only [sOf, Function.comp_apply] at h2 ⊢; rw [hσρ] at h2
    rw [hρ₀_len (σ p), show ρ₀ (σ p) = ρ p by simp [σ]]; exact h2
  rw [hfib_card]
  have hsym_ne : (ftableSymmetryFactor L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
    (by rw [ftableSymmetryFactor_def]; exact (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _).ne')
  have hp_ne : ((∏ j : Fin (N - 2), (w j).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _).ne'
  have hspec : ((∏ j : Fin (N - 2), (w j).factorial : ℕ) : ℝ) *
      (Nat.multinomial Finset.univ w : ℝ) = ((2 * r).factorial : ℝ) := by
    have hs := Nat.multinomial_spec (Finset.univ : Finset (Fin (N - 2))) w
    rw [hw_sum] at hs; exact_mod_cast hs
  rw [← hspec]; field_simp

private lemma evenTuple_props {t r : ℕ} (L : Nat.Partition t) {a : Fin t → ℕ}
    (ha : a ∈ evenTupleFinset t r) :
    (ftableVertexDegrees L (List.ofFn a)).length = t + L.parts.card ∧
      (∀ b ∈ ftableVertexDegrees L (List.ofFn a), 0 < b ∧ Even b) := by
  rw [evenTupleFinset_def] at ha
  have h := ftableVertexDegrees_props L (r := r) (as := List.ofFn a) (by simp)
    (by rw [List.sum_ofFn]; exact (Finset.mem_filter.mp ha).2)
    (fun _ hx ↦ by rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩
                   exact (Finset.mem_Icc.mp (Finset.mem_filter.mp
                     (Fintype.mem_piFinset.mp (Finset.mem_filter.mp ha).1 i)).1).1)
    (fun _ hx ↦ by rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩
                   exact (Finset.mem_filter.mp
                     (Fintype.mem_piFinset.mp (Finset.mem_filter.mp ha).1 i)).2)
  exact ⟨h.1, h.2.2⟩

private lemma prefixSumFin_add_one {u : ℕ} (f : Fin u → ℕ) :
    ∀ p ≤ u, prefixSumFin (fun i ↦ f i + 1) p = prefixSumFin f p + p
  | 0, _ => by simp
  | p + 1, hp => by
    simp only [prefixSumFin_succ, show p < u by omega, ↓reduceDIte,
      prefixSumFin_add_one f p (by omega)]
    omega

private lemma prefixSumFin_sorted_eq_take_sum {t : ℕ} (L : Nat.Partition t) :
    ∀ p ≤ L.parts.card, prefixSumFin (sortedPartsFun L) p = ((L.parts.sort (· ≥ ·)).take p).sum
  | 0, _ => by simp
  | p + 1, hp => by
    have hlt : p < (L.parts.sort (· ≥ ·)).length := by rw [Multiset.length_sort]; omega
    rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some, List.sum_append,
      List.sum_singleton, ← prefixSumFin_sorted_eq_take_sum L p (by omega)]
    simp [sortedPartsFun_def, show p < L.parts.card by omega]

private lemma blockVertexDegrees_getElem? (xs : List ℕ) (k : ℕ) (hk : k < xs.length + 1)
    (hxs : xs ≠ []) :
    (blockVertexDegrees xs)[k]? =
      some ((if k < xs.length then xs[k]?.getD 0 else 0) +
        (if 0 < k then xs[k - 1]?.getD 0 else 0)) := by
  cases xs with | nil => contradiction | cons a as =>
    have hzip : ∀ (x : ℕ) (ys : List ℕ) (m : ℕ), m < ys.length + 1 →
        (List.zipWith (· + ·) (x :: ys) ys ++ [(x :: ys).getLast (by simp)])[m]? =
          some ((if m < ys.length then ys[m]?.getD 0 else 0) + (x :: ys)[m]?.getD 0) := by
      intro x ys; induction ys generalizing x with
      | nil => intro m hm; cases m with | zero => simp | succ _ => simp at hm
      | cons y ys ih =>
        intro m hm; cases m with
        | zero => simp [add_comm]
        | succ m =>
          simp only [List.zipWith_cons_cons, List.getLast_cons_cons, List.cons_append,
            List.getElem?_cons_succ, List.length_cons, Nat.succ_lt_succ_iff] at hm ⊢
          exact ih y m hm
    cases k with
    | zero => simp
    | succ m =>
      simp only [blockVertexDegrees_cons, List.getElem?_cons_succ, List.length_cons,
        Nat.succ_lt_succ_iff, Nat.zero_lt_succ, ↓reduceIte, Nat.add_sub_cancel] at hk ⊢
      exact hzip a as m hk

private lemma ftableVertexDegreesAux_getElem? {ls bs : List ℕ} (hpos : ∀ l ∈ ls, 0 < l)
    (hbs : bs.length = ls.sum) :
    ∀ (p : ℕ) (hp : p < ls.length) (k : ℕ), k < ls[p] + 1 →
      (ftableVertexDegreesAux ls bs)[(ls.take p).sum + p + k]? =
        some ((if k < ls[p] then bs[(ls.take p).sum + k]?.getD 0 else 0) +
          (if 0 < k then bs[(ls.take p).sum + (k - 1)]?.getD 0 else 0)) := by
  induction ls generalizing bs with
  | nil => intro p hp; simp at hp
  | cons l ls ih =>
    intro p hp k hk
    have hl0 : 0 < l := hpos l List.mem_cons_self
    have hle : l ≤ bs.length := by simp only [List.sum_cons] at hbs; omega
    have htake_ne : bs.take l ≠ [] := fun hn ↦ by
      have := congrArg List.length hn; rw [List.length_take_of_le hle] at this; simp at this; omega
    have hbl : (blockVertexDegrees (bs.take l)).length = l + 1 := by
      cases ht : bs.take l with
      | nil => exact absurd ht htake_ne
      | cons a as =>
        have hlen := congrArg List.length ht; rw [List.length_take_of_le hle] at hlen
        simp [List.length_zipWith]; simp at hlen; omega
    cases p with
    | zero =>
      simp only [ftableVertexDegreesAux_cons, List.take_zero, List.sum_nil, zero_add,
        List.getElem_cons_zero] at hk ⊢
      rw [List.getElem?_append_left (by rw [hbl]; exact hk),
        blockVertexDegrees_getElem? (bs.take l) k (by rw [List.length_take_of_le hle]; exact hk)
          htake_ne, List.length_take_of_le hle]
      congr 1; congr 1
      · by_cases hlt : k < l <;> simp [hlt]
      · by_cases h0 : 0 < k <;> simp [h0, show k - 1 < l by omega]
    | succ q =>
      simp only [ftableVertexDegreesAux_cons, List.take_succ_cons, List.sum_cons,
        List.getElem_cons_succ, List.length_cons] at hp hk ⊢
      have hge : (blockVertexDegrees (bs.take l)).length ≤ l + (ls.take q).sum + (q + 1) + k := by
        rw [hbl]; omega
      rw [List.getElem?_append_right hge,
        show l + (ls.take q).sum + (q + 1) + k - (blockVertexDegrees (bs.take l)).length =
          (ls.take q).sum + q + k by rw [hbl]; omega,
        ih (fun x hx ↦ hpos x (List.mem_cons_of_mem l hx))
          (by rw [List.length_drop]; simp only [List.sum_cons] at hbs; omega) q (by omega) k hk]
      simp only [List.getElem?_drop, add_assoc]

private noncomputable def placedVertexSlice {t : ℕ} (L : Nat.Partition t) :
    Fin (t + L.parts.card) ≃ Σ p : Fin L.parts.card, Fin (sortedPartsFun L p + 1) :=
  (finCongr (show t + L.parts.card = ∑ p : Fin L.parts.card, (sortedPartsFun L p + 1) by
    simp [Finset.sum_add_distrib, sortedPartsFun_sum])).trans
    (Equiv.ofBijective _ (block_slice_bijective_gen fun p : Fin L.parts.card ↦
      sortedPartsFun L p + 1)).symm

private noncomputable def placedVertexEmb {N t : ℕ} (L : Nat.Partition t)
    {s : Fin L.parts.card → Fin (N - 1)}
    (hs : IsVertexDisjointPlacement (N := N) (sortedPartsFun L) s) :
    Fin (t + L.parts.card) ↪ Fin (N - 1) :=
  (placedVertexSlice L).toEmbedding.trans
    ⟨fun x ↦ ⟨(s x.1).val + x.2.val, by
      have := (isVertexDisjointPlacement_iff.mp hs).1 x.1; have := x.2.isLt; omega⟩,
      fun ⟨p₁, k₁⟩ ⟨p₂, k₂⟩ h ↦ by
        have hv : (s p₁).val + k₁.val = (s p₂).val + k₂.val := congrArg Fin.val h
        have hp : p₁ = p₂ := by_contra fun hne ↦ by
          rcases (isVertexDisjointPlacement_iff.mp hs).2 p₁ p₂ hne with h1 | h2 <;>
            [(have := k₁.isLt; omega); (have := k₂.isLt; omega)]
        subst hp; exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))⟩

private lemma placedVertex_active_spec {N t r : ℕ} (L : Nat.Partition t)
    {a : Fin t → ℕ} (ha : a ∈ evenTupleFinset t r)
    {s : Fin L.parts.card → Fin (N - 1)}
    (hs : IsVertexDisjointPlacement (N := N) (sortedPartsFun L) s) :
    let d := edgeVertexFromMult (placedEdgeMult L a s)
    let P := ftableVertexDegrees L (List.ofFn a)
    (Finset.univ.filter fun v : Fin (N - 1) ↦ d v ≠ 0) = Finset.univ.map (placedVertexEmb L hs) ∧
    (∀ j : Fin (t + L.parts.card), d (placedVertexEmb L hs j) = P.getD j.val 0) := by
  intro d P; have hsupp := (placedEdgeMult_props L ha hs).1
  rcases isVertexDisjointPlacement_iff.mp hs with ⟨hs1, hs2⟩
  have hval_j (j : Fin (t + L.parts.card)) : d (placedVertexEmb L hs j) = P.getD j.val 0 := by
    obtain ⟨⟨p, k⟩, rfl⟩ := (placedVertexSlice L).symm.surjective j
    have hemb : placedVertexEmb L hs ((placedVertexSlice L).symm ⟨p, k⟩) =
        ⟨(s p).val + k.val, by have := hs1 p; have := k.isLt; omega⟩ := Fin.ext <| by
      change (s ((placedVertexSlice L) ((placedVertexSlice L).symm ⟨p, k⟩)).1).val +
        ((placedVertexSlice L) ((placedVertexSlice L).symm ⟨p, k⟩)).2.val = _
      rw [Equiv.apply_symm_apply]
    have hP_get : P.getD ((placedVertexSlice L).symm ⟨p, k⟩).val 0 =
        (if hlt : k.val < sortedPartsFun L p then
          a ⟨prefixSumFin (sortedPartsFun L) p.val + k.val, prefixSumFin_sorted_lt L p hlt⟩
        else 0) +
        (if h0 : 0 < k.val then
          a ⟨prefixSumFin (sortedPartsFun L) p.val + (k.val - 1),
            prefixSumFin_sorted_lt L p (by have := k.isLt; omega)⟩ else 0) := by
      have hp_lt : p.val < (L.parts.sort (· ≥ ·)).length := by
        rw [Multiset.length_sort]; exact p.isLt
      have hidx : ((placedVertexSlice L).symm ⟨p, k⟩).val =
          ((L.parts.sort (· ≥ ·)).take p.val).sum + p.val + k.val := by
        change prefixSumFin (fun i : Fin L.parts.card ↦ sortedPartsFun L i + 1) p.val + k.val = _
        rw [prefixSumFin_add_one _ p.val p.isLt.le,
          prefixSumFin_sorted_eq_take_sum L p.val p.isLt.le]
      have hopt := ftableVertexDegreesAux_getElem? (ls := L.parts.sort (· ≥ ·)) (bs := List.ofFn a)
        (fun l hl ↦ L.parts_pos ((Multiset.mem_sort _).mp hl))
        (by rw [List.length_ofFn, ← Multiset.sum_coe, Multiset.sort_eq, L.parts_sum]) p.val hp_lt
        k.val (by rw [← sortedPartsFun_def L p]; exact k.isLt)
      have hlt_P : ((placedVertexSlice L).symm ⟨p, k⟩).val < P.length := by
        rw [(evenTuple_props L ha).1]; exact ((placedVertexSlice L).symm ⟨p, k⟩).isLt
      rw [List.getD_eq_getElem _ _ hlt_P]
      have hsome : some (P[((placedVertexSlice L).symm ⟨p, k⟩).val]'hlt_P) =
          some ((if k.val < (L.parts.sort (· ≥ ·))[p.val]'hp_lt then
              (List.ofFn a)[((L.parts.sort (· ≥ ·)).take p.val).sum + k.val]?.getD 0 else 0) +
            (if 0 < k.val then
              (List.ofFn a)[((L.parts.sort (· ≥ ·)).take p.val).sum + (k.val - 1)]?.getD 0
            else 0)) :=
        (List.getElem?_eq_getElem hlt_P).symm.trans (by
          dsimp only [P]; rw [ftableVertexDegrees_def, hidx]; exact hopt)
      rw [Option.some.inj hsome, ← prefixSumFin_sorted_eq_take_sum L p.val p.isLt.le]
      congr 1
      · by_cases hlt : k.val < sortedPartsFun L p
        · have hlt' := prefixSumFin_sorted_lt L p hlt
          have hlt_s : k.val < (L.parts.sort (· ≥ ·))[p.val]'hp_lt := by
            rwa [← sortedPartsFun_def L p]
          simp only [hlt, hlt_s, ↓reduceIte, ↓reduceDIte]
          rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hlt'),
            List.getElem_ofFn]; rfl
        · have hlt_s : ¬ k.val < (L.parts.sort (· ≥ ·))[p.val]'hp_lt := by
            rwa [← sortedPartsFun_def L p]
          simp [hlt, hlt_s]
      · by_cases h0 : 0 < k.val
        · have hlt' := prefixSumFin_sorted_lt L p (d := k.val - 1) (by have := k.isLt; omega)
          simp only [h0, ↓reduceIte, ↓reduceDIte]
          rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hlt'),
            List.getElem_ofFn]; rfl
        · simp [h0]
    rw [hemb, hP_get]; dsimp only [d]; rw [edgeVertexFromMult_def]; congr 1
    · by_cases hlt : k.val < sortedPartsFun L p
      · have hv : (s p).val + k.val < N - 2 := by have := hs1 p; omega
        simp only [hv, hlt, ↓reduceDIte]; exact placedEdgeMult_bij_val L hs a p ⟨k.val, hlt⟩
      · simp only [hlt, ↓reduceDIte]; split_ifs with hv; swap; · rfl
        by_contra hne; rcases (hsupp ⟨(s p).val + k.val, hv⟩).mp hne with ⟨p', d', hp'⟩
        have hnep : p' ≠ p := fun h ↦ by subst h; have := d'.isLt; dsimp only at hp'; omega
        rcases hs2 p' p hnep with h1 | h2 <;>
          [(dsimp only at hp'; have := k.isLt; omega); (dsimp only at hp'; have := d'.isLt; omega)]
    · by_cases h0 : 0 < k.val
      · have hv0 : 0 < (s p).val + k.val := by omega
        simp only [hv0, h0, ↓reduceDIte]
        rw [show (⟨(s p).val + k.val - 1, by have := hs1 p; have := k.isLt; omega⟩ : Fin (N - 2)) =
          ⟨(s p).val + (k.val - 1), by have := hs1 p; have := k.isLt; omega⟩ from
            Fin.ext (by dsimp only; omega)]
        exact placedEdgeMult_bij_val L hs a p ⟨k.val - 1, by have := k.isLt; omega⟩
      · simp only [h0, ↓reduceDIte]; split_ifs with hv0; swap; · rfl
        by_contra hne; rcases (hsupp ⟨(s p).val + k.val - 1, by omega⟩).mp hne with ⟨p', d', hp'⟩
        have hnep : p' ≠ p := fun h ↦ by subst h; dsimp only at hp'; omega
        rcases hs2 p' p hnep with h1 | h2 <;>
          [(dsimp only at hp'; omega); (dsimp only at hp'; have := d'.isLt; omega)]
  refine ⟨?_, hval_j⟩
  ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
  refine ⟨fun hv ↦ ?_, fun ⟨j, hj⟩ ↦ by
    have hlt : j.val < P.length := by rw [(evenTuple_props L ha).1]; exact j.isLt
    rw [← hj, hval_j j, List.getD_eq_getElem _ _ hlt]
    exact ((evenTuple_props L ha).2 _ (List.getElem_mem hlt)).1.ne'⟩
  have hex : ∃ (p : Fin L.parts.card) (k : Fin (sortedPartsFun L p + 1)),
      v.val = (s p).val + k.val := by
    dsimp only [d] at hv; rw [edgeVertexFromMult_def] at hv
    by_cases h1 : (if hv1 : v.val < N - 2 then placedEdgeMult L a s ⟨v.val, hv1⟩ else 0) ≠ 0
    · have hv1 : v.val < N - 2 := by_contra fun h ↦ h1 (by simp [h])
      simp only [hv1, ↓reduceDIte] at h1
      rcases (hsupp ⟨v.val, hv1⟩).mp h1 with ⟨p, d', hp'⟩
      exact ⟨p, ⟨d'.val, by have := d'.isLt; omega⟩, hp'⟩
    · have h2 : (if hv0 : 0 < v.val then
          placedEdgeMult L a s ⟨v.val - 1, by omega⟩ else 0) ≠ 0 := by
        push Not at h1; rw [h1, zero_add] at hv; exact hv
      have hv0 : 0 < v.val := by_contra fun h ↦ h2 (by simp [h])
      simp only [hv0, ↓reduceDIte] at h2
      rcases (hsupp ⟨v.val - 1, by omega⟩).mp h2 with ⟨p, d', hp'⟩
      have hv_eq : v.val - 1 = (s p).val + d'.val := hp'
      exact ⟨p, ⟨d'.val + 1, by have := d'.isLt; omega⟩, by dsimp only; omega⟩
  rcases hex with ⟨p, k, hvk⟩
  refine ⟨(placedVertexSlice L).symm ⟨p, k⟩, Fin.ext ?_⟩
  change (s ((placedVertexSlice L) ((placedVertexSlice L).symm ⟨p, k⟩)).1).val +
    ((placedVertexSlice L) ((placedVertexSlice L).symm ⟨p, k⟩)).2.val = v.val
  rw [Equiv.apply_symm_apply]; exact hvk.symm

private lemma cross_prod_pow_eq_vertex_monomial {N : ℕ} (x : Fin (N - 1) → ℝ)
    (w : Fin (N - 2) → ℕ) :
    ∏ j : Fin (N - 2), (x ⟨j.val + 1, by omega⟩ * x ⟨j.val, by omega⟩) ^ w j =
      ∏ v : Fin (N - 1), (x v) ^ edgeVertexFromMult w v := by
  simp_rw [mul_pow, Finset.prod_mul_distrib, edgeVertexFromMult_def, pow_add,
    Finset.prod_mul_distrib]
  rw [mul_comm]; congr 1
  · rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun v : Fin (N - 1) ↦ v.val < N - 2),
      show (∏ v ∈ Finset.univ.filter (fun v : Fin (N - 1) ↦ ¬ v.val < N - 2),
        x v ^ (if hv : v.val < N - 2 then w ⟨v.val, hv⟩ else 0)) = 1 from
        Finset.prod_eq_one fun v hv ↦ by simp [(Finset.mem_filter.mp hv).2], mul_one]
    exact Finset.prod_bij (fun (j : Fin (N - 2)) _ ↦ (⟨j.val, by omega⟩ : Fin (N - 1)))
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun v hv ↦ ⟨⟨v.val, (Finset.mem_filter.mp hv).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun j _ ↦ by simp [j.isLt])
  · rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun v : Fin (N - 1) ↦ 0 < v.val),
      show (∏ v ∈ Finset.univ.filter (fun v : Fin (N - 1) ↦ ¬ 0 < v.val),
        x v ^ (if hv0 : 0 < v.val then w ⟨v.val - 1, by omega⟩ else 0)) = 1 from
        Finset.prod_eq_one fun v hv ↦ by simp [(Finset.mem_filter.mp hv).2], mul_one]
    exact Finset.prod_bij (fun (j : Fin (N - 2)) _ ↦ (⟨j.val + 1, by omega⟩ : Fin (N - 1)))
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_lt_succ _⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
      (fun v hv ↦ ⟨⟨v.val - 1, by have := (Finset.mem_filter.mp hv).2; omega⟩, Finset.mem_univ _,
        Fin.ext (by have := (Finset.mem_filter.mp hv).2; dsimp only; omega)⟩)
      (fun _ _ ↦ by simp)

private lemma sum_piAntidiag_edge_integral_eq_even_filter (N r : ℕ) {α : ℝ} (hα : 0 < α)
    (c : Fin (N - 1) → ℕ) :
    ∑ w ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (N - 2))) (2 * r),
      (Nat.multinomial Finset.univ w : ℝ) *
        ∫ x : Fin (N - 1) → ℝ,
          (∏ v : Fin (N - 1), (x v) ^ (2 * c v + edgeVertexFromMult w v)) *
            Real.exp (-α * ∑ i : Fin (N - 1), (x i) ^ 4) =
      ∑ w ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin (N - 2))) (2 * r)).filter
          (fun w ↦ ∀ j, Even (w j)),
        (Nat.multinomial Finset.univ w : ℝ) *
          (generatingFunctional N α 0 *
            (quarticGenIntegral α 0) ^
              (-((Finset.univ.filter fun v ↦ c v + edgeVertexFromMult w v / 2 ≠ 0).card : ℤ)) *
            ∏ v ∈ Finset.univ.filter (fun v ↦ c v + edgeVertexFromMult w v / 2 ≠ 0),
              quarticMoment α (c v + edgeVertexFromMult w v / 2)) := by
  rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hw : ∀ j, Even (w j)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hw h]; congr 1
    have hdeg := (even_edgeVertexFromMult_iff w).mpr hw
    have h2 (v : Fin (N - 1)) : 2 * c v + edgeVertexFromMult w v =
        2 * (c v + edgeVertexFromMult w v / 2) := by rcases hdeg v with ⟨k, hk⟩; omega
    simpa only [h2] using
      even_monomial_expectation_eq_z0_mul_prod hα (fun v ↦ c v + edgeVertexFromMult w v / 2)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw, monomial_expectation_eq_prod hα]
    have hnot : ¬ ∀ v, Even (edgeVertexFromMult w v) := mt (even_edgeVertexFromMult_iff w).mp hw
    push Not at hnot; rcases hnot with ⟨v₀, hv₀⟩
    have hodd : ¬ Even (2 * c v₀ + edgeVertexFromMult w v₀) := fun hev ↦
      (Nat.not_even_iff_odd.mpr hv₀) ((Nat.even_add.mp hev).mp (even_two_mul _))
    rw [Finset.prod_eq_zero (Finset.mem_univ v₀) (by simp [hodd]), mul_zero]

/-- **General `B̂^{2r}` `f`-table master theorem**: expresses `(opB N)^[2 * r] Z[J]|_{J=0}` for
all `N, r : ℕ` and `α > 0`. -/
theorem opB_iter_generatingFunctional_zero_eq_ftable_sum (N r : ℕ) {α : ℝ} (hα : 0 < α) :
    (opB N)^[2 * r] (generatingFunctional N α) 0 =
      if r = 0 then generatingFunctional N α 0
      else (-2 : ℝ) ^ (2 * r) *
        ∑ t ∈ Finset.Icc 1 r, ∑ L : Nat.Partition t, ∑ a ∈ evenTupleFinset t r,
          let q := t + L.parts.card
          let B := L.parts.card - 1
          generatingFunctional N α 0 *
            (quarticGenIntegral α 0) ^ (-(q : ℤ)) *
            ftableFactor (2 * r) L a *
            (((N - (q - B)).descFactorial (B + 1) : ℕ) : ℝ) *
            ((ftableVertexDegrees L (List.ofFn a)).map (fun b ↦ quarticMoment α (b / 2))).prod := by
  by_cases hr : r = 0
  · subst hr; simp
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr]
  have hbase :=
    opA_iter_opB_iter_generatingFunctional_zero_eq_integral N (ω := 0) (ε := 0) hα 0 (2 * r)
  simp only [Function.iterate_zero_apply, pow_zero, one_mul] at hbase; rw [hbase]; congr 1
  simp_rw [Finset.sum_pow_eq_sum_piAntidiag, cross_prod_pow_eq_vertex_monomial, Finset.sum_mul,
    mul_assoc]
  rw [integral_finsetSum _ fun _ _ ↦ (integrable_monomial_exp_quartic hα _).const_mul _]
  simp_rw [integral_const_mul]
  have h0 := sum_piAntidiag_edge_integral_eq_even_filter N r hα (fun _ ↦ 0)
  simp only [mul_zero, zero_add] at h0; rw [h0]
  rw [sum_piAntidiag_even_eq_ftable_placement_sum (by omega : 1 ≤ r) (fun d ↦
    generatingFunctional N α 0 *
      (quarticGenIntegral α 0) ^ (-((Finset.univ.filter fun v ↦ d v / 2 ≠ 0).card : ℤ)) *
      ∏ v ∈ Finset.univ.filter (fun v ↦ d v / 2 ≠ 0), quarticMoment α (d v / 2))]
  refine Finset.sum_congr rfl fun t ht ↦ Finset.sum_congr rfl fun L _ ↦
    Finset.sum_congr rfl fun a ha ↦ ?_
  have hu_pos : 1 ≤ L.parts.card := Multiset.card_pos.mpr fun h0 ↦ by
    have hps := L.parts_sum; rw [h0, Multiset.sum_zero] at hps
    have := (Finset.mem_Icc.mp ht).1; omega
  have hconst : ∀ s ∈ Finset.univ.filter (IsVertexDisjointPlacement (N := N) (sortedPartsFun L)),
      generatingFunctional N α 0 *
        (quarticGenIntegral α 0) ^ (-((Finset.univ.filter fun v ↦
          edgeVertexFromMult (placedEdgeMult L a s) v / 2 ≠ 0).card : ℤ)) *
        (∏ v ∈ Finset.univ.filter (fun v ↦ edgeVertexFromMult (placedEdgeMult L a s) v / 2 ≠ 0),
          quarticMoment α (edgeVertexFromMult (placedEdgeMult L a s) v / 2)) =
      generatingFunctional N α 0 *
        (quarticGenIntegral α 0) ^ (-((t + L.parts.card : ℕ) : ℤ)) *
        ((ftableVertexDegrees L (List.ofFn a)).map (fun b ↦ quarticMoment α (b / 2))).prod := by
    intro s hs_mem; have hs := (Finset.mem_filter.mp hs_mem).2
    rcases placedVertex_active_spec L ha hs with ⟨hact, hval⟩
    have hnz : (Finset.univ.filter fun v ↦ edgeVertexFromMult (placedEdgeMult L a s) v / 2 ≠ 0) =
        Finset.univ.map (placedVertexEmb L hs) := by
      rw [← hact]; ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun h h0 ↦ h (by rw [h0]), fun h ↦ ?_⟩
      have hmem : v ∈ Finset.univ.map (placedVertexEmb L hs) :=
        hact ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩
      rcases Finset.mem_map.mp hmem with ⟨j, _, rfl⟩
      have hlt : j.val < (ftableVertexDegrees L (List.ofFn a)).length := by
        rw [(evenTuple_props L ha).1]; exact j.isLt
      rw [hval j, List.getD_eq_getElem _ _ hlt]
      rcases (evenTuple_props L ha).2 _ (List.getElem_mem hlt) with ⟨hp, ⟨m, hm⟩⟩; omega
    rw [hnz, Finset.card_map, Finset.card_univ, Fintype.card_fin, Finset.prod_map]
    congr 1; rw [← List.prod_ofFn]; congr 1
    refine List.ext_getElem (by rw [List.length_ofFn, List.length_map, (evenTuple_props L ha).1])
      fun i hi _ ↦ by
        rw [List.getElem_ofFn, List.getElem_map, hval ⟨i, by simpa using hi⟩,
          List.getD_eq_getElem _ _ (by rw [(evenTuple_props L ha).1]; simpa using hi)]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
    card_vertexDisjoint_placements (ls := sortedPartsFun L),
    sortedPartsFun_sum L,
    show N - (t + L.parts.card - (L.parts.card - 1)) = N - 1 - t by omega,
    show L.parts.card - 1 + 1 = L.parts.card by omega]
  ring

/-- The unguarded polynomial expansion of `B̂^6 Z[J]|_{J=0}` summing the five paper formulas
`(6,6)`, `(2,2,4,4)`, `(4,6,2)`, `(2,2,2,2,4)`, and `(2,2,2,2,2,2)` multiplied by `(-2)^6 = 64`. -/
noncomputable def b6UnguardedPoly (N : ℕ) (α : ℝ) : ℝ :=
  (-2 : ℝ) ^ 6 * generatingFunctional N α 0 *
    (((N : ℝ) - 2) * quarticMoment α 3 ^ 2 * (quarticGenIntegral α 0) ^ (-2 : ℤ) +
      (90 * ((N : ℝ) - 4) + 15 * ((N : ℝ) - 3) * ((N : ℝ) - 4)) *
        quarticMoment α 2 ^ 2 * quarticMoment α 1 ^ 2 * (quarticGenIntegral α 0) ^ (-4 : ℤ) +
      30 * ((N : ℝ) - 3) * quarticMoment α 3 * quarticMoment α 2 * quarticMoment α 1 *
        (quarticGenIntegral α 0) ^ (-3 : ℤ) +
      90 * ((N : ℝ) - 4) * ((N : ℝ) - 5) * quarticMoment α 2 * quarticMoment α 1 ^ 4 *
        (quarticGenIntegral α 0) ^ (-5 : ℤ) +
      15 * ((N : ℝ) - 4) * ((N : ℝ) - 5) * ((N : ℝ) - 6) * quarticMoment α 1 ^ 6 *
        (quarticGenIntegral α 0) ^ (-6 : ℤ))

/-- Explicit `B̂^6` expansion formula valid for all `N ≥ 4` and `α > 0`. -/
theorem opB_six_generatingFunctional_zero {N : ℕ} (hN : 4 ≤ N) {α : ℝ} (hα : 0 < α) :
    (opB N)^[6] (generatingFunctional N α) 0 = b6UnguardedPoly N α := by
  have h := opB_iter_generatingFunctional_zero_eq_ftable_sum N 3 hα
  rw [show (2 * 3 : ℕ) = 6 by rfl, ite_eq_right_iff.mpr fun h3 ↦ absurd h3 (by decide)] at h
  rw [h, show Finset.Icc 1 3 = {1, 2, 3} by decide]
  rcases partition_univ_small with ⟨u1, u2, u3⟩
  have h1p : (Nat.Partition.indiscrete 1).parts = {1} := Nat.Partition.indiscrete_parts (by decide)
  have h2p : (Nat.Partition.indiscrete 2).parts = {2} := Nat.Partition.indiscrete_parts (by decide)
  have h3p : (Nat.Partition.indiscrete 3).parts = {3} := Nat.Partition.indiscrete_parts (by decide)
  have h11p : (Nat.Partition.ofSums 2 {1, 1} rfl).parts = {1, 1} := by
    simp [Nat.Partition.ofSums_parts, Multiset.filter_eq_self]
  have h21p : (Nat.Partition.ofSums 3 {2, 1} rfl).parts = {2, 1} := by
    simp [Nat.Partition.ofSums_parts, Multiset.filter_eq_self]
  have h111p : (Nat.Partition.ofSums 3 {1, 1, 1} rfl).parts = {1, 1, 1} := by
    simp [Nat.Partition.ofSums_parts, Multiset.filter_eq_self]
  have hpne {n} {P Q : Nat.Partition n} (h : P.parts ≠ Q.parts) : P ≠ Q :=
    fun e ↦ h (congrArg Nat.Partition.parts e)
  have hne : Nat.Partition.indiscrete 2 ≠ Nat.Partition.ofSums 2 {1, 1} rfl ∧
      Nat.Partition.indiscrete 3 ≠ Nat.Partition.ofSums 3 {2, 1} rfl ∧
      Nat.Partition.indiscrete 3 ≠ Nat.Partition.ofSums 3 {1, 1, 1} rfl ∧
      Nat.Partition.ofSums 3 {2, 1} rfl ≠ Nat.Partition.ofSums 3 {1, 1, 1} rfl :=
    ⟨hpne (by rw [h2p, h11p]; decide), hpne (by rw [h3p, h21p]; decide),
     hpne (by rw [h3p, h111p]; decide), hpne (by rw [h21p, h111p]; decide)⟩
  have he1 : evenTupleFinset 1 3 = {![6]} := by
    ext a; simp only [evenTupleFinset_def, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
      Finset.mem_singleton, Fin.sum_univ_one]
    exact ⟨fun ⟨_, ha⟩ ↦ funext fun i ↦ by fin_cases i; exact ha, fun ha ↦ by subst ha; decide⟩
  have he2 : evenTupleFinset 2 3 = {![4, 2], ![2, 4]} := by
    ext a; simp only [evenTupleFinset_def, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
      Finset.mem_insert, Finset.mem_singleton, Fin.sum_univ_two]
    refine ⟨fun ⟨hm, hs⟩ ↦ ?_, fun ha ↦ by rcases ha with rfl | rfl <;> decide⟩
    rcases (hm 0).2 with ⟨_, _⟩; rcases (hm 1).2 with ⟨_, _⟩; have := (hm 0).1; have := (hm 1).1
    rcases (by omega : (a 0 = 4 ∧ a 1 = 2) ∨ (a 0 = 2 ∧ a 1 = 4)) with ⟨_, _⟩ | ⟨_, _⟩
    · left; ext i; fin_cases i <;> assumption
    · right; ext i; fin_cases i <;> assumption
  have he3 : evenTupleFinset 3 3 = {![2, 2, 2]} := by
    ext a; simp only [evenTupleFinset_def, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
      Finset.mem_singleton, Fin.sum_univ_three]
    refine ⟨fun ⟨hm, hs⟩ ↦ ?_, fun ha ↦ by subst ha; decide⟩
    rcases (hm 0).2 with ⟨_, _⟩; rcases (hm 1).2 with ⟨_, _⟩; rcases (hm 2).2 with ⟨_, _⟩
    have := (hm 0).1; have := (hm 1).1; have := (hm 2).1
    ext i; fin_cases i <;> first
      | exact show a 0 = 2 by omega | exact show a 1 = 2 by omega | exact show a 2 = 2 by omega
  have hsc (a : ℕ) (s : Multiset ℕ) (h : ∀ b ∈ s, a ≥ b) :
      (a ::ₘ s).sort (· ≥ ·) = a :: s.sort (· ≥ ·) := Multiset.sort_cons _ _ _ h
  have hsort : (Nat.Partition.indiscrete 1).parts.sort (· ≥ ·) = [1] ∧
      (Nat.Partition.indiscrete 2).parts.sort (· ≥ ·) = [2] ∧
      (Nat.Partition.ofSums 2 {1, 1} rfl).parts.sort (· ≥ ·) = [1, 1] ∧
      (Nat.Partition.indiscrete 3).parts.sort (· ≥ ·) = [3] ∧
      (Nat.Partition.ofSums 3 {2, 1} rfl).parts.sort (· ≥ ·) = [2, 1] ∧
      (Nat.Partition.ofSums 3 {1, 1, 1} rfl).parts.sort (· ≥ ·) = [1, 1, 1] :=
    ⟨by rw [h1p, Multiset.sort_singleton], by rw [h2p, Multiset.sort_singleton],
     by rw [h11p, Multiset.insert_eq_cons, hsc _ _ (by simp), Multiset.sort_singleton],
     by rw [h3p, Multiset.sort_singleton],
     by rw [h21p, Multiset.insert_eq_cons, hsc _ _ (by simp), Multiset.sort_singleton],
     by rw [h111p, Multiset.insert_eq_cons, hsc _ _ (by simp), Multiset.insert_eq_cons,
          hsc _ _ (by simp), Multiset.sort_singleton]⟩
  have hpair_ne : (![4, 2] : Fin 2 → ℕ) ≠ ![2, 4] := fun e ↦ by simpa using congrFun e 0
  have hd_val {k u : ℕ} (hk0 : 1 ≤ k) (hk : k ≤ N) (hu : 1 ≤ u) :
      (((N - k).descFactorial u : ℕ) : ℝ) =
        ∏ i ∈ Finset.Icc k (k - 1 + u), ((N : ℝ) - (i : ℝ)) := by
    have hdp := (descFactorial_placement_eq_prod_Icc (N := N) (t := k - 1) (u := u) hu).1 (by omega)
    rwa [show k - 1 + u - (u - 1) = k by omega, show u - 1 + 1 = u by omega] at hdp
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true, u1, u2, u3, hne.1, hne.2.1,
    hne.2.2.1, hne.2.2.2, he1, he2, he3, hpair_ne, ftableVertexDegrees_def, ftableFactor_def,
    ftableSymmetryFactor_def]
  rw [hsort.1, hsort.2.1, hsort.2.2.1, hsort.2.2.2.1, hsort.2.2.2.2.1, hsort.2.2.2.2.2]
  simp only [h1p, h2p, h11p, h3p, h21p, h111p, List.ofFn_succ, List.ofFn_zero, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one,
    Fin.prod_univ_one, Fin.prod_univ_two, Fin.prod_univ_three]
  rw [show (![4, 2] : Fin 2 → ℕ) 1 = 2 from rfl, show (![2, 4] : Fin 2 → ℕ) 1 = 4 from rfl,
    show (![2, 2, 2] : Fin 3 → ℕ) 1 = 2 from rfl, show (![2, 2, 2] : Fin 3 → ℕ) 2 = 2 from rfl,
    show ftableVertexDegreesAux [1] [6] = [6, 6] by simp,
    show ftableVertexDegreesAux [2] [4, 2] = [4, 6, 2] by simp,
    show ftableVertexDegreesAux [2] [2, 4] = [2, 6, 4] by simp,
    show ftableVertexDegreesAux [1, 1] [4, 2] = [4, 4, 2, 2] by simp,
    show ftableVertexDegreesAux [1, 1] [2, 4] = [2, 2, 4, 4] by simp,
    show ftableVertexDegreesAux [3] [2, 2, 2] = [2, 4, 4, 2] by simp,
    show ftableVertexDegreesAux [2, 1] [2, 2, 2] = [2, 4, 2, 2, 2] by simp,
    show ftableVertexDegreesAux [1, 1, 1] [2, 2, 2] = [2, 2, 2, 2, 2, 2] by simp,
    show ({1} : Multiset ℕ).card = 1 from rfl, show ({2} : Multiset ℕ).card = 1 from rfl,
    show ({1, 1} : Multiset ℕ).card = 2 from rfl, show ({3} : Multiset ℕ).card = 1 from rfl,
    show ({2, 1} : Multiset ℕ).card = 2 from rfl, show ({1, 1, 1} : Multiset ℕ).card = 3 from rfl,
    show ∏ l ∈ ({1} : Multiset ℕ).toFinset, (Multiset.count l {1}).factorial = 1 by decide,
    show ∏ l ∈ ({2} : Multiset ℕ).toFinset, (Multiset.count l {2}).factorial = 1 by decide,
    show ∏ l ∈ ({1, 1} : Multiset ℕ).toFinset, (Multiset.count l {1, 1}).factorial = 2 by decide,
    show ∏ l ∈ ({3} : Multiset ℕ).toFinset, (Multiset.count l {3}).factorial = 1 by decide,
    show ∏ l ∈ ({2, 1} : Multiset ℕ).toFinset, (Multiset.count l {2, 1}).factorial = 1 by decide,
    show ∏ l ∈ ({1, 1, 1} : Multiset ℕ).toFinset,
      (Multiset.count l {1, 1, 1}).factorial = 6 by decide]
  have hd (k u : ℕ) (hk0 : 1 ≤ k) (hk : k ≤ N) (hu : 1 ≤ u) := hd_val hk0 hk hu
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.factorial]
  rw [hd 2 1 (by omega) (by omega) (by omega), hd 3 1 (by omega) (by omega) (by omega),
    hd 3 2 (by omega) (by omega) (by omega), hd 4 1 (by omega) (by omega) (by omega),
    hd 4 2 (by omega) (by omega) (by omega), hd 4 3 (by omega) (by omega) (by omega),
    show Finset.Icc 2 2 = {2} by decide, show Finset.Icc 3 3 = {3} by decide,
    show Finset.Icc 3 4 = {3, 4} by decide, show Finset.Icc 4 4 = {4} by decide,
    show Finset.Icc 4 5 = {4, 5} by decide, show Finset.Icc 4 6 = {4, 5, 6} by decide]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Nat.cast_ofNat, mul_one, b6UnguardedPoly]
  ring

/-- **Small-`N` discrepancy counterexample for the unguarded `B̂^6` polynomial formulas**:
at `α = 1`, for `N = 2` the true `(opB 2)^[6] Z[0]` vanishes while `b6UnguardedPoly 2 1 < 0`, and
for `N = 3` the true `(opB 3)^[6] Z[0]` is strictly positive while `b6UnguardedPoly 3 1 < 0`. -/
theorem b6_unguarded_polynomial_counterexample :
    ((opB 2)^[6] (generatingFunctional 2 1) 0 = 0 ∧ b6UnguardedPoly 2 1 < 0) ∧
    (0 < (opB 3)^[6] (generatingFunctional 3 1) 0 ∧ b6UnguardedPoly 3 1 < 0) := by
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  have hI0_pos : 0 < quarticGenIntegral 1 0 := quarticGenIntegral_zero_pos h1
  have hZ2_pos : 0 < generatingFunctional 2 1 0 := generatingFunctional_zero_pos 2 h1
  have hZ3_pos : 0 < generatingFunctional 3 1 0 := generatingFunctional_zero_pos 3 h1
  set r₁ := quarticMomentRatio 1
  have hr1_pos : 0 < r₁ := quarticMomentRatio_pos 1
  have hg54 : Real.Gamma (5 / 4 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hm1 : quarticMoment 1 1 = quarticGenIntegral 1 0 * r₁ := by
    simpa [r₁] using quarticMoment_eq_ratio h1 1
  have hm2 : quarticMoment 1 2 = quarticGenIntegral 1 0 * (1 / 4 : ℝ) := by
    rw [quarticMoment_eq_ratio h1 2, Real.one_rpow, mul_one, quarticMomentRatio_eq_div,
      show (2 * ((2 : ℕ) : ℝ) + 1) / 4 = 5 / 4 by norm_num]; field_simp
  have hm3 : quarticMoment 1 3 = quarticGenIntegral 1 0 * ((3 / 4 : ℝ) * r₁) := by
    rw [quarticMoment_eq_ratio h1 3, Real.one_rpow, mul_one, quarticMomentRatio_eq_div,
      show r₁ = Real.Gamma (3 / 4) / (4 * Real.Gamma (5 / 4)) by
        rw [show r₁ = quarticMomentRatio 1 from rfl, quarticMomentRatio_eq_div]; norm_num,
      show (2 * ((3 : ℕ) : ℝ) + 1) / 4 = (3 / 4 : ℝ) + 1 by norm_num,
      Real.Gamma_add_one (by norm_num)]; ring
  have hr1_lt : r₁ < 3 / 8 := by
    have hp (k : ℕ) : Integrable (fun x : ℝ ↦ x ^ (2 * k) * Real.exp (-1 * x ^ 4)) := by
      simpa using integrable_pow_mul_exp_neg_quartic_add_linear h1 0 (2 * k)
    have h86 : Integrable (fun x : ℝ ↦ x ^ (2 * 4) * Real.exp (-1 * x ^ 4) -
        2 * (x ^ (2 * 3) * Real.exp (-1 * x ^ 4))) := (hp 4).sub ((hp 3).const_mul 2)
    have hEq : (fun x : ℝ ↦ (x ^ 4 - x ^ 2) ^ 2 * Real.exp (-1 * x ^ 4)) = fun x : ℝ ↦
        (x ^ (2 * 4) * Real.exp (-1 * x ^ 4) - 2 * (x ^ (2 * 3) * Real.exp (-1 * x ^ 4))) +
          x ^ (2 * 2) * Real.exp (-1 * x ^ 4) := by ext x; ring
    have hint_pos : 0 < ∫ x : ℝ, (x ^ 4 - x ^ 2) ^ 2 * Real.exp (-1 * x ^ 4) := by
      rw [← setIntegral_univ, MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
        (Filter.Eventually.of_forall fun x ↦ mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))
        ((h86.add (hp 2)).congr (Filter.Eventually.of_forall fun x ↦ by
          dsimp only [Pi.add_apply]; ring)).integrableOn]
      exact lt_of_lt_of_le (by rw [Real.volume_Ioo]; norm_num :
          (0 : ENNReal) < volume (Set.Ioo (2 : ℝ) 3))
        (measure_mono fun x hx ↦
          ⟨by simp only [Function.mem_support, ne_eq, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero,
              (Real.exp_pos _).ne', or_false]
              have := mul_pos (by nlinarith [hx.1] : (0 : ℝ) < x ^ 2)
                (by nlinarith [hx.1] : (0 : ℝ) < x ^ 2 - 1)
              linarith [show x ^ 4 - x ^ 2 = x ^ 2 * (x ^ 2 - 1) by ring], trivial⟩)
    rw [hEq, integral_add h86 (hp 2), integral_sub (hp 4) ((hp 3).const_mul 2), integral_const_mul,
      integral_pow_even_mul_exp_neg_quartic h1 4, integral_pow_even_mul_exp_neg_quartic h1 3,
      integral_pow_even_mul_exp_neg_quartic h1 2, ← quarticMoment_def 1 4, ← quarticMoment_def 1 3,
      ← quarticMoment_def 1 2] at hint_pos
    have hm4 : quarticMoment 1 4 = quarticGenIntegral 1 0 * (5 / 16 : ℝ) := by
      rw [quarticMoment_eq_ratio h1 4, Real.one_rpow, mul_one, quarticMomentRatio_eq_div,
        show (2 * ((4 : ℕ) : ℝ) + 1) / 4 = (5 / 4 : ℝ) + 1 by norm_num,
        Real.Gamma_add_one (by norm_num)]; field_simp; ring
    rw [hm4, hm3, hm2] at hint_pos
    have : 0 < 5 / 16 - 2 * (3 / 4 * r₁) + 1 / 4 :=
      pos_of_mul_pos_right (by linarith : 0 < quarticGenIntegral 1 0 * _) hI0_pos.le
    linarith
  have hpoly_val (N : ℕ) : b6UnguardedPoly N 1 = 64 * generatingFunctional N 1 0 *
      (((N : ℝ) - 2) * (9 / 16 * r₁ ^ 2) +
        (90 * ((N : ℝ) - 4) + 15 * ((N : ℝ) - 3) * ((N : ℝ) - 4)) * (1 / 16 * r₁ ^ 2) +
        30 * ((N : ℝ) - 3) * (3 / 16 * r₁ ^ 2) +
        90 * ((N : ℝ) - 4) * ((N : ℝ) - 5) * (1 / 4 * r₁ ^ 4) +
        15 * ((N : ℝ) - 4) * ((N : ℝ) - 5) * ((N : ℝ) - 6) * r₁ ^ 6) := by
    dsimp only [b6UnguardedPoly]; rw [hm1, hm2, hm3]
    have hI0_ne : quarticGenIntegral 1 0 ≠ 0 := hI0_pos.ne'
    simp only [zpow_neg]; field_simp; ring
  have hB2 : (opB 2)^[6] (generatingFunctional 2 1) 0 = 0 := by
    have h := opA_iter_opB_iter_generatingFunctional_zero_eq_integral 2 (ω := 0) (ε := 0) h1 0 6
    simp only [Function.iterate_zero_apply, pow_zero, one_mul] at h; rw [h]; simp
  have hB3 : 0 < (opB 3)^[6] (generatingFunctional 3 1) 0 := by
    have h := opA_iter_opB_iter_generatingFunctional_zero_eq_integral 3 (ω := 0) (ε := 0) h1 0 6
    simp only [Function.iterate_zero_apply, pow_zero, one_mul] at h
    rw [h, show (-2 : ℝ) ^ 6 = 64 by norm_num,
      show (fun x : Fin (3 - 1) → ℝ ↦
        (∑ i : Fin (3 - 2), x ⟨i.val + 1, by omega⟩ * x ⟨i.val, by omega⟩) ^ 6 *
          Real.exp (-1 * ∑ i : Fin (3 - 1), (x i) ^ 4)) =
        fun x : Fin 2 → ℝ ↦ (∏ i : Fin 2, (x i) ^ 6) * Real.exp (-1 * ∑ i : Fin 2, (x i) ^ 4)
        by ext x; simp [Fin.prod_univ_two]; ring,
      monomial_expectation_eq_prod h1]
    simp only [show Even (6 : ℕ) by decide, ↓reduceIte, show 6 / 2 = 3 by rfl]
    rw [hm3]; positivity
  refine ⟨⟨hB2, ?_⟩, ⟨hB3, ?_⟩⟩
  · rw [hpoly_val 2]; norm_num
    have : -(15 : ℝ) * r₁ ^ 2 + 135 * r₁ ^ 4 - 360 * r₁ ^ 6 < 0 := by
      rw [show -(15 : ℝ) * r₁ ^ 2 + 135 * r₁ ^ 4 - 360 * r₁ ^ 6 =
        -15 * r₁ ^ 2 * (24 * (r₁ ^ 2 - 3 / 16) ^ 2 + 5 / 32) by ring]
      nlinarith [sq_pos_of_pos hr1_pos, sq_nonneg (r₁ ^ 2 - 3 / 16)]
    nlinarith
  · rw [hpoly_val 3]; norm_num
    have hsq : r₁ ^ 2 < 9 / 64 := by nlinarith
    have : -(81 : ℝ) / 16 * r₁ ^ 2 + 45 * r₁ ^ 4 - 90 * r₁ ^ 6 < 0 := by
      rw [show -(81 : ℝ) / 16 * r₁ ^ 2 + 45 * r₁ ^ 4 - 90 * r₁ ^ 6 =
        -(9 / 16 : ℝ) * r₁ ^ 2 * (160 * r₁ ^ 4 - 80 * r₁ ^ 2 + 9) by ring]
      have hq : 0 < 160 * r₁ ^ 4 - 80 * r₁ ^ 2 + 9 := by nlinarith [sq_nonneg (r₁ ^ 2)]
      nlinarith [sq_pos_of_pos hr1_pos]
    nlinarith

/-! ### 3. General `Â^m B̂^{2r}` Indexed-Position Transfer Expansion -/

/-- Placement falling-factorial identity for combining `A` and `B` across `s` transfers. -/
theorem transferPlacement_eq (N q_A q_B B_B s : ℕ) (hsA : s ≤ q_A) (hBq : B_B < q_B) :
    let q := q_A + q_B - s
    let B := q_A + B_B - s
    (N - (q_B - B_B)).descFactorial (B_B + 1) * (N - 1 - q_B).descFactorial (q_A - s) =
      (N - (q - B)).descFactorial (B + 1) := by
  dsimp only
  rw [show q_A + q_B - s - (q_A + B_B - s) = q_B - B_B by omega,
    show N - 1 - q_B = N - (q_B - B_B) - (B_B + 1) by omega,
    ← show q_A + B_B - s + 1 - (B_B + 1) = q_A - s by omega, mul_comm]
  exact Nat.descFactorial_mul_descFactorial (by omega)

private lemma transfer_split_embedding_sum {N q_A q_B : ℕ} {α : ℝ}
    (cA : Fin q_A → ℕ) (hcA_pos : ∀ i, 0 < cA i)
    (eB : Fin q_B ↪ Fin (N - 1)) (d : Fin (N - 1) → ℕ) (P_B : List ℕ)
    (hact : (Finset.univ.filter fun v : Fin (N - 1) ↦ d v ≠ 0) = Finset.univ.map eB)
    (hd_val : ∀ j : Fin q_B, d (eB j) / 2 = P_B.getD j.val 0 / 2)
    (hP_pos : ∀ j : Fin q_B, 0 < P_B.getD j.val 0 / 2) :
    (∑ g : Fin q_A ↪ Fin (N - 1),
      let c := fun v ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ g i = v), cA i
      generatingFunctional N α 0 *
        (quarticGenIntegral α 0) ^
          (-((Finset.univ.filter fun v : Fin (N - 1) ↦ c v + d v / 2 ≠ 0).card : ℤ)) *
        ∏ v ∈ Finset.univ.filter (fun v : Fin (N - 1) ↦ c v + d v / 2 ≠ 0),
          quarticMoment α (c v + d v / 2)) =
    ∑ k ∈ Finset.range (min q_A q_B + 1),
      ∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin q_A)),
        ∑ ι : ↥I ↪ Fin q_B,
          generatingFunctional N α 0 *
            (quarticGenIntegral α 0) ^ (-((q_A + q_B - k : ℕ) : ℤ)) *
            (((N - 1 - q_B).descFactorial (q_A - k) : ℕ) : ℝ) *
            (∏ j : Fin q_B, quarticMoment α
              ((P_B.getD j.val 0) / 2 +
                ∑ i ∈ Finset.univ.filter (fun i : ↥I ↦ ι i = j), cA i.val)) *
            (∏ i ∈ Finset.univ.filter (fun i : Fin q_A ↦ i ∉ I), quarticMoment α (cA i)) := by
  set VB : Finset (Fin (N - 1)) := Finset.univ.map eB
  have hVB_card : VB.card = q_B := by simp [VB]
  have hd_zero : ∀ v, v ∉ VB → d v = 0 := fun v hv ↦ by_contra fun hne ↦
    hv (hact ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, hne⟩)
  let F : (Fin q_A ↪ Fin (N - 1)) → ℝ := fun g ↦
    let c := fun v ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ g i = v), cA i
    generatingFunctional N α 0 *
      (quarticGenIntegral α 0) ^
        (-((Finset.univ.filter fun v : Fin (N - 1) ↦ c v + d v / 2 ≠ 0).card : ℤ)) *
      ∏ v ∈ Finset.univ.filter (fun v : Fin (N - 1) ↦ c v + d v / 2 ≠ 0),
        quarticMoment α (c v + d v / 2)
  let hitSet : (Fin q_A ↪ Fin (N - 1)) → Finset (Fin q_A) :=
    fun g ↦ Finset.univ.filter fun i ↦ g i ∈ VB
  change ∑ g : Fin q_A ↪ Fin (N - 1), F g = _
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (t := Finset.range (min q_A q_B + 1)) (g := fun g ↦ (hitSet g).card) fun g _ ↦
      Finset.mem_range.mpr <| Nat.lt_succ_of_le <| le_min
        (by simpa using Finset.card_le_univ (hitSet g))
        (by rw [← hVB_card, ← Finset.card_map g]
            exact Finset.card_le_card fun _ hv ↦ by
              rcases Finset.mem_map.mp hv with ⟨i, hi, rfl⟩; exact (Finset.mem_filter.mp hi).2)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [← Finset.sum_fiberwise_of_maps_to
    (t := Finset.powersetCard k (Finset.univ : Finset (Fin q_A))) (g := hitSet)
    (fun _ hg ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hg).2⟩)]
  refine Finset.sum_congr rfl fun I hI ↦ ?_
  have hI_card : I.card = k := (Finset.mem_powersetCard.mp hI).2
  rw [show (Finset.univ.filter fun g : Fin q_A ↪ Fin (N - 1) ↦ (hitSet g).card = k).filter
      (fun g ↦ hitSet g = I) = Finset.univ.filter fun g : Fin q_A ↪ Fin (N - 1) ↦ hitSet g = I by
    ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hI_card, h⟩⟩]
  let toEmb : (↥I ↪ Fin q_B) × (↥(Iᶜ) ↪ ↥(VBᶜ)) → (Fin q_A ↪ Fin (N - 1)) := fun p ↦
    ⟨fun i ↦ if hi : i ∈ I then eB (p.1 ⟨i, hi⟩) else (p.2 ⟨i, Finset.mem_compl.mpr hi⟩).val,
      fun i₁ i₂ heq ↦ by
        by_cases h1 : i₁ ∈ I <;> by_cases h2 : i₂ ∈ I <;> simp only [h1, h2, ↓reduceDIte] at heq
        · exact congrArg Subtype.val (p.1.injective (eB.injective heq))
        · exact absurd (heq ▸ Finset.mem_map_of_mem eB (Finset.mem_univ _))
            (Finset.mem_compl.mp (p.2 ⟨i₂, Finset.mem_compl.mpr h2⟩).2)
        · exact absurd (heq.symm ▸ Finset.mem_map_of_mem eB (Finset.mem_univ _))
            (Finset.mem_compl.mp (p.2 ⟨i₁, Finset.mem_compl.mpr h1⟩).2)
        · exact congrArg Subtype.val (p.2.injective (Subtype.ext heq))⟩
  have htoIn (p : (↥I ↪ Fin q_B) × (↥(Iᶜ) ↪ ↥(VBᶜ))) (i : ↥I) : toEmb p i.val = eB (p.1 i) := by
    change (if hi : i.val ∈ I then _ else _) = _; simp only [i.2, ↓reduceDIte]
  have htoOut (p : (↥I ↪ Fin q_B) × (↥(Iᶜ) ↪ ↥(VBᶜ))) (i : ↥(Iᶜ)) :
      toEmb p i.val = (p.2 i).val := by
    have hnot : i.val ∉ I := Finset.mem_compl.mp i.2
    change (if hi : i.val ∈ I then _ else _) = _; simp only [hnot, ↓reduceDIte]
  have hsum_pair : ∑ g ∈ Finset.univ.filter (fun g : Fin q_A ↪ Fin (N - 1) ↦ hitSet g = I), F g =
      ∑ p : (↥I ↪ Fin q_B) × (↥(Iᶜ) ↪ ↥(VBᶜ)), F (toEmb p) := by
    refine (Finset.sum_bij (fun p _ ↦ toEmb p) (fun p _ ↦ ?_) (fun p₁ _ p₂ _ heq ↦ ?_)
      (fun g hg ↦ ?_) (fun _ _ ↦ rfl)).symm
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      ext i; simp only [hitSet, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi : i ∈ I
      · rw [htoIn p ⟨i, hi⟩]; exact iff_of_true (Finset.mem_map_of_mem eB (Finset.mem_univ _)) hi
      · rw [htoOut p ⟨i, Finset.mem_compl.mpr hi⟩]
        exact iff_of_false (Finset.mem_compl.mp (p.2 ⟨i, Finset.mem_compl.mpr hi⟩).2) hi
    · exact Prod.ext
        (DFunLike.ext _ _ fun i ↦ eB.injective
          ((htoIn p₁ i).symm.trans ((DFunLike.congr_fun heq i.val).trans (htoIn p₂ i))))
        (DFunLike.ext _ _ fun i ↦ Subtype.ext
          ((htoOut p₁ i).symm.trans ((DFunLike.congr_fun heq i.val).trans (htoOut p₂ i))))
    · have hhit : hitSet g = I := (Finset.mem_filter.mp hg).2
      have hsub_hit : ∀ x : Fin q_A, x ∈ hitSet g → x ∈ I := fun x hx ↦ by rw [← hhit]; exact hx
      have hmemB : ∀ i : ↥I, ∃ j : Fin q_B, eB j = g i.val := fun i ↦ by
        have hi_mem : i.val ∈ hitSet g := by rw [hhit]; exact i.2
        rcases Finset.mem_map.mp (Finset.mem_filter.mp hi_mem).2 with ⟨j, _, hj⟩; exact ⟨j, hj⟩
      let ι : ↥I ↪ Fin q_B := ⟨fun i ↦ Classical.choose (hmemB i), fun i₁ i₂ h ↦
        Subtype.ext <| g.injective <| (Classical.choose_spec (hmemB i₁)).symm.trans
          ((congrArg eB h).trans (Classical.choose_spec (hmemB i₂)))⟩
      let g' : ↥(Iᶜ) ↪ ↥(VBᶜ) := ⟨fun i ↦ ⟨g i.val, Finset.mem_compl.mpr fun hB ↦
        Finset.mem_compl.mp i.2 (hsub_hit i.val (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩))⟩,
        fun _ _ h ↦ Subtype.ext (g.injective (congrArg Subtype.val h))⟩
      refine ⟨(ι, g'), Finset.mem_univ _, DFunLike.ext _ _ fun i ↦ ?_⟩
      by_cases hi : i ∈ I
      · exact (htoIn (ι, g') ⟨i, hi⟩).trans (Classical.choose_spec (hmemB ⟨i, hi⟩))
      · exact htoOut (ι, g') ⟨i, Finset.mem_compl.mpr hi⟩
  rw [hsum_pair, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ι _ ↦ ?_
  have hterm_const (g' : ↥(Iᶜ) ↪ ↥(VBᶜ)) : F (toEmb (ι, g')) =
      generatingFunctional N α 0 * (quarticGenIntegral α 0) ^ (-((q_A + q_B - k : ℕ) : ℤ)) *
        (∏ j : Fin q_B, quarticMoment α
          ((P_B.getD j.val 0) / 2 + ∑ i ∈ Finset.univ.filter (fun i : ↥I ↦ ι i = j), cA i.val)) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin q_A ↦ i ∉ I), quarticMoment α (cA i)) := by
    set g := toEmb (ι, g'); set c := fun v ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ g i = v), cA i
    let g'Emb : ↥(Iᶜ) ↪ Fin (N - 1) := g'.trans (Function.Embedding.subtype _)
    set VA' : Finset (Fin (N - 1)) := Finset.univ.map g'Emb
    have hdisj : Disjoint VB VA' := Finset.disjoint_left.mpr fun _ hB hA ↦ by
      rcases Finset.mem_map.mp hA with ⟨i, _, rfl⟩; exact Finset.mem_compl.mp (g' i).2 hB
    have hci (i : ↥(Iᶜ)) : c (g'Emb i) = cA i.val := by
      change c (g' i).val = _; rw [← htoOut (ι, g') i]; dsimp only [c]
      rw [show Finset.univ.filter (fun i' ↦ g i' = g i.val) = {i.val} by
        ext i'; simp [g.injective.eq_iff], Finset.sum_singleton]
    have hact_union : (Finset.univ.filter fun v : Fin (N - 1) ↦ c v + d v / 2 ≠ 0) = VB ∪ VA' := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      refine ⟨fun hv ↦ ?_, fun hv ↦ hv.elim
        (fun hB ↦ by rcases Finset.mem_map.mp hB with ⟨j, _, rfl⟩
                     have := hd_val j; have := hP_pos j; omega)
        (fun hA ↦ by rcases Finset.mem_map.mp hA with ⟨i, _, rfl⟩
                     have := hci i; have := hcA_pos i.val; omega)⟩
      by_cases hB : v ∈ VB; · exact Or.inl hB
      right; have hc_ne : c v ≠ 0 := by rw [hd_zero v hB] at hv; simpa using hv
      rcases (by_contra fun h ↦ hc_ne (Finset.sum_eq_zero fun i hi ↦ False.elim (h ⟨i, hi⟩)) :
        (Finset.univ.filter fun i : Fin q_A ↦ g i = v).Nonempty) with ⟨i, hi⟩
      have hgv : g i = v := (Finset.mem_filter.mp hi).2
      have hi_not : i ∉ I := fun hiI ↦ hB <| by
        rw [← hgv, htoIn (ι, g') ⟨i, hiI⟩]; exact Finset.mem_map_of_mem eB (Finset.mem_univ _)
      exact Finset.mem_map.mpr ⟨⟨i, Finset.mem_compl.mpr hi_not⟩, Finset.mem_univ _,
        (htoOut (ι, g') ⟨i, Finset.mem_compl.mpr hi_not⟩).symm.trans hgv⟩
    have hcard_u : (VB ∪ VA').card = q_A + q_B - k := by
      rw [Finset.card_union_of_disjoint hdisj, hVB_card, Finset.card_map, Finset.card_univ,
        Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hI_card]
      have := Finset.mem_range.mp hk; omega
    have hprodB : ∏ v ∈ VB, quarticMoment α (c v + d v / 2) =
        ∏ j : Fin q_B, quarticMoment α ((P_B.getD j.val 0) / 2 +
          ∑ i ∈ Finset.univ.filter (fun i : ↥I ↦ ι i = j), cA i.val) := by
      rw [Finset.prod_map]; refine Finset.prod_congr rfl fun j _ ↦ ?_
      congr 1; rw [hd_val j, add_comm]; congr 1
      refine (Finset.sum_bij (fun (i : ↥I) _ ↦ i.val)
        (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [htoIn (ι, g') i, (Finset.mem_filter.mp hi).2]⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun i hi ↦ ?_) (fun _ _ ↦ rfl)).symm
      have hgi : g i = eB j := (Finset.mem_filter.mp hi).2
      have hiI : i ∈ I := by_contra fun hnot ↦ Finset.mem_compl.mp
        (g' ⟨i, Finset.mem_compl.mpr hnot⟩).2 (by
          rw [(htoOut (ι, g') ⟨i, Finset.mem_compl.mpr hnot⟩).symm.trans hgi]
          exact Finset.mem_map_of_mem eB (Finset.mem_univ j))
      exact ⟨⟨i, hiI⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, eB.injective
        ((htoIn (ι, g') ⟨i, hiI⟩).symm.trans hgi)⟩, rfl⟩
    have hprodA : ∏ v ∈ VA', quarticMoment α (c v + d v / 2) =
        ∏ i ∈ Finset.univ.filter (fun i : Fin q_A ↦ i ∉ I), quarticMoment α (cA i) := by
      rw [Finset.prod_map]; exact Finset.prod_bij (fun i _ ↦ i.val)
        (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_compl.mp i.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun i hi ↦ ⟨⟨i, Finset.mem_compl.mpr (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
        (fun i _ ↦ by
          rw [hci i]; change quarticMoment α (cA i.val + d (g' i).val / 2) = _
          rw [hd_zero _ (Finset.mem_compl.mp (g' i).2)]; simp)
    dsimp only [F]; change generatingFunctional N α 0 * _ * _ = _
    rw [hact_union, hcard_u, Finset.prod_union hdisj, hprodB, hprodA]; ring
  rw [Finset.sum_congr rfl fun g' _ ↦ hterm_const g', Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_coe,
    Finset.card_compl, Finset.card_compl, Fintype.card_fin, Fintype.card_fin, hVB_card, hI_card]
  ring

/-- **General `Â^m B̂^{2r}` indexed-position transfer master theorem**: expresses
`(opA N ω ε)^[m] ((opB N)^[2 * r] Z[J])|_{J=0}` for all `m, r, N : ℕ` (`r ≥ 1`, `α > 0`). -/
theorem opA_iter_opB_iter_generatingFunctional_zero_eq_transfer_sum (N m r : ℕ) (hr : 1 ≤ r)
    (ω ε : ℝ) {α : ℝ} (hα : 0 < α) :
    ((opA N ω ε)^[m] ((opB N)^[2 * r] (generatingFunctional N α))) 0 =
      (2 + ω ^ 2 * ε ^ 2) ^ m * (-2 : ℝ) ^ (2 * r) *
        ∑ Q_A : Nat.Partition m, ∑ t ∈ Finset.Icc 1 r, ∑ L : Nat.Partition t,
          ∑ a ∈ evenTupleFinset t r,
            let q_A := Q_A.parts.card
            let q_B := t + L.parts.card
            let B_B := L.parts.card - 1
            let P_B := ftableVertexDegrees L (List.ofFn a)
            ∑ s ∈ Finset.range (min q_A q_B + 1),
              ∑ I ∈ Finset.powersetCard s (Finset.univ : Finset (Fin q_A)),
                ∑ ι : ↥I ↪ Fin q_B,
                  let q := q_A + q_B - s
                  let B := q_A + B_B - s
                  generatingFunctional N α 0 *
                    (quarticGenIntegral α 0) ^ (-(q : ℤ)) *
                    ((partitionFactor Q_A : ℝ) * ftableFactor (2 * r) L a) *
                    (((N - (q - B)).descFactorial (B + 1) : ℕ) : ℝ) *
                    (∏ j : Fin q_B, quarticMoment α
                      ((P_B.getD j.val 0) / 2 +
                        ∑ i ∈ Finset.univ.filter (fun i : ↥I ↦ ι i = j),
                          sortedPartsFun Q_A i.val)) *
                    (∏ i ∈ Finset.univ.filter (fun i : Fin q_A ↦ i ∉ I),
                      quarticMoment α (sortedPartsFun Q_A i)) := by
  rw [opA_iter_opB_iter_generatingFunctional_zero_eq_integral N (ω := ω) (ε := ε) hα m (2 * r)]
  congr 1
  have hexp (x : Fin (N - 1) → ℝ) :
      (∑ i : Fin (N - 1), (x i) ^ 2) ^ m *
        (∑ i : Fin (N - 2), x ⟨i.val + 1, by omega⟩ * x ⟨i.val, by omega⟩) ^ (2 * r) =
      ∑ c ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (N - 1))) m,
        (Nat.multinomial Finset.univ c : ℝ) *
          ∑ w ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (N - 2))) (2 * r),
            (Nat.multinomial Finset.univ w : ℝ) *
              ∏ v : Fin (N - 1), (x v) ^ (2 * c v + edgeVertexFromMult w v) := by
    rw [Finset.sum_pow_eq_sum_piAntidiag, Finset.sum_pow_eq_sum_piAntidiag, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ ↦ by
      rw [mul_assoc, Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun w _ ↦ by
        rw [cross_prod_pow_eq_vertex_monomial, mul_left_comm, ← Finset.prod_mul_distrib]
        congr 1; exact Finset.prod_congr rfl fun v _ ↦ by rw [← pow_mul, ← pow_add]
  conv_lhs => simp only [hexp, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ fun _ _ ↦ (integrable_finsetSum _ fun _ _ ↦
    (integrable_monomial_exp_quartic hα _).const_mul _).const_mul _]
  simp_rw [integral_const_mul, integral_finsetSum _ fun _ _ ↦
    (integrable_monomial_exp_quartic hα _).const_mul _, integral_const_mul,
    sum_piAntidiag_edge_integral_eq_even_filter N r hα]
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := multisetPartition (m := m))
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun Q_A _ ↦ ?_
  rw [sum_piAntidiag_partition_eq Q_A (fun c ↦
    ∑ w ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin (N - 2))) (2 * r)).filter
        (fun w ↦ ∀ j, Even (w j)),
      (Nat.multinomial Finset.univ w : ℝ) *
        (generatingFunctional N α 0 *
          (quarticGenIntegral α 0) ^ (-((Finset.univ.filter fun v ↦
            c v + edgeVertexFromMult w v / 2 ≠ 0).card : ℤ)) *
          ∏ v ∈ Finset.univ.filter (fun v ↦ c v + edgeVertexFromMult w v / 2 ≠ 0),
            quarticMoment α (c v + edgeVertexFromMult w v / 2))),
    Finset.sum_comm]
  conv_lhs => simp only [← Finset.mul_sum]
  rw [sum_piAntidiag_even_eq_ftable_placement_sum hr (fun d ↦
      ∑ g : Fin Q_A.parts.card ↪ Fin (N - 1),
        let c := fun v ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ g i = v), sortedPartsFun Q_A i
        generatingFunctional N α 0 *
          (quarticGenIntegral α 0) ^ (-((Finset.univ.filter fun v ↦ c v + d v / 2 ≠ 0).card : ℤ)) *
          ∏ v ∈ Finset.univ.filter (fun v ↦ c v + d v / 2 ≠ 0), quarticMoment α (c v + d v / 2)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun L _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  set q_A := Q_A.parts.card; set q_B := t + L.parts.card; set B_B := L.parts.card - 1
  set P_B := ftableVertexDegrees L (List.ofFn a)
  have hu_pos : 1 ≤ L.parts.card := Multiset.card_pos.mpr fun h0 ↦ by
    have hps := L.parts_sum; rw [h0, Multiset.sum_zero] at hps
    have := (Finset.mem_Icc.mp ht).1; omega
  have hP_pos (j : Fin q_B) : 0 < P_B.getD j.val 0 / 2 := by
    have hlt : j.val < P_B.length := (evenTuple_props L ha).1.symm ▸ j.isLt
    rw [List.getD_eq_getElem _ _ hlt]
    rcases (evenTuple_props L ha).2 _ (List.getElem_mem hlt) with ⟨hp, ⟨k, hk⟩⟩; omega
  have hcard_pl : (Finset.univ.filter
      (IsVertexDisjointPlacement (N := N) (sortedPartsFun L))).card =
      (N - (q_B - B_B)).descFactorial (B_B + 1) := by
    rw [card_vertexDisjoint_placements (ls := sortedPartsFun L),
      sortedPartsFun_sum L,
      show N - 1 - t = N - (q_B - B_B) by omega, show L.parts.card = B_B + 1 by omega]
  rw [Finset.sum_congr rfl fun s hs_mem ↦ by
      have hs := (Finset.mem_filter.mp hs_mem).2
      rcases placedVertex_active_spec L ha hs with ⟨hact, hval⟩
      exact transfer_split_embedding_sum (sortedPartsFun Q_A) (sortedPartsFun_pos Q_A)
        (placedVertexEmb L hs) (edgeVertexFromMult (placedEdgeMult L a s)) P_B hact
        (fun j ↦ congrArg (· / 2) (hval j)) hP_pos,
    Finset.sum_const, nsmul_eq_mul, hcard_pl, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ ↦ ?_; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ι _ ↦ ?_
  have hk_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have htr : (((N - (q_B - B_B)).descFactorial (B_B + 1) : ℕ) : ℝ) *
      (((N - 1 - q_B).descFactorial (q_A - k) : ℕ) : ℝ) =
      (((N - (q_A + q_B - k - (q_A + B_B - k))).descFactorial (q_A + B_B - k + 1) : ℕ) : ℝ) := by
    exact_mod_cast transferPlacement_eq N q_A q_B B_B k
      (le_trans hk_le (min_le_left _ _)) (by omega)
  linear_combination generatingFunctional N α 0 *
    (quarticGenIntegral α 0) ^ (-((q_A + q_B - k : ℕ) : ℤ)) *
    ((partitionFactor Q_A : ℝ) * ftableFactor (2 * r) L a) *
    (∏ j : Fin q_B, quarticMoment α ((P_B.getD j.val 0) / 2 +
      ∑ i ∈ Finset.univ.filter (fun i : ↥I ↦ ι i = j), sortedPartsFun Q_A i.val)) *
    (∏ i ∈ Finset.univ.filter (fun i : Fin q_A ↦ i ∉ I),
      quarticMoment α (sortedPartsFun Q_A i)) * htr

/-- **Repeated-entries indexed-position transfer counterexample**: for `Q_A = {1, 1, 1}`
(`P_A = [2, 2, 2]`, `q_A = 3`) and `P_B = [2, 2]` (`q_B = 2`) at `s = 1`, there are `6`
indexed-position transfers `(I, ι)` (versus `2` deduplicated value transfers `1 * 2`), giving
coefficient `6 * (N - 2)(N - 3)(N - 4)` which combines with `Q_A = {2, 1}` (`s = 0`, coeff
`3 * (N - 2)(N - 3)(N - 4)`) to produce the exact total `9 * (N - 2)(N - 3)(N - 4)` in
`(opA N ω ε)^[3] ((opB N)^[2] Z[0])`, whereas `2` deduplicated transfers would give `5`! -/
theorem transfer_repeated_entries_counterexample :
    (∑ I ∈ Finset.powersetCard 1 (Finset.univ : Finset (Fin 3)),
      Fintype.card (↥I ↪ Fin 2)) = 6 ∧
    (∀ (N : ℕ), 5 ≤ N →
      let Q_A : Nat.Partition 3 := Nat.Partition.ofSums 3 {1, 1, 1} rfl
      let Q_A21 : Nat.Partition 3 := Nat.Partition.ofSums 3 {2, 1} rfl
      let L_B : Nat.Partition 1 := Nat.Partition.indiscrete 1
      let a_B : Fin 1 → ℕ := ![2]
      (∑ I ∈ Finset.powersetCard 1 (Finset.univ : Finset (Fin Q_A.parts.card)),
        ∑ _ι : ↥I ↪ Fin (1 + L_B.parts.card),
          ((partitionFactor Q_A : ℝ) * ftableFactor 2 L_B a_B) *
            (((N - (Q_A.parts.card + (1 + L_B.parts.card) - 1 -
              (Q_A.parts.card + (L_B.parts.card - 1) - 1))).descFactorial
              (Q_A.parts.card + (L_B.parts.card - 1) - 1 + 1) : ℕ) : ℝ)) =
        6 * ((N : ℝ) - 2) * ((N : ℝ) - 3) * ((N : ℝ) - 4) ∧
      (∑ I ∈ Finset.powersetCard 0 (Finset.univ : Finset (Fin Q_A21.parts.card)),
        ∑ _ι : ↥I ↪ Fin (1 + L_B.parts.card),
          ((partitionFactor Q_A21 : ℝ) * ftableFactor 2 L_B a_B) *
            (((N - (Q_A21.parts.card + (1 + L_B.parts.card) - 0 -
              (Q_A21.parts.card + (L_B.parts.card - 1) - 0))).descFactorial
              (Q_A21.parts.card + (L_B.parts.card - 1) - 0 + 1) : ℕ) : ℝ)) +
      (∑ I ∈ Finset.powersetCard 1 (Finset.univ : Finset (Fin Q_A.parts.card)),
        ∑ _ι : ↥I ↪ Fin (1 + L_B.parts.card),
          ((partitionFactor Q_A : ℝ) * ftableFactor 2 L_B a_B) *
            (((N - (Q_A.parts.card + (1 + L_B.parts.card) - 1 -
              (Q_A.parts.card + (L_B.parts.card - 1) - 1))).descFactorial
              (Q_A.parts.card + (L_B.parts.card - 1) - 1 + 1) : ℕ) : ℝ)) =
        9 * ((N : ℝ) - 2) * ((N : ℝ) - 3) * ((N : ℝ) - 4)) := by
  have hsum_c (q s m : ℕ) (C : ℝ) :
      ∑ I ∈ Finset.powersetCard s (Finset.univ : Finset (Fin q)), ∑ _ι : ↥I ↪ Fin m, C =
        ((q.choose s * m.descFactorial s : ℕ) : ℝ) * C := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul,
      Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin]
    rw [Finset.sum_congr rfl fun I hI ↦ by rw [(Finset.mem_powersetCard.mp hI).2],
      Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul]
  have h6 : (∑ I ∈ Finset.powersetCard 1 (Finset.univ : Finset (Fin 3)),
      Fintype.card (↥I ↪ Fin 2)) = 6 := by
    simp_rw [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin]
    rw [Finset.sum_congr rfl fun I hI ↦ by rw [(Finset.mem_powersetCard.mp hI).2]]; simp
  refine ⟨h6, fun N hN ↦ ?_⟩
  intro Q_A Q_A21 L_B a_B
  have hQp : Q_A.parts = {1, 1, 1} := by simp [Q_A, Nat.Partition.ofSums, Multiset.filter_eq_self]
  have hQp21 : Q_A21.parts = {2, 1} := by
    simp [Q_A21, Nat.Partition.ofSums, Multiset.filter_eq_self]
  have hLp : L_B.parts = {1} := Nat.Partition.indiscrete_parts (by decide)
  have hQc : Q_A.parts.card = 3 := by rw [hQp]; rfl
  have hQc21 : Q_A21.parts.card = 2 := by rw [hQp21]; rfl
  have hLc : L_B.parts.card = 1 := by rw [hLp]; rfl
  have hFA : partitionFactor Q_A = 1 := by rw [partitionFactor_def, hQp]; decide
  have hFA21 : partitionFactor Q_A21 = 3 := by rw [partitionFactor_def, hQp21]; decide
  have hFB : ftableFactor 2 L_B a_B = 1 := by
    rw [ftableFactor_def, ftableSymmetryFactor_def, hLp, Fin.prod_univ_one]
    simp only [a_B, Matrix.cons_val_zero]; norm_num
  have hdesc : (((N - 2).descFactorial 3 : ℕ) : ℝ) =
      ((N : ℝ) - 2) * ((N : ℝ) - 3) * ((N : ℝ) - 4) := by
    have hdp := (descFactorial_placement_eq_prod_Icc (N := N) (t := 1) (u := 3) (by omega)).1
      (by omega)
    rw [show 1 + 3 - (3 - 1) = 2 by rfl, show 3 - 1 + 1 = 3 by rfl] at hdp
    rw [hdp, show Finset.Icc 2 (1 + 3) = {2, 3, 4} by decide]; simp; ring
  simp only [hsum_c, hQc, hQc21, hLc, hFA, hFA21, hFB, Nat.reduceAdd, Nat.reduceSub]
  rw [hdesc]; norm_num [Nat.descFactorial_succ, Nat.descFactorial_zero]; exact ⟨by ring, by ring⟩

end Papers.arxiv_2406_01454
