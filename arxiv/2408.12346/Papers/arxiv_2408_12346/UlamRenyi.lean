module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Baldi, Esther Anna Corsi, Hykel
   Hosni, "A logical framework for data-driven reasoning", arXiv:2408.12346,
   https://arxiv.org/abs/2408.12346. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Fin
public import Papers.arxiv_2408_12346.Defs

import Mathlib.Tactic.NormNum

/-!
# Ulam-Rényi Consequence for Strong Inference (`arXiv:2408.12346v1`, Section 4.1–4.3)

Ulam-Rényi game for Strong Inference (USI) degrees of rejection, $\mathrm{URJ}$-consequence,
question-and-answer normalizations, worked 6-move USI computations, secret identification,
theory-relative rules, and structural rules `(REF)`, `(AND)`, `(CMO)`, `(CUT)`, `(RMO)`, `(UMO)`,
`(OR)`, and `(MT)` formalized under standard Lean axioms from Section 4.1–4.3 of Paolo Baldi,
Esther Anna Corsi, and Hykel Hosni, *A logical framework for data-driven reasoning*
(`arXiv:2408.12346v1`, <https://arxiv.org/abs/2408.12346>).

## Main declarations

* `Papers.«arxiv-2408.12346».uSingleReject`, `Papers.«arxiv-2408.12346».uRawSum`,
  `Papers.«arxiv-2408.12346».uReject`, `Papers.«arxiv-2408.12346».urjConseq`.
* `Papers.«arxiv-2408.12346».usi_yes_answer_equiv_mod`,
  `Papers.«arxiv-2408.12346».usi_no_answer_equiv_mod`.
* `Papers.«arxiv-2408.12346».uReject_isDegreeOfRejection`,
  `Papers.«arxiv-2408.12346».uReject_isBotInfinite`,
  `Papers.«arxiv-2408.12346».secret_iff_exists_identifying_multiset`.
* `Papers.«arxiv-2408.12346».urj_rwe_mod`, `Papers.«arxiv-2408.12346».urj_lle_mod`,
  `Papers.«arxiv-2408.12346».urj_and_left_mod`, `Papers.«arxiv-2408.12346».urj_and_left_con_mod`.
* `Papers.«arxiv-2408.12346».urj_ref`, `Papers.«arxiv-2408.12346».urj_and`,
  `Papers.«arxiv-2408.12346».urj_cmo`, `Papers.«arxiv-2408.12346».urj_rmo`,
  `Papers.«arxiv-2408.12346».urj_cut`, `Papers.«arxiv-2408.12346».urj_umo`,
  `Papers.«arxiv-2408.12346».urj_or`, `Papers.«arxiv-2408.12346».urj_mt`.

## Source correspondence & errata

* `main.tex` (`\label{ex:ulam}`, `\label{eq:rr}`,
  `\label{infiniteru}`, `\label{eq:degrejulam}`, `\label{genincl}`, `\label{ex:ulam1}`,
  `\label{def:urj}`, `\label{lemma:urj-soundness}`, `\label{soundmr}`, `\label{lemma:vee}`,
  `\label{mt}`).
* Source discrepancies in `arXiv:2408.12346v1`: `\label{genincl}` requires $1 \le m$
  (`exists_uReject_zero_lies_not_isDegreeOfRejection`); $(\mathrm{AND})_l^{\mathrm{con}}$ requires
  $\neg(T(\mathcal{H}) \models \neg(\gamma \land \delta))$ (`exists_urj_not_and_left_con_mod`);
  `(CUT)`, `(OR)`, and `(MT)` require nonemptiness of $\hat{\mathcal{H}}$ on their extended
  premise multisets (`exists_urj_not_cut`, `exists_urj_not_or`, `exists_urj_not_mt`); `(UMO)`
  requires single-hypothesis rejection on $\Delta$ (`exists_urj_not_umo`).
-/

public section

namespace Papers.arxiv_2408_12346

open scoped ENNReal

universe u

section USIDefinitions

variable {α : Type u}

/-- Single-formula temporary rejection degree $r_\delta(H)$ in a USI game. -/
noncomputable def uSingleReject (ℋ : Finset α) (δ : PropForm α) (H : α) : ℝ≥0∞ :=
  @ite ℝ≥0∞ (PropForm.SemanticEntails {partitionTheory ℋ} δ.neg) (Classical.propDecidable _) ⊤
    (@ite ℝ≥0∞ (PropForm.SemanticEntails {partitionTheory ℋ, PropForm.var H} δ.neg)
      (Classical.propDecidable _) 1 0)

lemma uSingleReject_def (ℋ : Finset α) (δ : PropForm α) (H : α) :
    uSingleReject ℋ δ H =
      @ite ℝ≥0∞ (PropForm.SemanticEntails {partitionTheory ℋ} δ.neg) (Classical.propDecidable _) ⊤
        (@ite ℝ≥0∞ (PropForm.SemanticEntails {partitionTheory ℋ, PropForm.var H} δ.neg)
          (Classical.propDecidable _) 1 0) := by rfl

theorem uSingleReject_eq_top_iff {ℋ : Finset α} {δ : PropForm α} {H : α} :
    uSingleReject ℋ δ H = ⊤ ↔ PropForm.SemanticEntails {partitionTheory ℋ} δ.neg := by
  rw [uSingleReject_def]
  by_cases h₁ : PropForm.SemanticEntails {partitionTheory ℋ} δ.neg
  · simp only [h₁, ↓reduceIte]
  · simp only [h₁, ↓reduceIte, iff_false]; split_ifs <;> simp

theorem uSingleReject_ne_top_iff {ℋ : Finset α} {δ : PropForm α} {H : α} :
    uSingleReject ℋ δ H ≠ ⊤ ↔ ¬ PropForm.SemanticEntails {partitionTheory ℋ} δ.neg :=
  uSingleReject_eq_top_iff.not

theorem uSingleReject_eq_one_of_entails_neg {ℋ : Finset α} {δ : PropForm α} {H : α}
    (hnot : ¬ PropForm.SemanticEntails {partitionTheory ℋ} δ.neg)
    (hH : PropForm.SemanticEntails {partitionTheory ℋ, PropForm.var H} δ.neg) :
    uSingleReject ℋ δ H = 1 := by rw [uSingleReject_def]; simp only [hnot, hH, ↓reduceIte]

theorem uSingleReject_eq_zero_of_not_entails_neg {ℋ : Finset α} {δ : PropForm α} {H : α}
    (hnot : ¬ PropForm.SemanticEntails {partitionTheory ℋ} δ.neg)
    (hH : ¬ PropForm.SemanticEntails {partitionTheory ℋ, PropForm.var H} δ.neg) :
    uSingleReject ℋ δ H = 0 := by rw [uSingleReject_def]; simp only [hnot, hH, ↓reduceIte]

theorem uSingleReject_eq_zero_of_entails {ℋ : Finset α} {δ : PropForm α} {H : α}
    (hH : H ∈ ℋ) (hent : PropForm.SemanticEntails {partitionTheory ℋ, PropForm.var H} δ) :
    uSingleReject ℋ δ H = 0 :=
  uSingleReject_eq_zero_of_not_entails_neg (not_entails_neg_of_entails hH hent) fun hneg ↦
    not_entails_of_entails_neg hH (entails_neg_swap.mp hneg) hent

theorem uSingleReject_le_one_of_ne_top {ℋ : Finset α} {δ : PropForm α} {H : α}
    (hne : uSingleReject ℋ δ H ≠ ⊤) : uSingleReject ℋ δ H ≤ 1 := by
  rw [uSingleReject_def]; simp only [uSingleReject_ne_top_iff.mp hne, ↓reduceIte]
  split_ifs <;> simp

private theorem entails_theory_insert_var {T φ : PropForm α} {H : α}
    (h : PropForm.SemanticEntails {T} φ) : PropForm.SemanticEntails {T, PropForm.var H} φ := by
  rw [PropForm.semanticEntails_iff] at h ⊢; intro v hv
  exact h v (PropForm.satisfiesTheory_iff.mpr fun ψ hψ ↦
    (Set.mem_singleton_iff.mp hψ) ▸ (PropForm.satisfiesTheory_iff.mp hv) T (Set.mem_insert _ _))

/-- Single-formula USI rejection of a disjunction is the minimum of the disjuncts' rejections. -/
theorem uSingleReject_or (ℋ : Finset α) (γ δ : PropForm α) (H : α) :
    uSingleReject ℋ (γ.or δ) H = min (uSingleReject ℋ γ H) (uSingleReject ℋ δ H) := by
  have hor : ∀ Γ : Set (PropForm α), PropForm.SemanticEntails Γ (γ.or δ).neg ↔
      PropForm.SemanticEntails Γ γ.neg ∧ PropForm.SemanticEntails Γ δ.neg := fun Γ ↦ by
    simp only [PropForm.semanticEntails_iff, PropForm.eval_neg, PropForm.eval_or, Bool.not_or,
      Bool.and_eq_true]
    exact ⟨fun h ↦ ⟨fun v hv ↦ (h v hv).1, fun v hv ↦ (h v hv).2⟩,
      fun ⟨h₁, h₂⟩ v hv ↦ ⟨h₁ v hv, h₂ v hv⟩⟩
  by_cases hp₁ : PropForm.SemanticEntails {partitionTheory ℋ} γ.neg <;>
    by_cases hp₂ : PropForm.SemanticEntails {partitionTheory ℋ} δ.neg
  · rw [uSingleReject_eq_top_iff.mpr ((hor _).mpr ⟨hp₁, hp₂⟩),
      uSingleReject_eq_top_iff.mpr hp₁, uSingleReject_eq_top_iff.mpr hp₂, min_self]
  · have hnor : ¬ PropForm.SemanticEntails {partitionTheory ℋ} (γ.or δ).neg :=
      fun h ↦ hp₂ ((hor _).mp h).2
    rw [uSingleReject_eq_top_iff.mpr hp₁, min_eq_right le_top]
    by_cases hq₂ : PropForm.SemanticEntails {partitionTheory ℋ, PropForm.var H} δ.neg
    · rw [uSingleReject_eq_one_of_entails_neg hnor
          ((hor _).mpr ⟨entails_theory_insert_var hp₁, hq₂⟩),
        uSingleReject_eq_one_of_entails_neg hp₂ hq₂]
    · rw [uSingleReject_eq_zero_of_not_entails_neg hnor (fun h ↦ hq₂ ((hor _).mp h).2),
        uSingleReject_eq_zero_of_not_entails_neg hp₂ hq₂]
  · have hnor : ¬ PropForm.SemanticEntails {partitionTheory ℋ} (γ.or δ).neg :=
      fun h ↦ hp₁ ((hor _).mp h).1
    rw [uSingleReject_eq_top_iff.mpr hp₂, min_eq_left le_top]
    by_cases hq₁ : PropForm.SemanticEntails {partitionTheory ℋ, PropForm.var H} γ.neg
    · rw [uSingleReject_eq_one_of_entails_neg hnor
          ((hor _).mpr ⟨hq₁, entails_theory_insert_var hp₂⟩),
        uSingleReject_eq_one_of_entails_neg hp₁ hq₁]
    · rw [uSingleReject_eq_zero_of_not_entails_neg hnor (fun h ↦ hq₁ ((hor _).mp h).1),
        uSingleReject_eq_zero_of_not_entails_neg hp₁ hq₁]
  · have hnor : ¬ PropForm.SemanticEntails {partitionTheory ℋ} (γ.or δ).neg :=
      fun h ↦ hp₁ ((hor _).mp h).1
    by_cases hq₁ : PropForm.SemanticEntails {partitionTheory ℋ, PropForm.var H} γ.neg <;>
      by_cases hq₂ : PropForm.SemanticEntails {partitionTheory ℋ, PropForm.var H} δ.neg
    · rw [uSingleReject_eq_one_of_entails_neg hnor ((hor _).mpr ⟨hq₁, hq₂⟩),
        uSingleReject_eq_one_of_entails_neg hp₁ hq₁,
        uSingleReject_eq_one_of_entails_neg hp₂ hq₂, min_self]
    · rw [uSingleReject_eq_zero_of_not_entails_neg hnor (fun h ↦ hq₂ ((hor _).mp h).2),
        uSingleReject_eq_one_of_entails_neg hp₁ hq₁,
        uSingleReject_eq_zero_of_not_entails_neg hp₂ hq₂]; simp
    · rw [uSingleReject_eq_zero_of_not_entails_neg hnor (fun h ↦ hq₁ ((hor _).mp h).1),
        uSingleReject_eq_zero_of_not_entails_neg hp₁ hq₁,
        uSingleReject_eq_one_of_entails_neg hp₂ hq₂]; simp
    · rw [uSingleReject_eq_zero_of_not_entails_neg hnor (fun h ↦ hq₁ ((hor _).mp h).1),
        uSingleReject_eq_zero_of_not_entails_neg hp₁ hq₁,
        uSingleReject_eq_zero_of_not_entails_neg hp₂ hq₂, min_self]

/-- Raw additive sum $\sum_{\delta \in \Delta} r_\delta(H)$ of single-formula USI rejections. -/
noncomputable def uRawSum (ℋ : Finset α) (Δ : Multiset (PropForm α)) (H : α) : ℝ≥0∞ :=
  (Δ.map fun δ ↦ uSingleReject ℋ δ H).sum

lemma uRawSum_def (ℋ : Finset α) (Δ : Multiset (PropForm α)) (H : α) :
    uRawSum ℋ Δ H = (Δ.map fun δ ↦ uSingleReject ℋ δ H).sum := by rfl

@[simp, grind =] theorem uRawSum_zero (ℋ : Finset α) (H : α) : uRawSum ℋ 0 H = 0 := by
  simp [uRawSum_def]

@[simp, grind =] theorem uRawSum_singleton (ℋ : Finset α) (δ : PropForm α) (H : α) :
    uRawSum ℋ {δ} H = uSingleReject ℋ δ H := by simp [uRawSum_def]

theorem uRawSum_add (ℋ : Finset α) (Δ₁ Δ₂ : Multiset (PropForm α)) (H : α) :
    uRawSum ℋ (Δ₁ + Δ₂) H = uRawSum ℋ Δ₁ H + uRawSum ℋ Δ₂ H := by simp [uRawSum_def]

@[simp, grind =] theorem uRawSum_cons (ℋ : Finset α) (δ : PropForm α)
    (Δ : Multiset (PropForm α)) (H : α) :
    uRawSum ℋ (δ ::ₘ Δ) H = uSingleReject ℋ δ H + uRawSum ℋ Δ H := by simp [uRawSum_def]

theorem uRawSum_replicate (ℋ : Finset α) (k : ℕ) (δ : PropForm α) (H : α) :
    uRawSum ℋ (Multiset.replicate k δ) H = k • uSingleReject ℋ δ H := by simp [uRawSum_def]

theorem uRawSum_mono {ℋ : Finset α} {Δ₁ Δ₂ : Multiset (PropForm α)} (hle : Δ₁ ≤ Δ₂) (H : α) :
    uRawSum ℋ Δ₁ H ≤ uRawSum ℋ Δ₂ H := by
  obtain ⟨Γ, rfl⟩ := Multiset.le_iff_exists_add.mp hle; rw [uRawSum_add]; exact le_self_add

theorem uRawSum_erase [DecidableEq α] (ℋ : Finset α) {Δ : Multiset (PropForm α)} {δ : PropForm α}
    (hδ : δ ∈ Δ) (H : α) :
    uSingleReject ℋ δ H + uRawSum ℋ (Δ.erase δ) H = uRawSum ℋ Δ H := by
  conv_rhs => rw [← Multiset.cons_erase hδ, uRawSum_cons]

theorem uSingleReject_ne_top_of_mem_of_uRawSum_ne_top {ℋ : Finset α}
    {Δ : Multiset (PropForm α)} {δ : PropForm α} {H : α}
    (hδ : δ ∈ Δ) (hfin : uRawSum ℋ Δ H ≠ ⊤) : uSingleReject ℋ δ H ≠ ⊤ := fun htop ↦ by
  classical
  exact hfin (by rw [← Multiset.cons_erase hδ, uRawSum_cons, htop, top_add])

/-- When no formula in `Δ` is refuted by `partitionTheory ℋ`, `uRawSum ℋ Δ H` equals the count of
formulas in `Δ` entailing `¬H` modulo `partitionTheory ℋ`. -/
theorem uRawSum_eq_card_filter_of_not_entails_neg {ℋ : Finset α} {Δ : Multiset (PropForm α)}
    (hcons : ∀ δ ∈ Δ, ¬ PropForm.SemanticEntails {partitionTheory ℋ} δ.neg) (H : α) :
    uRawSum ℋ Δ H =
      ((@Multiset.filter (PropForm α)
        (fun δ ↦ PropForm.SemanticEntails {partitionTheory ℋ, PropForm.var H} δ.neg)
        (Classical.decPred _) Δ).card : ℝ≥0∞) := by
  induction Δ using Multiset.induction_on with
  | empty => simp
  | cons δ Δ ih =>
    have hδ := hcons δ (Multiset.mem_cons_self δ Δ)
    rw [uRawSum_cons, ih fun ψ hψ ↦ hcons ψ (Multiset.mem_cons_of_mem hψ)]
    by_cases hH : PropForm.SemanticEntails {partitionTheory ℋ, PropForm.var H} δ.neg
    · rw [@Multiset.filter_cons_of_pos (PropForm α)
          (fun δ ↦ PropForm.SemanticEntails {partitionTheory ℋ, PropForm.var H} δ.neg)
          (Classical.decPred _) _ Δ hH,
        Multiset.card_cons, Nat.cast_add, Nat.cast_one,
        uSingleReject_eq_one_of_entails_neg hδ hH, add_comm]
    · rw [@Multiset.filter_cons_of_neg (PropForm α)
          (fun δ ↦ PropForm.SemanticEntails {partitionTheory ℋ, PropForm.var H} δ.neg)
          (Classical.decPred _) _ Δ hH,
        uSingleReject_eq_zero_of_not_entails_neg hδ hH, zero_add]

/-- USI multiset degree of rejection $r_\Delta(H)$ with secret `sStar` and lie bound `m : ℕ`. -/
noncomputable def uReject (ℋ : Finset α) (sStar : α) (m : ℕ)
    (Δ : Multiset (PropForm α)) (H : α) : ℝ≥0∞ :=
  @ite ℝ≥0∞ ((H ∈ ℋ ∧ (m : ℝ≥0∞) < uRawSum ℋ Δ sStar) ∨
      (H ≠ sStar ∧ (m : ℝ≥0∞) < uRawSum ℋ Δ H))
    (Classical.propDecidable _) ⊤ (uRawSum ℋ Δ H)

lemma uReject_def (ℋ : Finset α) (sStar : α) (m : ℕ) (Δ : Multiset (PropForm α)) (H : α) :
    uReject ℋ sStar m Δ H =
      @ite ℝ≥0∞ ((H ∈ ℋ ∧ (m : ℝ≥0∞) < uRawSum ℋ Δ sStar) ∨
          (H ≠ sStar ∧ (m : ℝ≥0∞) < uRawSum ℋ Δ H))
        (Classical.propDecidable _) ⊤ (uRawSum ℋ Δ H) := by rfl

/-- For `H ∈ ℋ`, `uReject ℋ sStar m Δ H` equals `⊤` iff `sStar` or `H` exceeds `m` raw
rejections, and equals `uRawSum ℋ Δ H` otherwise. -/
theorem uReject_eq_ite_or {ℋ : Finset α} {sStar : α} {m : ℕ}
    {Δ : Multiset (PropForm α)} {H : α} (hH : H ∈ ℋ) :
    uReject ℋ sStar m Δ H =
      if (m : ℝ≥0∞) < uRawSum ℋ Δ sStar ∨ (m : ℝ≥0∞) < uRawSum ℋ Δ H then ⊤
      else uRawSum ℋ Δ H := by
  classical
  rw [uReject_def]
  by_cases hs : (m : ℝ≥0∞) < uRawSum ℋ Δ sStar
  · simp [hH, hs]
  · by_cases heq : H = sStar
    · subst heq; simp [hs]
    · simp [hH, hs, heq]

/-- Whenever `H ∈ ℋ` and `uReject ℋ sStar m Δ H ≠ ⊤`, both `sStar` and `H` have raw rejection at
most `m` and `uReject ℋ sStar m Δ H = uRawSum ℋ Δ H`. -/
theorem uReject_eq_uRawSum_of_ne_top {ℋ : Finset α} {sStar : α} {m : ℕ}
    {Δ : Multiset (PropForm α)} {H : α} (hH : H ∈ ℋ) (hne : uReject ℋ sStar m Δ H ≠ ⊤) :
    uRawSum ℋ Δ sStar ≤ m ∧ uRawSum ℋ Δ H ≤ m ∧ uReject ℋ sStar m Δ H = uRawSum ℋ Δ H := by
  rw [uReject_eq_ite_or hH] at hne ⊢
  by_cases hor : (m : ℝ≥0∞) < uRawSum ℋ Δ sStar ∨ (m : ℝ≥0∞) < uRawSum ℋ Δ H
  · simp [hor] at hne
  · push Not at hor; exact ⟨hor.1, hor.2, by simp [not_lt.mpr hor.1, not_lt.mpr hor.2]⟩

theorem uReject_ne_top_iff {ℋ : Finset α} {sStar : α} {m : ℕ}
    {Δ : Multiset (PropForm α)} {H : α} (hH : H ∈ ℋ) :
    uReject ℋ sStar m Δ H ≠ ⊤ ↔ uRawSum ℋ Δ sStar ≤ m ∧ uRawSum ℋ Δ H ≤ m := by
  refine ⟨fun h ↦ ⟨(uReject_eq_uRawSum_of_ne_top hH h).1,
    (uReject_eq_uRawSum_of_ne_top hH h).2.1⟩, fun ⟨hs, hHm⟩ ↦ ?_⟩
  rw [uReject_eq_ite_or hH, ite_eq_right_iff.mpr]
  · exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top m) hHm
  · exact fun h ↦ h.elim (absurd · (not_lt.mpr hs)) (absurd · (not_lt.mpr hHm))

theorem uReject_eq_uRawSum_of_le {ℋ : Finset α} {sStar : α} {m : ℕ}
    {Δ : Multiset (PropForm α)} {H : α} (hH : H ∈ ℋ)
    (hs : uRawSum ℋ Δ sStar ≤ m) (hHm : uRawSum ℋ Δ H ≤ m) :
    uReject ℋ sStar m Δ H = uRawSum ℋ Δ H :=
  (uReject_eq_uRawSum_of_ne_top hH ((uReject_ne_top_iff hH).mpr ⟨hs, hHm⟩)).2.2

theorem uReject_ne_top_mono {ℋ : Finset α} {sStar : α} {m : ℕ}
    {Δ₁ Δ₂ : Multiset (PropForm α)} {H : α} (hH : H ∈ ℋ) (hle : Δ₁ ≤ Δ₂)
    (hfin : uReject ℋ sStar m Δ₂ H ≠ ⊤) : uReject ℋ sStar m Δ₁ H ≠ ⊤ := by
  rw [uReject_ne_top_iff hH] at hfin ⊢
  exact ⟨(uRawSum_mono hle sStar).trans hfin.1, (uRawSum_mono hle H).trans hfin.2⟩

private theorem mem_maxh_uReject_of_le {ℋ : Finset α} {sStar : α} {m : ℕ}
    {Δ : Multiset (PropForm α)} {H : α} (hH : H ∈ ℋ)
    (hsm : uRawSum ℋ Δ sStar ≤ m) (hHm : uRawSum ℋ Δ H ≤ m)
    (hmin : ∀ K ∈ ℋ, uRawSum ℋ Δ K ≤ m → uRawSum ℋ Δ H ≤ uRawSum ℋ Δ K) :
    H ∈ maxh ℋ (uReject ℋ sStar m) Δ := by
  refine mem_maxh_iff.mpr ⟨hH, (uReject_ne_top_iff hH).mpr ⟨hsm, hHm⟩, fun K hK hKf ↦ ?_⟩
  obtain ⟨_, hKm, heqK⟩ := uReject_eq_uRawSum_of_ne_top hK hKf
  rw [uReject_eq_uRawSum_of_le hH hsm hHm, heqK]; exact hmin K hK hKm

private theorem uRawSum_le_of_mem_maxh {ℋ : Finset α} {sStar : α} {m : ℕ}
    {Δ : Multiset (PropForm α)} {H K : α}
    (hH : H ∈ maxh ℋ (uReject ℋ sStar m) Δ) (hK : K ∈ ℋ) (hKm : uRawSum ℋ Δ K ≤ m) :
    uRawSum ℋ Δ H ≤ uRawSum ℋ Δ K := by
  obtain ⟨hHℋ, hfin, hmin⟩ := mem_maxh_iff.mp hH
  obtain ⟨hsm, hHm, _⟩ := uReject_eq_uRawSum_of_ne_top hHℋ hfin
  simpa [uReject_eq_uRawSum_of_le hHℋ hsm hHm, uReject_eq_uRawSum_of_le hK hsm hKm] using
    hmin K hK ((uReject_ne_top_iff hK).mpr ⟨hsm, hKm⟩)

/-- When `sStar ∈ ℋ`, `maxh ℋ (uReject ℋ sStar m) Δ` is nonempty iff `uRawSum ℋ Δ sStar ≤ m`. -/
theorem maxh_uReject_nonempty_iff {ℋ : Finset α} {sStar : α} {m : ℕ}
    {Δ : Multiset (PropForm α)} (hs : sStar ∈ ℋ) :
    (maxh ℋ (uReject ℋ sStar m) Δ).Nonempty ↔ uRawSum ℋ Δ sStar ≤ m :=
  ⟨fun ⟨_, hH⟩ ↦ (uReject_ne_top_iff (mem_maxh_iff.mp hH).1).mp (mem_maxh_iff.mp hH).2.1 |>.1,
    fun hsm ↦ exists_mem_maxh_of_finHyp_nonempty
      ⟨sStar, mem_finHyp_iff.mpr ⟨hs, (uReject_ne_top_iff hs).mpr ⟨hsm, hsm⟩⟩⟩⟩

/-- When `sStar ∈ ℋ`, `H ∈ maxh ℋ (uReject ℋ sStar m) Δ` iff `H ∈ ℋ`, `uRawSum ℋ Δ sStar ≤ m`,
and `H` minimizes `uRawSum ℋ Δ` across `ℋ`. -/
theorem mem_maxh_uReject_iff {ℋ : Finset α} {sStar : α} {m : ℕ}
    {Δ : Multiset (PropForm α)} {H : α} (hs : sStar ∈ ℋ) :
    H ∈ maxh ℋ (uReject ℋ sStar m) Δ ↔
      H ∈ ℋ ∧ uRawSum ℋ Δ sStar ≤ m ∧ ∀ H' ∈ ℋ, uRawSum ℋ Δ H ≤ uRawSum ℋ Δ H' := by
  refine ⟨fun hmem ↦ ?_, fun ⟨hH, hsm, hmin⟩ ↦
    mem_maxh_uReject_of_le hH hsm ((hmin sStar hs).trans hsm) fun K hK _ ↦ hmin K hK⟩
  obtain ⟨hH, hfin, _⟩ := mem_maxh_iff.mp hmem
  obtain ⟨hsm, hHm, _⟩ := uReject_eq_uRawSum_of_ne_top hH hfin
  refine ⟨hH, hsm, fun H' hH' ↦ ?_⟩
  by_cases hH'm : uRawSum ℋ Δ H' ≤ m
  · exact uRawSum_le_of_mem_maxh hmem hH' hH'm
  · exact hHm.trans (le_of_lt (not_le.mp hH'm))

/-- USI consequence relation $\Delta \mid\hspace{-2.4pt}\sim_{\mathrm{URJ}} \varphi$: blueprint
RJ-consequence instantiated with `uReject ℋ sStar m`. -/
def urjConseq (ℋ : Finset α) (sStar : α) (m : ℕ)
    (Δ : Multiset (PropForm α)) (φ : PropForm α) : Prop :=
  rjConseq ℋ (uReject ℋ sStar m) Δ φ

lemma urjConseq_def (ℋ : Finset α) (sStar : α) (m : ℕ)
    (Δ : Multiset (PropForm α)) (φ : PropForm α) :
    urjConseq ℋ sStar m Δ φ = rjConseq ℋ (uReject ℋ sStar m) Δ φ := by rfl

@[simp, grind =] theorem urjConseq_iff {ℋ : Finset α} {sStar : α} {m : ℕ}
    {Δ : Multiset (PropForm α)} {φ : PropForm α} :
    urjConseq ℋ sStar m Δ φ ↔
      ∀ H ∈ maxh ℋ (uReject ℋ sStar m) Δ,
        PropForm.SemanticEntails {partitionTheory ℋ, PropForm.var H} φ := by
  rw [urjConseq_def, rjConseq_iff]

theorem urjConseq_of_maxh_eq_empty {ℋ : Finset α} {sStar : α} {m : ℕ}
    {Δ : Multiset (PropForm α)} (h : maxh ℋ (uReject ℋ sStar m) Δ = ∅) (φ : PropForm α) :
    urjConseq ℋ sStar m Δ φ := by rw [urjConseq_def]; exact rjConseq_of_maxh_eq_empty h φ

end USIDefinitions

section QuestionAnswerNormalizations

variable {α : Type u} [DecidableEq α]

/-- Modulo `partitionTheory ℋ`, a positive USI answer $\bigvee_{H \in D} H$ (`D ⊆ ℋ`) is
semantically equivalent to $\bigwedge_{H \in \mathcal{H} \setminus D} \neg H$. -/
theorem usi_yes_answer_equiv_mod {ℋ D : Finset α} (hD : D ⊆ ℋ) :
    PropForm.SemanticEntails
        {partitionTheory ℋ, disjList (D.1.toList.map PropForm.var)}
        (conjList ((ℋ \ D).1.toList.map fun H ↦ (PropForm.var H).neg)) ∧
      PropForm.SemanticEntails
        {partitionTheory ℋ, conjList ((ℋ \ D).1.toList.map fun H ↦ (PropForm.var H).neg)}
        (disjList (D.1.toList.map PropForm.var)) := by
  have heval : ∀ v : α → Bool, (partitionTheory ℋ).eval v = true →
      ((disjList (D.1.toList.map PropForm.var)).eval v = true ↔
        (conjList ((ℋ \ D).1.toList.map fun H ↦ (PropForm.var H).neg)).eval v = true) := by
    intro v hvT; obtain ⟨H₀, ⟨hH₀, hv₀⟩, huniq⟩ := (eval_partitionTheory_iff ℋ v).mp hvT
    simp only [eval_disjList_iff, eval_conjList_iff, List.mem_map, Multiset.mem_toList]
    refine ⟨?_, fun hconj ↦ ⟨PropForm.var H₀, ⟨H₀, by_contra fun hnot ↦ ?_, rfl⟩, hv₀⟩⟩
    · rintro ⟨_, ⟨H, hHD, rfl⟩, hvH⟩ _ ⟨K, hKsdiff, rfl⟩
      rw [PropForm.eval_neg, PropForm.eval_var, Bool.not_eq_true']
      cases hvK : v K
      · rfl
      · exact False.elim ((Finset.mem_sdiff.mp hKsdiff).2
          ((huniq K ⟨(Finset.mem_sdiff.mp hKsdiff).1, hvK⟩) ▸ (huniq H ⟨hD hHD, hvH⟩) ▸ hHD))
    · have hn := hconj (PropForm.var H₀).neg ⟨H₀, Finset.mem_sdiff.mpr ⟨hH₀, hnot⟩, rfl⟩
      rw [PropForm.eval_neg, PropForm.eval_var, hv₀] at hn; cases hn
  constructor <;> rw [PropForm.semanticEntails_iff] <;> intro v hv <;>
    rw [PropForm.satisfiesTheory_iff] at hv
  · exact (heval v (hv _ (Set.mem_insert _ _))).mp
      (hv _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  · exact (heval v (hv _ (Set.mem_insert _ _))).mpr
      (hv _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

/-- Modulo `partitionTheory ℋ`, a negative USI answer $\bigvee_{H \in \mathcal{H} \setminus D} H$
(`D ⊆ ℋ`) is semantically equivalent to $\bigwedge_{H \in D} \neg H$. -/
theorem usi_no_answer_equiv_mod {ℋ D : Finset α} (hD : D ⊆ ℋ) :
    PropForm.SemanticEntails
        {partitionTheory ℋ, disjList ((ℋ \ D).1.toList.map PropForm.var)}
        (conjList (D.1.toList.map fun H ↦ (PropForm.var H).neg)) ∧
      PropForm.SemanticEntails
        {partitionTheory ℋ, conjList (D.1.toList.map fun H ↦ (PropForm.var H).neg)}
        (disjList ((ℋ \ D).1.toList.map PropForm.var)) := by
  simpa [sdiff_sdiff_eq_self hD] using
    usi_yes_answer_equiv_mod (Finset.sdiff_subset (s := ℋ) (t := D))

end QuestionAnswerNormalizations

section FiniteDecisionHelpers

private theorem entails_univ_hyp_iff {α : Type u} [Fintype α] [DecidableEq α]
    (H : α) (φ : PropForm α) :
    PropForm.SemanticEntails {partitionTheory Finset.univ, PropForm.var H} φ ↔
      φ.eval (fun a ↦ decide (a = H)) = true := by
  rw [t_entails_iff_eval_hypValuation (Finset.mem_univ H)
    (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _))]
  have heq : hypValuation H = fun a ↦ decide (a = H) := funext fun a ↦ by
    rw [Bool.eq_iff_iff, hypValuation_apply_eq_true_iff, decide_eq_true_iff]
  rw [heq]

private theorem entails_univ_iff {α : Type u} [Fintype α] [DecidableEq α] (φ : PropForm α) :
    PropForm.SemanticEntails {partitionTheory Finset.univ} φ ↔
      ∀ H : α, φ.eval (fun a ↦ decide (a = H)) = true := by
  rw [t_entails_iff_forall_hyp]
  exact ⟨fun h H ↦ (entails_univ_hyp_iff H φ).mp (h H (Finset.mem_univ H)),
    fun h H _ ↦ (entails_univ_hyp_iff H φ).mpr (h H)⟩

private def uRawFin {α : Type u} [DecidableEq α] (L : List (PropForm α)) (H : α) : ℕ :=
  (L.map fun δ ↦ if δ.neg.eval (fun a ↦ decide (a = H)) = true then 1 else 0).sum

private theorem uRawSum_univ_of_sat {α : Type u} [Fintype α] [DecidableEq α]
    {L : List (PropForm α)}
    (hsat : ∀ δ ∈ L, ∃ K : α, δ.eval (fun a ↦ decide (a = K)) = true) (H : α) :
    uRawSum Finset.univ (↑L : Multiset (PropForm α)) H = (uRawFin L H : ℝ≥0∞) := by
  induction L with
  | nil => simp [uRawFin]
  | cons δ L ih =>
    have hnot : ¬ PropForm.SemanticEntails {partitionTheory Finset.univ} δ.neg := by
      rw [entails_univ_iff]; rintro hall; obtain ⟨K, hK⟩ := hsat δ List.mem_cons_self
      have hKn := hall K; rw [PropForm.eval_neg, hK] at hKn; cases hKn
    have h1 : uSingleReject Finset.univ δ H =
        ((if δ.neg.eval (fun a ↦ decide (a = H)) = true then 1 else 0 : ℕ) : ℝ≥0∞) := by
      rw [uSingleReject_def]; simp only [hnot, ↓reduceIte, entails_univ_hyp_iff]
      split_ifs <;> simp
    rw [← Multiset.cons_coe, uRawSum_cons, uRawFin, List.map_cons, List.sum_cons, Nat.cast_add,
      h1, ih fun ψ hψ ↦ hsat ψ (List.mem_cons_of_mem δ hψ)]; rfl

private theorem maxh_univ_of_sat {α : Type u} [Fintype α] [DecidableEq α]
    (sStar : α) (m : ℕ) {L : List (PropForm α)}
    (hsat : ∀ δ ∈ L, ∃ K : α, δ.eval (fun a ↦ decide (a = K)) = true) :
    maxh Finset.univ (uReject Finset.univ sStar m) (↑L : Multiset (PropForm α)) =
      if uRawFin L sStar ≤ m then
        Finset.univ.filter (fun H ↦ ∀ H' : α, uRawFin L H ≤ uRawFin L H')
      else ∅ := by
  ext H; rw [mem_maxh_uReject_iff (Finset.mem_univ sStar)]
  simp only [Finset.mem_univ, true_and, uRawSum_univ_of_sat hsat, Nat.cast_le]
  split_ifs with hsm <;> simp [hsm]

private theorem urj_fin_iff {n : ℕ} (sStar : Fin n) (m : ℕ)
    (L : List (PropForm (Fin n))) (φ : PropForm (Fin n))
    (hsat : ∀ δ ∈ L, ∃ K : Fin n, δ.eval (fun a ↦ decide (a = K)) = true) :
    urjConseq Finset.univ sStar m (↑L) φ ↔
      (uRawFin L sStar ≤ m →
        ∀ H : Fin n, (∀ H' : Fin n, uRawFin L H ≤ uRawFin L H') →
          φ.eval (fun a ↦ decide (a = H)) = true) := by
  rw [urjConseq_iff, maxh_univ_of_sat sStar m hsat]
  split_ifs with hsm
  · simp only [hsm, true_implies, Finset.mem_filter, Finset.mem_univ, true_and,
      entails_univ_hyp_iff]
  · simp [hsm]

end FiniteDecisionHelpers

section DegreeOfRejectionAndWorkedUSI

variable {α : Type u}

/-- Counterexample at `m = 0`: on `ℋ = {0, 1} : Finset (Fin 2)` (`sStar = 0`), `{.var 1}`
satisfies `{partitionTheory ℋ, .var 1} ⊨ .var 1` yet `uReject ℋ 0 0 {.var 1} 1 = ⊤`. -/
theorem exists_uReject_zero_lies_not_isDegreeOfRejection :
    let ℋ : Finset (Fin 2) := {0, 1}
    InLang (↑ℋ : Set (Fin 2)) (.var 1) ∧
      PropForm.SemanticEntails {partitionTheory ℋ, PropForm.var 1} (.var 1) ∧
      uReject ℋ 0 0 {PropForm.var 1} 1 = ⊤ ∧
      ¬ IsDegreeOfRejection ℋ ℋ (uReject ℋ 0 0) := by
  dsimp only; rw [show ({0, 1} : Finset (Fin 2)) = Finset.univ by decide]
  have hin : InLang (↑(Finset.univ : Finset (Fin 2)) : Set (Fin 2)) (.var 1) :=
    inLang_var (Finset.mem_univ 1)
  have hent : PropForm.SemanticEntails
      {partitionTheory (Finset.univ : Finset (Fin 2)), PropForm.var 1} (.var 1) := by
    rw [entails_univ_hyp_iff]; decide
  have hraw0 : uRawSum (Finset.univ : Finset (Fin 2)) {PropForm.var 1} 0 = 1 := by
    simpa [uRawFin] using uRawSum_univ_of_sat (α := Fin 2) (L := [PropForm.var 1]) (by decide) 0
  have htop : uReject (Finset.univ : Finset (Fin 2)) 0 0 {PropForm.var 1} 1 = ⊤ := by
    rw [uReject_eq_ite_or (Finset.mem_univ 1), hraw0]; simp
  refine ⟨hin, hent, htop, fun hdeg ↦ ENNReal.top_ne_zero ?_⟩
  rw [← htop]; exact hdeg.zero_of_entails hin 1 (Finset.mem_univ 1) hent

/-- When `1 ≤ m` and `H ∈ ℋ`, singleton USI rejection coincides with `uSingleReject`. -/
theorem uReject_singleton_eq_uSingleReject {ℋ : Finset α} {sStar : α} {m : ℕ}
    (hm : 1 ≤ m) (δ : PropForm α) {H : α} (hH : H ∈ ℋ) :
    uReject ℋ sStar m {δ} H = uSingleReject ℋ δ H := by
  rw [uReject_eq_ite_or hH, uRawSum_singleton, uRawSum_singleton]
  by_cases hbot : PropForm.SemanticEntails {partitionTheory ℋ} δ.neg
  · simp [uSingleReject_eq_top_iff.mpr hbot, ENNReal.natCast_lt_top]
  · have hm1 : (1 : ℝ≥0∞) ≤ m := by exact_mod_cast hm
    have hles := (uSingleReject_le_one_of_ne_top
      (uSingleReject_ne_top_iff (H := sStar) |>.mpr hbot)).trans hm1
    have hleH := (uSingleReject_le_one_of_ne_top
      (uSingleReject_ne_top_iff (H := H) |>.mpr hbot)).trans hm1
    simp [not_lt.mpr hles, not_lt.mpr hleH]

/-- For `1 ≤ m`, `uReject ℋ sStar m` satisfies `IsDegreeOfRejection ℋ ℋ`. -/
theorem uReject_isDegreeOfRejection {ℋ : Finset α} (sStar : α) {m : ℕ} (hm : 1 ≤ m) :
    IsDegreeOfRejection ℋ ℋ (uReject ℋ sStar m) where
  antitone_mod := fun {γ δ} _ _ hγδ H hH ↦ by
    rw [uReject_singleton_eq_uSingleReject hm γ hH, uReject_singleton_eq_uSingleReject hm δ hH]
    by_cases hγbot : PropForm.SemanticEntails {partitionTheory ℋ} γ.neg
    · rw [uSingleReject_eq_top_iff.mpr hγbot]; exact le_top
    · have hδbot := fun h ↦ hγbot (entails_neg_of_entails hγδ h)
      by_cases hδH : PropForm.SemanticEntails {partitionTheory ℋ, PropForm.var H} δ.neg
      · rw [uSingleReject_eq_one_of_entails_neg hγbot
            (entails_neg_swap.mpr (entails_trans_theory hγδ (entails_neg_swap.mp hδH))),
          uSingleReject_eq_one_of_entails_neg hδbot hδH]
      · rw [uSingleReject_eq_zero_of_not_entails_neg hδbot hδH]; exact zero_le
  zero_of_entails := fun {δ} _ H hH hent ↦ by
    rw [uReject_singleton_eq_uSingleReject hm δ hH, uSingleReject_eq_zero_of_entails hH hent]
  pos_of_entails_neg := fun {δ} _ H hH hneg ↦ by
    rw [uReject_singleton_eq_uSingleReject hm δ hH]
    by_cases hbot : PropForm.SemanticEntails {partitionTheory ℋ} δ.neg
    · rw [uSingleReject_eq_top_iff.mpr hbot]; exact ENNReal.zero_lt_top
    · rw [uSingleReject_eq_one_of_entails_neg hbot (entails_neg_swap.mpr hneg)]; exact zero_lt_one
  sum_of_ne_top := fun _ H hH hne ↦ by
    rw [(uReject_eq_uRawSum_of_ne_top hH hne).2.2, uRawSum_def]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun δ _ ↦
      (uReject_singleton_eq_uSingleReject hm δ hH).symm)

/-- For `1 ≤ m`, `uReject ℋ sStar m` satisfies `IsBotInfinite ℋ ℋ`. -/
theorem uReject_isBotInfinite {ℋ : Finset α} (sStar : α) {m : ℕ} (hm : 1 ≤ m) :
    IsBotInfinite ℋ ℋ (uReject ℋ sStar m) :=
  isBotInfinite_iff.mpr fun δ _ hbot H hH ↦ by
    rw [uReject_singleton_eq_uSingleReject hm δ hH, uSingleReject_eq_top_iff.mpr hbot]

/-- Sequence of six USI answers `[δ₁, …, δ₆]` on `Fin 4` (`sStar = 2`, `m = 2`). -/
def exUlamMoves : List (PropForm (Fin 4)) :=
  [ (PropForm.var 2).or (PropForm.var 3), PropForm.var 3,
    (PropForm.var 0).or ((PropForm.var 1).or (PropForm.var 2)), PropForm.var 2, PropForm.var 3,
    (PropForm.var 0).or ((PropForm.var 1).or (PropForm.var 2)) ]

/-- Prefix multiset $\Delta_k$ of the first `k` moves in `exUlamMoves`. -/
def exUlamPrefix (k : ℕ) : Multiset (PropForm (Fin 4)) := ↑(exUlamMoves.take k)

/-- Exact `maxh` sets $\hat{\mathcal{H}}_{\Delta_1}, \dots, \hat{\mathcal{H}}_{\Delta_6}$ in the
worked 6-move USI game on `Fin 4` (`sStar = 2`, `m = 2`). -/
theorem exUlam_maxh_all :
    let ℋ : Finset (Fin 4) := Finset.univ
    let r := uReject ℋ 2 2
    maxh ℋ r (exUlamPrefix 1) = {2, 3} ∧ maxh ℋ r (exUlamPrefix 2) = {3} ∧
      maxh ℋ r (exUlamPrefix 3) = {2, 3} ∧ maxh ℋ r (exUlamPrefix 4) = {2} ∧
      maxh ℋ r (exUlamPrefix 5) = {2, 3} ∧ maxh ℋ r (exUlamPrefix 6) = {2} := by
  dsimp only [exUlamPrefix]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rw [maxh_univ_of_sat 2 2 (by decide)]; decide)

/-- All seven positive and negative `urjConseq` assertions for the 6-move USI game on `Fin 4`
(`sStar = 2`, `m = 2`). -/
theorem exUlam_conseq_all :
    let ℋ : Finset (Fin 4) := Finset.univ
    urjConseq ℋ 2 2 (exUlamPrefix 1) ((PropForm.var 0).neg.and (PropForm.var 1).neg) ∧
      urjConseq ℋ 2 2 (exUlamPrefix 2) (PropForm.var 2).neg ∧
      urjConseq ℋ 2 2 (exUlamPrefix 6)
        ((PropForm.var 0).neg.and ((PropForm.var 1).neg.and (PropForm.var 3).neg)) ∧
      ¬ urjConseq ℋ 2 2 (exUlamPrefix 1) (PropForm.var 2).neg ∧
      ¬ urjConseq ℋ 2 2 (exUlamPrefix 1) (PropForm.var 3).neg ∧
      ¬ urjConseq ℋ 2 2 (exUlamPrefix 2) (PropForm.var 3).neg ∧
      ¬ urjConseq ℋ 2 2 (exUlamPrefix 6) (PropForm.var 2).neg := by
  dsimp only [exUlamPrefix]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rw [urj_fin_iff 2 2 _ _ (by decide)]; decide)

end DegreeOfRejectionAndWorkedUSI

section RejectionAndSecretIdentification

variable {α : Type u}

/-- Hypothesis `H` is rejected by `Δ` in a USI game with lie bound `m` when `(m : ℝ≥0∞) <
uRawSum ℋ Δ H`. -/
def uRejects (ℋ : Finset α) (m : ℕ) (Δ : Multiset (PropForm α)) (H : α) : Prop :=
  (m : ℝ≥0∞) < uRawSum ℋ Δ H

lemma uRejects_def (ℋ : Finset α) (m : ℕ) (Δ : Multiset (PropForm α)) (H : α) :
    uRejects ℋ m Δ H = ((m : ℝ≥0∞) < uRawSum ℋ Δ H) := by rfl

@[simp, grind =] theorem uRejects_iff {ℋ : Finset α} {m : ℕ}
    {Δ : Multiset (PropForm α)} {H : α} :
    uRejects ℋ m Δ H ↔ (m : ℝ≥0∞) < uRawSum ℋ Δ H := Iff.rfl

/-- Multisets yielding the same `maxh` set satisfy identical `urjConseq` consequences. -/
theorem urjConseq_iff_of_maxh_eq {ℋ : Finset α} {sStar : α} {m : ℕ}
    {Δ Δ' : Multiset (PropForm α)}
    (h : maxh ℋ (uReject ℋ sStar m) Δ = maxh ℋ (uReject ℋ sStar m) Δ') (φ : PropForm α) :
    urjConseq ℋ sStar m Δ φ ↔ urjConseq ℋ sStar m Δ' φ := by
  rw [urjConseq_def, urjConseq_def]; exact rjConseq_iff_of_maxh_eq h φ

/-- If `Δ` rejects `H ∈ ℋ`, then `urjConseq ℋ sStar m Δ (.var H).neg` holds. -/
theorem urjConseq_neg_of_rejects {ℋ : Finset α} {sStar : α} {m : ℕ}
    {Δ : Multiset (PropForm α)} {H : α} (hH : H ∈ ℋ) (hrej : uRejects ℋ m Δ H) :
    urjConseq ℋ sStar m Δ (PropForm.var H).neg := by
  rw [urjConseq_iff]; intro K hK
  obtain ⟨hKℋ, hKfin, _⟩ := mem_maxh_iff.mp hK
  have hKm := (uReject_eq_uRawSum_of_ne_top hKℋ hKfin).2.1
  exact t_entails_neg_of_ne hKℋ hH fun heq ↦ absurd (heq ▸ hKm) (not_le.mpr hrej)

/-- Rejection of `H ∈ ℋ` persists monotonically to every supermultiset `Δ' ≥ Δ`. -/
theorem urjConseq_neg_mono_of_rejects {ℋ : Finset α} {sStar : α} {m : ℕ}
    {Δ Δ' : Multiset (PropForm α)} {H : α}
    (hH : H ∈ ℋ) (hrej : uRejects ℋ m Δ H) (hle : Δ ≤ Δ') :
    urjConseq ℋ sStar m Δ' (PropForm.var H).neg :=
  urjConseq_neg_of_rejects hH (lt_of_lt_of_le hrej (uRawSum_mono hle H))

/-- `H₀ ∈ ℋ` equals the secret `sStar ∈ ℋ` iff some `T(ℋ)`-satisfiable multiset `Δ` in
`MultisetIn ↑ℋ` uniquely selects `maxh = {H₀}` while rejecting every `H ≠ H₀` to `⊤`. -/
theorem secret_iff_exists_identifying_multiset {ℋ : Finset α} {sStar H₀ : α} {m : ℕ}
    (hs : sStar ∈ ℋ) (hH₀ : H₀ ∈ ℋ) :
    H₀ = sStar ↔
      ∃ Δ : Multiset (PropForm α),
        MultisetIn (↑ℋ : Set α) Δ ∧
        PropForm.IsSatisfiable (insert (partitionTheory ℋ) {δ | δ ∈ Δ}) ∧
        maxh ℋ (uReject ℋ sStar m) Δ = {H₀} ∧
        ∀ H ∈ ℋ, H ≠ H₀ → uReject ℋ sStar m Δ H = ⊤ := by
  constructor
  · intro hEq; subst hEq
    let Δ₀ : Multiset (PropForm α) := Multiset.replicate (m + 1) (PropForm.var H₀)
    have hself : PropForm.SemanticEntails {partitionTheory ℋ, PropForm.var H₀} (.var H₀) := by
      rw [PropForm.semanticEntails_iff]; intro v hv
      exact (PropForm.satisfiesTheory_iff.mp hv) _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have hraw₀ : uRawSum ℋ Δ₀ H₀ = 0 := by
      rw [uRawSum_replicate, uSingleReject_eq_zero_of_entails hH₀ hself, smul_zero]
    have htop_ne : ∀ H ∈ ℋ, H ≠ H₀ → uReject ℋ H₀ m Δ₀ H = ⊤ := fun H hH hne ↦ by
      rw [uReject_eq_ite_or hH, hraw₀, show uRawSum ℋ Δ₀ H = ((m + 1 : ℕ) : ℝ≥0∞) by
        dsimp only [Δ₀]
        rw [uRawSum_replicate, uSingleReject_eq_one_of_entails_neg
          (not_entails_neg_of_entails hH₀ hself) (t_entails_neg_of_ne hH hH₀ hne),
          nsmul_eq_mul, mul_one]]
      exact ite_eq_left_iff.mpr fun hn ↦ False.elim (hn (Or.inr (Nat.cast_lt.mpr m.lt_succ_self)))
    refine ⟨Δ₀, multisetIn_iff.mpr fun δ hδ ↦ Multiset.eq_of_mem_replicate hδ ▸ inLang_var hH₀,
      ⟨hypValuation H₀, PropForm.satisfiesTheory_iff.mpr fun ψ hψ ↦ ?_⟩, ?_, htop_ne⟩
    · rcases Set.mem_insert_iff.mp hψ with rfl | hmem
      · exact (PropForm.satisfiesTheory_iff.mp (satisfiesTheory_hypValuation hH₀)) _
          (Set.mem_insert _ _)
      · rw [Multiset.eq_of_mem_replicate hmem]; simp
    · ext H; simp only [Finset.mem_singleton]
      refine ⟨fun hmem ↦ by_contra fun hne ↦ (mem_maxh_iff.mp hmem).2.1
        (htop_ne H (mem_maxh_iff.mp hmem).1 hne), fun hHH₀ ↦ ?_⟩
      rw [hHH₀]; have h0m : uRawSum ℋ Δ₀ H₀ ≤ m := hraw₀ ▸ zero_le
      exact mem_maxh_uReject_of_le hH₀ h0m h0m fun _ _ _ ↦ hraw₀ ▸ zero_le
  · rintro ⟨Δ, _, _, hmaxh, htop⟩; by_contra hne
    have hH₀max : H₀ ∈ maxh ℋ (uReject ℋ sStar m) Δ := by simp [hmaxh]
    have hsm := (uReject_ne_top_iff hH₀).mp (mem_maxh_iff.mp hH₀max).2.1 |>.1
    exact ((uReject_ne_top_iff hs).mpr ⟨hsm, hsm⟩) (htop sStar hs (Ne.symm hne))

end RejectionAndSecretIdentification

section TheoryRelativeRules

variable {α : Type u}

/-- Theory-relative right weakening `(RWE)` for `urjConseq`. -/
theorem urj_rwe_mod {ℋ : Finset α} {sStar : α} {m : ℕ}
    {Δ : Multiset (PropForm α)} {φ ψ : PropForm α}
    (hφ : urjConseq ℋ sStar m Δ φ)
    (hent : PropForm.SemanticEntails {partitionTheory ℋ, φ} ψ) :
    urjConseq ℋ sStar m Δ ψ := by
  rw [urjConseq_iff] at hφ ⊢; exact fun H hH ↦ entails_trans_theory (hφ H hH) hent

/-- Theory-relative left logical equivalence `(LLE)` for `urjConseq`. -/
theorem urj_lle_mod {ℋ : Finset α} {sStar : α} {m : ℕ}
    {Δ : Multiset (PropForm α)} {γ δ φ : PropForm α}
    (h₁ : PropForm.SemanticEntails {partitionTheory ℋ, γ} δ)
    (h₂ : PropForm.SemanticEntails {partitionTheory ℋ, δ} γ)
    (hprem : urjConseq ℋ sStar m (γ ::ₘ Δ) φ) :
    urjConseq ℋ sStar m (δ ::ₘ Δ) φ := by
  have hsingle : ∀ K : α, uSingleReject ℋ γ K = uSingleReject ℋ δ K := fun K ↦ by
    have hb : PropForm.SemanticEntails {partitionTheory ℋ} γ.neg ↔
        PropForm.SemanticEntails {partitionTheory ℋ} δ.neg :=
      ⟨entails_neg_of_entails h₂, entails_neg_of_entails h₁⟩
    have hK : PropForm.SemanticEntails {partitionTheory ℋ, PropForm.var K} γ.neg ↔
        PropForm.SemanticEntails {partitionTheory ℋ, PropForm.var K} δ.neg := by
      rw [entails_neg_swap, entails_neg_swap]
      exact ⟨entails_trans_theory h₂, entails_trans_theory h₁⟩
    rw [uSingleReject_def, uSingleReject_def, hb, hK]
  have hraw : ∀ K : α, uRawSum ℋ (γ ::ₘ Δ) K = uRawSum ℋ (δ ::ₘ Δ) K :=
    fun K ↦ by simp only [uRawSum_cons, hsingle]
  have hrej : ∀ K ∈ ℋ, uReject ℋ sStar m (γ ::ₘ Δ) K = uReject ℋ sStar m (δ ::ₘ Δ) K :=
    fun K hK ↦ by rw [uReject_eq_ite_or hK, uReject_eq_ite_or hK, hraw sStar, hraw K]
  exact (urjConseq_iff_of_maxh_eq (maxh_eq_of_eq hrej).symm φ).mp hprem

private theorem uReject_and_cons_eq {ℋ : Finset α} {sStar : α} {m : ℕ}
    {Δ : Multiset (PropForm α)} {γ δ : PropForm α}
    (hs : sStar ∈ ℋ) (hγ : InLang (↑ℋ : Set α) γ) (hδ : InLang (↑ℋ : Set α) δ)
    (hdisj : PropForm.SemanticEntails {partitionTheory ℋ, γ.neg, δ.neg} .bot)
    (hnotbot : ¬ PropForm.SemanticEntails {partitionTheory ℋ} (γ.and δ).neg) :
    ∀ K ∈ ℋ, uReject ℋ sStar m ((γ.and δ) ::ₘ Δ) K = uReject ℋ sStar m (γ ::ₘ δ ::ₘ Δ) K := by
  have hadd : ∀ H ∈ ℋ,
      uSingleReject ℋ (γ.and δ) H = uSingleReject ℋ γ H + uSingleReject ℋ δ H := fun H hH ↦ by
    have hnγ : ¬ PropForm.SemanticEntails {partitionTheory ℋ} γ.neg := fun h ↦ hnotbot <|
      entails_neg_of_entails (PropForm.semanticEntails_iff.mpr fun v hv ↦ by
        have ha := (PropForm.satisfiesTheory_iff.mp hv) _
          (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        rw [PropForm.eval_and, Bool.and_eq_true] at ha; exact ha.1) h
    have hnδ : ¬ PropForm.SemanticEntails {partitionTheory ℋ} δ.neg := fun h ↦ hnotbot <|
      entails_neg_of_entails (PropForm.semanticEntails_iff.mpr fun v hv ↦ by
        have ha := (PropForm.satisfiesTheory_iff.mp hv) _
          (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        rw [PropForm.eval_and, Bool.and_eq_true] at ha; exact ha.2) h
    have hvT := (PropForm.satisfiesTheory_iff.mp (satisfiesTheory_hypValuation hH)) _
      (Set.mem_insert _ _)
    have hnot_both : ¬ (γ.eval (hypValuation H) = false ∧ δ.eval (hypValuation H) = false) := by
      rintro ⟨h₁, h₂⟩
      have hb := (PropForm.semanticEntails_iff.mp hdisj) (hypValuation H)
        (PropForm.satisfiesTheory_iff.mpr fun ψ hψ ↦ by
          rcases Set.mem_insert_iff.mp hψ with rfl | hψ'
          · exact hvT
          · rcases Set.mem_insert_iff.mp hψ' with rfl | hψ''
            · simp [PropForm.eval_neg, h₁]
            · rw [Set.mem_singleton_iff.mp hψ'']; simp [PropForm.eval_neg, h₂])
      cases hb
    have hγv : γ.neg.varSet ⊆ ↑ℋ := by rw [PropForm.varSet_neg]; exact (inLang_iff.mp hγ).1
    have hδv : δ.neg.varSet ⊆ ↑ℋ := by rw [PropForm.varSet_neg]; exact (inLang_iff.mp hδ).1
    have handv : (γ.and δ).neg.varSet ⊆ ↑ℋ := by
      rw [PropForm.varSet_neg, PropForm.varSet_and]
      exact Set.union_subset (inLang_iff.mp hγ).1 (inLang_iff.mp hδ).1
    rw [uSingleReject_def, uSingleReject_def, uSingleReject_def]
    simp only [hnotbot, hnγ, hnδ, ↓reduceIte, t_entails_iff_eval_hypValuation hH handv,
      t_entails_iff_eval_hypValuation hH hγv, t_entails_iff_eval_hypValuation hH hδv,
      PropForm.eval_neg, PropForm.eval_and]
    cases h₁ : γ.eval (hypValuation H) <;> cases h₂ : δ.eval (hypValuation H)
    · exact False.elim (hnot_both ⟨h₁, h₂⟩)
    · simp
    · simp
    · simp
  intro K hK
  rw [uReject_eq_ite_or hK, uReject_eq_ite_or hK, uRawSum_cons, uRawSum_cons, uRawSum_cons,
    uRawSum_cons, uRawSum_cons, uRawSum_cons, hadd sStar hs, hadd K hK, add_assoc, add_assoc]

/-- Theory-relative left conjunction `(AND)_l` holds unconditionally for `sStar ∈ ℋ` and formulas
in `InLang ↑ℋ`. -/
theorem urj_and_left_mod {ℋ : Finset α} {sStar : α} {m : ℕ}
    {Δ : Multiset (PropForm α)} {γ δ φ : PropForm α}
    (hs : sStar ∈ ℋ) (hγ : InLang (↑ℋ : Set α) γ) (hδ : InLang (↑ℋ : Set α) δ)
    (hdisj : PropForm.SemanticEntails {partitionTheory ℋ, γ.neg, δ.neg} .bot)
    (hprem : urjConseq ℋ sStar m (γ ::ₘ δ ::ₘ Δ) φ) :
    urjConseq ℋ sStar m ((γ.and δ) ::ₘ Δ) φ := by
  by_cases hbot : PropForm.SemanticEntails {partitionTheory ℋ} (γ.and δ).neg
  · apply urjConseq_of_maxh_eq_empty; rw [maxh_eq_empty_iff]; intro H hH
    rw [uReject_eq_ite_or hH, uRawSum_cons, uSingleReject_eq_top_iff.mpr hbot, top_add]; simp
  · exact (urjConseq_iff_of_maxh_eq
      (maxh_eq_of_eq (uReject_and_cons_eq hs hγ hδ hdisj hbot)) φ).mp hprem

/-- Counterexample to unguarded `(AND)_l^{con}` on `ℋ = {0, 1} : Finset (Fin 2)` (`sStar = 0`,
`m = 2`). -/
theorem exists_urj_not_and_left_con_mod :
    let ℋ : Finset (Fin 2) := {0, 1}
    InLang (↑ℋ : Set (Fin 2)) (.var 0) ∧ InLang (↑ℋ : Set (Fin 2)) (.var 1) ∧
      PropForm.SemanticEntails
        {partitionTheory ℋ, (PropForm.var 0).neg, (PropForm.var 1).neg} .bot ∧
      urjConseq ℋ 0 2 {(PropForm.var 0).and (PropForm.var 1)} (.var 0) ∧
      ¬ urjConseq ℋ 0 2 {PropForm.var 0, PropForm.var 1} (.var 0) := by
  dsimp only; rw [show ({0, 1} : Finset (Fin 2)) = Finset.univ by decide]
  refine ⟨inLang_var (Finset.mem_univ 0), inLang_var (Finset.mem_univ 1), ?_, ?_, ?_⟩
  · rw [PropForm.semanticEntails_iff]; intro v hv; rw [PropForm.satisfiesTheory_iff] at hv
    obtain ⟨H, ⟨_, hvH⟩, _⟩ := (eval_partitionTheory_iff _ v).mp (hv _ (Set.mem_insert _ _))
    rcases (by omega : H = 0 ∨ H = 1) with rfl | rfl
    · have hn := hv (PropForm.var 0).neg (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      rw [PropForm.eval_neg, PropForm.eval_var, hvH] at hn; cases hn
    · have hn := hv (PropForm.var 1).neg
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      rw [PropForm.eval_neg, PropForm.eval_var, hvH] at hn; cases hn
  · apply urjConseq_of_maxh_eq_empty; rw [maxh_eq_empty_iff]; intro H hH
    have hbot : PropForm.SemanticEntails {partitionTheory (Finset.univ : Finset (Fin 2))}
        ((PropForm.var 0).and (PropForm.var 1)).neg := by rw [entails_univ_iff]; decide
    rw [uReject_eq_ite_or hH, uRawSum_singleton, uSingleReject_eq_top_iff.mpr hbot]; simp
  · rw [show ({PropForm.var (0 : Fin 2), PropForm.var 1} : Multiset (PropForm (Fin 2))) =
        ↑[PropForm.var (0 : Fin 2), PropForm.var 1] by decide,
      urj_fin_iff 0 2 _ _ (by decide)]
    decide

/-- Repaired `(AND)_l^{con}`: valid when `¬ PropForm.SemanticEntails {partitionTheory ℋ}
(γ.and δ).neg`. -/
theorem urj_and_left_con_mod {ℋ : Finset α} {sStar : α} {m : ℕ}
    {Δ : Multiset (PropForm α)} {γ δ φ : PropForm α}
    (hs : sStar ∈ ℋ) (hγ : InLang (↑ℋ : Set α) γ) (hδ : InLang (↑ℋ : Set α) δ)
    (hdisj : PropForm.SemanticEntails {partitionTheory ℋ, γ.neg, δ.neg} .bot)
    (hnotbot : ¬ PropForm.SemanticEntails {partitionTheory ℋ} (γ.and δ).neg)
    (hprem : urjConseq ℋ sStar m ((γ.and δ) ::ₘ Δ) φ) :
    urjConseq ℋ sStar m (γ ::ₘ δ ::ₘ Δ) φ :=
  (urjConseq_iff_of_maxh_eq
    (maxh_eq_of_eq (uReject_and_cons_eq hs hγ hδ hdisj hnotbot)).symm φ).mp hprem

end TheoryRelativeRules

section StructuralAndLogicalRules

variable {α : Type u}

/-- Reflexivity `(REF)` holds unconditionally for any formula `φ` in `InLang ↑ℋ`. -/
theorem urj_ref {ℋ : Finset α} {sStar : α} {m : ℕ} {φ : PropForm α}
    (hφ : InLang (↑ℋ : Set α) φ) : urjConseq ℋ sStar m {φ} φ := by
  rw [urjConseq_iff]; intro H hH
  obtain ⟨hHℋ, hfin, _⟩ := mem_maxh_iff.mp hH
  have hHm := (uReject_eq_uRawSum_of_ne_top hHℋ hfin).2.1
  have hnotbot := uSingleReject_ne_top_iff.mp
    (ne_top_of_le_ne_top (ENNReal.natCast_ne_top m) (uRawSum_singleton ℋ φ H ▸ hHm))
  rcases t_entails_or_neg_of_varSet_subset hHℋ (inLang_iff.mp hφ).1 with hent | hneg
  · exact hent
  · have hex : ∃ H' ∈ ℋ,
        ¬ PropForm.SemanticEntails {partitionTheory ℋ, PropForm.var H'} φ.neg := by
      by_contra hall; push Not at hall; exact hnotbot (t_entails_iff_forall_hyp.mpr hall)
    rcases hex with ⟨H', hH', hnH'⟩
    have hH'0 : uRawSum ℋ {φ} H' = 0 := by
      rw [uRawSum_singleton, uSingleReject_eq_zero_of_not_entails_neg hnotbot hnH']
    have hle := uRawSum_le_of_mem_maxh hH hH' (hH'0 ▸ zero_le)
    rw [uRawSum_singleton, uSingleReject_eq_one_of_entails_neg hnotbot hneg, hH'0] at hle
    exact absurd hle (by simp)

/-- Right conjunction `(AND)` holds unconditionally for `urjConseq`. -/
theorem urj_and {ℋ : Finset α} {sStar : α} {m : ℕ}
    {Δ : Multiset (PropForm α)} {φ ψ : PropForm α}
    (hφ : urjConseq ℋ sStar m Δ φ) (hψ : urjConseq ℋ sStar m Δ ψ) :
    urjConseq ℋ sStar m Δ (φ.and ψ) := by
  rw [urjConseq_iff] at hφ hψ ⊢; intro H hH; rw [PropForm.semanticEntails_iff]; intro v hv
  rw [PropForm.eval_and, Bool.and_eq_true]
  exact ⟨(PropForm.semanticEntails_iff.mp (hφ H hH)) v hv,
    (PropForm.semanticEntails_iff.mp (hψ H hH)) v hv⟩

private theorem mem_maxh_of_cons_of_zero {ℋ : Finset α} {sStar : α} {m : ℕ}
    {Δ : Multiset (PropForm α)} {φ : PropForm α} {H H' : α}
    (hH : H ∈ maxh ℋ (uReject ℋ sStar m) (φ ::ₘ Δ))
    (hH' : H' ∈ maxh ℋ (uReject ℋ sStar m) Δ)
    (h0 : uSingleReject ℋ φ H' = 0) : H ∈ maxh ℋ (uReject ℋ sStar m) Δ := by
  obtain ⟨hHℋ, hfin, _⟩ := mem_maxh_iff.mp hH
  obtain ⟨hsm_c, hHm_c, _⟩ := uReject_eq_uRawSum_of_ne_top hHℋ hfin
  obtain ⟨hH'ℋ, hfin'Δ, _⟩ := mem_maxh_iff.mp hH'
  have hH'm := (uReject_eq_uRawSum_of_ne_top hH'ℋ hfin'Δ).2.1
  have hcons' : uRawSum ℋ (φ ::ₘ Δ) H' = uRawSum ℋ Δ H' := by simp [h0]
  have hle := (uRawSum_mono (Multiset.le_cons_self _ _) H).trans
    ((uRawSum_le_of_mem_maxh hH hH'ℋ (hcons' ▸ hH'm)).trans (le_of_eq hcons'))
  exact mem_maxh_uReject_of_le hHℋ ((uRawSum_mono (Multiset.le_cons_self _ _) _).trans hsm_c)
    ((uRawSum_mono (Multiset.le_cons_self _ _) _).trans hHm_c) fun K hK hKm ↦
      hle.trans (uRawSum_le_of_mem_maxh hH' hK hKm)

private theorem mem_maxh_cons_of_zero {ℋ : Finset α} {sStar : α} {m : ℕ}
    {Δ : Multiset (PropForm α)} {φ : PropForm α} {H : α}
    (hne : (maxh ℋ (uReject ℋ sStar m) (φ ::ₘ Δ)).Nonempty)
    (hH : H ∈ maxh ℋ (uReject ℋ sStar m) Δ)
    (h0 : uSingleReject ℋ φ H = 0) : H ∈ maxh ℋ (uReject ℋ sStar m) (φ ::ₘ Δ) := by
  rcases hne with ⟨K₀, hK₀⟩
  have hsm_c := (uReject_eq_uRawSum_of_ne_top (mem_maxh_iff.mp hK₀).1 (mem_maxh_iff.mp hK₀).2.1).1
  obtain ⟨hHℋ, hfinΔ, _⟩ := mem_maxh_iff.mp hH
  have hHm := (uReject_eq_uRawSum_of_ne_top hHℋ hfinΔ).2.1
  have hconsH : uRawSum ℋ (φ ::ₘ Δ) H = uRawSum ℋ Δ H := by simp [h0]
  refine mem_maxh_uReject_of_le hHℋ hsm_c (hconsH ▸ hHm) fun K hK hKm_c ↦ hconsH ▸ ?_
  exact (uRawSum_le_of_mem_maxh hH hK
    ((uRawSum_mono (Multiset.le_cons_self _ _) K).trans hKm_c)).trans
    (uRawSum_mono (Multiset.le_cons_self _ _) K)

/-- Cautious monotonicity `(CMO)` holds unconditionally for `urjConseq`. -/
theorem urj_cmo {ℋ : Finset α} {sStar : α} {m : ℕ}
    {Δ : Multiset (PropForm α)} {φ ψ : PropForm α}
    (hψ : urjConseq ℋ sStar m Δ ψ) (hφ : urjConseq ℋ sStar m Δ φ) :
    urjConseq ℋ sStar m (φ ::ₘ Δ) ψ := by
  rw [urjConseq_iff] at hψ hφ ⊢; intro H hH
  obtain ⟨hHℋ, hfin, _⟩ := mem_maxh_iff.mp hH
  obtain ⟨hsm_c, hHm_c, _⟩ := uReject_eq_uRawSum_of_ne_top hHℋ hfin
  obtain ⟨H', hH'⟩ := exists_mem_maxh_of_finHyp_nonempty ⟨H, mem_finHyp_iff.mpr ⟨hHℋ,
    (uReject_ne_top_iff hHℋ).mpr ⟨(uRawSum_mono (Multiset.le_cons_self _ _) _).trans hsm_c,
      (uRawSum_mono (Multiset.le_cons_self _ _) _).trans hHm_c⟩⟩⟩
  exact hψ H (mem_maxh_of_cons_of_zero hH hH'
    (uSingleReject_eq_zero_of_entails (mem_maxh_iff.mp hH').1 (hφ H' hH')))

/-- Rational monotonicity `(RMO)` holds unconditionally for `urjConseq`. -/
theorem urj_rmo {ℋ : Finset α} {sStar : α} {m : ℕ}
    {Δ : Multiset (PropForm α)} {φ ψ : PropForm α}
    (hψ : urjConseq ℋ sStar m Δ ψ) (hnφ : ¬ urjConseq ℋ sStar m Δ φ.neg) :
    urjConseq ℋ sStar m (φ ::ₘ Δ) ψ := by
  rw [urjConseq_iff] at hψ hnφ ⊢; push Not at hnφ; rcases hnφ with ⟨H', hH', hnH'⟩
  intro H hH; obtain ⟨hHℋ, hfin, _⟩ := mem_maxh_iff.mp hH
  have hHm_c := (uReject_eq_uRawSum_of_ne_top hHℋ hfin).2.1
  have hnotbot := uSingleReject_ne_top_iff.mp (uSingleReject_ne_top_of_mem_of_uRawSum_ne_top
    (Multiset.mem_cons_self φ Δ) (ne_top_of_le_ne_top (ENNReal.natCast_ne_top m) hHm_c))
  exact hψ H (mem_maxh_of_cons_of_zero hH hH'
    (uSingleReject_eq_zero_of_not_entails_neg hnotbot hnH'))

/-- Counterexample to unguarded `(CUT)` on `ℋ = {0, 1, 2} : Finset (Fin 3)` (`sStar = 0`,
`m = 1`). -/
theorem exists_urj_not_cut :
    let ℋ : Finset (Fin 3) := {0, 1, 2}
    urjConseq ℋ 0 1 ((PropForm.var 0).neg ::ₘ {(PropForm.var 0).neg}) (.var 1) ∧
      urjConseq ℋ 0 1 {(PropForm.var 0).neg} (PropForm.var 0).neg ∧
      ¬ urjConseq ℋ 0 1 {(PropForm.var 0).neg} (.var 1) := by
  dsimp only; rw [show ({0, 1, 2} : Finset (Fin 3)) = Finset.univ by decide]
  exact ⟨(urj_fin_iff 0 1 [(PropForm.var 0).neg, (PropForm.var 0).neg] (.var 1) (by decide)).mpr
      (by decide),
    (urj_fin_iff 0 1 [(PropForm.var 0).neg] (PropForm.var 0).neg (by decide)).mpr (by decide),
    fun h ↦ absurd ((urj_fin_iff 0 1 [(PropForm.var 0).neg] (.var 1) (by decide)).mp h)
      (by decide)⟩

/-- Repaired `(CUT)`: valid when `(maxh ℋ (uReject ℋ sStar m) (φ ::ₘ Δ)).Nonempty`. -/
theorem urj_cut {ℋ : Finset α} {sStar : α} {m : ℕ}
    {Δ : Multiset (PropForm α)} {φ ψ : PropForm α}
    (hne : (maxh ℋ (uReject ℋ sStar m) (φ ::ₘ Δ)).Nonempty)
    (h₁ : urjConseq ℋ sStar m (φ ::ₘ Δ) ψ) (h₂ : urjConseq ℋ sStar m Δ φ) :
    urjConseq ℋ sStar m Δ ψ := by
  rw [urjConseq_iff] at h₁ h₂ ⊢; intro H hH
  exact h₁ H (mem_maxh_cons_of_zero hne hH
    (uSingleReject_eq_zero_of_entails (mem_maxh_iff.mp hH).1 (h₂ H hH)))

/-- Worked `(UMO)` valid instance and non-example on `Fin 3` (`sStar = 0`, `m = 2`). -/
theorem example6_umo_valid_and_nonexample :
    let ℋ : Finset (Fin 3) := Finset.univ
    urjConseq ℋ 0 2 {PropForm.var 0, PropForm.var 0} (.var 0) ∧
      urjConseq ℋ 0 2 {PropForm.var 0} (.var 0) ∧
      urjConseq ℋ 0 2 {PropForm.var 1, PropForm.var 0, PropForm.var 0} (.var 0) ∧
      ¬ urjConseq ℋ 0 2 0 (.var 0) ∧
      ¬ urjConseq ℋ 0 2 {PropForm.var 1, PropForm.var 0} (.var 0) :=
  ⟨(urj_fin_iff 0 2 [PropForm.var 0, PropForm.var 0] (.var 0) (by decide)).mpr (by decide),
    (urj_fin_iff 0 2 [PropForm.var 0] (.var 0) (by decide)).mpr (by decide),
    (urj_fin_iff 0 2 [PropForm.var 1, PropForm.var 0, PropForm.var 0] (.var 0) (by decide)).mpr
      (by decide),
    fun h ↦ absurd ((urj_fin_iff 0 2 [] (.var 0) (by decide)).mp h) (by decide),
    fun h ↦ absurd ((urj_fin_iff 0 2 [PropForm.var 1, PropForm.var 0] (.var 0) (by decide)).mp h)
      (by decide)⟩

/-- Counterexample to unguarded `(UMO)` for multi-hypothesis-rejecting data on `Fin 3`. -/
theorem exists_urj_not_umo :
    let ℋ : Finset (Fin 3) := {0, 1, 2}
    let Δ : Multiset (PropForm (Fin 3)) := {PropForm.var 1, PropForm.var 0}
    let ψ : PropForm (Fin 3) := (PropForm.var 0).or (PropForm.var 1)
    urjConseq ℋ 2 10 Δ ψ ∧
      (∀ δ ∈ Δ, urjConseq ℋ 2 10 (Δ.erase δ) ψ) ∧
      ¬ urjConseq ℋ 2 10 (PropForm.var 2 ::ₘ Δ) ψ := by
  dsimp only; rw [show ({0, 1, 2} : Finset (Fin 3)) = Finset.univ by decide]
  refine ⟨(urj_fin_iff 2 10 [PropForm.var 1, PropForm.var 0] _ (by decide)).mpr (by decide),
    fun δ hδ ↦ ?_,
    fun h ↦ absurd ((urj_fin_iff 2 10 [PropForm.var 2, PropForm.var 1, PropForm.var 0] _
      (by decide)).mp h) (by decide)⟩
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hδ
  rcases hδ with rfl | rfl
  · rw [show ({PropForm.var 1, PropForm.var 0} : Multiset (PropForm (Fin 3))).erase
        (PropForm.var 1) = ↑[PropForm.var (0 : Fin 3)] by decide]
    exact (urj_fin_iff 2 10 [PropForm.var 0] _ (by decide)).mpr (by decide)
  · rw [show ({PropForm.var 1, PropForm.var 0} : Multiset (PropForm (Fin 3))).erase
        (PropForm.var 0) = ↑[PropForm.var (1 : Fin 3)] by decide]
    exact (urj_fin_iff 2 10 [PropForm.var 1] _ (by decide)).mpr (by decide)

/-- Repaired `(UMO)`: valid whenever every `δ ∈ Δ` rejects at most one hypothesis in `ℋ` modulo
`partitionTheory ℋ`. -/
theorem urj_umo [DecidableEq α] {ℋ : Finset α} {sStar : α} {m : ℕ}
    {Δ : Multiset (PropForm α)} {γ ψ : PropForm α}
    (hsingle : ∀ δ ∈ Δ,
      (@Finset.filter α
        (fun H ↦ PropForm.SemanticEntails {partitionTheory ℋ, PropForm.var H} δ.neg)
        (Classical.decPred _) ℋ).card ≤ 1)
    (hΔ : urjConseq ℋ sStar m Δ ψ)
    (herase : ∀ δ ∈ Δ, urjConseq ℋ sStar m (Δ.erase δ) ψ) :
    urjConseq ℋ sStar m (γ ::ₘ Δ) ψ := by
  rw [urjConseq_iff] at hΔ ⊢; intro H hH
  by_cases hHΔ : H ∈ maxh ℋ (uReject ℋ sStar m) Δ
  · exact hΔ H hHΔ
  · obtain ⟨hHℋ, hfin, _⟩ := mem_maxh_iff.mp hH
    obtain ⟨hsm_c, hHm_c, _⟩ := uReject_eq_uRawSum_of_ne_top hHℋ hfin
    have hsm := (uRawSum_mono (Multiset.le_cons_self _ _) _).trans hsm_c
    have hHm := (uRawSum_mono (Multiset.le_cons_self _ _) _).trans hHm_c
    have hcons : ∀ δ ∈ Δ, ¬ PropForm.SemanticEntails {partitionTheory ℋ} δ.neg := fun δ hδ ↦
      uSingleReject_ne_top_iff.mp (uSingleReject_ne_top_of_mem_of_uRawSum_ne_top hδ
        (ne_top_of_le_ne_top (ENNReal.natCast_ne_top m) hHm))
    obtain ⟨H', hH'max⟩ := exists_mem_maxh_of_finHyp_nonempty
      ⟨H, mem_finHyp_iff.mpr ⟨hHℋ, (uReject_ne_top_iff hHℋ).mpr ⟨hsm, hHm⟩⟩⟩
    obtain ⟨hH'ℋ, hfin'Δ, _⟩ := mem_maxh_iff.mp hH'max
    have hH'm := (uReject_eq_uRawSum_of_ne_top hH'ℋ hfin'Δ).2.1
    let c := fun K : α ↦
      (@Multiset.filter (PropForm α)
        (fun δ ↦ PropForm.SemanticEntails {partitionTheory ℋ, PropForm.var K} δ.neg)
        (Classical.decPred _) Δ).card
    have hc : ∀ K : α, uRawSum ℋ Δ K = (c K : ℝ≥0∞) :=
      uRawSum_eq_card_filter_of_not_entails_neg hcons
    have hlt_c : c H' < c H := by
      have hlt_raw : uRawSum ℋ Δ H' < uRawSum ℋ Δ H := lt_of_le_of_ne
        (uRawSum_le_of_mem_maxh hH'max hHℋ hHm) fun heq ↦ hHΔ (mem_maxh_uReject_of_le hHℋ hsm hHm
          fun K hK hKm ↦ heq ▸ uRawSum_le_of_mem_maxh hH'max hK hKm)
      exact_mod_cast (hc H' ▸ hc H ▸ hlt_raw)
    have hγne : uSingleReject ℋ γ H' ≠ ⊤ := by
      rw [uSingleReject_ne_top_iff, ← uSingleReject_ne_top_iff (H := H)]
      exact uSingleReject_ne_top_of_mem_of_uRawSum_ne_top (Multiset.mem_cons_self γ Δ)
        (ne_top_of_le_ne_top (ENNReal.natCast_ne_top m) hHm_c)
    have hcons'm : uRawSum ℋ (γ ::ₘ Δ) H' ≤ m := by
      calc uRawSum ℋ (γ ::ₘ Δ) H' = uSingleReject ℋ γ H' + (c H' : ℝ≥0∞) := by
            rw [uRawSum_cons, hc H']
        _ ≤ 1 + (c H' : ℝ≥0∞) := by gcongr; exact uSingleReject_le_one_of_ne_top hγne
        _ ≤ (c H : ℝ≥0∞) := by exact_mod_cast (by omega : 1 + c H' ≤ c H)
        _ ≤ m := hc H ▸ hHm
    have hle_c : c H ≤ 1 + c H' := by
      have hle_raw : (c H : ℝ≥0∞) ≤ 1 + (c H' : ℝ≥0∞) := by
        calc (c H : ℝ≥0∞) ≤ uRawSum ℋ (γ ::ₘ Δ) H :=
              hc H ▸ uRawSum_mono (Multiset.le_cons_self _ _) H
          _ ≤ uRawSum ℋ (γ ::ₘ Δ) H' := uRawSum_le_of_mem_maxh hH hH'ℋ hcons'm
          _ = uSingleReject ℋ γ H' + (c H' : ℝ≥0∞) := by rw [uRawSum_cons, hc H']
          _ ≤ 1 + (c H' : ℝ≥0∞) := by gcongr; exact uSingleReject_le_one_of_ne_top hγne
      exact_mod_cast hle_raw
    obtain ⟨δ₀, hmem₀⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < c H)
    obtain ⟨hδ₀, hentδH⟩ := (@Multiset.mem_filter (PropForm α) _ (Classical.decPred _)).mp hmem₀
    have hδK0 : ∀ K ∈ ℋ, K ≠ H → uSingleReject ℋ δ₀ K = 0 := fun K hK hneKH ↦
      uSingleReject_eq_zero_of_not_entails_neg (hcons δ₀ hδ₀) fun hentK ↦ hneKH <|
        Finset.card_le_one.mp (hsingle δ₀ hδ₀) K
          (@Finset.mem_filter α _ (Classical.decPred _) ℋ K |>.mpr ⟨hK, hentK⟩) H
          (@Finset.mem_filter α _ (Classical.decPred _) ℋ H |>.mpr ⟨hHℋ, hentδH⟩)
    have herH : uRawSum ℋ (Δ.erase δ₀) H = (c H' : ℝ≥0∞) := by
      have hcons_er : ∀ δ ∈ Δ.erase δ₀, ¬ PropForm.SemanticEntails {partitionTheory ℋ} δ.neg :=
        fun δ hδ ↦ hcons δ (Multiset.mem_of_mem_erase hδ)
      have hadd := uRawSum_erase ℋ hδ₀ H
      rw [uSingleReject_eq_one_of_entails_neg (hcons δ₀ hδ₀) hentδH, hc H,
        uRawSum_eq_card_filter_of_not_entails_neg hcons_er H] at hadd
      set nEr := (@Multiset.filter (PropForm α)
        (fun δ ↦ PropForm.SemanticEntails {partitionTheory ℋ, PropForm.var H} δ.neg)
        (Classical.decPred _) (Δ.erase δ₀)).card
      rw [← Nat.cast_one, ← Nat.cast_add] at hadd
      have hnat : 1 + nEr = c H := Nat.cast_injective hadd
      rw [uRawSum_eq_card_filter_of_not_entails_neg hcons_er H]
      exact_mod_cast (by omega : nEr = c H')
    have hsm_er := (uRawSum_mono (Multiset.erase_le δ₀ Δ) sStar).trans hsm
    have hHm_er : uRawSum ℋ (Δ.erase δ₀) H ≤ m := by rw [herH, ← hc H']; exact hH'm
    refine (urjConseq_iff.mp (herase δ₀ hδ₀)) H
      (mem_maxh_uReject_of_le hHℋ hsm_er hHm_er fun K hK hKm_er ↦ ?_)
    by_cases hKH : K = H
    · subst hKH; exact le_refl _
    · have hrawK_eq : uRawSum ℋ Δ K = uRawSum ℋ (Δ.erase δ₀) K := by
        rw [← uRawSum_erase ℋ hδ₀ K, hδK0 K hK hKH, zero_add]
      have hleK := uRawSum_le_of_mem_maxh hH'max hK (hrawK_eq ▸ hKm_er)
      rwa [hc H', ← herH, hrawK_eq] at hleK

/-- Counterexample to unguarded `(OR)` on `ℋ = {0, 1, 2} : Finset (Fin 3)` (`sStar = 0`,
`m = 1`). -/
theorem exists_urj_not_or :
    let ℋ : Finset (Fin 3) := {0, 1, 2}
    let Δ : Multiset (PropForm (Fin 3)) := {(PropForm.var 0).neg}
    urjConseq ℋ 0 1 (PropForm.var 2 ::ₘ Δ) (.var 1) ∧
      urjConseq ℋ 0 1 ((PropForm.var 2).neg ::ₘ Δ) (.var 1) ∧
      ¬ urjConseq ℋ 0 1 (((PropForm.var 2).or (PropForm.var 2).neg) ::ₘ Δ) (.var 1) := by
  dsimp only; rw [show ({0, 1, 2} : Finset (Fin 3)) = Finset.univ by decide]
  exact ⟨(urj_fin_iff 0 1 [PropForm.var 2, (PropForm.var 0).neg] (.var 1) (by decide)).mpr
      (by decide),
    (urj_fin_iff 0 1 [(PropForm.var 2).neg, (PropForm.var 0).neg] (.var 1) (by decide)).mpr
      (by decide),
    fun h ↦ absurd
      ((urj_fin_iff 0 1 [(PropForm.var 2).or (PropForm.var 2).neg, (PropForm.var 0).neg] (.var 1)
        (by decide)).mp h) (by decide)⟩

/-- Repaired disjunction-in-premises rule `(OR)`: valid whenever both `maxh` sets on `γ ::ₘ Δ` and
`δ ::ₘ Δ` are nonempty. -/
theorem urj_or {ℋ : Finset α} {sStar : α} {m : ℕ}
    {Δ : Multiset (PropForm α)} {γ δ ψ : PropForm α}
    (hne₁ : (maxh ℋ (uReject ℋ sStar m) (γ ::ₘ Δ)).Nonempty)
    (hne₂ : (maxh ℋ (uReject ℋ sStar m) (δ ::ₘ Δ)).Nonempty)
    (h₁ : urjConseq ℋ sStar m (γ ::ₘ Δ) ψ)
    (h₂ : urjConseq ℋ sStar m (δ ::ₘ Δ) ψ) :
    urjConseq ℋ sStar m ((γ.or δ) ::ₘ Δ) ψ := by
  rcases hne₁ with ⟨K₁, hK₁⟩; rcases hne₂ with ⟨K₂, hK₂⟩
  have hsm₁ := (uReject_eq_uRawSum_of_ne_top (mem_maxh_iff.mp hK₁).1 (mem_maxh_iff.mp hK₁).2.1).1
  have hsm₂ := (uReject_eq_uRawSum_of_ne_top (mem_maxh_iff.mp hK₂).1 (mem_maxh_iff.mp hK₂).2.1).1
  rw [urjConseq_iff] at h₁ h₂ ⊢; intro H hH
  obtain ⟨hHℋ, hfin, _⟩ := mem_maxh_iff.mp hH
  have hHm_or := (uReject_eq_uRawSum_of_ne_top hHℋ hfin).2.1
  have hbranch : ∀ {θ : PropForm α}, uRawSum ℋ (θ ::ₘ Δ) sStar ≤ m →
      uSingleReject ℋ (γ.or δ) H = uSingleReject ℋ θ H →
      (∀ K ∈ ℋ, uSingleReject ℋ (γ.or δ) K ≤ uSingleReject ℋ θ K) →
      H ∈ maxh ℋ (uReject ℋ sStar m) (θ ::ₘ Δ) := fun {θ} hsmθ heqθ hleθ ↦ by
    have hrawH : uRawSum ℋ (θ ::ₘ Δ) H = uRawSum ℋ ((γ.or δ) ::ₘ Δ) H := by
      rw [uRawSum_cons, uRawSum_cons, heqθ]
    refine mem_maxh_uReject_of_le hHℋ hsmθ (hrawH ▸ hHm_or) fun K hK hKmθ ↦ ?_
    have hleK_raw : uRawSum ℋ ((γ.or δ) ::ₘ Δ) K ≤ uRawSum ℋ (θ ::ₘ Δ) K := by
      rw [uRawSum_cons, uRawSum_cons]; gcongr; exact hleθ K hK
    exact hrawH ▸ (uRawSum_le_of_mem_maxh hH hK (hleK_raw.trans hKmθ)).trans hleK_raw
  rcases min_cases (uSingleReject ℋ γ H) (uSingleReject ℋ δ H) with ⟨heq, _⟩ | ⟨heq, _⟩
  · exact h₁ H (hbranch hsm₁ ((uSingleReject_or ℋ γ δ H).trans heq) fun K _ ↦ by
      rw [uSingleReject_or]; exact min_le_left _ _)
  · exact h₂ H (hbranch hsm₂ ((uSingleReject_or ℋ γ δ H).trans heq) fun K _ ↦ by
      rw [uSingleReject_or]; exact min_le_right _ _)

/-- Counterexample to unguarded Modus Tollens `(MT)` on `ℋ = {0, 1, 2} : Finset (Fin 3)`
(`sStar = 0`, `m = 1`). -/
theorem exists_urj_not_mt :
    let ℋ : Finset (Fin 3) := {0, 1, 2}
    let Δ : Multiset (PropForm (Fin 3)) := {(PropForm.var 0).neg}
    urjConseq ℋ 0 1 (PropForm.var 1 ::ₘ Δ) (.var 0) ∧
      urjConseq ℋ 0 1 Δ (PropForm.var 0).neg ∧
      ¬ urjConseq ℋ 0 1 Δ (PropForm.var 1).neg := by
  dsimp only; rw [show ({0, 1, 2} : Finset (Fin 3)) = Finset.univ by decide]
  exact ⟨(urj_fin_iff 0 1 [PropForm.var 1, (PropForm.var 0).neg] (.var 0) (by decide)).mpr
      (by decide),
    (urj_fin_iff 0 1 [(PropForm.var 0).neg] (PropForm.var 0).neg (by decide)).mpr (by decide),
    fun h ↦ absurd
      ((urj_fin_iff 0 1 [(PropForm.var 0).neg] (PropForm.var 1).neg (by decide)).mp h)
      (by decide)⟩

/-- Repaired Modus Tollens `(MT)`: valid when
`(maxh ℋ (uReject ℋ sStar m) (φ ::ₘ Δ)).Nonempty`. -/
theorem urj_mt {ℋ : Finset α} {sStar : α} {m : ℕ}
    {Δ : Multiset (PropForm α)} {φ ψ : PropForm α}
    (hne : (maxh ℋ (uReject ℋ sStar m) (φ ::ₘ Δ)).Nonempty)
    (h₁ : urjConseq ℋ sStar m (φ ::ₘ Δ) ψ)
    (h₂ : urjConseq ℋ sStar m Δ ψ.neg) :
    urjConseq ℋ sStar m Δ φ.neg := by
  rcases hne with ⟨K₀, hK₀⟩
  have hK₀m := (uReject_eq_uRawSum_of_ne_top (mem_maxh_iff.mp hK₀).1 (mem_maxh_iff.mp hK₀).2.1).2.1
  have hnotbot := uSingleReject_ne_top_iff.mp (uSingleReject_ne_top_of_mem_of_uRawSum_ne_top
    (Multiset.mem_cons_self φ Δ) (ne_top_of_le_ne_top (ENNReal.natCast_ne_top m) hK₀m))
  rw [urjConseq_iff] at h₁ h₂ ⊢; intro H hH; by_contra hnH
  have h0 := uSingleReject_eq_zero_of_not_entails_neg hnotbot hnH
  exact not_entails_of_entails_neg (mem_maxh_iff.mp hH).1 (entails_neg_swap.mp (h₂ H hH))
    (h₁ H (mem_maxh_cons_of_zero ⟨K₀, hK₀⟩ hH h0))

end StructuralAndLogicalRules

end Papers.arxiv_2408_12346
