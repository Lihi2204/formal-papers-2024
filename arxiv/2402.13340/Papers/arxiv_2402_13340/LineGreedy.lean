module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven van den Broek, Wouter Meulemans,
   Bettina Speckmann, "Greedy Monochromatic Island Partitions", arXiv:2402.13340,
   https://arxiv.org/abs/2402.13340. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13340.Defs

import CslibFrontier.Algorithms.Lean.SetCover.Greedy
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2402_13340.LineSeparation

/-!
# Line-Greedy Approximation Algorithm (Section 4)

Formalizes Section 4 of *Greedy Monochromatic Island Partitions* (`arXiv:2402.13340`,
`main.tex:630-673`):

1. **Arrangement-induced island partition** (`line_arrangement_induces_islandPartition`,
   `main.tex:641`): any set `L` of separating lines avoiding `S` induces a monochromatic island
   partition `P` of `(S, col)` with `P.card ≤ 1 + L.card * (L.card + 1) / 2`.
2. **Line-greedy set cover** (`IsLineGreedyRun`, `exists_isLineGreedyRun`, `lineGreedy_length_le`,
   `main.tex:637-638`): greedily choosing lines avoiding `S` to cover heterochromatic point pairs
   produces `L` with `(L.length : ℝ) ≤ (1 + 2 * Real.log S.card) * (optLines S col : ℝ)`, proved
   via `Cslib.Algorithms.Lean.SetCover.sum_greedy_le_one_add_log_mul`.
3. **Dual approximation relations** (`optPartition_induces_optLines_approx`,
   `optLines_induces_optPartition_approx`, `main.tex:663-664`).
4. **Lemma `lineGreedy`** (`lineGreedy_approxRatio`, `main.tex:668-670`): every line-greedy run on
   a nonempty colored point set `(S, col)` induces an island partition of cardinality at most
   `(36 * optPartition S col * (1 + Real.log S.card) ^ 2) * optPartition S col`, i.e. an
   `O(Opt_P * log^2 n)`-approximation.

## Main definitions

* `Papers.arxiv_2402_13340.heteroPairs`: ordered pairs `(p, q) ∈ S × S` of distinct colors.
* `Papers.arxiv_2402_13340.lineCut`: heterochromatic pairs strictly separated by a line `l`.
* `Papers.arxiv_2402_13340.IsLineGreedyRun`: specification of a line-greedy run (`main.tex:637`).

## Main results

* `Papers.arxiv_2402_13340.line_arrangement_induces_islandPartition`: arrangement face bound
  `≤ 1 + |L|(|L|+1)/2`.
* `Papers.arxiv_2402_13340.exists_isLineGreedyRun`: existence of a line-greedy run.
* `Papers.arxiv_2402_13340.lineGreedy_length_le`: `O(Opt_L log n)` line count bound.
* `Papers.arxiv_2402_13340.lineGreedy_approxRatio`: **Lemma `lineGreedy`** (`main.tex:668-670`).
-/

public section

namespace Papers.arxiv_2402_13340

/-! ### Part 1: Line Arrangements and Arrangement-Induced Island Partitions -/

/-- Open cell determined by a sign assignment `σ : L → Bool` on a finite set of lines `L`. -/
private def openCell (L : Finset Line2D) (σ : L → Bool) : Set Point :=
  {p : Point | ∀ l : L, if σ l then 0 < l.1.eval p else l.1.eval p < 0}

private lemma convex_openCell (L : Finset Line2D) (σ : L → Bool) : Convex ℝ (openCell L σ) := by
  intro x hx y hy u v hu hv huv l
  have haff : l.1.eval (u • x + v • y) = u * l.1.eval x + v * l.1.eval y := by
    simp only [Line2D.eval_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination l.1.c * huv
  have hxl := hx l
  have hyl := hy l
  cases hσ : σ l
  · simp only [hσ, Bool.false_eq_true, ↓reduceIte] at hxl hyl ⊢
    rw [haff]
    rcases eq_or_lt_of_le hu with rfl | hup
    · have hv1 : v = 1 := by linarith
      rw [hv1]; linarith
    · nlinarith
  · simp only [hσ, ↓reduceIte] at hxl hyl ⊢
    rw [haff]
    rcases eq_or_lt_of_le hu with rfl | hup
    · have hv1 : v = 1 := by linarith
      rw [hv1]; linarith
    · nlinarith

/-- Sharp upper bound on the number of nonempty open cells in a planar arrangement of `L` lines:
at most `1 + L.card * (L.card + 1) / 2`. -/
private lemma card_nonempty_openCells_le (L : Finset Line2D) (S_hit : Finset (L → Bool))
    (hS : ∀ σ ∈ S_hit, (openCell L σ).Nonempty) :
    S_hit.card ≤ 1 + L.card * (L.card + 1) / 2 := by
  classical
  have hsub_all : S_hit ⊆ Finset.univ.filter fun σ : L → Bool ↦ (openCell L σ).Nonempty :=
    fun σ hσ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS σ hσ⟩
  refine (Finset.card_le_card hsub_all).trans ?_
  clear S_hit hS hsub_all
  induction L using Finset.induction_on with
  | empty =>
    have hcard : ((Finset.univ : Finset ((∅ : Finset Line2D) → Bool)).filter
        fun σ ↦ (openCell ∅ σ).Nonempty).card ≤
        Fintype.card ((∅ : Finset Line2D) → Bool) := Finset.card_filter_le _ _
    simp only [Fintype.card_fun, Fintype.card_bool, Finset.card_empty, Fintype.card_coe,
      pow_zero] at hcard
    simpa using hcard
  | @insert l₀ L hl₀ ih =>
    let C := (Finset.univ : Finset (L → Bool)).filter fun σ ↦ (openCell L σ).Nonempty
    let C' := (Finset.univ : Finset (↥(insert l₀ L) → Bool)).filter
      fun σ ↦ (openCell (insert l₀ L) σ).Nonempty
    let S_split := C.filter fun τ ↦ (openCell L τ ∩ {p : Point | l₀.eval p = 0}).Nonempty
    -- Step 1: Every `τ ∈ C` extends to at most 2 cells in `C'`, and extends to 2 only if `τ ∈
    -- S_split`.
    let res (σ : ↥(insert l₀ L) → Bool) : L → Bool :=
      fun l ↦ σ ⟨l.1, Finset.mem_insert_of_mem l.2⟩
    let bit (σ : ↥(insert l₀ L) → Bool) : Bool :=
      σ ⟨l₀, Finset.mem_insert_self l₀ L⟩
    have hres_mem : ∀ σ ∈ C', res σ ∈ C := by
      intro σ hσ
      obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hσ).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p, fun l ↦ hp ⟨l.1,
        Finset.mem_insert_of_mem l.2⟩⟩⟩
    have hpair_inj : Function.Injective (fun σ : ↥(insert l₀ L) → Bool ↦
        (res σ, bit σ)) := by
      intro σ₁ σ₂ heq
      have h1 : res σ₁ = res σ₂ := congr_arg Prod.fst heq
      have h2 : bit σ₁ = bit σ₂ := congr_arg Prod.snd heq
      funext ⟨l, hl⟩
      rcases Finset.mem_insert.mp hl with rfl | hlL
      · exact h2
      · exact congr_fun h1 ⟨l, hlL⟩
    have hsplit_of_both : ∀ τ ∈ C,
        (∃ σ₁ ∈ C', res σ₁ = τ ∧ bit σ₁ = true) →
        (∃ σ₂ ∈ C', res σ₂ = τ ∧ bit σ₂ = false) → τ ∈ S_split := by
      rintro τ hτ ⟨σ₁, hσ₁, hr₁, hb₁⟩ ⟨σ₂, hσ₂, hr₂, hb₂⟩
      refine Finset.mem_filter.mpr ⟨hτ, ?_⟩
      obtain ⟨p₁, hp₁⟩ := (Finset.mem_filter.mp hσ₁).2
      obtain ⟨p₂, hp₂⟩ := (Finset.mem_filter.mp hσ₂).2
      have hp₁_pos : 0 < l₀.eval p₁ := by
        have := hp₁ ⟨l₀, Finset.mem_insert_self l₀ L⟩
        change (if bit σ₁ then 0 < l₀.eval p₁ else l₀.eval p₁ < 0) at this
        simpa [hb₁] using this
      have hp₂_neg : l₀.eval p₂ < 0 := by
        have := hp₂ ⟨l₀, Finset.mem_insert_self l₀ L⟩
        change (if bit σ₂ then 0 < l₀.eval p₂ else l₀.eval p₂ < 0) at this
        simpa [hb₂] using this
      have hp₁_cell : p₁ ∈ openCell L τ := fun l ↦ by
        rw [← hr₁]; exact hp₁ ⟨l.1, Finset.mem_insert_of_mem l.2⟩
      have hp₂_cell : p₂ ∈ openCell L τ := fun l ↦ by
        rw [← hr₂]; exact hp₂ ⟨l.1, Finset.mem_insert_of_mem l.2⟩
      let t : ℝ := (-l₀.eval p₂) / (l₀.eval p₁ - l₀.eval p₂)
      have hden : 0 < l₀.eval p₁ - l₀.eval p₂ := by linarith
      have ht0 : 0 < t := div_pos (by linarith) hden
      have ht1 : t < 1 := (div_lt_one hden).mpr (by linarith)
      let p₀ := (1 - t) • p₂ + t • p₁
      refine ⟨p₀, convex_openCell L τ hp₂_cell hp₁_cell (by linarith) ht0.le (by ring), ?_⟩
      change l₀.eval ((1 - t) • p₂ + t • p₁) = 0
      have haff : l₀.eval ((1 - t) • p₂ + t • p₁) = (1 - t) * l₀.eval p₂ + t * l₀.eval p₁ := by
        simp only [Line2D.eval_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [haff]; dsimp only [t]; field_simp [hden.ne']; ring
    have hcard_step : C'.card ≤ C.card + S_split.card := by
      let fib (τ : L → Bool) := C'.filter fun σ ↦ res σ = τ
      have hsum : C'.card = ∑ τ ∈ C, (fib τ).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext σ
          simp only [Finset.mem_biUnion, fib, Finset.mem_filter]
          exact ⟨fun hσ ↦ ⟨res σ, hres_mem σ hσ, hσ, rfl⟩, fun ⟨_, _, hσ, _⟩ ↦ hσ⟩
        · intro τ₁ _ τ₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro σ h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hfib_le : ∀ τ ∈ C, (fib τ).card ≤ 1 + if τ ∈ S_split then 1 else 0 := by
        intro τ hτ
        have hle2 : (fib τ).card ≤ 2 := by
          have hinj : Set.InjOn bit (fib τ : Set _) := fun σ₁ h1 σ₂ h2 heq ↦
            hpair_inj (Prod.ext
              ((Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2.trans
                (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2.symm) heq)
          have h1 := Finset.card_image_of_injOn hinj
          have h2 : ((fib τ).image bit).card ≤ Fintype.card Bool :=
            Finset.card_le_univ _
          rw [h1, Fintype.card_bool] at h2
          exact h2
        by_cases hs : τ ∈ S_split
        · simp only [hs, ↓reduceIte]; exact hle2
        · simp only [hs, ↓reduceIte, add_zero]
          by_contra hgt; push Not at hgt
          obtain ⟨σ₁, hσ₁, σ₂, hσ₂, hne⟩ := Finset.one_lt_card.mp hgt
          have hb_ne : bit σ₁ ≠ bit σ₂ := fun hbeq ↦
            hne (hpair_inj (Prod.ext
              ((Finset.mem_filter.mp hσ₁).2.trans (Finset.mem_filter.mp hσ₂).2.symm) hbeq))
          cases hb1 : bit σ₁ <;> cases hb2 : bit σ₂
          · exact hb_ne (hb1.trans hb2.symm)
          · exact hs (hsplit_of_both τ hτ
              ⟨σ₂, (Finset.mem_filter.mp hσ₂).1, (Finset.mem_filter.mp hσ₂).2, hb2⟩
              ⟨σ₁, (Finset.mem_filter.mp hσ₁).1, (Finset.mem_filter.mp hσ₁).2, hb1⟩)
          · exact hs (hsplit_of_both τ hτ
              ⟨σ₁, (Finset.mem_filter.mp hσ₁).1, (Finset.mem_filter.mp hσ₁).2, hb1⟩
              ⟨σ₂, (Finset.mem_filter.mp hσ₂).1, (Finset.mem_filter.mp hσ₂).2, hb2⟩)
          · exact hb_ne (hb1.trans hb2.symm)
      calc C'.card = ∑ τ ∈ C, (fib τ).card := hsum
        _ ≤ ∑ τ ∈ C, (1 + if τ ∈ S_split then 1 else 0) := Finset.sum_le_sum hfib_le
        _ = C.card + S_split.card := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
              Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
              Finset.sum_const, smul_eq_mul, mul_one]
    -- Step 2: Bound `S_split.card ≤ L.card + 1` via 1D root counting along `{l₀.eval = 0}`!
    have hsplit_le : S_split.card ≤ L.card + 1 := by
      let N₂ : ℝ := l₀.a ^ 2 + l₀.b ^ 2
      have hN₂ : 0 < N₂ := by
        dsimp only [N₂]
        rcases l₀.ne_zero with ha | hb <;> positivity
      let p₀ : Point := pt (l₀.c * l₀.a / N₂) (l₀.c * l₀.b / N₂)
      let v : Point := pt (-l₀.b) l₀.a
      let γ (s : ℝ) : Point := p₀ + s • v
      have hparam : ∀ p : Point, l₀.eval p = 0 → ∃ s : ℝ, γ s = p := by
        intro p hp
        refine ⟨(-l₀.b * p 0 + l₀.a * p 1) / N₂, ?_⟩
        have hlin : l₀.a * p 0 + l₀.b * p 1 = l₀.c := by
          simp only [Line2D.eval_eq] at hp; linarith
        ext k; fin_cases k
        · change l₀.c * l₀.a / N₂ + (-l₀.b * p 0 + l₀.a * p 1) / N₂ * (-l₀.b) = p 0
          field_simp [hN₂.ne']; dsimp only [N₂]
          linear_combination -l₀.a * hlin
        · change l₀.c * l₀.b / N₂ + (-l₀.b * p 0 + l₀.a * p 1) / N₂ * l₀.a = p 1
          field_simp [hN₂.ne']; dsimp only [N₂]
          linear_combination -l₀.b * hlin
      let α (l : Line2D) : ℝ := l.a * (-l₀.b) + l.b * l₀.a
      let β (l : Line2D) : ℝ := l.eval p₀
      have heval_γ : ∀ (l : Line2D) (s : ℝ), l.eval (γ s) = α l * s + β l := fun l s ↦ by
        simp only [Line2D.eval_eq, γ, v, α, β, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          pt_zero, pt_one]
        ring
      let roots : Finset ℝ := (L.filter fun l ↦ α l ≠ 0).image fun l ↦ -β l / α l
      have hroots_le : roots.card ≤ L.card :=
        Finset.card_image_le.trans (Finset.card_filter_le _ _)
      have hex_s : ∀ τ ∈ S_split, ∃ s : ℝ, γ s ∈ openCell L τ := by
        intro τ hτ
        obtain ⟨p, hp_cell, hp0⟩ := (Finset.mem_filter.mp hτ).2
        obtain ⟨s, rfl⟩ := hparam p hp0
        exact ⟨s, hp_cell⟩
      choose sOf hsOf using fun τ : {x // x ∈ S_split} ↦ hex_s τ.1 τ.2
      let idx (τ : {x // x ∈ S_split}) : Fin (roots.card + 1) :=
        ⟨(roots.filter fun r ↦ r < sOf τ).card,
          Nat.lt_succ_of_le (Finset.card_filter_le _ _)⟩
      have hidx_inj : Function.Injective idx := by
        intro τ₁ τ₂ heq
        by_contra hne
        have hτne : τ₁.1 ≠ τ₂.1 := fun h ↦ hne (Subtype.ext h)
        have hsep_pair : ∃ l : L, τ₁.1 l ≠ τ₂.1 l := by
          by_contra hall; push Not at hall; exact hτne (funext hall)
        obtain ⟨l, hlne⟩ := hsep_pair
        have h1 := hsOf τ₁ l
        have h2 := hsOf τ₂ l
        rw [heval_γ l.1 (sOf τ₁)] at h1
        rw [heval_γ l.1 (sOf τ₂)] at h2
        have hopp : (α l.1 * sOf τ₁ + β l.1) * (α l.1 * sOf τ₂ + β l.1) < 0 := by
          cases hτ1 : τ₁.1 l <;> cases hτ2 : τ₂.1 l
          · exact absurd (hτ1.trans hτ2.symm) hlne
          · simp only [hτ1, Bool.false_eq_true, ↓reduceIte] at h1
            simp only [hτ2, ↓reduceIte] at h2
            nlinarith
          · simp only [hτ1, ↓reduceIte] at h1
            simp only [hτ2, Bool.false_eq_true, ↓reduceIte] at h2
            nlinarith
          · exact absurd (hτ1.trans hτ2.symm) hlne
        have hα_ne : α l.1 ≠ 0 := by
          intro h0; rw [h0, zero_mul, zero_add, zero_mul, zero_add] at hopp
          nlinarith [sq_nonneg (β l.1)]
        let r₀ : ℝ := -β l.1 / α l.1
        have hr₀_mem : r₀ ∈ roots :=
          Finset.mem_image.mpr ⟨l.1, Finset.mem_filter.mpr ⟨l.2, hα_ne⟩, rfl⟩
        have hfac : ∀ s : ℝ, α l.1 * s + β l.1 = α l.1 * (s - r₀) := fun s ↦ by
          dsimp only [r₀]; field_simp [hα_ne]; ring
        rw [hfac (sOf τ₁), hfac (sOf τ₂)] at hopp
        have hprod_neg : (sOf τ₁ - r₀) * (sOf τ₂ - r₀) < 0 := by
          have hsq : 0 < α l.1 ^ 2 := sq_pos_of_ne_zero hα_ne
          have hrew : α l.1 * (sOf τ₁ - r₀) * (α l.1 * (sOf τ₂ - r₀)) =
              α l.1 ^ 2 * ((sOf τ₁ - r₀) * (sOf τ₂ - r₀)) := by ring
          rw [hrew] at hopp
          nlinarith
        have hcard_eq : (roots.filter fun r ↦ r < sOf τ₁).card =
            (roots.filter fun r ↦ r < sOf τ₂).card := congr_arg Fin.val heq
        rcases mul_neg_iff.mp hprod_neg with ⟨hgt1, hlt2⟩ | ⟨hlt1, hgt2⟩
        · -- `sOf τ₂ < r₀ < sOf τ₁`
          have hssub : (roots.filter fun r ↦ r < sOf τ₂) ⊂ (roots.filter fun r ↦ r < sOf τ₁) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun r hr ↦ Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp hr).1, by linarith [(Finset.mem_filter.mp hr).2]⟩, fun he ↦ ?_⟩
            have : r₀ ∈ roots.filter fun r ↦ r < sOf τ₂ := by
              rw [he]; exact Finset.mem_filter.mpr ⟨hr₀_mem, by linarith⟩
            linarith [(Finset.mem_filter.mp this).2]
          have := Finset.card_lt_card hssub; omega
        · -- `sOf τ₁ < r₀ < sOf τ₂`
          have hssub : (roots.filter fun r ↦ r < sOf τ₁) ⊂ (roots.filter fun r ↦ r < sOf τ₂) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun r hr ↦ Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp hr).1, by linarith [(Finset.mem_filter.mp hr).2]⟩, fun he ↦ ?_⟩
            have : r₀ ∈ roots.filter fun r ↦ r < sOf τ₁ := by
              rw [he]; exact Finset.mem_filter.mpr ⟨hr₀_mem, by linarith⟩
            linarith [(Finset.mem_filter.mp this).2]
          have := Finset.card_lt_card hssub; omega
      have hcard_le := Fintype.card_le_of_injective idx hidx_inj
      simp only [Fintype.card_coe, Fintype.card_fin] at hcard_le
      omega
    -- Step 3: Combine `C'.card ≤ C.card + S_split.card` with IH!
    rw [Finset.card_insert_of_notMem hl₀]
    have harith : L.card * (L.card + 1) / 2 + (L.card + 1) =
        (L.card + 1) * (L.card + 1 + 1) / 2 := by
      have h2 : (L.card + 1) * (L.card + 2) = L.card * (L.card + 1) + 2 * (L.card + 1) := by ring
      rw [h2, Nat.add_mul_div_left _ _ two_pos]
    have hih : C.card ≤ 1 + L.card * (L.card + 1) / 2 := ih
    change C'.card ≤ 1 + (L.card + 1) * (L.card + 1 + 1) / 2
    omega

/-- **Arrangement-Induced Island Partition** (`main.tex:641`):
Any finite set `L` of lines separating `(S, col)` (avoiding `S`) induces a monochromatic island
partition `P` of `(S, col)` with `P.card ≤ 1 + L.card * (L.card + 1) / 2`. -/
theorem line_arrangement_induces_islandPartition {α : Type*}
    {S : Finset Point} {col : Point → α} {L : Finset Line2D}
    (hL : LinesSeparate S col L) :
    ∃ P : Finset (Finset Point),
      IsIslandPartition S col P ∧ P.card ≤ 1 + L.card * (L.card + 1) / 2 := by
  classical
  let signVec (p : Point) : L → Bool := fun l ↦ decide (0 < l.1.eval p)
  let cell (σ : L → Bool) : Finset Point := S.filter fun p ↦ signVec p = σ
  let S_hit : Finset (L → Bool) := S.image signVec
  let P : Finset (Finset Point) := S_hit.image cell
  have hmem_open : ∀ p ∈ S, p ∈ openCell L (signVec p) := by
    intro p hp l
    have hne : l.1.eval p ≠ 0 := linesAvoid_iff.mp (linesSeparate_iff.mp hL).1 l.1 l.2 p hp
    dsimp only [signVec]
    by_cases hpos : 0 < l.1.eval p
    · simp [hpos]
    · simp only [hpos, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact lt_of_le_of_ne (not_lt.mp hpos) hne
  have hcell_sub_open : ∀ σ : L → Bool, (cell σ : Set Point) ⊆ openCell L σ := by
    intro σ p hp
    obtain ⟨hpS, hsig⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
    rw [← hsig]; exact hmem_open p hpS
  have hcell_hull_sub : ∀ σ : L → Bool, convexHull ℝ (cell σ : Set Point) ⊆ openCell L σ :=
    fun σ ↦ convexHull_min (hcell_sub_open σ) (convex_openCell L σ)
  refine ⟨P, isIslandPartition_iff.mpr ⟨?_, ?_, ?_⟩, ?_⟩
  · -- Every `I ∈ P` is a monochromatic island in `S`.
    intro I hI
    rcases Finset.mem_image.mp hI with ⟨σ, hσ, rfl⟩
    rcases Finset.mem_image.mp hσ with ⟨p₀, hp₀S, rfl⟩
    refine isMonochromaticIsland_iff.mpr ⟨?_, ⟨p₀, Finset.mem_filter.mpr ⟨hp₀S, rfl⟩⟩, ?_⟩
    · rw [EuclideanGeometry.isIslandIn_iff_subset]
      refine ⟨Finset.filter_subset _ _, fun x hxS hxH ↦ ?_⟩
      have hx_open : x ∈ openCell L (signVec p₀) := hcell_hull_sub (signVec p₀) hxH
      refine Finset.mem_filter.mpr ⟨hxS, funext fun l ↦ ?_⟩
      have hxl := hx_open l
      dsimp only [signVec] at hxl ⊢
      by_cases hp0 : 0 < l.1.eval p₀
      · simp only [hp0, decide_true, ↓reduceIte] at hxl ⊢
        simp [hxl]
      · simp only [hp0, decide_false, Bool.false_eq_true, ↓reduceIte] at hxl ⊢
        simp [not_lt.mpr hxl.le]
    · rw [isMonochromatic_iff]
      intro x hx y hy
      by_contra hcol
      obtain ⟨hxS, hxsig⟩ := Finset.mem_filter.mp hx
      obtain ⟨hyS, hysig⟩ := Finset.mem_filter.mp hy
      obtain ⟨l, hlL, hsep⟩ := (linesSeparate_iff.mp hL).2 x hxS y hyS hcol
      have hsame : signVec x ⟨l, hlL⟩ = signVec y ⟨l, hlL⟩ :=
        congr_fun (hxsig.trans hysig.symm) ⟨l, hlL⟩
      rcases Line2D.strictlySeparates_iff.mp hsep with ⟨hx_neg, hy_pos⟩ | ⟨hx_pos, hy_neg⟩
      · have h1 : signVec x ⟨l, hlL⟩ = false := by simp [signVec, not_lt.mpr hx_neg.le]
        have h2 : signVec y ⟨l, hlL⟩ = true := by simp [signVec, hy_pos]
        rw [h1, h2] at hsame; exact Bool.noConfusion hsame
      · have h1 : signVec x ⟨l, hlL⟩ = true := by simp [signVec, hx_pos]
        have h2 : signVec y ⟨l, hlL⟩ = false := by simp [signVec, not_lt.mpr hy_neg.le]
        rw [h1, h2] at hsame; exact Bool.noConfusion hsame
  · -- `P.biUnion id = S`.
    ext p
    simp only [Finset.mem_biUnion, id_eq]
    constructor
    · rintro ⟨I, hI, hpI⟩
      rcases Finset.mem_image.mp hI with ⟨σ, _, rfl⟩
      exact (Finset.mem_filter.mp hpI).1
    · intro hpS
      refine ⟨cell (signVec p), Finset.mem_image.mpr
        ⟨signVec p, Finset.mem_image.mpr ⟨p, hpS, rfl⟩, rfl⟩,
        Finset.mem_filter.mpr ⟨hpS, rfl⟩⟩
  · -- Pairwise disjoint convex hulls.
    intro I hI J hJ hIJ
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hI) with ⟨σ₁, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hJ) with ⟨σ₂, _, rfl⟩
    have hσne : σ₁ ≠ σ₂ := fun h ↦ hIJ (by rw [h])
    have hex_l : ∃ l : L, σ₁ l ≠ σ₂ l := by
      by_contra hall; push Not at hall; exact hσne (funext hall)
    obtain ⟨l, hlne⟩ := hex_l
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    have h1 := hcell_hull_sub σ₁ hz₁ l
    have h2 := hcell_hull_sub σ₂ hz₂ l
    cases hσ1 : σ₁ l <;> cases hσ2 : σ₂ l
    · exact hlne (hσ1.trans hσ2.symm)
    · simp only [hσ1, Bool.false_eq_true, ↓reduceIte] at h1
      simp only [hσ2, ↓reduceIte] at h2; linarith
    · simp only [hσ1, ↓reduceIte] at h1
      simp only [hσ2, Bool.false_eq_true, ↓reduceIte] at h2; linarith
    · exact hlne (hσ1.trans hσ2.symm)
  · -- Cardinality bound `P.card ≤ 1 + L.card * (L.card + 1) / 2`.
    have hhit_ne : ∀ σ ∈ S_hit, (openCell L σ).Nonempty := by
      intro σ hσ
      rcases Finset.mem_image.mp hσ with ⟨p, hpS, rfl⟩
      exact ⟨p, hmem_open p hpS⟩
    exact Finset.card_image_le.trans (card_nonempty_openCells_le L S_hit hhit_ne)

/-! ### Part 2: Line-Greedy Set Cover and Logarithmic Line Bound -/

/-- Ordered pairs of points in `S` with distinct colors. -/
noncomputable def heteroPairs {α : Type*} (S : Finset Point) (col : Point → α) :
    Finset (Point × Point) := by
  classical
  exact (S ×ˢ S).filter fun pq ↦ col pq.1 ≠ col pq.2

theorem mem_heteroPairs_iff {α : Type*} {S : Finset Point} {col : Point → α}
    {pq : Point × Point} :
    pq ∈ heteroPairs S col ↔ pq.1 ∈ S ∧ pq.2 ∈ S ∧ col pq.1 ≠ col pq.2 := by
  classical
  simp only [heteroPairs, Finset.mem_filter, Finset.mem_product, and_assoc]

/-- The set of heterochromatic pairs in `(S, col)` strictly separated by line `l`. -/
noncomputable def lineCut {α : Type*} (S : Finset Point) (col : Point → α) (l : Line2D) :
    Finset (Point × Point) := by
  classical
  exact (heteroPairs S col).filter fun pq ↦ l.StrictlySeparates pq.1 pq.2

theorem mem_lineCut_iff {α : Type*} {S : Finset Point} {col : Point → α} {l : Line2D}
    {pq : Point × Point} :
    pq ∈ lineCut S col l ↔ pq ∈ heteroPairs S col ∧ l.StrictlySeparates pq.1 pq.2 := by
  classical
  simp only [lineCut, Finset.mem_filter]

/-- Heterochromatic pairs already separated by the first `t` lines of `L`. -/
noncomputable def separatedBefore {α : Type*} (S : Finset Point) (col : Point → α)
    (L : List Line2D) (t : ℕ) : Finset (Point × Point) := by
  classical
  exact (L.take t).toFinset.biUnion (lineCut S col)

theorem mem_separatedBefore_iff {α : Type*} {S : Finset Point} {col : Point → α}
    {L : List Line2D} {t : ℕ} {pq : Point × Point} :
    pq ∈ separatedBefore S col L t ↔
      ∃ j : ℕ, ∃ hj : j < min t L.length,
        pq ∈ lineCut S col (L[j]'(lt_of_lt_of_le hj (min_le_right _ _))) := by
  classical
  simp only [separatedBefore, Finset.mem_biUnion, List.mem_toFinset]
  constructor
  · rintro ⟨l, hl, hpq⟩
    rw [List.mem_iff_getElem] at hl
    rcases hl with ⟨j, hj, rfl⟩
    have hj_min : j < min t L.length := by rwa [List.length_take] at hj
    refine ⟨j, hj_min, ?_⟩
    have hget : (L.take t)[j] = L[j]'(lt_of_lt_of_le hj_min (min_le_right _ _)) := List.getElem_take
    rwa [← hget]
  · rintro ⟨j, hj, hpq⟩
    have hj' : j < (L.take t).length := by rw [List.length_take]; exact hj
    refine ⟨(L.take t)[j], List.getElem_mem hj', ?_⟩
    have hget : (L.take t)[j] = L[j]'(lt_of_lt_of_le hj (min_le_right _ _)) := List.getElem_take
    rwa [hget]

/-- A list of lines `L` is a **line-greedy run** on `(S, col)` (`main.tex:637-638`) if:
1. every line `l ∈ L` avoids `S`,
2. `L` separates all heterochromatic pairs in `(S, col)`, and
3. at every step `t < L.length`, `L[t]` separates at least one previously unseparated
   heterochromatic pair and maximizes the number of newly separated heterochromatic pairs over all
   lines avoiding `S`. -/
def IsLineGreedyRun {α : Type*} (S : Finset Point) (col : Point → α) (L : List Line2D) : Prop :=
  (∀ l ∈ L, ∀ p ∈ S, l.eval p ≠ 0) ∧
  (∀ pq ∈ heteroPairs S col, ∃ l ∈ L, pq ∈ lineCut S col l) ∧
  (∀ t (ht : t < L.length),
    let R := heteroPairs S col \ separatedBefore S col L t
    (lineCut S col L[t] ∩ R).Nonempty ∧
    ∀ l : Line2D, (∀ p ∈ S, l.eval p ≠ 0) →
      (lineCut S col l ∩ R).card ≤ (lineCut S col L[t] ∩ R).card)

theorem isLineGreedyRun_iff {α : Type*} {S : Finset Point} {col : Point → α}
    {L : List Line2D} :
    IsLineGreedyRun S col L ↔
      (∀ l ∈ L, ∀ p ∈ S, l.eval p ≠ 0) ∧
      (∀ pq ∈ heteroPairs S col, ∃ l ∈ L, pq ∈ lineCut S col l) ∧
      (∀ t (ht : t < L.length),
        let R := heteroPairs S col \ separatedBefore S col L t
        (lineCut S col L[t] ∩ R).Nonempty ∧
        ∀ l : Line2D, (∀ p ∈ S, l.eval p ≠ 0) →
          (lineCut S col l ∩ R).card ≤ (lineCut S col L[t] ∩ R).card) :=
  Iff.rfl

/-- Every line-greedy run `L` induces a valid separating line set `L.toFinset`. -/
theorem IsLineGreedyRun.linesSeparate {α : Type*} {S : Finset Point} {col : Point → α}
    {L : List Line2D} (hL : IsLineGreedyRun S col L) :
    LinesSeparate S col (by classical exact L.toFinset) := by
  classical
  rw [linesSeparate_iff, linesAvoid_iff]
  refine ⟨fun l hl p hp ↦ hL.1 l (List.mem_toFinset.mp hl) p hp, fun p hp q hq hcol ↦ ?_⟩
  obtain ⟨l, hl, hcut⟩ := hL.2.1 (p, q) (mem_heteroPairs_iff.mpr ⟨hp, hq, hcol⟩)
  exact ⟨l, List.mem_toFinset.mpr hl, (mem_lineCut_iff.mp hcut).2⟩

/-- Existence of a line-greedy run on any finite colored point set `(S, col)`. -/
theorem exists_isLineGreedyRun {α : Type*} (S : Finset Point) (col : Point → α) :
    ∃ L : List Line2D, IsLineGreedyRun S col L := by
  classical
  let U := heteroPairs S col
  let cuts : Finset (Finset (Point × Point)) :=
    U.powerset.filter fun A ↦ ∃ l : Line2D, (∀ p ∈ S, l.eval p ≠ 0) ∧ lineCut S col l = A
  have hrep : ∀ A : {x // x ∈ cuts},
      ∃ l : Line2D, (∀ p ∈ S, l.eval p ≠ 0) ∧ lineCut S col l = A.1 :=
    fun A ↦ (Finset.mem_filter.mp A.2).2
  choose rep hrep_av hrep_cut using hrep
  let J : List Line2D := cuts.attach.toList.map rep
  have hJ_av : ∀ l ∈ J, ∀ p ∈ S, l.eval p ≠ 0 := by
    intro l hl
    rcases List.mem_map.mp hl with ⟨A, _, rfl⟩
    exact hrep_av A
  have hJ_all : ∀ l : Line2D, (∀ p ∈ S, l.eval p ≠ 0) →
    ∃ l' ∈ J, lineCut S col l' = lineCut S col l := by
    intro l hl
    have hmem : lineCut S col l ∈ cuts := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr fun pq hpq ↦ (mem_lineCut_iff.mp hpq).1, l, hl, rfl⟩
    refine ⟨rep ⟨lineCut S col l, hmem⟩,
      List.mem_map.mpr ⟨⟨lineCut S col l, hmem⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _),
        rfl⟩,
      hrep_cut ⟨lineCut S col l, hmem⟩⟩
  let w : Line2D → ℝ := fun _ ↦ 1
  let L := Cslib.Algorithms.Lean.SetCover.greedy (lineCut S col) w J U
  have hcov_U : ∀ pq ∈ U, ∃ l ∈ J, pq ∈ lineCut S col l := by
    intro pq hpq
    obtain ⟨hpS, hqS, hcol⟩ := mem_heteroPairs_iff.mp hpq
    obtain ⟨l, hav, hsep⟩ := exists_line2D_avoiding_separating S (fun h ↦ hcol (congr_arg col h))
    obtain ⟨l', hl'J, hcut_eq⟩ := hJ_all l hav
    exact ⟨l', hl'J, hcut_eq.symm ▸ mem_lineCut_iff.mpr ⟨hpq, hsep⟩⟩
  have hL_av : ∀ l ∈ L, ∀ p ∈ S, l.eval p ≠ 0 := fun l hl ↦
    hJ_av l (Cslib.Algorithms.Lean.SetCover.greedy_subset hl)
  have hL_cov : ∀ pq ∈ U, ∃ l ∈ L, pq ∈ lineCut S col l := by
    intro pq hpq
    have hcov := Cslib.Algorithms.Lean.SetCover.greedy_covers (S := lineCut S col) (w := w)
      (J := J) (U := U) hcov_U pq hpq
    exact hcov
  have hloop : ∀ (k : ℕ) (R : Finset (Point × Point)) (pref : List Line2D),
      R = U \ pref.toFinset.biUnion (lineCut S col) →
      ∀ t (ht : t < (Cslib.Algorithms.Lean.SetCover.greedyLoop (lineCut S col) w J k R).length),
        let L' := pref ++ Cslib.Algorithms.Lean.SetCover.greedyLoop (lineCut S col) w J k R
        let idx := pref.length + t
        let R_t := U \ separatedBefore S col L' idx
        (lineCut S col (L'[idx]'(by simp [L', idx]; omega)) ∩ R_t).Nonempty ∧
        ∀ l : Line2D, (∀ p ∈ S, l.eval p ≠ 0) →
          (lineCut S col l ∩ R_t).card ≤
          (lineCut S col (L'[idx]'(by simp [L', idx]; omega)) ∩ R_t).card := by
    intro k
    induction k with
    | zero => intro R pref _ t ht; simp [Cslib.Algorithms.Lean.SetCover.greedyLoop] at ht
    | succ k ih =>
      intro R pref hR t ht
      generalize hLs : Cslib.Algorithms.Lean.SetCover.greedyLoop (lineCut S col) w J (k + 1) R =
        Ls at ht ⊢
      simp only [Cslib.Algorithms.Lean.SetCover.greedyLoop] at hLs
      cases hbest : Cslib.Algorithms.Lean.SetCover.bestSet (lineCut S col) w J R with
      | none => rw [hbest] at hLs; subst hLs; simp at ht
      | some l₀ =>
        rw [hbest] at hLs; subst hLs
        obtain ⟨hl₀J, hl₀_ne, hl₀_min⟩ := Cslib.Algorithms.Lean.SetCover.bestSet_spec hbest
        cases t with
        | zero =>
          have hL'_idx : (pref ++ l₀ ::
              Cslib.Algorithms.Lean.SetCover.greedyLoop (lineCut S col) w J k
                (R \ lineCut S col l₀))[pref.length + 0]'(by simp) = l₀ := by simp
          have hR_eq : U \ separatedBefore S col
              (pref ++ l₀ :: Cslib.Algorithms.Lean.SetCover.greedyLoop (lineCut S col) w J k
                (R \ lineCut S col l₀)) (pref.length + 0) = R := by
            rw [hR]; congr 1; unfold separatedBefore; simp
          dsimp only
          rw [hL'_idx, hR_eq]
          refine ⟨hl₀_ne, fun l hl ↦ ?_⟩
          obtain ⟨l', hl'J, hcut_eq⟩ := hJ_all l hl
          rw [← hcut_eq]
          by_cases hne' : (lineCut S col l' ∩ R).Nonempty
          · have hmin := hl₀_min l' hl'J hne'
            simp only [Cslib.Algorithms.Lean.SetCover.costPerUncovered, w] at hmin
            have hp1 : (0 : ℝ) < (lineCut S col l₀ ∩ R).card := by exact_mod_cast hl₀_ne.card_pos
            have hp2 : (0 : ℝ) < (lineCut S col l' ∩ R).card := by exact_mod_cast hne'.card_pos
            have hle : ((lineCut S col l' ∩ R).card : ℝ) ≤ ((lineCut S col l₀ ∩ R).card : ℝ) :=
              (one_div_le_one_div hp1 hp2).mp hmin
            exact_mod_cast hle
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne']; simp
        | succ t =>
          have hR' : R \ lineCut S col l₀ =
            U \ (pref ++ [l₀]).toFinset.biUnion (lineCut S col) := by
            rw [hR]; ext pq
            simp only [Finset.mem_sdiff, Finset.mem_biUnion, List.mem_toFinset, List.mem_append,
              List.mem_singleton, not_exists, not_and]
            constructor
            · rintro ⟨⟨h1, h2⟩, h3⟩
              refine ⟨h1, fun l hl ↦ ?_⟩
              rcases hl with hl | rfl
              · exact h2 l hl
              · exact h3
            · rintro ⟨h1, h2⟩
              exact ⟨⟨h1, fun l hl ↦ h2 l (Or.inl hl)⟩, h2 l₀ (Or.inr rfl)⟩
          have hrec := ih (R \ lineCut S col l₀) (pref ++ [l₀]) hR' t (by simp at ht; omega)
          have hEqList : pref ++ l₀ ::
              Cslib.Algorithms.Lean.SetCover.greedyLoop (lineCut S col) w J k
                (R \ lineCut S col l₀) =
              (pref ++ [l₀]) ++ Cslib.Algorithms.Lean.SetCover.greedyLoop (lineCut S col) w J k
                (R \ lineCut S col l₀) := by simp
          have hEqIdx : pref.length + (t + 1) = (pref ++ [l₀]).length + t := by simp; omega
          simpa only [hEqList, hEqIdx] using hrec
  refine ⟨L, hL_av, hL_cov, fun t ht ↦ ?_⟩
  simpa only [L, U, Cslib.Algorithms.Lean.SetCover.greedy, List.nil_append, List.length_nil,
    zero_add] using hloop U.card U [] (by simp) t ht

/-- **Logarithmic Line-Greedy Bound** (`main.tex:638`, `main.tex:672`):
Every line-greedy run `L` on `(S, col)` satisfies
`(L.length : ℝ) ≤ (1 + 2 * Real.log S.card) * (optLines S col : ℝ)` via
`Cslib.Algorithms.Lean.SetCover.sum_greedy_le_one_add_log_mul`. -/
theorem lineGreedy_length_le {α : Type*}
    {S : Finset Point} {col : Point → α}
    {L : List Line2D} (hL : IsLineGreedyRun S col L) :
    (L.length : ℝ) ≤ (1 + 2 * Real.log S.card) * (optLines S col : ℝ) := by
  classical
  let U := heteroPairs S col
  obtain ⟨C, hC_sep, hC_card⟩ := exists_optLines S col
  let J : List Line2D := L ++ C.toList
  let w : Line2D → ℝ := fun _ ↦ 1
  have hJ_av : ∀ l ∈ J, ∀ p ∈ S, l.eval p ≠ 0 := by
    intro l hl
    rcases List.mem_append.mp hl with h1 | h2
    · exact hL.1 l h1
    · exact linesAvoid_iff.mp (linesSeparate_iff.mp hC_sep).1 l (Finset.mem_toList.mp h2)
  have hgreedy_eq : ∀ (t : ℕ) (ht : t ≤ L.length) (k : ℕ)
      (hk : (U \ separatedBefore S col L t).card ≤ k),
      Cslib.Algorithms.Lean.SetCover.greedyLoop (lineCut S col) w J k
        (U \ separatedBefore S col L t) = L.drop t := by
    intro t ht k hk
    induction k generalizing t with
    | zero =>
      have hR0 : U \ separatedBefore S col L t = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hk)
      have ht_eq : t = L.length := by
        by_contra hne
        have hlt : t < L.length := lt_of_le_of_ne ht hne
        obtain ⟨pq, hpq⟩ := (hL.2.2 t hlt).1
        rw [hR0] at hpq; simp at hpq
      subst ht_eq
      simp [Cslib.Algorithms.Lean.SetCover.greedyLoop]
    | succ k ih =>
      by_cases hteq : t = L.length
      · subst hteq
        have hR0 : U \ separatedBefore S col L L.length = ∅ := by
          rw [Finset.sdiff_eq_empty_iff_subset]
          intro pq hpq
          obtain ⟨l, hlL, hcut⟩ := hL.2.1 pq hpq
          unfold separatedBefore
          rw [List.take_length]
          exact Finset.mem_biUnion.mpr ⟨l, List.mem_toFinset.mpr hlL, hcut⟩
        simp only [Cslib.Algorithms.Lean.SetCover.greedyLoop, List.drop_length]
        have hnone : Cslib.Algorithms.Lean.SetCover.bestSet (lineCut S col) w J
            (U \ separatedBefore S col L L.length) = none := by
          rw [Cslib.Algorithms.Lean.SetCover.bestSet_eq_none_iff]
          intro l _; rw [hR0]; simp
        rw [hnone]
      · have hlt : t < L.length := lt_of_le_of_ne ht hteq
        let R := U \ separatedBefore S col L t
        have hstep := hL.2.2 t hlt
        have hbest : Cslib.Algorithms.Lean.SetCover.bestSet (lineCut S col) w J R = some L[t] := by
          unfold Cslib.Algorithms.Lean.SetCover.bestSet
          have hsplit : J = L.take t ++ (L[t] :: (L.drop (t + 1) ++ C.toList)) := by
            rw [← List.cons_append, ← List.append_assoc, List.cons_getElem_drop_succ (h := hlt),
              List.take_append_drop]
          have hfilt_take : (L.take t).filter (fun l ↦ decide (lineCut S col l ∩ R).Nonempty) =
              [] := by
            rw [List.filter_eq_nil_iff]
            intro l hl
            simp only [decide_eq_true_eq, Finset.not_nonempty_iff_eq_empty]
            ext pq
            simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
            intro hcut hpqR
            exact (Finset.mem_sdiff.mp hpqR).2
              (Finset.mem_biUnion.mpr ⟨l, List.mem_toFinset.mpr hl, hcut⟩)
          have hfilt_eq : J.filter (fun l ↦ decide (lineCut S col l ∩ R).Nonempty) =
              L[t] :: (L.drop (t + 1) ++ C.toList).filter
                (fun l ↦ decide (lineCut S col l ∩ R).Nonempty) := by
            rw [hsplit, List.filter_append, hfilt_take, List.nil_append, List.filter_cons]
            have hne_t : (lineCut S col L[t] ∩ R).Nonempty := hstep.1
            simp only [hne_t, decide_true, ↓reduceIte]
          rw [hfilt_eq, List.argmin_cons]
          cases hrest : ((L.drop (t + 1) ++ C.toList).filter
              (fun l ↦ decide (lineCut S col l ∩ R).Nonempty)).argmin
              (Cslib.Algorithms.Lean.SetCover.costPerUncovered (lineCut S col) w R) with
          | none => rfl
          | some c =>
            dsimp only
            have hc_mem := List.mem_filter.mp (List.argmin_mem hrest)
            have hc_J : c ∈ J := by
              rw [hsplit]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hc_mem.1)
            have hc_ne : (lineCut S col c ∩ R).Nonempty := of_decide_eq_true hc_mem.2
            have hle_card : (lineCut S col c ∩ R).card ≤ (lineCut S col L[t] ∩ R).card :=
              hstep.2 c (hJ_av c hc_J)
            have hle_cost :
                Cslib.Algorithms.Lean.SetCover.costPerUncovered (lineCut S col) w R L[t] ≤
                Cslib.Algorithms.Lean.SetCover.costPerUncovered (lineCut S col) w R c := by
              simp only [Cslib.Algorithms.Lean.SetCover.costPerUncovered, w]
              have hp1 : (0 : ℝ) < (lineCut S col L[t] ∩ R).card := by
                exact_mod_cast hstep.1.card_pos
              have hp2 : (0 : ℝ) < (lineCut S col c ∩ R).card := by
                exact_mod_cast hc_ne.card_pos
              rw [one_div_le_one_div hp1 hp2]
              exact_mod_cast hle_card
            simp only [not_lt.mpr hle_cost, ↓reduceIte]
        have hR_next : R \ lineCut S col L[t] = U \ separatedBefore S col L (t + 1) := by
          ext pq
          simp only [R, Finset.mem_sdiff, mem_separatedBefore_iff]
          constructor
          · rintro ⟨⟨hpqU, hnot⟩, hnot_t⟩
            refine ⟨hpqU, ?_⟩
            rintro ⟨j, hj, hpqj⟩
            have hj_le : j ≤ t := by have := lt_of_lt_of_le hj (min_le_left _ _); omega
            rcases eq_or_lt_of_le hj_le with rfl | hjt
            · exact hnot_t hpqj
            · exact hnot ⟨j, lt_min hjt (lt_of_lt_of_le hj (min_le_right _ _)), hpqj⟩
          · rintro ⟨hpqU, hnot⟩
            refine ⟨⟨hpqU, ?_⟩, ?_⟩
            · rintro ⟨j, hj, hpqj⟩
              exact hnot ⟨j,
                lt_min ((lt_of_lt_of_le hj (min_le_left _ _)).trans (Nat.lt_succ_self t))
                  (lt_of_lt_of_le hj (min_le_right _ _)), hpqj⟩
            · intro hpqt
              exact hnot ⟨t, lt_min (Nat.lt_succ_self t) hlt, hpqt⟩
        have hk_next : (U \ separatedBefore S col L (t + 1)).card ≤ k := by
          rw [← hR_next]
          have hRcard : R.card ≤ k + 1 := hk
          have h1 := Finset.card_sdiff_add_card_inter R (lineCut S col L[t])
          have h2 := (Finset.inter_comm R (lineCut S col L[t]) ▸ hstep.1).card_pos
          omega
        change Cslib.Algorithms.Lean.SetCover.greedyLoop (lineCut S col) w J (k + 1) R = L.drop t
        simp only [Cslib.Algorithms.Lean.SetCover.greedyLoop, hbest]
        rw [hR_next, ih (t + 1) hlt hk_next, List.cons_getElem_drop_succ]
  have hgreedy_L : Cslib.Algorithms.Lean.SetCover.greedy (lineCut S col) w J U = L := by
    have hcov0 : separatedBefore S col L 0 = ∅ := by simp [separatedBefore]
    have h := hgreedy_eq 0 (Nat.zero_le _) U.card (by simp [hcov0])
    simpa [Cslib.Algorithms.Lean.SetCover.greedy, hcov0] using h
  have hU_card : U.card ≤ S.card ^ 2 := by
    calc U.card ≤ (S ×ˢ S).card := Finset.card_filter_le _ _
      _ = S.card ^ 2 := by rw [Finset.card_product, sq]
  have hbound := Cslib.Algorithms.Lean.SetCover.sum_greedy_le_one_add_log_mul
    (S := lineCut S col) (w := w) (J := J) (U := U) (C := C) (d := S.card ^ 2)
    (fun _ _ ↦ zero_le_one)
    (fun l hl ↦ List.mem_append_right _ (Finset.mem_toList.mpr hl))
    (fun pq hpq ↦ by
      obtain ⟨hpS, hqS, hcol⟩ := mem_heteroPairs_iff.mp hpq
      obtain ⟨l, hlC, hsep⟩ := (linesSeparate_iff.mp hC_sep).2 pq.1 hpS pq.2 hqS hcol
      exact ⟨l, hlC, mem_lineCut_iff.mpr ⟨hpq, hsep⟩⟩)
    (fun l _ ↦ (Finset.card_le_card Finset.inter_subset_right).trans hU_card)
  rw [hgreedy_L] at hbound
  have hsum_L : (L.map w).sum = (L.length : ℝ) := by simp [w, List.sum_replicate]
  have hsum_C : ∑ _l ∈ C, w _l = (optLines S col : ℝ) := by simp [w, hC_card]
  have hlog : Real.log ((S.card ^ 2 : ℕ) : ℝ) = 2 * Real.log (S.card : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]; norm_num
  rw [hsum_L, hsum_C, hlog] at hbound
  exact hbound

/-! ### Part 3: Dual Relations and Lemma `lineGreedy` (`main.tex:663-673`) -/

/-- **Dual relation 1** (`main.tex:663`): an optimal island partition induces a separating line set
of cardinality `≤ 3 * optLines S col * (optLines S col + 1) / 2` (i.e. an `O(Opt_L)`-approximation
to `Opt_L`). -/
theorem optPartition_induces_optLines_approx {α : Type*}
    (S : Finset Point) (col : Point → α) :
    ∃ L : Finset Line2D,
      LinesSeparate S col L ∧
      L.card ≤ 3 * optLines S col * (optLines S col + 1) / 2 := by
  obtain ⟨L_opt, hL_opt, hL_card⟩ := exists_optLines S col
  obtain ⟨P_ind, hP_ind, hP_card⟩ := line_arrangement_induces_islandPartition hL_opt
  have hOptP_le : optPartition S col ≤ 1 + optLines S col * (optLines S col + 1) / 2 := by
    rw [← hL_card]; exact (optPartition_le_card hP_ind).trans hP_card
  by_cases h3 : 3 ≤ optPartition S col
  · obtain ⟨P, hP, hcardP⟩ := exists_optPartition S col
    obtain ⟨L, hLsep, hLle⟩ := exists_linesSeparate_of_islandPartition hP (hcardP.symm ▸ h3)
    refine ⟨L, hLsep, hLle.trans ?_⟩
    rw [hcardP]
    have hmul : 3 * optPartition S col ≤ 3 + 3 * (optLines S col * (optLines S col + 1) / 2) := by
      omega
    have heven : 2 ∣ optLines S col * (optLines S col + 1) := Nat.even_mul_succ_self _ |>.two_dvd
    have hdiv : 3 * (optLines S col * (optLines S col + 1) / 2) =
        3 * optLines S col * (optLines S col + 1) / 2 := by
      rcases heven with ⟨q, hq⟩
      rw [hq, Nat.mul_div_right _ two_pos, mul_assoc, hq,
        show 3 * (2 * q) = 2 * (3 * q) by ring, Nat.mul_div_right _ two_pos]
    omega
  · push Not at h3
    refine ⟨L_opt, hL_opt, ?_⟩
    rw [hL_card]
    have hle : optLines S col ≤ 3 * optLines S col * (optLines S col + 1) / 2 := by
      have : 2 * optLines S col ≤ 3 * optLines S col * (optLines S col + 1) := by nlinarith
      omega
    exact hle

/-- **Dual relation 2** (`main.tex:664`): an optimal set of separating lines induces an island
partition of cardinality at most `9 * optPartition S col ^ 2` (i.e. an `O(Opt_P)`-approximation
to `Opt_P` for nonempty `S`). -/
theorem optLines_induces_optPartition_approx {α : Type*}
    {S : Finset Point} {col : Point → α} (hne : S.Nonempty) :
    ∃ P : Finset (Finset Point),
      IsIslandPartition S col P ∧ P.card ≤ 9 * optPartition S col ^ 2 := by
  obtain ⟨L, hLsep, hLcard⟩ := exists_optLines S col
  obtain ⟨P, hP, hPcard⟩ := line_arrangement_induces_islandPartition hLsep
  refine ⟨P, hP, hPcard.trans ?_⟩
  rw [hLcard]
  have hOpt_pos : 1 ≤ optPartition S col := optPartition_pos_of_nonempty hne
  have hquad : ∀ m : ℕ, 1 + m * (m + 1) / 2 ≤ 1 + m ^ 2 := fun m ↦ by
    have : m * (m + 1) ≤ 2 * m ^ 2 := by nlinarith
    omega
  by_cases h3 : 3 ≤ optPartition S col
  · have hL3 := optLines_le_three_mul_optPartition_sub_six (S := S) (col := col) h3
    have h1 := hquad (optLines S col)
    have h2 : optLines S col ^ 2 ≤ (3 * optPartition S col - 6) ^ 2 := Nat.pow_le_pow_left hL3 2
    have h3' : 1 + (3 * optPartition S col - 6) ^ 2 ≤ 9 * optPartition S col ^ 2 := by
      have : 3 * optPartition S col - 6 + 6 = 3 * optPartition S col := by omega
      nlinarith
    omega
  · have hcase : optPartition S col = 1 ∨ optPartition S col = 2 := by omega
    rcases hcase with h1 | h2
    · rw [optLines_eq_zero_of_optPartition_le_one (S := S) (col := col) (by omega), h1]; norm_num
    · have hle1 := optLines_le_one_of_optPartition_eq_two (S := S) (col := col) h2
      rw [h2]
      have : optLines S col * (optLines S col + 1) ≤ 2 := by nlinarith
      omega

/-- **Lemma `lineGreedy`** (`main.tex:668-670`):
For every nonempty colored point set `(S, col)` and every line-greedy run `L` on `(S, col)`,
the faces of the arrangement `L` induce a monochromatic island partition `P` of `(S, col)` with
`P.card ≤ 1 + L.toFinset.card * (L.toFinset.card + 1) / 2` and
`(P.card : ℝ) ≤ (36 * (optPartition S col : ℝ) * (1 + Real.log S.card) ^ 2) * optPartition S col`,
yielding an `O(Opt_P * log^2 n)`-approximation to the minimum-cardinality island partition. -/
theorem lineGreedy_approxRatio {α : Type*}
    {S : Finset Point} {col : Point → α} (hne : S.Nonempty)
    {L : List Line2D} (hL : IsLineGreedyRun S col L) :
    ∃ P : Finset (Finset Point),
      IsIslandPartition S col P ∧
      P.card ≤ 1 + (by classical exact L.toFinset.card) *
        ((by classical exact L.toFinset.card) + 1) / 2 ∧
      (P.card : ℝ) ≤
        (36 * (optPartition S col : ℝ) * (1 + Real.log S.card) ^ 2) *
          (optPartition S col : ℝ) := by
  classical
  obtain ⟨P, hP, hPcard⟩ := line_arrangement_induces_islandPartition hL.linesSeparate
  refine ⟨P, hP, hPcard, ?_⟩
  have h1S : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hne.card_pos
  have hlog_nn : 0 ≤ Real.log (S.card : ℝ) := Real.log_nonneg h1S
  let B : ℝ := 1 + Real.log (S.card : ℝ)
  have hB1 : 1 ≤ B := by dsimp only [B]; linarith
  have hBsq1 : 1 ≤ B ^ 2 := by nlinarith
  have hm_le_len : L.toFinset.card ≤ L.length := List.toFinset_card_le L
  have hlen_le : (L.length : ℝ) ≤ 2 * B * (optLines S col : ℝ) := by
    have h1 := lineGreedy_length_le hL
    have h2 : 1 + 2 * Real.log (S.card : ℝ) ≤ 2 * B := by dsimp only [B]; linarith
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _))
  have hm_le : (L.toFinset.card : ℝ) ≤ 2 * B * (optLines S col : ℝ) :=
    (Nat.cast_le.mpr hm_le_len).trans hlen_le
  have hP_le_sq : (P.card : ℝ) ≤ 1 + (L.toFinset.card : ℝ) ^ 2 := by
    have hnat : P.card ≤ 1 + L.toFinset.card ^ 2 := by
      have : L.toFinset.card * (L.toFinset.card + 1) ≤ 2 * L.toFinset.card ^ 2 := by nlinarith
      omega
    have hcast : (P.card : ℝ) ≤ ((1 + L.toFinset.card ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    push_cast at hcast; exact hcast
  have hOpt_pos : 1 ≤ optPartition S col := optPartition_pos_of_nonempty hne
  by_cases h1 : optPartition S col ≤ 1
  · have hL0 : optLines S col = 0 := optLines_eq_zero_of_optPartition_le_one h1
    rw [hL0, Nat.cast_zero, mul_zero] at hm_le
    have hm0 : (L.toFinset.card : ℝ) = 0 := le_antisymm hm_le (Nat.cast_nonneg _)
    rw [hm0, zero_pow two_ne_zero, add_zero] at hP_le_sq
    have hOpt1 : (1 : ℝ) ≤ (optPartition S col : ℝ) := by exact_mod_cast hOpt_pos
    change (P.card : ℝ) ≤ (36 * (optPartition S col : ℝ) * B ^ 2) * (optPartition S col : ℝ)
    have h1' : 1 ≤ (optPartition S col : ℝ) * (optPartition S col : ℝ) := by nlinarith
    have h2' : 1 ≤ (optPartition S col : ℝ) * (optPartition S col : ℝ) * B ^ 2 := by nlinarith
    linarith
  · by_cases h2 : optPartition S col = 2
    · have hL1 : optLines S col ≤ 1 := optLines_le_one_of_optPartition_eq_two h2
      have hL1r : (optLines S col : ℝ) ≤ 1 := by exact_mod_cast hL1
      have hm_le2 : (L.toFinset.card : ℝ) ≤ 2 * B := by nlinarith
      have hmsq : (L.toFinset.card : ℝ) ^ 2 ≤ (2 * B) ^ 2 :=
        sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) L.toFinset.card]) hm_le2
      change (P.card : ℝ) ≤ (36 * (optPartition S col : ℝ) * B ^ 2) * (optPartition S col : ℝ)
      rw [h2]; push_cast
      nlinarith
    · have h3 : 3 ≤ optPartition S col := by omega
      have hL3 : optLines S col ≤ 3 * optPartition S col - 6 :=
        optLines_le_three_mul_optPartition_sub_six h3
      have hL3r : (optLines S col : ℝ) ≤ 3 * ((optPartition S col : ℝ) - 2) := by
        have hcast : (optLines S col : ℝ) ≤ ((3 * optPartition S col - 6 : ℕ) : ℝ) :=
          Nat.cast_le.mpr hL3
        have hsub : ((3 * optPartition S col - 6 : ℕ) : ℝ) =
            3 * (optPartition S col : ℝ) - 6 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        linarith
      have hm_le3 : (L.toFinset.card : ℝ) ≤ 6 * B * ((optPartition S col : ℝ) - 2) := by
        have : 2 * B * (optLines S col : ℝ) ≤ 2 * B * (3 * ((optPartition S col : ℝ) - 2)) :=
          mul_le_mul_of_nonneg_left hL3r (by linarith)
        linarith
      have hOpt3 : (3 : ℝ) ≤ (optPartition S col : ℝ) := by exact_mod_cast h3
      have hmsq : (L.toFinset.card : ℝ) ^ 2 ≤
          (6 * B * ((optPartition S col : ℝ) - 2)) ^ 2 :=
        sq_le_sq' (by nlinarith [Nat.cast_nonneg (α := ℝ) L.toFinset.card]) hm_le3
      have hring1 : (6 * B * ((optPartition S col : ℝ) - 2)) ^ 2 =
          36 * B ^ 2 * ((optPartition S col : ℝ) - 2) ^ 2 := by ring
      have hring2 : (36 * (optPartition S col : ℝ) * B ^ 2) * (optPartition S col : ℝ) =
          36 * B ^ 2 * (optPartition S col : ℝ) ^ 2 := by ring
      rw [hring1] at hmsq
      change (P.card : ℝ) ≤ (36 * (optPartition S col : ℝ) * B ^ 2) * (optPartition S col : ℝ)
      rw [hring2]
      nlinarith

/-- Non-vacuity witness for `lineGreedy_approxRatio` on a 4-point 2-color planar instance. -/
theorem lineGreedy_nonvacuity_witness :
    ∃ (S : Finset Point) (col : Point → Bool) (L : List Line2D),
      S.Nonempty ∧ IsLineGreedyRun S col L ∧ 2 ≤ S.card ∧ 1 ≤ L.length := by
  let S : Finset Point := {pt 0 0, pt 1 0, pt 0 1, pt 1 1}
  let col : Point → Bool := fun p ↦ decide (p 0 < 1 / 2)
  obtain ⟨L, hL⟩ := exists_isLineGreedyRun S col
  refine ⟨S, col, L, ⟨pt 0 0, by simp [S]⟩, hL, ?_, ?_⟩
  · have hne : pt 0 0 ≠ pt 1 0 := fun h ↦ by
      have := congr_arg (fun p : Point ↦ p 0) h; simp at this
    have hsub : ({pt 0 0, pt 1 0} : Finset Point) ⊆ S := by
      intro x hx; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl <;> simp
    have h2 : ({pt 0 0, pt 1 0} : Finset Point).card = 2 := Finset.card_pair hne
    exact h2 ▸ Finset.card_le_card hsub
  · by_contra h0
    have hnil : L = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hpq : (pt 0 0, pt 1 0) ∈ heteroPairs S col := by
      refine mem_heteroPairs_iff.mpr ⟨by simp [S], by simp [S], ?_⟩
      simp [col]; norm_num
    obtain ⟨l, hl, _⟩ := hL.2.1 _ hpq
    rw [hnil] at hl; simp at hl

end Papers.arxiv_2402_13340
