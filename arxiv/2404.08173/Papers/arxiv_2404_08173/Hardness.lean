module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaehyun Koo, "Anarchy in the APSP:
   Algorithm and Hardness for Incorrect Implementation of Floyd-Warshall", arXiv:2404.08173,
   https://arxiv.org/abs/2404.08173, DOI: https://doi.org/10.4230/LIPIcs.FUN.2024.19. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.Query.FreeM
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2404_08173.MainTheorem
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# APSP Hardness of `Incorrect-APSP` (Lemma 5.3 & Theorem 5.1)

This module formalizes Section 5.1 of Jaehyun Koo, *Anarchy in the APSP: Algorithm and Hardness
for Incorrect Implementation of Floyd-Warshall* (`arXiv:2404.08173`), proving Lemma 5.3
(`lem:hard`) via the skyscraper decomposition and Theorem 5.1 (`thm:hard`:
`APSP ≤₃ Incorrect-APSP`, originally Theorem 1 of Brodnik–Grgurovič–Požar 2021).

It also establishes the shared query+overhead reduction framework `MatrixOracleQuery` (built on
`Cslib.FreeM`) used for both directions of the subcubic equivalence in `SubcubicEquiv.lean`.

## Main definitions

* `MatrixOracleQuery`, `MatrixOracleQuery.weight`, `chargeMatrixTicks`: query interface charging
  both oracle calls of arbitrary dimension `m` and elementary matrix operations (`O(n^2)` ticks).
* `IsApspOracle`, `IsIncorrectApspOracle`: honesty specifications for APSP and `Incorrect-APSP`
  oracles on graphs without negative cycles.
* `apspViaIncorrectApsp`: the 3-call reduction from `APSP` to `Incorrect-APSP` (`main.tex:707`).

## Main results

* `realized_ijkSeq_repeat_three`: **Lemma 5.3** (`lem:hard`) — every simple path on `Fin n` is
  realized by `(T_{ijk}(n))^3`.
* `isShortestDistances_ijkMatrix_three`: running Algorithm 2 three times computes the exact
  all-pairs shortest-distance matrix under `NoNegCycle`.
* `isShortestDistances_apspViaIncorrectApsp`, `cost_apspViaIncorrectApsp`,
  `cost_apspViaIncorrectApsp_le_rpow`: **Theorem 5.1** (`thm:hard`) — `APSP ≤₃ Incorrect-APSP`.
-/

public section

open MinTropical Cslib.Algorithms.ShortestPaths Cslib

namespace Papers.arxiv_2404_08173

/-! ### Skyscraper decomposition and Lemma 5.3 (`lem:hard`) -/

private theorem lex_lt_of_fst {n : ℕ} {a b i j : Fin n} (h : a < i) :
    (a : ℕ) * n + (b : ℕ) < (i : ℕ) * n + (j : ℕ) := by
  have hb := b.isLt
  have ha : (a : ℕ) + 1 ≤ (i : ℕ) := h
  nlinarith

private theorem lex_lt_of_snd {n : ℕ} {i b j : Fin n} (h : b < j) :
    (i : ℕ) * n + (b : ℕ) < (i : ℕ) * n + (j : ℕ) := by
  have : (b : ℕ) < (j : ℕ) := h
  omega

/-- Left-skyscraper half of Lemma 5.3 (`main.tex:699`): if a simple path `p₀ :: l` attains its
maximum vertex at the end `l.getLastD p₀`, then it is realized by
`ijkSeq n ++ ijkSeqUpTo n p₀ (l.getLastD p₀)`. -/
private theorem realized_two_of_max_end {n : ℕ} {p₀ : Fin n} {l : List (Fin n)}
    (hnd : (p₀ :: l).Nodup) (hmax : ∀ v ∈ p₀ :: l, v ≤ l.getLastD p₀) :
    Realized (ijkSeq n ++ ijkSeqUpTo n p₀ (l.getLastD p₀)) p₀ l := by
  induction hn : l.length using Nat.strong_induction_on generalizing p₀ l with
  | _ m ih =>
    by_cases hlen : l.length ≤ 1
    · exact .short _ _ _ hlen
    · by_cases hgt : ∃ v ∈ l.dropLast, p₀ < v
      · -- Pick the maximum interior vertex `v₀` (the last strict left skyscraper before the end).
        have hv₀_ex : ∃ v₀ ∈ l.dropLast, ∀ v ∈ l.dropLast, v ≤ v₀ := by
          let S : Finset (Fin n) := l.dropLast.toFinset
          have hS_ne : S.Nonempty := by
            obtain ⟨v, hv, _⟩ := hgt
            exact ⟨v, List.mem_toFinset.mpr hv⟩
          exact ⟨S.max' hS_ne, List.mem_toFinset.mp (Finset.max'_mem S hS_ne),
            fun v hv => Finset.le_max' S v (List.mem_toFinset.mpr hv)⟩
        obtain ⟨v₀, hv₀_drop, hv₀_max⟩ := hv₀_ex
        have hp₀_lt_v₀ : p₀ < v₀ := by
          obtain ⟨v, hv, hpv⟩ := hgt
          exact lt_of_lt_of_le hpv (hv₀_max v hv)
        obtain ⟨s, u, rfl⟩ := List.append_of_mem (List.dropLast_subset _ hv₀_drop)
        have hu_ne : u ≠ [] := by
          rintro rfl
          rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _),
            List.dropLast_singleton, List.append_nil] at hv₀_drop
          have hnd_l := (List.nodup_cons.mp hnd).2
          rw [List.nodup_append] at hnd_l
          exact hnd_l.2.2 v₀ hv₀_drop v₀ List.mem_cons_self rfl
        have hsplit : s ++ v₀ :: u = (s ++ [v₀]) ++ u := by simp
        have hlast₁ : (s ++ [v₀]).getLastD p₀ = v₀ := by simp
        set pend := (s ++ v₀ :: u).getLastD p₀
        have hv₀_lt_end : v₀ < pend := by
          have hv₀_le : v₀ ≤ pend := hmax v₀ (List.mem_cons_of_mem _ (by simp))
          have hv₀_ne : v₀ ≠ pend := by
            intro he
            rcases u.eq_nil_or_concat with rfl | ⟨u', lastu, rfl⟩
            · exact hu_ne rfl
            · rw [List.concat_eq_append] at hnd
              have hpend : pend = lastu := by
                simp only [pend, List.concat_eq_append]
                rw [show s ++ v₀ :: (u' ++ [lastu]) = (s ++ v₀ :: u') ++ [lastu] by simp,
                  List.getLastD_append, List.getLastD_cons, List.getLastD_nil]
              have hnd_v : (v₀ :: (u' ++ [lastu])).Nodup :=
                (List.nodup_cons.mp hnd).2.sublist (List.sublist_append_right s _)
              exact (List.nodup_cons.mp hnd_v).1 (by simp [he, hpend])
          exact lt_of_le_of_ne hv₀_le hv₀_ne
        -- Left half `p₀ :: (s ++ [v₀])` has max at end `v₀` and strictly shorter length.
        have hnd₁ : (p₀ :: (s ++ [v₀])).Nodup := hnd.sublist (by simp)
        have hmax₁ : ∀ v ∈ p₀ :: (s ++ [v₀]), v ≤ (s ++ [v₀]).getLastD p₀ := by
          rw [hlast₁]
          intro v hv
          rcases List.mem_cons.mp hv with rfl | hvs
          · exact hp₀_lt_v₀.le
          · rcases List.mem_append.mp hvs with hvs' | hv'
            · apply hv₀_max v
              rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]
              exact List.mem_append_left _ hvs'
            · simp only [List.mem_singleton] at hv'
              exact hv'.le
        have hlen₁ : (s ++ [v₀]).length < m := by
          rw [← hn]
          have : 0 < u.length := List.length_pos_iff.mpr hu_ne
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega
        have hr₁_up : Realized (ijkSeq n ++ ijkSeqUpTo n p₀ v₀) p₀ (s ++ [v₀]) := by
          simpa only [hlast₁] using ih (s ++ [v₀]).length hlen₁ hnd₁ hmax₁ rfl
        have hlex : (p₀ : ℕ) * n + (v₀ : ℕ) < (p₀ : ℕ) * n + (pend : ℕ) :=
          lex_lt_of_snd hv₀_lt_end
        have hr₁ : Realized (ijkSeq n ++ ijkSeqBefore n p₀ pend) p₀ (s ++ [v₀]) := by
          obtain ⟨rest, hrest⟩ := ijkSeqUpTo_prefix_ijkSeqBefore hlex
          rw [← hrest, ← List.append_assoc]
          exact hr₁_up.mono_append
        -- Right half `v₀ :: u` is a valley path (every interior vertex `≤ v₀ = min v₀ pend`),
        -- hence proper, hence realized in the first copy `ijkSeq n`.
        have hnd₂ : (v₀ :: u).Nodup :=
          hnd.sublist (List.sublist_cons_of_sublist _ (List.sublist_append_right s (v₀ :: u)))
        have hu_last : u.getLastD v₀ = pend := by
          simp only [pend, List.getLastD_append, List.getLastD_cons]
        have hval₂ : IsValleyPath v₀ u := by
          intro v hv
          rw [hu_last, min_eq_left hv₀_lt_end.le]
          apply hv₀_max v
          rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _),
            List.dropLast_cons_of_ne_nil hu_ne]
          exact List.mem_append_right _ (List.mem_cons_of_mem _ hv)
        have hr₂ : Realized (ijkSeq n ++ ijkSeqBefore n p₀ pend) v₀ u :=
          ((realized_ijkSeqUpTo_of_proper hnd₂ hu_last hval₂.isProperPath).mono_prefix
            (ijkSeqUpTo_prefix_ijkSeq _ _)).mono_append
        -- Glue `l₁ = s ++ [v₀]` and `l₂ = u` using `(p₀, pend, v₀) ∈ ijkBlock n p₀ pend`.
        rw [ijkSeqUpTo_eq_append, ← List.append_assoc, hsplit]
        have hmem_blk : (p₀, ((s ++ [v₀]) ++ u).getLastD p₀, v₀) ∈ ijkBlock n p₀ pend := by
          have hfull : ((s ++ [v₀]) ++ u).getLastD p₀ = pend := by rw [← hsplit]
          rw [hfull]
          exact mem_ijkBlock p₀ pend v₀
        obtain ⟨b₁, b₂, hblk⟩ := List.append_of_mem hmem_blk
        rw [hblk, ← List.append_assoc]
        simpa only [hlast₁] using
          realized_of_split_mem (T₁ := ijkSeq n ++ ijkSeqBefore n p₀ pend ++ b₁) (T₂ := b₂)
            (p₀ := p₀) (l₁ := s ++ [v₀]) (l₂ := u) (by simp) hu_ne
            hr₁.mono_append (hlast₁.symm ▸ hr₂.mono_append)
      · -- No interior vertex exceeds `p₀ ≤ l.getLastD p₀`, so `p₀ :: l` is valley hence proper.
        push Not at hgt
        have hval : IsValleyPath p₀ l := by
          intro v hv
          rw [min_eq_left (hmax p₀ List.mem_cons_self)]
          exact hgt v hv
        exact ((realized_ijkSeqUpTo_of_proper hnd rfl hval.isProperPath).mono_prefix
          (ijkSeqUpTo_prefix_ijkSeq _ _)).mono_append

/-- Right-skyscraper half of Lemma 5.3 (`main.tex:699`): if a simple path `p₀ :: l` attains its
maximum vertex at the start `p₀`, then it is realized by
`ijkSeq n ++ ijkSeqUpTo n p₀ (l.getLastD p₀)`. -/
private theorem realized_two_of_max_start {n : ℕ} {p₀ : Fin n} {l : List (Fin n)}
    (hnd : (p₀ :: l).Nodup) (hmax : ∀ v ∈ p₀ :: l, v ≤ p₀) :
    Realized (ijkSeq n ++ ijkSeqUpTo n p₀ (l.getLastD p₀)) p₀ l := by
  induction hn : l.length using Nat.strong_induction_on generalizing p₀ l with
  | _ m ih =>
    by_cases hlen : l.length ≤ 1
    · exact .short _ _ _ hlen
    · set pend := l.getLastD p₀
      by_cases hgt : ∃ v ∈ l.dropLast, pend < v
      · have hv₀_ex : ∃ v₀ ∈ l.dropLast, ∀ v ∈ l.dropLast, v ≤ v₀ := by
          let S : Finset (Fin n) := l.dropLast.toFinset
          have hS_ne : S.Nonempty := by
            obtain ⟨v, hv, _⟩ := hgt
            exact ⟨v, List.mem_toFinset.mpr hv⟩
          exact ⟨S.max' hS_ne, List.mem_toFinset.mp (Finset.max'_mem S hS_ne),
            fun v hv => Finset.le_max' S v (List.mem_toFinset.mpr hv)⟩
        obtain ⟨v₀, hv₀_drop, hv₀_max⟩ := hv₀_ex
        have hpend_lt_v₀ : pend < v₀ := by
          obtain ⟨v, hv, hlt⟩ := hgt
          exact lt_of_lt_of_le hlt (hv₀_max v hv)
        have hv₀_lt_p₀ : v₀ < p₀ := by
          have hle := hmax v₀ (List.mem_cons_of_mem _ (List.dropLast_subset _ hv₀_drop))
          have hne : v₀ ≠ p₀ := fun he =>
            (List.nodup_cons.mp hnd).1 (he ▸ List.dropLast_subset _ hv₀_drop)
          exact lt_of_le_of_ne hle hne
        obtain ⟨s, u, rfl⟩ := List.append_of_mem (List.dropLast_subset _ hv₀_drop)
        have hu_ne : u ≠ [] := by
          rintro rfl
          rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _),
            List.dropLast_singleton, List.append_nil] at hv₀_drop
          have hnd_l := (List.nodup_cons.mp hnd).2
          rw [List.nodup_append] at hnd_l
          exact hnd_l.2.2 v₀ hv₀_drop v₀ List.mem_cons_self rfl
        have hsplit : s ++ v₀ :: u = (s ++ [v₀]) ++ u := by simp
        have hlast₁ : (s ++ [v₀]).getLastD p₀ = v₀ := by simp
        have hu_last : u.getLastD v₀ = pend := by
          simp only [pend, List.getLastD_append, List.getLastD_cons]
        -- Left half `p₀ :: (s ++ [v₀])` is valley (interior `≤ v₀`), realized in copy 1.
        have hnd₁ : (p₀ :: (s ++ [v₀])).Nodup := hnd.sublist (by simp)
        have hval₁ : IsValleyPath p₀ (s ++ [v₀]) := by
          intro v hv
          rw [hlast₁, min_eq_right hv₀_lt_p₀.le]
          rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _),
            List.dropLast_singleton, List.append_nil] at hv
          apply hv₀_max v
          rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]
          exact List.mem_append_left _ hv
        have hr₁ : Realized (ijkSeq n ++ ijkSeqBefore n p₀ pend) p₀ (s ++ [v₀]) :=
          ((realized_ijkSeqUpTo_of_proper hnd₁ hlast₁ hval₁.isProperPath).mono_prefix
            (ijkSeqUpTo_prefix_ijkSeq _ _)).mono_append
        -- Right half `v₀ :: u` has max at start `v₀` and strictly shorter length.
        have hnd₂ : (v₀ :: u).Nodup :=
          hnd.sublist (List.sublist_cons_of_sublist _ (List.sublist_append_right s (v₀ :: u)))
        have hmax₂ : ∀ v ∈ v₀ :: u, v ≤ v₀ := by
          intro v hv
          rcases List.mem_cons.mp hv with rfl | hvu
          · exact le_rfl
          · rcases u.eq_nil_or_concat with rfl | ⟨u', lastu, rfl⟩
            · exact absurd hvu (by simp)
            · rw [List.concat_eq_append] at hvu hu_last
              rcases List.mem_append.mp hvu with hvu' | hv_last
              · apply hv₀_max v
                rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _),
                  List.dropLast_cons_of_ne_nil (by simp)]
                exact List.mem_append_right _ (List.mem_cons_of_mem _ (by
                  rw [List.concat_eq_append, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _),
                    List.dropLast_singleton, List.append_nil]
                  exact hvu'))
              · simp only [List.mem_singleton] at hv_last
                rw [List.getLastD_append, List.getLastD_cons, List.getLastD_nil] at hu_last
                rw [hv_last, hu_last]
                exact hpend_lt_v₀.le
        have hlen₂ : u.length < m := by
          rw [← hn]
          simp only [List.length_append, List.length_cons]
          omega
        have hr₂_up : Realized (ijkSeq n ++ ijkSeqUpTo n v₀ pend) v₀ u := by
          simpa only [hu_last] using ih u.length hlen₂ hnd₂ hmax₂ rfl
        have hlex : (v₀ : ℕ) * n + (pend : ℕ) < (p₀ : ℕ) * n + (pend : ℕ) :=
          lex_lt_of_fst hv₀_lt_p₀
        have hr₂ : Realized (ijkSeq n ++ ijkSeqBefore n p₀ pend) v₀ u := by
          obtain ⟨rest, hrest⟩ := ijkSeqUpTo_prefix_ijkSeqBefore hlex
          rw [← hrest, ← List.append_assoc]
          exact hr₂_up.mono_append
        -- Glue in `ijkBlock n p₀ pend`.
        rw [ijkSeqUpTo_eq_append, ← List.append_assoc, hsplit]
        have hmem_blk : (p₀, ((s ++ [v₀]) ++ u).getLastD p₀, v₀) ∈ ijkBlock n p₀ pend := by
          have hfull : ((s ++ [v₀]) ++ u).getLastD p₀ = pend := by rw [← hsplit]
          rw [hfull]
          exact mem_ijkBlock p₀ pend v₀
        obtain ⟨b₁, b₂, hblk⟩ := List.append_of_mem hmem_blk
        rw [hblk, ← List.append_assoc]
        simpa only [hlast₁] using
          realized_of_split_mem (T₁ := ijkSeq n ++ ijkSeqBefore n p₀ pend ++ b₁) (T₂ := b₂)
            (p₀ := p₀) (l₁ := s ++ [v₀]) (l₂ := u) (by simp) hu_ne
            hr₁.mono_append (hlast₁.symm ▸ hr₂.mono_append)
      · push Not at hgt
        have hval : IsValleyPath p₀ l := by
          intro v hv
          have hpend_le : pend ≤ p₀ := hmax pend (List.getLastD_mem_cons (l := l) (a := p₀))
          rw [min_eq_right hpend_le]
          exact hgt v hv
        exact ((realized_ijkSeqUpTo_of_proper hnd rfl hval.isProperPath).mono_prefix
          (ijkSeqUpTo_prefix_ijkSeq _ _)).mono_append

/-- **Lemma 5.3** (`lem:hard`, `main.tex:685-702`): every simple path on `Fin n` is realized by
`(T_{ijk}(n))^3 = ijkSeq n ++ ijkSeq n ++ ijkSeq n`. -/
theorem realized_ijkSeq_repeat_three {n : ℕ} {p₀ : Fin n} {l : List (Fin n)}
    (hnd : (p₀ :: l).Nodup) :
    Realized (ijkSeq n ++ ijkSeq n ++ ijkSeq n) p₀ l := by
  have hvmax_ex : ∃ vmax ∈ p₀ :: l, ∀ v ∈ p₀ :: l, v ≤ vmax := by
    let S : Finset (Fin n) := (p₀ :: l).toFinset
    have hS_ne : S.Nonempty := ⟨p₀, List.mem_toFinset.mpr List.mem_cons_self⟩
    exact ⟨S.max' hS_ne, List.mem_toFinset.mp (Finset.max'_mem S hS_ne),
      fun v hv => Finset.le_max' S v (List.mem_toFinset.mpr hv)⟩
  obtain ⟨vmax, hvmax_mem, hvmax_ge⟩ := hvmax_ex
  by_cases hstart : vmax = p₀
  · have h2 := (realized_two_of_max_start hnd (hstart ▸ hvmax_ge)).mono_prefix (by
      obtain ⟨rest, hrest⟩ := ijkSeqUpTo_prefix_ijkSeq p₀ (l.getLastD p₀)
      exact ⟨rest, by rw [List.append_assoc, hrest]⟩)
    exact h2.mono_append
  · have hvmax_l : vmax ∈ l := (List.mem_cons.mp hvmax_mem).resolve_left hstart
    obtain ⟨s, u, rfl⟩ := List.append_of_mem hvmax_l
    cases u with
    | nil =>
      have hlast : (s ++ [vmax]).getLastD p₀ = vmax := by simp
      have h2 := (realized_two_of_max_end hnd (hlast.symm ▸ hvmax_ge)).mono_prefix (by
        obtain ⟨rest, hrest⟩ := ijkSeqUpTo_prefix_ijkSeq p₀ ((s ++ [vmax]).getLastD p₀)
        exact ⟨rest, by rw [List.append_assoc, hrest]⟩)
      exact h2.mono_append
    | cons a t =>
      have hsplit : s ++ vmax :: a :: t = (s ++ [vmax]) ++ (a :: t) := by simp
      have hlast₁ : (s ++ [vmax]).getLastD p₀ = vmax := by simp
      have hnd₁ : (p₀ :: (s ++ [vmax])).Nodup := hnd.sublist (by simp)
      have hnd₂ : (vmax :: a :: t).Nodup :=
        hnd.sublist (List.sublist_cons_of_sublist _ (List.sublist_append_right s _))
      have hmax₁ : ∀ v ∈ p₀ :: (s ++ [vmax]), v ≤ (s ++ [vmax]).getLastD p₀ := by
        rw [hlast₁]
        intro v hv
        apply hvmax_ge v
        rcases List.mem_cons.mp hv with rfl | hvs
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (by
            rcases List.mem_append.mp hvs with h1 | h2
            · exact List.mem_append_left _ h1
            · simp only [List.mem_singleton] at h2
              simp [h2])
      have hmax₂ : ∀ v ∈ vmax :: a :: t, v ≤ vmax := fun v hv =>
        hvmax_ge v (List.mem_cons_of_mem _ (List.mem_append_right _ hv))
      have hr₁ : Realized (ijkSeq n ++ ijkSeq n) p₀ (s ++ [vmax]) :=
        (realized_two_of_max_end hnd₁ hmax₁).mono_prefix (by
          obtain ⟨rest, hrest⟩ := ijkSeqUpTo_prefix_ijkSeq p₀ ((s ++ [vmax]).getLastD p₀)
          exact ⟨rest, by rw [List.append_assoc, hrest]⟩)
      have hr₂ : Realized (ijkSeq n ++ ijkSeq n) vmax (a :: t) :=
        (realized_two_of_max_start hnd₂ hmax₂).mono_prefix (by
          obtain ⟨rest, hrest⟩ := ijkSeqUpTo_prefix_ijkSeq vmax ((a :: t).getLastD vmax)
          exact ⟨rest, by rw [List.append_assoc, hrest]⟩)
      have hmem3 : (p₀, ((s ++ [vmax]) ++ (a :: t)).getLastD p₀, vmax) ∈ ijkSeq n :=
        mem_ijkSeq _ _ _
      obtain ⟨c₁, c₂, hc⟩ := List.append_of_mem hmem3
      have hseq3 : ijkSeq n ++ ijkSeq n ++ ijkSeq n =
          (ijkSeq n ++ ijkSeq n ++ c₁) ++
            (p₀, ((s ++ [vmax]) ++ (a :: t)).getLastD p₀, vmax) :: c₂ := by
        rw [List.append_assoc (ijkSeq n ++ ijkSeq n) c₁, ← hc]
      rw [hsplit, hseq3]
      simpa only [hlast₁] using
        realized_of_split_mem (T₁ := ijkSeq n ++ ijkSeq n ++ c₁) (T₂ := c₂)
          (p₀ := p₀) (l₁ := s ++ [vmax]) (l₂ := a :: t) (by simp) (List.cons_ne_nil _ _)
          hr₁.mono_append (hlast₁.symm ▸ hr₂.mono_append)

/-- **Three iterations of Algorithm 2 solve APSP** (Theorem 1 of Brodnik–Grgurovič–Požar 2021;
`main.tex:707`): under `NoNegCycle W`, `ijkMatrix (ijkMatrix (ijkMatrix W))` is the exact
shortest-distance matrix of `W`. -/
theorem isShortestDistances_ijkMatrix_three {R : Type*} [LinearOrderedAddCommMonoidWithTop R]
    {n : ℕ} {W : Matrix (Fin n) (Fin n) (MinTropical R)} (hW : NoNegCycle W) :
    IsShortestDistances W (ijkMatrix (ijkMatrix (ijkMatrix W))) := by
  have hrun : ijkMatrix (ijkMatrix (ijkMatrix W)) =
      runSeq W (ijkSeq n ++ ijkSeq n ++ ijkSeq n) := by
    rw [ijkMatrix_eq_runSeq, ijkMatrix_eq_runSeq, ijkMatrix_eq_runSeq,
      runSeq_runSeq (noNegCycle_runSeq hW (ijkSeq n)), runSeq_runSeq hW, List.append_assoc]
  rw [hrun]
  refine isShortestDistances_of_sound_complete hW (fun i j => ?_) (fun i l hnd => ?_)
  · exact (exists_realized_walk_of_runSeq W (ijkSeq n ++ ijkSeq n ++ ijkSeq n) i j).imp id
      fun ⟨l, hl, _, hw⟩ => ⟨l, hl, hw⟩
  · exact runSeq_le_walkWeight_of_realized hW (realized_ijkSeq_repeat_three hnd)

/-! ### Shared oracle + elementary-overhead model for subcubic reductions -/

/-- Query type for matrix-problem Turing reductions (`APSP ≤₃ Incorrect-APSP` and
`Incorrect-APSP ≤₃ APSP`): `.call m W` queries an `m × m` oracle, while `.tick` charges one
elementary matrix-entry operation. -/
inductive MatrixOracleQuery (R : Type) : Type → Type
  | call (m : ℕ) (W : Matrix (Fin m) (Fin m) (MinTropical R)) :
      MatrixOracleQuery R (Matrix (Fin m) (Fin m) (MinTropical R))
  | tick : MatrixOracleQuery R PUnit

/-- Cost weight assigning `τ m` to an `m × m` oracle call and `c_ov` to each elementary tick. -/
@[expose] def MatrixOracleQuery.weight {R : Type} (τ : ℕ → ℝ) (c_ov : ℝ)
    {ι : Type} : MatrixOracleQuery R ι → ℝ
  | .call m _ => τ m
  | .tick => c_ov

theorem MatrixOracleQuery.weight_call {R : Type} (τ : ℕ → ℝ) (c_ov : ℝ) (m : ℕ)
    (W : Matrix (Fin m) (Fin m) (MinTropical R)) :
    MatrixOracleQuery.weight τ c_ov (.call m W) = τ m :=
  rfl

theorem MatrixOracleQuery.weight_tick {R : Type} (τ : ℕ → ℝ) (c_ov : ℝ) :
    MatrixOracleQuery.weight τ c_ov (.tick (R := R)) = c_ov :=
  rfl

/-- Charge `k` elementary matrix-entry operations. -/
@[expose] def chargeMatrixTicks {R : Type} : ℕ → FreeM (MatrixOracleQuery R) PUnit
  | 0 => pure ()
  | k + 1 => do
    let _ ← FreeM.lift MatrixOracleQuery.tick
    chargeMatrixTicks k

theorem cost_chargeMatrixTicks {R : Type}
    (oracle : {ι : Type} → MatrixOracleQuery R ι → ι) (τ : ℕ → ℝ) (c_ov : ℝ) (k : ℕ) :
    (chargeMatrixTicks (R := R) k).cost oracle (MatrixOracleQuery.weight τ c_ov) =
      (k : ℝ) * c_ov := by
  induction k with
  | zero => simp [chargeMatrixTicks]
  | succ k ih =>
    rw [chargeMatrixTicks, FreeM.cost_bind, FreeM.cost_lift, MatrixOracleQuery.weight, ih]
    push_cast
    ring

/-- Honesty predicate for an APSP oracle on `NoNegCycle` matrices of every size `m`. -/
@[expose] def IsApspOracle {R : Type} [LinearOrderedAddCommMonoidWithTop R]
    (oracle : {ι : Type} → MatrixOracleQuery R ι → ι) : Prop :=
  ∀ (m : ℕ) (W : Matrix (Fin m) (Fin m) (MinTropical R)),
    NoNegCycle W → IsShortestDistances W (oracle (.call m W))

/-- Honesty predicate for an `Incorrect-APSP` oracle on `NoNegCycle` matrices of every size `m`. -/
@[expose] def IsIncorrectApspOracle {R : Type} [LinearOrderedAddCommMonoidWithTop R]
    (oracle : {ι : Type} → MatrixOracleQuery R ι → ι) : Prop :=
  ∀ (m : ℕ) (W : Matrix (Fin m) (Fin m) (MinTropical R)),
    NoNegCycle W → IsIncorrectApsp W (oracle (.call m W))

/-- Concrete APSP oracle realized by `kijMatrix`. -/
@[expose] def apspOracleOfKij {R : Type} [LinearOrderedAddCommMonoidWithTop R] :
    {ι : Type} → MatrixOracleQuery R ι → ι
  | _, .call _ W => kijMatrix W
  | _, .tick => ()

/-- Concrete `Incorrect-APSP` oracle realized by `ijkMatrix`. -/
@[expose] def incorrectApspOracleOfIjk {R : Type} [LinearOrderedAddCommMonoidWithTop R] :
    {ι : Type} → MatrixOracleQuery R ι → ι
  | _, .call _ W => ijkMatrix W
  | _, .tick => ()

theorem isApspOracle_apspOracleOfKij {R : Type} [LinearOrderedAddCommMonoidWithTop R] :
    IsApspOracle (apspOracleOfKij (R := R)) :=
  fun _ _ hW => isShortestDistances_kijMatrix hW

theorem isIncorrectApspOracle_incorrectApspOracleOfIjk {R : Type}
    [LinearOrderedAddCommMonoidWithTop R] :
    IsIncorrectApspOracle (incorrectApspOracleOfIjk (R := R)) :=
  fun _ _ _ => rfl

/-! ### Theorem 5.1 (`thm:hard`): `APSP ≤₃ Incorrect-APSP` -/

/-- **Reduction from `APSP` to `Incorrect-APSP`** (`main.tex:707`): initialize the adjacency
matrix (`n²` ticks) and invoke the `Incorrect-APSP` oracle three times sequentially. -/
@[expose] def apspViaIncorrectApsp {R : Type} [LinearOrderedAddCommMonoidWithTop R] {n : ℕ}
    (W : Matrix (Fin n) (Fin n) (MinTropical R)) :
    FreeM (MatrixOracleQuery R) (Matrix (Fin n) (Fin n) (MinTropical R)) := do
  let _ ← chargeMatrixTicks (n ^ 2)
  let M₁ ← FreeM.lift (.call n (withOneDiag W))
  let M₂ ← FreeM.lift (.call n M₁)
  FreeM.lift (.call n M₂)

/-- **Theorem 5.1 (correctness, `thm:hard`)**: under any honest `Incorrect-APSP` oracle,
`apspViaIncorrectApsp W` returns the exact shortest-distance matrix of `W`. -/
theorem isShortestDistances_apspViaIncorrectApsp {R : Type} [LinearOrderedAddCommMonoidWithTop R]
    (oracle : {ι : Type} → MatrixOracleQuery R ι → ι) (hO : IsIncorrectApspOracle oracle)
    {n : ℕ} {W : Matrix (Fin n) (Fin n) (MinTropical R)} (hW : NoNegCycle W) :
    IsShortestDistances W ((apspViaIncorrectApsp W).eval oracle) := by
  have hdiag_nc : NoNegCycle (withOneDiag W) := by
    simpa [runSeq_nil] using noNegCycle_runSeq hW ([] : List (Fin n × Fin n × Fin n))
  have hM₁ : oracle (.call n (withOneDiag W)) = ijkMatrix W :=
    (hO n (withOneDiag W) hdiag_nc).trans (ijkMatrix_withOneDiag W)
  have hnc₁ : NoNegCycle (ijkMatrix W) := noNegCycle_runSeq hW (ijkSeq n)
  have hM₂ : oracle (.call n (ijkMatrix W)) = ijkMatrix (ijkMatrix W) :=
    hO n (ijkMatrix W) hnc₁
  have hnc₂ : NoNegCycle (ijkMatrix (ijkMatrix W)) := noNegCycle_runSeq hnc₁ (ijkSeq n)
  have hM₃ : oracle (.call n (ijkMatrix (ijkMatrix W))) = ijkMatrix (ijkMatrix (ijkMatrix W)) :=
    hO n (ijkMatrix (ijkMatrix W)) hnc₂
  simp only [apspViaIncorrectApsp, FreeM.eval_bind, FreeM.eval_lift, hM₁, hM₂, hM₃]
  exact isShortestDistances_ijkMatrix_three hW

/-- Exact cost of `apspViaIncorrectApsp`: 3 oracle calls on size `n` plus `n²` ticks. -/
theorem cost_apspViaIncorrectApsp {R : Type} [LinearOrderedAddCommMonoidWithTop R]
    (oracle : {ι : Type} → MatrixOracleQuery R ι → ι) (τ : ℕ → ℝ) (c_ov : ℝ)
    {n : ℕ} (W : Matrix (Fin n) (Fin n) (MinTropical R)) :
    (apspViaIncorrectApsp W).cost oracle (MatrixOracleQuery.weight τ c_ov) =
      3 * τ n + ((n ^ 2 : ℕ) : ℝ) * c_ov := by
  simp only [apspViaIncorrectApsp, FreeM.cost_bind, FreeM.cost_lift, cost_chargeMatrixTicks,
    MatrixOracleQuery.weight]
  ring

/-- **Theorem 5.1 (subcubic transfer, `thm:hard`)**: if `Incorrect-APSP` is solved in
`τ m ≤ c * m ^ (3 - δ)` time (for `0 ≤ c`, `0 ≤ c_ov`, `δ ≤ 1`), then `apspViaIncorrectApsp`
solves `APSP` in `≤ (3 * c + c_ov) * n ^ (3 - δ)` total time (including quadratic overhead) for
all `n ≥ 1`. -/
theorem cost_apspViaIncorrectApsp_le_rpow {R : Type} [LinearOrderedAddCommMonoidWithTop R]
    (oracle : {ι : Type} → MatrixOracleQuery R ι → ι) {τ : ℕ → ℝ} {c c_ov δ : ℝ}
    (hc_ov : 0 ≤ c_ov) (hδ : δ ≤ 1) (hτ : ∀ m, 1 ≤ m → τ m ≤ c * (m : ℝ) ^ (3 - δ))
    {n : ℕ} (hn : 1 ≤ n) (W : Matrix (Fin n) (Fin n) (MinTropical R)) :
    (apspViaIncorrectApsp W).cost oracle (MatrixOracleQuery.weight τ c_ov) ≤
      (3 * c + c_ov) * (n : ℝ) ^ (3 - δ) := by
  rw [cost_apspViaIncorrectApsp]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsq : ((n ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ (3 - δ) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by push_cast; linarith)
  have h1 := hτ n hn
  nlinarith

end Papers.arxiv_2404_08173
