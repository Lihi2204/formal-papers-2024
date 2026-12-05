module

/- Source paper attribution (adapted work):
   Adapted and modified as an AI-generated Lean 4 formalization from:
   Bruce Fang, Pamela E. Harris, Brian M. Kamau, and David Wang,
   "Vacillating parking functions", arXiv:2402.02538 (v1),
   https://arxiv.org/abs/2402.02538v1.
   Copyright © 2024 Bruce Fang, Pamela E. Harris, Brian M. Kamau, David Wang.
   Source paper license: Creative Commons Attribution 4.0 International (CC BY 4.0),
   https://creativecommons.org/licenses/by/4.0/
   (legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
   Provided without warranties; see Section 5 (Disclaimer of Warranties and
   Limitation of Liability) of CC BY 4.0. No endorsement by the original authors
   or licensor is implied. -/

public import Papers.arxiv_2402_02538.Basic

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shifted Penultimate-Preference Recurrence for Vacillating Parking Functions

This module establishes the recursive enumeration formula for the cardinality of the shifted
penultimate-preference vacillating parking function subset `\mathrm{VPF}_{n, [i]}`
(`Papers.arxiv_2402_02538.vacillatingPrefPenult n i`), consisting of vacillating parking functions
of length `n` in which `1`-indexed car `i` prefers spot `n - 1` and parks in spot `n`.

For `3 ≤ n` and `1 ≤ i ≤ n`, deleting car `i` and spot `n` yields a bijection between
`\mathrm{VPF}_{n, [i]}` and the vacillating parking functions of length `n - 1` in which both spot
`n - 1` and spot `n - 2` are occupied before step `i`. Partitioning this image according to the
number of cars `{0, 1, 2}` preferring spot `n - 1` (corresponding to `{1, 2, 3}` cars preferring
spot `n - 1` in the original length-`n` tuple) and applying single-car operational reduction lemmas
yields the five-term recurrence together with its `ℚ`-valued form and concrete `n = 4` evaluations.

## Main declarations

* `Papers.arxiv_2402_02538.card_vacillatingPrefPenult_recurrence`:
  exact `ℕ`-valued five-term recurrence for `(vacillatingPrefPenult n i).card` when `3 ≤ n` and
  `1 ≤ i ≤ n`.
* `Papers.arxiv_2402_02538.card_vacillatingPrefPenult_recurrence_rat`:
  companion `ℚ`-cast formulation of the recurrence for `(vacillatingPrefPenult n i).card`.
* `Papers.arxiv_2402_02538.card_vacillatingPrefPenult_four_one`,
  `Papers.arxiv_2402_02538.card_vacillatingPrefPenult_four_two`,
  `Papers.arxiv_2402_02538.card_vacillatingPrefPenult_four_three`,
  `Papers.arxiv_2402_02538.card_vacillatingPrefPenult_four_four`:
  evaluations `|\mathrm{VPF}_{4, [1]}| = 0`, `|\mathrm{VPF}_{4, [2]}| = 0`,
  `|\mathrm{VPF}_{4, [3]}| = 6`, and `|\mathrm{VPF}_{4, [4]}| = 20` derived from the recurrence.

## Source correspondence

* `arXiv:2402.02538v1`, Section 2, `\label{thm:multirecurrence}` equation `\label{V4}`:
  `Papers.arxiv_2402_02538.card_vacillatingPrefPenult_recurrence`,
  `Papers.arxiv_2402_02538.card_vacillatingPrefPenult_recurrence_rat`.
-/

public section

namespace Papers.arxiv_2402_02538

/-! ### Prefix occupation and tuple insertion infrastructure -/

private theorem ofFn_comp_castSucc {N M : ℕ} (g : Fin N → Fin M) :
    List.ofFn (Fin.castSucc ∘ g) = (List.ofFn g).map Fin.castSucc :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by simp

private theorem ofFn_insertNth {N : ℕ} {α : Type*} (p : Fin (N + 1)) (a : α) (g : Fin N → α) :
    List.ofFn (p.insertNth a g) = (List.ofFn g).take p.1 ++ a :: (List.ofFn g).drop p.1 := by
  have hp : p.1 ≤ N := Nat.le_of_lt_succ p.2
  refine List.ext_getElem (by simp; omega) fun idx h₁ _ ↦ ?_
  have hidx : idx < N + 1 := by simpa using h₁
  simp only [List.getElem_ofFn]
  rcases lt_trichotomy idx p.1 with hlt | rfl | hgt
  · rw [List.getElem_append_left (by simp; omega)]
    simp only [List.getElem_take, List.getElem_ofFn]
    have hsucc : p.succAbove ⟨idx, by omega⟩ = ⟨idx, hidx⟩ := by
      rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.mk_lt_mk.mpr hlt)]; rfl
    rw [← hsucc, Fin.insertNth_apply_succAbove]
  · rw [List.getElem_append_right (by simp)]
    simp only [show ((List.ofFn g).take p.1).length = p.1 by simp; omega, Nat.sub_self,
      List.getElem_cons_zero, show (⟨p.1, hidx⟩ : Fin (N + 1)) = p from Fin.ext rfl,
      Fin.insertNth_apply_same]
  · rw [List.getElem_append_right (by simp; omega)]
    obtain ⟨d, hd⟩ : ∃ d, idx - p.1 = d + 1 := ⟨idx - p.1 - 1, by omega⟩
    simp only [show ((List.ofFn g).take p.1).length = p.1 by simp; omega, hd,
      List.getElem_cons_succ, List.getElem_drop, List.getElem_ofFn]
    have hsucc : p.succAbove ⟨p.1 + d, by omega⟩ = ⟨idx, hidx⟩ := by
      rw [Fin.succAbove_of_le_castSucc _ _ (Fin.mk_le_mk.mpr (Nat.le_add_right _ _))]
      ext; dsimp; omega
    rw [← hsucc, Fin.insertNth_apply_succAbove]

private theorem ofFn_eq_take_append_cons_drop {N : ℕ} {α : Type*} (g : Fin N → α) (c : Fin N) :
    List.ofFn g = (List.ofFn g).take c.1 ++ g c :: (List.ofFn g).drop (c.1 + 1) := by
  conv_lhs => rw [← List.take_append_drop c.1 (List.ofFn g), List.drop_eq_getElem_cons (by simp)]
  simp

private theorem mem_take_ofFn_toFinset_iff {N : ℕ} {α : Type*} [DecidableEq α]
    (h : Fin N → α) (k : ℕ) (s : α) :
    s ∈ ((List.ofFn h).take k).toFinset ↔ ∃ c : Fin N, c.1 < k ∧ h c = s := by
  rw [List.mem_toFinset, List.mem_iff_getElem]
  simp only [List.getElem_take, List.getElem_ofFn, List.length_take, List.length_ofFn, lt_min_iff]
  exact ⟨fun ⟨idx, ⟨hk, hN⟩, heq⟩ ↦ ⟨⟨idx, hN⟩, hk, heq⟩,
    fun ⟨c, hck, hcs⟩ ↦ ⟨c.1, ⟨hck, c.2⟩, hcs⟩⟩

private theorem last_notMem_map_castSucc {M : ℕ} (ss : List (Fin M)) :
    Fin.last M ∉ ss.map Fin.castSucc := fun hmem ↦ by
  rcases List.mem_map.mp hmem with ⟨u, _, hu⟩; exact Fin.castSucc_ne_last u hu

private theorem last_notMem_map_castSucc_toFinset {M : ℕ} (ss : List (Fin M)) :
    Fin.last M ∉ (ss.map Fin.castSucc).toFinset :=
  mt List.mem_toFinset.mp (last_notMem_map_castSucc ss)

private theorem filter_castSucc_eq {M : ℕ} {occ : Finset (Fin M)} {occ' : Finset (Fin (M + 1))}
    (h : ∀ u : Fin M, u.castSucc ∈ occ' ↔ u ∈ occ) :
    (Finset.univ.filter fun u : Fin M ↦ u.castSucc ∈ occ') = occ := by ext u; simp [h u]

private def castPredFn {N K : ℕ} (v : Fin N → Fin (K + 1)) (hv : ∀ u, v u ≠ Fin.last K) :
    Fin N → Fin K := fun u ↦ (v u).castPred (hv u)

private theorem comp_castSucc_castPredFn {N K : ℕ} (v : Fin N → Fin (K + 1))
    (hv : ∀ u, v u ≠ Fin.last K) : Fin.castSucc ∘ castPredFn v hv = v :=
  funext fun u ↦ Fin.castSucc_castPred (v u) (hv u)

private theorem exists_insertNth_castPredFn {N : ℕ} {v : Fin (N + 1) → Fin (N + 1)}
    {p : Fin (N + 1)} {a : Fin (N + 1)} (hvp : v p = a)
    (hv : ∀ u : Fin N, (p.removeNth v) u ≠ Fin.last N) :
    ∃ g : Fin N → Fin N, p.insertNth a (Fin.castSucc ∘ g) = v :=
  ⟨castPredFn (p.removeNth v) hv,
    (Fin.eq_insertNth_iff.mpr ⟨hvp, (comp_castSucc_castPredFn _ hv).symm⟩).symm⟩

private theorem insertNth_castPredFn_of_inj {N : ℕ} {f : Fin (N + 1) → Fin (N + 1)}
    (hf_inj : Function.Injective f) {p : Fin (N + 1)} (hfp : f p = Fin.last N) :
    ∃ h : Fin N → Fin N, p.insertNth (Fin.last N) (Fin.castSucc ∘ h) = f :=
  exists_insertNth_castPredFn hfp fun u hu ↦ Fin.succAbove_ne p u (hf_inj (hu.trans hfp.symm))

private theorem vacillatingOutcome_eq_some_split_iff {N : ℕ} (g h : Fin N → Fin N) (k : ℕ) :
    vacillatingOutcome 1 g = some h ↔
      vacillatingRun 1 ∅ ((List.ofFn g).take k) = some ((List.ofFn h).take k) ∧
        vacillatingRun 1 ((List.ofFn h).take k).toFinset ((List.ofFn g).drop k) =
          some ((List.ofFn h).drop k) := by
  rw [vacillatingOutcome_eq_some_iff]
  conv_lhs => rw [← List.take_append_drop k (List.ofFn g), ← List.take_append_drop k (List.ofFn h)]
  rw [vacillatingRun_append_eq_some_iff]; simp only [Finset.empty_union]
  refine ⟨fun ⟨ss₁, _, h₁, h₂, heq⟩ ↦ ?_, fun ⟨h₁, h₂⟩ ↦ ⟨_, _, h₁, h₂, rfl⟩⟩
  obtain ⟨rfl, rfl⟩ := List.append_inj heq.symm (by have := vacillatingRun_length h₁; simp [this])
  exact ⟨h₁, h₂⟩

private theorem vacillatingOutcome_insertNth_eq_some_iff {N : ℕ} (p : Fin (N + 1))
    (a s : Fin (N + 1)) (g h : Fin N → Fin (N + 1)) :
    vacillatingOutcome 1 (p.insertNth a g) = some (p.insertNth s h) ↔
      vacillatingRun 1 ∅ ((List.ofFn g).take p.1) = some ((List.ofFn h).take p.1) ∧
        vacillatingStep 1 ((List.ofFn h).take p.1).toFinset a = some s ∧
        vacillatingRun 1 (insert s ((List.ofFn h).take p.1).toFinset)
          ((List.ofFn g).drop p.1) = some ((List.ofFn h).drop p.1) := by
  rw [vacillatingOutcome_eq_some_iff, ofFn_insertNth, ofFn_insertNth,
    vacillatingRun_append_eq_some_iff]; simp only [Finset.empty_union]
  refine ⟨fun ⟨ss₁, _, h₁, h₂, heq⟩ ↦ ?_, fun ⟨h₁, hstep, h₂⟩ ↦
    ⟨_, _, h₁, vacillatingRun_cons_cons_eq_some_iff.mpr ⟨hstep, h₂⟩, rfl⟩⟩
  obtain ⟨rfl, rfl⟩ := List.append_inj heq.symm (by have := vacillatingRun_length h₁; simp [this])
  exact ⟨h₁, (vacillatingRun_cons_cons_eq_some_iff.mp h₂).1,
    (vacillatingRun_cons_cons_eq_some_iff.mp h₂).2⟩

private theorem vacillatingStep_take_of_outcome {N : ℕ} {x f : Fin N → Fin N}
    (hf : vacillatingOutcome 1 x = some f) (c : Fin N) :
    vacillatingStep 1 ((List.ofFn f).take c.1).toFinset (x c) = some (f c) := by
  have hdrop := ((vacillatingOutcome_eq_some_split_iff x f c.1).mp hf).2
  rw [List.drop_eq_getElem_cons (l := List.ofFn x) (by simp),
    List.drop_eq_getElem_cons (l := List.ofFn f) (by simp)] at hdrop
  simpa using (vacillatingRun_cons_cons_eq_some_iff.mp hdrop).1

private theorem mem_take_of_outcome_ne {N : ℕ} {x f : Fin N → Fin N}
    (hf : vacillatingOutcome 1 x = some f) {c : Fin N} (hne : f c ≠ x c) :
    x c ∈ ((List.ofFn f).take c.1).toFinset := by
  by_contra hnot; have hstep := vacillatingStep_take_of_outcome hf c
  rw [vacillatingStep_of_notMem 1 hnot] at hstep; exact hne (Option.some.inj hstep).symm

private theorem apply_ne_last_of_mem_vacillatingPrefPenult {M ℓ : ℕ}
    {x : Fin (M + 2) → Fin (M + 2)} (hx : x ∈ vacillatingPrefPenult (M + 2) ℓ)
    (u : Fin (M + 2)) : x u ≠ Fin.last (M + 1) := by
  rcases mem_vacillatingPrefPenult.mp hx with ⟨f, c, hf, _, hxc, hfc⟩
  have hbij := bijective_of_vacillatingOutcome_eq_some hf
  have hxc_eq : x c = (Fin.last M).castSucc := by ext; simp; omega
  have hfc_eq : f c = Fin.last (M + 1) := by ext; simp; omega
  intro hxu
  rcases lt_trichotomy u c with hlt | rfl | hgt
  · have hnot : Fin.last (M + 1) ∉ ((List.ofFn f).take u.1).toFinset := by
      rw [mem_take_ofFn_toFinset_iff]
      rintro ⟨v, hvu, hfv⟩; obtain rfl := hbij.1 (hfv.trans hfc_eq.symm); omega
    have hstep := vacillatingStep_take_of_outcome hf u
    rw [hxu, vacillatingStep_of_notMem 1 hnot] at hstep
    exact absurd (hbij.1 ((Option.some.inj hstep).symm.trans hfc_eq.symm)) (Fin.ne_of_lt hlt)
  · exact absurd (hxc_eq.symm.trans hxu) (Fin.castSucc_ne_last _)
  · have hpen_mem : (Fin.last M).castSucc ∈ ((List.ofFn f).take c.1).toFinset :=
      hxc_eq ▸ mem_take_of_outcome_ne hf
        (by rw [hxc_eq, hfc_eq]; exact (Fin.castSucc_ne_last _).symm)
    rcases (mem_take_ofFn_toFinset_iff f c.1 (Fin.last M).castSucc).mp hpen_mem with ⟨v, hvc, hfv⟩
    have hb := bounds_of_mem_vacillatingCandidates_one
      (hxu ▸ apply_mem_vacillatingCandidates_of_vacillatingOutcome hf u)
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ (f u).2) with heq | _
    · obtain rfl := hbij.1 ((Fin.ext heq).trans hfc_eq.symm); exact lt_irrefl _ hgt
    · have hfu2 : f u = (Fin.last M).castSucc := Fin.ext (by simp at hb ⊢; omega)
      obtain rfl := hbij.1 (hfu2.trans hfv.symm); omega

/-! ### Operational one-car reduction lemmas -/

private theorem vacillatingRun_empty_map_castSucc_iff {M : ℕ} (ps ss : List (Fin M)) :
    vacillatingRun 1 ∅ (ps.map Fin.castSucc) = some (ss.map Fin.castSucc) ↔
      vacillatingRun 1 ∅ ps = some ss := by
  have hocc : (Finset.univ.filter fun u : Fin M ↦ u.castSucc ∈ (∅ : Finset (Fin (M + 1)))) = ∅ := by
    ext; simp
  refine ⟨fun hrun ↦ ?_, vacillatingRun_castSucc_of_eq_some hocc⟩
  rcases vacillatingRun_of_notMem_last hocc hrun (last_notMem_map_castSucc ss) with ⟨ss₀, heq, h₀⟩
  exact (List.map_injective_iff.mpr (Fin.castSucc_injective M)) heq.symm ▸ h₀

private theorem vacillatingRun_map_castSucc_of_last_mem_iff {M : ℕ} {occ : Finset (Fin M)}
    {occ' : Finset (Fin (M + 1))} (hlast : Fin.last M ∈ occ')
    (hocc : ∀ u : Fin M, u.castSucc ∈ occ' ↔ u ∈ occ) (ps ss : List (Fin M)) :
    vacillatingRun 1 occ' (ps.map Fin.castSucc) = some (ss.map Fin.castSucc) ↔
      vacillatingRun 1 occ ps = some ss := by
  rw [vacillatingRun_of_last_mem hlast (filter_castSucc_eq hocc)]
  cases vacillatingRun 1 occ ps <;>
    simp [(List.map_injective_iff.mpr (Fin.castSucc_injective M)).eq_iff]

private theorem vacillatingStep_penult_eq_last_iff {m : ℕ} (ss : List (Fin (m + 2))) :
    vacillatingStep 1 (ss.map Fin.castSucc).toFinset (Fin.last (m + 1)).castSucc =
        some (Fin.last (m + 2)) ↔
      Fin.last (m + 1) ∈ ss.toFinset ∧ (Fin.last m).castSucc ∈ ss.toFinset := by
  have hmem : ∀ u : Fin (m + 2), u.castSucc ∈ (ss.map Fin.castSucc).toFinset ↔ u ∈ ss.toFinset :=
    fun u ↦ by simp [Fin.castSucc_inj]
  have hsub_eq : (⟨((Fin.last (m + 1)).castSucc : Fin (m + 3)).1 - 1,
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) ((Fin.last (m + 1)).castSucc).2⟩ : Fin (m + 3)) =
      ((Fin.last m).castSucc).castSucc := by ext; simp
  have hadd_lt : ((Fin.last (m + 1)).castSucc : Fin (m + 3)).1 + 1 < m + 3 := by simp
  have hadd_eq : (⟨((Fin.last (m + 1)).castSucc : Fin (m + 3)).1 + 1, hadd_lt⟩ : Fin (m + 3)) =
      Fin.last (m + 2) := by ext; simp
  by_cases h1 : Fin.last (m + 1) ∈ ss.toFinset
  · by_cases h2 : (Fin.last m).castSucc ∈ ss.toFinset
    · rw [vacillatingStep_of_mem_of_sub_mem_of_add_notMem 1 ((hmem _).mpr h1) (by simp)
        (hsub_eq ▸ (hmem _).mpr h2) hadd_lt (hadd_eq ▸ last_notMem_map_castSucc_toFinset ss),
        hadd_eq]
      simp [h1, h2]
    · rw [vacillatingStep_of_mem_of_sub_notMem 1 ((hmem _).mpr h1) (by simp)
        (hsub_eq ▸ mt (hmem _).mp h2), hsub_eq]
      simp [h2, Fin.castSucc_ne_last]
  · rw [vacillatingStep_of_notMem 1 (mt (hmem _).mp h1)]; simp [h1, Fin.castSucc_ne_last]

private theorem outcome_insertNth_penult_last_iff {m : ℕ} (p : Fin (m + 3))
    (g h : Fin (m + 2) → Fin (m + 2)) :
    vacillatingOutcome 1 (p.insertNth (Fin.last (m + 1)).castSucc (Fin.castSucc ∘ g)) =
        some (p.insertNth (Fin.last (m + 2)) (Fin.castSucc ∘ h)) ↔
      vacillatingOutcome 1 g = some h ∧
        Fin.last (m + 1) ∈ ((List.ofFn h).take p.1).toFinset ∧
        (Fin.last m).castSucc ∈ ((List.ofFn h).take p.1).toFinset := by
  rw [vacillatingOutcome_insertNth_eq_some_iff, ofFn_comp_castSucc, ofFn_comp_castSucc,
    ← List.map_take, ← List.map_take, ← List.map_drop, ← List.map_drop,
    vacillatingRun_empty_map_castSucc_iff, vacillatingStep_penult_eq_last_iff,
    vacillatingRun_map_castSucc_of_last_mem_iff (occ := ((List.ofFn h).take p.1).toFinset)
      (Finset.mem_insert_self _ _)
      (fun u ↦ by simp only [Finset.mem_insert, List.mem_toFinset, List.mem_map, Fin.castSucc_inj,
        Fin.castSucc_ne_last, exists_eq_right, false_or]),
    vacillatingOutcome_eq_some_split_iff g h p.1]
  tauto

private theorem outcome_insertNth_last_last_iff {k : ℕ} (p : Fin (k + 1)) (g h : Fin k → Fin k) :
    vacillatingOutcome 1 (p.insertNth (Fin.last k) (Fin.castSucc ∘ g)) =
      some (p.insertNth (Fin.last k) (Fin.castSucc ∘ h)) ↔ vacillatingOutcome 1 g = some h := by
  rw [vacillatingOutcome_insertNth_eq_some_iff, ofFn_comp_castSucc, ofFn_comp_castSucc,
    ← List.map_take, ← List.map_take, ← List.map_drop, ← List.map_drop,
    vacillatingRun_empty_map_castSucc_iff,
    vacillatingStep_of_notMem 1 (last_notMem_map_castSucc_toFinset _),
    vacillatingRun_map_castSucc_of_last_mem_iff (occ := ((List.ofFn h).take p.1).toFinset)
      (Finset.mem_insert_self _ _)
      (fun u ↦ by simp only [Finset.mem_insert, List.mem_toFinset, List.mem_map, Fin.castSucc_inj,
        Fin.castSucc_ne_last, exists_eq_right, false_or]),
    vacillatingOutcome_eq_some_split_iff g h p.1]
  simp

private theorem ofFn_update_eq {k : ℕ} (g : Fin (k + 1) → Fin (k + 1)) (q : Fin (k + 1)) :
    List.ofFn (Function.update (Fin.castSucc ∘ g) q (Fin.last (k + 1))) =
      ((List.ofFn g).take q.1).map Fin.castSucc ++
        Fin.last (k + 1) :: ((List.ofFn g).drop (q.1 + 1)).map Fin.castSucc := by
  set u := Function.update (Fin.castSucc ∘ g) q (Fin.last (k + 1))
  rw [ofFn_eq_take_append_cons_drop u q]
  have hpre : (List.ofFn u).take q.1 = ((List.ofFn g).take q.1).map Fin.castSucc :=
    List.ext_getElem (by simp) fun idx h₁ _ ↦ by
      simp only [List.length_take, List.length_ofFn, lt_min_iff] at h₁
      simp only [List.getElem_take, List.getElem_map, List.getElem_ofFn]
      simp [u, show (⟨idx, h₁.2⟩ : Fin (k + 1)) ≠ q from fun heq ↦ by
        have := congrArg Fin.val heq; dsimp at this; omega]
  have hsuf : (List.ofFn u).drop (q.1 + 1) = ((List.ofFn g).drop (q.1 + 1)).map Fin.castSucc :=
    List.ext_getElem (by simp) fun idx h₁ _ ↦ by
      simp only [List.getElem_drop, List.getElem_map, List.getElem_ofFn]
      simp [u, show (⟨q.1 + 1 + idx, by simp at h₁; omega⟩ : Fin (k + 1)) ≠ q from fun heq ↦ by
        have := congrArg Fin.val heq; dsimp at this; omega]
  rw [hpre, hsuf]; simp [u]

private theorem vacillatingStep_last_of_last_mem_iff {k : ℕ} {occ : Finset (Fin (k + 1))}
    {occ' : Finset (Fin (k + 2))} (hlast : Fin.last (k + 1) ∈ occ')
    (hocc : ∀ u : Fin (k + 1), u.castSucc ∈ occ' ↔ u ∈ occ) (u : Fin (k + 1)) :
    vacillatingStep 1 occ' (Fin.last (k + 1)) = some u.castSucc ↔
      Fin.last k ∉ occ ∧ u = Fin.last k := by
  have hmem_iff := hocc (Fin.last k)
  have hsub_eq : (⟨(Fin.last (k + 1) : Fin (k + 2)).1 - 1,
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Fin.last (k + 1)).2⟩ : Fin (k + 2)) =
      (Fin.last k).castSucc := by ext; simp
  by_cases hnot : Fin.last k ∈ occ
  · have hcand : ∀ s ∈ vacillatingCandidates 1 (Fin.last (k + 1)), s ∈ occ' := fun s hs ↦ by
      rw [vacillatingCandidates_of_le_of_ge (by simp) (by simp)] at hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      exact hs.elim (fun h1 ↦ h1 ▸ hlast) (fun h2 ↦ h2 ▸ hsub_eq ▸ hmem_iff.mpr hnot)
    rw [vacillatingStep_eq_none_iff.mpr hcand]; simp [hnot]
  · rw [vacillatingStep_of_mem_of_sub_notMem 1 hlast (by simp) (hsub_eq ▸ mt hmem_iff.mp hnot),
      hsub_eq]
    simp [Fin.castSucc_inj, hnot, eq_comm]

private theorem outcome_insertNth_two_last_iff {k : ℕ} (p : Fin (k + 2)) (q : Fin (k + 1))
    (hpq : p.1 ≤ q.1) {g : Fin (k + 1) → Fin (k + 1)} (hgq : g q = Fin.last k)
    (h : Fin (k + 1) → Fin (k + 1)) :
    vacillatingOutcome 1
        (p.insertNth (Fin.last (k + 1))
          (Function.update (Fin.castSucc ∘ g) q (Fin.last (k + 1)))) =
        some (p.insertNth (Fin.last (k + 1)) (Fin.castSucc ∘ h)) ↔
      vacillatingOutcome 1 g = some h ∧ h q = Fin.last k := by
  have htake_u : (List.ofFn (Function.update (Fin.castSucc ∘ g) q (Fin.last (k + 1)))).take p.1 =
      ((List.ofFn g).take p.1).map Fin.castSucc := by
    rw [ofFn_update_eq, List.take_append_of_le_length (by simp; omega), ← List.map_take,
      List.take_take, Nat.min_eq_left hpq]
  have hdrop_u : (List.ofFn (Function.update (Fin.castSucc ∘ g) q (Fin.last (k + 1)))).drop p.1 =
      (((List.ofFn g).take q.1).drop p.1).map Fin.castSucc ++
        Fin.last (k + 1) :: ((List.ofFn g).drop (q.1 + 1)).map Fin.castSucc := by
    rw [ofFn_update_eq, List.drop_append_of_le_length (by simp; omega), ← List.map_drop]
  have hdrop_f : ∀ f' : Fin (k + 1) → Fin (k + 1), (List.ofFn f').drop p.1 =
      ((List.ofFn f').take q.1).drop p.1 ++ f' q :: (List.ofFn f').drop (q.1 + 1) := fun f' ↦ by
    conv_lhs => rw [ofFn_eq_take_append_cons_drop f' q]
    rw [List.drop_append_of_le_length (by simp; omega)]
  rw [vacillatingOutcome_insertNth_eq_some_iff, ofFn_comp_castSucc, ← List.map_take,
    ← List.map_drop, htake_u, hdrop_u, vacillatingRun_empty_map_castSucc_iff,
    vacillatingStep_of_notMem 1 (last_notMem_map_castSucc_toFinset _)]
  simp only [true_and]
  rw [vacillatingOutcome_eq_some_split_iff g h p.1, hdrop_f g, hdrop_f h, List.map_append,
    List.map_cons, vacillatingRun_append_eq_some_iff, vacillatingRun_append_eq_some_iff]
  set occ₁ := ((List.ofFn h).take p.1).toFinset
  set occ₁' := insert (Fin.last (k + 1)) (((List.ofFn h).take p.1).map Fin.castSucc).toFinset
  set mid_g := ((List.ofFn g).take q.1).drop p.1
  set mid_h := ((List.ofFn h).take q.1).drop p.1
  set tail_g := (List.ofFn g).drop (q.1 + 1)
  set tail_h := (List.ofFn h).drop (q.1 + 1)
  have hlast₁ : Fin.last (k + 1) ∈ occ₁' := Finset.mem_insert_self _ _
  have hocc₁ : ∀ u : Fin (k + 1), u.castSucc ∈ occ₁' ↔ u ∈ occ₁ := fun u ↦ by
    simp only [occ₁, occ₁', Finset.mem_insert, List.mem_toFinset, List.mem_map, Fin.castSucc_inj,
      Fin.castSucc_ne_last, exists_eq_right, false_or]
  have hlast₂ : Fin.last (k + 1) ∈ occ₁' ∪ (mid_h.map Fin.castSucc).toFinset :=
    Finset.mem_union_left _ hlast₁
  have hocc₂ : ∀ u : Fin (k + 1),
      u.castSucc ∈ occ₁' ∪ (mid_h.map Fin.castSucc).toFinset ↔ u ∈ occ₁ ∪ mid_h.toFinset :=
    fun u ↦ by simp [hocc₁ u, Fin.castSucc_inj]
  have hlast₃ : Fin.last (k + 1) ∈
      insert (h q).castSucc (occ₁' ∪ (mid_h.map Fin.castSucc).toFinset) :=
    Finset.mem_insert_of_mem hlast₂
  have hocc₃ : ∀ u : Fin (k + 1),
      u.castSucc ∈ insert (h q).castSucc (occ₁' ∪ (mid_h.map Fin.castSucc).toFinset) ↔
        u ∈ insert (h q) (occ₁ ∪ mid_h.toFinset) := fun u ↦ by simp [hocc₂ u, Fin.castSucc_inj]
  refine ⟨?_, ?_⟩
  · rintro ⟨hpre, ⟨ss₁', ss₂', hmid', hrest', heq'⟩⟩
    obtain ⟨rfl, rfl⟩ := List.append_inj heq'.symm
      (by have := vacillatingRun_length hmid'; simp [mid_g, mid_h, this])
    have hmid := (vacillatingRun_map_castSucc_of_last_mem_iff hlast₁ hocc₁ mid_g mid_h).mp hmid'
    rcases vacillatingRun_cons_cons_eq_some_iff.mp hrest' with ⟨hstep', htail'⟩
    rcases (vacillatingStep_last_of_last_mem_iff hlast₂ hocc₂ (h q)).mp hstep' with ⟨hnot, hhq⟩
    have hstep : vacillatingStep 1 (occ₁ ∪ mid_h.toFinset) (g q) = some (h q) := by
      rw [hgq, hhq, vacillatingStep_of_notMem 1 hnot]
    exact ⟨⟨hpre, ⟨mid_h, h q :: tail_h, hmid, vacillatingRun_cons_cons_eq_some_iff.mpr
      ⟨hstep, (vacillatingRun_map_castSucc_of_last_mem_iff hlast₃ hocc₃ tail_g tail_h).mp htail'⟩,
      rfl⟩⟩, hhq⟩
  · rintro ⟨⟨hpre, ⟨ss₁, ss₂, hmid, hrest, heq⟩⟩, hhq⟩
    obtain ⟨rfl, rfl⟩ := List.append_inj heq.symm
      (by have := vacillatingRun_length hmid; simp [mid_g, mid_h, this])
    rcases vacillatingRun_cons_cons_eq_some_iff.mp hrest with ⟨hstep, htail⟩
    exact ⟨hpre, ⟨mid_h.map Fin.castSucc, (h q).castSucc :: tail_h.map Fin.castSucc,
      (vacillatingRun_map_castSucc_of_last_mem_iff hlast₁ hocc₁ mid_g mid_h).mpr hmid,
      vacillatingRun_cons_cons_eq_some_iff.mpr
        ⟨(vacillatingStep_last_of_last_mem_iff hlast₂ hocc₂ (h q)).mpr
          ⟨vacillatingStep_notMem_occ (hgq ▸ hhq ▸ hstep), hhq⟩,
        (vacillatingRun_map_castSucc_of_last_mem_iff hlast₃ hocc₃ tail_g tail_h).mpr htail⟩,
      rfl⟩⟩

/-! ### One-car and two-car fibers and one-step recurrence for last-preference functions -/

private def lastPrefCars {N : ℕ} (x : Fin (N + 1) → Fin (N + 1)) : Finset (Fin (N + 1)) :=
  Finset.univ.filter fun c ↦ x c = Fin.last N

private theorem mem_lastPrefCars {N : ℕ} {x : Fin (N + 1) → Fin (N + 1)} {c : Fin (N + 1)} :
    c ∈ lastPrefCars x ↔ x c = Fin.last N := by simp [lastPrefCars]

private theorem lastPrefCars_insertNth_castSucc {N : ℕ} (p : Fin (N + 1)) (g : Fin N → Fin N) :
    lastPrefCars (p.insertNth (Fin.last N) (Fin.castSucc ∘ g)) = {p} := by
  ext c
  exact Fin.succAboveCases p (by simp [mem_lastPrefCars])
    (fun u ↦ by simp [mem_lastPrefCars, Fin.castSucc_ne_last]) c

private theorem lastPrefCars_insertNth_update {k : ℕ} (p : Fin (k + 2)) (q : Fin (k + 1))
    (g : Fin (k + 1) → Fin (k + 1)) :
    lastPrefCars (p.insertNth (Fin.last (k + 1))
      (Function.update (Fin.castSucc ∘ g) q (Fin.last (k + 1)))) = {p, p.succAbove q} := by
  ext c
  refine Fin.succAboveCases p (by simp [mem_lastPrefCars]) (fun u ↦ ?_) c
  by_cases huq : u = q
  · subst huq; simp [mem_lastPrefCars]
  · simp [mem_lastPrefCars, Function.update, huq, Fin.castSucc_ne_last]

private theorem apply_eq_last_or_penult_of_pref_last {k : ℕ} {x f : Fin (k + 2) → Fin (k + 2)}
    (hf : vacillatingOutcome 1 x = some f) {c : Fin (k + 2)} (hxc : x c = Fin.last (k + 1)) :
    f c = Fin.last (k + 1) ∨ f c = (Fin.last k).castSucc := by
  have hcand := apply_mem_vacillatingCandidates_of_vacillatingOutcome hf c
  rw [hxc, vacillatingCandidates_of_le_of_ge (by simp) (by simp)] at hcand
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcand
  exact hcand.elim Or.inl fun h2 ↦ Or.inr (by ext; rw [h2]; simp)

private theorem card_lastPrefCars_le_two {N : ℕ} {x : Fin (N + 1) → Fin (N + 1)}
    (hx : x ∈ vacillatingParkingFunctions (N + 1)) : (lastPrefCars x).card ≤ 2 := by
  cases N with
  | zero => exact (Finset.card_le_univ _).trans (by simp)
  | succ k =>
    rcases isVacillatingParkingFunction_iff.mp (mem_vacillatingParkingFunctions.mp hx) with ⟨f, hf⟩
    have hbij := bijective_of_vacillatingOutcome_eq_some hf
    have hsub : (lastPrefCars x).image f ⊆ {Fin.last (k + 1), (Fin.last k).castSucc} := by
      intro s hs
      rcases Finset.mem_image.mp hs with ⟨c, hc, rfl⟩
      exact (apply_eq_last_or_penult_of_pref_last hf (mem_lastPrefCars.mp hc)).elim
        (fun h1 ↦ by simp [h1]) (fun h2 ↦ by simp [h2])
    exact (Finset.card_image_of_injective _ hbij.1).symm.trans_le
      ((Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp)))

private theorem succAbove_lt_iff_le {N : ℕ} (p : Fin (N + 1)) (q : Fin N) :
    p < p.succAbove q ↔ p.1 ≤ q.1 := by
  by_cases hpq : q.1 < p.1
  · rw [Fin.succAbove_of_castSucc_lt p q (Fin.mk_lt_mk.mpr hpq), Fin.lt_def, Fin.val_castSucc]
    omega
  · rw [Fin.succAbove_of_le_castSucc p q (Fin.mk_le_mk.mpr (Nat.le_of_not_lt hpq)),
      Fin.lt_def, Fin.val_succ]; omega

private theorem val_succAbove_of_le {N : ℕ} (p : Fin (N + 1)) (q : Fin N) (hpq : p.1 ≤ q.1) :
    (p.succAbove q).1 = q.1 + 1 := by
  rw [Fin.succAbove_of_le_castSucc p q (Fin.mk_le_mk.mpr hpq), Fin.val_succ]

private theorem val_succAbove_lt_iff {N K : ℕ} {p : Fin (N + 1)} (hp : p.1 < K) (q : Fin N) :
    (p.succAbove q).1 < K ↔ q.1 + 1 < K := by
  by_cases hcmp : q.1 < p.1
  · rw [Fin.succAbove_of_castSucc_lt p q (Fin.mk_lt_mk.mpr hcmp), Fin.val_castSucc]; omega
  · rw [val_succAbove_of_le p q (Nat.le_of_not_lt hcmp)]

private theorem apply_eq_last_of_lastPrefCars_eq_singleton {N : ℕ} {x f : Fin (N + 1) → Fin (N + 1)}
    {p : Fin (N + 1)} (hf : vacillatingOutcome 1 x = some f) (hset : lastPrefCars x = {p}) :
    f p = Fin.last N := by
  cases N with
  | zero => ext; omega
  | succ k =>
    by_contra hne
    have hbij := bijective_of_vacillatingOutcome_eq_some hf
    obtain ⟨c₁, hc₁⟩ := hbij.2 (Fin.last (k + 1))
    have hxc₁_ne : x c₁ ≠ Fin.last (k + 1) := fun hxc₁ ↦ by
      have hmem := mem_lastPrefCars.mpr hxc₁
      rw [hset, Finset.mem_singleton] at hmem; exact hne (hmem ▸ hc₁)
    have hb₁ := bounds_of_mem_vacillatingCandidates_one
      (apply_mem_vacillatingCandidates_of_vacillatingOutcome hf c₁)
    have hxc₁_lt : (x c₁).1 < k + 1 :=
      Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (x c₁).2) (fun hv ↦ hxc₁_ne (Fin.ext hv))
    have hxc₁_eq : x c₁ = (Fin.last k).castSucc := by
      ext; have : (f c₁).1 = k + 1 := by simp [hc₁]
      simp; omega
    have hante_mem : (Fin.last k).castSucc ∈ ((List.ofFn f).take c₁.1).toFinset :=
      hxc₁_eq ▸ mem_take_of_outcome_ne hf
        (by rw [hxc₁_eq, hc₁]; exact (Fin.castSucc_ne_last _).symm)
    rcases (mem_take_ofFn_toFinset_iff f c₁.1 _).mp hante_mem with ⟨v, hvc₁, hfv⟩
    have hxp : x p = Fin.last (k + 1) := mem_lastPrefCars.mp (by rw [hset]; simp)
    rcases (mem_take_ofFn_toFinset_iff f p.1 _).mp
        (hxp ▸ mem_take_of_outcome_ne hf (hxp.symm ▸ hne)) with ⟨w, hwp, hfw⟩
    obtain rfl := hbij.1 (hfw.trans hc₁.symm)
    rcases apply_eq_last_or_penult_of_pref_last hf hxp with h1 | h2
    · exact hne h1
    · obtain rfl := hbij.1 (hfv.trans h2.symm); omega

private theorem pullback_of_lastPrefCars_eq_singleton {N : ℕ} {x f : Fin (N + 1) → Fin (N + 1)}
    {p : Fin (N + 1)} (hf : vacillatingOutcome 1 x = some f) (hset : lastPrefCars x = {p}) :
    ∃ g h : Fin N → Fin N, vacillatingOutcome 1 g = some h ∧
      p.insertNth (Fin.last N) (Fin.castSucc ∘ g) = x ∧
      p.insertNth (Fin.last N) (Fin.castSucc ∘ h) = f := by
  obtain ⟨g, hxg_eq⟩ := exists_insertNth_castPredFn (p := p)
    (mem_lastPrefCars.mp (by rw [hset]; simp)) fun u hu ↦ by
      have hmem := mem_lastPrefCars.mpr hu
      rw [hset, Finset.mem_singleton] at hmem; exact Fin.succAbove_ne p u hmem
  obtain ⟨h, hfh_eq⟩ := insertNth_castPredFn_of_inj (bijective_of_vacillatingOutcome_eq_some hf).1
    (apply_eq_last_of_lastPrefCars_eq_singleton hf hset)
  rw [← hxg_eq, ← hfh_eq, outcome_insertNth_last_last_iff] at hf
  exact ⟨g, h, hf, hxg_eq, hfh_eq⟩

private def twoLastFiber (k : ℕ) (p : Fin (k + 2)) (q : Fin (k + 1)) :
    Finset (Fin (k + 2) → Fin (k + 2)) :=
  (vacillatingParkingFunctions (k + 2)).filter fun x ↦ lastPrefCars x = {p, p.succAbove q}

private theorem exists_succAbove_of_card_lastPrefCars_eq_two {k : ℕ}
    {x : Fin (k + 2) → Fin (k + 2)} (hcard : (lastPrefCars x).card = 2) :
    ∃ (p : Fin (k + 2)) (q : Fin (k + 1)), p.1 ≤ q.1 ∧ lastPrefCars x = {p, p.succAbove q} := by
  rcases Finset.card_eq_two.mp hcard with ⟨a, b, hab, hset⟩
  obtain ⟨p, cs, hlt, hset_ord⟩ : ∃ p cs, p < cs ∧ lastPrefCars x = {p, cs} := by
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact ⟨a, b, hlt, hset⟩
    · exact absurd rfl hab
    · refine ⟨b, a, hgt, ?_⟩; rw [hset]; ext u; simp [or_comm]
  obtain ⟨q, hq⟩ := Fin.exists_succAbove_eq (Fin.ne_of_gt hlt)
  exact ⟨p, q, (succAbove_lt_iff_le p q).mp (hq ▸ hlt), hq ▸ hset_ord⟩

private theorem outcome_of_mem_twoLastFiber {k : ℕ} {p : Fin (k + 2)} {q : Fin (k + 1)}
    (hpq : p.1 ≤ q.1) {x : Fin (k + 2) → Fin (k + 2)} (hx : x ∈ twoLastFiber k p q) :
    ∃ f : Fin (k + 2) → Fin (k + 2), vacillatingOutcome 1 x = some f ∧
      f p = Fin.last (k + 1) ∧ f (p.succAbove q) = (Fin.last k).castSucc := by
  rcases Finset.mem_filter.mp hx with ⟨hx_vpf, hset⟩
  rcases isVacillatingParkingFunction_iff.mp (mem_vacillatingParkingFunctions.mp hx_vpf) with
    ⟨f, hf⟩
  have hbij := bijective_of_vacillatingOutcome_eq_some hf
  have hlt : p < p.succAbove q := (succAbove_lt_iff_le p q).mpr hpq
  have hxp : x p = Fin.last (k + 1) := mem_lastPrefCars.mp (by rw [hset]; simp)
  have hfq_or := apply_eq_last_or_penult_of_pref_last hf (c := p.succAbove q)
    (mem_lastPrefCars.mp (by rw [hset]; simp))
  have hfp : f p = Fin.last (k + 1) :=
    (apply_eq_last_or_penult_of_pref_last hf hxp).elim id fun h2 ↦ hfq_or.elim
      (fun h3 ↦ by
        have hnot : Fin.last (k + 1) ∉ ((List.ofFn f).take p.1).toFinset := by
          rw [mem_take_ofFn_toFinset_iff]
          rintro ⟨v, hvp, hfv⟩; obtain rfl := hbij.1 (hfv.trans h3.symm); exact lt_asymm hlt hvp
        have hstep := vacillatingStep_take_of_outcome hf p
        rw [hxp, vacillatingStep_of_notMem 1 hnot] at hstep; exact (Option.some.inj hstep).symm)
      fun h4 ↦ absurd (hbij.1 (h2.trans h4.symm)) (Fin.ne_of_lt hlt)
  exact ⟨f, hf, hfp,
    hfq_or.elim (fun h1 ↦ absurd (hbij.1 (hfp.trans h1.symm)) (Fin.ne_of_lt hlt)) id⟩

private theorem card_twoLastFiber {k : ℕ} (p : Fin (k + 2)) (q : Fin (k + 1)) (hpq : p.1 ≤ q.1) :
    (twoLastFiber k p q).card = (vacillatingPrefLast (k + 1) (q.1 + 1)).card := by
  symm
  refine Finset.card_bij
    (fun g _ ↦ p.insertNth (Fin.last (k + 1))
      (Function.update (Fin.castSucc ∘ g) q (Fin.last (k + 1))))
    (fun g hg ↦ ?_) (fun g₁ hg₁ g₂ hg₂ heq ↦ ?_) fun x hx ↦ ?_
  · rcases mem_vacillatingPrefLast.mp hg with ⟨h, cq, hh, hcq, hgq_val, hhq_val⟩
    rw [show cq = q by ext; omega] at hgq_val hhq_val
    exact Finset.mem_filter.mpr ⟨mem_vacillatingParkingFunctions.mpr
      (isVacillatingParkingFunction_iff.mpr ⟨_, (outcome_insertNth_two_last_iff p q hpq
        (by ext; simp; omega) h).mpr ⟨hh, by ext; simp; omega⟩⟩),
      lastPrefCars_insertNth_update p q g⟩
  · have hrem := (Fin.insertNth_inj.mp heq).2
    rcases mem_vacillatingPrefLast.mp hg₁ with ⟨_, c₁, _, hc₁, hg₁q, _⟩
    rcases mem_vacillatingPrefLast.mp hg₂ with ⟨_, c₂, _, hc₂, hg₂q, _⟩
    rw [show c₁ = q by ext; omega] at hg₁q; rw [show c₂ = q by ext; omega] at hg₂q
    funext u; by_cases hu : u = q
    · subst hu; ext; omega
    · have hu_eq := congrFun hrem u
      simpa [Function.update, hu, Fin.castSucc_inj] using hu_eq
  · rcases outcome_of_mem_twoLastFiber hpq hx with ⟨f, hf, hfp, _⟩
    have hset : lastPrefCars x = {p, p.succAbove q} := (Finset.mem_filter.mp hx).2
    have hxp : x p = Fin.last (k + 1) := mem_lastPrefCars.mp (by rw [hset]; simp)
    have hxq : x (p.succAbove q) = Fin.last (k + 1) := mem_lastPrefCars.mp (by rw [hset]; simp)
    have hgx : ∀ u : Fin (k + 1), u ≠ q → x (p.succAbove u) ≠ Fin.last (k + 1) := fun u hu hxu ↦ by
      have hmem := mem_lastPrefCars.mpr hxu
      rw [hset, Finset.mem_insert, Finset.mem_singleton] at hmem
      exact hmem.elim (Fin.succAbove_ne p u) (fun h2 ↦ hu (Fin.succAbove_right_injective h2))
    obtain ⟨h, hfh_eq⟩ :=
      insertNth_castPredFn_of_inj (bijective_of_vacillatingOutcome_eq_some hf).1 hfp
    let g : Fin (k + 1) → Fin (k + 1) := fun u ↦
      if hu : u = q then Fin.last k else (x (p.succAbove u)).castPred (hgx u hu)
    have hgq : g q = Fin.last k := by simp [g]
    have hupd : Function.update (Fin.castSucc ∘ g) q (Fin.last (k + 1)) = p.removeNth x := by
      funext u; by_cases hu : u = q
      · subst hu; simp only [Function.update_self, Fin.removeNth_apply, hxq]
      · simp [Function.update, hu, g, Fin.castSucc_castPred, Fin.removeNth_apply]
    have hxg_eq := (Fin.eq_insertNth_iff.mpr ⟨hxp, hupd.symm⟩).symm
    rw [← hxg_eq, ← hfh_eq, outcome_insertNth_two_last_iff p q hpq hgq h] at hf
    refine ⟨g, mem_vacillatingPrefLast.mpr ⟨h, q, hf.1, rfl, ?_, ?_⟩, hxg_eq⟩ <;> simp [hgq, hf.2]

private theorem pair_succAbove_eq_iff {k : ℕ} {p₁ p₂ : Fin (k + 2)} {q₁ q₂ : Fin (k + 1)}
    (h₁ : p₁.1 ≤ q₁.1) (h₂ : p₂.1 ≤ q₂.1)
    (heq : ({p₁, p₁.succAbove q₁} : Finset (Fin (k + 2))) = {p₂, p₂.succAbove q₂}) :
    p₁ = p₂ ∧ q₁ = q₂ := by
  have hlt₁ : p₁ < p₁.succAbove q₁ := (succAbove_lt_iff_le p₁ q₁).mpr h₁
  have hlt₂ : p₂ < p₂.succAbove q₂ := (succAbove_lt_iff_le p₂ q₂).mpr h₂
  have hp₁ : p₁ ∈ ({p₂, p₂.succAbove q₂} : Finset (Fin (k + 2))) := by rw [← heq]; simp
  have hp₂ : p₂ ∈ ({p₁, p₁.succAbove q₁} : Finset (Fin (k + 2))) := by rw [heq]; simp
  have hq₁ : p₁.succAbove q₁ ∈ ({p₂, p₂.succAbove q₂} : Finset (Fin (k + 2))) := by
    rw [← heq]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp₁ hp₂ hq₁
  obtain rfl : p₁ = p₂ := hp₁.elim id fun hb ↦ hp₂.elim Eq.symm fun hd ↦ absurd
    (calc p₁ < p₁.succAbove q₁ := hlt₁
      _ = p₂ := hd.symm
      _ < p₂.succAbove q₂ := hlt₂
      _ = p₁ := hb.symm) (lt_irrefl _)
  exact hq₁.elim (fun ha ↦ absurd ha (Fin.succAbove_ne p₁ q₁))
    fun hb ↦ ⟨rfl, Fin.succAbove_right_injective hb⟩

private theorem card_vacillatingPrefLast_succ (m : ℕ) {r : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ m + 1) :
    (vacillatingPrefLast (m + 1) r).card =
      (vacillatingParkingFunctions m).card +
        ∑ ℓ ∈ Finset.Icc r m, (vacillatingPrefLast m ℓ).card := by
  let cr : Fin (m + 1) := ⟨r - 1, by omega⟩
  have hcr_val : cr.1 + 1 = r := by dsimp [cr]; omega
  set S₁ := (vacillatingPrefLast (m + 1) r).filter fun x ↦ (lastPrefCars x).card = 1
  set S₂ := (vacillatingPrefLast (m + 1) r).filter fun x ↦ (lastPrefCars x).card = 2
  have hunion : vacillatingPrefLast (m + 1) r = S₁ ∪ S₂ := by
    ext x; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hx ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    rcases mem_vacillatingPrefLast.mp hx with ⟨f, c, hf, hc, hxc, _⟩
    obtain rfl : c = cr := by ext; omega
    have : 1 ≤ (lastPrefCars x).card :=
      Finset.one_le_card.mpr ⟨cr, mem_lastPrefCars.mpr (by ext; simp; omega)⟩
    have := card_lastPrefCars_le_two (mem_vacillatingParkingFunctions.mpr
      (isVacillatingParkingFunction_iff.mpr ⟨f, hf⟩))
    exact (by omega : (lastPrefCars x).card = 1 ∨ (lastPrefCars x).card = 2).elim
      (fun h1 ↦ Or.inl ⟨hx, h1⟩) (fun h2 ↦ Or.inr ⟨hx, h2⟩)
  rw [hunion, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
    have := (Finset.mem_filter.mp h₁).2; have := (Finset.mem_filter.mp h₂).2; omega)]
  congr 1
  · symm
    refine Finset.card_bij (fun g _ ↦ cr.insertNth (Fin.last m) (Fin.castSucc ∘ g))
      (fun g hg ↦ ?_)
      (fun _ _ _ _ heq ↦
        funext fun u ↦ Fin.castSucc_injective m (congrFun (Fin.insertNth_inj.mp heq).2 u))
      fun x hx ↦ ?_
    · rcases isVacillatingParkingFunction_iff.mp (mem_vacillatingParkingFunctions.mp hg) with
        ⟨h, hh⟩
      exact Finset.mem_filter.mpr ⟨mem_vacillatingPrefLast.mpr
        ⟨_, cr, (outcome_insertNth_last_last_iff cr g h).mpr hh, hcr_val,
          by rw [Fin.insertNth_apply_same]; simp, by rw [Fin.insertNth_apply_same]; simp⟩,
        by rw [lastPrefCars_insertNth_castSucc, Finset.card_singleton]⟩
    · rcases Finset.mem_filter.mp hx with ⟨hx_pref, hcard⟩
      rcases mem_vacillatingPrefLast.mp hx_pref with ⟨f, c, hf, hc, hxc, _⟩
      obtain rfl : c = cr := by ext; omega
      rcases Finset.card_eq_one.mp hcard with ⟨a, ha⟩
      have hcr_in : cr ∈ lastPrefCars x := mem_lastPrefCars.mpr (by ext; simp; omega)
      rw [ha, Finset.mem_singleton] at hcr_in; subst hcr_in
      rcases pullback_of_lastPrefCars_eq_singleton hf ha with ⟨g, h, hh, hxg_eq, _⟩
      exact ⟨g, mem_vacillatingParkingFunctions.mpr
        (isVacillatingParkingFunction_iff.mpr ⟨h, hh⟩), hxg_eq⟩
  · cases m with
    | zero =>
      have hemp : S₂ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
        have := (Finset.mem_filter.mp hx).2
        have : (lastPrefCars x).card ≤ 1 := (Finset.card_le_univ _).trans (by simp); omega
      simp [hemp, show Finset.Icc r 0 = ∅ by ext; simp; omega]
    | succ d =>
      set Q := Finset.univ.filter fun q : Fin (d + 1) ↦ cr.1 ≤ q.1
      have hS₂_eq : S₂ = Q.biUnion (twoLastFiber d cr) := by
        ext x; simp only [S₂, Q, twoLastFiber, Finset.mem_filter, Finset.mem_biUnion,
          Finset.mem_univ, true_and]
        refine ⟨fun ⟨hx_pref, hcard⟩ ↦ ?_, fun ⟨q, hcrq, hx_vpf, hset⟩ ↦ ?_⟩
        · rcases mem_vacillatingPrefLast.mp hx_pref with ⟨f, c, hf, hc, _, hfc⟩
          obtain rfl : c = cr := by ext; omega
          obtain ⟨p, q, hpq, hset⟩ := exists_succAbove_of_card_lastPrefCars_eq_two hcard
          have hx_vpf := mem_vacillatingParkingFunctions.mpr
            (isVacillatingParkingFunction_iff.mpr ⟨f, hf⟩)
          rcases outcome_of_mem_twoLastFiber hpq (Finset.mem_filter.mpr ⟨hx_vpf, hset⟩) with
            ⟨_, hf', hfp, _⟩
          obtain ⟨rfl⟩ := Option.some.inj (hf.symm.trans hf')
          obtain rfl : p = cr := (bijective_of_vacillatingOutcome_eq_some hf).1
            (hfp.trans (by ext; simp; omega))
          exact ⟨q, hpq, hx_vpf, hset⟩
        · rcases outcome_of_mem_twoLastFiber hcrq (Finset.mem_filter.mpr ⟨hx_vpf, hset⟩) with
            ⟨f, hf, hfp, _⟩
          have hxcr : x cr = Fin.last (d + 1) := mem_lastPrefCars.mp (by rw [hset]; simp)
          exact ⟨mem_vacillatingPrefLast.mpr ⟨f, cr, hf, hcr_val, by simp [hxcr], by simp [hfp]⟩,
            by rw [hset, Finset.card_pair (Fin.succAbove_ne cr q).symm]⟩
      rw [hS₂_eq, Finset.card_biUnion fun q₁ hq₁ q₂ hq₂ hne ↦ Finset.disjoint_left.mpr
        fun _ hx₁ hx₂ ↦ hne (pair_succAbove_eq_iff (Finset.mem_filter.mp hq₁).2
          (Finset.mem_filter.mp hq₂).2
          (((Finset.mem_filter.mp hx₁).2).symm.trans (Finset.mem_filter.mp hx₂).2)).2]
      exact Finset.sum_bij (fun q _ ↦ q.1 + 1)
        (fun q hq ↦ by
          have := (Finset.mem_filter.mp hq).2; exact Finset.mem_Icc.mpr ⟨by omega, q.2⟩)
        (fun _ _ _ _ _ ↦ by ext; omega)
        (fun ℓ hℓ ↦ by
          rcases Finset.mem_Icc.mp hℓ with ⟨_, _⟩
          exact ⟨⟨ℓ - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [cr]; omega⟩,
            by dsimp; omega⟩)
        fun q hq ↦ card_twoLastFiber cr q (Finset.mem_filter.mp hq).2

/-! ### First reduction and three-case decomposition of penultimate-preference functions -/

private def stepOneTarget (m i : ℕ) : Finset (Fin (m + 2) → Fin (m + 2)) :=
  (vacillatingParkingFunctions (m + 2)).filter fun g ↦
    (vacillatingOutcome 1 g).any fun h ↦
      decide ((∃ c₁ : Fin (m + 2), c₁.1 + 1 < i ∧ h c₁ = Fin.last (m + 1)) ∧
        (∃ c₂ : Fin (m + 2), c₂.1 + 1 < i ∧ h c₂ = (Fin.last m).castSucc))

private theorem mem_stepOneTarget {m i : ℕ} {g : Fin (m + 2) → Fin (m + 2)} :
    g ∈ stepOneTarget m i ↔ ∃ h : Fin (m + 2) → Fin (m + 2),
      vacillatingOutcome 1 g = some h ∧
        (∃ c₁ : Fin (m + 2), c₁.1 + 1 < i ∧ h c₁ = Fin.last (m + 1)) ∧
        (∃ c₂ : Fin (m + 2), c₂.1 + 1 < i ∧ h c₂ = (Fin.last m).castSucc) := by
  simp only [stepOneTarget, Finset.mem_filter, mem_vacillatingParkingFunctions,
    isVacillatingParkingFunction_iff, Option.any_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨_, h, hh, hc⟩ ↦ ⟨h, hh, hc⟩, fun ⟨h, hh, hc⟩ ↦ ⟨⟨h, hh⟩, h, hh, hc⟩⟩

private theorem card_vacillatingPrefPenult_eq_card_stepOneTarget {m i : ℕ}
    (hi1 : 1 ≤ i) (hin : i ≤ m + 3) :
    (vacillatingPrefPenult (m + 3) i).card = (stepOneTarget m i).card := by
  let ci : Fin (m + 3) := ⟨i - 1, by omega⟩
  have hci_val : ci.1 + 1 = i := by dsimp [ci]; omega
  symm
  refine Finset.card_bij
    (fun g _ ↦ ci.insertNth (Fin.last (m + 1)).castSucc (Fin.castSucc ∘ g)) ?_
    (fun _ _ _ _ heq ↦
      funext fun u ↦ Fin.castSucc_injective (m + 2) (congrFun (Fin.insertNth_inj.mp heq).2 u)) ?_
  · intro g hg
    rcases mem_stepOneTarget.mp hg with ⟨h, hh, ⟨c₁, hc₁, hhc₁⟩, ⟨c₂, hc₂, hhc₂⟩⟩
    have hout := (outcome_insertNth_penult_last_iff ci g h).mpr
      ⟨hh, (mem_take_ofFn_toFinset_iff h ci.1 _).mpr ⟨c₁, by dsimp [ci]; omega, hhc₁⟩,
        (mem_take_ofFn_toFinset_iff h ci.1 _).mpr ⟨c₂, by dsimp [ci]; omega, hhc₂⟩⟩
    refine mem_vacillatingPrefPenult.mpr ⟨_, ci, hout, hci_val, ?_, ?_⟩ <;>
      (rw [Fin.insertNth_apply_same]; simp)
  · intro x hx
    have hne_last := apply_ne_last_of_mem_vacillatingPrefPenult hx
    rcases mem_vacillatingPrefPenult.mp hx with ⟨f, c, hf, hc, hxc, hfc⟩
    obtain rfl : c = ci := by ext; omega
    obtain ⟨g, hxg_eq⟩ := exists_insertNth_castPredFn (p := ci) (a := (Fin.last (m + 1)).castSucc)
      (by ext; simp; omega) (fun u ↦ hne_last (ci.succAbove u))
    obtain ⟨h, hfh_eq⟩ := insertNth_castPredFn_of_inj (p := ci)
      (bijective_of_vacillatingOutcome_eq_some hf).1 (by ext; simp; omega)
    rw [← hxg_eq, ← hfh_eq, outcome_insertNth_penult_last_iff] at hf
    rcases hf with ⟨hh, hmem₁, hmem₂⟩
    rcases (mem_take_ofFn_toFinset_iff h ci.1 _).mp hmem₁ with ⟨c₁, hc₁, hhc₁⟩
    rcases (mem_take_ofFn_toFinset_iff h ci.1 _).mp hmem₂ with ⟨c₂, hc₂, hhc₂⟩
    exact ⟨g, mem_stepOneTarget.mpr ⟨h, hh, ⟨c₁, by dsimp [ci] at hc₁; omega, hhc₁⟩,
      ⟨c₂, by dsimp [ci] at hc₂; omega, hhc₂⟩⟩, hxg_eq⟩

private def targetZero (m i : ℕ) : Finset (Fin (m + 2) → Fin (m + 2)) :=
  (stepOneTarget m i).filter fun g ↦ (lastPrefCars g).card = 0
private def targetOne (m i : ℕ) : Finset (Fin (m + 2) → Fin (m + 2)) :=
  (stepOneTarget m i).filter fun g ↦ (lastPrefCars g).card = 1
private def targetTwo (m i : ℕ) : Finset (Fin (m + 2) → Fin (m + 2)) :=
  (stepOneTarget m i).filter fun g ↦ (lastPrefCars g).card = 2

private theorem card_stepOneTarget_eq_add (m i : ℕ) :
    (stepOneTarget m i).card =
      (targetTwo m i).card + (targetZero m i).card + (targetOne m i).card := by
  have hunion : stepOneTarget m i = targetTwo m i ∪ (targetZero m i ∪ targetOne m i) := by
    ext g; simp only [targetZero, targetOne, targetTwo, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hg ↦ ?_, fun h ↦ by rcases h with ⟨hg, _⟩ | ⟨hg, _⟩ | ⟨hg, _⟩ <;> exact hg⟩
    have := card_lastPrefCars_le_two (Finset.mem_filter.mp hg).1
    rcases (by omega : (lastPrefCars g).card = 2 ∨ (lastPrefCars g).card = 0 ∨
        (lastPrefCars g).card = 1) with h2 | h0 | h1
    · exact Or.inl ⟨hg, h2⟩
    · exact Or.inr (Or.inl ⟨hg, h0⟩)
    · exact Or.inr (Or.inr ⟨hg, h1⟩)
  have hdisj01 : Disjoint (targetZero m i) (targetOne m i) := Finset.disjoint_left.mpr
    fun _ h0 h1 ↦ by have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; omega
  have hdisj2 : Disjoint (targetTwo m i) (targetZero m i ∪ targetOne m i) :=
    Finset.disjoint_left.mpr fun _ h2 h01 ↦ by
      have := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h01 with h0 | h1 <;>
        (have := (Finset.mem_filter.mp ‹_›).2; omega)
  rw [hunion, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj01,
    Nat.add_assoc]

private theorem card_targetZero (m i : ℕ) :
    (targetZero m i).card =
      ∑ ℓ ∈ Finset.Icc 1 (i - 1), (vacillatingPrefPenult (m + 2) ℓ).card := by
  have heq : targetZero m i = (Finset.Icc 1 (i - 1)).biUnion (vacillatingPrefPenult (m + 2)) := by
    ext g; simp only [targetZero, Finset.mem_filter, Finset.card_eq_zero, Finset.mem_biUnion,
      Finset.mem_Icc]
    refine ⟨fun ⟨hg, hemp⟩ ↦ ?_, fun ⟨ℓ, ⟨hℓ1, hℓi⟩, hg⟩ ↦ ?_⟩
    · rcases mem_stepOneTarget.mp hg with ⟨h, hh, ⟨c₁, hc₁, hhc₁⟩, _⟩
      have hne_last : g c₁ ≠ Fin.last (m + 1) := fun hgc₁ ↦
        Finset.notMem_empty c₁ (hemp ▸ mem_lastPrefCars.mpr hgc₁)
      have hb := bounds_of_mem_vacillatingCandidates_one
        (apply_mem_vacillatingCandidates_of_vacillatingOutcome hh c₁)
      have hgc₁_lt : (g c₁).1 < m + 1 :=
        Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (g c₁).2) (fun hv ↦ hne_last (Fin.ext hv))
      have : (h c₁).1 = m + 1 := by simp [hhc₁]
      exact ⟨c₁.1 + 1, ⟨Nat.succ_pos _, by omega⟩, mem_vacillatingPrefPenult.mpr
        ⟨h, c₁, hh, rfl, by omega, by simp [hhc₁]⟩⟩
    · have hemp : lastPrefCars g = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun u hu ↦
        apply_ne_last_of_mem_vacillatingPrefPenult hg u (mem_lastPrefCars.mp hu)
      rcases mem_vacillatingPrefPenult.mp hg with ⟨h, c₁, hh, rfl, hgc₁, hhc₁⟩
      have hgc₁_eq : g c₁ = (Fin.last m).castSucc := by ext; simp; omega
      have hhc₁_eq : h c₁ = Fin.last (m + 1) := by ext; simp; omega
      rcases (mem_take_ofFn_toFinset_iff h c₁.1 _).mp (hgc₁_eq ▸ mem_take_of_outcome_ne hh
          (by rw [hgc₁_eq, hhc₁_eq]; exact (Fin.castSucc_ne_last _).symm)) with ⟨c₂, hc₂, hhc₂⟩
      exact ⟨mem_stepOneTarget.mpr ⟨h, hh, ⟨c₁, by omega, hhc₁_eq⟩,
        ⟨c₂, by omega, hhc₂⟩⟩, hemp⟩
  rw [heq, Finset.card_biUnion]
  intro a _ b _ hab
  refine (disjoint_vacillatingSpotLast hab).mono ?_ ?_ <;>
    (rw [vacillatingSpotLast_eq_union]; exact Finset.subset_union_right)

private theorem card_filter_lt_fin {M K : ℕ} (hKM : K ≤ M) :
    (Finset.univ.filter fun c : Fin M ↦ c.1 < K).card = K := by
  suffices (Finset.univ.filter fun c : Fin M ↦ c.1 < K).card = (Finset.range K).card by
    simpa using this
  symm
  exact Finset.card_bij (fun k hk ↦ ⟨k, Nat.lt_of_lt_of_le (Finset.mem_range.mp hk) hKM⟩)
    (fun k hk ↦ by simp [Finset.mem_range.mp hk]) (fun _ _ _ _ ↦ congrArg Fin.val)
    fun c hc ↦ ⟨c.1, Finset.mem_range.mpr (Finset.mem_filter.mp hc).2, Fin.ext rfl⟩

private theorem card_targetOne {m i : ℕ} (hin : i ≤ m + 3) :
    (targetOne m i).card =
      (i - 1) * ∑ ℓ ∈ Finset.Icc 1 (i - 2), (vacillatingSpotLast (m + 1) ℓ).card := by
  rw [← card_filter_lt_fin (M := m + 2) (K := i - 1) (by omega),
    ← Finset.card_biUnion (s := Finset.Icc 1 (i - 2)) (t := vacillatingSpotLast (m + 1))
      (fun _ _ _ _ hab ↦ disjoint_vacillatingSpotLast hab),
    ← Finset.card_product]
  symm
  refine Finset.card_bij
    (fun (p : Fin (m + 2) × (Fin (m + 1) → Fin (m + 1))) _ ↦
      p.1.insertNth (Fin.last (m + 1)) (Fin.castSucc ∘ p.2)) ?_ ?_ ?_
  · rintro ⟨cj, g₂⟩ hp
    rcases Finset.mem_product.mp hp with ⟨hcj_mem, hg₂_mem⟩
    have hcj_lt : cj.1 < i - 1 := (Finset.mem_filter.mp hcj_mem).2
    rcases Finset.mem_biUnion.mp hg₂_mem with ⟨ℓ, hℓ_Icc, hg₂⟩
    rcases Finset.mem_Icc.mp hℓ_Icc with ⟨_, hℓ2⟩
    rcases mem_vacillatingSpotLast.mp hg₂ with ⟨h₂, c₂', hh₂, hc₂', hhc₂'⟩
    have hhc₂'_eq : h₂ c₂' = Fin.last m := by ext; simp; omega
    have hout := (outcome_insertNth_last_last_iff cj g₂ h₂).mpr hh₂
    have hc₂_lt : (cj.succAbove c₂').1 + 1 < i := by
      have := (val_succAbove_lt_iff hcj_lt c₂').mpr (by omega); omega
    exact Finset.mem_filter.mpr ⟨mem_stepOneTarget.mpr
      ⟨_, hout, ⟨cj, by omega, Fin.insertNth_apply_same _ _ _⟩,
        ⟨cj.succAbove c₂', hc₂_lt, by
          rw [Fin.insertNth_apply_succAbove, Function.comp_apply, hhc₂'_eq]⟩⟩,
      by rw [lastPrefCars_insertNth_castSucc, Finset.card_singleton]⟩
  · rintro ⟨cj₁, g₂₁⟩ _ ⟨cj₂, g₂₂⟩ _ heq
    have hset := congrArg lastPrefCars heq
    rw [lastPrefCars_insertNth_castSucc, lastPrefCars_insertNth_castSucc,
      Finset.singleton_inj] at hset
    subst hset
    exact Prod.ext rfl
      (funext fun u ↦ Fin.castSucc_injective (m + 1) (congrFun (Fin.insertNth_inj.mp heq).2 u))
  · intro g₁ hg₁
    rcases Finset.mem_filter.mp hg₁ with ⟨hg₁_step, hcard⟩
    rcases mem_stepOneTarget.mp hg₁_step with ⟨h₁, hh₁, ⟨c₁, hc₁, hhc₁⟩, ⟨c₂, hc₂, hhc₂⟩⟩
    have hbij := bijective_of_vacillatingOutcome_eq_some hh₁
    rcases Finset.card_eq_one.mp hcard with ⟨cj, hset⟩
    have hhcj := apply_eq_last_of_lastPrefCars_eq_singleton hh₁ hset
    obtain rfl : cj = c₁ := hbij.1 (hhcj.trans hhc₁.symm)
    rcases pullback_of_lastPrefCars_eq_singleton hh₁ hset with ⟨g₂, h₂, hh₂, hxg_eq, hfh_eq⟩
    obtain ⟨c₂', hc₂'_eq⟩ := Fin.exists_succAbove_eq
      (fun heq : c₂ = cj ↦ Fin.castSucc_ne_last _ (hhc₂.symm.trans (heq ▸ hhcj)))
    have hhc₂' : h₂ c₂' = Fin.last m := Fin.castSucc_injective (m + 1) (by
      have happ := congrFun hfh_eq (cj.succAbove c₂')
      rw [Fin.insertNth_apply_succAbove, Function.comp_apply, hc₂'_eq, hhc₂] at happ; exact happ)
    have hc₂'_bound : c₂'.1 + 1 ≤ i - 2 := by
      have := (val_succAbove_lt_iff (p := cj) (K := i - 1) (by omega) c₂').mp
        (by rw [hc₂'_eq]; omega)
      omega
    exact ⟨(cj, g₂), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by dsimp; omega⟩,
      Finset.mem_biUnion.mpr ⟨c₂'.1 + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos _, hc₂'_bound⟩,
        mem_vacillatingSpotLast.mpr ⟨h₂, c₂', hh₂, rfl, by simp [hhc₂']⟩⟩⟩, hxg_eq⟩

private theorem card_targetTwo {m i : ℕ} (hin : i ≤ m + 3) :
    (targetTwo m i).card =
      ∑ r ∈ Finset.Icc 1 (i - 2), r * (vacillatingPrefLast (m + 1) r).card := by
  set P := (Finset.univ.filter fun q : Fin (m + 1) ↦ q.1 + 1 ≤ i - 2).sigma
    fun q ↦ Finset.univ.filter fun ch : Fin (m + 2) ↦ ch.1 ≤ q.1
  have hT_eq : targetTwo m i = P.biUnion fun pq ↦ twoLastFiber m pq.2 pq.1 := by
    ext g₁; simp only [targetTwo, P, twoLastFiber, Finset.mem_filter, Finset.mem_biUnion,
      Finset.mem_sigma, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hg₁_step, hcard⟩ ↦ ?_, fun ⟨⟨q, ch⟩, ⟨hq_bound, hchq⟩, hg₁_vpf, hset⟩ ↦ ?_⟩
    · rcases mem_stepOneTarget.mp hg₁_step with ⟨h₁, hh₁, _, ⟨c₂, hc₂, hhc₂⟩⟩
      obtain ⟨ch, q, hchq, hset⟩ := exists_succAbove_of_card_lastPrefCars_eq_two hcard
      have hg₁_vpf := mem_vacillatingParkingFunctions.mpr
        (isVacillatingParkingFunction_iff.mpr ⟨h₁, hh₁⟩)
      rcases outcome_of_mem_twoLastFiber hchq (Finset.mem_filter.mpr ⟨hg₁_vpf, hset⟩) with
        ⟨_, hh₁', _, hfq⟩
      obtain ⟨rfl⟩ := Option.some.inj (hh₁.symm.trans hh₁')
      rw [← (bijective_of_vacillatingOutcome_eq_some hh₁).1 (hfq.trans hhc₂.symm),
        val_succAbove_of_le ch q hchq] at hc₂
      exact ⟨⟨q, ch⟩, ⟨by dsimp; omega, hchq⟩, hg₁_vpf, hset⟩
    · dsimp only at hq_bound hchq hset
      rcases outcome_of_mem_twoLastFiber hchq (Finset.mem_filter.mpr ⟨hg₁_vpf, hset⟩) with
        ⟨h₁, hh₁, hfp, hfq⟩
      exact ⟨mem_stepOneTarget.mpr ⟨h₁, hh₁, ⟨ch, by omega, hfp⟩,
        ⟨ch.succAbove q, by rw [val_succAbove_of_le ch q hchq]; omega, hfq⟩⟩,
        by rw [hset, Finset.card_pair (Fin.succAbove_ne ch q).symm]⟩
  rw [hT_eq, Finset.card_biUnion fun ⟨_, _⟩ h₁ ⟨_, _⟩ h₂ hne ↦ Finset.disjoint_left.mpr
    fun _ hx₁ hx₂ ↦ hne (by
      obtain ⟨rfl, rfl⟩ := pair_succAbove_eq_iff (Finset.mem_filter.mp (Finset.mem_sigma.mp h₁).2).2
        (Finset.mem_filter.mp (Finset.mem_sigma.mp h₂).2).2
        (((Finset.mem_filter.mp hx₁).2).symm.trans (Finset.mem_filter.mp hx₂).2); rfl),
    Finset.sum_sigma]
  refine Finset.sum_bij (fun q _ ↦ q.1 + 1)
    (fun q hq ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos _, (Finset.mem_filter.mp hq).2⟩)
    (fun _ _ _ _ _ ↦ by ext; omega)
    (fun r hr ↦ by
      rcases Finset.mem_Icc.mp hr with ⟨_, _⟩
      exact ⟨⟨r - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
        by dsimp; omega⟩)
    fun q _ ↦ ?_
  have hcongr : (∑ ch ∈ Finset.univ.filter (fun ch : Fin (m + 2) ↦ ch.1 ≤ q.1),
      (twoLastFiber m ch q).card) =
      ∑ _ch ∈ Finset.univ.filter (fun ch : Fin (m + 2) ↦ ch.1 < q.1 + 1),
        (vacillatingPrefLast (m + 1) (q.1 + 1)).card := by
    rw [show (Finset.univ.filter fun ch : Fin (m + 2) ↦ ch.1 ≤ q.1) =
      Finset.univ.filter fun ch : Fin (m + 2) ↦ ch.1 < q.1 + 1 by ext; simp]
    exact Finset.sum_congr rfl fun ch hch ↦
      card_twoLastFiber ch q (Nat.lt_succ_iff.mp (Finset.mem_filter.mp hch).2)
  rw [hcongr, Finset.sum_const, smul_eq_mul, card_filter_lt_fin (by omega)]

/-! ### Triangular summation identities, main recurrence, rational form, and `n = 4` values -/

private theorem two_mul_sum_Icc_one (K : ℕ) : 2 * ∑ r ∈ Finset.Icc 1 K, r = K * (K + 1) := by
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_Icc_succ_top (Nat.succ_pos K), mul_add, ih]; ring

private theorem sum_Icc_one_id (K : ℕ) : ∑ r ∈ Finset.Icc 1 K, r = K * (K + 1) / 2 := by
  rw [← two_mul_sum_Icc_one K, Nat.mul_div_cancel_left _ (by omega)]

private theorem sum_Icc_mul_sum_Icc (V : ℕ) (f : ℕ → ℕ) {m i : ℕ}
    (hi1 : 1 ≤ i) (hin : i ≤ m + 3) :
    (∑ r ∈ Finset.Icc 1 (i - 2), r * (V + ∑ ℓ ∈ Finset.Icc r m, f ℓ)) =
      ((i - 1) * (i - 2) / 2) * V +
        ∑ ℓ ∈ Finset.Icc 1 (i - 3), (ℓ * (ℓ + 1) / 2) * f ℓ +
        ((i - 2) * (i - 1) / 2) * ∑ ℓ ∈ Finset.Icc (i - 2) m, f ℓ := by
  rcases le_or_gt i 2 with hi2 | hi3
  · simp [show i - 2 = 0 by omega, show i - 3 = 0 by omega]
  · set K := i - 2
    rw [show i - 1 = K + 1 by omega, show i - 3 = K - 1 by omega]
    have hlhs : (∑ r ∈ Finset.Icc 1 K, r * (V + ∑ ℓ ∈ Finset.Icc r m, f ℓ)) =
        ((K + 1) * K / 2) * V + ∑ r ∈ Finset.Icc 1 K, r * ∑ ℓ ∈ Finset.Icc r m, f ℓ := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_Icc_one_id K,
        Nat.mul_comm (K + 1) K]
    rw [hlhs, Nat.add_assoc]; congr 1
    have hswap : (∑ r ∈ Finset.Icc 1 K, r * ∑ ℓ ∈ Finset.Icc r m, f ℓ) =
        ∑ ℓ ∈ Finset.Icc 1 m, (∑ r ∈ Finset.Icc 1 (min K ℓ), r) * f ℓ := by
      have hL : (∑ r ∈ Finset.Icc 1 K, r * ∑ ℓ ∈ Finset.Icc r m, f ℓ) =
          ∑ p ∈ (Finset.Icc 1 K).sigma (fun r ↦ Finset.Icc r m), p.1 * f p.2 := by
        rw [Finset.sum_sigma]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
      have hR : (∑ ℓ ∈ Finset.Icc 1 m, (∑ r ∈ Finset.Icc 1 (min K ℓ), r) * f ℓ) =
          ∑ p ∈ (Finset.Icc 1 m).sigma (fun ℓ ↦ Finset.Icc 1 (min K ℓ)), p.2 * f p.1 := by
        rw [Finset.sum_sigma]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_mul _ _ _
      rw [hL, hR]
      exact Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩)
        (fun ⟨_, _⟩ hp ↦ by simp only [Finset.mem_sigma, Finset.mem_Icc, le_min_iff] at hp ⊢; omega)
        (fun ⟨_, _⟩ _ ⟨_, _⟩ _ heq ↦ by cases heq; rfl)
        (fun ⟨ℓ, r⟩ hp ↦ ⟨⟨r, ℓ⟩,
          by simp only [Finset.mem_sigma, Finset.mem_Icc, le_min_iff] at hp ⊢; omega, rfl⟩)
        fun ⟨_, _⟩ _ ↦ rfl
    rw [hswap, show Finset.Icc 1 m = Finset.Icc 1 (K - 1) ∪ Finset.Icc K m by ext; simp; omega,
      Finset.sum_union (Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by simp at h₁ h₂; omega),
      Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun ℓ hℓ ↦ by
        rw [min_eq_right (by have := (Finset.mem_Icc.mp hℓ).2; omega), sum_Icc_one_id]
    · exact Finset.sum_congr rfl fun ℓ hℓ ↦ by
        rw [min_eq_left (Finset.mem_Icc.mp hℓ).1, sum_Icc_one_id]

/-- Five-term recursive formula for the cardinality of the penultimate-preference vacillating
parking function subset `\mathrm{VPF}_{n, [i]}`
(`Papers.arxiv_2402_02538.vacillatingPrefPenult n i`) for `3 ≤ n` and `1 ≤ i ≤ n`. -/
theorem card_vacillatingPrefPenult_recurrence {n i : ℕ} (hn : 3 ≤ n) (hi1 : 1 ≤ i) (hin : i ≤ n) :
    (vacillatingPrefPenult n i).card =
      ((i - 1) * (i - 2) / 2) * (vacillatingParkingFunctions (n - 3)).card +
        ∑ ℓ ∈ Finset.Icc 1 (i - 1), (vacillatingPrefPenult (n - 1) ℓ).card +
        (i - 1) * ∑ ℓ ∈ Finset.Icc 1 (i - 2), (vacillatingSpotLast (n - 2) ℓ).card +
        ∑ ℓ ∈ Finset.Icc 1 (i - 3), (ℓ * (ℓ + 1) / 2) * (vacillatingPrefLast (n - 3) ℓ).card +
        ((i - 2) * (i - 1) / 2) *
          ∑ ℓ ∈ Finset.Icc (i - 2) (n - 3), (vacillatingPrefLast (n - 3) ℓ).card := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega,
    show m + 3 - 3 = m by omega, card_vacillatingPrefPenult_eq_card_stepOneTarget hi1 hin,
    card_stepOneTarget_eq_add, card_targetTwo hin, card_targetZero, card_targetOne hin]
  have hrec : (∑ r ∈ Finset.Icc 1 (i - 2), r * (vacillatingPrefLast (m + 1) r).card) =
      ∑ r ∈ Finset.Icc 1 (i - 2),
        r * ((vacillatingParkingFunctions m).card +
          ∑ ℓ ∈ Finset.Icc r m, (vacillatingPrefLast m ℓ).card) :=
    Finset.sum_congr rfl fun r hr ↦ by
      rcases Finset.mem_Icc.mp hr with ⟨hr1, hri⟩
      rw [card_vacillatingPrefLast_succ m hr1 (by omega)]
  rw [hrec, sum_Icc_mul_sum_Icc _ _ hi1 hin]
  ac_rfl

private theorem cast_choose_two_rat (k : ℕ) :
    ((k * (k + 1) / 2 : ℕ) : ℚ) = (k : ℚ) * ((k : ℚ) + 1) / 2 := by
  rcases even_iff_exists_two_mul.mp (Nat.even_mul_succ_self k) with ⟨t, ht⟩
  rw [show k * (k + 1) / 2 = t by rw [ht, Nat.mul_div_cancel_left _ (by omega)],
    show ((k : ℚ) * ((k : ℚ) + 1)) = 2 * (t : ℚ) by exact_mod_cast ht]; ring

private theorem cast_sub_one_sub_two_div_two_rat {i : ℕ} (hi1 : 1 ≤ i) :
    (((i - 1) * (i - 2) / 2 : ℕ) : ℚ) = ((i : ℚ) - 1) * ((i : ℚ) - 2) / 2 := by
  rcases eq_or_lt_of_le hi1 with rfl | hi2
  · simp
  · rw [show (i - 1) * (i - 2) = (i - 2) * (i - 2 + 1) by
        rw [show i - 1 = i - 2 + 1 by omega, Nat.mul_comm],
      cast_choose_two_rat, Nat.cast_sub (by omega : 2 ≤ i)]; ring

/-- Companion `ℚ`-valued recursive formula for `(vacillatingPrefPenult n i).card` when `3 ≤ n`
and `1 ≤ i ≤ n`. -/
theorem card_vacillatingPrefPenult_recurrence_rat {n i : ℕ} (hn : 3 ≤ n) (hi1 : 1 ≤ i)
    (hin : i ≤ n) :
    ((vacillatingPrefPenult n i).card : ℚ) =
      (((i : ℚ) - 1) * ((i : ℚ) - 2) / 2) * ((vacillatingParkingFunctions (n - 3)).card : ℚ) +
        ∑ ℓ ∈ Finset.Icc 1 (i - 1), ((vacillatingPrefPenult (n - 1) ℓ).card : ℚ) +
        ((i : ℚ) - 1) * ∑ ℓ ∈ Finset.Icc 1 (i - 2), ((vacillatingSpotLast (n - 2) ℓ).card : ℚ) +
        ∑ ℓ ∈ Finset.Icc 1 (i - 3),
          (((ℓ : ℚ) * ((ℓ : ℚ) + 1) / 2) * ((vacillatingPrefLast (n - 3) ℓ).card : ℚ)) +
        (((i : ℚ) - 2) * ((i : ℚ) - 1) / 2) *
          ∑ ℓ ∈ Finset.Icc (i - 2) (n - 3), ((vacillatingPrefLast (n - 3) ℓ).card : ℚ) := by
  rw [congrArg (Nat.cast (R := ℚ)) (card_vacillatingPrefPenult_recurrence hn hi1 hin)]; push_cast
  rw [cast_sub_one_sub_two_div_two_rat hi1, Nat.cast_sub hi1,
    show (i - 2) * (i - 1) = (i - 1) * (i - 2) from Nat.mul_comm _ _,
    cast_sub_one_sub_two_div_two_rat hi1,
    show (∑ x ∈ Finset.Icc 1 (i - 3),
        ((x * (x + 1) / 2 : ℕ) : ℚ) * ((vacillatingPrefLast (n - 3) x).card : ℚ)) =
      ∑ ℓ ∈ Finset.Icc 1 (i - 3),
        ((ℓ : ℚ) * ((ℓ : ℚ) + 1) / 2) * ((vacillatingPrefLast (n - 3) ℓ).card : ℚ) from
      Finset.sum_congr rfl fun _ _ ↦ by rw [cast_choose_two_rat]]; ring

/-- Evaluation `|\mathrm{VPF}_{4, [1]}| = 0` derived from the shifted recurrence. -/
theorem card_vacillatingPrefPenult_four_one : (vacillatingPrefPenult 4 1).card = 0 := by
  rw [card_vacillatingPrefPenult_recurrence (by omega) (by omega) (by omega)]; simp

/-- Evaluation `|\mathrm{VPF}_{4, [2]}| = 0` derived from the shifted recurrence. -/
theorem card_vacillatingPrefPenult_four_two : (vacillatingPrefPenult 4 2).card = 0 := by
  rw [card_vacillatingPrefPenult_recurrence (by omega) (by omega) (by omega)]
  simp [card_vacillatingPrefPenult_three_one]

/-- Evaluation `|\mathrm{VPF}_{4, [3]}| = 6` derived from the shifted recurrence. -/
theorem card_vacillatingPrefPenult_four_three : (vacillatingPrefPenult 4 3).card = 6 := by
  rw [card_vacillatingPrefPenult_recurrence (by omega) (by omega) (by omega)]
  simp [Finset.sum_Icc_succ_top, card_vacillatingSpotLast_eq_add,
    card_vacillatingParkingFunctions_one, card_vacillatingPrefPenult_three_one,
    card_vacillatingPrefPenult_three_two, card_vacillatingPrefLast_two_one,
    card_vacillatingPrefPenult_two_one, card_vacillatingPrefLast_one_one]

/-- Evaluation `|\mathrm{VPF}_{4, [4]}| = 20` derived from the shifted recurrence. -/
theorem card_vacillatingPrefPenult_four_four : (vacillatingPrefPenult 4 4).card = 20 := by
  rw [card_vacillatingPrefPenult_recurrence (by omega) (by omega) (by omega)]
  simp [Finset.sum_Icc_succ_top, card_vacillatingSpotLast_eq_add,
    card_vacillatingParkingFunctions_one, card_vacillatingPrefPenult_three_one,
    card_vacillatingPrefPenult_three_two, card_vacillatingPrefPenult_three_three,
    card_vacillatingPrefLast_two_one, card_vacillatingPrefPenult_two_one,
    card_vacillatingPrefLast_two_two, card_vacillatingPrefPenult_two_two,
    card_vacillatingPrefLast_one_one]

end Papers.arxiv_2402_02538
