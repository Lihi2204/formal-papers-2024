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

import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Data.Rat.Cast.Order

/-!
# Direct-Preference Last-Spot Recurrence for Vacillating Parking Functions

This module establishes the direct-preference last-spot recurrence for `\mathrm{VPF}_{n, (i)}`
(`vacillatingPrefLast n i`), enumerating vacillating parking functions of length `n` in which car
`i` both prefers spot `n` and parks in spot `n`. Writing `n = m + 2` and `c₀.1 + 1 = i`, we
partition `vacillatingPrefLast (m + 2) i` into three disjoint subsets according to whether only
`c₀` prefers spot `n`, two cars `c₀ < c₁` prefer spot `n` and none prefers `n - 1`, or two cars
`c₀ < c₁` prefer spot `n` and a unique car `c₂ > c₁` prefers `n - 1` (parking in `n - 2`), and
construct explicit bijections onto smaller vacillating parking function finsets in each case.

## Main declarations

* `Papers.arxiv_2402_02538.card_vacillatingPrefLast_recurrence`:
  exact `ℕ` recurrence for `(vacillatingPrefLast n i).card` for `2 ≤ n` and `1 ≤ i ≤ n`.
* `Papers.arxiv_2402_02538.card_vacillatingPrefLast_recurrence_rat`:
  `ℚ`-valued companion recurrence for `((vacillatingPrefLast n i).card : ℚ)`.
* `Papers.arxiv_2402_02538.card_vacillatingPrefLast_four_one`,
  `Papers.arxiv_2402_02538.card_vacillatingPrefLast_four_two`,
  `Papers.arxiv_2402_02538.card_vacillatingPrefLast_four_three`,
  `Papers.arxiv_2402_02538.card_vacillatingPrefLast_four_four`:
  evaluations of `(vacillatingPrefLast 4 i).card` for `1 ≤ i ≤ 4`.

## Source correspondence

* `arXiv:2402.02538v1`, Section 2 (`\label{mp 1}`), Theorem 2.1 (`\label{thm:multirecurrence}`),
  equation `\label{V3}`.
-/

public section

namespace Papers.arxiv_2402_02538

/-! ### List splitting, tuple insertion, and two-step boundary lifting -/

private def emb2 {m : ℕ} (u : Fin m) : Fin (m + 2) := u.castSucc.castSucc

@[simp] private lemma emb2_val {m : ℕ} (u : Fin m) : (emb2 u).1 = u.1 := rfl

private lemma emb2_injective {m : ℕ} : Function.Injective (@emb2 m) :=
  (Fin.castSucc_injective _).comp (Fin.castSucc_injective _)

@[simp] private lemma emb2_ne_last {m : ℕ} (u : Fin m) : emb2 u ≠ Fin.last (m + 1) := by
  simp [Fin.ext_iff]; omega

@[simp] private lemma emb2_ne_last' {m : ℕ} (u : Fin m) : Fin.last (m + 1) ≠ emb2 u :=
  (emb2_ne_last u).symm

@[simp] private lemma emb2_ne_penult {m : ℕ} (u : Fin m) : emb2 u ≠ (Fin.last m).castSucc := by
  simp [Fin.ext_iff]; omega

@[simp] private lemma emb2_ne_penult' {m : ℕ} (u : Fin m) : (Fin.last m).castSucc ≠ emb2 u :=
  (emb2_ne_penult u).symm

private lemma take_append_take_drop {α : Type*} (l : List α) {a b : ℕ} (h : a ≤ b) :
    l.take a ++ (l.take b).drop a = l.take b := by
  conv_lhs => arg 1; rw [← Nat.min_eq_left h, ← List.take_take]
  exact List.take_append_drop ..

private lemma ofFn_insertNth {α : Type*} {m : ℕ} (c : Fin (m + 1)) (a : α) (g : Fin m → α) :
    List.ofFn (c.insertNth a g) = (List.ofFn g).take c.1 ++ a :: (List.ofFn g).drop c.1 := by
  induction m with
  | zero => rw [Fin.eq_zero c]; simp
  | succ m ih =>
    refine c.cases (by simp) fun c' ↦ ?_
    rw [← Fin.cons_self_tail g, Fin.insertNth_succ_cons, List.ofFn_cons, List.ofFn_cons, ih c']
    simp

private lemma ofFn_split_at {α : Type*} {m : ℕ} (f : Fin m → α) (c : Fin m) :
    List.ofFn f = (List.ofFn f).take c.1 ++ f c :: (List.ofFn f).drop (c.1 + 1) := by
  have hc : c.1 < (List.ofFn f).length := by simp
  conv_lhs => rw [← List.take_append_drop c.1 (List.ofFn f)]
  rw [List.drop_eq_getElem_cons hc]; simp

private lemma insertNth_removeNth_eq_update {α : Type*} {m : ℕ}
    (r : Fin (m + 1)) (v : α) (g : Fin (m + 1) → α) :
    r.insertNth v (r.removeNth g) = Function.update g r v := by
  ext j; rcases eq_or_ne j r with rfl | hne
  · simp
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne; simp [Fin.removeNth_apply]

private lemma ofFn_update {α : Type*} {m : ℕ} (g : Fin (m + 1) → α) (r : Fin (m + 1)) (v : α) :
    List.ofFn (Function.update g r v) =
      (List.ofFn g).take r.1 ++ v :: (List.ofFn g).drop (r.1 + 1) := by
  rw [← insertNth_removeNth_eq_update, ofFn_insertNth]
  have hfg : List.ofFn g =
      (List.ofFn (r.removeNth g)).take r.1 ++ g r :: (List.ofFn (r.removeNth g)).drop r.1 := by
    conv_lhs => rw [← Function.update_eq_self r g, ← insertNth_removeNth_eq_update]
    exact ofFn_insertNth r (g r) (r.removeNth g)
  have hlen : ((List.ofFn (r.removeNth g)).take r.1).length = r.1 := by simp [Nat.le_of_lt_succ r.2]
  rw [show (List.ofFn g).take r.1 = (List.ofFn (r.removeNth g)).take r.1 by
      rw [hfg, List.take_append_of_le_length (by omega)]; simp,
    show (List.ofFn g).drop (r.1 + 1) = (List.ofFn (r.removeNth g)).drop r.1 by
      rw [hfg, List.drop_append, hlen]; simp]

private lemma succAbove_pred_of_lt' {m : ℕ} {c₀ c₁ : Fin (m + 2)} (hlt : c₀ < c₁) :
    c₀.succAbove ⟨c₁.1 - 1, by omega⟩ = c₁ := by
  ext; rw [Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def]; dsimp; omega)]; simp; omega

private lemma notMem_of_nodup_split {α : Type*} {l₁ l₂ : List α} {a : α}
    (h : (l₁ ++ a :: l₂).Nodup) : a ∉ l₁ ∧ a ∉ l₂ := by
  rw [List.nodup_append] at h
  exact ⟨fun hm ↦ h.2.2 a hm a (List.mem_cons_self ..) rfl, (List.nodup_cons.mp h.2.1).1⟩

private lemma getElem_middle {α : Type*} {l₁ l₂ : List α} {a : α} {k : ℕ}
    (hlen : l₁.length = k) (hk : k < (l₁ ++ a :: l₂).length) : (l₁ ++ a :: l₂)[k] = a := by
  rw [List.getElem_append_right (by omega)]; simp [hlen]

private lemma eq_apply_of_ofFn_eq_append {α : Type*} {n : ℕ} {f : Fin n → α} {l₁ l₂ : List α}
    {s : α} {c : Fin n} (heq : List.ofFn f = l₁ ++ s :: l₂) (hlen : l₁.length = c.1) : s = f c := by
  have h1 : (List.ofFn f)[c.1]'(by rw [List.length_ofFn]; exact c.2) = f c := List.getElem_ofFn ..
  have h2 : (List.ofFn f)[c.1]'(by rw [List.length_ofFn]; exact c.2) = s := by
    simp only [heq]; exact getElem_middle hlen _
  exact h2.symm.trans h1

private lemma exists_vacillatingOutcome_at {n k : ℕ} {x : Fin n → Fin n} {ss₁ ss₂ : List (Fin n)}
    {s : Fin n} {c : Fin n} (hrun : vacillatingRun k ∅ (List.ofFn x) = some (ss₁ ++ s :: ss₂))
    (hlen : ss₁.length = c.1) : ∃ f : Fin n → Fin n, vacillatingOutcome k x = some f ∧ f c = s := by
  obtain ⟨f, hf, hget⟩ := exists_vacillatingOutcome_of_vacillatingRun hrun
  exact ⟨f, hf, (hget c).trans (getElem_middle hlen _)⟩

private lemma vacillatingRun_emb2_of_eq_some {m : ℕ} {occ : Finset (Fin m)}
    {occ'' : Finset (Fin (m + 2))} (hocc : (Finset.univ.filter fun u ↦ emb2 u ∈ occ'') = occ)
    {ps ss : List (Fin m)} (hrun : vacillatingRun 1 occ ps = some ss) :
    vacillatingRun 1 occ'' (ps.map emb2) = some (ss.map emb2) := by
  let occ' : Finset (Fin (m + 1)) := Finset.univ.filter fun v ↦ v.castSucc ∈ occ''
  have hocc₁ : (Finset.univ.filter fun u : Fin m ↦ u.castSucc ∈ occ') = occ := by
    ext u; have hu : emb2 u ∈ occ'' ↔ u ∈ occ := by simpa using Finset.ext_iff.mp hocc u
    simpa [occ', emb2] using hu
  have h2 := vacillatingRun_castSucc_of_eq_some (occ := occ') (occ' := occ'') rfl
    (vacillatingRun_castSucc_of_eq_some hocc₁ hrun)
  rwa [show (ps.map Fin.castSucc).map Fin.castSucc = ps.map emb2 by
      simp [List.map_map, Function.comp_def, emb2],
    show (ss.map Fin.castSucc).map Fin.castSucc = ss.map emb2 by
      simp [List.map_map, Function.comp_def, emb2]] at h2

private lemma vacillatingRun_of_notMem_emb2 {m : ℕ} {occ : Finset (Fin m)}
    {occ'' : Finset (Fin (m + 2))} (hocc : (Finset.univ.filter fun u ↦ emb2 u ∈ occ'') = occ)
    {ps : List (Fin m)} {fs : List (Fin (m + 2))}
    (hrun : vacillatingRun 1 occ'' (ps.map emb2) = some fs)
    (hlast : Fin.last (m + 1) ∉ fs) (hpen : (Fin.last m).castSucc ∉ fs) :
    ∃ ss : List (Fin m), fs = ss.map emb2 ∧ vacillatingRun 1 occ ps = some ss := by
  let occ' : Finset (Fin (m + 1)) := Finset.univ.filter fun v ↦ v.castSucc ∈ occ''
  rw [show ps.map emb2 = (ps.map Fin.castSucc).map Fin.castSucc by
    simp [List.map_map, Function.comp_def, emb2]] at hrun
  obtain ⟨fs', rfl, hrun'⟩ := vacillatingRun_of_notMem_last (occ := occ') rfl hrun hlast
  have hocc₁ : (Finset.univ.filter fun u : Fin m ↦ u.castSucc ∈ occ') = occ := by
    ext u; have hu : emb2 u ∈ occ'' ↔ u ∈ occ := by simpa using Finset.ext_iff.mp hocc u
    simpa [occ', emb2] using hu
  obtain ⟨ss, rfl, hss⟩ :=
    vacillatingRun_of_notMem_last hocc₁ hrun' (fun hm ↦ hpen (List.mem_map_of_mem hm))
  exact ⟨ss, by simp [List.map_map, Function.comp_def, emb2], hss⟩

private lemma card_filter_Icc_fin {n a b : ℕ} (hb : b < n) :
    (Finset.univ.filter fun c : Fin n ↦ a ≤ c.1 ∧ c.1 ≤ b).card = b + 1 - a := by
  rw [← Nat.card_Icc a b]
  refine Finset.card_bij (fun c _ ↦ c.1)
    (fun c hc ↦ Finset.mem_Icc.mpr (Finset.mem_filter.mp hc).2) (fun _ _ _ _ h ↦ Fin.ext h)
    (fun k hk ↦ ⟨⟨k, lt_of_le_of_lt (Finset.mem_Icc.mp hk).2 hb⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mp hk⟩, rfl⟩)

/-! ### Shared two-car insertion and prefix execution on `Fin (m + 2)` -/

private def insertTwo {m : ℕ} (c₀ c₁ : Fin (m + 2)) (h : Fin m → Fin (m + 2)) :
    Fin (m + 2) → Fin (m + 2) :=
  c₀.insertNth (Fin.last (m + 1))
    ((⟨c₁.1 - 1, by omega⟩ : Fin (m + 1)).insertNth (Fin.last (m + 1)) h)

private lemma insertTwo_apply_c0 {m : ℕ} (c₀ c₁ : Fin (m + 2)) (h : Fin m → Fin (m + 2)) :
    insertTwo c₀ c₁ h c₀ = Fin.last (m + 1) := by simp [insertTwo]

private lemma insertTwo_apply_c1 {m : ℕ} {c₀ c₁ : Fin (m + 2)} (hlt : c₀ < c₁)
    (h : Fin m → Fin (m + 2)) : insertTwo c₀ c₁ h c₁ = Fin.last (m + 1) := by
  have h1 : insertTwo c₀ c₁ h (c₀.succAbove ⟨c₁.1 - 1, by omega⟩) = Fin.last (m + 1) := by
    simp [insertTwo]
  rwa [succAbove_pred_of_lt' hlt] at h1

private lemma ofFn_insertTwo {m : ℕ} {c₀ c₁ : Fin (m + 2)} (hlt : c₀ < c₁)
    (h : Fin m → Fin (m + 2)) :
    List.ofFn (insertTwo c₀ c₁ h) = (List.ofFn h).take c₀.1 ++ Fin.last (m + 1) ::
      (((List.ofFn h).take (c₁.1 - 1)).drop c₀.1 ++
        Fin.last (m + 1) :: (List.ofFn h).drop (c₁.1 - 1)) := by
  have hle : c₀.1 ≤ c₁.1 - 1 := by omega
  rw [insertTwo, ofFn_insertNth c₀, ofFn_insertNth]
  have hlen : ((List.ofFn h).take (c₁.1 - 1)).length = c₁.1 - 1 := by simp; omega
  rw [List.take_append_of_le_length (by dsimp; omega), List.take_take, Nat.min_eq_left hle,
    List.drop_append_of_le_length (by dsimp; omega)]

private lemma insertTwo_inj {m : ℕ} {c₀ c₁ d₁ : Fin (m + 2)} {h₁ h₂ : Fin m → Fin (m + 2)}
    (hlt₁ : c₀ < c₁) (hlt₂ : c₀ < d₁) (hh₁ : ∀ r, h₁ r ≠ Fin.last (m + 1))
    (heq : insertTwo c₀ c₁ h₁ = insertTwo c₀ d₁ h₂) : c₁ = d₁ ∧ h₁ = h₂ := by
  have hc_eq : c₁ = d₁ := by
    have hd : insertTwo c₀ c₁ h₁ d₁ = Fin.last (m + 1) := by
      rw [heq]; exact insertTwo_apply_c1 hlt₂ _
    obtain ⟨u, hu⟩ := Fin.exists_succAbove_eq hlt₂.ne'; rw [← hu] at hd ⊢
    let c₁' : Fin (m + 1) := ⟨c₁.1 - 1, by omega⟩
    rcases eq_or_ne u c₁' with hu_eq | hne
    · rw [hu_eq]; exact (succAbove_pred_of_lt' hlt₁).symm
    · obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hne
      rw [← hr] at hd; simp [insertTwo, c₁', hh₁ r] at hd
  rw [← hc_eq] at heq
  have hrem := congrArg (Fin.removeNth ⟨c₁.1 - 1, by omega⟩ ∘ Fin.removeNth c₀) heq
  simp only [Function.comp_apply, insertTwo, Fin.removeNth_insertNth] at hrem
  exact ⟨hc_eq, hrem⟩

private lemma val_lt_of_ne_last_of_ne_penult {m : ℕ} {x : Fin (m + 2) → Fin (m + 2)}
    {c₀ c₁ : Fin (m + 2)} (hlt₁ : c₀ < c₁)
    (honly_last : ∀ c, x c = Fin.last (m + 1) → c = c₀ ∨ c = c₁) {r : Fin m}
    (hpen : x (c₀.succAbove ((⟨c₁.1 - 1, by omega⟩ : Fin (m + 1)).succAbove r)) ≠
      (Fin.last m).castSucc) :
    (x (c₀.succAbove ((⟨c₁.1 - 1, by omega⟩ : Fin (m + 1)).succAbove r))).1 < m := by
  let c₁' : Fin (m + 1) := ⟨c₁.1 - 1, by omega⟩
  set c := c₀.succAbove (c₁'.succAbove r)
  have hc_ne₁ : c ≠ c₁ := by
    rw [← succAbove_pred_of_lt' hlt₁]
    exact fun h ↦ Fin.succAbove_ne c₁' r (Fin.succAbove_right_injective h)
  have hnot_last : x c ≠ Fin.last (m + 1) :=
    fun hl ↦ (honly_last c hl).elim (Fin.succAbove_ne c₀ _) hc_ne₁
  have hb := (x c).2; have hv1 : (x c).1 ≠ m + 1 := fun hv ↦ hnot_last (Fin.ext hv)
  have hv2 : (x c).1 ≠ m := fun hv ↦ hpen (Fin.ext hv); omega

private def occAfterTwo {m : ℕ} (ss₁ ss₂ : List (Fin m)) : Finset (Fin (m + 2)) :=
  insert (Fin.last m).castSucc
    (insert (Fin.last (m + 1)) (∅ ∪ (ss₁.map emb2).toFinset) ∪ (ss₂.map emb2).toFinset)

private lemma filter_emb2_occAfterTwo {m : ℕ} (ss₁ ss₂ : List (Fin m)) :
    (Finset.univ.filter fun u : Fin m ↦ emb2 u ∈ occAfterTwo ss₁ ss₂) =
      ∅ ∪ (ss₁ ++ ss₂).toFinset := by ext u; simp [occAfterTwo, emb2_injective.eq_iff]

private lemma run_two_last_prefix_forward {m : ℕ} {ps₁ ps₂ ss₁ ss₂ : List (Fin m)}
    {rest fs_rest : List (Fin (m + 2))} (hrun₁ : vacillatingRun 1 ∅ ps₁ = some ss₁)
    (hrun₂ : vacillatingRun 1 (∅ ∪ ss₁.toFinset) ps₂ = some ss₂)
    (hrest : vacillatingRun 1 (occAfterTwo ss₁ ss₂) rest = some fs_rest) :
    vacillatingRun 1 ∅
      (ps₁.map emb2 ++ Fin.last (m + 1) :: (ps₂.map emb2 ++ Fin.last (m + 1) :: rest)) =
      some (ss₁.map emb2 ++
        Fin.last (m + 1) :: (ss₂.map emb2 ++ (Fin.last m).castSucc :: fs_rest)) := by
  have h1 := vacillatingRun_emb2_of_eq_some (occ := ∅) (occ'' := ∅) (by ext; simp) hrun₁
  let U₁ : Finset (Fin (m + 2)) := ∅ ∪ (ss₁.map emb2).toFinset
  have hstep₀ : vacillatingStep 1 U₁ (Fin.last (m + 1)) = some (Fin.last (m + 1)) :=
    vacillatingStep_of_notMem 1 (by simp [U₁])
  let U₁' : Finset (Fin (m + 2)) := insert (Fin.last (m + 1)) U₁
  have h2 := vacillatingRun_emb2_of_eq_some (occ := ∅ ∪ ss₁.toFinset) (occ'' := U₁')
    (by ext u; simp [U₁', U₁, emb2_injective.eq_iff]) hrun₂
  let U₂ : Finset (Fin (m + 2)) := U₁' ∪ (ss₂.map emb2).toFinset
  have hlast_ne_pen : (Fin.last (m + 1) : Fin (m + 2)) ≠ (Fin.last m).castSucc := by
    simp [Fin.ext_iff]
  have hnot_pen₂ : (Fin.last m).castSucc ∉ U₂ := by simp [U₂, U₁', U₁, hlast_ne_pen.symm]
  have hstep₁ : vacillatingStep 1 U₂ (Fin.last (m + 1)) = some (Fin.last m).castSucc :=
    vacillatingStep_of_mem_of_sub_notMem 1 (Finset.mem_union_left _ (Finset.mem_insert_self ..))
      (by simp) hnot_pen₂
  exact vacillatingRun_append_eq_some_iff.mpr ⟨ss₁.map emb2, _, h1,
    vacillatingRun_cons_cons_eq_some_iff.mpr ⟨hstep₀,
      vacillatingRun_append_eq_some_iff.mpr ⟨ss₂.map emb2, _, h2,
        vacillatingRun_cons_cons_eq_some_iff.mpr ⟨hstep₁, hrest⟩, rfl⟩⟩, rfl⟩

private lemma run_two_last_prefix_backward {m : ℕ} {x f : Fin (m + 2) → Fin (m + 2)}
    {c₀ c₁ : Fin (m + 2)} {ps₁ ps₂ : List (Fin m)} {rest : List (Fin (m + 2))}
    (hf : vacillatingOutcome 1 x = some f)
    (hfc₀ : f c₀ = Fin.last (m + 1)) (hfc₁ : f c₁ = (Fin.last m).castSucc)
    (hlt : c₀ < c₁) (hlen₁ : ps₁.length = c₀.1) (hlen₂ : ps₂.length = c₁.1 - 1 - c₀.1)
    (hx_eq : List.ofFn x =
      ps₁.map emb2 ++ Fin.last (m + 1) :: (ps₂.map emb2 ++ Fin.last (m + 1) :: rest)) :
    ∃ (ss₁ ss₂ : List (Fin m)) (fs_rest : List (Fin (m + 2))),
      vacillatingRun 1 ∅ (ps₁ ++ ps₂) = some (ss₁ ++ ss₂) ∧
      vacillatingRun 1 (occAfterTwo ss₁ ss₂) rest = some fs_rest ∧
      Fin.last (m + 1) ∉ fs_rest ∧ (Fin.last m).castSucc ∉ fs_rest ∧
      List.ofFn f = ss₁.map emb2 ++
        Fin.last (m + 1) :: (ss₂.map emb2 ++ (Fin.last m).castSucc :: fs_rest) := by
  have hrun := vacillatingOutcome_eq_some_iff.mp hf; rw [hx_eq] at hrun
  rcases vacillatingRun_append_eq_some_iff.mp hrun with ⟨fs₁, r₁, hrun₁, hrun_r₁, hfeq₁⟩
  rcases vacillatingRun_cons_eq_some_iff.mp hrun_r₁ with ⟨s₀, r₂, _, hrun_r₂, rfl⟩
  rcases vacillatingRun_append_eq_some_iff.mp hrun_r₂ with ⟨fs₂, r₃, hrun₂, hrun_r₃, rfl⟩
  rcases vacillatingRun_cons_eq_some_iff.mp hrun_r₃ with ⟨s₁, fs_rest, _, hrun₃, rfl⟩
  have hfs₁_len : fs₁.length = c₀.1 := by rw [vacillatingRun_length hrun₁, List.length_map, hlen₁]
  have hfs₂_len : fs₂.length = c₁.1 - 1 - c₀.1 := by
    rw [vacillatingRun_length hrun₂, List.length_map, hlen₂]
  obtain rfl : s₀ = Fin.last (m + 1) := (eq_apply_of_ofFn_eq_append hfeq₁ hfs₁_len).trans hfc₀
  obtain rfl : s₁ = (Fin.last m).castSucc := by
    have hfeq₂ : List.ofFn f = (fs₁ ++ Fin.last (m + 1) :: fs₂) ++ s₁ :: fs_rest := by
      simpa using hfeq₁
    have hlen₁₂ : (fs₁ ++ Fin.last (m + 1) :: fs₂).length = c₁.1 := by
      have : c₀.1 < c₁.1 := hlt; simp [hfs₁_len, hfs₂_len]; omega
    exact (eq_apply_of_ofFn_eq_append hfeq₂ hlen₁₂).trans hfc₁
  have hnd : (fs₁ ++ Fin.last (m + 1) :: (fs₂ ++ (Fin.last m).castSucc :: fs_rest)).Nodup := by
    rw [← hfeq₁]; exact vacillatingRun_nodup (vacillatingOutcome_eq_some_iff.mp hf)
  obtain ⟨hlast_not₁, hlast_not_tail⟩ := notMem_of_nodup_split hnd
  obtain ⟨hpen_not₁₂, hpen_not_rest⟩ := notMem_of_nodup_split (by simpa using hnd :
    ((fs₁ ++ Fin.last (m + 1) :: fs₂) ++ (Fin.last m).castSucc :: fs_rest).Nodup)
  obtain ⟨ss₁, rfl, hss₁⟩ := vacillatingRun_of_notMem_emb2 (occ := ∅) (by ext; simp) hrun₁
    hlast_not₁ (fun hm ↦ hpen_not₁₂ (List.mem_append_left _ hm))
  obtain ⟨ss₂, rfl, hss₂⟩ := vacillatingRun_of_notMem_emb2 (occ := ∅ ∪ ss₁.toFinset)
    (by ext u; simp [emb2_injective.eq_iff]) hrun₂
    (fun hm ↦ hlast_not_tail (List.mem_append_left _ hm))
    (fun hm ↦ hpen_not₁₂ (List.mem_append_right _ (List.mem_cons_of_mem _ hm)))
  exact ⟨ss₁, ss₂, fs_rest, vacillatingRun_append_eq_some_iff.mpr ⟨ss₁, ss₂, hss₁, hss₂, rfl⟩,
    hrun₃, fun hm ↦ hlast_not_tail (List.mem_append_right _ (List.mem_cons_of_mem _ hm)),
    hpen_not_rest, hfeq₁⟩

/-! ### Structural properties of `vacillatingPrefLast` -/

private lemma not_lt_of_apply_eq_pref {n k : ℕ} {x f : Fin n → Fin n}
    (hf : vacillatingOutcome k x = some f) {c₁ c₀ : Fin n} (hlt : c₁ < c₀) : x c₁ ≠ f c₀ := by
  intro hpref
  have hrun := vacillatingOutcome_eq_some_iff.mp hf; rw [ofFn_split_at x c₁] at hrun
  rcases vacillatingRun_append_eq_some_iff.mp hrun with ⟨fs₁, fs_rest, hrun₁, hrun₂, hfeq⟩
  rcases vacillatingRun_cons_eq_some_iff.mp hrun₂ with ⟨s, fs₂, hstep, _, rfl⟩
  have hlen₁ : fs₁.length = c₁.1 := by rw [vacillatingRun_length hrun₁]; simp [Nat.le_of_lt c₁.2]
  have hs_eq : f c₁ = s := (eq_apply_of_ofFn_eq_append hfeq hlen₁).symm
  have hnot_mem : f c₀ ∉ fs₁ := fun hm ↦ by
    obtain ⟨r, hr, hfr_eq⟩ := List.mem_iff_getElem.mp hm
    have hfr : f ⟨r, by omega⟩ = fs₁[r] := by
      have h1 : (List.ofFn f)[r]'(by rw [List.length_ofFn]; omega) = f ⟨r, by omega⟩ :=
        List.getElem_ofFn ..
      rw [← h1]; simp only [hfeq, List.getElem_append_left hr]
    have : r = c₀.1 := congrArg Fin.val
      ((bijective_of_vacillatingOutcome_eq_some hf).1 (hfr.trans hfr_eq))
    omega
  rw [vacillatingStep_of_notMem k (by rw [hpref]; simp [hnot_mem])] at hstep
  obtain ⟨rfl⟩ := Option.some.inj hstep
  exact hlt.ne ((bijective_of_vacillatingOutcome_eq_some hf).1 (hs_eq.trans hpref))

private lemma mem_vacillatingPrefLast_iff_at {k i : ℕ} {c : Fin (k + 1)} (hc : c.1 + 1 = i)
    {x : Fin (k + 1) → Fin (k + 1)} :
    x ∈ vacillatingPrefLast (k + 1) i ↔ ∃ f : Fin (k + 1) → Fin (k + 1),
      vacillatingOutcome 1 x = some f ∧ x c = Fin.last k ∧ f c = Fin.last k := by
  rw [mem_vacillatingPrefLast]
  refine ⟨?_, fun ⟨f, hf, hx, hfc⟩ ↦ ⟨f, c, hf, hc, by simp [hx], by simp [hfc]⟩⟩
  rintro ⟨f, c', hf, hc', hx, hfc⟩; obtain rfl : c' = c := by ext; omega
  exact ⟨f, hf, by ext; simp; omega, by ext; simp; omega⟩

private lemma lt_and_apply_penult_of_pref_last {m : ℕ} {x f : Fin (m + 2) → Fin (m + 2)}
    {c₀ c₁ : Fin (m + 2)} (hf : vacillatingOutcome 1 x = some f)
    (hfc₀ : f c₀ = Fin.last (m + 1)) (hne : c₁ ≠ c₀) (hxc₁ : x c₁ = Fin.last (m + 1)) :
    c₀ < c₁ ∧ f c₁ = (Fin.last m).castSucc ∧
      ∀ c : Fin (m + 2), x c = Fin.last (m + 1) → c = c₀ ∨ c = c₁ := by
  have hinj := (bijective_of_vacillatingOutcome_eq_some hf).1
  have hlt : c₀ < c₁ := (lt_or_gt_of_ne hne.symm).resolve_right fun h ↦
    not_lt_of_apply_eq_pref hf h (hxc₁.trans hfc₀.symm)
  have hspot : ∀ c, x c = Fin.last (m + 1) → f c = Fin.last (m + 1) ∨ f c = (Fin.last m).castSucc :=
    fun c hxc ↦ by
      have hcand := mem_vacillatingCandidates.mp
        (apply_mem_vacillatingCandidates_of_vacillatingOutcome hf c)
      rw [hxc] at hcand; rcases hcand with h | h | h
      · exact Or.inl h
      · simp at h; exact Or.inr (by ext; simp; omega)
      · exfalso; have := (f c).2; simp at h; omega
  have hfc₁ : f c₁ = (Fin.last m).castSucc :=
    (hspot c₁ hxc₁).resolve_left fun h ↦ hne (hinj (h.trans hfc₀.symm))
  exact ⟨hlt, hfc₁, fun c hxc ↦ (hspot c hxc).imp (fun h ↦ hinj (h.trans hfc₀.symm))
    (fun h ↦ hinj (h.trans hfc₁.symm))⟩

private lemma lt_and_apply_antepenult_of_pref_penult {m : ℕ} {x f : Fin (m + 2) → Fin (m + 2)}
    {c₀ c₁ c₂ : Fin (m + 2)} (hf : vacillatingOutcome 1 x = some f)
    (hfc₀ : f c₀ = Fin.last (m + 1)) (hxc₀ : x c₀ = Fin.last (m + 1))
    (hfc₁ : f c₁ = (Fin.last m).castSucc) (hxc₁ : x c₁ = Fin.last (m + 1))
    (hxc₂ : x c₂ = (Fin.last m).castSucc) :
    c₁ < c₂ ∧ (f c₂).1 + 1 = m ∧ ∀ c : Fin (m + 2), x c = (Fin.last m).castSucc → c = c₂ := by
  have hinj := (bijective_of_vacillatingOutcome_eq_some hf).1
  have hlast_ne_pen : (Fin.last (m + 1) : Fin (m + 2)) ≠ (Fin.last m).castSucc := by
    simp [Fin.ext_iff]
  have hne₁ : c₂ ≠ c₁ := fun h ↦ hlast_ne_pen (hxc₁.symm.trans (h ▸ hxc₂))
  have hlt : c₁ < c₂ := (lt_or_gt_of_ne hne₁.symm).resolve_right fun h ↦
    not_lt_of_apply_eq_pref hf h (hxc₂.trans hfc₁.symm)
  have hval : ∀ c : Fin (m + 2), x c = (Fin.last m).castSucc → (f c).1 + 1 = m := fun c hxc ↦ by
    have hcand := mem_vacillatingCandidates.mp
      (apply_mem_vacillatingCandidates_of_vacillatingOutcome hf c)
    rw [hxc] at hcand; rcases hcand with h | h | h
    · exact absurd (hxc₁.symm.trans (hinj (h.trans hfc₁.symm) ▸ hxc)) hlast_ne_pen
    · simpa using h
    · have hfc : f c = f c₀ := by rw [hfc₀]; ext; simpa using h
      exact absurd (hxc₀.symm.trans (hinj hfc ▸ hxc)) hlast_ne_pen
  refine ⟨hlt, hval c₂ hxc₂, fun c hxc ↦ hinj ?_⟩
  ext; have := hval c hxc; have := hval c₂ hxc₂; omega

/-! ### Partition finsets for `vacillatingPrefLast (m + 2) i` -/

private def prefLastCaseA (m i : ℕ) (c₀ : Fin (m + 2)) : Finset (Fin (m + 2) → Fin (m + 2)) :=
  (vacillatingPrefLast (m + 2) i).filter fun x ↦ ∀ c, c ≠ c₀ → x c ≠ Fin.last (m + 1)

private def prefLastCaseB (m i : ℕ) (c₀ : Fin (m + 2)) : Finset (Fin (m + 2) → Fin (m + 2)) :=
  ((vacillatingPrefLast (m + 2) i).filter fun x ↦ ¬ ∀ c, c ≠ c₀ → x c ≠ Fin.last (m + 1)).filter
    fun x ↦ ∀ c, x c ≠ (Fin.last m).castSucc

private def prefLastCaseC (m i : ℕ) (c₀ : Fin (m + 2)) : Finset (Fin (m + 2) → Fin (m + 2)) :=
  ((vacillatingPrefLast (m + 2) i).filter fun x ↦ ¬ ∀ c, c ≠ c₀ → x c ≠ Fin.last (m + 1)).filter
    fun x ↦ ¬ ∀ c, x c ≠ (Fin.last m).castSucc

private lemma card_vacillatingPrefLast_eq_cases (m i : ℕ) (c₀ : Fin (m + 2)) :
    (vacillatingPrefLast (m + 2) i).card =
      (prefLastCaseA m i c₀).card + (prefLastCaseB m i c₀).card + (prefLastCaseC m i c₀).card := by
  have h1 := Finset.card_filter_add_card_filter_not (s := vacillatingPrefLast (m + 2) i)
    (p := fun x : Fin (m + 2) → Fin (m + 2) ↦ ∀ c, c ≠ c₀ → x c ≠ Fin.last (m + 1))
  have h2 := Finset.card_filter_add_card_filter_not
    (s := (vacillatingPrefLast (m + 2) i).filter fun x ↦ ¬ ∀ c, c ≠ c₀ → x c ≠ Fin.last (m + 1))
    (p := fun x : Fin (m + 2) → Fin (m + 2) ↦ ∀ c, x c ≠ (Fin.last m).castSucc)
  rw [prefLastCaseA, prefLastCaseB, prefLastCaseC]; omega

/-! ### Case A: Only car `c₀` prefers spot `n` -/

private lemma ofFn_insertOne {m : ℕ} (c₀ : Fin (m + 2)) (g : Fin (m + 1) → Fin (m + 1)) :
    List.ofFn (c₀.insertNth (Fin.last (m + 1)) (Fin.castSucc ∘ g)) =
      ((List.ofFn g).take c₀.1).map Fin.castSucc ++
        Fin.last (m + 1) :: ((List.ofFn g).drop c₀.1).map Fin.castSucc := by
  rw [ofFn_insertNth, show List.ofFn (Fin.castSucc ∘ g) = (List.ofFn g).map Fin.castSucc by
    simp [Function.comp_def], ← List.map_take, ← List.map_drop]

private lemma caseA_forward {m i : ℕ} {c₀ : Fin (m + 2)} (hc₀ : c₀.1 + 1 = i)
    {g : Fin (m + 1) → Fin (m + 1)} (hg : g ∈ vacillatingParkingFunctions (m + 1)) :
    c₀.insertNth (Fin.last (m + 1)) (Fin.castSucc ∘ g) ∈ prefLastCaseA m i c₀ := by
  rw [prefLastCaseA, Finset.mem_filter, mem_vacillatingPrefLast_iff_at hc₀]
  refine ⟨?_, fun c hne ↦ by
    obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hne; simp [Fin.castSucc_ne_last]⟩
  rcases isVacillatingParkingFunction_iff_exists_vacillatingRun.mp
    (mem_vacillatingParkingFunctions.mp hg) with ⟨ss, hrun⟩
  set ps := List.ofFn g; rw [(List.take_append_drop c₀.1 ps).symm] at hrun
  rcases vacillatingRun_append_eq_some_iff.mp hrun with ⟨ss₁, ss₂, hrun₁, hrun₂, _⟩
  have h1 := vacillatingRun_castSucc_of_eq_some (occ := ∅) (occ' := ∅) (by ext; simp) hrun₁
  have hstep : vacillatingStep 1 (∅ ∪ (ss₁.map Fin.castSucc).toFinset) (Fin.last (m + 1)) =
      some (Fin.last (m + 1)) := vacillatingStep_of_notMem 1 (by simp [Fin.castSucc_ne_last])
  have h2 : vacillatingRun 1 (insert (Fin.last (m + 1)) (∅ ∪ (ss₁.map Fin.castSucc).toFinset))
      ((ps.drop c₀.1).map Fin.castSucc) = some (ss₂.map Fin.castSucc) := by
    rw [vacillatingRun_of_last_mem (occ := ∅ ∪ ss₁.toFinset) (Finset.mem_insert_self ..)
      (by ext u; simp [Fin.castSucc_ne_last]), hrun₂]; rfl
  have htot : vacillatingRun 1 ∅
      (List.ofFn (c₀.insertNth (Fin.last (m + 1)) (Fin.castSucc ∘ g))) =
      some (ss₁.map Fin.castSucc ++ Fin.last (m + 1) :: ss₂.map Fin.castSucc) := by
    rw [ofFn_insertOne, vacillatingRun_append_eq_some_iff]
    exact ⟨ss₁.map Fin.castSucc, _, h1, vacillatingRun_cons_cons_eq_some_iff.mpr ⟨hstep, h2⟩, rfl⟩
  have hlen₁ : (ss₁.map Fin.castSucc).length = c₀.1 := by
    rw [List.length_map, vacillatingRun_length hrun₁]; simp [ps, Nat.le_of_lt_succ c₀.2]
  obtain ⟨f, hf, hfc₀⟩ := exists_vacillatingOutcome_at htot hlen₁
  exact ⟨f, hf, Fin.insertNth_apply_same .., hfc₀⟩

private lemma caseA_backward {m i : ℕ} {c₀ : Fin (m + 2)} (hc₀ : c₀.1 + 1 = i)
    {g : Fin (m + 1) → Fin (m + 1)}
    (hx : c₀.insertNth (Fin.last (m + 1)) (Fin.castSucc ∘ g) ∈ vacillatingPrefLast (m + 2) i) :
    g ∈ vacillatingParkingFunctions (m + 1) := by
  rcases (mem_vacillatingPrefLast_iff_at hc₀).mp hx with ⟨f, hf, _, hfc₀⟩
  have hrun := vacillatingOutcome_eq_some_iff.mp hf; rw [ofFn_insertOne] at hrun
  set ps := List.ofFn g
  rcases vacillatingRun_append_eq_some_iff.mp hrun with ⟨fs₁, fs_rest, hrun₁, hrun₂, hfeq⟩
  rcases vacillatingRun_cons_eq_some_iff.mp hrun₂ with ⟨s, fs₂, _, hrun₃, rfl⟩
  have hlen₁ : fs₁.length = c₀.1 := by
    rw [vacillatingRun_length hrun₁]; simp [ps, Nat.le_of_lt_succ c₀.2]
  obtain rfl : s = Fin.last (m + 1) := (eq_apply_of_ofFn_eq_append hfeq hlen₁).trans hfc₀
  have hnd : (fs₁ ++ Fin.last (m + 1) :: fs₂).Nodup := by
    rw [← hfeq]; exact vacillatingRun_nodup (vacillatingOutcome_eq_some_iff.mp hf)
  obtain ⟨ss₁, rfl, hss₁⟩ :=
    vacillatingRun_of_notMem_last (occ := ∅) (by ext; simp) hrun₁ (notMem_of_nodup_split hnd).1
  rw [vacillatingRun_of_last_mem (occ := ∅ ∪ ss₁.toFinset) (Finset.mem_insert_self ..)
    (by ext u; simp [Fin.castSucc_ne_last])] at hrun₃
  rcases Option.map_eq_some_iff.mp hrun₃ with ⟨ss₂, hss₂, _⟩
  have htot : vacillatingRun 1 ∅ ps = some (ss₁ ++ ss₂) := by
    conv_lhs => rw [← List.take_append_drop c₀.1 ps]
    exact vacillatingRun_append_eq_some_iff.mpr ⟨ss₁, ss₂, hss₁, hss₂, rfl⟩
  exact mem_vacillatingParkingFunctions.mpr
    (isVacillatingParkingFunction_iff_exists_vacillatingRun.mpr ⟨ss₁ ++ ss₂, htot⟩)

private lemma card_prefLastCaseA {m i : ℕ} {c₀ : Fin (m + 2)} (hc₀ : c₀.1 + 1 = i) :
    (prefLastCaseA m i c₀).card = (vacillatingParkingFunctions (m + 1)).card := by
  symm
  refine Finset.card_bij (fun g _ ↦ c₀.insertNth (Fin.last (m + 1)) (Fin.castSucc ∘ g))
    (fun g hg ↦ caseA_forward hc₀ hg) (fun g₁ _ g₂ _ h ↦ ?_) (fun x hx ↦ ?_)
  · have hrem := congrArg (Fin.removeNth c₀) h; simp only [Fin.removeNth_insertNth] at hrem
    exact funext fun r ↦ Fin.castSucc_injective _ (congrFun hrem r)
  · rw [prefLastCaseA, Finset.mem_filter] at hx; rcases hx with ⟨hx_mem, hx_only⟩
    rcases (mem_vacillatingPrefLast_iff_at hc₀).mp hx_mem with ⟨_, _, hxc₀, _⟩
    have hlt : ∀ r : Fin (m + 1), (x (c₀.succAbove r)).1 < m + 1 := fun r ↦ by
      have hb := (x (c₀.succAbove r)).2
      have hv : (x (c₀.succAbove r)).1 ≠ m + 1 :=
        fun hv ↦ hx_only _ (Fin.succAbove_ne c₀ r) (Fin.ext hv)
      omega
    let g : Fin (m + 1) → Fin (m + 1) := fun r ↦ ⟨(x (c₀.succAbove r)).1, hlt r⟩
    have hgx : c₀.insertNth (Fin.last (m + 1)) (Fin.castSucc ∘ g) = x := by
      rw [Fin.insertNth_eq_iff]; refine ⟨hxc₀.symm, ?_⟩; ext r; simp [g, Fin.removeNth_apply]
    exact ⟨g, caseA_backward hc₀ (hgx.symm ▸ hx_mem), hgx⟩

/-! ### Case B: Two cars `c₀ < c₁` prefer spot `n` and no car prefers spot `n - 1` -/

private lemma insertTwo_emb2_ne_penult {m : ℕ} (c₀ c₁ : Fin (m + 2)) (g : Fin m → Fin m)
    (c : Fin (m + 2)) : insertTwo c₀ c₁ (emb2 ∘ g) c ≠ (Fin.last m).castSucc := by
  have hlast_ne : (Fin.last (m + 1) : Fin (m + 2)) ≠ (Fin.last m).castSucc := by simp [Fin.ext_iff]
  rcases eq_or_ne c c₀ with rfl | hne₀
  · simp [insertTwo, hlast_ne]
  · obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq hne₀
    let c₁' : Fin (m + 1) := ⟨c₁.1 - 1, by omega⟩
    rcases eq_or_ne u c₁' with rfl | hne₁
    · simp [insertTwo, c₁', hlast_ne]
    · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hne₁; simp [insertTwo, c₁']

private lemma ofFn_insertTwo_emb2 {m : ℕ} {c₀ c₁ : Fin (m + 2)} (hlt : c₀ < c₁)
    (g : Fin m → Fin m) :
    List.ofFn (insertTwo c₀ c₁ (emb2 ∘ g)) = ((List.ofFn g).take c₀.1).map emb2 ++
      Fin.last (m + 1) :: ((((List.ofFn g).take (c₁.1 - 1)).drop c₀.1).map emb2 ++
        Fin.last (m + 1) :: ((List.ofFn g).drop (c₁.1 - 1)).map emb2) := by
  rw [ofFn_insertTwo hlt, show List.ofFn (emb2 ∘ g) = (List.ofFn g).map emb2 by
    simp [Function.comp_def], ← List.map_take, ← List.map_take, ← List.map_drop, ← List.map_drop]

private lemma split_three_ofFn {m : ℕ} {c₀ c₁ : Fin (m + 2)} (hlt : c₀ < c₁) (g : Fin m → Fin m) :
    List.ofFn g = ((List.ofFn g).take c₀.1 ++ ((List.ofFn g).take (c₁.1 - 1)).drop c₀.1) ++
      (List.ofFn g).drop (c₁.1 - 1) := by
  rw [take_append_take_drop _ (by omega), List.take_append_drop]

private lemma caseB_forward {m i : ℕ} {c₀ c₁ : Fin (m + 2)} (hc₀ : c₀.1 + 1 = i) (hlt : c₀ < c₁)
    {g : Fin m → Fin m} (hg : g ∈ vacillatingParkingFunctions m) :
    insertTwo c₀ c₁ (emb2 ∘ g) ∈ prefLastCaseB m i c₀ := by
  rw [prefLastCaseB, Finset.mem_filter, Finset.mem_filter, mem_vacillatingPrefLast_iff_at hc₀]
  refine ⟨⟨?_, by push Not; exact ⟨c₁, hlt.ne', insertTwo_apply_c1 hlt _⟩⟩,
    insertTwo_emb2_ne_penult c₀ c₁ g⟩
  rcases isVacillatingParkingFunction_iff_exists_vacillatingRun.mp
    (mem_vacillatingParkingFunctions.mp hg) with ⟨ss, hrun⟩
  rw [split_three_ofFn hlt g] at hrun; set P := List.ofFn g
  rcases vacillatingRun_append_eq_some_iff.mp hrun with ⟨ss₁₂, ss₃, hrun₁₂, hrun₃, _⟩
  rcases vacillatingRun_append_eq_some_iff.mp hrun₁₂ with ⟨ss₁, ss₂, hrun₁, hrun₂, rfl⟩
  have h3 := vacillatingRun_emb2_of_eq_some (filter_emb2_occAfterTwo ss₁ ss₂) hrun₃
  have htot : vacillatingRun 1 ∅ (List.ofFn (insertTwo c₀ c₁ (emb2 ∘ g))) =
      some (ss₁.map emb2 ++
        Fin.last (m + 1) :: (ss₂.map emb2 ++ (Fin.last m).castSucc :: ss₃.map emb2)) := by
    rw [ofFn_insertTwo_emb2 hlt]; exact run_two_last_prefix_forward hrun₁ hrun₂ h3
  have hlen₁ : (ss₁.map emb2).length = c₀.1 := by
    rw [List.length_map, vacillatingRun_length hrun₁]; simp [P]; omega
  obtain ⟨f, hf, hfc₀⟩ := exists_vacillatingOutcome_at htot hlen₁
  exact ⟨f, hf, insertTwo_apply_c0 c₀ c₁ _, hfc₀⟩

private lemma caseB_backward {m i : ℕ} {c₀ c₁ : Fin (m + 2)} (hc₀ : c₀.1 + 1 = i) (hlt : c₀ < c₁)
    {g : Fin m → Fin m} (hx : insertTwo c₀ c₁ (emb2 ∘ g) ∈ vacillatingPrefLast (m + 2) i) :
    g ∈ vacillatingParkingFunctions m := by
  rcases (mem_vacillatingPrefLast_iff_at hc₀).mp hx with ⟨f, hf, _, hfc₀⟩
  have hfc₁ := (lt_and_apply_penult_of_pref_last hf hfc₀ hlt.ne' (insertTwo_apply_c1 hlt _)).2.1
  have hlt_val : c₀.1 < c₁.1 := hlt; have hc₁_lt := c₁.2
  obtain ⟨ss₁, ss₂, fs₃, hss₁₂, hrun₃, hlast₃, hpen₃, _⟩ := run_two_last_prefix_backward hf hfc₀
    hfc₁ hlt (by simp; omega) (by simp; omega) (ofFn_insertTwo_emb2 hlt g)
  obtain ⟨ss₃, rfl, hss₃⟩ :=
    vacillatingRun_of_notMem_emb2 (filter_emb2_occAfterTwo ss₁ ss₂) hrun₃ hlast₃ hpen₃
  have htot : vacillatingRun 1 ∅ (List.ofFn g) = some ((ss₁ ++ ss₂) ++ ss₃) := by
    rw [split_three_ofFn hlt g]
    exact vacillatingRun_append_eq_some_iff.mpr ⟨ss₁ ++ ss₂, ss₃, hss₁₂, hss₃, rfl⟩
  exact mem_vacillatingParkingFunctions.mpr
    (isVacillatingParkingFunction_iff_exists_vacillatingRun.mpr ⟨(ss₁ ++ ss₂) ++ ss₃, htot⟩)

private lemma card_prefLastCaseB {m i : ℕ} {c₀ : Fin (m + 2)} (hc₀ : c₀.1 + 1 = i) :
    (prefLastCaseB m i c₀).card = (m + 2 - i) * (vacillatingParkingFunctions m).card := by
  let tailCars : Finset (Fin (m + 2)) := Finset.univ.filter fun c ↦ c₀ < c
  have hcard : tailCars.card = m + 2 - i := by
    rw [show tailCars = Finset.univ.filter fun c : Fin (m + 2) ↦ i ≤ c.1 ∧ c.1 ≤ m + 1 by
      ext c; simp only [tailCars, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
      have := c.2; omega, card_filter_Icc_fin (Nat.lt_succ_self _)]
  rw [← hcard, ← Finset.card_product tailCars (vacillatingParkingFunctions m)]; symm
  refine Finset.card_bij (fun p _ ↦ insertTwo c₀ p.1 (emb2 ∘ p.2))
    (fun p hp ↦ caseB_forward hc₀ (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
      (Finset.mem_product.mp hp).2)
    (fun ⟨c₁, g₁⟩ hp₁ ⟨d₁, g₂⟩ hp₂ h ↦ ?_) (fun x hx ↦ ?_)
  · obtain ⟨rfl, hrem⟩ := insertTwo_inj
      (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).1).2
      (Finset.mem_filter.mp (Finset.mem_product.mp hp₂).1).2 (fun _ ↦ emb2_ne_last _) h
    rw [show g₁ = g₂ from funext fun r ↦ emb2_injective (congrFun hrem r)]
  · rw [prefLastCaseB, Finset.mem_filter, Finset.mem_filter] at hx
    rcases hx with ⟨⟨hx_mem, hx_two⟩, hx_nopen⟩; push Not at hx_two
    rcases hx_two with ⟨c₁, hne₁, hxc₁⟩
    rcases (mem_vacillatingPrefLast_iff_at hc₀).mp hx_mem with ⟨f, hf, hxc₀, hfc₀⟩
    obtain ⟨hlt₁, _, honly⟩ := lt_and_apply_penult_of_pref_last hf hfc₀ hne₁ hxc₁
    let c₁' : Fin (m + 1) := ⟨c₁.1 - 1, by omega⟩
    let g : Fin m → Fin m := fun r ↦ ⟨(x (c₀.succAbove (c₁'.succAbove r))).1,
      val_lt_of_ne_last_of_ne_penult hlt₁ honly (hx_nopen _)⟩
    have hgx : insertTwo c₀ c₁ (emb2 ∘ g) = x := by
      rw [insertTwo, Fin.insertNth_eq_iff]
      refine ⟨hxc₀.symm, Fin.insertNth_eq_iff.mpr ⟨by
        simp only [Fin.removeNth_apply, succAbove_pred_of_lt' hlt₁, hxc₁], ?_⟩⟩
      ext r; simp [g, Fin.removeNth_apply, c₁']
    exact ⟨(c₁, g), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt₁⟩,
      caseB_backward hc₀ hlt₁ (hgx.symm ▸ hx_mem)⟩, hgx⟩

/-! ### Case C: Two cars `c₀ < c₁` prefer spot `n` and some car prefers spot `n - 1` -/

private lemma prefLastCaseC_zero {i : ℕ} {c₀ : Fin 2} (hc₀ : c₀.1 + 1 = i) :
    prefLastCaseC 0 i c₀ = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  rw [prefLastCaseC, Finset.mem_filter, Finset.mem_filter] at hx
  rcases hx with ⟨⟨hx_mem, hx_two⟩, hx_pen⟩; push Not at hx_two hx_pen
  rcases hx_two with ⟨c₁, hne₁, hxc₁⟩; rcases hx_pen with ⟨c₂, hxc₂⟩
  rcases (mem_vacillatingPrefLast_iff_at hc₀).mp hx_mem with ⟨f, hf, hxc₀, hfc₀⟩
  obtain ⟨_, hfc₁, _⟩ := lt_and_apply_penult_of_pref_last hf hfc₀ hne₁ hxc₁
  have := (lt_and_apply_antepenult_of_pref_penult hf hfc₀ hxc₀ hfc₁ hxc₁ hxc₂).2.1; omega

private abbrev insertTwoC {d : ℕ} (c₀ c₁ : Fin (d + 3)) (r₂ : Fin (d + 1))
    (g : Fin (d + 1) → Fin (d + 1)) : Fin (d + 3) → Fin (d + 3) :=
  insertTwo c₀ c₁ (Function.update (emb2 ∘ g) r₂ (Fin.last (d + 1)).castSucc)

private lemma update_emb2_ne_last {d : ℕ} (r₂ : Fin (d + 1)) (g : Fin (d + 1) → Fin (d + 1))
    (r : Fin (d + 1)) :
    Function.update (emb2 ∘ g) r₂ (Fin.last (d + 1)).castSucc r ≠ Fin.last (d + 2) := by
  rw [Function.update_apply]; split_ifs
  · simp [Fin.ext_iff]
  · exact emb2_ne_last (g r)

private lemma insertTwoC_apply_r2 {d : ℕ} (c₀ c₁ : Fin (d + 3)) (r₂ : Fin (d + 1))
    (g : Fin (d + 1) → Fin (d + 1)) :
    insertTwoC c₀ c₁ r₂ g (c₀.succAbove ((⟨c₁.1 - 1, by omega⟩ : Fin (d + 2)).succAbove r₂)) =
      (Fin.last (d + 1)).castSucc := by simp [insertTwo]

private lemma ofFn_insertTwoC {d : ℕ} {c₀ c₁ : Fin (d + 3)} {r₂ : Fin (d + 1)}
    (hlt : c₀ < c₁) (hle₁₂ : c₁.1 - 1 ≤ r₂.1) (g : Fin (d + 1) → Fin (d + 1)) :
    List.ofFn (insertTwoC c₀ c₁ r₂ g) = ((List.ofFn g).take c₀.1).map emb2 ++ Fin.last (d + 2) ::
      ((((List.ofFn g).take (c₁.1 - 1)).drop c₀.1).map emb2 ++ Fin.last (d + 2) ::
        ((((List.ofFn g).take r₂.1).drop (c₁.1 - 1)).map emb2 ++
          (Fin.last (d + 1)).castSucc :: ((List.ofFn g).drop (r₂.1 + 1)).map emb2)) := by
  rw [insertTwoC, ofFn_insertTwo hlt, ofFn_update, show List.ofFn (emb2 ∘ g) =
    (List.ofFn g).map emb2 by simp [Function.comp_def], ← List.map_take, ← List.map_drop]
  have hlen : (((List.ofFn g).take r₂.1).map (@emb2 (d + 1))).length = r₂.1 := by
    simp [Nat.le_of_lt r₂.2]
  rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega),
    List.drop_append_of_le_length (by omega), ← List.map_take, ← List.map_take, ← List.map_drop,
    List.take_take, Nat.min_eq_left (by omega), List.take_take, Nat.min_eq_left hle₁₂,
    ← List.map_drop]

private lemma split_four_ofFn {d : ℕ} {c₀ c₁ : Fin (d + 3)} {r₂ : Fin (d + 1)}
    (hlt : c₀ < c₁) (hle₁₂ : c₁.1 - 1 ≤ r₂.1) (g : Fin (d + 1) → Fin (d + 1)) :
    List.ofFn g = (((List.ofFn g).take c₀.1 ++ ((List.ofFn g).take (c₁.1 - 1)).drop c₀.1) ++
      ((List.ofFn g).take r₂.1).drop (c₁.1 - 1)) ++ g r₂ :: (List.ofFn g).drop (r₂.1 + 1) := by
  rw [take_append_take_drop _ (by omega), take_append_take_drop _ hle₁₂]
  exact ofFn_split_at g r₂

private lemma caseC_forward {d i ℓ : ℕ} {c₀ c₁ : Fin (d + 3)} {r₂ : Fin (d + 1)}
    (hc₀ : c₀.1 + 1 = i) (hr₂ : r₂.1 + 1 = ℓ) (hlt : c₀ < c₁) (hle₁₂ : c₁.1 - 1 ≤ r₂.1)
    {g : Fin (d + 1) → Fin (d + 1)} (hg : g ∈ vacillatingPrefLast (d + 1) ℓ) :
    insertTwoC c₀ c₁ r₂ g ∈ prefLastCaseC (d + 1) i c₀ := by
  rw [prefLastCaseC, Finset.mem_filter, Finset.mem_filter, mem_vacillatingPrefLast_iff_at hc₀]
  refine ⟨⟨?_, by push Not; exact ⟨c₁, hlt.ne', insertTwo_apply_c1 hlt _⟩⟩,
    by push Not; exact ⟨_, insertTwoC_apply_r2 c₀ c₁ r₂ g⟩⟩
  rcases (mem_vacillatingPrefLast_iff_at hr₂).mp hg with ⟨fg, hfg, _, hfgr₂⟩
  have hrun := vacillatingOutcome_eq_some_iff.mp hfg; rw [split_four_ofFn hlt hle₁₂ g] at hrun
  set P := List.ofFn g
  rcases vacillatingRun_append_eq_some_iff.mp hrun with ⟨ss₁₂₃, ss_r, hrun₁₂₃, hrun_r, hfeq⟩
  rcases vacillatingRun_append_eq_some_iff.mp hrun₁₂₃ with ⟨ss₁₂, ss₃, hrun₁₂, hrun₃, rfl⟩
  rcases vacillatingRun_append_eq_some_iff.mp hrun₁₂ with ⟨ss₁, ss₂, hrun₁, hrun₂, rfl⟩
  rcases vacillatingRun_cons_eq_some_iff.mp hrun_r with ⟨sr₂, ss₄, hstepr₂, hrun₄, rfl⟩
  have hlen₁₂₃ : ((ss₁ ++ ss₂) ++ ss₃).length = r₂.1 := by
    rw [List.length_append, List.length_append, vacillatingRun_length hrun₁,
      vacillatingRun_length hrun₂, vacillatingRun_length hrun₃]
    simp [P, Nat.le_of_lt r₂.2]; omega
  obtain rfl : sr₂ = Fin.last d := (eq_apply_of_ofFn_eq_append hfeq hlen₁₂₃).trans hfgr₂
  have h3 := vacillatingRun_emb2_of_eq_some (filter_emb2_occAfterTwo ss₁ ss₂) hrun₃
  let U₃ : Finset (Fin (d + 3)) := occAfterTwo ss₁ ss₂ ∪ (ss₃.map emb2).toFinset
  have hocc₃ : (Finset.univ.filter fun u : Fin (d + 1) ↦ emb2 u ∈ U₃) =
      ∅ ∪ ((ss₁ ++ ss₂) ++ ss₃).toFinset := by ext u; simp [U₃, occAfterTwo, emb2_injective.eq_iff]
  have hstep₂ : vacillatingStep 1 U₃ (Fin.last (d + 1)).castSucc = some (emb2 (Fin.last d)) :=
    vacillatingStep_of_mem_of_sub_notMem 1 (Finset.mem_union_left _ (Finset.mem_insert_self ..))
      (by simp) fun hm ↦ vacillatingStep_notMem_occ hstepr₂
        (hocc₃ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
  have hocc₃' : (Finset.univ.filter fun u : Fin (d + 1) ↦ emb2 u ∈ insert (emb2 (Fin.last d)) U₃) =
      insert (Fin.last d) (∅ ∪ ((ss₁ ++ ss₂) ++ ss₃).toFinset) := by
    ext u; have hu : emb2 u ∈ U₃ ↔ u ∈ (∅ : Finset _) ∪ ((ss₁ ++ ss₂) ++ ss₃).toFinset := by
      simpa using Finset.ext_iff.mp hocc₃ u
    simp [emb2_injective.eq_iff, hu]
  have h4 := vacillatingRun_emb2_of_eq_some hocc₃' hrun₄
  have hrest : vacillatingRun 1 (occAfterTwo ss₁ ss₂)
      (((P.take r₂.1).drop (c₁.1 - 1)).map emb2 ++
        (Fin.last (d + 1)).castSucc :: (P.drop (r₂.1 + 1)).map emb2) =
      some (ss₃.map emb2 ++ emb2 (Fin.last d) :: ss₄.map emb2) :=
    vacillatingRun_append_eq_some_iff.mpr ⟨ss₃.map emb2, _, h3,
      vacillatingRun_cons_cons_eq_some_iff.mpr ⟨hstep₂, h4⟩, rfl⟩
  have htot : vacillatingRun 1 ∅ (List.ofFn (insertTwoC c₀ c₁ r₂ g)) =
      some (ss₁.map emb2 ++ Fin.last (d + 2) :: (ss₂.map emb2 ++ (Fin.last (d + 1)).castSucc ::
        (ss₃.map emb2 ++ emb2 (Fin.last d) :: ss₄.map emb2))) := by
    rw [ofFn_insertTwoC hlt hle₁₂]; exact run_two_last_prefix_forward hrun₁ hrun₂ hrest
  have hlen₁ : (ss₁.map emb2).length = c₀.1 := by
    rw [List.length_map, vacillatingRun_length hrun₁]; simp [P]; omega
  obtain ⟨f, hf, hfc₀⟩ := exists_vacillatingOutcome_at htot hlen₁
  exact ⟨f, hf, insertTwo_apply_c0 c₀ c₁ _, hfc₀⟩

private lemma caseC_backward {d i ℓ : ℕ} {c₀ c₁ : Fin (d + 3)} {r₂ : Fin (d + 1)}
    (hc₀ : c₀.1 + 1 = i) (hr₂ : r₂.1 + 1 = ℓ) (hlt : c₀ < c₁) (hle₁₂ : c₁.1 - 1 ≤ r₂.1)
    {g : Fin (d + 1) → Fin (d + 1)} (hgr₂ : g r₂ = Fin.last d)
    (hx : insertTwoC c₀ c₁ r₂ g ∈ vacillatingPrefLast (d + 3) i) :
    g ∈ vacillatingPrefLast (d + 1) ℓ := by
  rcases (mem_vacillatingPrefLast_iff_at hc₀).mp hx with ⟨f, hf, hxc₀, hfc₀⟩
  have hxc₁ := insertTwo_apply_c1 hlt (Function.update (emb2 ∘ g) r₂ (Fin.last (d + 1)).castSucc)
  have hfc₁ := (lt_and_apply_penult_of_pref_last hf hfc₀ hlt.ne' hxc₁).2.1
  set c₂ : Fin (d + 3) := c₀.succAbove ((⟨c₁.1 - 1, by omega⟩ : Fin (d + 2)).succAbove r₂)
  have hxc₂ : insertTwoC c₀ c₁ r₂ g c₂ = (Fin.last (d + 1)).castSucc :=
    insertTwoC_apply_r2 c₀ c₁ r₂ g
  have hfc₂_val := (lt_and_apply_antepenult_of_pref_penult hf hfc₀ hxc₀ hfc₁ hxc₁ hxc₂).2.1
  have hfc₂ : f c₂ = emb2 (Fin.last d) := by ext; simp; omega
  have hc₂_val : c₂.1 = r₂.1 + 2 := by
    let c₁' : Fin (d + 2) := ⟨c₁.1 - 1, by omega⟩
    have hu_val : (c₁'.succAbove r₂).1 = r₂.1 + 1 := by
      rw [Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def]; dsimp [c₁']; omega)]; rfl
    change (c₀.succAbove (c₁'.succAbove r₂)).1 = r₂.1 + 2
    rw [Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def]; simp [hu_val]; omega)]; simp [hu_val]
  have hlt_val : c₀.1 < c₁.1 := hlt; have hc₁_lt := c₁.2
  obtain ⟨ss₁, ss₂, fs_rest, hss₁₂, hrun_rest, hlast_rest, hpen_rest, hfeq⟩ :=
    run_two_last_prefix_backward hf hfc₀ hfc₁ hlt
      (by simp; omega) (by simp; omega) (ofFn_insertTwoC hlt hle₁₂ g)
  rcases vacillatingRun_append_eq_some_iff.mp hrun_rest with ⟨fs₃, r₅, hrun₃, hrun_r₅, rfl⟩
  rcases vacillatingRun_cons_eq_some_iff.mp hrun_r₅ with ⟨s₂, fs₄, hstep₂, hrun₄, rfl⟩
  have hlen₁₂ : (ss₁ ++ ss₂).length = c₁.1 - 1 := by rw [vacillatingRun_length hss₁₂]; simp; omega
  have hlen₃ : fs₃.length = r₂.1 - (c₁.1 - 1) := by
    rw [vacillatingRun_length hrun₃]; simp [Nat.le_of_lt r₂.2]
  obtain rfl : s₂ = emb2 (Fin.last d) := by
    have hfeq₂ : List.ofFn f = ((ss₁.map emb2 ++ Fin.last (d + 2) :: ss₂.map emb2) ++
      (Fin.last (d + 1)).castSucc :: fs₃) ++ s₂ :: fs₄ := by simpa using hfeq
    have hlen_pre : ((ss₁.map emb2 ++ Fin.last (d + 2) :: ss₂.map emb2) ++
        (Fin.last (d + 1)).castSucc :: fs₃).length = c₂.1 := by
      have : ss₁.length + ss₂.length = c₁.1 - 1 := by simpa using hlen₁₂
      simp [hlen₃, hc₂_val]; omega
    exact (eq_apply_of_ofFn_eq_append hfeq₂ hlen_pre).trans hfc₂
  obtain ⟨ss₃, rfl, hss₃⟩ := vacillatingRun_of_notMem_emb2 (filter_emb2_occAfterTwo ss₁ ss₂) hrun₃
    (fun hm ↦ hlast_rest (List.mem_append_left _ hm))
    (fun hm ↦ hpen_rest (List.mem_append_left _ hm))
  let U₃ : Finset (Fin (d + 3)) := occAfterTwo ss₁ ss₂ ∪ (ss₃.map emb2).toFinset
  have hocc₃ : (Finset.univ.filter fun u : Fin (d + 1) ↦ emb2 u ∈ U₃) =
      ∅ ∪ ((ss₁ ++ ss₂) ++ ss₃).toFinset := by ext u; simp [U₃, occAfterTwo, emb2_injective.eq_iff]
  have hnot_emb_U₃ : emb2 (Fin.last d) ∉ U₃ := vacillatingStep_notMem_occ hstep₂
  have hstepr₂ : vacillatingStep 1 (∅ ∪ ((ss₁ ++ ss₂) ++ ss₃).toFinset) (g r₂) =
      some (Fin.last d) := by
    rw [hgr₂]; exact vacillatingStep_of_notMem 1 (by rw [← hocc₃]; simp [hnot_emb_U₃])
  have hocc₄ : (Finset.univ.filter fun u : Fin (d + 1) ↦ emb2 u ∈ insert (emb2 (Fin.last d)) U₃) =
      insert (Fin.last d) (∅ ∪ ((ss₁ ++ ss₂) ++ ss₃).toFinset) := by
    ext u; have hu : emb2 u ∈ U₃ ↔ u ∈ (∅ : Finset _) ∪ ((ss₁ ++ ss₂) ++ ss₃).toFinset := by
      simpa using Finset.ext_iff.mp hocc₃ u
    simp [emb2_injective.eq_iff, hu]
  obtain ⟨ss₄, rfl, hss₄⟩ := vacillatingRun_of_notMem_emb2 hocc₄ hrun₄
    (fun hm ↦ hlast_rest (List.mem_append_right _ (List.mem_cons_of_mem _ hm)))
    (fun hm ↦ hpen_rest (List.mem_append_right _ (List.mem_cons_of_mem _ hm)))
  have htot : vacillatingRun 1 ∅ (List.ofFn g) =
      some (((ss₁ ++ ss₂) ++ ss₃) ++ Fin.last d :: ss₄) := by
    conv_lhs => rw [split_four_ofFn hlt hle₁₂ g]
    exact vacillatingRun_append_eq_some_iff.mpr ⟨_, _,
      vacillatingRun_append_eq_some_iff.mpr ⟨_, _, hss₁₂, hss₃, rfl⟩,
      vacillatingRun_cons_cons_eq_some_iff.mpr ⟨hstepr₂, hss₄⟩, rfl⟩
  have hlen₁₂₃_ss : ((ss₁ ++ ss₂) ++ ss₃).length = r₂.1 := by
    rw [List.length_append, hlen₁₂, vacillatingRun_length hss₃]; simp [Nat.le_of_lt r₂.2]; omega
  obtain ⟨fg, hfg, hfgr₂⟩ := exists_vacillatingOutcome_at htot hlen₁₂₃_ss
  exact (mem_vacillatingPrefLast_iff_at hr₂).mpr ⟨fg, hfg, hgr₂, hfgr₂⟩

private lemma card_prefLastCaseC_succ {d i : ℕ} (hi1 : 1 ≤ i) {c₀ : Fin (d + 3)}
    (hc₀ : c₀.1 + 1 = i) :
    (prefLastCaseC (d + 1) i c₀).card =
      ∑ ℓ ∈ Finset.Icc i (d + 1), (ℓ + 1 - i) * (vacillatingPrefLast (d + 1) ℓ).card := by
  let S := (Finset.Icc i (d + 1)).sigma fun ℓ ↦
    (Finset.univ.filter fun c₁ : Fin (d + 3) ↦ i ≤ c₁.1 ∧ c₁.1 ≤ ℓ) ×ˢ
      vacillatingPrefLast (d + 1) ℓ
  have hS_card : S.card =
      ∑ ℓ ∈ Finset.Icc i (d + 1), (ℓ + 1 - i) * (vacillatingPrefLast (d + 1) ℓ).card := by
    rw [Finset.card_sigma]; refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    have hℓ_lt : ℓ < d + 3 := by have := (Finset.mem_Icc.mp hℓ).2; omega
    rw [Finset.card_product, card_filter_Icc_fin hℓ_lt]
  rw [← hS_card]; symm
  refine Finset.card_bij
    (fun s hs ↦
      have := Finset.mem_Icc.mp (Finset.mem_sigma.mp hs).1
      insertTwoC c₀ s.2.1 ⟨s.1 - 1, by omega⟩ s.2.2)
    (fun s hs ↦ ?_) (fun s₁ hs₁ s₂ hs₂ h ↦ ?_) (fun x hx ↦ ?_)
  · rcases Finset.mem_sigma.mp hs with ⟨hℓ_mem, hp⟩
    rcases Finset.mem_Icc.mp hℓ_mem with ⟨hiℓ, hℓd⟩
    rcases Finset.mem_product.mp hp with ⟨hc₁_mem, hg⟩
    rcases (Finset.mem_filter.mp hc₁_mem).2 with ⟨hic₁, hc₁ℓ⟩
    exact caseC_forward hc₀ (by dsimp; omega) (by rw [Fin.lt_def]; omega) (by dsimp; omega) hg
  · rcases Finset.mem_sigma.mp hs₁ with ⟨hℓ₁_mem, hp₁⟩
    rcases Finset.mem_sigma.mp hs₂ with ⟨hℓ₂_mem, hp₂⟩
    rcases s₁ with ⟨ℓ₁, ⟨c₁, g₁⟩⟩; rcases s₂ with ⟨ℓ₂, ⟨d₁, g₂⟩⟩
    dsimp only at hℓ₁_mem hp₁ hℓ₂_mem hp₂ h
    rcases Finset.mem_Icc.mp hℓ₁_mem with ⟨hiℓ₁, hℓ₁d⟩
    rcases Finset.mem_Icc.mp hℓ₂_mem with ⟨hiℓ₂, hℓ₂d⟩
    rcases Finset.mem_product.mp hp₁ with ⟨hc₁_mem, hg₁⟩
    rcases Finset.mem_product.mp hp₂ with ⟨hd₁_mem, hg₂⟩
    have hic₁ : i ≤ c₁.1 := (Finset.mem_filter.mp hc₁_mem).2.1
    have hid₁ : i ≤ d₁.1 := (Finset.mem_filter.mp hd₁_mem).2.1
    obtain ⟨rfl, hrem⟩ := insertTwo_inj (by rw [Fin.lt_def]; omega) (by rw [Fin.lt_def]; omega)
      (update_emb2_ne_last _ g₁) h
    let r₂₁ : Fin (d + 1) := ⟨ℓ₁ - 1, by omega⟩; let r₂₂ : Fin (d + 1) := ⟨ℓ₂ - 1, by omega⟩
    have hr_eq : r₂₁ = r₂₂ := by
      by_contra hne; have heval := congrFun hrem r₂₂
      rw [Function.update_of_ne (Ne.symm hne), Function.update_self] at heval
      exact emb2_ne_penult (g₁ r₂₂) heval
    have hℓ_eq : ℓ₁ = ℓ₂ := by have := congrArg Fin.val hr_eq; dsimp [r₂₁, r₂₂] at this; omega
    rcases hℓ_eq with rfl
    have hg₁_r : g₁ r₂₁ = Fin.last d :=
      ((mem_vacillatingPrefLast_iff_at (c := r₂₁) (by dsimp [r₂₁]; omega)).mp hg₁).choose_spec.2.1
    have hg₂_r : g₂ r₂₁ = Fin.last d :=
      ((mem_vacillatingPrefLast_iff_at (c := r₂₁) (by dsimp [r₂₁]; omega)).mp hg₂).choose_spec.2.1
    rw [show g₁ = g₂ from funext fun r ↦ by
      by_cases hr : r = r₂₁
      · subst hr; rw [hg₁_r, hg₂_r]
      · have heval := congrFun hrem r
        rw [Function.update_of_ne hr, Function.update_of_ne hr] at heval
        exact emb2_injective heval]
  · rw [prefLastCaseC, Finset.mem_filter, Finset.mem_filter] at hx
    rcases hx with ⟨⟨hx_mem, hx_two⟩, hx_pen⟩; push Not at hx_two hx_pen
    rcases hx_two with ⟨c₁, hne₁, hxc₁⟩; rcases hx_pen with ⟨c₂, hxc₂⟩
    rcases (mem_vacillatingPrefLast_iff_at hc₀).mp hx_mem with ⟨f, hf, hxc₀, hfc₀⟩
    obtain ⟨hlt₁, hfc₁, honly_last⟩ := lt_and_apply_penult_of_pref_last hf hfc₀ hne₁ hxc₁
    obtain ⟨hlt₂, _, honly_pen⟩ :=
      lt_and_apply_antepenult_of_pref_penult hf hfc₀ hxc₀ hfc₁ hxc₁ hxc₂
    let c₁' : Fin (d + 2) := ⟨c₁.1 - 1, by omega⟩
    obtain ⟨u₂, hu₂⟩ := Fin.exists_succAbove_eq (hlt₁.trans hlt₂).ne'
    have hu₂_ne : u₂ ≠ c₁' := fun h ↦ hlt₂.ne' ((hu₂.symm.trans (congrArg c₀.succAbove h)).trans
      (succAbove_pred_of_lt' (m := d + 1) hlt₁))
    obtain ⟨r₂, hr₂⟩ := Fin.exists_succAbove_eq hu₂_ne
    have hlt_u : c₁' < c₁'.succAbove r₂ := Fin.succAbove_lt_succAbove_iff.mp (by
      rw [hr₂, hu₂, succAbove_pred_of_lt' (m := d + 1) hlt₁]; exact hlt₂)
    have hle₁₂ : c₁.1 - 1 ≤ r₂.1 := by
      by_contra hnot
      have hlt_cast : r₂.castSucc < c₁' := by rw [Fin.lt_def]; dsimp [c₁']; omega
      rw [Fin.succAbove_of_castSucc_lt _ _ hlt_cast] at hlt_u; exact lt_asymm hlt_cast hlt_u
    let ℓ := r₂.1 + 1; have hlt₁_val : c₀.1 < c₁.1 := hlt₁
    have hℓ_mem : ℓ ∈ Finset.Icc i (d + 1) := by rw [Finset.mem_Icc]; dsimp [ℓ]; omega
    have hc₁_mem : c₁ ∈ Finset.univ.filter fun c : Fin (d + 3) ↦ i ≤ c.1 ∧ c.1 ≤ ℓ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by dsimp [ℓ]; omega⟩
    have hlt_d : ∀ r : Fin (d + 1), r ≠ r₂ →
        (x (c₀.succAbove (c₁'.succAbove r))).1 < d + 1 := fun r hr ↦
      val_lt_of_ne_last_of_ne_penult hlt₁ honly_last fun hp ↦ hr
        (Fin.succAbove_right_injective (Fin.succAbove_right_injective
          ((honly_pen _ hp).trans (hu₂.symm.trans (congrArg c₀.succAbove hr₂.symm)))))
    let g : Fin (d + 1) → Fin (d + 1) := fun r ↦
      if hr : r = r₂ then Fin.last d else ⟨(x (c₀.succAbove (c₁'.succAbove r))).1, hlt_d r hr⟩
    have hgx : insertTwoC c₀ c₁ r₂ g = x := by
      rw [insertTwoC, insertTwo, Fin.insertNth_eq_iff]
      refine ⟨hxc₀.symm, Fin.insertNth_eq_iff.mpr ⟨by
        simp only [Fin.removeNth_apply, succAbove_pred_of_lt' (m := d + 1) hlt₁, hxc₁], ?_⟩⟩
      funext r; by_cases hr : r = r₂
      · subst hr; simp [Fin.removeNth_apply, c₁', hr₂, hu₂, hxc₂]
      · simp only [Function.update_of_ne hr, Function.comp_apply, Fin.removeNth_apply]
        ext; simp [g, hr, c₁']
    have hr₂_eq : (⟨ℓ - 1, by omega⟩ : Fin (d + 1)) = r₂ := by ext; rfl
    refine ⟨⟨ℓ, (c₁, g)⟩, Finset.mem_sigma.mpr ⟨hℓ_mem, Finset.mem_product.mpr ⟨hc₁_mem,
      caseC_backward hc₀ rfl hlt₁ hle₁₂ (by simp [g]) (hgx.symm ▸ hx_mem)⟩⟩, ?_⟩
    dsimp only; rw [hr₂_eq, hgx]

private lemma card_prefLastCaseC {m i : ℕ} (hi1 : 1 ≤ i) {c₀ : Fin (m + 2)} (hc₀ : c₀.1 + 1 = i) :
    (prefLastCaseC m i c₀).card =
      ∑ ℓ ∈ Finset.Icc i m, (ℓ + 1 - i) * (vacillatingPrefLast m ℓ).card := by
  cases m with
  | zero =>
    rw [prefLastCaseC_zero hc₀, Finset.card_empty, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  | succ d => exact card_prefLastCaseC_succ hi1 hc₀

/-! ### Main recurrence theorems and `n = 4` evaluations -/

/-- Direct-preference last-spot recurrence for vacillating parking functions: for `2 ≤ n` and
`1 ≤ i ≤ n`, the number of vacillating parking functions of length `n` in which car `i` both
prefers spot `n` and parks in spot `n` equals
`|\mathrm{VPF}_{n - 1}| + (n - i) |\mathrm{VPF}_{n - 2}|
  + \sum_{\ell = i}^{n - 2} (\ell + 1 - i) |\mathrm{VPF}_{n - 2, (\ell)}|`. -/
theorem card_vacillatingPrefLast_recurrence {n i : ℕ} (hn : 2 ≤ n) (hi1 : 1 ≤ i) (hin : i ≤ n) :
    (vacillatingPrefLast n i).card =
      (vacillatingParkingFunctions (n - 1)).card +
        (n - i) * (vacillatingParkingFunctions (n - 2)).card +
        ∑ ℓ ∈ Finset.Icc i (n - 2), (ℓ + 1 - i) * (vacillatingPrefLast (n - 2) ℓ).card := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  let c₀ : Fin (m + 2) := ⟨i - 1, by omega⟩
  have hc₀ : c₀.1 + 1 = i := by dsimp [c₀]; omega
  rw [card_vacillatingPrefLast_eq_cases m i c₀, card_prefLastCaseA hc₀, card_prefLastCaseB hc₀,
    card_prefLastCaseC hi1 hc₀]
  rfl

/-- `ℚ`-valued companion form of `Papers.arxiv_2402_02538.card_vacillatingPrefLast_recurrence`
for `2 ≤ n`
and `1 ≤ i ≤ n`. -/
theorem card_vacillatingPrefLast_recurrence_rat {n i : ℕ} (hn : 2 ≤ n) (hi1 : 1 ≤ i)
    (hin : i ≤ n) :
    ((vacillatingPrefLast n i).card : ℚ) =
      ((vacillatingParkingFunctions (n - 1)).card : ℚ) +
        ((n : ℚ) - (i : ℚ)) * ((vacillatingParkingFunctions (n - 2)).card : ℚ) +
        ∑ ℓ ∈ Finset.Icc i (n - 2),
          (((ℓ : ℚ) + 1 - (i : ℚ)) * ((vacillatingPrefLast (n - 2) ℓ).card : ℚ)) := by
  rw [card_vacillatingPrefLast_recurrence hn hi1 hin]; push_cast [Nat.cast_sub hin]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun ℓ hℓ ↦ ?_)
  have hiℓ : i ≤ ℓ + 1 := by have := (Finset.mem_Icc.mp hℓ).1; omega
  rw [Nat.cast_sub hiℓ]; push_cast; rfl

/-- Evaluation `|\mathrm{VPF}_{4, (1)}| = 36` from `card_vacillatingPrefLast_recurrence`. -/
theorem card_vacillatingPrefLast_four_one : (vacillatingPrefLast 4 1).card = 36 := by
  rw [card_vacillatingPrefLast_recurrence (by omega) (by omega) (by omega), show 4 - 1 = 3 from rfl,
    show 4 - 2 = 2 from rfl, show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide),
    card_vacillatingParkingFunctions_three, card_vacillatingParkingFunctions_two,
    card_vacillatingPrefLast_two_one, card_vacillatingPrefLast_two_two]; rfl

/-- Evaluation `|\mathrm{VPF}_{4, (2)}| = 29` from `card_vacillatingPrefLast_recurrence`. -/
theorem card_vacillatingPrefLast_four_two : (vacillatingPrefLast 4 2).card = 29 := by
  rw [card_vacillatingPrefLast_recurrence (by omega) (by omega) (by omega), show 4 - 1 = 3 from rfl,
    show 4 - 2 = 2 from rfl, Finset.Icc_self, Finset.sum_singleton,
    card_vacillatingParkingFunctions_three, card_vacillatingParkingFunctions_two,
    card_vacillatingPrefLast_two_two]

/-- Evaluation `|\mathrm{VPF}_{4, (3)}| = 24` from `card_vacillatingPrefLast_recurrence`. -/
theorem card_vacillatingPrefLast_four_three : (vacillatingPrefLast 4 3).card = 24 := by
  rw [card_vacillatingPrefLast_recurrence (by omega) (by omega) (by omega), show 4 - 1 = 3 from rfl,
    show 4 - 2 = 2 from rfl, show Finset.Icc 3 2 = ∅ by decide, Finset.sum_empty,
    card_vacillatingParkingFunctions_three, card_vacillatingParkingFunctions_two]; rfl

/-- Evaluation `|\mathrm{VPF}_{4, (4)}| = 20` from `card_vacillatingPrefLast_recurrence`. -/
theorem card_vacillatingPrefLast_four_four : (vacillatingPrefLast 4 4).card = 20 := by
  rw [card_vacillatingPrefLast_recurrence (by omega) (by omega) (by omega), show 4 - 1 = 3 from rfl,
    show 4 - 2 = 2 from rfl, show Finset.Icc 4 2 = ∅ by decide, Finset.sum_empty,
    card_vacillatingParkingFunctions_three, card_vacillatingParkingFunctions_two]; rfl

end Papers.arxiv_2402_02538
