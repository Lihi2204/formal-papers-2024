module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunal Sharma, Minh C. Tran, "Hamiltonian
   Simulation in the Interaction Picture Using the Magnus Expansion", arXiv:2404.02966,
   https://arxiv.org/abs/2404.02966. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02966.MagnusConvergence
public import Papers.arxiv_2404_02966.MagnusShuffle
import Papers.arxiv_2404_02966.MagnusSFAlg
import TauCeti.RingTheory.Nilpotent.Log

/-!
# Magnus Expansion: Strichartz / Arnal–Casas–Chiralt Permutation Formula (Lemma 1)

This module proves Lemma 1 of Appendix A in `arXiv:2404.02966` (main.tex:L500–519), showing that
the recursive Magnus expansion terms `magnusTerm A j t` agree identically with the explicit
nested-commutator permutation integral representation of Strichartz and Arnal–Casas–Chiralt:
`Ω_j(t) = (1 / j^2) ∑_{σ ∈ S_j} ((-1)^{d_b(σ)} / C(j - 1, d_b(σ))) ∫_{Δ_j(t)} [A(τ_{σ(1)}), …]`.

## Main results

* `magnusTerm_eq_magnusPermTerm`: exact identity `magnusTerm A j t = magnusPermTerm A j t`
  for all continuous `A : ℝ → QubitOp n`, all `j : ℕ`, and all `t : ℝ` (Lemma 1, main.tex:L506–512).
* `dysonSeriesLeft_eq_exp_magnusPermSum`: Lemma 1 exponential representation (main.tex:L503).
-/

public section

noncomputable section

open Complex Matrix Filter Topology intervalIntegral
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2404_02966

section SquarefreeLog

private lemma sfAlg_pow_coeff_eq_zero_of_lt {q : ℕ} {f : SFAlg q}
    (hf0 : sfCoeff f ⟨[], List.nodup_nil⟩ = 0) :
    ∀ (r : ℕ) (w : SFWord q), w.1.length < r → sfCoeff (f ^ r) w = 0 := by
  intro r
  induction r with
  | zero => intro w hw; omega
  | succ r ih =>
    intro w hw
    rw [pow_succ', sfCoeff_mul]
    refine Finset.sum_eq_zero fun a ha => ?_
    rw [Finset.mem_range] at ha
    by_cases ha0 : a = 0
    · subst ha0
      have h0 : (⟨w.1.take 0, _⟩ : SFWord q) = ⟨[], List.nodup_nil⟩ := Subtype.ext rfl
      rw [h0, hf0, zero_mul]
    · have hlt : (w.1.drop a).length < r := by rw [List.length_drop]; omega
      rw [ih _ hlt, mul_zero]

private lemma sfAlg_pow_eq_zero {q : ℕ} {f : SFAlg q}
    (hf0 : sfCoeff f ⟨[], List.nodup_nil⟩ = 0) : f ^ (q + 1) = 0 := by
  refine sfAlg_ext_coeff fun w => ?_
  rw [sfCoeff_zero]
  have hle : w.1.length ≤ q := by simpa [Fintype.card_fin] using w.2.length_le_card
  exact sfAlg_pow_coeff_eq_zero_of_lt hf0 (q + 1) w (by omega)

/-- Product `E = ∏_{i : Fin q} (1 + X_i)` in `SFAlg q`. -/
private def sfProdExp (q : ℕ) : SFAlg q :=
  (List.ofFn fun i : Fin q => (1 : SFAlg q) + sfGen i).prod

private lemma sfProdExp_apply (q : ℕ) (w : SFWord q) :
    sfCoeff (sfProdExp q) w = if w.1.Pairwise (· < ·) then 1 else 0 := by
  have hgen : ∀ (m : ℕ) (hm : m ≤ q) (w : SFWord q),
      sfCoeff (List.ofFn fun i : Fin m => (1 : SFAlg q) + sfGen ⟨i.1, by omega⟩).prod w =
        if w.1.Pairwise (· < ·) ∧ ∀ a ∈ w.1, a.1 < m then 1 else 0 := by
    intro m
    induction m with
    | zero =>
      intro _ w
      simp only [List.ofFn_zero, List.prod_nil, sfCoeff_one]
      cases hw : w.1 with
      | nil => simp
      | cons a v =>
        have hfalse : ¬ ((a :: v).Pairwise (· < ·) ∧ ∀ x ∈ a :: v, x.1 < 0) := by
          rintro ⟨_, hlt⟩
          exact Nat.not_lt_zero _ (hlt a List.mem_cons_self)
        simp only [List.cons_ne_nil, ↓reduceIte, hfalse]
    | succ m ih =>
      intro hm w
      have hlist : (List.ofFn fun i : Fin (m + 1) => (1 : SFAlg q) + sfGen ⟨i.1, by omega⟩) =
          (List.ofFn fun i : Fin m => (1 : SFAlg q) + sfGen ⟨i.1, by omega⟩) ++
            [(1 : SFAlg q) + sfGen ⟨m, hm⟩] := by
        refine List.ext_getElem (by simp) fun idx h1 h2 => ?_
        rw [List.getElem_ofFn, List.getElem_append]
        by_cases hlt : idx < m
        · have hlt' : idx < (List.ofFn fun i : Fin m =>
              (1 : SFAlg q) + sfGen ⟨i.1, by omega⟩).length := by
            simp [hlt]
          simp only [hlt', ↓reduceDIte, List.getElem_ofFn]
        · have heq : idx = m := by simp only [List.length_ofFn] at h1; omega
          subst heq
          simp [List.length_ofFn]
      rw [hlist, List.prod_append, List.prod_singleton, mul_add, mul_one, sfCoeff_add]
      set P := (List.ofFn fun i : Fin m => (1 : SFAlg q) + sfGen ⟨i.1, by omega⟩).prod
      have hPm : ∀ u : SFWord q,
          sfCoeff P u = if u.1.Pairwise (· < ·) ∧ ∀ a ∈ u.1, a.1 < m then 1 else 0 := ih (by omega)
      have hmul_val : sfCoeff (P * sfGen ⟨m, hm⟩) w =
          if hlast : w.1.length ≠ 0 ∧ w.1.drop (w.1.length - 1) = [⟨m, hm⟩] then
            sfCoeff P ⟨w.1.take (w.1.length - 1),
              (List.nodup_append.mp (by rw [List.take_append_drop]; exact w.2)).1⟩
          else 0 := by
        rw [sfCoeff_mul]
        split_ifs with hlast
        · rw [Finset.sum_eq_single (w.1.length - 1)]
          · simp [sfCoeff_gen, hlast.2]
          · intro a ha hne
            rw [sfCoeff_gen]
            have hneq : w.1.drop a ≠ [⟨m, hm⟩] := fun h => by
              have hl := congrArg List.length h
              rw [List.length_drop, List.length_singleton] at hl
              rw [Finset.mem_range] at ha; omega
            simp [hneq]
          · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
        · refine Finset.sum_eq_zero fun a ha => ?_
          rw [sfCoeff_gen]
          have hneq : w.1.drop a ≠ [⟨m, hm⟩] := fun h => by
            have hl := congrArg List.length h
            rw [List.length_drop, List.length_singleton] at hl
            rw [Finset.mem_range] at ha
            have ha_eq : a = w.1.length - 1 := by omega
            exact hlast ⟨by omega, ha_eq ▸ h⟩
          simp [hneq]
      rw [hPm w, hmul_val]
      by_cases hall : ∀ a ∈ w.1, a.1 < m
      · have hnot : ¬ (w.1.length ≠ 0 ∧ w.1.drop (w.1.length - 1) = [⟨m, hm⟩]) := by
          rintro ⟨_, hdrop⟩
          have hmem : (⟨m, hm⟩ : Fin q) ∈ w.1 := by
            have : (⟨m, hm⟩ : Fin q) ∈ w.1.take (w.1.length - 1) ++ w.1.drop (w.1.length - 1) := by
              rw [hdrop]; simp
            rwa [List.take_append_drop] at this
          have := hall ⟨m, hm⟩ hmem; simp at this
        have hall' : ∀ a ∈ w.1, a.1 < m + 1 := fun a ha => by have := hall a ha; omega
        rw [dite_eq_right_iff.mpr (fun h => absurd h hnot), add_zero]
        by_cases hpw : w.1.Pairwise (· < ·)
        · have hL : w.1.Pairwise (· < ·) ∧ ∀ a ∈ w.1, a.1 < m := ⟨hpw, hall⟩
          have hR : w.1.Pairwise (· < ·) ∧ ∀ a ∈ w.1, a.1 < m + 1 := ⟨hpw, hall'⟩
          rw [ite_eq_left_iff.mpr (fun h => absurd hL h),
            ite_eq_left_iff.mpr (fun h => absurd hR h)]
        · simp only [hpw, false_and, ↓reduceIte]
      · simp only [hall, and_false, ↓reduceIte, zero_add]
        by_cases hlast : w.1.length ≠ 0 ∧ w.1.drop (w.1.length - 1) = [⟨m, hm⟩]
        · rw [dite_eq_left_iff.mpr (fun h => absurd hlast h), hPm]
          have hcat : w.1 = w.1.take (w.1.length - 1) ++ [⟨m, hm⟩] := by
            rw [← hlast.2, List.take_append_drop]
          have hiff : ((w.1.take (w.1.length - 1)).Pairwise (· < ·) ∧
              ∀ a ∈ w.1.take (w.1.length - 1), a.1 < m) ↔
              (w.1.Pairwise (· < ·) ∧ ∀ a ∈ w.1, a.1 < m + 1) := by
            conv_rhs => rw [hcat, List.pairwise_append]
            constructor
            · rintro ⟨hpw, hlt⟩
              refine ⟨⟨hpw, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩, fun a ha => ?_⟩
              · rw [List.mem_singleton.mp hb]; exact Fin.lt_def.mpr (hlt a ha)
              · rcases List.mem_append.mp ha with ha' | ha'
                · have := hlt a ha'; omega
                · rw [List.mem_singleton.mp ha']; simp
            · rintro ⟨⟨hpw, _, hrel⟩, _⟩
              exact ⟨hpw, fun a ha => hrel a ha ⟨m, hm⟩ (List.mem_singleton_self _)⟩
          by_cases hc : (w.1.take (w.1.length - 1)).Pairwise (· < ·) ∧
              ∀ a ∈ w.1.take (w.1.length - 1), a.1 < m
          · rw [ite_eq_left_iff.mpr (fun h => absurd hc h),
              ite_eq_left_iff.mpr (fun h => absurd (hiff.mp hc) h)]
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hc),
              ite_eq_right_iff.mpr (fun h => absurd (hiff.mpr h) hc)]
        · simp only [hlast, ↓reduceDIte]
          have hfalse : ¬ (w.1.Pairwise (· < ·) ∧ ∀ a ∈ w.1, a.1 < m + 1) := by
            rintro ⟨hpw, hlt⟩
            push Not at hall
            rcases hall with ⟨a, ha, hage⟩
            have ham : a = ⟨m, hm⟩ := Fin.ext (by have := hlt a ha; dsimp only; omega)
            subst ham
            rcases List.append_of_mem ha with ⟨u, v, huv⟩
            cases v with
            | nil =>
              have hlen : w.1.length = u.length + 1 := by rw [huv]; simp
              have hdrop : w.1.drop (w.1.length - 1) = [⟨m, hm⟩] := by
                rw [hlen, huv]; simp
              exact hlast ⟨by omega, hdrop⟩
            | cons b v' =>
              rw [huv, List.pairwise_append] at hpw
              have hltb : (⟨m, hm⟩ : Fin q) < b :=
                (List.pairwise_cons.mp hpw.2.1).1 b List.mem_cons_self
              have hblt := hlt b (by rw [huv]; simp)
              have : m < b.1 := hltb; omega
          simp only [hfalse, ↓reduceIte]
  simpa [sfProdExp] using hgen q le_rfl w

private lemma pairwise_lt_iff_no_descents {q : ℕ} (w : SFWord q) :
    w.1.Pairwise (· < ·) ↔
      ∀ k : Fin (w.1.length - 1),
        ¬ (w.1[k.1 + 1]'(by omega) : ℕ) < (w.1[k.1]'(by omega) : ℕ) := by
  rw [List.pairwise_iff_getElem]
  constructor
  · intro h k hlt
    have := h k.1 (k.1 + 1) (by omega) (by omega) (Nat.lt_succ_self k.1)
    have h' : (w.1[k.1]'(by omega) : ℕ) < (w.1[k.1 + 1]'(by omega) : ℕ) := this
    omega
  · intro h i j hi hj hij
    have hstep : ∀ d : ℕ, (hd : i + d < w.1.length) →
        (w.1[i]'hi : ℕ) ≤ (w.1[i + d]'hd : ℕ) := by
      intro d
      induction d with
      | zero => intro _; exact le_rfl
      | succ d ihd =>
        intro hd
        have hnot := h ⟨i + d, by omega⟩
        dsimp only at hnot
        have hidx : i + d + 1 = i + (d + 1) := by omega
        simp only [hidx] at hnot
        have hprev := ihd (by omega)
        omega
    have hle := hstep (j - i) (by omega)
    have hsub : i + (j - i) = j := by omega
    have hne_val : (w.1[i]'hi : ℕ) ≠ (w.1[j]'hj : ℕ) := fun heq => by
      have := (List.Nodup.getElem_inj_iff w.2).mp (Fin.ext heq)
      omega
    have hle' : (w.1[i]'hi : ℕ) ≤ (w.1[j]'hj : ℕ) := by simpa [hsub] using hle
    exact Fin.lt_def.mpr (by omega)

/-- `sfCoeff ((sfProdExp q - 1)^r) w` counts `(r - 1)`-element cut-sets `S ⊆ Fin (w.length - 1)`
containing every descent of `w`. -/
private lemma sfProdExp_sub_one_pow_apply (q : ℕ) :
    ∀ (r : ℕ), 1 ≤ r → ∀ (w : SFWord q), 1 ≤ w.1.length →
      sfCoeff ((sfProdExp q - 1) ^ r) w =
        ((Finset.univ.filter fun S : Finset (Fin (w.1.length - 1)) =>
          S.card = r - 1 ∧
            ∀ k : Fin (w.1.length - 1),
              (w.1[k.1 + 1]'(by omega) : ℕ) < (w.1[k.1]'(by omega) : ℕ) → k ∈ S).card : ℚ) := by
  have hE0 : sfCoeff (sfProdExp q - 1) ⟨[], List.nodup_nil⟩ = 0 := by
    rw [sfCoeff_sub, sfProdExp_apply, sfCoeff_one]; simp
  intro r
  induction r with
  | zero => intro hr; omega
  | succ r ih =>
    intro _ w hw1
    cases r with
    | zero =>
      rw [pow_one, sfCoeff_sub, sfProdExp_apply, sfCoeff_one]
      have hne : w.1 ≠ [] := List.ne_nil_of_length_pos (by omega)
      simp only [hne, ↓reduceIte, sub_zero]
      by_cases hpw : w.1.Pairwise (· < ·)
      · simp only [hpw, ↓reduceIte]
        have hset : (Finset.univ.filter fun S : Finset (Fin (w.1.length - 1)) =>
            S.card = 0 ∧ ∀ k : Fin (w.1.length - 1),
              (w.1[k.1 + 1]'(by omega) : ℕ) < (w.1[k.1]'(by omega) : ℕ) → k ∈ S) = {∅} := by
          ext S
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_eq_zero,
            Finset.mem_singleton]
          exact ⟨fun h => h.1, fun h => ⟨h, fun k hk =>
            absurd hk ((pairwise_lt_iff_no_descents w).mp hpw k)⟩⟩
        rw [hset]; simp
      · simp only [hpw, ↓reduceIte]
        have hset : (Finset.univ.filter fun S : Finset (Fin (w.1.length - 1)) =>
            S.card = 0 ∧ ∀ k : Fin (w.1.length - 1),
              (w.1[k.1 + 1]'(by omega) : ℕ) < (w.1[k.1]'(by omega) : ℕ) → k ∈ S) = ∅ := by
          ext S
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_eq_zero,
            Finset.notMem_empty, iff_false, not_and]
          intro hS hall; subst hS
          exact hpw ((pairwise_lt_iff_no_descents w).mpr fun k hk =>
            absurd (hall k hk) (Finset.notMem_empty _))
        rw [hset]; simp
    | succ r =>
      have hr1 : 1 ≤ r + 1 := Nat.succ_pos r
      rw [pow_succ', sfCoeff_mul]
      -- Only `1 ≤ a ≤ w.1.length - 1` contribute; `a = 0` and `a = w.1.length` vanish
      have hLHS : (∑ a ∈ Finset.range (w.1.length + 1),
          sfCoeff (sfProdExp q - 1) ⟨w.1.take a,
            (List.nodup_append.mp (by rw [List.take_append_drop]; exact w.2)).1⟩ *
          sfCoeff ((sfProdExp q - 1) ^ (r + 1)) ⟨w.1.drop a,
            (List.nodup_append.mp (by rw [List.take_append_drop]; exact w.2)).2.1⟩) =
          ∑ a ∈ (Finset.Icc 1 (w.1.length - 1)).filter (fun a => (w.1.take a).Pairwise (· < ·)),
            sfCoeff ((sfProdExp q - 1) ^ (r + 1)) ⟨w.1.drop a,
              (List.nodup_append.mp (by rw [List.take_append_drop]; exact w.2)).2.1⟩ := by
        rw [Finset.sum_filter]
        have hsub : Finset.Icc 1 (w.1.length - 1) ⊆ Finset.range (w.1.length + 1) := fun a ha => by
          rw [Finset.mem_Icc] at ha; rw [Finset.mem_range]; omega
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun a ha => ?_
          rw [Finset.mem_Icc] at ha
          rw [sfCoeff_sub, sfProdExp_apply, sfCoeff_one]
          have hne : w.1.take a ≠ [] := by
            intro h; have := congrArg List.length h
            rw [List.length_take, List.length_nil] at this; omega
          simp only [hne, ↓reduceIte, sub_zero]
          split_ifs <;> simp
        · intro a ha hnot
          rw [Finset.mem_range] at ha; rw [Finset.mem_Icc] at hnot
          by_cases ha0 : a = 0
          · subst ha0
            have h0 : (⟨w.1.take 0, _⟩ : SFWord q) = ⟨[], List.nodup_nil⟩ := Subtype.ext rfl
            rw [h0, hE0, zero_mul]
          · have hal : a = w.1.length := by omega
            have hdrop : (w.1.drop a).length < r + 1 := by rw [List.length_drop]; omega
            rw [sfAlg_pow_coeff_eq_zero_of_lt hE0 (r + 1) _ hdrop, mul_zero]
      rw [hLHS]
      -- Apply IH to each `w.1.drop a`, then partition RHS cut-sets by `a = (S.min' hne).1 + 1`
      let Sset : Finset (Finset (Fin (w.1.length - 1))) :=
        Finset.univ.filter fun S => S.card = r + 1 ∧
          ∀ k : Fin (w.1.length - 1),
            (w.1[k.1 + 1]'(by omega) : ℕ) < (w.1[k.1]'(by omega) : ℕ) → k ∈ S
      have hterm : ∀ a ∈ (Finset.Icc 1 (w.1.length - 1)).filter
            (fun a => (w.1.take a).Pairwise (· < ·)),
          sfCoeff ((sfProdExp q - 1) ^ (r + 1)) ⟨w.1.drop a,
            (List.nodup_append.mp (by rw [List.take_append_drop]; exact w.2)).2.1⟩ =
          ((Sset.filter fun S => ∃ hne : S.Nonempty, (S.min' hne).1 + 1 = a).card : ℚ) := by
        intro a ha
        rcases Finset.mem_filter.mp ha with ⟨haIcc, hpw_take⟩
        rcases Finset.mem_Icc.mp haIcc with ⟨ha1, ham⟩
        let wd : SFWord q := ⟨w.1.drop a,
          (List.nodup_append.mp (by rw [List.take_append_drop]; exact w.2)).2.1⟩
        have hwd_len : wd.1.length = w.1.length - a := List.length_drop
        rw [ih hr1 wd (by omega)]
        congr 1
        let shift : Fin (wd.1.length - 1) ↪ Fin (w.1.length - 1) :=
          ⟨fun j => ⟨j.1 + a, by omega⟩, fun x y h => Fin.ext (by
            have := congrArg Fin.val h; simp at this; omega)⟩
        let aCut : Fin (w.1.length - 1) := ⟨a - 1, by omega⟩
        have hshift : ∀ j : Fin (wd.1.length - 1), (shift j).1 = j.1 + a := fun _ => rfl
        have haCut : aCut.1 = a - 1 := rfl
        refine Finset.card_bij (fun S' _ => insert aCut (S'.map shift)) ?_ ?_ ?_
        · intro S' hS'
          rcases (Finset.mem_filter.mp hS').2 with ⟨hcard', hdesc'⟩
          have ha_not : aCut ∉ S'.map shift := by
            simp only [Finset.mem_map, not_exists, not_and]
            intro j _ hj; have := congrArg Fin.val hj; rw [hshift, haCut] at this; omega
          have hne : (insert aCut (S'.map shift)).Nonempty := Finset.insert_nonempty _ _
          have hmin : (insert aCut (S'.map shift)).min' hne = aCut := by
            refine le_antisymm (Finset.min'_le _ _ (Finset.mem_insert_self _ _)) ?_
            refine Finset.le_min' _ _ _ fun x hx => ?_
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact le_rfl
            · rcases Finset.mem_map.mp hx' with ⟨j, _, rfl⟩
              exact Fin.le_def.mpr (by rw [hshift, haCut]; omega)
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
            ⟨hne, by rw [hmin, haCut]; omega⟩⟩
          · rw [Finset.card_insert_of_notMem ha_not, Finset.card_map]; omega
          · intro k hk
            by_cases hlt : k.1 < a - 1
            · exfalso
              have hno := (pairwise_lt_iff_no_descents
                ⟨w.1.take a,
                  (List.nodup_append.mp (by rw [List.take_append_drop]; exact w.2)).1⟩).mp
                hpw_take ⟨k.1, by rw [List.length_take]; omega⟩
              simp only [List.getElem_take] at hno
              exact hno hk
            · by_cases heq : k.1 = a - 1
              · have hk_eq : k = aCut := Fin.ext heq
                rw [hk_eq]; exact Finset.mem_insert_self _ _
              · refine Finset.mem_insert_of_mem (Finset.mem_map.mpr ?_)
                let j : Fin (wd.1.length - 1) := ⟨k.1 - a, by omega⟩
                refine ⟨j, hdesc' j ?_, Fin.ext (by rw [hshift]; dsimp only [j]; omega)⟩
                have h1 : (wd.1[j.1 + 1]'(by omega) : ℕ) = (w.1[k.1 + 1]'(by omega) : ℕ) := by
                  simp only [wd, List.getElem_drop, j]
                  congr 1; congr 1; omega
                have h2 : (wd.1[j.1]'(by omega) : ℕ) = (w.1[k.1]'(by omega) : ℕ) := by
                  simp only [wd, List.getElem_drop, j]
                  congr 1; congr 1; omega
                omega
        · intro S₁ _ S₂ _ hEq
          have ha_not : ∀ S' : Finset (Fin (wd.1.length - 1)), aCut ∉ S'.map shift := fun S' => by
            simp only [Finset.mem_map, not_exists, not_and]
            intro j _ hj; have := congrArg Fin.val hj; rw [hshift, haCut] at this; omega
          have hmap : S₁.map shift = S₂.map shift := by
            have := congrArg (fun T => T.erase aCut) hEq
            rwa [Finset.erase_insert (ha_not S₁), Finset.erase_insert (ha_not S₂)] at this
          exact Finset.map_injective shift hmap
        · intro S hS
          rcases Finset.mem_filter.mp hS with ⟨hS_in, hne, hmin_eq⟩
          rcases (Finset.mem_filter.mp hS_in).2 with ⟨hcard, hdesc⟩
          have hmin : S.min' hne = aCut := Fin.ext (by rw [haCut]; omega)
          have ha_in : aCut ∈ S := hmin ▸ Finset.min'_mem S hne
          let S' : Finset (Fin (wd.1.length - 1)) :=
            Finset.univ.filter fun j => shift j ∈ S
          have hS_eq : insert aCut (S'.map shift) = S := by
            ext x
            simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
              true_and, S']
            constructor
            · rintro (rfl | ⟨j, hj, rfl⟩)
              · exact ha_in
              · exact hj
            · intro hx
              have hle : aCut ≤ x := hmin ▸ Finset.min'_le S x hx
              by_cases hxa : x = aCut
              · exact Or.inl hxa
              · right
                have hgt : a - 1 < x.1 := by
                  have hle' : a - 1 ≤ x.1 := hle
                  have hne' : x.1 ≠ a - 1 := fun h => hxa (Fin.ext h)
                  omega
                refine ⟨⟨x.1 - a, by omega⟩, ?_, Fin.ext (by rw [hshift]; simp; omega)⟩
                convert hx using 1; exact Fin.ext (by rw [hshift]; simp; omega)
          refine ⟨S', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, hS_eq⟩
          · have ha_not : aCut ∉ S'.map shift := by
              simp only [Finset.mem_map, not_exists, not_and]
              intro j _ hj; have := congrArg Fin.val hj; rw [hshift, haCut] at this; omega
            have hc := congrArg Finset.card hS_eq
            rw [Finset.card_insert_of_notMem ha_not, Finset.card_map, hcard] at hc
            omega
          · intro j hj
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdesc (shift j) ?_⟩
            have h1 : (w.1[(shift j).1 + 1]'(by omega) : ℕ) = (wd.1[j.1 + 1]'(by omega) : ℕ) := by
              simp only [wd, List.getElem_drop]
              congr 1; congr 1; rw [hshift]; omega
            have h2 : (w.1[(shift j).1]'(by omega) : ℕ) = (wd.1[j.1]'(by omega) : ℕ) := by
              simp only [wd, List.getElem_drop]
              congr 1; congr 1; rw [hshift]; omega
            omega
      rw [Finset.sum_congr rfl hterm, ← Nat.cast_sum]
      congr 1
      rw [← Finset.card_biUnion]
      · congr 1
        ext S
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨a, _, hS, _, _⟩; exact Finset.mem_filter.mp hS
        · intro hS
          rcases hS with ⟨_, hcard, hdesc⟩
          have hS_in : S ∈ Sset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard, hdesc⟩
          have hne : S.Nonempty := Finset.card_pos.mp (by omega)
          let m := S.min' hne
          refine ⟨m.1 + 1, ⟨⟨by omega, by omega⟩, ?_⟩, hS_in, hne, rfl⟩
          refine (pairwise_lt_iff_no_descents
            ⟨w.1.take (m.1 + 1),
              (List.nodup_append.mp (by rw [List.take_append_drop]; exact w.2)).1⟩).mpr ?_
          intro k hlt
          simp only [List.getElem_take] at hlt
          have hkl : k.1 < m.1 := by
            have h2 := k.2; simp only [List.length_take] at h2; omega
          have hkin : (⟨k.1, by omega⟩ : Fin (w.1.length - 1)) ∈ S := hdesc ⟨k.1, by omega⟩ hlt
          have hle : m ≤ ⟨k.1, by omega⟩ := Finset.min'_le S _ hkin
          have : m.1 ≤ k.1 := hle; omega
      · intro a₁ _ a₂ _ hne
        refine Finset.disjoint_left.mpr fun S h1 h2 => ?_
        rcases (Finset.mem_filter.mp h1).2 with ⟨hne1, heq1⟩
        rcases (Finset.mem_filter.mp h2).2 with ⟨hne2, heq2⟩
        exact hne (by omega)

private lemma sfCoprod_sfProdExp (q : ℕ) :
    sfCoprod (sfProdExp q) = sfInl (sfProdExp q) * sfInr (sfProdExp q) := by
  have hgen : ∀ L : List (Fin q),
      sfCoprod (L.map fun i => (1 : SFAlg q) + sfGen i).prod =
        sfInl (L.map fun i => (1 : SFAlg q) + sfGen i).prod *
          sfInr (L.map fun i => (1 : SFAlg q) + sfGen i).prod := by
    intro L
    induction L with
    | nil => simp
    | cons i L ih =>
      simp only [List.map_cons, List.prod_cons, map_mul, sfCoprod_one_add_sfGen i, ih]
      set P := (L.map fun j => (1 : SFAlg q) + sfGen j).prod
      have hcomm : (1 + sfInr (sfGen i)) * sfInl P = sfInl P * (1 + sfInr (sfGen i)) := by
        have h1 : (1 : SFAlg2 q) + sfInr (sfGen i) = sfInr (1 + sfGen i) := by
          rw [map_add, map_one]
        rw [h1]
        exact (commute_sfInl_sfInr P (1 + sfGen i)).symm
      have hL : (1 : SFAlg2 q) + sfInl (sfGen i) = sfInl (1 + sfGen i) := by rw [map_add, map_one]
      have hR : (1 : SFAlg2 q) + sfInr (sfGen i) = sfInr (1 + sfGen i) := by rw [map_add, map_one]
      calc ((1 + sfInl (sfGen i)) * (1 + sfInr (sfGen i))) * (sfInl P * sfInr P)
          = (1 + sfInl (sfGen i)) * ((1 + sfInr (sfGen i)) * sfInl P) * sfInr P := by
            simp only [mul_assoc]
        _ = (1 + sfInl (sfGen i)) * (sfInl P * (1 + sfInr (sfGen i))) * sfInr P := by rw [hcomm]
        _ = ((1 + sfInl (sfGen i)) * sfInl P) * ((1 + sfInr (sfGen i)) * sfInr P) := by
            simp only [mul_assoc]
        _ = sfInl (1 + sfGen i) * sfInl P * (sfInr (1 + sfGen i) * sfInr P) := by rw [hL, hR]
  have hof : (List.ofFn fun i : Fin q => (1 : SFAlg q) + sfGen i) =
      (List.finRange q).map fun i => (1 : SFAlg q) + sfGen i := by
    rw [List.ofFn_eq_map]
  simpa [sfProdExp, hof] using hgen (List.finRange q)

private lemma sfProdExp_log_primitive (q : ℕ) :
    sfCoprod (IsNilpotent.log (sfProdExp q)) =
      sfInl (IsNilpotent.log (sfProdExp q)) + sfInr (IsNilpotent.log (sfProdExp q)) := by
  have hE0 : sfCoeff (sfProdExp q - 1) ⟨[], List.nodup_nil⟩ = 0 := by
    rw [sfCoeff_sub, sfProdExp_apply, sfCoeff_one]; simp
  have hEnil : IsNilpotent (sfProdExp q - 1) := ⟨q + 1, sfAlg_pow_eq_zero hE0⟩
  have hLnil : IsNilpotent (sfInl (sfProdExp q) - 1) := by
    have : sfInl (sfProdExp q) - 1 = sfInl (sfProdExp q - 1) := by rw [map_sub, map_one]
    rw [this]; exact hEnil.map sfInl
  have hRnil : IsNilpotent (sfInr (sfProdExp q) - 1) := by
    have : sfInr (sfProdExp q) - 1 = sfInr (sfProdExp q - 1) := by rw [map_sub, map_one]
    rw [this]; exact hEnil.map sfInr
  rw [IsNilpotent.map_log hEnil sfCoprod, sfCoprod_sfProdExp,
    IsNilpotent.log_mul_of_commute (commute_sfInl_sfInr _ _) hLnil hRnil,
    ← IsNilpotent.map_log hEnil sfInl, ← IsNilpotent.map_log hEnil sfInr]

private lemma sfCoeff_log_sfProdExp_perm {q : ℕ} (hq : 1 ≤ q) (σ : Equiv.Perm (Fin q)) :
    (sfCoeff (IsNilpotent.log (sfProdExp q)) (permWord σ) : ℝ) =
      ((-1 : ℝ) ^ permDescents σ) /
        ((q : ℝ) * (((q - 1).choose (permDescents σ) : ℕ) : ℝ)) := by
  have hE0 : sfCoeff (sfProdExp q - 1) ⟨[], List.nodup_nil⟩ = 0 := by
    rw [sfCoeff_sub, sfProdExp_apply, sfCoeff_one]; simp
  rw [IsNilpotent.log_eq_sum (sfAlg_pow_eq_zero hE0), sfCoeff_sum]
  simp_rw [sfCoeff_smul]
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, div_zero, zero_mul, add_zero]
  have hlen : (permWord σ).1.length = q := by rw [permWord_val, List.length_ofFn]
  have hsum : (∑ r ∈ Finset.range q,
        ((-1 : ℚ) ^ (r + 1 + 1) / ((r + 1 : ℕ) : ℚ)) *
          sfCoeff ((sfProdExp q - 1) ^ (r + 1)) (permWord σ)) =
      ∑ r ∈ Finset.Icc 1 q,
        ((-1 : ℚ) ^ (r - 1) / (r : ℚ)) *
          (((Finset.univ : Finset (Fin (q - 1))).powersetCard (r - 1)).filter
            (fun S => descentSet σ ⊆ S)).card := by
    refine Finset.sum_bij (fun r _ => r + 1) ?_ ?_ ?_ ?_
    · intro r hr; rw [Finset.mem_range] at hr; rw [Finset.mem_Icc]; omega
    · intro r₁ _ r₂ _ h; omega
    · intro r hr; rw [Finset.mem_Icc] at hr
      exact ⟨r - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro r _
      have hpow : (-1 : ℚ) ^ (r + 1 + 1) = (-1 : ℚ) ^ r := by rw [pow_succ, pow_succ]; ring
      rw [hpow, show r + 1 - 1 = r by omega]
      congr 1
      rw [sfProdExp_sub_one_pow_apply q (r + 1) (Nat.succ_pos r) (permWord σ) (by omega)]
      congr 1
      have hcard_eq : (Finset.univ.filter fun S : Finset (Fin ((permWord σ).1.length - 1)) =>
          S.card = r + 1 - 1 ∧
            ∀ k : Fin ((permWord σ).1.length - 1),
              ((permWord σ).1[k.1 + 1]'(by omega) : ℕ) <
                ((permWord σ).1[k.1]'(by omega) : ℕ) → k ∈ S).card =
          (((Finset.univ : Finset (Fin (q - 1))).powersetCard r).filter
            (fun S => descentSet σ ⊆ S)).card := by
        let e : Fin ((permWord σ).1.length - 1) ≃ Fin (q - 1) :=
          finCongr (by rw [hlen])
        refine Finset.card_bij (fun S _ => S.map e.toEmbedding) ?_ ?_ ?_
        · intro S hS
          rcases (Finset.mem_filter.mp hS).2 with ⟨hc, hd⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
          · rw [Finset.card_map]; omega
          · intro k hk
            rw [mem_descentSet] at hk
            refine Finset.mem_map.mpr ⟨e.symm k, hd (e.symm k) ?_, by simp⟩
            simpa [permWord_val, e] using hk
        · intro S₁ _ S₂ _ h; exact Finset.map_injective e.toEmbedding h
        · intro S hS
          rcases Finset.mem_filter.mp hS with ⟨hpc, hsub⟩
          have hc := (Finset.mem_powersetCard.mp hpc).2
          refine ⟨S.map e.symm.toEmbedding, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
          · rw [Finset.card_map]; omega
          · intro k hk
            refine Finset.mem_map.mpr ⟨e k, hsub ?_, by simp⟩
            rw [mem_descentSet]
            simpa [permWord_val, e] using hk
          · ext x; simp
      exact hcard_eq
  rw [hsum]
  push_cast
  have hbi : (∑ r ∈ Finset.Icc 1 q,
        ((-1 : ℝ) ^ (r - 1) / (r : ℝ)) *
          ((((Finset.univ : Finset (Fin (q - 1))).powersetCard (r - 1)).filter
            (fun S => descentSet σ ⊆ S)).card : ℝ)) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (q - 1)) => descentSet σ ⊆ S),
        ((-1 : ℝ) ^ S.card) / ((S.card + 1 : ℕ) : ℝ) := by
    have hstep : ∀ r ∈ Finset.Icc 1 q,
        ((-1 : ℝ) ^ (r - 1) / (r : ℝ)) *
          ((((Finset.univ : Finset (Fin (q - 1))).powersetCard (r - 1)).filter
            (fun S => descentSet σ ⊆ S)).card : ℝ) =
        ∑ S ∈ ((Finset.univ : Finset (Fin (q - 1))).powersetCard (r - 1)).filter
            (fun S => descentSet σ ⊆ S),
          ((-1 : ℝ) ^ S.card) / ((S.card + 1 : ℕ) : ℝ) := by
      intro r hr
      rcases Finset.mem_Icc.mp hr with ⟨hr1, _⟩
      rw [← nsmul_eq_mul', ← Finset.sum_const]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hc : S.card = r - 1 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
      rw [hc, Nat.sub_add_cancel hr1]
    rw [Finset.sum_congr rfl hstep, ← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext S
      simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.subset_univ, true_and, Finset.mem_univ]
      constructor
      · rintro ⟨_, _, _, hsub⟩; exact hsub
      · intro hsub
        have hle : S.card ≤ q - 1 := by
          have := Finset.card_le_univ S; rwa [Fintype.card_fin] at this
        exact ⟨S.card + 1, ⟨by omega, by omega⟩, by omega, hsub⟩
    · intro r₁ hr₁ r₂ hr₂ hne
      refine Finset.disjoint_left.mpr fun S h1 h2 => ?_
      have hc1 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h1).1).2
      have hc2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h2).1).2
      have h1_ge : 1 ≤ r₁ := (Finset.mem_Icc.mp hr₁).1
      have h2_ge : 1 ≤ r₂ := (Finset.mem_Icc.mp hr₂).1
      exact hne (by omega)
  rw [hbi, sum_superset_alt_inv (descentSet σ), card_descentSet]
  congr 2
  exact_mod_cast Nat.sub_add_cancel hq

/-- Universal Dynkin–Specht–Wever permutation identity in `QubitOp n`:
converts the ordered-product permutation sum to the right-iterated commutator permutation sum. -/
private lemma dynkin_specht_wever_perm {n q : ℕ} (hq : 1 ≤ q) (x : Fin q → QubitOp n) :
    ∑ σ : Equiv.Perm (Fin q),
      (((-1 : ℝ) ^ permDescents σ) /
        ((q : ℝ) * (((q - 1).choose (permDescents σ) : ℕ) : ℝ))) •
        (List.ofFn fun k => x (σ k)).prod =
    (1 / ((q : ℝ) ^ 2)) • ∑ σ : Equiv.Perm (Fin q),
      (((-1 : ℝ) ^ permDescents σ) / (((q - 1).choose (permDescents σ) : ℕ) : ℝ)) •
        rightIterComm q (fun k => x (σ k)) := by
  have hdsw := sf_dsw_primitive_full hq (IsNilpotent.log (sfProdExp q))
    (sfProdExp_log_primitive q) x
  have hcast : ∀ (c : ℚ) (M : QubitOp n), c • M = (c : ℝ) • M :=
    fun c M => (Rat.cast_smul_eq_qsmul ℝ c M).symm
  simp_rw [hcast, sfCoeff_log_sfProdExp_perm hq] at hdsw
  have hq_ne : (q : ℝ) ≠ 0 := by positivity
  have hdiv := congrArg (fun M : QubitOp n => ((q : ℝ)⁻¹) • M) hdsw
  simp only [Rat.cast_natCast, inv_smul_smul₀ hq_ne] at hdiv
  rw [hdiv, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [smul_smul, smul_smul]
  congr 1
  field_simp [hq_ne]

end SquarefreeLog

section MainTheorems

/-- Lemma 1 of Appendix A (main.tex:L506–512): for every continuous `A : ℝ → QubitOp n`, every
order `j : ℕ`, and every `t : ℝ`, the recursive Magnus term `magnusTerm A j t` agrees identically
with the explicit Strichartz / Arnal–Casas–Chiralt nested-commutator permutation integral
`magnusPermTerm A j t`. -/
theorem magnusTerm_eq_magnusPermTerm {n : ℕ} {A : ℝ → QubitOp n} (hA : Continuous A)
    (j : ℕ) (t : ℝ) :
    magnusTerm A j t = magnusPermTerm A j t := by
  by_cases hj : j = 0
  · subst hj; rw [magnusTerm_zero_idx, magnusPermTerm_zero]
  have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj
  rw [magnusTerm_eq_sum_permProd hA hj1 t, magnusPermTerm_pos A hj t]
  have hcont_prod : ∀ σ : Equiv.Perm (Fin j),
      Continuous (fun τs : Fin j → ℝ =>
        (((-1 : ℝ) ^ permDescents σ) /
          ((j : ℝ) * (((j - 1).choose (permDescents σ) : ℕ) : ℝ))) •
          permProd A σ τs) := fun σ =>
    (continuous_const (y := ((-1 : ℝ) ^ permDescents σ) /
      ((j : ℝ) * (((j - 1).choose (permDescents σ) : ℕ) : ℝ)))).smul
      (continuous_permProd hA σ)
  have hcont_comm : ∀ σ : Equiv.Perm (Fin j),
      Continuous (fun τs : Fin j → ℝ => rightIterComm j (fun k => A (τs (σ k)))) := by
    intro σ
    have hgen : ∀ (m : ℕ) (f : Fin m → Fin j),
        Continuous (fun τs : Fin j → ℝ => rightIterComm m (fun k => A (τs (f k)))) := by
      intro m
      induction m with
      | zero => intro _; simpa [rightIterComm_zero] using continuous_const
      | succ m ih =>
        intro f
        cases m with
        | zero =>
          have hfun : (fun τs : Fin j → ℝ => rightIterComm 1 (fun k => A (τs (f k)))) =
              fun τs => A (τs (f 0)) := funext fun _ => rightIterComm_one _
          rw [hfun]
          exact hA.comp (continuous_apply (f 0))
        | succ m =>
          have hfun : (fun τs : Fin j → ℝ =>
              rightIterComm (m + 2) (fun k => A (τs (f k)))) =
              fun τs => A (τs (f 0)) * rightIterComm (m + 1) (fun k => A (τs (f k.succ))) -
                rightIterComm (m + 1) (fun k => A (τs (f k.succ))) * A (τs (f 0)) :=
            funext fun τs => by rw [rightIterComm_succ_succ, Ring.lie_def]
          rw [hfun]
          have h0 : Continuous (fun τs : Fin j → ℝ => A (τs (f 0))) :=
            hA.comp (continuous_apply (f 0))
          have hr := ih (fun k => f k.succ)
          exact (h0.mul hr).sub (hr.mul h0)
    exact hgen j σ
  have hLHS : (∑ σ : Equiv.Perm (Fin j),
        (((-1 : ℝ) ^ permDescents σ) /
          ((j : ℝ) * (((j - 1).choose (permDescents σ) : ℕ) : ℝ))) •
          simplexInt j (permProd A σ) t) =
      simplexInt j (fun τs => ∑ σ : Equiv.Perm (Fin j),
        (((-1 : ℝ) ^ permDescents σ) /
          ((j : ℝ) * (((j - 1).choose (permDescents σ) : ℕ) : ℝ))) •
          permProd A σ τs) t := by
    rw [simplexInt_sum Finset.univ (fun σ _ => hcont_prod σ) t]
    exact Finset.sum_congr rfl fun σ _ => (simplexInt_real_smul j _ _ t).symm
  have hcont_comm_smul : ∀ σ : Equiv.Perm (Fin j),
      Continuous (fun τs : Fin j → ℝ =>
        (((-1 : ℝ) ^ permDescents σ) / (((j - 1).choose (permDescents σ) : ℕ) : ℝ)) •
          rightIterComm j (fun k => A (τs (σ k)))) := fun σ =>
    (continuous_const (y := ((-1 : ℝ) ^ permDescents σ) /
      (((j - 1).choose (permDescents σ) : ℕ) : ℝ))).smul (hcont_comm σ)
  have hRHS : ((1 : ℝ) / ((j : ℝ) ^ 2)) •
        ∑ σ : Equiv.Perm (Fin j),
          (((-1 : ℝ) ^ permDescents σ) / (((j - 1).choose (permDescents σ) : ℕ) : ℝ)) •
            simplexInt j (fun τs => rightIterComm j (fun k => A (τs (σ k)))) t =
      simplexInt j (fun τs => ((1 : ℝ) / ((j : ℝ) ^ 2)) •
        ∑ σ : Equiv.Perm (Fin j),
          (((-1 : ℝ) ^ permDescents σ) / (((j - 1).choose (permDescents σ) : ℕ) : ℝ)) •
            rightIterComm j (fun k => A (τs (σ k)))) t := by
    rw [simplexInt_real_smul, simplexInt_sum Finset.univ (fun σ _ => hcont_comm_smul σ) t]
    congr 1
    exact Finset.sum_congr rfl fun σ _ => (simplexInt_real_smul j _ _ t).symm
  rw [hLHS, hRHS]
  congr 1
  funext τs
  simpa only [permProd_eq] using dynkin_specht_wever_perm hj1 (fun k => A (τs k))

/-- Lemma 1 of Appendix A (main.tex:L503): for continuous `A : ℝ → QubitOp n` with `‖A s‖ ≤ M` on
`[0, t]` and `2 M t < 1`, the time-ordered exponential `dysonSeriesLeft A t` equals
`exp (∑' j, magnusPermTerm A (j + 1) t)`. -/
theorem dysonSeriesLeft_eq_exp_magnusPermSum {n : ℕ} {A : ℝ → QubitOp n} (hA : Continuous A)
    {M t : ℝ} (hM : 0 ≤ M) (ht : 0 ≤ t) (hMt : 2 * M * t < 1)
    (hbound : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖A s‖ ≤ M) :
    TauCeti.dysonSeriesLeft A t = NormedSpace.exp (∑' j : ℕ, magnusPermTerm A (j + 1) t) := by
  rw [dysonSeriesLeft_eq_exp_magnusSum hA hM ht hMt hbound, magnusSum_eq]
  congr 1
  exact tsum_congr fun j => magnusTerm_eq_magnusPermTerm hA (j + 1) t

end MainTheorems

end Papers.arxiv_2404_02966
