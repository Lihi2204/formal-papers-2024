module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vittoria Bonanzinga, Shalom Eliahou, "On
   the Gotzmann threshold of monomials", arXiv:2403.09497, https://arxiv.org/abs/2403.09497,
   DOI: https://doi.org/10.1007/s10801-025-01475-7. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09497.CharacterizationsAndSigma

/-!
# The Minimal Hitting Monomial `z_n(t)`, Path-Cost Truncation, and Partial Conversions

This module formalizes Sections 4.1–4.3 of V. Bonanzinga and S. Eliahou, *"On the Gotzmann
threshold of monomials"* (`arXiv:2403.09497`), on top of `Papers.arxiv_2403_09497.Defs` and
`Papers.arxiv_2403_09497.CharacterizationsAndSigma`.

## Main results

* Section 4.1 (variable substitution `x_{n+2} ↦ x_{n+1}` and `prop mu n-1`): `substLast`,
  `toLex_substLast_mono`, `lexPred_iterate_finsuppSnoc`, `lexCost_finsuppSnoc_single_last`,
  `finsuppInit_lexCost_eq_lexCost_substLast`, `prop_mu_init`.
* Section 4.2 (existence and basic properties of `z_n(t)`): `prop_wTarget`,
  `zExists_of_ge_threshold`, `zExists_iff_threshold_le`, `threshold_mono_snoc`,
  `kFun_eq_zero_at_threshold`, and the running example `u₀ = x_2^2` (`example_x2_sq_target`,
  `example_x2_sq_wTarget`, `example_x2_sq_not_zExists_zero`, `example_x2_sq_zMin`).
* Section 4.2–4.3 (`interval monomials`, `thm main`, partial conversions, and `power`):
  `lemma_interval_monomials`, `eq_zMin_of_pred_step`, `sigma_wTarget_sub_last`, `zMin_succ`,
  `zMin_succ_of_ge_threshold`, `lexCost_add_left_of_eq_prefix`, `lexCost_add_left_partial`,
  `lexCost_single_last_to_single`, `prop_partial`, `lexCost_eq_single_last_le`, `lemma_power_le`,
  `lemma_power`.

Note: the proof of `zMin_succ` (`Theorem \ref{thm main}`) bypasses the flawed
`Proposition \ref{prop key}` (which is refuted and sharply repaired in `Errata.lean`) via the
direct uniqueness criterion `eq_zMin_of_pred_step` and `lexCost_add_single_last`.

## Source correspondence

* `main.tex`:
  * Section 4.1 (`lines 564–580`): `prop_mu_init`.
  * Section 4.2 (`lines 585–625`): `prop_wTarget`,
    `zExists_of_ge_threshold`, `zExists_iff_threshold_le`, `threshold_mono_snoc`,
    `kFun_eq_zero_at_threshold`, `example_x2_sq_target`, `example_x2_sq_wTarget`,
    `example_x2_sq_not_zExists_zero`, `example_x2_sq_zMin`.
  * Section 4.2 (`lines 627–802`): `lemma_interval_monomials`,
    `sigma_wTarget_sub_last` (Claim 2), `zMin_succ` and `zMin_succ_of_ge_threshold`.
  * Section 4.3 (`lines 808–828`): `prop_partial`, `lemma_power_le` and
    `lemma_power`.

## Formalization Notes

None in this module; see `Errata.lean` for `Proposition \ref{prop key}` (`main.tex:647–655`).
-/

public section

namespace Papers.arxiv_2403_09497

open Finset MvPolynomial PaperLib.MvPolynomial

private lemma degree_eq_sum_univ_zms {N : ℕ} (e : Fin N →₀ ℕ) :
    e.degree = ∑ i : Fin N, e i := by
  rw [Finsupp.degree_apply]
  exact sum_subset (subset_univ _) fun _ _ hi ↦ by simpa using hi

private lemma toLex_le_single_zero_zms {n : ℕ} (v : Fin (n + 1) →₀ ℕ) :
    toLex v ≤ toLex (Finsupp.single (0 : Fin (n + 1)) v.degree) := by
  by_contra hlt
  rw [not_le, Finsupp.Lex.lt_iff] at hlt
  obtain ⟨i, hi_eq, hi_lt⟩ := hlt
  simp only [ofLex_toLex] at hi_eq hi_lt
  rcases eq_or_ne i 0 with rfl | hi0
  · rw [Finsupp.single_eq_same] at hi_lt
    have hle : v 0 ≤ v.degree := by
      rw [degree_eq_sum_univ_zms]
      exact single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ 0)
    omega
  · have hv0 : v 0 = v.degree := by
      simpa using (hi_eq 0 (Fin.pos_iff_ne_zero.mpr hi0)).symm
    have hvi : 0 < v i := by rwa [Finsupp.single_eq_of_ne hi0] at hi_lt
    have hsum : v 0 + v i ≤ v.degree := by
      rw [degree_eq_sum_univ_zms]
      have hle := sum_le_sum_of_subset (f := fun j ↦ v j) (subset_univ ({0, i} : Finset _))
      rwa [sum_pair hi0.symm] at hle
    omega

private lemma ne_single_zero_of_toLex_lt {n : ℕ} {u v : Fin (n + 1) →₀ ℕ}
    (hdeg : v.degree = u.degree) (huv : toLex u < toLex v) :
    u ≠ Finsupp.single 0 u.degree := by
  intro hu
  exact huv.not_ge (hu ▸ hdeg ▸ toLex_le_single_zero_zms v)

private lemma ne_single_zero_of_lastVarIdx_pos_zms {n : ℕ} {u : Fin (n + 1) →₀ ℕ}
    (hu : 0 < (lastVarIdx u).val) : u ≠ Finsupp.single 0 u.degree := by
  intro h
  rcases Nat.eq_zero_or_pos u.degree with hd | hd
  · have hu0 : u = 0 := by simpa [hd] using h
    rw [hu0, lastVarIdx_zero] at hu
    simp at hu
  · rw [h, lastVarIdx_single 0 hd] at hu
    simp at hu

private lemma lastVarIdx_val_pos_of_ne_single_zero {n : ℕ} {u : Fin (n + 1) →₀ ℕ}
    (hu : u ≠ Finsupp.single 0 u.degree) : 0 < (lastVarIdx u).val := by
  by_contra hle
  rw [not_lt, Nat.le_zero] at hle
  have h0 : lastVarIdx u = 0 := Fin.ext hle
  have hsingle : u = Finsupp.single 0 (u 0) := by
    ext i
    rcases eq_or_ne i 0 with rfl | hi
    · simp
    · rw [Finsupp.single_eq_of_ne hi]
      exact apply_eq_zero_of_lastVarIdx_lt (h0 ▸ Fin.pos_iff_ne_zero.mpr hi)
  have hd : u.degree = u 0 := by conv_lhs => rw [hsingle, Finsupp.degree_single]
  exact hu (hd ▸ hsingle)

private lemma lastVarIdx_le_of_gt_eq_zero_zms {n : ℕ} {u : Fin (n + 1) →₀ ℕ} (hne : u ≠ 0)
    (k : Fin (n + 1)) (hk : ∀ j : Fin (n + 1), k < j → u j = 0) : lastVarIdx u ≤ k := by
  by_contra hlt
  rw [not_le] at hlt
  have hpos := apply_lastVarIdx_pos hne
  rw [hk _ hlt] at hpos
  exact Nat.lt_irrefl 0 hpos

private lemma finsuppSnoc_single_zero_zms {N : ℕ} (a : Fin N) (c : ℕ) :
    finsuppSnoc (Finsupp.single a c) 0 = Finsupp.single a.castSucc c := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [(Fin.castSucc_lt_last a).ne']
  · rw [finsuppSnoc_castSucc]; simp [Finsupp.single_apply, Fin.castSucc_inj]

private lemma toLex_single_lt_single_zms {n : ℕ} {a b : Fin (n + 1)} (hab : a < b)
    {d : ℕ} (hd : 0 < d) :
    toLex (Finsupp.single b d) < toLex (Finsupp.single a d) := by
  refine Finsupp.Lex.lt_iff.mpr ⟨a, fun j hj ↦ ?_, ?_⟩
  · simp [ofLex_toLex, (lt_trans hj hab).ne', hj.ne']
  · simp [ofLex_toLex, hab.ne', hd]

private lemma toLex_single_le_add_single_zms {n : ℕ} {m' m : Fin (n + 1)} (hm : m' < m)
    {k l : ℕ} (hl : 0 < l) :
    toLex (Finsupp.single m k) ≤
      toLex (Finsupp.single m' l + Finsupp.single m (k - l)) := by
  refine le_of_lt (Finsupp.Lex.lt_iff.mpr ⟨m', fun j hj ↦ ?_, ?_⟩)
  · simp [ofLex_toLex, (lt_trans hj hm).ne', hj.ne']
  · simp [ofLex_toLex, hm.ne', hl]

/-! ### 1. Variable substitution `x_{n+2} ↦ x_{n+1}` and `prop mu n-1` -/

/-- Variable substitution `x_{n+2} ↦ x_{n+1}` sending `u : Fin (n + 2) →₀ ℕ` to
`finsuppInit u + Finsupp.single (Fin.last n) (u (Fin.last (n + 1)))`. -/
noncomputable def substLast {n : ℕ} (u : Fin (n + 2) →₀ ℕ) : Fin (n + 1) →₀ ℕ :=
  finsuppInit u + Finsupp.single (Fin.last n) (u (Fin.last (n + 1)))

/-- Definitional expansion of `substLast`. -/
theorem substLast_def {n : ℕ} (u : Fin (n + 2) →₀ ℕ) :
    substLast u = finsuppInit u + Finsupp.single (Fin.last n) (u (Fin.last (n + 1))) := by
  rw [substLast]

/-- Coordinatewise evaluation of `substLast`. -/
@[simp]
theorem substLast_apply {n : ℕ} (u : Fin (n + 2) →₀ ℕ) (i : Fin (n + 1)) :
    substLast u i =
      u i.castSucc + if Fin.last n = i then u (Fin.last (n + 1)) else 0 := by
  rw [substLast_def, Finsupp.add_apply, finsuppInit_apply, Finsupp.single_apply]

/-- Substituting `x_{n+2} ↦ x_{n+1}` in `finsuppSnoc u₀ t` adds `t` to the `Fin.last n`
coordinate. -/
@[simp]
theorem substLast_snoc {n : ℕ} (u₀ : Fin (n + 1) →₀ ℕ) (t : ℕ) :
    substLast (finsuppSnoc u₀ t) = u₀ + Finsupp.single (Fin.last n) t := by
  rw [substLast_def, finsuppInit_snoc, finsuppSnoc_last]

/-- `substLast` preserves total degree. -/
@[simp]
theorem substLast_degree {n : ℕ} (u : Fin (n + 2) →₀ ℕ) : (substLast u).degree = u.degree := by
  have hu := congrArg Finsupp.degree (finsuppSnoc_init_last u)
  rw [degree_snoc, add_comm] at hu
  rw [substLast_def, map_add, Finsupp.degree_single, hu]

/-- On equal-degree exponent tuples, `substLast` is monotone with respect to `toLex`. -/
theorem toLex_substLast_mono {n : ℕ} {u v : Fin (n + 2) →₀ ℕ}
    (hdeg : v.degree = u.degree) (huv : toLex u ≤ toLex v) :
    toLex (substLast u) ≤ toLex (substLast v) := by
  rcases eq_or_lt_of_le huv with heq | hlt
  · rw [ofLex.injective heq]
  · obtain ⟨i, hi_eq, hi_lt⟩ := Finsupp.Lex.lt_iff.mp hlt
    simp only [ofLex_toLex] at hi_eq hi_lt
    rcases lt_or_eq_of_le (Fin.le_last i) with hilt | rfl
    · let i₀ : Fin (n + 1) := ⟨i.val, hilt⟩
      have hi₀_cast : i₀.castSucc = i := Fin.ext rfl
      rcases lt_or_eq_of_le (Fin.le_last i₀) with hi0_lt | hi0_eq
      · refine le_of_lt (Finsupp.Lex.lt_iff.mpr ⟨i₀, fun j hj ↦ ?_, ?_⟩)
        · have hj_ne : Fin.last n ≠ j := (lt_trans hj hi0_lt).ne'
          simp only [ofLex_toLex, substLast_apply,
            ite_eq_right_iff.mpr fun h ↦ absurd h hj_ne, add_zero]
          exact hi_eq j.castSucc (hi₀_cast ▸ Fin.castSucc_lt_castSucc_iff.mpr hj)
        · have hi0_ne : Fin.last n ≠ i₀ := hi0_lt.ne'
          simp only [ofLex_toLex, substLast_apply, hi₀_cast,
            ite_eq_right_iff.mpr fun h ↦ absurd h hi0_ne, add_zero]
          exact hi_lt
      · have hother : ∀ j : Fin (n + 1), j ≠ Fin.last n → substLast u j = substLast v j := by
          intro j hj
          have hj_cast : j.castSucc < i :=
            hi₀_cast ▸ hi0_eq ▸ Fin.castSucc_lt_castSucc_iff.mpr (Fin.lt_last_iff_ne_last.mpr hj)
          simp only [substLast_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hj.symm, add_zero]
          exact hi_eq j.castSucc hj_cast
        have hsum_u := degree_eq_sum_univ_zms (substLast u)
        have hsum_v := degree_eq_sum_univ_zms (substLast v)
        rw [← add_sum_erase univ (fun j ↦ substLast u j) (mem_univ (Fin.last n)),
          substLast_degree] at hsum_u
        rw [← add_sum_erase univ (fun j ↦ substLast v j) (mem_univ (Fin.last n)),
          substLast_degree, hdeg] at hsum_v
        have herase : ∑ j ∈ univ.erase (Fin.last n), substLast u j =
            ∑ j ∈ univ.erase (Fin.last n), substLast v j :=
          sum_congr rfl fun j hj ↦ hother j (mem_erase.mp hj).1
        have heq_subst : substLast u = substLast v := by
          ext j
          rcases eq_or_ne j (Fin.last n) with rfl | hj
          · omega
          · exact hother j hj
        rw [heq_subst]
    · have hsum_u := degree_eq_sum_univ_zms u
      have hsum_v := degree_eq_sum_univ_zms v
      rw [Fin.sum_univ_castSucc] at hsum_u hsum_v
      have hcast_eq : ∑ j : Fin (n + 1), u j.castSucc = ∑ j : Fin (n + 1), v j.castSucc :=
        sum_congr rfl fun j _ ↦ hi_eq j.castSucc (Fin.castSucc_lt_last j)
      omega

/-- Iterating `lexPred` on `finsuppSnoc w₀ a` (`i ≤ a`) shifts `i` powers from `x_{n+2}` to
`x_{n+1}`. -/
theorem lexPred_iterate_finsuppSnoc {n : ℕ} (w₀ : Fin (n + 1) →₀ ℕ) {i a : ℕ} (hi : i ≤ a) :
    lexPred^[i] (finsuppSnoc w₀ a) =
      finsuppSnoc (w₀ + Finsupp.single (Fin.last n) i) (a - i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hi_le : i ≤ a := Nat.le_of_succ_le hi
    have ha_ge : 1 ≤ a - i := by omega
    rw [Function.iterate_succ_apply', ih hi_le, finsuppSnoc_eq_add_single,
      lexPred_mul_pow (m := Fin.last (n + 1)) (Nat.succ_pos n)
        (fun j hj ↦ by rw [le_antisymm (Fin.le_last j) hj, finsuppSnoc_last]) ha_ge]
    have hm_eq : (⟨(Fin.last (n + 1)).val - 1,
        Nat.lt_of_le_of_lt (Nat.sub_le _ 1) (Fin.last (n + 1)).isLt⟩ : Fin (n + 2)) =
        (Fin.last n).castSucc := Fin.ext (by simp)
    rw [hm_eq]
    ext k
    refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · have hne : Fin.last (n + 1) ≠ (Fin.last n).castSucc :=
        (Fin.castSucc_lt_last (Fin.last n)).ne'
      simp only [Finsupp.add_apply, finsuppSnoc_last, zero_add, Finsupp.single_eq_of_ne hne,
        Finsupp.single_eq_same]
      omega
    · have hne : j.castSucc ≠ Fin.last (n + 1) := (Fin.castSucc_lt_last j).ne
      simp only [Finsupp.add_apply, finsuppSnoc_castSucc, Finsupp.single_eq_of_ne hne, add_zero,
        Finsupp.single_apply, Fin.castSucc_inj]
      rcases eq_or_ne (Fin.last n) j with rfl | hnj
      · simp [add_assoc]
      · simp [hnj]

/-- The path cost of shifting `i ≤ a` powers from `x_{n+2}` to `x_{n+1}` is `x_{n+2}^i`. -/
theorem lexCost_finsuppSnoc_single_last {n : ℕ} (w₀ : Fin (n + 1) →₀ ℕ) {i a : ℕ} (hi : i ≤ a) :
    lexCost (finsuppSnoc w₀ a)
        (finsuppSnoc (w₀ + Finsupp.single (Fin.last n) i) (a - i)) =
      Finsupp.single (Fin.last (n + 1)) i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hi_le : i ≤ a := Nat.le_of_succ_le hi
    let u := finsuppSnoc w₀ a
    let ui := finsuppSnoc (w₀ + Finsupp.single (Fin.last n) i) (a - i)
    let ui1 := finsuppSnoc (w₀ + Finsupp.single (Fin.last n) (i + 1)) (a - (i + 1))
    have hui_eq : ui = lexPred^[i] u := (lexPred_iterate_finsuppSnoc w₀ hi_le).symm
    have hui1_eq : ui1 = lexPred ui := by
      dsimp only [ui1, ui]
      rw [← lexPred_iterate_finsuppSnoc w₀ hi, Function.iterate_succ_apply',
        lexPred_iterate_finsuppSnoc w₀ hi_le]
    have hui_deg : ui.degree = u.degree := hui_eq ▸ degree_lexPred_iterate u i
    have hui1_deg : ui1.degree = ui.degree := hui1_eq ▸ degree_lexPred ui
    have hui_ne : ui ≠ Finsupp.single 0 ui.degree := fun h0 ↦ by
      have hlast := DFunLike.congr_fun h0 (Fin.last (n + 1))
      have hne0 : Fin.last (n + 1) ≠ (0 : Fin (n + 2)) :=
        Fin.ne_of_gt (Fin.lt_def.mpr (Nat.succ_pos n))
      simp only [ui, finsuppSnoc_last, Finsupp.single_eq_of_ne hne0] at hlast
      omega
    have hle1 : toLex u ≤ toLex ui := hui_eq ▸ toLex_le_lexPred_iterate u i
    have hle2 : toLex ui ≤ toLex ui1 := hui1_eq ▸ le_of_lt (lt_lexPred hui_ne)
    change lexCost u ui1 = Finsupp.single (Fin.last (n + 1)) (i + 1)
    rw [lexCost_add_of_le hui_deg.symm hui1_deg.symm hle1 hle2, ih hi_le, hui1_eq,
      lexCost_lexPred hui_ne, lastVarIdx_snoc _ (by omega), Finsupp.single_add]

private lemma finsuppInit_lexCost_eq_lexCost_substLast_aux {n : ℕ} :
    ∀ k : ℕ, ∀ u v : Fin (n + 2) →₀ ℕ,
      #(lexInterval u v) = k → v.degree = u.degree → toLex u ≤ toLex v →
        finsuppInit (lexCost u v) = lexCost (substLast u) (substLast v) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro u v hcard hdeg huv
    rcases eq_or_lt_of_le huv with heq | hlt
    · rw [ofLex.injective heq, lexCost_self, lexCost_self]
      ext i; simp [finsuppInit_apply]
    · have hu_ne : u ≠ Finsupp.single 0 u.degree := ne_single_zero_of_toLex_lt hdeg hlt
      have hlv_pos : 0 < (lastVarIdx u).val := lastVarIdx_val_pos_of_ne_single_zero hu_ne
      have hu_lt_pred : toLex u < toLex (lexPred u) := lt_lexPred hu_ne
      have hpred_le_v : toLex (lexPred u) ≤ toLex v := lexPred_le_of_lt hdeg hlt
      have hpred_deg : (lexPred u).degree = u.degree := degree_lexPred u
      rcases eq_or_lt_of_le (Fin.le_last (lastVarIdx u)) with hlast | hlt_last
      · have hne0 : u ≠ 0 := fun h0 ↦ by rw [h0, lastVarIdx_zero] at hlv_pos; simp at hlv_pos
        have ha : 1 ≤ u (Fin.last (n + 1)) := hlast ▸ apply_lastVarIdx_pos hne0
        have hsubst_pred : substLast (lexPred u) = substLast u := by
          have hm'_eq : (⟨(lastVarIdx u).val - 1,
              Nat.lt_of_le_of_lt (Nat.sub_le _ 1) (lastVarIdx u).isLt⟩ : Fin (n + 2)) =
              (Fin.last n).castSucc := Fin.ext (by simp [hlast])
          rw [lexPred_eq hlv_pos]; dsimp only; rw [hm'_eq, hlast]
          ext i
          rcases eq_or_ne (Fin.last n) i with rfl | hni
          · have hcn : (Fin.last n).castSucc ≠ Fin.last (n + 1) := (Fin.castSucc_lt_last _).ne
            simp only [substLast_apply, ↓reduceIte, Finsupp.add_apply, Finsupp.tsub_apply,
              Finsupp.single_eq_of_ne hcn, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hcn.symm]
            omega
          · have hc1 : i.castSucc ≠ Fin.last (n + 1) := (Fin.castSucc_lt_last i).ne
            have hc2 : i.castSucc ≠ (Fin.last n).castSucc :=
              fun h ↦ hni (Fin.castSucc_inj.mp h).symm
            simp only [substLast_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hni, add_zero,
              Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hc1,
              Finsupp.single_eq_of_ne hc2]
            omega
        have hsplit : lexInterval u v = lexInterval u (lexPred u) ∪ lexInterval (lexPred u) v :=
          (lexInterval_union hpred_deg.symm (hpred_deg.trans hdeg.symm)
            hu_lt_pred.le hpred_le_v).symm
        have hcard_lt : #(lexInterval (lexPred u) v) < k := by
          rw [← hcard, hsplit, card_union_of_disjoint (disjoint_lexInterval u (lexPred u) v),
            lexInterval_lexPred hu_ne, card_singleton]
          omega
        have ih_step := ih #(lexInterval (lexPred u) v) hcard_lt (lexPred u) v rfl
          (hdeg.trans hpred_deg.symm) hpred_le_v
        rw [hsubst_pred] at ih_step
        rw [lexCost_add_of_le hpred_deg.symm (hpred_deg.trans hdeg.symm) hu_lt_pred.le hpred_le_v,
          lexCost_lexPred hu_ne, hlast, ← truncExp_init, truncExp_add,
          truncExp_single_of_le _ (by simp), zero_add, truncExp_init, ih_step]
      · have hu_last : u (Fin.last (n + 1)) = 0 := apply_eq_zero_of_lastVarIdx_lt hlt_last
        let u₀ := finsuppInit u
        have hu_snoc : u = finsuppSnoc u₀ 0 := by
          have h := finsuppSnoc_init_last u
          rw [hu_last] at h
          exact h.symm
        have hsubst_u : substLast u = u₀ := by
          rw [hu_snoc, substLast_snoc, Finsupp.single_zero, add_zero]
        have hu₀_ne : u₀ ≠ Finsupp.single 0 u₀.degree := fun h0 ↦ by
          have hdeg0 : u₀.degree = u.degree := by conv_rhs => rw [hu_snoc, degree_snoc, zero_add]
          exact hu_ne (calc
            u = finsuppSnoc u₀ 0 := hu_snoc
            _ = finsuppSnoc (Finsupp.single 0 u₀.degree) 0 := by conv_lhs => rw [h0]
            _ = Finsupp.single (0 : Fin (n + 1)).castSucc u.degree := by
              rw [finsuppSnoc_single_zero_zms, hdeg0]
            _ = Finsupp.single 0 u.degree := rfl)
        have hm₀_pos : 0 < (lastVarIdx u₀).val := lastVarIdx_val_pos_of_ne_single_zero hu₀_ne
        let m₀ := lastVarIdx u₀
        let m₀' : Fin (n + 1) := ⟨m₀.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) m₀.isLt⟩
        let a := u₀ m₀
        have hu₀_ne0 : u₀ ≠ 0 := fun h0 ↦ by rw [h0, lastVarIdx_zero] at hm₀_pos; simp at hm₀_pos
        have ha_pos : 1 ≤ a := apply_lastVarIdx_pos hu₀_ne0
        have hlv_u : lastVarIdx u = m₀.castSucc := by rw [hu_snoc, lastVarIdx_snoc_zero]
        let w₀ := u₀ - Finsupp.single m₀ a + Finsupp.single m₀' 1
        have hpred_u₀ : lexPred u₀ = w₀ + Finsupp.single (Fin.last n) (a - 1) :=
          lexPred_eq hm₀_pos
        have hpred_u : lexPred u = finsuppSnoc w₀ (a - 1) := by
          rw [lexPred_eq hlv_pos]; dsimp only
          have hm'_cast : (⟨(lastVarIdx u).val - 1,
              Nat.lt_of_le_of_lt (Nat.sub_le _ 1) (lastVarIdx u).isLt⟩ : Fin (n + 2)) =
              m₀'.castSucc := Fin.ext (by simp [hlv_u, m₀, m₀'])
          rw [hm'_cast, hlv_u, show u m₀.castSucc = a by rw [hu_snoc, finsuppSnoc_castSucc]]
          ext i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · simp [hu_last, (Fin.castSucc_lt_last m₀).ne, (Fin.castSucc_lt_last m₀').ne]
          · have hjj : u j.castSucc = u₀ j := by rw [hu_snoc, finsuppSnoc_castSucc]
            rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.tsub_apply,
              Finsupp.single_eq_of_ne (Fin.castSucc_lt_last j).ne, add_zero, hjj,
              finsuppSnoc_castSucc]
            simp only [w₀, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply,
              Fin.castSucc_inj]
        let u_a := finsuppSnoc (lexPred u₀) 0
        have hua_eq : lexPred^[a - 1] (lexPred u) = u_a := by
          dsimp only [u_a]
          rw [hpred_u, lexPred_iterate_finsuppSnoc w₀ le_rfl, Nat.sub_self, hpred_u₀]
        have hua_deg : u_a.degree = u.degree :=
          hua_eq ▸ (degree_lexPred_iterate _ _).trans hpred_deg
        rcases le_or_gt (toLex u_a) (toLex v) with hua_v | hv_ua
        · have hlt_ua : toLex u < toLex u_a :=
            lt_of_lt_of_le hu_lt_pred (hua_eq ▸ toLex_le_lexPred_iterate (lexPred u) (a - 1))
          have hsub_int : lexInterval u_a v ⊂ lexInterval u v := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun z hz ↦ ?_, fun heq ↦ ?_⟩
            · obtain ⟨hz_deg, hz1, hz2⟩ := mem_lexInterval.mp hz
              exact mem_lexInterval.mpr ⟨hz_deg.trans hua_deg, le_trans hlt_ua.le hz1, hz2⟩
            · have hu_mem : u ∈ lexInterval u v := mem_lexInterval.mpr ⟨rfl, le_rfl, hlt⟩
              rw [← heq, mem_lexInterval] at hu_mem
              exact hlt_ua.not_ge hu_mem.2.1
          have ih_step := ih #(lexInterval u_a v) (hcard ▸ card_lt_card hsub_int) u_a v rfl
            (hdeg.trans hua_deg.symm) hua_v
          have hsubst_ua : substLast u_a = lexPred u₀ := by
            simp only [u_a, substLast_snoc, Finsupp.single_zero, add_zero]
          rw [hsubst_ua] at ih_step
          have hcost_mid : lexCost (lexPred u) u_a = Finsupp.single (Fin.last (n + 1)) (a - 1) := by
            rw [hpred_u]
            simpa [u_a, hpred_u₀] using lexCost_finsuppSnoc_single_last w₀ (le_refl (a - 1))
          have hle_ua : toLex (lexPred u) ≤ toLex u_a :=
            hua_eq ▸ toLex_le_lexPred_iterate (lexPred u) (a - 1)
          rw [lexCost_add_of_le hpred_deg.symm (hpred_deg.trans hdeg.symm) hu_lt_pred.le
              (le_trans hle_ua hua_v),
            lexCost_add_of_le (hpred_deg.trans hua_deg.symm) (hua_deg.trans hdeg.symm)
              hle_ua hua_v,
            lexCost_lexPred hu_ne, hlv_u, hcost_mid, ← truncExp_init, truncExp_add, truncExp_add,
            truncExp_single_of_lt _ (Fin.castSucc_lt_last m₀),
            truncExp_single_of_le _ (by simp), zero_add, truncExp_init, ih_step]
          have hinit_single :
              Finsupp.single (⟨m₀.castSucc.val, Fin.castSucc_lt_last m₀⟩ : Fin (n + 1)) 1 =
                lexCost u₀ (lexPred u₀) := by
            rw [show (⟨m₀.castSucc.val, Fin.castSucc_lt_last m₀⟩ : Fin (n + 1)) = m₀ from
                Fin.ext rfl,
              lexCost_lexPred hu₀_ne]
          have hlex_sub : toLex (lexPred u₀) ≤ toLex (substLast v) :=
            hsubst_ua ▸ toLex_substLast_mono (hdeg.trans hua_deg.symm) hua_v
          rw [hsubst_u, hinit_single, ← lexCost_add_of_le (degree_lexPred u₀).symm
            ((degree_lexPred u₀).trans (by
              rw [substLast_degree, hdeg, hu_snoc, degree_snoc, zero_add]))
            (lt_lexPred hu₀_ne).le hlex_sub]
        · let j := #(lexInterval (lexPred u) v)
          have hv_iter : v = lexPred^[j] (lexPred u) :=
            exists_iterate_lexPred_eq (hdeg.trans hpred_deg.symm) hpred_le_v
          have hj_lt : j < a - 1 := by
            by_contra hge
            rw [not_lt] at hge
            obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' hge
            have hv_ua' : v = lexPred^[r] u_a := by
              rw [hv_iter, hr, Function.iterate_add_apply, hua_eq]
            exact hv_ua.not_ge (hv_ua' ▸ toLex_le_lexPred_iterate u_a r)
          have hv_snoc : v = finsuppSnoc (w₀ + Finsupp.single (Fin.last n) j) (a - 1 - j) := by
            rw [hv_iter, hpred_u, lexPred_iterate_finsuppSnoc w₀ hj_lt.le]
          have hsubst_v : substLast v = lexPred u₀ := by
            rw [hv_snoc, substLast_snoc, add_assoc, ← Finsupp.single_add,
              show j + (a - 1 - j) = a - 1 by omega, hpred_u₀]
          have hcost_mid : lexCost (lexPred u) v = Finsupp.single (Fin.last (n + 1)) j := by
            rw [hv_snoc, hpred_u]
            exact lexCost_finsuppSnoc_single_last w₀ hj_lt.le
          rw [lexCost_add_of_le hpred_deg.symm (hpred_deg.trans hdeg.symm) hu_lt_pred.le hpred_le_v,
            lexCost_lexPred hu_ne, hlv_u, hcost_mid, ← truncExp_init, truncExp_add,
            truncExp_single_of_lt _ (Fin.castSucc_lt_last m₀),
            truncExp_single_of_le _ (by simp), add_zero, hsubst_u, hsubst_v,
            lexCost_lexPred hu₀_ne]
          rfl

/-- For equal-degree `u ≤_{lex} v` in `S_{n+2}`, truncating `lexCost u v` to the first `n + 1`
variables equals `lexCost (substLast u) (substLast v)`. -/
theorem finsuppInit_lexCost_eq_lexCost_substLast {n : ℕ} {u v : Fin (n + 2) →₀ ℕ}
    (hdeg : v.degree = u.degree) (huv : toLex u ≤ toLex v) :
    finsuppInit (lexCost u v) = lexCost (substLast u) (substLast v) :=
  finsuppInit_lexCost_eq_lexCost_substLast_aux #(lexInterval u v) u v rfl hdeg huv

/-- Truncating `μ_{n+2}(u₀, v₀)` for `u₀ ≤_{lex} v₀` in `S_{n+1}` yields `μ_{n+1}(u₀, v₀)`
(`Proposition \ref{prop mu n-1}`, `main.tex:564`). -/
theorem prop_mu_init {n : ℕ} {u₀ v₀ : Fin (n + 1) →₀ ℕ}
    (hdeg : v₀.degree = u₀.degree) (huv : toLex u₀ ≤ toLex v₀) :
    finsuppInit (lexCost (finsuppSnoc u₀ 0) (finsuppSnoc v₀ 0)) = lexCost u₀ v₀ := by
  have hdeg' : (finsuppSnoc v₀ 0).degree = (finsuppSnoc u₀ 0).degree := by
    rw [degree_snoc, degree_snoc, hdeg]
  have huv' : toLex (finsuppSnoc u₀ 0) ≤ toLex (finsuppSnoc v₀ 0) :=
    (toLex_finsuppSnoc_le_iff u₀ v₀ 0).mpr huv
  rw [finsuppInit_lexCost_eq_lexCost_substLast hdeg' huv', substLast_snoc, substLast_snoc,
    Finsupp.single_zero, add_zero, add_zero]

/-! ### 2. Existence of `z_n(t)`, `prop w(t)`, threshold monotonicity, and `Example` -/

/-- Whenever `gotzmannThreshold u₀ ≤ t`, there exists `v₀ ∈ S_{n+1}` whose upward path from
`u₀ x_{n+2}^t` in `S_{n+2}` has truncated cost `wTarget u₀ t`
(`Proposition \ref{prop w(t)}`, `main.tex:585`). -/
theorem prop_wTarget {n : ℕ} (u₀ : Fin (n + 1) →₀ ℕ) {t : ℕ}
    (ht : gotzmannThreshold u₀ ≤ t) :
    ∃ v₀ : Fin (n + 1) →₀ ℕ,
      v₀.degree = (finsuppSnoc u₀ t).degree ∧
        toLex (finsuppSnoc u₀ t) ≤ toLex (finsuppSnoc v₀ 0) ∧
        wTarget u₀ t = finsuppInit (lexCost (finsuppSnoc u₀ t) (finsuppSnoc v₀ 0)) := by
  have hgotz : IsGotzmannMonomial ℚ (u₀ + Finsupp.single (Fin.last n) t) :=
    (isGotzmannMonomial_add_single_last_iff_le ℚ u₀ t).mpr ht
  obtain ⟨v₀, hv₀_deg, hv₀_lex, hv₀_cost⟩ :=
    (cor_equiv_gotzmann ℚ (u₀ + Finsupp.single (Fin.last n) t)).mp hgotz
  have hdeg_snoc : v₀.degree = (finsuppSnoc u₀ t).degree := by
    rw [hv₀_deg, map_add, Finsupp.degree_single, degree_snoc, add_comm]
  let y := finsuppSnoc (u₀ + Finsupp.single (Fin.last n) t) 0
  have hy_deg : y.degree = (finsuppSnoc u₀ t).degree := by
    rw [degree_snoc, zero_add, map_add, Finsupp.degree_single, degree_snoc, add_comm]
  have hy_lex : toLex (finsuppSnoc u₀ t) ≤ toLex y := by
    have hy_iter : y = lexPred^[t] (finsuppSnoc u₀ t) := by
      rw [lexPred_iterate_finsuppSnoc u₀ (le_refl t), Nat.sub_self]
    rw [hy_iter]
    exact toLex_le_lexPred_iterate (finsuppSnoc u₀ t) t
  have hy_v₀_lex : toLex y ≤ toLex (finsuppSnoc v₀ 0) :=
    (toLex_finsuppSnoc_le_iff _ _ 0).mpr hv₀_lex
  have hcost1 : lexCost (finsuppSnoc u₀ t) y = Finsupp.single (Fin.last (n + 1)) t := by
    simpa [y] using lexCost_finsuppSnoc_single_last u₀ (le_refl t)
  have hcost2 : finsuppInit (lexCost y (finsuppSnoc v₀ 0)) =
      lexCost (u₀ + Finsupp.single (Fin.last n) t) v₀ :=
    prop_mu_init hv₀_deg hv₀_lex
  refine ⟨v₀, hdeg_snoc, le_trans hy_lex hy_v₀_lex, ?_⟩
  rw [lexCost_add_of_le hy_deg.symm
      (by rw [hy_deg, ← hdeg_snoc, degree_snoc, zero_add])
      hy_lex hy_v₀_lex,
    hcost1, ← truncExp_init, truncExp_add, truncExp_single_of_le _ (by simp), zero_add,
    truncExp_init, hcost2, ← hv₀_cost, wTarget_eq_mg]

/-- Existence of `z_n(t)` whenever `gotzmannThreshold u₀ ≤ t`. -/
theorem zExists_of_ge_threshold {n : ℕ} {u₀ : Fin (n + 1) →₀ ℕ} {t : ℕ}
    (ht : gotzmannThreshold u₀ ≤ t) : zExists u₀ t := by
  obtain ⟨v₀, hdeg, hlex, hw⟩ := prop_wTarget u₀ ht
  refine zExists_iff.mpr ⟨finsuppSnoc v₀ 0, ?_, hlex, hw.symm⟩
  rw [degree_snoc, zero_add, hdeg]

/-- Exact threshold characterization of `zExists u₀ t`. -/
theorem zExists_iff_threshold_le {n : ℕ} (u₀ : Fin (n + 1) →₀ ℕ) (t : ℕ) :
    zExists u₀ t ↔ gotzmannThreshold u₀ ≤ t := by
  constructor
  · intro hz
    obtain ⟨z, hz_deg, hz_lex, hz_cost⟩ := zExists_iff.mp hz
    let v₀ := substLast z
    have hv₀_deg : v₀.degree = (u₀ + Finsupp.single (Fin.last n) t).degree := by
      rw [substLast_degree, hz_deg, degree_snoc, map_add, Finsupp.degree_single, add_comm]
    have hv₀_lex : toLex (u₀ + Finsupp.single (Fin.last n) t) ≤ toLex v₀ := by
      simpa [v₀] using toLex_substLast_mono hz_deg hz_lex
    have hv₀_cost : mgMonomial (u₀ + Finsupp.single (Fin.last n) t) =
        lexCost (u₀ + Finsupp.single (Fin.last n) t) v₀ := by
      rw [← wTarget_eq_mg, ← hz_cost, finsuppInit_lexCost_eq_lexCost_substLast hz_deg hz_lex,
        substLast_snoc]
    exact (isGotzmannMonomial_add_single_last_iff_le ℚ u₀ t).mp
      ((cor_equiv_gotzmann ℚ _).mpr ⟨v₀, hv₀_deg, hv₀_lex, hv₀_cost⟩)
  · exact zExists_of_ge_threshold

/-- Embedding `u₀` into one more variable by `finsuppSnoc u₀ 0` cannot decrease its Gotzmann
threshold. -/
theorem threshold_mono_snoc {n : ℕ} (u₀ : Fin (n + 1) →₀ ℕ) :
    gotzmannThreshold u₀ ≤ gotzmannThreshold (finsuppSnoc u₀ 0) := by
  let T := gotzmannThreshold (finsuppSnoc u₀ 0)
  have hgotz : IsGotzmannMonomial ℚ (finsuppSnoc u₀ 0 + Finsupp.single (Fin.last (n + 1)) T) :=
    (isGotzmannMonomial_add_single_last_iff_le ℚ (finsuppSnoc u₀ 0) T).mpr le_rfl
  rw [finsuppSnoc_add_single_last, zero_add] at hgotz
  obtain ⟨z, hz_deg, hz_lex, hz_mg⟩ := (cor_equiv_gotzmann ℚ (finsuppSnoc u₀ T)).mp hgotz
  have hw : finsuppInit (lexCost (finsuppSnoc u₀ T) z) = wTarget u₀ T := by
    rw [← hz_mg, wTarget_def, target_def]
  exact (zExists_iff_threshold_le u₀ T).mp (zExists_iff.mpr ⟨z, hz_deg, hz_lex, hw⟩)

/-- At a positive threshold `t₀ = gotzmannThreshold u₀ ≥ 1`, the exponent `kFun u₀ t₀` of
`x_{n+2}` in `z_n(t₀)` vanishes. -/
theorem kFun_eq_zero_at_threshold {n : ℕ} {u₀ : Fin (n + 1) →₀ ℕ}
    (ht : 1 ≤ gotzmannThreshold u₀) : kFun u₀ (gotzmannThreshold u₀) = 0 := by
  set t₀ := gotzmannThreshold u₀
  have hz : zExists u₀ t₀ := zExists_of_ge_threshold le_rfl
  by_contra hne
  have hk_pos : 1 ≤ zMin u₀ t₀ (Fin.last (n + 1)) := by
    rw [kFun_def] at hne; exact Nat.pos_of_ne_zero hne
  let z' := zMin u₀ t₀ - Finsupp.single (Fin.last (n + 1)) 1
  have hz'_add : z' + Finsupp.single (Fin.last (n + 1)) 1 = zMin u₀ t₀ := by
    ext i
    simp only [z', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    rcases eq_or_ne (Fin.last (n + 1)) i with rfl | hi
    · simp only [↓reduceIte]; omega
    · simp [hi]
  let u' := finsuppSnoc u₀ (t₀ - 1)
  have hu'_add : u' + Finsupp.single (Fin.last (n + 1)) 1 = finsuppSnoc u₀ t₀ := by
    rw [finsuppSnoc_add_single_last, Nat.sub_add_cancel ht]
  have hz'_deg : z'.degree = u'.degree := by
    have h1 := congrArg Finsupp.degree hz'_add
    have h2 := congrArg Finsupp.degree hu'_add
    rw [map_add, Finsupp.degree_single] at h1 h2
    have hz_deg := zMin_degree hz
    omega
  have hz'_lex : toLex u' ≤ toLex z' := by
    rw [← toLex_add_right_le_iff _ _ (Finsupp.single (Fin.last (n + 1)) 1), hu'_add, hz'_add]
    exact toLex_le_zMin hz
  have hcost : prefixSum (lexCost u' z') = lexCost (finsuppSnoc u₀ t₀) (zMin u₀ t₀) := by
    rw [← hu'_add, ← hz'_add, lexCost_add_single_last hz'_deg hz'_lex]
  have hps_eq : prefixSum (finsuppInit (lexCost u' z')) = prefixSum (wTarget u₀ (t₀ - 1)) := by
    rw [← finsuppInit_prefixSum, hcost, finsuppInit_lexCost_zMin hz, ← wTarget_succ,
      Nat.sub_add_cancel ht]
  have hle' := (zExists_iff_threshold_le u₀ (t₀ - 1)).mp
    (zExists_iff.mpr ⟨z', hz'_deg, hz'_lex, prefixSum_injective hps_eq⟩)
  omega

/-- Example (`main.tex:614`): `target (single 1 2) t = x_3 x_4^{t+1}` in `S_4`. -/
theorem example_x2_sq_target (t : ℕ) :
    target (Finsupp.single (1 : Fin 3) 2) t = Finsupp.single 2 1 + Finsupp.single 3 (t + 1) := by
  have hsingle : Finsupp.single (1 : Fin 3) 2 =
      Finsupp.single (1 : Fin 3) 2 + Finsupp.single 2 0 := by simp
  have hmg := example_mg4_x2_x3_x4 2 0 t
  have hf := example_fFun_x2_x3_x4 2 0 t
  rw [← hsingle] at hmg hf
  have hf_nat : fFun (Finsupp.single (1 : Fin 3) 2) t = t + 1 := by
    have hch1 : (1 : ℕ).choose 3 = 0 := Nat.choose_eq_zero_of_lt (by decide)
    have hq : (fFun (Finsupp.single (1 : Fin 3) 2) t : ℚ) = ((t + 1 : ℕ) : ℚ) := by
      rw [hf, hch1]; norm_num [Nat.choose_self]
    exact Nat.cast_injective hq
  rw [target_def, hmg, hf_nat, Nat.choose_self]

/-- Example (`main.tex:614`): `wTarget (single 1 2) t = x_3` in `S_3`. -/
theorem example_x2_sq_wTarget (t : ℕ) :
    wTarget (Finsupp.single (1 : Fin 3) 2) t = Finsupp.single 2 1 := by
  rw [wTarget_def, example_x2_sq_target]
  ext i; fin_cases i <;> simp [finsuppInit_apply]

/-- Example (`main.tex:614`): `z_4(0)` does not exist for `u₀ = x_2^2`. -/
theorem example_x2_sq_not_zExists_zero : ¬ zExists (Finsupp.single (1 : Fin 3) 2) 0 := by
  rw [zExists_iff_threshold_le, gotzmannThreshold_single_one_two]
  omega

/-- Example (`main.tex:614`): for `t ≥ 1`, `z_4(t) = x_2^3 x_4^{t-1}`. -/
theorem example_x2_sq_zMin {t : ℕ} (ht : 1 ≤ t) :
    zExists (Finsupp.single (1 : Fin 3) 2) t ∧
      zMin (Finsupp.single (1 : Fin 3) 2) t = Finsupp.single 1 3 + Finsupp.single 3 (t - 1) := by
  let u₀ : Fin 3 →₀ ℕ := Finsupp.single 1 2
  let u := finsuppSnoc u₀ t
  let y := finsuppSnoc (u₀ + Finsupp.single (Fin.last 2) t) 0
  let z : Fin 4 →₀ ℕ := Finsupp.single 1 3 + Finsupp.single 3 (t - 1)
  have hy_deg : y.degree = u.degree := by
    simp [y, u, u₀, degree_snoc, map_add, Finsupp.degree_single, add_comm]
  have huy_lex : toLex u ≤ toLex y := by
    have hy_iter : y = lexPred^[t] u := by
      dsimp only [y, u]; rw [lexPred_iterate_finsuppSnoc u₀ le_rfl, Nat.sub_self]
    exact hy_iter ▸ toLex_le_lexPred_iterate u t
  have hcost_uy : lexCost u y = Finsupp.single (Fin.last 3) t := by
    simpa [u, y] using lexCost_finsuppSnoc_single_last u₀ le_rfl
  have hy_eq : y = Finsupp.single (1 : Fin 4) 2 + Finsupp.single (2 : Fin 4) t := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · dsimp only [y]; rw [finsuppSnoc_last]; simp
    · dsimp only [y]; rw [finsuppSnoc_castSucc]; fin_cases j <;> simp [u₀]
  have hpred_y : lexPred y = z := by
    rw [hy_eq, lexPred_mul_pow (u₀ := Finsupp.single (1 : Fin 4) 2) (m := 2) (by decide)
        (fun j hj ↦ by fin_cases j <;> simp_all) ht]
    ext i; fin_cases i <;> simp [z]
  have hy_ne0 : y ≠ 0 := fun h0 ↦ by
    have h := DFunLike.congr_fun h0 2; rw [hy_eq] at h; simp at h; omega
  have hy_ne : y ≠ Finsupp.single 0 y.degree := fun h0 ↦ by
    have h := DFunLike.congr_fun h0 2; rw [hy_eq] at h; simp at h; omega
  have hlv_y : lastVarIdx y = 2 :=
    le_antisymm (lastVarIdx_le_of_gt_eq_zero_zms hy_ne0 2 fun j hj ↦ by
      fin_cases j <;> first | exact absurd hj (by decide) | simp [hy_eq])
      (le_lastVarIdx_of_apply_pos (by rw [hy_eq]; simp; omega))
  have hz_deg : z.degree = u.degree := hpred_y ▸ (degree_lexPred y).trans hy_deg
  have hyz_lex : toLex y ≤ toLex z := hpred_y ▸ (lt_lexPred hy_ne).le
  have hcost_uz : lexCost u z = Finsupp.single 3 t + Finsupp.single 2 1 := by
    rw [lexCost_add_of_le hy_deg.symm (hy_deg.trans hz_deg.symm) huy_lex hyz_lex,
      hcost_uy, ← hpred_y, lexCost_lexPred hy_ne, hlv_y]
    rfl
  have hz_mem : z ∈ zCand u₀ t := by
    refine mem_zCand.mpr ⟨hz_deg, le_trans huy_lex hyz_lex, ?_⟩
    rw [hcost_uz, example_x2_sq_wTarget]
    ext i; fin_cases i <;> simp [finsuppInit_apply]
  have hmin : ∀ w ∈ zCand u₀ t, toLex z ≤ toLex w := by
    intro w hw
    by_contra hlt
    rw [not_le, ← hpred_y] at hlt
    obtain ⟨hw_deg, huw_lex, hw_cost⟩ := mem_zCand.mp hw
    have hwy_lex : toLex w ≤ toLex y := by
      by_contra hgt; rw [not_le] at hgt
      exact hlt.not_ge (lexPred_le_of_lt (hw_deg.trans hy_deg.symm) hgt)
    have hsplit := lexCost_add_of_le hw_deg.symm (hw_deg.trans hy_deg.symm) huw_lex hwy_lex
    have h2 : (lexCost u y) 2 = 0 := by rw [hcost_uy]; simp
    have hw2 : (lexCost u w) 2 ≤ (lexCost u y) 2 := by
      rw [hsplit, Finsupp.add_apply]; exact Nat.le_add_right _ _
    have hinit2 := DFunLike.congr_fun hw_cost 2
    rw [example_x2_sq_wTarget, finsuppInit_apply, Finsupp.single_eq_same] at hinit2
    change (lexCost u w) 2 = 1 at hinit2
    omega
  refine ⟨zExists_def u₀ t |>.mpr ⟨z, hz_mem⟩, (eq_zMin_of_mem_of_le hz_mem hmin).symm⟩

/-! ### 3. `Lemma \ref{interval monomials}` and `Theorem \ref{thm main}` -/

private lemma sum_single_eq_sum_prefixSum {n N : ℕ} (hN : 0 < N) (j : ℕ → Fin (n + 1))
    (hj0 : j 0 = Fin.last n) (hj_pos : ∀ s < N, 0 < (j s).val)
    (hj_step : ∀ s, s + 1 < N → j (s + 1) = Fin.last n ∨ (j (s + 1)).val + 1 = (j s).val) :
    ∃ c : Fin (n + 1) → ℕ,
      c 0 = 0 ∧
        ∑ s ∈ Finset.range N, Finsupp.single (j s) 1 =
          ∑ i : Fin (n + 1), c i • prefixSum (Finsupp.single i 1) := by
  induction N using Nat.strongRecOn generalizing j with
  | ind N ih =>
    let S := (Finset.range N).filter fun s ↦ j s = Fin.last n
    have hS : S.Nonempty := ⟨0, mem_filter.mpr ⟨mem_range.mpr hN, hj0⟩⟩
    let s₀ := S.max' hS
    have hs₀_mem := max'_mem S hS
    have hs₀_lt : s₀ < N := mem_range.mp (mem_filter.mp hs₀_mem).1
    have hj_s₀ : j s₀ = Fin.last n := (mem_filter.mp hs₀_mem).2
    have hs₀_max : ∀ s, s₀ < s → s < N → j s ≠ Fin.last n := fun s h1 h2 heq ↦
      (not_le_of_gt h1) (le_max' S s (mem_filter.mpr ⟨mem_range.mpr h2, heq⟩))
    have hval_drop : ∀ r, s₀ + r < N → (j (s₀ + r)).val + r = n := by
      intro r
      induction r with
      | zero => intro _; simp [hj_s₀]
      | succ r ihr =>
        intro hr
        have hstep := hj_step (s₀ + r) hr
        have hne : j (s₀ + r + 1) ≠ Fin.last n := hs₀_max (s₀ + r + 1) (by omega) hr
        rcases hstep with heq | hdrop
        · exact absurd heq hne
        · have ih' := ihr (by omega); rw [Nat.add_assoc s₀ r 1] at hdrop; omega
    let i₀ := j (N - 1)
    have hi₀_pos : 0 < i₀.val := hj_pos (N - 1) (by omega)
    have hi₀_val : i₀.val + (N - 1 - s₀) = n := by
      have h := hval_drop (N - 1 - s₀) (by omega)
      rwa [show s₀ + (N - 1 - s₀) = N - 1 by omega] at h
    have htail_eq : ∑ s ∈ Finset.Ico s₀ N, Finsupp.single (j s) 1 =
        prefixSum (Finsupp.single i₀ 1) := by
      rw [Finset.sum_Ico_eq_sum_range]
      ext k
      rw [prefixSum_single, Finsupp.coe_finsetSum, Finset.sum_apply]
      split_ifs with hik
      · have hik_val : i₀.val ≤ k.val := hik
        have hr_lt : n - k.val < N - s₀ := by omega
        have hjr : j (s₀ + (n - k.val)) = k := Fin.ext (by
          have hk_le : k.val ≤ n := Nat.lt_succ_iff.mp k.isLt
          have h := hval_drop (n - k.val) (by omega); omega)
        rw [sum_eq_single (n - k.val)]
        · rw [hjr, Finsupp.single_eq_same]
        · intro r hr hne
          have hr' := mem_range.mp hr; have h := hval_drop r (by omega)
          exact Finsupp.single_eq_of_ne (Fin.ne_of_val_ne (by omega))
        · intro h; exact absurd (mem_range.mpr hr_lt) h
      · have hik_lt : k.val < i₀.val := not_le.mp hik
        refine sum_eq_zero fun r hr ↦ Finsupp.single_eq_of_ne (Fin.ne_of_val_ne ?_)
        have hr' := mem_range.mp hr; have h := hval_drop r (by omega); omega
    have hsplit_range : Finset.range N = Finset.range s₀ ∪ Finset.Ico s₀ N := by
      ext s; simp only [mem_union, mem_range, mem_Ico]; omega
    have hdisj : Disjoint (Finset.range s₀) (Finset.Ico s₀ N) := by
      rw [disjoint_left]; intro s h1 h2; rw [mem_range] at h1; rw [mem_Ico] at h2; omega
    have hsum_split : ∑ s ∈ Finset.range N, Finsupp.single (j s) 1 =
        (∑ s ∈ Finset.range s₀, Finsupp.single (j s) 1) + prefixSum (Finsupp.single i₀ 1) := by
      rw [hsplit_range, sum_union hdisj, htail_eq]
    rcases Nat.eq_zero_or_pos s₀ with hs₀_zero | hs₀_pos
    · refine ⟨fun k ↦ if k = i₀ then 1 else 0, ?_, ?_⟩
      · exact ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.ne_of_lt (Fin.lt_def.mpr hi₀_pos))
      · rw [hsum_split, hs₀_zero, sum_range_zero, zero_add, sum_eq_single i₀]
        · simp
        · intro k _ hne; simp [hne]
        · intro h; exact absurd (mem_univ i₀) h
    · obtain ⟨c', hc'0, hc'_eq⟩ := ih s₀ hs₀_lt hs₀_pos j hj0
        (fun s hs ↦ hj_pos s (lt_trans hs hs₀_lt))
        (fun s hs ↦ hj_step s (lt_trans hs hs₀_lt))
      refine ⟨fun k ↦ c' k + if k = i₀ then 1 else 0, ?_, ?_⟩
      · have hi₀_ne0 : (0 : Fin (n + 1)) ≠ i₀ := Fin.ne_of_lt (Fin.lt_def.mpr hi₀_pos)
        simp [hc'0, hi₀_ne0]
      · rw [hsum_split, hc'_eq]
        simp_rw [add_smul, sum_add_distrib]
        congr 1
        rw [sum_eq_single i₀]
        · simp
        · intro k _ hne; simp [hne]
        · intro h; exact absurd (mem_univ i₀) h

/-- If `x_n` divides `u` and `u <_{lex} v` of equal degree in `S_n`, then `μ_n(u, v)` is a
product of tail monomials `x_i x_{i+1} ⋯ x_n` for `2 ≤ i ≤ n`
(`Lemma \ref{interval monomials}`, `main.tex:627`). -/
theorem lemma_interval_monomials {n : ℕ} {u v : Fin (n + 1) →₀ ℕ}
    (hu : 0 < u (Fin.last n)) (hdeg : v.degree = u.degree) (huv : toLex u < toLex v) :
    ∃ c : Fin (n + 1) → ℕ,
      c 0 = 0 ∧ lexCost u v = ∑ i : Fin (n + 1), c i • prefixSum (Finsupp.single i 1) := by
  let N := #(lexInterval u v)
  have hN_pos : 0 < N := card_pos.mpr ⟨u, mem_lexInterval.mpr ⟨rfl, le_rfl, huv⟩⟩
  have hN_lt : N < #(lexUpperSeg u) := card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨lexInterval_subset_lexUpperSeg u v, fun heq ↦ by
      have hvU : v ∈ lexUpperSeg u := mem_lexUpperSeg.mpr ⟨hdeg, huv.le⟩
      rw [← heq, mem_lexInterval] at hvU; exact hvU.2.2.false⟩)
  let us : ℕ → Fin (n + 1) →₀ ℕ := fun s ↦ lexPred^[s] u
  have hus_ne : ∀ s < N, us s ≠ Finsupp.single 0 (us s).degree := fun s hs heq ↦ by
    have hcard_s : #(lexInterval u (us s)) = s :=
      card_lexInterval_lexPred_iterate (lt_trans hs hN_lt)
    have hle_vs : toLex v ≤ toLex (us s) :=
      heq ▸ (degree_lexPred_iterate u s).symm ▸ hdeg ▸ toLex_le_single_zero_zms v
    have hsub : lexInterval u v ⊆ lexInterval u (us s) := fun z hz ↦ by
      obtain ⟨hz_deg, hz1, hz2⟩ := mem_lexInterval.mp hz
      exact mem_lexInterval.mpr ⟨hz_deg, hz1, lt_of_lt_of_le hz2 hle_vs⟩
    have hcard_le := card_le_card hsub
    change N ≤ #(lexInterval u (us s)) at hcard_le
    rw [hcard_s] at hcard_le; omega
  have hcost_eq : ∀ k ≤ N, lexCost u (us k) =
      ∑ s ∈ Finset.range k, Finsupp.single (lastVarIdx (us s)) 1 := by
    intro k hk
    induction k with
    | zero => simp [us]
    | succ k ih =>
      have hk_lt : k < N := hk
      have hne := hus_ne k hk_lt
      have hus1 : us (k + 1) = lexPred (us k) := Function.iterate_succ_apply' lexPred k u
      rw [lexCost_add_of_le (degree_lexPred_iterate u k).symm
          (hus1 ▸ (degree_lexPred (us k)).symm) (toLex_le_lexPred_iterate u k)
          (hus1 ▸ (lt_lexPred hne).le),
        ih (Nat.le_of_succ_le hk), hus1, lexCost_lexPred hne, sum_range_succ]
  let j : ℕ → Fin (n + 1) := fun s ↦ lastVarIdx (us s)
  have hj0 : j 0 = Fin.last n := le_antisymm (Fin.le_last _) (le_lastVarIdx_of_apply_pos hu)
  have hj_pos : ∀ s < N, 0 < (j s).val := fun s hs ↦
    lastVarIdx_val_pos_of_ne_single_zero (hus_ne s hs)
  have hj_step : ∀ s, s + 1 < N →
      j (s + 1) = Fin.last n ∨ (j (s + 1)).val + 1 = (j s).val := by
    intro s hs
    have hm_pos := hj_pos s (Nat.lt_of_succ_lt hs)
    let m := j s
    let m' : Fin (n + 1) := ⟨m.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) m.isLt⟩
    have hus_ne0 : us s ≠ 0 := fun h0 ↦ by have hp := hm_pos; simp [j, h0, lastVarIdx_zero] at hp
    have ha_pos : 1 ≤ us s m := apply_lastVarIdx_pos hus_ne0
    have hus1_eq : us (s + 1) = lexPred (us s) := Function.iterate_succ_apply' lexPred s u
    have hpred : lexPred (us s) =
        us s - Finsupp.single m (us s m) + Finsupp.single m' 1 +
          Finsupp.single (Fin.last n) (us s m - 1) := lexPred_eq hm_pos
    rcases le_or_gt 2 (us s m) with ha2 | ha1
    · left
      refine le_antisymm (Fin.le_last _) (le_lastVarIdx_of_apply_pos ?_)
      rw [hus1_eq, hpred, Finsupp.add_apply, Finsupp.single_eq_same]; omega
    · right
      have ha_eq : us s m = 1 := by omega
      have hus1_eq' : us (s + 1) = us s - Finsupp.single m 1 + Finsupp.single m' 1 := by
        rw [hus1_eq, hpred, ha_eq, Nat.sub_self, Finsupp.single_zero, add_zero]
      have hus1_ne0 : us (s + 1) ≠ 0 := fun h0 ↦ by
        have h := hus_ne (s + 1) hs; rw [h0] at h; simp at h
      have hlv : lastVarIdx (us (s + 1)) = m' := by
        refine le_antisymm (lastVarIdx_le_of_gt_eq_zero_zms hus1_ne0 m' fun q hq ↦ ?_)
          (le_lastVarIdx_of_apply_pos (by
            rw [hus1_eq', Finsupp.add_apply, Finsupp.single_eq_same]; omega))
        rw [hus1_eq', Finsupp.add_apply, Finsupp.tsub_apply,
          Finsupp.single_eq_of_ne hq.ne', add_zero]
        have hmp : 0 < m.val := hm_pos; have hm'v : m'.val = m.val - 1 := rfl
        have hmq : m ≤ q := Fin.le_def.mpr (by change m'.val < q.val at hq; omega)
        rcases eq_or_lt_of_le hmq with rfl | hm_q
        · simp [ha_eq]
        · rw [apply_eq_zero_of_lastVarIdx_lt hm_q, Finsupp.single_eq_of_ne hm_q.ne', Nat.zero_sub]
      change (lastVarIdx (us (s + 1))).val + 1 = m.val
      rw [hlv]; dsimp only [m']; omega
  obtain ⟨c, hc0, hsum⟩ := sum_single_eq_sum_prefixSum hN_pos j hj0 hj_pos hj_step
  refine ⟨c, hc0, ?_⟩
  rw [exists_iterate_lexPred_eq hdeg huv.le, hcost_eq N le_rfl, hsum]

/-- Uniqueness criterion for `zMin u₀ t`: if `y` has `lastVarIdx y < Fin.last (n + 1)` and
`lexPred y` hits `wTarget u₀ t` from `finsuppSnoc u₀ t`, then `zExists u₀ t` holds and
`zMin u₀ t = lexPred y`. -/
theorem eq_zMin_of_pred_step {n : ℕ} {u₀ : Fin (n + 1) →₀ ℕ} {t : ℕ} {y : Fin (n + 2) →₀ ℕ}
    (hdeg : y.degree = (finsuppSnoc u₀ t).degree) (huy : toLex (finsuppSnoc u₀ t) ≤ toLex y)
    (hlv : lastVarIdx y < Fin.last (n + 1)) (hne : y ≠ Finsupp.single 0 y.degree)
    (hw : finsuppInit (lexCost (finsuppSnoc u₀ t) (lexPred y)) = wTarget u₀ t) :
    zExists u₀ t ∧ zMin u₀ t = lexPred y := by
  let u := finsuppSnoc u₀ t
  let z := lexPred y
  have hz_deg : z.degree = u.degree := (degree_lexPred y).trans hdeg
  have hyz_lt : toLex y < toLex z := lt_lexPred hne
  have hz_mem : z ∈ zCand u₀ t := mem_zCand.mpr ⟨hz_deg, le_trans huy hyz_lt.le, hw⟩
  have hmin : ∀ w ∈ zCand u₀ t, toLex z ≤ toLex w := by
    intro w hw_mem
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨hw_deg, huw_lex, hw_cost⟩ := mem_zCand.mp hw_mem
    have hwy_lex : toLex w ≤ toLex y := by
      by_contra hgt; rw [not_le] at hgt
      exact hlt.not_ge (lexPred_le_of_lt (hw_deg.trans hdeg.symm) hgt)
    let m := lastVarIdx y
    let m₀ : Fin (n + 1) := ⟨m.val, hlv⟩
    have hm₀_cast : m₀.castSucc = m := Fin.ext rfl
    have hsplit1 : lexCost u z = lexCost u y + Finsupp.single m 1 := by
      rw [lexCost_add_of_le hdeg.symm (hdeg.trans hz_deg.symm) huy hyz_lt.le,
        lexCost_lexPred hne]
    have hsplit2 : lexCost u y = lexCost u w + lexCost w y :=
      lexCost_add_of_le hw_deg.symm (hw_deg.trans hdeg.symm) huw_lex hwy_lex
    have hm1 : wTarget u₀ t m₀ = lexCost u y m + 1 := by
      have h := DFunLike.congr_fun hw m₀
      rw [finsuppInit_apply, hm₀_cast, hsplit1, Finsupp.add_apply, Finsupp.single_eq_same] at h
      exact h.symm
    have hm2 : wTarget u₀ t m₀ ≤ lexCost u y m := by
      have h := DFunLike.congr_fun hw_cost m₀
      rw [finsuppInit_apply, hm₀_cast] at h
      rw [← h, hsplit2, Finsupp.add_apply]; exact Nat.le_add_right _ _
    omega
  exact ⟨zExists_def u₀ t |>.mpr ⟨z, hz_mem⟩, (eq_zMin_of_mem_of_le hz_mem hmin).symm⟩

/-- Claim 2 of `Theorem \ref{thm main}` (`main.tex:756`):
`prefixSum (wTarget u₀ t - single (Fin.last n) 1) = wTarget u₀ (t + 1) - single (Fin.last n) 1`. -/
theorem sigma_wTarget_sub_last {n : ℕ} {u₀ : Fin (n + 1) →₀ ℕ} {t : ℕ}
    (hw : 0 < wTarget u₀ t (Fin.last n)) :
    prefixSum (wTarget u₀ t - Finsupp.single (Fin.last n) 1) =
      wTarget u₀ (t + 1) - Finsupp.single (Fin.last n) 1 := by
  have hfl : Fin.last n = ⟨(n + 1) - 1, Nat.sub_lt (Nat.succ_pos n) Nat.one_pos⟩ := rfl
  rw [hfl, prefixSum_sub_single_last (Nat.succ_pos n) (hfl ▸ hw), ← hfl, ← wTarget_succ]

/-- **`Theorem \ref{thm main}`** (`main.tex:657`): whenever `z_n(t)` exists, `z_n(t + 1)` also
exists and satisfies `z_n(t + 1) = z_n(t) · x_{n+2}`. -/
theorem zMin_succ {n : ℕ} {u₀ : Fin (n + 1) →₀ ℕ} {t : ℕ} (hz : zExists u₀ t) :
    zExists u₀ (t + 1) ∧
      zMin u₀ (t + 1) = zMin u₀ t + Finsupp.single (Fin.last (n + 1)) 1 := by
  by_cases hw0 : wTarget u₀ t = 0
  · have hz_self : finsuppSnoc u₀ t ∈ zCand u₀ t := by
      refine mem_zCand.mpr ⟨rfl, le_rfl, ?_⟩
      rw [lexCost_self, hw0]; ext i; simp [finsuppInit_apply]
    have hz_eq : zMin u₀ t = finsuppSnoc u₀ t :=
      (eq_zMin_of_mem_of_le hz_self fun w hw ↦ (mem_zCand.mp hw).2.1).symm
    have hw1 : wTarget u₀ (t + 1) = 0 := by rw [wTarget_succ, hw0, prefixSum_zero]
    have hz1_self : finsuppSnoc u₀ (t + 1) ∈ zCand u₀ (t + 1) := by
      refine mem_zCand.mpr ⟨rfl, le_rfl, ?_⟩
      rw [lexCost_self, hw1]; ext i; simp [finsuppInit_apply]
    have hz1_eq : zMin u₀ (t + 1) = finsuppSnoc u₀ (t + 1) :=
      (eq_zMin_of_mem_of_le hz1_self fun w hw ↦ (mem_zCand.mp hw).2.1).symm
    refine ⟨zExists_def u₀ (t + 1) |>.mpr ⟨finsuppSnoc u₀ (t + 1), hz1_self⟩, ?_⟩
    rw [hz1_eq, hz_eq, finsuppSnoc_add_single_last]
  · let u := finsuppSnoc u₀ t
    let z := zMin u₀ t
    have hz_deg : z.degree = u.degree := zMin_degree hz
    have huz_lex : toLex u ≤ toLex z := toLex_le_zMin hz
    have huz_lt : toLex u < toLex z := lt_of_le_of_ne huz_lex fun heq ↦ by
      have hcost0 : lexCost u z = 0 := by rw [ofLex.injective heq, lexCost_self]
      have hw_eq := finsuppInit_lexCost_zMin hz
      rw [hcost0] at hw_eq
      apply hw0; rw [← hw_eq]; ext i; simp [finsuppInit_apply]
    let N := #(lexInterval u z)
    have hN_pos : 0 < N := card_pos.mpr ⟨u, mem_lexInterval.mpr ⟨rfl, le_rfl, huz_lt⟩⟩
    have hz_iter : z = lexPred^[N] u := exists_iterate_lexPred_eq hz_deg huz_lex
    let y := lexPred^[N - 1] u
    have hy_deg : y.degree = u.degree := degree_lexPred_iterate u (N - 1)
    have huy_lex : toLex u ≤ toLex y := toLex_le_lexPred_iterate u (N - 1)
    have hpred_y : lexPred y = z := by
      dsimp only [y]
      rw [← Function.iterate_succ_apply' lexPred (N - 1) u,
        show (N - 1).succ = N by omega, ← hz_iter]
    have hN_lt : N < #(lexUpperSeg u) := card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨lexInterval_subset_lexUpperSeg u z, fun heq ↦ by
        have hzU : z ∈ lexUpperSeg u := mem_lexUpperSeg.mpr ⟨hz_deg, huz_lex⟩
        rw [← heq, mem_lexInterval] at hzU; exact hzU.2.2.false⟩)
    have hyz_lt : toLex y < toLex z := by
      by_contra hle; rw [not_lt] at hle
      have hsub : lexInterval u z ⊆ lexInterval u y := fun w hw ↦ by
        obtain ⟨hw1, hw2, hw3⟩ := mem_lexInterval.mp hw
        exact mem_lexInterval.mpr ⟨hw1, hw2, lt_of_lt_of_le hw3 hle⟩
      have hcard_y : #(lexInterval u y) = N - 1 :=
        card_lexInterval_lexPred_iterate (lt_of_le_of_lt (Nat.sub_le N 1) hN_lt)
      have := card_le_card hsub; change N ≤ #(lexInterval u y) at this
      rw [hcard_y] at this; omega
    have hy_ne : y ≠ Finsupp.single 0 y.degree :=
      ne_single_zero_of_toLex_lt (hz_deg.trans hy_deg.symm) hyz_lt
    have hlv_y_lt : lastVarIdx y < Fin.last (n + 1) := by
      by_contra hge; rw [not_lt] at hge
      have hlv_last : lastVarIdx y = Fin.last (n + 1) := le_antisymm (Fin.le_last _) hge
      have hy_cost : finsuppInit (lexCost u y) = wTarget u₀ t := by
        have hadd := lexCost_add_of_le hy_deg.symm (hy_deg.trans hz_deg.symm) huy_lex hyz_lt.le
        rw [← hpred_y, lexCost_lexPred hy_ne, hlv_last] at hadd
        have hinit := congrArg finsuppInit hadd
        rw [← truncExp_init (lexCost u y + Finsupp.single (Fin.last (n + 1)) 1), truncExp_add,
          truncExp_single_of_le _ (by simp), add_zero, truncExp_init] at hinit
        rw [hpred_y] at hinit
        dsimp only [u, z] at hinit
        rw [finsuppInit_lexCost_zMin hz] at hinit
        exact hinit.symm
      exact hyz_lt.not_ge (zMin_le_of_mem_zCand (mem_zCand.mpr ⟨hy_deg, huy_lex, hy_cost⟩))
    let m := lastVarIdx y
    have hm_lt_last : m < Fin.last (n + 1) := hlv_y_lt
    let y' := y + Finsupp.single m 1
    have hlv_y' : lastVarIdx y' = m := by
      refine le_antisymm (lastVarIdx_le_of_gt_eq_zero_zms
          (fun h0 ↦ by have h := DFunLike.congr_fun h0 m; simp [y'] at h) m fun q hq ↦ ?_)
        (le_lastVarIdx_of_apply_pos (by simp [y']))
      rw [Finsupp.add_apply, apply_eq_zero_of_lastVarIdx_lt hq, Finsupp.single_eq_of_ne hq.ne']
      rfl
    have hm_pos : 0 < m.val := lastVarIdx_val_pos_of_ne_single_zero hy_ne
    have hy'_deg : y'.degree = (finsuppSnoc u₀ (t + 1)).degree := by
      rw [map_add, Finsupp.degree_single, hy_deg, ← finsuppSnoc_add_single_last, map_add,
        Finsupp.degree_single]
    have hy'_ne : y' ≠ Finsupp.single 0 y'.degree :=
      ne_single_zero_of_lastVarIdx_pos_zms (hlv_y'.symm ▸ hm_pos)
    have hpred_y' : lexPred y' = z + Finsupp.single (Fin.last (n + 1)) 1 := by
      let m' : Fin (n + 2) := ⟨m.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) m.isLt⟩
      have hm'_eq : (⟨(lastVarIdx y').val - 1,
          Nat.lt_of_le_of_lt (Nat.sub_le _ 1) (lastVarIdx y').isLt⟩ : Fin (n + 2)) = m' :=
        Fin.ext (by simp [hlv_y', m'])
      have hm'_eq2 : (⟨(lastVarIdx y).val - 1,
          Nat.lt_of_le_of_lt (Nat.sub_le _ 1) (lastVarIdx y).isLt⟩ : Fin (n + 2)) = m' := rfl
      have hm_def : lastVarIdx y = m := rfl
      have hm'_ne_last : m' ≠ Fin.last (n + 1) := Fin.ne_of_lt
        (Fin.lt_def.mpr (by dsimp only [m']; have : m.val < n + 1 := hm_lt_last; omega))
      have hy_ne0 : y ≠ 0 := fun h0 ↦ by
        have hp := hm_pos; dsimp only [m] at hp; rw [h0, lastVarIdx_zero] at hp; simp at hp
      have hym : 1 ≤ y m := apply_lastVarIdx_pos hy_ne0
      rw [lexPred_eq (hlv_y'.symm ▸ hm_pos), ← hpred_y, lexPred_eq hm_pos]; dsimp only
      rw [hm'_eq, hlv_y', hm'_eq2, hm_def, show y' m = y m + 1 by simp [y']]
      ext i
      rcases eq_or_ne i m with rfl | him
      · simp only [y', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne hm_lt_last.ne]
        omega
      · rcases eq_or_ne i (Fin.last (n + 1)) with rfl | hil
        · simp only [y', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne hm_lt_last.ne', Finsupp.single_eq_of_ne hm'_ne_last.symm]
          omega
        · simp only [y', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne him,
            Finsupp.single_eq_of_ne hil]
          omega
    have huy'_lex : toLex (finsuppSnoc u₀ (t + 1)) ≤ toLex y' := by
      rw [← finsuppSnoc_add_single_last]
      change toLex (u + Finsupp.single (Fin.last (n + 1)) 1) ≤ toLex y'
      rcases eq_or_lt_of_le huy_lex with heq | hlt
      · rw [ofLex.injective heq]
        refine le_of_lt (Finsupp.Lex.lt_iff.mpr ⟨m, fun j hj ↦ ?_, ?_⟩)
        · simp [y', (lt_trans hj hm_lt_last).ne, hj.ne]
        · simp only [y', ofLex_toLex, Finsupp.add_apply, Finsupp.single_eq_of_ne hm_lt_last.ne,
            Finsupp.single_eq_same]
          omega
      · obtain ⟨i, hi_eq, hi_lt⟩ := Finsupp.Lex.lt_iff.mp hlt
        simp only [ofLex_toLex] at hi_eq hi_lt
        have him : i ≤ m := le_lastVarIdx_of_apply_pos (by omega)
        have hi_lt_last : i < Fin.last (n + 1) := lt_of_le_of_lt him hm_lt_last
        refine le_of_lt (Finsupp.Lex.lt_iff.mpr ⟨i, fun j hj ↦ ?_, ?_⟩)
        · simp only [y', ofLex_toLex, Finsupp.add_apply,
            Finsupp.single_eq_of_ne (lt_trans hj hi_lt_last).ne,
            Finsupp.single_eq_of_ne (lt_of_lt_of_le hj him).ne]
          exact hi_eq j hj
        · simp only [y', ofLex_toLex, Finsupp.add_apply,
            Finsupp.single_eq_of_ne hi_lt_last.ne, add_zero]
          omega
    have hw_pred_y' :
        finsuppInit (lexCost (finsuppSnoc u₀ (t + 1)) (lexPred y')) = wTarget u₀ (t + 1) := by
      rw [hpred_y', ← finsuppSnoc_add_single_last,
        lexCost_add_single_last hz_deg huz_lex, finsuppInit_prefixSum, finsuppInit_lexCost_zMin hz,
        wTarget_succ]
    have hres := eq_zMin_of_pred_step hy'_deg huy'_lex (hlv_y'.symm ▸ hlv_y_lt) hy'_ne hw_pred_y'
    rwa [hpred_y'] at hres

/-- Threshold version of `Theorem \ref{thm main}` (`main.tex:657`): whenever
`gotzmannThreshold u₀ ≤ t`, `z_n(t + 1) = z_n(t) · x_{n+2}`. -/
theorem zMin_succ_of_ge_threshold {n : ℕ} {u₀ : Fin (n + 1) →₀ ℕ} {t : ℕ}
    (ht : gotzmannThreshold u₀ ≤ t) :
    zExists u₀ (t + 1) ∧
      zMin u₀ (t + 1) = zMin u₀ t + Finsupp.single (Fin.last (n + 1)) 1 :=
  zMin_succ (zExists_of_ge_threshold ht)

/-! ### 4. Partial conversions (`Proposition \ref{partial}`) and `Lemma \ref{power}` -/

private lemma lexCost_add_left_aux {n : ℕ} {c a b : Fin (n + 1) →₀ ℕ}
    {m r : Fin (n + 1)} (hrm : r ≤ m)
    (hmr : ∀ j : Fin (n + 1), r ≤ j → j < m → j = r)
    (hc : ∀ j : Fin (n + 1), m ≤ j → c j = 0)
    (ha : ∀ i : Fin (n + 1), i < m → a i = 0)
    (hb : ∀ i : Fin (n + 1), i < r → b i = 0)
    (hdeg : b.degree = a.degree) (_hab : toLex a ≤ toLex b) :
    lexCost (c + a) (c + b) = lexCost a b := by
  have hne0_of_mem : ∀ w ∈ lexInterval a b, w ≠ 0 := fun w hw h0 ↦ by
    obtain ⟨hw_deg, _, hw2⟩ := mem_lexInterval.mp hw
    rw [h0, map_zero] at hw_deg
    have hb0 : b = 0 := (Finsupp.degree_eq_zero_iff b).mp (hdeg.trans hw_deg.symm)
    rw [h0, hb0] at hw2
    exact hw2.false
  have hlast_ge : ∀ w ∈ lexInterval a b, m ≤ lastVarIdx w := fun w hw ↦ by
    obtain ⟨hw_deg, _, hw2⟩ := mem_lexInterval.mp hw
    have hw_ne0 := hne0_of_mem w hw
    have hw_lt_r : ∀ i < r, w i = 0 := fun i hi ↦ by
      obtain ⟨k, hk_eq, hk_lt⟩ := Finsupp.Lex.lt_iff.mp hw2
      simp only [ofLex_toLex] at hk_eq hk_lt
      have hrk : r ≤ k := by
        by_contra hkr
        have hk_b := hb k (not_le.mp hkr)
        omega
      rw [hk_eq i (lt_of_lt_of_le hi hrk), hb i hi]
    by_contra hlt
    rw [not_le] at hlt
    have hr_le : r ≤ lastVarIdx w := by
      by_contra hlr
      have hpos := apply_lastVarIdx_pos hw_ne0
      rw [hw_lt_r _ (not_le.mp hlr)] at hpos
      exact Nat.lt_irrefl 0 hpos
    have hlv_eq : lastVarIdx w = r := hmr _ hr_le hlt
    have hw_single : w.degree = w r := by
      rw [degree_eq_sum_univ_zms, ← add_sum_erase univ (fun j ↦ w j) (mem_univ r)]
      have h0 : ∑ j ∈ univ.erase r, w j = 0 := sum_eq_zero fun j hj ↦ by
        rcases lt_or_gt_of_ne (mem_erase.mp hj).1 with hjr | hrj
        · exact hw_lt_r j hjr
        · exact apply_eq_zero_of_lastVarIdx_lt (hlv_eq ▸ hrj)
      omega
    have hbr_le : b r ≤ b.degree := by
      rw [degree_eq_sum_univ_zms]
      exact single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ r)
    rcases lt_or_eq_of_le (show b r ≤ w r by omega) with hlt_r | heq_r
    · exact hw2.not_gt (Finsupp.Lex.lt_iff.mpr ⟨r, fun j hj ↦ by
        simp only [ofLex_toLex]; rw [hb j hj, hw_lt_r j hj], hlt_r⟩)
    · have hsum := degree_eq_sum_univ_zms b
      rw [← add_sum_erase univ (fun j ↦ b j) (mem_univ r), heq_r, ← hw_single, hw_deg,
        ← hdeg] at hsum
      have hrest : ∀ j ≠ r, b j = 0 := fun j hj ↦
        sum_eq_zero_iff.mp (by omega : ∑ j ∈ univ.erase r, b j = 0) j
          (mem_erase.mpr ⟨hj, mem_univ j⟩)
      exact hw2.ne (congrArg toLex (Finsupp.ext fun i ↦ by
        rcases lt_trichotomy i r with hir | rfl | hri
        · rw [hw_lt_r i hir, hb i hir]
        · exact heq_r.symm
        · rw [apply_eq_zero_of_lastVarIdx_lt (hlv_eq ▸ hri), hrest i hri.ne']))
  have hlast_eq : ∀ w ∈ lexInterval a b, lastVarIdx (c + w) = lastVarIdx w := fun w hw ↦ by
    have hw_ne0 := hne0_of_mem w hw
    have hcw_ne0 : c + w ≠ 0 := fun h0 ↦ by
      have h := DFunLike.congr_fun h0 (lastVarIdx w)
      have hp := apply_lastVarIdx_pos hw_ne0
      simp only [Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply] at h; omega
    exact le_antisymm
      (lastVarIdx_le_of_gt_eq_zero_zms hcw_ne0 (lastVarIdx w) fun j hj ↦ by
        rw [Finsupp.add_apply, hc j (le_trans (hlast_ge w hw) hj.le),
          apply_eq_zero_of_lastVarIdx_lt hj])
      (le_lastVarIdx_of_apply_pos (by
        rw [Finsupp.add_apply]; exact Nat.add_pos_right _ (apply_lastVarIdx_pos hw_ne0)))
  have himg : lexInterval (c + a) (c + b) = (lexInterval a b).image (fun w ↦ c + w) := by
    ext z
    simp only [mem_lexInterval, mem_image]
    constructor
    · rintro ⟨hz_deg, hcz1, hcz2⟩
      have hz_lt_r : ∀ i < r, z i = c i := fun i hi ↦ by
        obtain ⟨k, hk_eq, hk_lt⟩ := Finsupp.Lex.lt_iff.mp hcz2
        simp only [ofLex_toLex] at hk_eq hk_lt
        have hrk : r ≤ k := by
          by_contra hkr
          have hkm : k < m := lt_of_lt_of_le (not_le.mp hkr) hrm
          refine hcz1.not_gt (Finsupp.Lex.lt_iff.mpr ⟨k, fun j hj ↦ ?_, ?_⟩)
          · simpa only [ofLex_toLex, Finsupp.add_apply, ha j (lt_trans hj hkm),
              hb j (lt_trans hj (not_le.mp hkr)), add_zero] using hk_eq j hj
          · simpa only [ofLex_toLex, Finsupp.add_apply, ha k hkm,
              hb k (not_le.mp hkr), add_zero] using hk_lt
        simpa only [Finsupp.add_apply, hb i hi, add_zero] using hk_eq i (lt_of_lt_of_le hi hrk)
      have hcz_le : ∀ i : Fin (n + 1), c i ≤ z i := fun i ↦ by
        rcases lt_or_ge i r with hir | hri
        · exact (hz_lt_r i hir).ge
        · rcases lt_or_ge i m with him | hmi
          · have hir : i = r := hmr i hri him
            have hrm_lt : r < m := hir ▸ him
            rw [hir]
            rcases eq_or_lt_of_le hcz1 with heq | hlt
            · rw [← ofLex.injective heq, Finsupp.add_apply]; exact Nat.le_add_right _ _
            · obtain ⟨k, hk_eq, hk_lt⟩ := Finsupp.Lex.lt_iff.mp hlt
              simp only [ofLex_toLex] at hk_eq hk_lt
              rcases lt_trichotomy k r with hkr | heq_kr | hrk
              · have h1 := hz_lt_r k hkr
                simp only [Finsupp.add_apply, ha k (lt_trans hkr hrm_lt), add_zero] at hk_lt
                omega
              · rw [heq_kr, Finsupp.add_apply, ha r hrm_lt, add_zero] at hk_lt
                exact hk_lt.le
              · have h1 := hk_eq r hrk
                rw [← h1, Finsupp.add_apply]; exact Nat.le_add_right _ _
          · rw [hc i hmi]; exact Nat.zero_le _
      let w := z - c
      have hcw_eq : c + w = z := Finsupp.ext fun i ↦ by
        simp only [w, Finsupp.add_apply, Finsupp.tsub_apply]; have := hcz_le i; omega
      refine ⟨w, ⟨?_, ?_, ?_⟩, hcw_eq⟩
      · have hdeg_eq := congrArg Finsupp.degree hcw_eq
        rw [map_add] at hdeg_eq hz_deg; omega
      · rw [← toLex_add_right_le_iff a w c, add_comm a c, add_comm w c, hcw_eq]; exact hcz1
      · rw [← toLex_add_right_lt_iff w b c, add_comm w c, add_comm b c, hcw_eq]; exact hcz2
    · rintro ⟨w, ⟨hw_deg, hw1, hw2⟩, rfl⟩
      refine ⟨by simp [hw_deg], ?_, ?_⟩
      · rw [add_comm c a, add_comm c w, toLex_add_right_le_iff]; exact hw1
      · rw [add_comm c w, add_comm c b, toLex_add_right_lt_iff]; exact hw2
  rw [lexCost_def, himg, maxgenExp_def, sum_image (fun _ _ _ _ h ↦ add_left_cancel h),
    lexCost_def, maxgenExp_def]
  exact sum_congr rfl fun w hw ↦ by rw [hlast_eq w hw]

/-- Adding a prefix `c` supported on indices `< m` to both endpoints of `[a, b)` supported on
`≥ m` leaves the path cost unchanged. -/
theorem lexCost_add_left_of_eq_prefix {n : ℕ} {c a b : Fin (n + 1) →₀ ℕ} {m : Fin (n + 1)}
    (hc : ∀ j : Fin (n + 1), m ≤ j → c j = 0)
    (ha : ∀ i : Fin (n + 1), i < m → a i = 0)
    (hb : ∀ i : Fin (n + 1), i < m → b i = 0)
    (hdeg : b.degree = a.degree) (hab : toLex a ≤ toLex b) :
    lexCost (c + a) (c + b) = lexCost a b :=
  lexCost_add_left_aux le_rfl (fun _ h1 h2 ↦ absurd h1 h2.not_ge) hc ha hb hdeg hab

/-- Prefix cancellation for partial conversion of `x_m^k` to `x_{m-1}^l x_m^{k-l}` when `v` is
supported on indices `< m`. -/
theorem lexCost_add_left_partial {n : ℕ} (v : Fin (n + 1) →₀ ℕ) {m : Fin (n + 1)}
    (hm0 : 0 < m.val) (hv : ∀ j : Fin (n + 1), m ≤ j → v j = 0) {k l : ℕ} (hl : l ≤ k) :
    lexCost (v + Finsupp.single m k)
        (v + Finsupp.single ⟨m.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) m.isLt⟩ l +
          Finsupp.single m (k - l)) =
      lexCost (Finsupp.single m k)
        (Finsupp.single ⟨m.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) m.isLt⟩ l +
          Finsupp.single m (k - l)) := by
  let m' : Fin (n + 1) := ⟨m.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) m.isLt⟩
  have hm'm : m' < m := Fin.lt_def.mpr (by dsimp only [m']; omega)
  have hdeg : (Finsupp.single m' l + Finsupp.single m (k - l)).degree =
      (Finsupp.single m k).degree := by
    simp only [map_add, Finsupp.degree_single]; omega
  have hab : toLex (Finsupp.single m k) ≤
      toLex (Finsupp.single m' l + Finsupp.single m (k - l)) := by
    rcases Nat.eq_zero_or_pos l with rfl | hl_pos
    · simp
    · exact toLex_single_le_add_single_zms hm'm hl_pos
  rw [add_assoc v (Finsupp.single m' l) (Finsupp.single m (k - l))]
  exact lexCost_add_left_aux (r := m') hm'm.le
    (fun j h1 h2 ↦ Fin.ext (by
      have h1' : m'.val ≤ j.val := h1; have h2' : j.val < m.val := h2
      dsimp only [m'] at h1' ⊢; omega))
    hv
    (fun i hi ↦ Finsupp.single_eq_of_ne hi.ne)
    (fun i hi ↦ by
      simp [Finsupp.single_eq_of_ne hi.ne, Finsupp.single_eq_of_ne (lt_trans hi hm'm).ne])
    hdeg hab

private lemma lexCost_single_to_partial_step {n : ℕ} {m : Fin (n + 1)} (hm0 : 0 < m.val)
    (h_single : ∀ d : ℕ,
      lexCost (Finsupp.single (Fin.last n) d) (Finsupp.single m d) =
        ∑ j ∈ Finset.Ioi m,
          Finsupp.single j (Nat.choose (d + (j.val - m.val) - 1) (j.val - m.val)))
    {k l : ℕ} (hl : l ≤ k) :
    lexCost (Finsupp.single m k)
        (Finsupp.single ⟨m.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) m.isLt⟩ l +
          Finsupp.single m (k - l)) =
      Finsupp.single m l +
        ∑ j ∈ Finset.Ioi m,
          Finsupp.single j
            (Nat.choose (k + (j.val - m.val) - 1) (j.val - m.val + 1) -
              Nat.choose (k - l + (j.val - m.val) - 1) (j.val - m.val + 1)) := by
  let m' : Fin (n + 1) := ⟨m.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) m.isLt⟩
  have hm'm : m' < m := Fin.lt_def.mpr (by dsimp only [m']; omega)
  induction l with
  | zero =>
    simp only [Finsupp.single_zero, zero_add, Nat.sub_zero, lexCost_self, Nat.sub_self]
    exact (sum_eq_zero fun _ _ ↦ rfl).symm
  | succ l ih =>
    have hl_le : l ≤ k := Nat.le_of_succ_le hl
    have hk_sub : 1 ≤ k - l := by omega
    let u := Finsupp.single m k
    let a_l := Finsupp.single m' l + Finsupp.single m (k - l)
    let b_l := Finsupp.single m' (l + 1) + Finsupp.single (Fin.last n) (k - l - 1)
    let a_l1 := Finsupp.single m' (l + 1) + Finsupp.single m (k - (l + 1))
    have ha_l_deg : a_l.degree = u.degree := by
      simp only [u, a_l, map_add, Finsupp.degree_single]; omega
    have hb_l_deg : b_l.degree = a_l.degree := by
      simp only [a_l, b_l, map_add, Finsupp.degree_single]; omega
    have ha_l1_deg : a_l1.degree = b_l.degree := by
      simp only [b_l, a_l1, map_add, Finsupp.degree_single]; omega
    have hpred_a_l : lexPred a_l = b_l := by
      rw [lexPred_mul_pow (u₀ := Finsupp.single m' l) hm0
          (fun j hj ↦ Finsupp.single_eq_of_ne (lt_of_lt_of_le hm'm hj).ne') hk_sub]
      simp only [b_l, m', Finsupp.single_add]
    have hm_ne0 : m ≠ 0 := Fin.ne_of_gt (Fin.lt_def.mpr hm0)
    have ha_l_ne : a_l ≠ Finsupp.single 0 a_l.degree := fun h0 ↦ by
      have h := DFunLike.congr_fun h0 m
      simp only [a_l, Finsupp.add_apply, Finsupp.single_eq_of_ne hm'm.ne', Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne hm_ne0] at h
      omega
    have ha_l_ne0 : a_l ≠ 0 := fun h0 ↦ ha_l_ne (by simp [h0])
    have hlv_a_l : lastVarIdx a_l = m := le_antisymm
      (lastVarIdx_le_of_gt_eq_zero_zms ha_l_ne0 m fun j hj ↦ by
        simp [a_l, Finsupp.single_eq_of_ne (lt_trans hm'm hj).ne', Finsupp.single_eq_of_ne hj.ne'])
      (le_lastVarIdx_of_apply_pos (by simp [a_l]; omega))
    have hu_a_l : toLex u ≤ toLex a_l := by
      rcases Nat.eq_zero_or_pos l with rfl | hl_pos
      · simp [u, a_l]
      · exact toLex_single_le_add_single_zms hm'm hl_pos
    have ha_b_lex : toLex a_l ≤ toLex b_l := hpred_a_l ▸ (lt_lexPred ha_l_ne).le
    have hle_tail : toLex (Finsupp.single (Fin.last n) (k - l - 1)) ≤
        toLex (Finsupp.single m (k - l - 1)) := by
      rcases eq_or_lt_of_le (Fin.le_last m) with hm_last | hm_lt_last
      · rw [hm_last]
      · rcases Nat.eq_zero_or_pos (k - l - 1) with h0 | hpos
        · simp [h0]
        · exact (toLex_single_lt_single_zms hm_lt_last hpos).le
    have hb_a1_lex : toLex b_l ≤ toLex a_l1 := by
      dsimp only [b_l, a_l1]
      rw [show k - (l + 1) = k - l - 1 by omega,
        add_comm (Finsupp.single m' (l + 1)), add_comm (Finsupp.single m' (l + 1)),
        toLex_add_right_le_iff]
      exact hle_tail
    have hcost_ba : lexCost b_l a_l1 =
        lexCost (Finsupp.single (Fin.last n) (k - l - 1)) (Finsupp.single m (k - l - 1)) := by
      dsimp only [b_l, a_l1]
      rw [show k - (l + 1) = k - l - 1 by omega]
      exact lexCost_add_left_of_eq_prefix (m := m)
        (fun j hj ↦ Finsupp.single_eq_of_ne (lt_of_lt_of_le hm'm hj).ne')
        (fun i hi ↦ Finsupp.single_eq_of_ne (lt_of_lt_of_le hi (Fin.le_last m)).ne)
        (fun i hi ↦ Finsupp.single_eq_of_ne hi.ne)
        (by rw [Finsupp.degree_single, Finsupp.degree_single]) hle_tail
    change lexCost u a_l1 = _
    rw [lexCost_add_of_le ha_l_deg.symm (ha_l1_deg.trans hb_l_deg).symm hu_a_l
        (le_trans ha_b_lex hb_a1_lex),
      lexCost_add_of_le hb_l_deg.symm ha_l1_deg.symm ha_b_lex hb_a1_lex,
      ih hl_le, hcost_ba, ← hpred_a_l, lexCost_lexPred ha_l_ne, hlv_a_l, h_single (k - l - 1)]
    ext j
    simp only [Finsupp.add_apply, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply,
      sum_ite_eq', mem_Ioi]
    rcases lt_trichotomy j m with hjm | rfl | hmj
    · simp [hjm.ne', hjm.not_gt]
    · simp
    · simp only [hmj.ne, hmj, ↓reduceIte, zero_add]
      let r := j.val - m.val
      have hr_pos : 1 ≤ r := Nat.sub_pos_of_lt hmj
      let A := k - (l + 1) + r - 1
      have hA1 : A + 1 = k - l + r - 1 := by dsimp only [A]; omega
      have hA_eq : k - l - 1 + r - 1 = A := by dsimp only [A]; omega
      have hle_choose : Nat.choose (A + 1) (r + 1) ≤ Nat.choose (k + r - 1) (r + 1) :=
        Nat.choose_le_choose (r + 1) (by omega)
      have hpas : Nat.choose (A + 1) (r + 1) = Nat.choose A r + Nat.choose A (r + 1) := by
        rw [Nat.choose_succ_succ A r, add_comm]
      change (Nat.choose (k + r - 1) (r + 1) - Nat.choose (k - l + r - 1) (r + 1)) +
          Nat.choose (k - l - 1 + r - 1) r =
        Nat.choose (k + r - 1) (r + 1) - Nat.choose A (r + 1)
      rw [← hA1, hA_eq]; omega

/-- Exact path cost from `x_{n+1}^k` to `x_m^k` in `S_{n+1}` (`m : Fin (n + 1)`). -/
theorem lexCost_single_last_to_single {n : ℕ} (m : Fin (n + 1)) (k : ℕ) :
    lexCost (Finsupp.single (Fin.last n) k) (Finsupp.single m k) =
      ∑ j ∈ Finset.Ioi m,
        Finsupp.single j (Nat.choose (k + (j.val - m.val) - 1) (j.val - m.val)) := by
  suffices h : ∀ s : ℕ, ∀ m : Fin (n + 1), n - m.val = s → ∀ d : ℕ,
      lexCost (Finsupp.single (Fin.last n) d) (Finsupp.single m d) =
        ∑ j ∈ Finset.Ioi m,
          Finsupp.single j (Nat.choose (d + (j.val - m.val) - 1) (j.val - m.val)) from
    h (n - m.val) m rfl k
  intro s
  induction s with
  | zero =>
    intro m hm d
    have hm_last : m = Fin.last n := Fin.ext (by have := m.isLt; change m.val = n; omega)
    subst hm_last
    have hIoi : Finset.Ioi (Fin.last n) = ∅ := by ext x; simp [Fin.le_last x]
    simp [hIoi]
  | succ s ih =>
    intro m hm d
    have hm_lt : m.val < n := by omega
    let m₁ : Fin (n + 1) := ⟨m.val + 1, by omega⟩
    have hm₁_pos : 0 < m₁.val := by dsimp only [m₁]; omega
    have hm₁_pred : (⟨m₁.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) m₁.isLt⟩ :
        Fin (n + 1)) = m := Fin.ext (by dsimp only [m₁]; simp)
    have ih₁ := ih m₁ (by dsimp only [m₁]; omega)
    have hstep := lexCost_single_to_partial_step hm₁_pos ih₁ (le_refl d)
    rw [hm₁_pred, Nat.sub_self, Finsupp.single_zero, add_zero] at hstep
    have hmm₁ : m < m₁ := Fin.lt_def.mpr (by dsimp only [m₁]; omega)
    have hle1 : toLex (Finsupp.single (Fin.last n) d) ≤ toLex (Finsupp.single m₁ d) := by
      rcases eq_or_lt_of_le (Fin.le_last m₁) with hm_last | hm_lt_last
      · rw [hm_last]
      · rcases Nat.eq_zero_or_pos d with rfl | hd_pos
        · simp
        · exact (toLex_single_lt_single_zms hm_lt_last hd_pos).le
    have hle2 : toLex (Finsupp.single m₁ d) ≤ toLex (Finsupp.single m d) := by
      rcases Nat.eq_zero_or_pos d with rfl | hd_pos
      · simp
      · exact (toLex_single_lt_single_zms hmm₁ hd_pos).le
    rw [lexCost_add_of_le (by rw [Finsupp.degree_single, Finsupp.degree_single])
        (by rw [Finsupp.degree_single, Finsupp.degree_single]) hle1 hle2,
      ih₁ d, hstep]
    ext j
    simp only [Finsupp.add_apply, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply,
      sum_ite_eq', mem_Ioi]
    rcases lt_trichotomy j m₁ with hj1 | rfl | hj1
    · have hjm : ¬ m < j := fun h ↦ by
        have h1 : m.val < j.val := h; have h2 : j.val < m₁.val := hj1
        dsimp only [m₁] at h2; omega
      simp [hj1.not_gt, hj1.ne', hjm]
    · simp [hmm₁, show m₁.val - m.val = 1 by dsimp only [m₁]; omega]
    · have hmj : m < j := lt_trans hmm₁ hj1
      simp only [hj1, hj1.ne, hmj, ↓reduceIte, zero_add]
      let r := j.val - m₁.val
      have hr_pos : 1 ≤ r := Nat.sub_pos_of_lt hj1
      have hzero : Nat.choose (r - 1) (r + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have hjm_sub : j.val - m.val = r + 1 := by dsimp only [r, m₁]; omega
      have hpas : Nat.choose (d + r - 1) r + Nat.choose (d + r - 1) (r + 1) =
          Nat.choose (d + (r + 1) - 1) (r + 1) := by
        rw [show d + (r + 1) - 1 = (d + r - 1) + 1 by omega, Nat.choose_succ_succ (d + r - 1) r]
      change Nat.choose (d + r - 1) r +
          (Nat.choose (d + r - 1) (r + 1) - Nat.choose (r - 1) (r + 1)) =
        Nat.choose (d + (j.val - m.val) - 1) (j.val - m.val)
      rw [hzero, Nat.sub_zero, hjm_sub, hpas]

/-- **`Proposition \ref{partial}`** (`main.tex:808`): exact path cost of partial conversion from
`v x_m^k` to `v x_{m-1}^l x_m^{k-l}` when `v` involves only variables `< m` (`l ≤ k`). -/
theorem prop_partial {n : ℕ} (v : Fin (n + 1) →₀ ℕ) {m : Fin (n + 1)} (hm0 : 0 < m.val)
    (hv : ∀ j : Fin (n + 1), m ≤ j → v j = 0) {k l : ℕ} (hl : l ≤ k) :
    lexCost (v + Finsupp.single m k)
        (v + Finsupp.single ⟨m.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) m.isLt⟩ l +
          Finsupp.single m (k - l)) =
      Finsupp.single m l +
        ∑ j ∈ Finset.Ioi m,
          Finsupp.single j
            (Nat.choose (k + (j.val - m.val) - 1) (j.val - m.val + 1) -
              Nat.choose (k - l + (j.val - m.val) - 1) (j.val - m.val + 1)) := by
  rw [lexCost_add_left_partial v hm0 hv hl]
  exact lexCost_single_to_partial_step hm0 (lexCost_single_last_to_single m) hl

/-- If `lexCost v₂ v₁ = x_n^b`, then `b ≤ v₂ (Fin.last n)` and `v₁ = lexPred^[b] v₂`. -/
theorem lexCost_eq_single_last_le {n : ℕ} {v₂ v₁ : Fin (n + 1) →₀ ℕ} {b : ℕ}
    (hdeg : v₁.degree = v₂.degree) (hle : toLex v₂ ≤ toLex v₁)
    (hcost : lexCost v₂ v₁ = Finsupp.single (Fin.last n) b) :
    b ≤ v₂ (Fin.last n) ∧ v₁ = lexPred^[b] v₂ := by
  have hcard : #(lexInterval v₂ v₁) = b := by
    rw [← degree_lexCost, hcost, Finsupp.degree_single]
  refine ⟨?_, by rw [← hcard]; exact exists_iterate_lexPred_eq hdeg hle⟩
  cases n with
  | zero =>
    have heq : v₁ = v₂ := by
      have h1 := degree_eq_sum_univ_zms v₁
      have h2 := degree_eq_sum_univ_zms v₂
      rw [Fin.sum_univ_one] at h1 h2
      ext i; rw [Fin.eq_zero i]; omega
    rw [heq, lexCost_self] at hcost
    have hb : b = 0 := by simpa using congrArg (fun f : Fin 1 →₀ ℕ ↦ f 0) hcost.symm
    omega
  | succ n' =>
    by_contra hlt
    rw [not_le] at hlt
    let a := v₂ (Fin.last (n' + 1))
    have hcard_lt : #(lexInterval v₂ v₁) < #(lexUpperSeg v₂) := card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨lexInterval_subset_lexUpperSeg v₂ v₁, fun heq ↦ by
        have hvU : v₁ ∈ lexUpperSeg v₂ := mem_lexUpperSeg.mpr ⟨hdeg, hle⟩
        rw [← heq, mem_lexInterval] at hvU; exact hvU.2.2.false⟩)
    let w := lexPred^[a] v₂
    have hw_deg : w.degree = v₂.degree := degree_lexPred_iterate v₂ a
    have hw_card : #(lexInterval v₂ w) = a :=
      card_lexInterval_lexPred_iterate (lt_trans (hcard.symm ▸ hlt) hcard_lt)
    have hw_lt_v₁ : toLex w < toLex v₁ := by
      by_contra hw_ge; rw [not_lt] at hw_ge
      have hsub : lexInterval v₂ v₁ ⊆ lexInterval v₂ w := fun z hz ↦ by
        obtain ⟨hz1, hz2, hz3⟩ := mem_lexInterval.mp hz
        exact mem_lexInterval.mpr ⟨hz1, hz2, lt_of_lt_of_le hz3 hw_ge⟩
      have hle_card := card_le_card hsub
      change #(lexInterval v₂ v₁) ≤ #(lexInterval v₂ w) at hle_card
      rw [hcard, hw_card] at hle_card; omega
    have hw_mem : w ∈ lexInterval v₂ v₁ :=
      mem_lexInterval.mpr ⟨hw_deg, toLex_le_lexPred_iterate v₂ a, hw_lt_v₁⟩
    have hw_ne0 : w ≠ 0 := fun h0 ↦ by
      rw [h0, map_zero] at hw_deg
      have hv₁0 : v₁ = 0 := (Finsupp.degree_eq_zero_iff v₁).mp (hdeg.trans hw_deg.symm)
      rw [h0, hv₁0] at hw_lt_v₁; exact hw_lt_v₁.false
    have hw_snoc : w = finsuppSnoc (finsuppInit v₂ + Finsupp.single (Fin.last n') a) 0 := by
      have h := lexPred_iterate_finsuppSnoc (finsuppInit v₂) (le_refl a)
      rwa [show finsuppSnoc (finsuppInit v₂) a = v₂ from finsuppSnoc_init_last v₂,
        Nat.sub_self] at h
    have hw_last : w (Fin.last (n' + 1)) = 0 := by rw [hw_snoc, finsuppSnoc_last]
    have hlv_ne : lastVarIdx w ≠ Fin.last (n' + 1) := fun h ↦ by
      have hpos := apply_lastVarIdx_pos hw_ne0
      rw [h, hw_last] at hpos; exact Nat.lt_irrefl 0 hpos
    have hcost_pos : 0 < lexCost v₂ v₁ (lastVarIdx w) := by
      rw [lexCost_def, maxgenExp_apply, card_pos]
      exact ⟨w, mem_filter.mpr ⟨hw_mem, rfl⟩⟩
    rw [hcost, Finsupp.single_eq_of_ne hlv_ne] at hcost_pos
    exact Nat.lt_irrefl 0 hcost_pos

/-- Non-strict version of `Lemma \ref{power}` (`main.tex:825`): there exists `v₁ ≥_{lex} v₂` of
equal degree with `lexCost v₂ v₁ = x_{n+2}^b` iff `b ≤ v₂ (Fin.last (n + 1))`. -/
theorem lemma_power_le {n : ℕ} (v₂ : Fin (n + 2) →₀ ℕ) (b : ℕ) :
    (∃ v₁ : Fin (n + 2) →₀ ℕ,
      v₁.degree = v₂.degree ∧ toLex v₂ ≤ toLex v₁ ∧
        lexCost v₂ v₁ = Finsupp.single (Fin.last (n + 1)) b) ↔
      b ≤ v₂ (Fin.last (n + 1)) := by
  constructor
  · rintro ⟨v₁, hdeg, hle, hcost⟩
    exact (lexCost_eq_single_last_le hdeg hle hcost).1
  · intro hb
    let v₁ := finsuppSnoc (finsuppInit v₂ + Finsupp.single (Fin.last n) b)
      (v₂ (Fin.last (n + 1)) - b)
    have hv₁_iter : v₁ = lexPred^[b] v₂ := by
      have h := (lexPred_iterate_finsuppSnoc (finsuppInit v₂) hb).symm
      rwa [finsuppSnoc_init_last] at h
    have hcost : lexCost v₂ v₁ = Finsupp.single (Fin.last (n + 1)) b := by
      have h := lexCost_finsuppSnoc_single_last (finsuppInit v₂) hb
      rwa [finsuppSnoc_init_last] at h
    exact ⟨v₁, hv₁_iter ▸ degree_lexPred_iterate v₂ b,
      hv₁_iter ▸ toLex_le_lexPred_iterate v₂ b, hcost⟩

/-- **`Lemma \ref{power}`** (`main.tex:825`): for `v₂ ∈ S_{n+2}` (`n + 2 ≥ 2`), there exists
`v₁ >_{lex} v₂` of equal degree with `μ_{n+2}(v₂, v₁) = x_{n+2}^b` iff
`1 ≤ b ≤ deg_{x_{n+2}}(v₂)`. -/
theorem lemma_power {n : ℕ} (v₂ : Fin (n + 2) →₀ ℕ) (b : ℕ) :
    (∃ v₁ : Fin (n + 2) →₀ ℕ,
      v₁.degree = v₂.degree ∧ toLex v₂ < toLex v₁ ∧
        lexCost v₂ v₁ = Finsupp.single (Fin.last (n + 1)) b) ↔
      1 ≤ b ∧ b ≤ v₂ (Fin.last (n + 1)) := by
  constructor
  · rintro ⟨v₁, hdeg, hlt, hcost⟩
    have hcard : #(lexInterval v₂ v₁) = b := by
      rw [← degree_lexCost, hcost, Finsupp.degree_single]
    have hb_pos : 1 ≤ b := by
      rw [← hcard]; exact card_pos.mpr ⟨v₂, mem_lexInterval.mpr ⟨rfl, le_rfl, hlt⟩⟩
    exact ⟨hb_pos, (lexCost_eq_single_last_le hdeg hlt.le hcost).1⟩
  · rintro ⟨hb_pos, hb_le⟩
    obtain ⟨v₁, hdeg, hle, hcost⟩ := (lemma_power_le v₂ b).mpr hb_le
    have hne : v₂ ≠ v₁ := fun heq ↦ by
      rw [← heq, lexCost_self] at hcost
      have h := DFunLike.congr_fun hcost (Fin.last (n + 1))
      simp at h; omega
    exact ⟨v₁, hdeg, lt_of_le_of_ne hle fun h ↦ hne (ofLex.injective h), hcost⟩

end Papers.arxiv_2403_09497
