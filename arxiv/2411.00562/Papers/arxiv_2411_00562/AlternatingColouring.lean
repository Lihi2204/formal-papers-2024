module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Garbe, "An alternating colouring
   function on strings", arXiv:2411.00562 (v1), https://arxiv.org/abs/2411.00562. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00562.XiFunction
public import Papers.arxiv_2411_00562.PhiFunction
public import PaperLib.Dynamics.SymbolicDynamics.Cocycle
public import PaperLib.Dynamics.LinearDynamics.Defs

/-!
# Relations Between $\xi$ and $\phi$ and the Alternating Colouring Function $\psi$

Formalization of the structural identities relating the ternary string functions $\xi$ and $\phi$,
together with the alternating colouring function $\psi(w) = (\xi(w))^{\# w} \cdot \phi(w)$,
colourable binary strings, maximal $n$-colourable subshifts of finite type, non-vacuity for all
$n \ge 2$, sign alternation along colourable windows of one-sided infinite sequences, parity of
closed walks, and non-mixing of nonempty $n$-colourable shifts, corresponding to Sections 3 and 4
of Jonathan Garbe, *An alternating colouring function on strings* (`arXiv:2411.00562v1`).

## Main declarations

* `phi_eq_xi_of_middleInfix_eq_zero`, `phi_eq_zero_iff_even_and_xi_eq_zero`: equality
  $\phi(w) = \xi(w)$ when $\phi(m(w)) = \xi(m(w)) = 0$ (`2 ≤ w.length`), and the global vanishing
  characterization $\phi(w) = 0 \iff \mathrm{Even}\;(\# w) \land \xi(w) = 0$.
* `phi_leftPrefix_eq_phi_rightSuffix_iff`, `phi_leftPrefix_leftPrefix_eq_iff_odd`,
  `phi_infSlice_zero_eq_phi_infSlice_iff`: prefix/suffix, second-order prefix/suffix, and
  arbitrary-gap infinite-word slice equality criteria for $\phi$ across intermediate $\xi = 0$
  windows.
* `psi`, `psi_def`, `psi_nil`, `psi_singleton`, `psi_mem_three_values`, `abs_psi_le_one`,
  `psi_eq_neg_one_or_one_of_ne_zero`, `psi_table_le_three`: the alternating colouring function
  $\psi : \{0, 1\}^* \to \{-1, 0, 1\}$, range bounds, and values on strings of length at most `3`.
* `IsColourableWord`, `maxColourableShift`, `IsColourableShift`: colourable finite binary strings
  ($\psi(w) \ne 0$), the maximal $n$-colourable subshift of finite type on `ℕ → Bool` (`HasWindow`
  and `IsOfFiniteType`), and general $n$-colourable subshifts.
* `blockAltSeq`, `blockAltSeq_mem_maxColourableShift`, `maxColourableShift_nonempty`,
  `maxColourableShift_eq_bot_iff`: the periodic block-alternating witness
  $(\mathbf{0}^{n - 1} \mathbf{1}^{n - 1})^\infty$ establishing nonemptiness of
  `maxColourableShift n` for every $n \ge 2$ and emptiness iff $n < 2$.
* `psi_wordComp`, `psi_wordRev`, `psi_comp_wordRev`, `psi_eq_zero_iff_xi_eq_zero`,
  `isColourableWord_iff_xi_ne_zero`, `psi_eq_phi_of_even`: bitwise-complement and reversal
  symmetries, equivalence of colourability with $\xi(w) \ne 0$, and reduction $\psi(w) = \phi(w)$
  on even-length strings.
* `psi_infSlice_zero_ne_psi_infSlice`, `psi_leftPrefix_ne_psi_rightSuffix`,
  `nonColourableWindowCount`, `psi_infSlice_eq_neg_one_pow_mul`,
  `even_iff_even_nonColourableWindowCount`, `psi_infSlice_eq_of_isColourableShift`,
  `even_of_infSlice_eq_of_isColourableShift`: strict colour alternation across non-colourable gaps,
  prefix/suffix colour inequality, the $(-1)^{k - z}$ sign law, and even length of closed colourable
  walks.
* `not_isTopologicallyMixing_restrictShift_of_isColourableShift`,
  `not_isTopologicallyMixing_of_isColourableShift`: non-mixing of nonempty $n$-colourable subshifts
  for both discrete-map topological mixing (`Dynamics.IsTopologicallyMixing`) and additive-subshift
  topological mixing (`SymbolicDynamics.FullShift.Subshift.IsTopologicallyMixing`).

## Source correspondence

Corresponds to `chapters/content.tex`, Sections 3 and 4:
* Section 3 (*Relations between $\xi$ and $\phi$*, lines 1182–1444):
  - Lemma 3.0 (`\label{lemma:phimwximw0}`, lines 1184–1212):
    `phi_eq_xi_of_middleInfix_eq_zero`.
  - Theorem 3.1 (`\label{thrm:phi0xi0}`, lines 1214–1253):
    `phi_eq_zero_iff_even_and_xi_eq_zero`.
  - Corollary 3.2 (`\label{corll:philphir}`, lines 1255–1278):
    `phi_leftPrefix_eq_phi_rightSuffix_iff`.
  - Lemma 3.3 (`\label{lemma:phillphirr}`, lines 1284–1384):
    `phi_leftPrefix_leftPrefix_eq_iff_odd`.
  - Lemma 3.4 (`\label{lemma:philllphirrr}`, lines 1386–1440):
    `phi_infSlice_zero_eq_phi_infSlice_iff`.
* Section 4 (*The alternating colouring function $\psi$*, lines 1445–1838):
  - Definition (lines 1448–1460) and Table 2 (`\label{tab:psi}`, lines 1469–1490): `psi`,
    `IsColourableWord`, `maxColourableShift`, `IsColourableShift`, `psi_table_le_three`, together
    with non-vacuity witnesses `blockAltSeq`, `blockAltSeq_mem_maxColourableShift`,
    `maxColourableShift_nonempty`, and `maxColourableShift_eq_bot_iff`.
  - Lemma 4.0 (`\label{eq:psiCpsiR}`, lines 1525–1583): `psi_wordComp`, `psi_wordRev`,
    `psi_comp_wordRev`.
  - Lemma 4.1 (`\label{lemma:psi0xi0}`, lines 1585–1600):
    `psi_eq_zero_iff_xi_eq_zero`, `isColourableWord_iff_xi_ne_zero`,
    `isColourableWord_wordComp_iff`, `isColourableWord_wordRev_iff`.
  - Corollary 4.2 (`\label{eq:psiphi}`, lines 1605–1614): `psi_eq_phi_of_even`.
  - Theorem 4.3 (`\label{thrm:psilllpsirrr}`, lines 1616–1654):
    `psi_infSlice_zero_ne_psi_infSlice`.
  - Corollary 4.4 (`\label{corll:psilpsir}`, lines 1685–1691): `psi_leftPrefix_ne_psi_rightSuffix`.
  - Corollary 4.5 (`\label{corll:psialtersz}`, lines 1711–1759):
    `nonColourableWindowCount`, `psi_infSlice_eq_neg_one_pow_mul`.
  - Corollary 4.6 (lines 1761–1772): `even_iff_even_nonColourableWindowCount`.
  - Corollary 4.7 (`\label{corll:psialters}`, lines 1774–1785):
    `psi_infSlice_eq_of_isColourableShift`.
  - Corollary 4.8 (`\label{corll:closedeven}`, lines 1821–1826):
    `even_of_infSlice_eq_of_isColourableShift`.
  - Corollary 4.9 (lines 1832–1837):
    `not_isTopologicallyMixing_restrictShift_of_isColourableShift`,
    `not_isTopologicallyMixing_of_isColourableShift`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_00562

/-! ### 1. Section 3: Relations Between $\xi$ and $\phi$ -/

private theorem two_le_length_of_xi_ne_zero {w : List Bool} (hxi : xi w ≠ 0) : 2 ≤ w.length := by
  rcases w with _ | ⟨a, _ | ⟨_, _⟩⟩
  · exact (hxi xi_nil).elim
  · exact (hxi (xi_singleton a)).elim
  · simp

private theorem xi_left_eq_zero_of_posEvenAlt {u : List Bool}
    (hu : IsPosEvenAltZero u ∨ IsPosEvenAltOne u) : xi (leftPrefix u) = 0 := by
  have hz : ∀ v : List Bool, IsPosEvenAltZero v → xi (leftPrefix v) = 0 := fun v h0 ↦ by
    obtain ⟨hne, hev, heq⟩ := isPosEvenAltZero_iff.1 h0
    have hpos := List.length_pos_iff.2 hne
    have hodd : Odd (v.length - 1) := by rcases hev with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
    obtain ⟨n, rfl⟩ : ∃ n, v = altZero n := ⟨v.length, heq⟩
    rw [length_altZero] at hodd
    rw [leftPrefix_altZero]; exact xi_altZero_of_odd hodd
  rcases hu with h0 | h1
  · exact hz u h0
  · have hc := hz (wordComp u) (isPosEvenAltZero_wordComp_iff.2 h1)
    rw [leftPrefix_wordComp, xi_wordComp, neg_eq_zero] at hc; exact hc

private theorem xi_right_eq_zero_of_posEvenAlt {u : List Bool}
    (hu : IsPosEvenAltZero u ∨ IsPosEvenAltOne u) : xi (rightSuffix u) = 0 := by
  have hr := xi_left_eq_zero_of_posEvenAlt (u := wordRev u)
    (hu.elim (fun h ↦ .inr (isPosEvenAltOne_wordRev_iff.2 h))
      (fun h ↦ .inl (isPosEvenAltZero_wordRev_iff.2 h)))
  rw [leftPrefix_wordRev, xi_wordRev, neg_eq_zero] at hr; exact hr

private theorem not_posEvenAlt_of_four_le_of_xi_middleInfix_eq_zero {w : List Bool}
    (hw4 : 4 ≤ w.length) (hxi : xi (middleInfix w) = 0) :
    ¬ IsPosEvenAltZero w ∧ ¬ IsPosEvenAltOne w := by
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
  · obtain ⟨_, hev, heq⟩ := isPosEvenAltZero_iff.1 h0
    have hev2 : Even (w.length - 2) := by rcases hev with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
    obtain ⟨n, rfl⟩ : ∃ n, w = altZero n := ⟨w.length, heq⟩
    rw [length_altZero] at hw4 hev2
    rw [middleInfix_altZero, xi_altOne_of_even_pos hev2 (by omega)] at hxi; omega
  · obtain ⟨_, hev, heq⟩ := isPosEvenAltOne_iff.1 h1
    have hev2 : Even (w.length - 2) := by rcases hev with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
    obtain ⟨n, rfl⟩ : ∃ n, w = altOne n := ⟨w.length, heq⟩
    rw [length_altOne] at hw4 hev2
    rw [middleInfix_altOne, xi_altZero_of_even_pos hev2 (by omega)] at hxi; omega

/-- If a binary string `w` of length at least `2` satisfies `phi (middleInfix w) = 0` and
`xi (middleInfix w) = 0`, then `phi w = xi w`. -/
theorem phi_eq_xi_of_middleInfix_eq_zero {w : List Bool} (hw : 2 ≤ w.length)
    (hphi : phi (middleInfix w) = 0) (hxi : xi (middleInfix w) = 0) :
    phi w = xi w := by
  by_cases hw2 : w.length = 2
  · rcases w with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    · simp at hw2
    · simp at hw2
    · obtain ⟨_, _, _, hp00, hp01, hp10, hp11, _⟩ := table_phi
      obtain ⟨_, _, _, hx00, hx01, hx10, hx11, _⟩ := xi_table_le_three
      cases a <;> cases b <;> omega
    · simp at hw2
  · have hevM : Even (middleInfix w).length := even_length_of_phi_eq_zero hphi
    rw [length_middleInfix] at hevM
    have hevW : Even w.length := by rcases hevM with ⟨m, hm⟩; exact ⟨m + 1, by omega⟩
    have hw4 : 4 ≤ w.length := by rcases hevW with ⟨m, hm⟩; omega
    set n := w.length
    have hodd_pred : Odd (n - 1) := by rcases hevW with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
    by_cases halm : w ∈ almostConstWords
    · rw [mem_almostConstWords_iff_of_length_eq (k := n - 1) (by omega) (by omega)] at halm
      rcases halm with hw_eq | hw_eq | hw_eq | hw_eq
      · rw [hw_eq, phi_allZero_concat_true (by omega),
          show allZero (n - 1) ++ [true] = allZero (n - 1) ++ allOne 1 by
            rw [allOne_succ, allOne_zero],
          xi_allZero_append_allOne (by omega) le_rfl]
      · rw [hw_eq, phi_false_cons_allOne_of_odd hodd_pred,
          show false :: allOne (n - 1) = allZero 1 ++ allOne (n - 1) by
            rw [allZero_succ, allZero_zero]; rfl,
          xi_allZero_append_allOne le_rfl (by omega)]
      · rw [hw_eq, phi_true_cons_allZero_of_odd hodd_pred,
          show true :: allZero (n - 1) = allOne 1 ++ allZero (n - 1) by
            rw [allOne_succ, allOne_zero]; rfl,
          xi_allOne_append_allZero (by omega) le_rfl]
      · rw [hw_eq, phi_allOne_concat_false (by omega),
          show allOne (n - 1) ++ [false] = allOne (n - 1) ++ allZero 1 by
            rw [allZero_succ, allZero_zero],
          xi_allOne_append_allZero le_rfl (by omega)]
    · have hphi0 : phi w = 0 := by
        by_contra hne
        exact halm ((phi_ne_zero_iff_mem_almostConstWords hw hphi).1 hne)
      rw [hphi0]
      symm
      obtain ⟨hnot0, hnot1⟩ := not_posEvenAlt_of_four_le_of_xi_middleInfix_eq_zero hw4 hxi
      have hw_ne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
      have halm_iff := mem_almostConstWords_iff_of_length_eq (w := w) (k := n - 1)
        (by omega) (by omega)
      rcases xi_mem_three_values (leftPrefix w) with hl | hl | hl <;>
        rcases xi_mem_three_values (rightSuffix w) with hr | hr | hr
      · exfalso
        have hodd_n := ((xi_left_eq_neg_one_and_xi_right_eq_neg_one_iff hw4 rfl hxi).1 ⟨hl, hr⟩).2
        exact Nat.not_even_iff_odd.2 hodd_n hevW
      · exfalso
        have heq := (xi_left_eq_neg_one_and_xi_right_eq_zero_iff (by omega) rfl hxi).1 ⟨hl, hr⟩
        exact halm (halm_iff.2 (.inr (.inr (.inl heq))))
      · rw [xi_eq_sign_of_not_posEvenAlt hw_ne hnot0 hnot1, hl, hr]; simp
      · exfalso
        have heq := (xi_left_eq_zero_and_xi_right_eq_neg_one_iff (by omega) rfl hxi).1 ⟨hl, hr⟩
        exact halm (halm_iff.2 (.inr (.inr (.inr heq))))
      · rw [xi_eq_sign_of_not_posEvenAlt hw_ne hnot0 hnot1, hl, hr]; simp
      · exfalso
        have heq := (xi_left_eq_zero_and_xi_right_eq_one_iff (by omega) rfl hxi).1 ⟨hl, hr⟩
        exact halm (halm_iff.2 (.inl heq))
      · rw [xi_eq_sign_of_not_posEvenAlt hw_ne hnot0 hnot1, hl, hr]; simp
      · exfalso
        have heq := (xi_left_eq_one_and_xi_right_eq_zero_iff (by omega) rfl hxi).1 ⟨hl, hr⟩
        exact halm (halm_iff.2 (.inr (.inl heq)))
      · exfalso
        have hodd_n := ((xi_left_eq_one_and_xi_right_eq_one_iff hw4 rfl hxi).1 ⟨hl, hr⟩).2
        exact Nat.not_even_iff_odd.2 hodd_n hevW

/-- Global vanishing characterization relating `phi` and `xi`: for every binary string `w`,
`phi w = 0` holds if and only if `w.length` is even and `xi w = 0`. -/
theorem phi_eq_zero_iff_even_and_xi_eq_zero {w : List Bool} :
    phi w = 0 ↔ Even w.length ∧ xi w = 0 := by
  induction hlen : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    subst hlen
    rcases w with _ | ⟨a, _ | ⟨b, u⟩⟩
    · simp
    · refine ⟨fun h ↦ (phi_ne_zero_of_odd (by simp) h).elim, fun ⟨hev, _⟩ ↦ ?_⟩
      simp at hev
    · set v := a :: b :: u
      have hv : 2 ≤ v.length := by simp [v]
      have hm_lt : (middleInfix v).length < v.length := by rw [length_middleInfix]; omega
      refine ⟨fun hphi ↦ ?_, fun ⟨hev, hxi⟩ ↦ ?_⟩
      · have hev : Even v.length := even_length_of_phi_eq_zero hphi
        have hm_phi : phi (middleInfix v) = 0 := phi_middleInfix_eq_zero hv hphi
        have hm_xi : xi (middleInfix v) = 0 := ((ih _ hm_lt rfl).1 hm_phi).2
        have heq := phi_eq_xi_of_middleInfix_eq_zero hv hm_phi hm_xi
        exact ⟨hev, heq.symm.trans hphi⟩
      · have hm_xi : xi (middleInfix v) = 0 := xi_middleInfix_eq_zero hv hxi
        have hm_ev : Even (middleInfix v).length := by
          rw [length_middleInfix]; rcases hev with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
        have hm_phi : phi (middleInfix v) = 0 := (ih _ hm_lt rfl).2 ⟨hm_ev, hm_xi⟩
        exact (phi_eq_xi_of_middleInfix_eq_zero hv hm_phi hm_xi).trans hxi

private theorem phi_ne_zero_of_xi_ne_zero {w : List Bool} (hxi : xi w ≠ 0) : phi w ≠ 0 :=
  fun hphi ↦ hxi (phi_eq_zero_iff_even_and_xi_eq_zero.1 hphi).2

/-- For a nonempty binary string `w` with `xi (leftPrefix w) ≠ 0` and `xi (rightSuffix w) ≠ 0`,
`phi (leftPrefix w) = phi (rightSuffix w)` holds if and only if `w.length` is even and
`xi (leftPrefix w) ≠ xi (rightSuffix w)`. -/
theorem phi_leftPrefix_eq_phi_rightSuffix_iff {w : List Bool} (hw : w ≠ [])
    (hl : xi (leftPrefix w) ≠ 0) (hr : xi (rightSuffix w) ≠ 0) :
    phi (leftPrefix w) = phi (rightSuffix w) ↔
      Even w.length ∧ xi (leftPrefix w) ≠ xi (rightSuffix w) := by
  rw [← phi_eq_zero_iff_eq hw (phi_ne_zero_of_xi_ne_zero hl) (phi_ne_zero_of_xi_ne_zero hr),
    phi_eq_zero_iff_even_and_xi_eq_zero, xi_eq_zero_iff_ne hw hl hr]

/-- If `w` has length at least `2` with `xi (leftPrefix (leftPrefix w)) ≠ 0`,
`xi (rightSuffix (rightSuffix w)) ≠ 0`, and `xi (middleInfix w) = 0`, then
`phi (leftPrefix (leftPrefix w)) = phi (rightSuffix (rightSuffix w))` holds if and only if
`w.length` is odd. -/
theorem phi_leftPrefix_leftPrefix_eq_iff_odd {w : List Bool} (hw : 2 ≤ w.length)
    (hll : xi (leftPrefix (leftPrefix w)) ≠ 0)
    (hrr : xi (rightSuffix (rightSuffix w)) ≠ 0)
    (hm : xi (middleInfix w) = 0) :
    phi (leftPrefix (leftPrefix w)) = phi (rightSuffix (rightSuffix w)) ↔ Odd w.length := by
  have hll_len : 2 ≤ (leftPrefix (leftPrefix w)).length := two_le_length_of_xi_ne_zero hll
  rw [length_leftPrefix_leftPrefix] at hll_len
  have hw4 : 4 ≤ w.length := by omega
  have hw_ne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hl_ne : leftPrefix w ≠ [] := List.ne_nil_of_length_pos (by rw [length_leftPrefix]; omega)
  have hr_ne : rightSuffix w ≠ [] := List.ne_nil_of_length_pos (by rw [length_rightSuffix]; omega)
  have hl_not0 : ¬ IsPosEvenAltZero (leftPrefix w) :=
    fun h ↦ hll (xi_left_eq_zero_of_posEvenAlt (.inl h))
  have hl_not1 : ¬ IsPosEvenAltOne (leftPrefix w) :=
    fun h ↦ hll (xi_left_eq_zero_of_posEvenAlt (.inr h))
  have hr_not0 : ¬ IsPosEvenAltZero (rightSuffix w) :=
    fun h ↦ hrr (xi_right_eq_zero_of_posEvenAlt (.inl h))
  have hr_not1 : ¬ IsPosEvenAltOne (rightSuffix w) :=
    fun h ↦ hrr (xi_right_eq_zero_of_posEvenAlt (.inr h))
  have hxi_l : xi (leftPrefix w) = xi (leftPrefix (leftPrefix w)) := by
    rw [xi_eq_sign_of_not_posEvenAlt hl_ne hl_not0 hl_not1, rightSuffix_leftPrefix, hm, add_zero]
    rcases xi_mem_three_values (leftPrefix (leftPrefix w)) with h | h | h <;> [simp [h]; omega;
      simp [h]]
  have hxi_r : xi (rightSuffix w) = xi (rightSuffix (rightSuffix w)) := by
    rw [xi_eq_sign_of_not_posEvenAlt hr_ne hr_not0 hr_not1, ← middleInfix_def, hm, zero_add]
    rcases xi_mem_three_values (rightSuffix (rightSuffix w)) with h | h | h <;> [simp [h]; omega;
      simp [h]]
  have hl_xi_ne : xi (leftPrefix w) ≠ 0 := hxi_l ▸ hll
  have hr_xi_ne : xi (rightSuffix w) ≠ 0 := hxi_r ▸ hrr
  have hphi_l : phi (leftPrefix w) = -phi (leftPrefix (leftPrefix w)) :=
    phi_eq_neg_phi_leftPrefix hl_ne (phi_ne_zero_of_xi_ne_zero hl_xi_ne)
      (phi_ne_zero_of_xi_ne_zero hll)
  have hphi_r : phi (rightSuffix w) = phi (rightSuffix (rightSuffix w)) :=
    phi_eq_phi_rightSuffix hr_ne (phi_ne_zero_of_xi_ne_zero hr_xi_ne)
      (phi_ne_zero_of_xi_ne_zero hrr)
  have hll_ne_rr : xi (leftPrefix (leftPrefix w)) ≠ xi (rightSuffix (rightSuffix w)) :=
    fun heq ↦ xi_middleInfix_ne_zero hw heq hll hm
  have hphi_eq_iff : phi (leftPrefix (leftPrefix w)) = phi (rightSuffix (rightSuffix w)) ↔
      phi (leftPrefix w) ≠ phi (rightSuffix w) := by
    rw [hphi_l, hphi_r]
    rcases phi_eq_neg_one_or_one_of_ne_zero (phi_ne_zero_of_xi_ne_zero hll) with h1 | h1 <;>
      rcases phi_eq_neg_one_or_one_of_ne_zero (phi_ne_zero_of_xi_ne_zero hrr) with h2 | h2 <;>
      omega
  rw [hphi_eq_iff, not_iff_comm, phi_leftPrefix_eq_phi_rightSuffix_iff hw_ne
    hl_xi_ne hr_xi_ne, Nat.not_odd_iff_even, hxi_l, hxi_r]
  exact (and_iff_left hll_ne_rr).symm

/-! #### Helpers for Lemma 3.4: Multi-Step Zero-`xi` Core Classification and Slice Evaluation -/

private theorem eq_const_or_odd_alt_of_forall_xi_wordSlice_eq_zero :
    ∀ {m n : ℕ} {u : List Bool}, 1 ≤ m → 2 ≤ n → u.length = m + n →
      (∀ i ≤ m, xi (wordSlice u i (i + n)) = 0) →
      u = allZero (m + n) ∨ u = allOne (m + n) ∨
        (Odd n ∧ (u = altZero (m + n) ∨ u = altOne (m + n))) := by
  intro m
  induction m with
  | zero => intro _ _ hm; omega
  | succ k ih =>
    intro n u _ hn hlen hslice
    by_cases hk0 : k = 0
    · subst hk0
      simp only [Nat.zero_add] at hlen hslice ⊢
      have hu_ne : u ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hl0 : xi (leftPrefix u) = 0 := by
        rw [leftPrefix_eq_wordSlice, hlen, Nat.add_sub_cancel_left]
        simpa using hslice 0 (Nat.zero_le 1)
      have hr0 : xi (rightSuffix u) = 0 := by
        rw [rightSuffix_eq_wordSlice, hlen]
        exact hslice 1 le_rfl
      rcases xi_mem_three_values u with hxi | hxi | hxi
      · obtain ⟨_, hev, heq⟩ := isPosEvenAltOne_iff.1
          (isPosEvenAltOne_of_xi_leftPrefix_rightSuffix_eq_zero hu_ne hl0 hr0 hxi)
        rw [hlen] at hev heq
        have hodd_n : Odd n := by rcases hev with ⟨q, hq⟩; exact ⟨q - 1, by omega⟩
        exact .inr (.inr ⟨hodd_n, .inr heq⟩)
      · rcases isConstWord_iff.1
            (isConstWord_of_xi_leftPrefix_rightSuffix_eq_zero hu_ne hl0 hr0 hxi) with h0 | h1
        · rw [hlen] at h0; exact .inl h0
        · rw [hlen] at h1; exact .inr (.inl h1)
      · obtain ⟨_, hev, heq⟩ := isPosEvenAltZero_iff.1
          (isPosEvenAltZero_of_xi_leftPrefix_rightSuffix_eq_zero hu_ne hl0 hr0 hxi)
        rw [hlen] at hev heq
        have hodd_n : Odd n := by rcases hev with ⟨q, hq⟩; exact ⟨q - 1, by omega⟩
        exact .inr (.inr ⟨hodd_n, .inl heq⟩)
    · have hk1 : 1 ≤ k := by omega
      have hlen_l : (leftPrefix u).length = k + n := by rw [length_leftPrefix, hlen]; omega
      have hlen_r : (rightSuffix u).length = k + n := by rw [length_rightSuffix, hlen]; omega
      have hslice_l : ∀ i ≤ k, xi (wordSlice (leftPrefix u) i (i + n)) = 0 := fun i hi ↦ by
        rw [leftPrefix_eq_wordSlice, hlen, show k + 1 + n - 1 = k + n by omega,
          wordSlice_wordSlice u (by omega), Nat.zero_add, Nat.zero_add]
        exact hslice i (by omega)
      have hslice_r : ∀ i ≤ k, xi (wordSlice (rightSuffix u) i (i + n)) = 0 := fun i hi ↦ by
        rw [rightSuffix_eq_wordSlice, hlen, wordSlice_wordSlice u (by omega)]
        simpa only [Nat.add_assoc] using hslice (1 + i) (by omega)
      have hL := ih hk1 hn hlen_l hslice_l
      have hR := ih hk1 hn hlen_r hslice_r
      set L := k + n
      have hL_eq : k + 1 + n = L + 1 := by omega
      have hd2 : 2 ≤ L - 1 := by omega
      have hmid : rightSuffix (leftPrefix u) = leftPrefix (rightSuffix u) := by
        rw [rightSuffix_leftPrefix, ← middleInfix_def]
      rcases hL with hl0 | hl1 | ⟨hodd_n, hl_alt0 | hl_alt1⟩
      · left
        rw [hl0, rightSuffix_allZero] at hmid
        rcases hR with hr0 | hr1 | ⟨_, hr_alt0 | hr_alt1⟩
        · rw [hL_eq]
          exact eq_of_leftPrefix_eq_of_rightSuffix_eq (by omega)
            (by rw [hl0, leftPrefix_allZero, Nat.add_sub_cancel])
            (by rw [hr0, rightSuffix_allZero, Nat.add_sub_cancel])
        · rw [hr1, leftPrefix_allOne] at hmid
          exact (allZero_ne_allOne_of_pos (by omega) hmid).elim
        · rw [hr_alt0, leftPrefix_altZero] at hmid
          exact (allZero_ne_altZero_of_two_le hd2 hmid).elim
        · rw [hr_alt1, leftPrefix_altOne] at hmid
          exact (allZero_ne_altOne_of_pos (by omega) hmid).elim
      · right; left
        rw [hl1, rightSuffix_allOne] at hmid
        rcases hR with hr0 | hr1 | ⟨_, hr_alt0 | hr_alt1⟩
        · rw [hr0, leftPrefix_allZero] at hmid
          exact (allZero_ne_allOne_of_pos (by omega) hmid.symm).elim
        · rw [hL_eq]
          exact eq_of_leftPrefix_eq_of_rightSuffix_eq (by omega)
            (by rw [hl1, leftPrefix_allOne, Nat.add_sub_cancel])
            (by rw [hr1, rightSuffix_allOne, Nat.add_sub_cancel])
        · rw [hr_alt0, leftPrefix_altZero] at hmid
          exact (allOne_ne_altZero_of_pos (by omega) hmid).elim
        · rw [hr_alt1, leftPrefix_altOne] at hmid
          exact (allOne_ne_altOne_of_two_le hd2 hmid).elim
      · right; right
        refine ⟨hodd_n, ?_⟩
        rw [hl_alt0, rightSuffix_altZero] at hmid
        rcases hR with hr0 | hr1 | ⟨_, hr_alt0 | hr_alt1⟩
        · rw [hr0, leftPrefix_allZero] at hmid
          exact (allZero_ne_altOne_of_pos (by omega) hmid.symm).elim
        · rw [hr1, leftPrefix_allOne] at hmid
          exact (allOne_ne_altOne_of_two_le hd2 hmid.symm).elim
        · rw [hr_alt0, leftPrefix_altZero] at hmid
          exact (altZero_ne_altOne_of_pos (by omega) hmid.symm).elim
        · left
          rw [hL_eq]
          exact eq_of_leftPrefix_eq_of_rightSuffix_eq (by omega)
            (by rw [hl_alt0, leftPrefix_altZero, Nat.add_sub_cancel])
            (by rw [hr_alt1, rightSuffix_altZero, Nat.add_sub_cancel])
      · right; right
        refine ⟨hodd_n, ?_⟩
        rw [hl_alt1, rightSuffix_altOne] at hmid
        rcases hR with hr0 | hr1 | ⟨_, hr_alt0 | hr_alt1⟩
        · rw [hr0, leftPrefix_allZero] at hmid
          exact (allZero_ne_altZero_of_two_le hd2 hmid.symm).elim
        · rw [hr1, leftPrefix_allOne] at hmid
          exact (allOne_ne_altZero_of_pos (by omega) hmid.symm).elim
        · right
          rw [hL_eq]
          exact eq_of_leftPrefix_eq_of_rightSuffix_eq (by omega)
            (by rw [hl_alt1, leftPrefix_altOne, Nat.add_sub_cancel])
            (by rw [hr_alt0, rightSuffix_altOne, Nat.add_sub_cancel])
        · rw [hr_alt1, leftPrefix_altOne] at hmid
          exact (altZero_ne_altOne_of_pos (by omega) hmid).elim

private theorem take_allZero {m L : ℕ} (h : m ≤ L) : (allZero L).take m = allZero m :=
  List.ext_getElem (by simp [h]) fun _ _ _ ↦ by
    rw [List.getElem_take, getElem_allZero, getElem_allZero]

private theorem drop_allZero (d L : ℕ) : (allZero L).drop d = allZero (L - d) :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by
    rw [List.getElem_drop, getElem_allZero, getElem_allZero]

private theorem take_altZero {m L : ℕ} (h : m ≤ L) : (altZero L).take m = altZero m :=
  List.ext_getElem (by simp [h]) fun _ _ _ ↦ by
    rw [List.getElem_take, getElem_altZero, getElem_altZero]

private theorem drop_altZero_of_even {d L : ℕ} (hd : Even d) :
    (altZero L).drop d = altZero (L - d) :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by
    rw [List.getElem_drop, getElem_altZero, getElem_altZero]
    rcases hd with ⟨q, rfl⟩
    simp only [decide_eq_decide, Nat.odd_iff]; omega

private theorem drop_altZero_of_odd {d L : ℕ} (hd : Odd d) :
    (altZero L).drop d = altOne (L - d) :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by
    rw [List.getElem_drop, getElem_altZero, getElem_altOne]
    rcases hd with ⟨q, rfl⟩
    simp only [decide_eq_decide, Nat.odd_iff, Nat.even_iff]; omega

private theorem infSlice_comp_not (w : ℕ → Bool) (j n : ℕ) :
    InfiniteWord.infSlice (fun t ↦ !(w t)) j n = wordComp (InfiniteWord.infSlice w j n) :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by
    rw [InfiniteWord.getElem_infSlice, getElem_wordComp, InfiniteWord.getElem_infSlice]

private theorem infSlice_zero_eq_cons_take {k n : ℕ} (w : ℕ → Bool) (hk : 3 ≤ k) (hn : 2 ≤ n) :
    InfiniteWord.infSlice w 0 n = w 0 :: (InfiniteWord.infSlice w 1 (k + n - 2)).take (n - 1) := by
  refine List.ext_getElem (by simp; omega) fun i hi₁ hi₂ ↦ ?_
  rcases i with _ | j
  · simp [InfiniteWord.getElem_infSlice]
  · rw [InfiniteWord.getElem_infSlice, List.getElem_cons_succ, List.getElem_take,
      InfiniteWord.getElem_infSlice]
    simp only [Nat.zero_add, Nat.add_comm j 1]

private theorem infSlice_k_eq_drop_concat {k n : ℕ} (w : ℕ → Bool) (hk : 3 ≤ k) (hn : 2 ≤ n) :
    InfiniteWord.infSlice w k n =
      (InfiniteWord.infSlice w 1 (k + n - 2)).drop (k - 1) ++ [w (k + n - 1)] := by
  refine List.ext_getElem (by simp; omega) fun i hi₁ hi₂ ↦ ?_
  rw [InfiniteWord.length_infSlice] at hi₁
  rw [InfiniteWord.getElem_infSlice, List.getElem_append]
  split_ifs with hlt
  · rw [List.getElem_drop, InfiniteWord.getElem_infSlice]
    congr 1; omega
  · have hi_eq : i = n - 1 := by simp at hlt; omega
    simp [hi_eq]; congr 1; omega

private theorem wordSlice_infSlice_one {k n i : ℕ} (w : ℕ → Bool) (hk : 3 ≤ k)
    (hi : i ≤ k - 2) :
    wordSlice (InfiniteWord.infSlice w 1 (k + n - 2)) i (i + n) =
      InfiniteWord.infSlice w (1 + i) n := by
  refine List.ext_getElem (by simp; omega) fun j hj₁ hj₂ ↦ ?_
  rw [getElem_wordSlice, InfiniteWord.getElem_infSlice, InfiniteWord.getElem_infSlice,
    Nat.add_assoc]

private theorem phi_infSlice_iff_of_mid_allZero {k n : ℕ} {w : ℕ → Bool}
    (hk : 3 ≤ k) (hn : 2 ≤ n)
    (h0 : xi (InfiniteWord.infSlice w 0 n) ≠ 0)
    (hkn : xi (InfiniteWord.infSlice w k n) ≠ 0)
    (hmid : InfiniteWord.infSlice w 1 (k + n - 2) = allZero (k + n - 2)) :
    phi (InfiniteWord.infSlice w 0 n) = phi (InfiniteWord.infSlice w k n) ↔
      Odd n ∧ xi (InfiniteWord.infSlice w 0 n) ≠ xi (InfiniteWord.infSlice w k n) := by
  have hs0 : InfiniteWord.infSlice w 0 n = w 0 :: allZero (n - 1) := by
    rw [infSlice_zero_eq_cons_take w hk hn, hmid, take_allZero (by omega)]
  have hsk : InfiniteWord.infSlice w k n = allZero (n - 1) ++ [w (k + n - 1)] := by
    rw [infSlice_k_eq_drop_concat w hk hn, hmid, drop_allZero,
      show k + n - 2 - (k - 1) = n - 1 by omega]
  have hw0 : w 0 = true := by
    cases hb : w 0
    · exfalso; rw [hs0, hb, ← allZero_succ, xi_allZero] at h0; exact h0 rfl
    · rfl
  have hwk : w (k + n - 1) = true := by
    cases hb : w (k + n - 1)
    · exfalso; rw [hsk, hb, allZero_concat, xi_allZero] at hkn; exact hkn rfl
    · rfl
  rw [hs0, hw0, hsk, hwk, phi_true_cons_allZero (by omega), phi_allZero_concat_true (by omega),
    show true :: allZero (n - 1) = allOne 1 ++ allZero (n - 1) by
      rw [allOne_succ, allOne_zero]; rfl,
    xi_allOne_append_allZero (by omega) le_rfl,
    show allZero (n - 1) ++ [true] = allZero (n - 1) ++ allOne 1 by rw [allOne_succ, allOne_zero],
    xi_allZero_append_allOne (by omega) le_rfl]
  rcases Nat.even_or_odd n with hev | hodd
  · have hodd_pred : Odd (n - 1) := by rcases hev with ⟨q, hq⟩; exact ⟨q - 1, by omega⟩
    rw [Odd.neg_one_pow hodd_pred]; simp [Nat.not_odd_iff_even.2 hev]
  · have hev_pred : Even (n - 1) := by rcases hodd with ⟨q, hq⟩; exact ⟨q, by omega⟩
    rw [Even.neg_one_pow hev_pred]; simp [hodd]

private theorem phi_infSlice_iff_of_mid_altZero {k n : ℕ} {w : ℕ → Bool}
    (hk : 3 ≤ k) (hn_odd : Odd n)
    (h0 : xi (InfiniteWord.infSlice w 0 n) ≠ 0)
    (hkn : xi (InfiniteWord.infSlice w k n) ≠ 0)
    (hmid : InfiniteWord.infSlice w 1 (k + n - 2) = altZero (k + n - 2)) :
    phi (InfiniteWord.infSlice w 0 n) = phi (InfiniteWord.infSlice w k n) ↔
      Odd n ∧ xi (InfiniteWord.infSlice w 0 n) ≠ xi (InfiniteWord.infSlice w k n) := by
  have hn2 : 2 ≤ n := by
    have := two_le_length_of_xi_ne_zero h0
    rwa [InfiniteWord.length_infSlice] at this
  have hn3 : 3 ≤ n := by rcases hn_odd with ⟨q, hq⟩; omega
  have hev_pred : Even (n - 1) := by rcases hn_odd with ⟨q, hq⟩; exact ⟨q, by omega⟩
  have hs0 : InfiniteWord.infSlice w 0 n = w 0 :: altZero (n - 1) := by
    rw [infSlice_zero_eq_cons_take w hk hn2, hmid, take_altZero (by omega)]
  have hw0 : w 0 = false := by
    cases hb : w 0
    · rfl
    · exfalso
      rw [hs0, hb, xi_true_cons_altZero (by omega), ite_eq_left hev_pred] at h0
      exact h0 rfl
  rw [hs0, hw0, phi_false_cons_altZero (by omega), Even.neg_one_pow hev_pred,
    xi_false_cons_altZero (by omega)]
  rcases Nat.even_or_odd k with hev_k | hodd_k
  · have hodd_k1 : Odd (k - 1) := by rcases hev_k with ⟨q, hq⟩; exact ⟨q - 1, by omega⟩
    have hsk : InfiniteWord.infSlice w k n = altOne (n - 1) ++ [w (k + n - 1)] := by
      rw [infSlice_k_eq_drop_concat w hk hn2, hmid, drop_altZero_of_odd hodd_k1,
        show k + n - 2 - (k - 1) = n - 1 by omega]
    have hwk : w (k + n - 1) = false := by
      cases hb : w (k + n - 1)
      · rfl
      · exfalso
        rw [hsk, hb, xi_altOne_concat_true (by omega), ite_eq_left hev_pred] at hkn
        exact hkn rfl
    rw [hsk, hwk, phi_altOne_concat_false (by omega), Even.neg_one_pow hev_pred,
      xi_altOne_concat_false (by omega)]
    simp [hn_odd]
  · have hev_k1 : Even (k - 1) := by rcases hodd_k with ⟨q, hq⟩; exact ⟨q, by omega⟩
    have hsk : InfiniteWord.infSlice w k n = altZero (n - 1) ++ [w (k + n - 1)] := by
      rw [infSlice_k_eq_drop_concat w hk hn2, hmid, drop_altZero_of_even hev_k1,
        show k + n - 2 - (k - 1) = n - 1 by omega]
    have hwk : w (k + n - 1) = true := by
      cases hb : w (k + n - 1)
      · exfalso
        rw [hsk, hb, xi_altZero_concat_false (by omega), ite_eq_left hev_pred] at hkn
        exact hkn rfl
      · rfl
    rw [hsk, hwk, phi_altZero_concat_true (by omega), show n - 1 + 1 = n by omega,
      Odd.neg_one_pow hn_odd, xi_altZero_concat_true (by omega)]
    simp

/-- Let `1 ≤ k` and `w : ℕ → Bool` be an infinite binary sequence such that among the first `k + 1`
length-`n` windows `InfiniteWord.infSlice w j n` (`j ≤ k`), only `j = 0` and `j = k` have non-zero
`xi`. Then `phi (InfiniteWord.infSlice w 0 n) = phi (InfiniteWord.infSlice w k n)` holds if and
only if `n` is odd and `xi (InfiniteWord.infSlice w 0 n) ≠ xi (InfiniteWord.infSlice w k n)`. -/
theorem phi_infSlice_zero_eq_phi_infSlice_iff {k n : ℕ} {w : ℕ → Bool} (hk : 1 ≤ k)
    (hxi : ∀ j ≤ k, xi (InfiniteWord.infSlice w j n) ≠ 0 ↔ j = 0 ∨ j = k) :
    phi (InfiniteWord.infSlice w 0 n) = phi (InfiniteWord.infSlice w k n) ↔
      Odd n ∧ xi (InfiniteWord.infSlice w 0 n) ≠ xi (InfiniteWord.infSlice w k n) := by
  have h0 : xi (InfiniteWord.infSlice w 0 n) ≠ 0 := (hxi 0 (Nat.zero_le k)).2 (.inl rfl)
  have hkn : xi (InfiniteWord.infSlice w k n) ≠ 0 := (hxi k le_rfl).2 (.inr rfl)
  have hn2 : 2 ≤ n := by
    have := two_le_length_of_xi_ne_zero h0
    rwa [InfiniteWord.length_infSlice] at this
  by_cases hk1 : k = 1
  · subst hk1
    set v := InfiniteWord.infSlice w 0 (n + 1)
    have hv_ne : v ≠ [] := List.ne_nil_of_length_pos (by simp [v])
    have hl : leftPrefix v = InfiniteWord.infSlice w 0 n := leftPrefix_infSlice w 0 n
    have hr : rightSuffix v = InfiniteWord.infSlice w 1 n := rightSuffix_infSlice w 0 n
    rw [← hl, ← hr, phi_leftPrefix_eq_phi_rightSuffix_iff hv_ne (hl ▸ h0) (hr ▸ hkn),
      show v.length = n + 1 from InfiniteWord.length_infSlice w 0 (n + 1), Nat.even_add_one,
      Nat.not_even_iff_odd]
  · by_cases hk2 : k = 2
    · subst hk2
      set v := InfiniteWord.infSlice w 0 (n + 2)
      have hv2 : 2 ≤ v.length := by simp [v]
      have hll : leftPrefix (leftPrefix v) = InfiniteWord.infSlice w 0 n := by
        rw [leftPrefix_infSlice, leftPrefix_infSlice]
      have hrr : rightSuffix (rightSuffix v) = InfiniteWord.infSlice w 2 n := by
        rw [rightSuffix_infSlice, rightSuffix_infSlice]
      have hm : middleInfix v = InfiniteWord.infSlice w 1 n := middleInfix_infSlice w 0 n
      have hm0 : xi (middleInfix v) = 0 := by
        rw [hm]
        by_contra hne
        have := (hxi 1 (by omega)).1 hne
        omega
      have hne_xi : xi (leftPrefix (leftPrefix v)) ≠ xi (rightSuffix (rightSuffix v)) :=
        fun heq ↦ xi_middleInfix_ne_zero hv2 heq (hll ▸ h0) hm0
      rw [← hll, ← hrr, phi_leftPrefix_leftPrefix_eq_iff_odd hv2 (hll ▸ h0) (hrr ▸ hkn) hm0,
        show v.length = n + 2 from InfiniteWord.length_infSlice w 0 (n + 2),
        show Odd (n + 2) ↔ Odd n by simp [Nat.odd_iff]]
      exact (and_iff_left hne_xi).symm
    · have hk3 : 3 ≤ k := by omega
      set u := InfiniteWord.infSlice w 1 (k + n - 2)
      have hu_len : u.length = (k - 2) + n := by simp [u]; omega
      have hu_slice : ∀ i ≤ k - 2, xi (wordSlice u i (i + n)) = 0 := fun i hi ↦ by
        rw [wordSlice_infSlice_one w hk3 hi]
        by_contra hne
        have := (hxi (1 + i) (by omega)).1 hne
        omega
      rcases eq_const_or_odd_alt_of_forall_xi_wordSlice_eq_zero (m := k - 2) (by omega) hn2
          hu_len hu_slice with hu0 | hu1 | ⟨hodd_n, hu_alt0 | hu_alt1⟩
      · exact phi_infSlice_iff_of_mid_allZero hk3 hn2 h0 hkn
          (by simpa [u, show k - 2 + n = k + n - 2 by omega] using hu0)
      · have hc := phi_infSlice_iff_of_mid_allZero (w := fun t ↦ !(w t)) hk3 hn2
          (by rw [infSlice_comp_not, xi_wordComp, neg_ne_zero]; exact h0)
          (by rw [infSlice_comp_not, xi_wordComp, neg_ne_zero]; exact hkn)
          (by rw [infSlice_comp_not, show u = InfiniteWord.infSlice w 1 (k + n - 2) from rfl] at *
              rw [show k - 2 + n = k + n - 2 by omega] at hu1
              rw [hu1, wordComp_allOne])
        simpa only [infSlice_comp_not, phi_wordComp, xi_wordComp, neg_inj, ne_eq] using hc
      · exact phi_infSlice_iff_of_mid_altZero hk3 hodd_n h0 hkn
          (by simpa [u, show k - 2 + n = k + n - 2 by omega] using hu_alt0)
      · have hc := phi_infSlice_iff_of_mid_altZero (w := fun t ↦ !(w t)) hk3 hodd_n
          (by rw [infSlice_comp_not, xi_wordComp, neg_ne_zero]; exact h0)
          (by rw [infSlice_comp_not, xi_wordComp, neg_ne_zero]; exact hkn)
          (by rw [infSlice_comp_not, show u = InfiniteWord.infSlice w 1 (k + n - 2) from rfl] at *
              rw [show k - 2 + n = k + n - 2 by omega] at hu_alt1
              rw [hu_alt1, wordComp_altOne])
        simpa only [infSlice_comp_not, phi_wordComp, xi_wordComp, neg_inj, ne_eq] using hc

/-! ### 2. Section 4: The Alternating Colouring Function $\psi$ and Colourable Subshifts -/

/-- The alternating colouring function $\psi(w) = (\xi(w))^{\# w} \cdot \phi(w)$ mapping binary
strings into `{-1, 0, 1}`. -/
def psi (w : List Bool) : ℤ := xi w ^ w.length * phi w

/-- Definitional unfolding equation for `psi`. -/
theorem psi_def (w : List Bool) : psi w = xi w ^ w.length * phi w := rfl

@[simp, grind =] theorem psi_nil : psi [] = 0 := by simp [psi_def]

@[simp, grind =] theorem psi_singleton (a : Bool) : psi [a] = 0 := by simp [psi_def]

/-- For every binary string `w`, `psi w` belongs to `{-1, 0, 1}`. -/
theorem psi_mem_three_values (w : List Bool) : psi w = -1 ∨ psi w = 0 ∨ psi w = 1 := by
  rw [psi_def]
  rcases xi_mem_three_values w with hx | hx | hx
  · rw [hx]
    rcases Nat.even_or_odd w.length with hlen | hlen <;>
      rcases phi_mem_three_values w with hp | hp | hp
    · rw [Even.neg_one_pow hlen, hp]; exact .inl rfl
    · rw [Even.neg_one_pow hlen, hp]; exact .inr (.inl rfl)
    · rw [Even.neg_one_pow hlen, hp]; exact .inr (.inr rfl)
    · rw [Odd.neg_one_pow hlen, hp]; exact .inr (.inr rfl)
    · rw [Odd.neg_one_pow hlen, hp]; exact .inr (.inl rfl)
    · rw [Odd.neg_one_pow hlen, hp]; exact .inl rfl
  · by_cases hw : w = []
    · subst hw; simp
    · rw [hx, zero_pow (List.length_pos_iff.2 hw).ne', zero_mul]; exact .inr (.inl rfl)
  · rw [hx, one_pow, one_mul]; exact phi_mem_three_values w

/-- Pointwise bound `|psi w| ≤ 1` for every binary string `w`. -/
theorem abs_psi_le_one (w : List Bool) : |psi w| ≤ 1 := by
  rcases psi_mem_three_values w with h | h | h <;> simp [h]

/-- Any non-zero value of `psi w` is either `-1` or `1`. -/
theorem psi_eq_neg_one_or_one_of_ne_zero {w : List Bool} (h : psi w ≠ 0) :
    psi w = -1 ∨ psi w = 1 := by
  rcases psi_mem_three_values w with h' | h' | h'
  · exact .inl h'
  · exact (h h').elim
  · exact .inr h'

/-- Explicit values of `psi w` on all binary strings `w` of length at most `3`. -/
theorem psi_table_le_three :
    psi [] = 0 ∧
      psi [false] = 0 ∧ psi [true] = 0 ∧
      psi [false, false] = 0 ∧ psi [false, true] = 1 ∧
      psi [true, false] = -1 ∧ psi [true, true] = 0 ∧
      psi [false, false, false] = 0 ∧ psi [false, false, true] = 1 ∧
      psi [false, true, false] = 0 ∧ psi [false, true, true] = -1 ∧
      psi [true, false, false] = -1 ∧ psi [true, false, true] = 0 ∧
      psi [true, true, false] = 1 ∧ psi [true, true, true] = 0 := by
  obtain ⟨_, _, _, hx00, hx01, hx10, hx11, hx000, hx001, hx010, hx011, hx100, hx101, hx110,
    hx111⟩ := xi_table_le_three
  obtain ⟨_, _, _, hp00, hp01, hp10, hp11, hp000, hp001, hp010, hp011, hp100, hp101, hp110,
    hp111⟩ := table_phi
  simp only [psi_def, List.length_nil, List.length_cons, xi_nil, phi_nil, xi_singleton,
    phi_singleton_false, phi_singleton_true,
    hx00, hx01, hx10, hx11, hx000, hx001, hx010, hx011, hx100, hx101, hx110, hx111,
    hp00, hp01, hp10, hp11, hp000, hp001, hp010, hp011, hp100, hp101, hp110, hp111]
  decide

/-- A binary string `w` is *colourable* if `psi w ≠ 0`. -/
def IsColourableWord (w : List Bool) : Prop := psi w ≠ 0

/-- Definitional unfolding of `IsColourableWord`. -/
theorem isColourableWord_def (w : List Bool) : IsColourableWord w = (psi w ≠ 0) := rfl

@[grind =] theorem isColourableWord_iff {w : List Bool} : IsColourableWord w ↔ psi w ≠ 0 :=
  Iff.rfl

/-- Computable `Decidable` instance for `IsColourableWord`. -/
instance instDecidableIsColourableWord (w : List Bool) : Decidable (IsColourableWord w) :=
  inferInstanceAs (Decidable (psi w ≠ 0))

@[simp] theorem not_isColourableWord_nil : ¬ IsColourableWord [] := by
  simp [isColourableWord_iff]

@[simp] theorem not_isColourableWord_singleton (a : Bool) : ¬ IsColourableWord [a] := by
  simp [isColourableWord_iff]

/-- The *maximal $n$-colourable shift* on `{0, 1}^ℕ`, presented by forbidding all non-colourable
binary strings of length `n`. -/
def maxColourableShift (n : ℕ) : SymbolicDynamics.FullShift.Subshift Bool ℕ :=
  SymbolicDynamics.FullShift.Subshift.ofForbidden
    (wordPattern '' {w : List Bool | w.length = n ∧ ¬ IsColourableWord w})

/-- Definitional unfolding of `maxColourableShift`. -/
theorem maxColourableShift_def (n : ℕ) :
    maxColourableShift n =
      SymbolicDynamics.FullShift.Subshift.ofForbidden
        (wordPattern '' {w : List Bool | w.length = n ∧ ¬ IsColourableWord w}) := rfl

/-- An infinite binary sequence `u : ℕ → Bool` belongs to `maxColourableShift n` if and only if
every contiguous length-`n` window `InfiniteWord.infSlice u k n` is colourable. -/
@[simp, grind =] theorem mem_maxColourableShift_iff {n : ℕ} {u : ℕ → Bool} :
    u ∈ maxColourableShift n ↔
      ∀ k : ℕ, IsColourableWord (InfiniteWord.infSlice u k n) := by
  change u ∈ SymbolicDynamics.FullShift.forbidden
    (wordPattern '' {w : List Bool | w.length = n ∧ ¬ IsColourableWord w}) ↔ _
  rw [mem_forbidden_image_wordPattern_iff]
  refine ⟨fun h k ↦ ?_, fun h w ⟨hlen, hnot⟩ k heq ↦ ?_⟩
  · by_contra hnot
    exact h (InfiniteWord.infSlice u k n) ⟨InfiniteWord.length_infSlice u k n, hnot⟩ k
      (by rw [InfiniteWord.length_infSlice])
  · rw [hlen] at heq
    exact hnot (heq ▸ h k)

/-- `maxColourableShift n` admits the bounded window `Finset.range n`. -/
theorem maxColourableShift_hasWindow (n : ℕ) :
    (maxColourableShift n).HasWindow (Finset.range n) := by
  rw [SymbolicDynamics.FullShift.Subshift.hasWindow_iff]
  refine ⟨wordPattern '' {w : List Bool | w.length = n ∧ ¬ IsColourableWord w}, ?_, rfl⟩
  rintro _ ⟨w, ⟨hlen, _⟩, rfl⟩
  rw [wordPattern_support, hlen]

/-- For every `n : ℕ`, `maxColourableShift n` is a subshift of finite type. -/
theorem maxColourableShift_isOfFiniteType (n : ℕ) : (maxColourableShift n).IsOfFiniteType :=
  (maxColourableShift_hasWindow n).isOfFiniteType

/-- An additive subshift `X` of `{0, 1}^ℕ` is *$n$-colourable* if it is contained in
`maxColourableShift n`. -/
def IsColourableShift (n : ℕ) (X : SymbolicDynamics.FullShift.Subshift Bool ℕ) : Prop :=
  X ≤ maxColourableShift n

/-- Definitional unfolding of `IsColourableShift`. -/
theorem isColourableShift_def (n : ℕ) (X : SymbolicDynamics.FullShift.Subshift Bool ℕ) :
    IsColourableShift n X = (X ≤ maxColourableShift n) := rfl

@[simp, grind =] theorem isColourableShift_iff {n : ℕ}
    {X : SymbolicDynamics.FullShift.Subshift Bool ℕ} :
    IsColourableShift n X ↔ X ≤ maxColourableShift n := Iff.rfl

/-- `maxColourableShift n` is itself an $n$-colourable shift. -/
theorem isColourableShift_maxColourableShift (n : ℕ) :
    IsColourableShift n (maxColourableShift n) := le_rfl

/-- Every point `u` in an $n$-colourable shift `X` has only colourable length-`n` windows. -/
theorem isColourableWord_infSlice_of_isColourableShift {n : ℕ}
    {X : SymbolicDynamics.FullShift.Subshift Bool ℕ} (hX : IsColourableShift n X)
    {u : ℕ → Bool} (hu : u ∈ X) (k : ℕ) :
    IsColourableWord (InfiniteWord.infSlice u k n) :=
  mem_maxColourableShift_iff.1 (hX hu) k

/-! ### 3. Symmetries, Zero Criterion, Even-Length Reduction, and Non-Vacuity for All $n \ge 2$ -/

/-- Bitwise complement multiplies `psi w` by `(-1) ^ (w.length + 1)`. -/
@[simp, grind =] theorem psi_wordComp (w : List Bool) :
    psi (wordComp w) = (-1) ^ (w.length + 1) * psi w := by
  rw [psi_def, psi_def, length_wordComp, xi_wordComp, phi_wordComp]
  rcases Nat.even_or_odd w.length with h | h
  · rw [Even.neg_pow h, Odd.neg_one_pow h.add_one]; ring
  · rw [Odd.neg_pow h, Even.neg_one_pow h.add_one]; ring

/-- Reversal negates `psi` pointwise: `psi (wordRev w) = -psi w`. -/
@[simp, grind =] theorem psi_wordRev (w : List Bool) : psi (wordRev w) = -psi w := by
  rw [psi_def, psi_def, length_wordRev, xi_wordRev, phi_wordRev]
  rcases Nat.even_or_odd w.length with h | h
  · rw [Even.neg_pow h, Odd.neg_one_pow h.add_one]; ring
  · rw [Odd.neg_pow h, Even.neg_one_pow h.add_one]; ring

/-- Function-level reversal antisymmetry $\psi \circ R = -\psi$. -/
theorem psi_comp_wordRev : psi ∘ wordRev = -psi := funext psi_wordRev

/-- For every binary string `w`, `psi w = 0` holds if and only if `xi w = 0`. -/
theorem psi_eq_zero_iff_xi_eq_zero {w : List Bool} : psi w = 0 ↔ xi w = 0 := by
  by_cases hw : w = []
  · subst hw; simp
  · rw [psi_def, mul_eq_zero, pow_eq_zero_iff (List.length_pos_iff.2 hw).ne',
      phi_eq_zero_iff_even_and_xi_eq_zero]
    tauto

/-- A binary string `w` is colourable if and only if `xi w ≠ 0`. -/
theorem isColourableWord_iff_xi_ne_zero {w : List Bool} : IsColourableWord w ↔ xi w ≠ 0 := by
  rw [isColourableWord_iff, not_iff_not, psi_eq_zero_iff_xi_eq_zero]

/-- Bitwise complement preserves colourability in both directions. -/
@[simp, grind =] theorem isColourableWord_wordComp_iff {w : List Bool} :
    IsColourableWord (wordComp w) ↔ IsColourableWord w := by
  rw [isColourableWord_iff_xi_ne_zero, isColourableWord_iff_xi_ne_zero, xi_wordComp, neg_ne_zero]

/-- String reversal preserves colourability in both directions. -/
@[simp, grind =] theorem isColourableWord_wordRev_iff {w : List Bool} :
    IsColourableWord (wordRev w) ↔ IsColourableWord w := by
  rw [isColourableWord_iff_xi_ne_zero, isColourableWord_iff_xi_ne_zero, xi_wordRev, neg_ne_zero]

/-- On every even-length binary string `w`, `psi w = phi w`. -/
theorem psi_eq_phi_of_even {w : List Bool} (hw : Even w.length) : psi w = phi w := by
  rw [psi_def]
  rcases xi_mem_three_values w with hx | hx | hx
  · rw [hx, Even.neg_one_pow hw, one_mul]
  · have hp0 : phi w = 0 := phi_eq_zero_iff_even_and_xi_eq_zero.2 ⟨hw, hx⟩
    rw [hp0, mul_zero]
  · rw [hx, one_pow, one_mul]

private theorem psi_eq_xi_mul_phi_of_odd {w : List Bool} (hw : Odd w.length) :
    psi w = xi w * phi w := by
  rw [psi_def]
  rcases xi_mem_three_values w with hx | hx | hx
  · rw [hx, Odd.neg_one_pow hw]
  · rw [hx, zero_pow (Odd.pos hw).ne', zero_mul]
  · rw [hx, one_pow]

/-- The periodic block-alternating binary sequence $(\mathbf{0}^{n - 1} \mathbf{1}^{n - 1})^\infty$
with period `2 * (n - 1)`. -/
def blockAltSeq (n : ℕ) (t : ℕ) : Bool := decide (n - 1 ≤ t % (2 * (n - 1)))

/-- Definitional unfolding of `blockAltSeq`. -/
theorem blockAltSeq_def (n t : ℕ) : blockAltSeq n t = decide (n - 1 ≤ t % (2 * (n - 1))) := rfl

private theorem blockAltSeq_infSlice_decomp {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ n - 1 ∧
      (InfiniteWord.infSlice (blockAltSeq n) k n = allZero i ++ allOne (n - i) ∨
        InfiniteWord.infSlice (blockAltSeq n) k n = allOne i ++ allZero (n - i)) := by
  set m := n - 1
  have hm1 : 1 ≤ m := by omega
  have h2m_pos : 0 < 2 * m := by omega
  set r := k % (2 * m)
  have hr_lt : r < 2 * m := Nat.mod_lt k h2m_pos
  have hper : ∀ j : ℕ, blockAltSeq n (k + j) = blockAltSeq n (r + j) := fun j ↦ by
    change decide (m ≤ (k + j) % (2 * m)) = decide (m ≤ (r + j) % (2 * m))
    congr 2
    rw [Nat.add_mod, Nat.add_mod r j, Nat.mod_mod]
  by_cases hrm : r < m
  · refine ⟨m - r, by omega, by omega, .inl ?_⟩
    refine List.ext_getElem (by simp; omega) fun j hj₁ hj₂ ↦ ?_
    rw [InfiniteWord.length_infSlice] at hj₁
    rw [InfiniteWord.getElem_infSlice, hper, List.getElem_append]
    split_ifs with hlt
    · rw [length_allZero] at hlt
      rw [getElem_allZero, blockAltSeq, Nat.mod_eq_of_lt (by omega), decide_eq_false_iff_not]
      omega
    · rw [length_allZero] at hlt
      rw [getElem_allOne, blockAltSeq, Nat.mod_eq_of_lt (by omega), decide_eq_true_eq]
      omega
  · refine ⟨2 * m - r, by omega, by omega, .inr ?_⟩
    refine List.ext_getElem (by simp; omega) fun j hj₁ hj₂ ↦ ?_
    rw [InfiniteWord.length_infSlice] at hj₁
    rw [InfiniteWord.getElem_infSlice, hper, List.getElem_append]
    split_ifs with hlt
    · rw [length_allOne] at hlt
      rw [getElem_allOne, blockAltSeq, Nat.mod_eq_of_lt (by omega), decide_eq_true_eq]
      omega
    · rw [length_allOne] at hlt
      have hmod : (r + j) % (2 * m) = r + j - 2 * m := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [getElem_allZero, blockAltSeq, hmod, decide_eq_false_iff_not]
      omega

/-- For every `2 ≤ n`, the periodic sequence `blockAltSeq n` belongs to `maxColourableShift n`. -/
theorem blockAltSeq_mem_maxColourableShift {n : ℕ} (hn : 2 ≤ n) :
    blockAltSeq n ∈ maxColourableShift n := by
  rw [mem_maxColourableShift_iff]
  intro k
  rw [isColourableWord_iff_xi_ne_zero]
  obtain ⟨i, hi1, hi_le, h01 | h10⟩ := blockAltSeq_infSlice_decomp hn k
  · rw [h01, xi_allZero_append_allOne hi1 (by omega)]; decide
  · rw [h10, xi_allOne_append_allZero (by omega) hi1]; decide

/-- For every `2 ≤ n`, `maxColourableShift n` is nonempty. -/
theorem maxColourableShift_nonempty {n : ℕ} (hn : 2 ≤ n) :
    (maxColourableShift n : Set (ℕ → Bool)).Nonempty :=
  ⟨blockAltSeq n, blockAltSeq_mem_maxColourableShift hn⟩

/-- `maxColourableShift n` equals the empty subshift `⊥` if and only if `n < 2`. -/
theorem maxColourableShift_eq_bot_iff {n : ℕ} : maxColourableShift n = ⊥ ↔ n < 2 := by
  rw [← SymbolicDynamics.FullShift.Subshift.coe_eq_empty]
  refine ⟨fun hemp ↦ ?_, fun hlt ↦ Set.eq_empty_iff_forall_notMem.2 fun u hu ↦ ?_⟩
  · by_contra hge
    exact (maxColourableShift_nonempty (by omega)).ne_empty hemp
  · have h0 := mem_maxColourableShift_iff.1 hu 0
    rcases n with _ | _ | _
    · rw [InfiniteWord.infSlice_zero] at h0; exact not_isColourableWord_nil h0
    · rw [InfiniteWord.infSlice_one] at h0; exact not_isColourableWord_singleton (u 0) h0
    · omega

/-! ### 4. Colour Alternation, Window Counts, Closed Walks, and Non-Mixing -/

/-- If `1 ≤ k` and among the windows `InfiniteWord.infSlice w j n` for `j ≤ k` only `j = 0` and
`j = k` are colourable, then `psi (InfiniteWord.infSlice w 0 n) ≠
psi (InfiniteWord.infSlice w k n)`. -/
theorem psi_infSlice_zero_ne_psi_infSlice {k n : ℕ} {w : ℕ → Bool} (hk : 1 ≤ k)
    (hcol : ∀ j ≤ k, IsColourableWord (InfiniteWord.infSlice w j n) ↔ j = 0 ∨ j = k) :
    psi (InfiniteWord.infSlice w 0 n) ≠ psi (InfiniteWord.infSlice w k n) := by
  have hxi : ∀ j ≤ k, xi (InfiniteWord.infSlice w j n) ≠ 0 ↔ j = 0 ∨ j = k := fun j hj ↦ by
    rw [← isColourableWord_iff_xi_ne_zero, hcol j hj]
  have hphi_iff := phi_infSlice_zero_eq_phi_infSlice_iff hk hxi
  have h0_xi : xi (InfiniteWord.infSlice w 0 n) ≠ 0 := (hxi 0 (Nat.zero_le k)).2 (.inl rfl)
  have hk_xi : xi (InfiniteWord.infSlice w k n) ≠ 0 := (hxi k le_rfl).2 (.inr rfl)
  rcases Nat.even_or_odd n with hev | hodd
  · rw [psi_eq_phi_of_even (by simpa using hev), psi_eq_phi_of_even (by simpa using hev)]
    exact fun heq ↦ Nat.not_even_iff_odd.2 (hphi_iff.1 heq).1 hev
  · rw [psi_eq_xi_mul_phi_of_odd (by simpa using hodd),
      psi_eq_xi_mul_phi_of_odd (by simpa using hodd)]
    intro hmul
    have h0_phi : phi (InfiniteWord.infSlice w 0 n) ≠ 0 := phi_ne_zero_of_xi_ne_zero h0_xi
    have hk_phi : phi (InfiniteWord.infSlice w k n) ≠ 0 := phi_ne_zero_of_xi_ne_zero hk_xi
    by_cases hp : phi (InfiniteWord.infSlice w 0 n) = phi (InfiniteWord.infSlice w k n)
    · rw [hp] at hmul
      exact (hphi_iff.1 hp).2 (mul_right_cancel₀ hk_phi hmul)
    · have hp_neg : phi (InfiniteWord.infSlice w k n) = -phi (InfiniteWord.infSlice w 0 n) := by
        rcases phi_eq_neg_one_or_one_of_ne_zero h0_phi with h1 | h1 <;>
          rcases phi_eq_neg_one_or_one_of_ne_zero hk_phi with h2 | h2 <;> omega
      rw [hp_neg] at hmul
      have hx_neg : xi (InfiniteWord.infSlice w 0 n) = -xi (InfiniteWord.infSlice w k n) :=
        mul_right_cancel₀ h0_phi (by linarith)
      exact hp (hphi_iff.2 ⟨hodd, by omega⟩)

/-- For any nonempty binary string `w` whose `leftPrefix w` and `rightSuffix w` are both
colourable, `psi (leftPrefix w) ≠ psi (rightSuffix w)`. -/
theorem psi_leftPrefix_ne_psi_rightSuffix {w : List Bool} (hw : w ≠ [])
    (hl : IsColourableWord (leftPrefix w)) (hr : IsColourableWord (rightSuffix w)) :
    psi (leftPrefix w) ≠ psi (rightSuffix w) := by
  have hpos : 1 ≤ w.length := List.length_pos_iff.2 hw
  have hs0 : InfiniteWord.infSlice (extendWord w) 0 (w.length - 1) = leftPrefix w := by
    rw [infSlice_extendWord w (by omega), Nat.zero_add, ← leftPrefix_eq_wordSlice]
  have hs1 : InfiniteWord.infSlice (extendWord w) 1 (w.length - 1) = rightSuffix w := by
    rw [infSlice_extendWord w (by omega), show 1 + (w.length - 1) = w.length by omega,
      ← rightSuffix_eq_wordSlice]
  have hcol : ∀ j ≤ 1,
      IsColourableWord (InfiniteWord.infSlice (extendWord w) j (w.length - 1)) ↔
        j = 0 ∨ j = 1 := fun j hj ↦ by
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · simp [hs0, hl]
    · simp [hs1, hr]
  rw [← hs0, ← hs1]
  exact psi_infSlice_zero_ne_psi_infSlice le_rfl hcol

/-- Count $z = \#\{j < k \mid w_{[j, j + n)} \text{ is not colourable}\}$ of non-colourable
length-`n` windows among the first `k` positions of `w : ℕ → Bool`. -/
def nonColourableWindowCount (w : ℕ → Bool) (n k : ℕ) : ℕ :=
  ((Finset.range k).filter fun j ↦ ¬ IsColourableWord (InfiniteWord.infSlice w j n)).card

/-- Definitional unfolding of `nonColourableWindowCount`. -/
theorem nonColourableWindowCount_def (w : ℕ → Bool) (n k : ℕ) :
    nonColourableWindowCount w n k =
      ((Finset.range k).filter fun j ↦ ¬ IsColourableWord (InfiniteWord.infSlice w j n)).card :=
  rfl

@[simp, grind =] theorem nonColourableWindowCount_zero (w : ℕ → Bool) (n : ℕ) :
    nonColourableWindowCount w n 0 = 0 := rfl

/-- `nonColourableWindowCount w n k` is bounded above by `k`. -/
theorem nonColourableWindowCount_le (w : ℕ → Bool) (n k : ℕ) :
    nonColourableWindowCount w n k ≤ k :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_range k)

private theorem sub_nonColourableWindowCount_eq_card_colourable (w : ℕ → Bool) (n k : ℕ) :
    k - nonColourableWindowCount w n k =
      ((Finset.range k).filter fun j ↦ IsColourableWord (InfiniteWord.infSlice w j n)).card := by
  let P : ℕ → Prop := fun j ↦ IsColourableWord (InfiniteWord.infSlice w j n)
  have hdisj : Disjoint ((Finset.range k).filter P)
      ((Finset.range k).filter fun j ↦ ¬ P j) :=
    Finset.disjoint_filter.2 fun _ _ h₁ h₂ ↦ h₂ h₁
  have hunion : (Finset.range k).filter P ∪ ((Finset.range k).filter fun j ↦ ¬ P j) =
      Finset.range k := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases hj : P j <;> simp [hj]
  have hsum : ((Finset.range k).filter P).card + nonColourableWindowCount w n k = k := by
    rw [nonColourableWindowCount_def, ← Finset.card_union_of_disjoint hdisj, hunion,
      Finset.card_range]
  dsimp only [P] at hsum
  omega

/-- If `InfiniteWord.infSlice w 0 n` and `InfiniteWord.infSlice w k n` are colourable, then
`psi (InfiniteWord.infSlice w k n) = (-1) ^ (k - nonColourableWindowCount w n k) *
psi (InfiniteWord.infSlice w 0 n)`. -/
theorem psi_infSlice_eq_neg_one_pow_mul {k n : ℕ} {w : ℕ → Bool}
    (h0 : IsColourableWord (InfiniteWord.infSlice w 0 n))
    (hk : IsColourableWord (InfiniteWord.infSlice w k n)) :
    psi (InfiniteWord.infSlice w k n) =
      (-1) ^ (k - nonColourableWindowCount w n k) * psi (InfiniteWord.infSlice w 0 n) := by
  induction k using Nat.strong_induction_on with
  | _ K ih =>
    by_cases hK0 : K = 0
    · subst hK0; simp
    · let S := (Finset.range K).filter fun j ↦ IsColourableWord (InfiniteWord.infSlice w j n)
      have h0S : 0 ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), h0⟩
      set m := S.max' ⟨0, h0S⟩
      have hmS : m ∈ S := Finset.max'_mem S ⟨0, h0S⟩
      obtain ⟨hm_lt, hm_col⟩ := Finset.mem_filter.1 hmS
      rw [Finset.mem_range] at hm_lt
      have hshift_slice : ∀ d : ℕ,
          InfiniteWord.infSlice (fun t ↦ w (m + t)) d n = InfiniteWord.infSlice w (m + d) n :=
        fun d ↦ List.ext_getElem (by simp) fun i _ _ ↦ by
          simp only [InfiniteWord.getElem_infSlice, Nat.add_assoc]
      have hgap : ∀ d ≤ K - m,
          IsColourableWord (InfiniteWord.infSlice (fun t ↦ w (m + t)) d n) ↔
            d = 0 ∨ d = K - m := fun d hd ↦ by
        rw [hshift_slice]
        refine ⟨fun hcol_d ↦ ?_, ?_⟩
        · by_contra hnot
          have hltK : m + d < K := by omega
          have hgt_m : m < m + d := by omega
          have hmem : m + d ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 hltK, hcol_d⟩
          have hle_m : m + d ≤ m := Finset.le_max' S (m + d) hmem
          omega
        · rintro (rfl | rfl)
          · simpa using hm_col
          · simpa [show m + (K - m) = K by omega] using hk
      have hne_psi := psi_infSlice_zero_ne_psi_infSlice (k := K - m) (by omega) hgap
      rw [hshift_slice 0, Nat.add_zero, hshift_slice (K - m),
        show m + (K - m) = K by omega] at hne_psi
      have hpsi_neg : psi (InfiniteWord.infSlice w K n) = -psi (InfiniteWord.infSlice w m n) := by
        rcases psi_eq_neg_one_or_one_of_ne_zero (isColourableWord_iff.1 hm_col) with h1 | h1 <;>
          rcases psi_eq_neg_one_or_one_of_ne_zero (isColourableWord_iff.1 hk) with h2 | h2 <;>
          omega
      have hS_eq : S = insert m
          ((Finset.range m).filter fun j ↦ IsColourableWord (InfiniteWord.infSlice w j n)) := by
        ext j
        simp only [S, Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
        refine ⟨fun ⟨hjK, hj_col⟩ ↦ ?_, ?_⟩
        · have hj_le : j ≤ m := Finset.le_max' S j (Finset.mem_filter.2
            ⟨Finset.mem_range.2 hjK, hj_col⟩)
          rcases eq_or_lt_of_le hj_le with rfl | hlt
          · exact .inl rfl
          · exact .inr ⟨hlt, hj_col⟩
        · rintro (rfl | ⟨hjm, hj_col⟩)
          · exact ⟨hm_lt, hm_col⟩
          · exact ⟨by omega, hj_col⟩
      have hm_notMem : m ∉ (Finset.range m).filter
          fun j ↦ IsColourableWord (InfiniteWord.infSlice w j n) := by simp
      have hcard : K - nonColourableWindowCount w n K =
          (m - nonColourableWindowCount w n m) + 1 := by
        rw [sub_nonColourableWindowCount_eq_card_colourable,
          sub_nonColourableWindowCount_eq_card_colourable]
        change S.card = _
        rw [hS_eq, Finset.card_insert_of_notMem hm_notMem]
      rw [hpsi_neg, ih m hm_lt hm_col, hcard, pow_succ]
      ring

/-- When `InfiniteWord.infSlice w 0 n` and `InfiniteWord.infSlice w k n` are colourable and have
the same `psi` value, `k` is even if and only if `nonColourableWindowCount w n k` is even. -/
theorem even_iff_even_nonColourableWindowCount {k n : ℕ} {w : ℕ → Bool}
    (h0 : IsColourableWord (InfiniteWord.infSlice w 0 n))
    (hk : IsColourableWord (InfiniteWord.infSlice w k n))
    (heq : psi (InfiniteWord.infSlice w 0 n) = psi (InfiniteWord.infSlice w k n)) :
    Even k ↔ Even (nonColourableWindowCount w n k) := by
  have hpow := psi_infSlice_eq_neg_one_pow_mul h0 hk
  rw [← heq] at hpow
  have h0_ne : psi (InfiniteWord.infSlice w 0 n) ≠ 0 := isColourableWord_iff.1 h0
  have h1 : (-1 : ℤ) ^ (k - nonColourableWindowCount w n k) = 1 :=
    mul_right_cancel₀ h0_ne (by linarith)
  have hev_sub : Even (k - nonColourableWindowCount w n k) := by
    by_contra hnot
    rw [Nat.not_even_iff_odd] at hnot
    rw [Odd.neg_one_pow hnot] at h1
    omega
  have hle := nonColourableWindowCount_le w n k
  rcases hev_sub with ⟨q, hq⟩
  simp only [Nat.even_iff]; omega

/-- For any point `w` in an $n$-colourable shift `X`, the colour alternates at every step:
`psi (InfiniteWord.infSlice w k n) = (-1) ^ k * psi (InfiniteWord.infSlice w 0 n)`. -/
theorem psi_infSlice_eq_of_isColourableShift {n : ℕ}
    {X : SymbolicDynamics.FullShift.Subshift Bool ℕ} (hX : IsColourableShift n X)
    {w : ℕ → Bool} (hw : w ∈ X) (k : ℕ) :
    psi (InfiniteWord.infSlice w k n) = (-1) ^ k * psi (InfiniteWord.infSlice w 0 n) := by
  have hz : nonColourableWindowCount w n k = 0 := by
    rw [nonColourableWindowCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _
    exact not_not.2 (isColourableWord_infSlice_of_isColourableShift hX hw j)
  have h := psi_infSlice_eq_neg_one_pow_mul
    (isColourableWord_infSlice_of_isColourableShift hX hw 0)
    (isColourableWord_infSlice_of_isColourableShift hX hw k)
  rwa [hz, Nat.sub_zero] at h

/-- Any closed walk `InfiniteWord.infSlice w 0 n = InfiniteWord.infSlice w k n` along a point `w`
in an $n$-colourable shift `X` has even length `k`. -/
theorem even_of_infSlice_eq_of_isColourableShift {k n : ℕ}
    {X : SymbolicDynamics.FullShift.Subshift Bool ℕ} (hX : IsColourableShift n X)
    {w : ℕ → Bool} (hw : w ∈ X)
    (heq : InfiniteWord.infSlice w 0 n = InfiniteWord.infSlice w k n) :
    Even k := by
  have h := psi_infSlice_eq_of_isColourableShift hX hw k
  rw [← heq] at h
  have h0_ne : psi (InfiniteWord.infSlice w 0 n) ≠ 0 :=
    isColourableWord_iff.1 (isColourableWord_infSlice_of_isColourableShift hX hw 0)
  have h1 : (-1 : ℤ) ^ k = 1 := mul_right_cancel₀ h0_ne (by linarith)
  by_contra hnot
  rw [Nat.not_even_iff_odd] at hnot
  rw [Odd.neg_one_pow hnot] at h1
  omega

private theorem iterate_restrictShift_one (X : SymbolicDynamics.FullShift.Subshift Bool ℕ)
    (k : ℕ) (x : X) : (X.restrictShift 1)^[k] x = X.restrictShift k x := by
  induction k with
  | zero => exact (X.restrictShift_zero x).symm
  | succ m ih => rw [Function.iterate_succ_apply', ih, ← X.restrictShift_add m 1 x]

private theorem infSlice_zero_eq_infSlice_of_cylinder_agree {z w₀ : ℕ → Bool} {k n : ℕ}
    (hz₀ : ∀ i ∈ Finset.range n, z i = w₀ i)
    (hzk : ∀ i ∈ Finset.range n, SymbolicDynamics.FullShift.shift k z i = w₀ i) :
    InfiniteWord.infSlice z 0 n = InfiniteWord.infSlice z k n := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  rw [InfiniteWord.length_infSlice] at hi₁
  have hmem : i ∈ Finset.range n := Finset.mem_range.2 hi₁
  rw [InfiniteWord.getElem_infSlice, InfiniteWord.getElem_infSlice, Nat.zero_add, hz₀ i hmem,
    ← hzk i hmem, SymbolicDynamics.FullShift.shift_apply]

/-- Every nonempty $n$-colourable subshift `X` fails to be topologically mixing under its unit
shift map `X.restrictShift 1` (`Dynamics.IsTopologicallyMixing`). -/
theorem not_isTopologicallyMixing_restrictShift_of_isColourableShift {n : ℕ}
    {X : SymbolicDynamics.FullShift.Subshift Bool ℕ} (hX : IsColourableShift n X)
    (hne : (X : Set (ℕ → Bool)).Nonempty) :
    ¬ Dynamics.IsTopologicallyMixing (X.restrictShift 1) := by
  intro hmix
  obtain ⟨w₀, hw₀⟩ := hne
  let U : Set X := Subtype.val ⁻¹' SymbolicDynamics.FullShift.cylinder (Finset.range n) w₀
  have hU_open : IsOpen U :=
    (SymbolicDynamics.FullShift.isOpen_cylinder (Finset.range n) w₀).preimage
      continuous_subtype_val
  have hU_ne : U.Nonempty := ⟨⟨w₀, hw₀⟩, fun _ _ ↦ rfl⟩
  obtain ⟨N, hN⟩ := Dynamics.isTopologicallyMixing_iff_preimage.1 hmix U U
    hU_open hU_ne hU_open hU_ne
  obtain ⟨z, hzU, hzkU⟩ := hN (2 * N + 1) (by omega)
  change (X.restrictShift 1)^[2 * N + 1] z ∈ U at hzkU
  rw [iterate_restrictShift_one] at hzkU
  have heq := infSlice_zero_eq_infSlice_of_cylinder_agree
    (fun i hi ↦ hzU i hi) (fun i hi ↦ hzkU i hi)
  have hev := even_of_infSlice_eq_of_isColourableShift hX z.2 heq
  exact Nat.not_even_iff_odd.2 ⟨N, rfl⟩ hev

/-- No $n$-colourable subshift `X` is topologically mixing as an additive subshift
(`SymbolicDynamics.FullShift.Subshift.IsTopologicallyMixing`). -/
theorem not_isTopologicallyMixing_of_isColourableShift {n : ℕ}
    {X : SymbolicDynamics.FullShift.Subshift Bool ℕ} (hX : IsColourableShift n X) :
    ¬ X.IsTopologicallyMixing := by
  intro hmix
  obtain ⟨⟨w₀, hw₀⟩, hcyl⟩ :=
    (SymbolicDynamics.FullShift.Subshift.isTopologicallyMixing_iff_cylinder X).1 hmix
  obtain ⟨F, hF⟩ := hcyl (Finset.range n) (Finset.range n) w₀ hw₀ w₀ hw₀
  set k := 2 * F.sup id + 1
  have hk_notMem : k ∉ F := fun hkF ↦ by
    have hle : k ≤ F.sup id := Finset.le_sup (f := id) hkF
    omega
  obtain ⟨z, hzX, hz₁, hz₂⟩ := hF k hk_notMem
  have hev := even_of_infSlice_eq_of_isColourableShift hX hzX
    (infSlice_zero_eq_infSlice_of_cylinder_agree hz₁ hz₂)
  exact Nat.not_even_iff_odd.2 ⟨F.sup id, rfl⟩ hev

end Papers.arxiv_2411_00562
