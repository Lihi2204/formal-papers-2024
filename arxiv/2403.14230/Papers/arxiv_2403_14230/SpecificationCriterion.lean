module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mai Oguchi, Mao Shinoda, "Hausdorff
   dimension of the parameters for $(\alpha,\beta)$-transformations with the specification
   property", arXiv:2403.14230 (v1), https://arxiv.org/abs/2403.14230. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_14230.AlphaBetaShift

/-!
# Endpoint Match-Length Criterion for Specification of $(\alpha,\beta)$-Shifts

This module formalizes the characterization of Bowen's specification property for
$(\alpha,\beta)$-shifts $\Sigma_{\alpha,\beta}$ ($0 \le \alpha < 1$, $\beta > 2$) under standard
Lean axioms in terms of the boundedness of the prefix match-length sets
$D(\underline{u}^{\alpha,\beta})$ and $D(\underline{v}^{\alpha,\beta})$ between the lower and
upper endpoint expansions.

## Main declarations

* `Papers.arxiv_2403_14230.upperMatchLengths` and
  `Papers.arxiv_2403_14230.lowerMatchLengths`: the match-length sets
  $D(\underline{u}^{\alpha,\beta})$ and $D(\underline{v}^{\alpha,\beta})$ recording positive prefix
  agreement lengths between $\underline{v}^{\alpha,\beta}$ and shifted iterates of
  $\underline{u}^{\alpha,\beta}$, and symmetrically between $\underline{u}^{\alpha,\beta}$ and
  shifted iterates of $\underline{v}^{\alpha,\beta}$, together with downward-closure lemmas,
  `BddAbove` invariance under including `0`-indexed prefixes/shifts, and empty-set criteria.
* `Papers.arxiv_2403_14230.hasSubshiftSpecification_alphaBetaShift_iff`: for $0 \le \alpha < 1$
  and $\beta > 2$, $\Sigma_{\alpha,\beta}$ satisfies `HasSubshiftSpecification` if and only if both
  `upperMatchLengths α β` and `lowerMatchLengths α β` are bounded above.
* `Papers.arxiv_2403_14230.hasSubshiftSpecification_alphaBetaShift_of_eq_empty` and
  `Papers.arxiv_2403_14230.hasSubshiftSpecification_alphaBetaShift_one_third_three`: the
  empty-match-set specification corollary and a concrete interior-parameter witness
  $(\alpha, \beta) = (1/3, 3)$.

## Source correspondence

* `240321alpha_beta_Hausdorff.tex` (`arXiv:2403.14230v1`):
  - Section 2.2 (lines 305–310): $D(\underline{u}^{\alpha,\beta})$ (`upperMatchLengths`) and
    $D(\underline{v}^{\alpha,\beta})$ (`lowerMatchLengths`).
  - Section 2.2, Theorem 2.2 (`\label{specification}`, lines 312–316):
    `hasSubshiftSpecification_alphaBetaShift_iff`.
  - Section 3 (lines 391–393): `upperMatchLengths_eq_empty_of_forall_ne`,
    `lowerMatchLengths_eq_empty_of_forall_ne`, and
    `hasSubshiftSpecification_alphaBetaShift_of_eq_empty`.

## Formalization Notes

None.
-/

public section

open Filter Function Set SymbolicDynamics.FullShift Topology

namespace Papers.arxiv_2403_14230

/-! ### Endpoint match-length sets -/

section MatchLengthSets
variable {α β : ℝ}

/-- The match-length set $D(\underline{u}^{\alpha,\beta}) = \{n \ge 1 : \exists j \ge 1,\
\forall r \le n,\ v_r^{\alpha,\beta} = u_{j+r}^{\alpha,\beta}\}$ recording lengths of initial
blocks of the upper expansion $\underline{v}^{\alpha,\beta}$ occurring at positive shift positions
in the lower expansion $\underline{u}^{\alpha,\beta}$. -/
def upperMatchLengths (α β : ℝ) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ ∃ j : ℕ, 1 ≤ j ∧
    ∀ r : ℕ, r ≤ n → upperExpansion α β r = lowerExpansion α β (j + r)}
theorem upperMatchLengths_def (α β : ℝ) :
    upperMatchLengths α β =
      {n : ℕ | 1 ≤ n ∧ ∃ j : ℕ, 1 ≤ j ∧
        ∀ r : ℕ, r ≤ n → upperExpansion α β r = lowerExpansion α β (j + r)} := by rfl
@[simp, grind =] theorem mem_upperMatchLengths_iff {n : ℕ} :
    n ∈ upperMatchLengths α β ↔
      1 ≤ n ∧ ∃ j : ℕ, 1 ≤ j ∧
        ∀ r : ℕ, r ≤ n → upperExpansion α β r = lowerExpansion α β (j + r) := by rfl

/-- The match-length set $D(\underline{v}^{\alpha,\beta}) = \{n \ge 1 : \exists j \ge 1,\
\forall r \le n,\ u_r^{\alpha,\beta} = v_{j+r}^{\alpha,\beta}\}$ recording lengths of initial
blocks of the lower expansion $\underline{u}^{\alpha,\beta}$ occurring at positive shift positions
in the upper expansion $\underline{v}^{\alpha,\beta}$. -/
def lowerMatchLengths (α β : ℝ) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ ∃ j : ℕ, 1 ≤ j ∧
    ∀ r : ℕ, r ≤ n → lowerExpansion α β r = upperExpansion α β (j + r)}
theorem lowerMatchLengths_def (α β : ℝ) :
    lowerMatchLengths α β =
      {n : ℕ | 1 ≤ n ∧ ∃ j : ℕ, 1 ≤ j ∧
        ∀ r : ℕ, r ≤ n → lowerExpansion α β r = upperExpansion α β (j + r)} := by rfl
@[simp, grind =] theorem mem_lowerMatchLengths_iff {n : ℕ} :
    n ∈ lowerMatchLengths α β ↔
      1 ≤ n ∧ ∃ j : ℕ, 1 ≤ j ∧
        ∀ r : ℕ, r ≤ n → lowerExpansion α β r = upperExpansion α β (j + r) := by rfl

/-- Downward closure of `upperMatchLengths α β` on positive integers. -/
theorem mem_upperMatchLengths_of_le {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hn : n ∈ upperMatchLengths α β) : m ∈ upperMatchLengths α β := by
  rcases mem_upperMatchLengths_iff.mp hn with ⟨_, j, hj, hmatch⟩
  exact ⟨hm, j, hj, fun r hr ↦ hmatch r (hr.trans hmn)⟩

/-- Downward closure of `lowerMatchLengths α β` on positive integers. -/
theorem mem_lowerMatchLengths_of_le {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hn : n ∈ lowerMatchLengths α β) : m ∈ lowerMatchLengths α β := by
  rcases mem_lowerMatchLengths_iff.mp hn with ⟨_, j, hj, hmatch⟩
  exact ⟨hm, j, hj, fun r hr ↦ hmatch r (hr.trans hmn)⟩

/-- For $0 \le \alpha < 1$ and $\beta > 1$, the initial digits satisfy
$u_0^{\alpha,\beta} < v_0^{\alpha,\beta}$. -/
theorem lowerExpansion_zero_lt_upperExpansion_zero (hα0 : 0 ≤ α) (hα1 : α < 1) (hβ : 1 < β) :
    lowerExpansion α β 0 < upperExpansion α β 0 := by
  rw [Fin.lt_def, lowerExpansion_zero hα0 hα1 hβ, Fin.val_zero, val_upperExpansion_zero hα0 hβ]
  have hk := two_le_alphaBetaAlphabetSize hα0 hβ; omega

/-- For $0 \le \alpha < 1$ and $\beta > 1$, $u_0^{\alpha,\beta} \ne v_0^{\alpha,\beta}$. -/
theorem lowerExpansion_zero_ne_upperExpansion_zero (hα0 : 0 ≤ α) (hα1 : α < 1) (hβ : 1 < β) :
    lowerExpansion α β 0 ≠ upperExpansion α β 0 :=
  (lowerExpansion_zero_lt_upperExpansion_zero hα0 hα1 hβ).ne

/-- When $0 \le \alpha < 1$ and $\beta > 1$, `BddAbove (upperMatchLengths α β)` is unchanged if
$n = 0$ and $j = 0$ are allowed in the defining comprehension. -/
theorem bddAbove_upperMatchLengths_iff_forall_nat (hα0 : 0 ≤ α) (hα1 : α < 1) (hβ : 1 < β) :
    BddAbove (upperMatchLengths α β) ↔
      BddAbove {n : ℕ | ∃ j : ℕ,
        ∀ r : ℕ, r ≤ n → upperExpansion α β r = lowerExpansion α β (j + r)} := by
  have hne := (lowerExpansion_zero_ne_upperExpansion_zero hα0 hα1 hβ).symm
  refine ⟨fun ⟨M, hM⟩ ↦ ⟨M, fun n hn ↦ ?_⟩, fun hbdd ↦ hbdd.mono fun n hn ↦ ?_⟩
  · rcases eq_or_ne n 0 with rfl | hn0
    · exact Nat.zero_le M
    · rcases hn with ⟨j, hjmatch⟩
      have hj0 : j ≠ 0 := by rintro rfl; exact hne (by simpa using hjmatch 0 (Nat.zero_le n))
      exact hM ⟨Nat.one_le_iff_ne_zero.mpr hn0, j, Nat.one_le_iff_ne_zero.mpr hj0, hjmatch⟩
  · rcases mem_upperMatchLengths_iff.mp hn with ⟨_, j, _, hjmatch⟩; exact ⟨j, hjmatch⟩

/-- When $0 \le \alpha < 1$ and $\beta > 1$, `BddAbove (lowerMatchLengths α β)` is unchanged if
$n = 0$ and $j = 0$ are allowed in the defining comprehension. -/
theorem bddAbove_lowerMatchLengths_iff_forall_nat (hα0 : 0 ≤ α) (hα1 : α < 1) (hβ : 1 < β) :
    BddAbove (lowerMatchLengths α β) ↔
      BddAbove {n : ℕ | ∃ j : ℕ,
        ∀ r : ℕ, r ≤ n → lowerExpansion α β r = upperExpansion α β (j + r)} := by
  have hne := lowerExpansion_zero_ne_upperExpansion_zero hα0 hα1 hβ
  refine ⟨fun ⟨M, hM⟩ ↦ ⟨M, fun n hn ↦ ?_⟩, fun hbdd ↦ hbdd.mono fun n hn ↦ ?_⟩
  · rcases eq_or_ne n 0 with rfl | hn0
    · exact Nat.zero_le M
    · rcases hn with ⟨j, hjmatch⟩
      have hj0 : j ≠ 0 := by rintro rfl; exact hne (by simpa using hjmatch 0 (Nat.zero_le n))
      exact hM ⟨Nat.one_le_iff_ne_zero.mpr hn0, j, Nat.one_le_iff_ne_zero.mpr hj0, hjmatch⟩
  · rcases mem_lowerMatchLengths_iff.mp hn with ⟨_, j, _, hjmatch⟩; exact ⟨j, hjmatch⟩

/-- If $v_0^{\alpha,\beta}$ never occurs at positive indices of $\underline{u}^{\alpha,\beta}$,
then $D(\underline{u}^{\alpha,\beta}) = \emptyset$. -/
theorem upperMatchLengths_eq_empty_of_forall_ne
    (hne : ∀ j : ℕ, 1 ≤ j → upperExpansion α β 0 ≠ lowerExpansion α β j) :
    upperMatchLengths α β = ∅ := by
  ext n; simp only [mem_upperMatchLengths_iff, mem_empty_iff_false, iff_false]
  rintro ⟨_, j, hj, hmatch⟩; exact hne j hj (by simpa using hmatch 0 (Nat.zero_le n))

/-- If $u_0^{\alpha,\beta}$ never occurs at positive indices of $\underline{v}^{\alpha,\beta}$,
then $D(\underline{v}^{\alpha,\beta}) = \emptyset$. -/
theorem lowerMatchLengths_eq_empty_of_forall_ne
    (hne : ∀ j : ℕ, 1 ≤ j → lowerExpansion α β 0 ≠ upperExpansion α β j) :
    lowerMatchLengths α β = ∅ := by
  ext n; simp only [mem_lowerMatchLengths_iff, mem_empty_iff_false, iff_false]
  rintro ⟨_, j, hj, hmatch⟩; exact hne j hj (by simpa using hmatch 0 (Nat.zero_le n))
end MatchLengthSets

/-! ### Necessity: specification bounds endpoint match lengths -/

section Necessity
variable {α β : ℝ}

private lemma ofFn_prefix_mem_subshiftLanguage {A : Type*} [TopologicalSpace A]
    {X : Subshift A ℕ} {x : ℕ → A} (hx : x ∈ X) {j : ℕ} (hj : 1 ≤ j) :
    List.ofFn (fun i : Fin j ↦ x i.1) ∈ subshiftLanguage X := by
  rw [mem_subshiftLanguage_iff]
  refine ⟨by intro h; have := congrArg List.length h; simp at this; omega, ?_⟩
  exact nonempty_subshiftWordCylinder_iff.mpr
    ⟨x, hx, PiNat.mem_wordCylinder_iff.mpr fun i hi ↦ by simp at hi ⊢⟩

private lemma singleton_at_zero_mem_subshiftLanguage {A : Type*} [TopologicalSpace A]
    {X : Subshift A ℕ} {x : ℕ → A} (hx : x ∈ X) : [x 0] ∈ subshiftLanguage X := by
  simpa using ofFn_prefix_mem_subshiftLanguage hx le_rfl

private lemma toLex_shift_le_of_prefix_eq {A : Type*} [LinearOrder A] {x y : ℕ → A} {m : ℕ}
    (hle : toLex x ≤ toLex y) (heq : ∀ i < m, x i = y i) :
    toLex (shift m x) ≤ toLex (shift m y) := by
  rcases hle.lt_or_eq with ⟨i, hi_eq, hi_lt⟩ | h_eq
  · have him : m ≤ i := by by_contra hlt_m; exact hi_lt.ne (heq i (Nat.lt_of_not_ge hlt_m))
    refine le_of_lt ⟨i - m, fun j hj ↦ hi_eq (m + j) (by omega), ?_⟩
    change x (m + (i - m)) < y (m + (i - m)); rwa [Nat.add_sub_cancel' him]
  · rw [toLex_inj.mp h_eq]

private lemma eq_of_toLex_sandwich {A : Type*} [LinearOrder A] {x w y : ℕ → A} {m : ℕ}
    (hxw : toLex x ≤ toLex w) (hwy : toLex w ≤ toLex y) (hxy : ∀ i < m, x i = y i) :
    ∀ i < m, w i = y i := fun i hi ↦ by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have h1 : x i ≤ w i := Pi.apply_le_of_toLex hxw fun r hr ↦
      (hxy r (hr.trans hi)).trans (ih r hr (hr.trans hi)).symm
    have h2 : w i ≤ y i := Pi.apply_le_of_toLex hwy fun r hr ↦ ih r hr (hr.trans hi)
    exact le_antisymm h2 ((hxy i hi).symm.trans_le h1)

private lemma exists_glue_prefix_and_tail_digit {A : Type*} [TopologicalSpace A]
    {X : Subshift A ℕ} {t : ℕ} (hspec : HasSubshiftSpecificationWith X t)
    {s : ℕ → A} (hs : s ∈ X) {j : ℕ} (hj : 1 ≤ j) {d : A} (hd : [d] ∈ subshiftLanguage X) :
    ∃ z ∈ (X : Set (ℕ → A)), (∀ i < j, z i = s i) ∧ z (j + t) = d := by
  let w₁ : List A := List.ofFn (fun i : Fin j ↦ s i.1)
  have hw₁ : w₁ ∈ subshiftLanguage X := ofFn_prefix_mem_subshiftLanguage hs hj
  let w : Fin 2 → List A := ![w₁, [d]]
  have hw : ∀ i : Fin 2, w i ∈ subshiftLanguage X := fun i ↦ by fin_cases i <;> assumption
  obtain ⟨v, hv, hgw, _⟩ := (hasSubshiftSpecificationWith_iff.mp hspec).2 2 (by decide) w hw
  have hv0_len : (v 0).length = t := (hv 0).2
  obtain ⟨z, hzX, hzcyl⟩ := nonempty_subshiftWordCylinder_iff.mp hgw.2
  have hgw_eq : glueWords w v = w₁ ++ v 0 ++ [d] := by simp [glueWords_succ_succ, w]
  rw [hgw_eq, PiNat.mem_wordCylinder_iff] at hzcyl
  have hlen_w₁ : w₁.length = j := List.length_ofFn
  have hlen_pre : (w₁ ++ v 0).length = j + t := by rw [List.length_append, hlen_w₁, hv0_len]
  refine ⟨z, hzX, fun i hi ↦ ?_, ?_⟩
  · have hi_tot : i < (w₁ ++ v 0 ++ [d]).length := by
      rw [List.length_append, hlen_pre, List.length_singleton]; omega
    have hzi := hzcyl i hi_tot
    have hi_pre : i < (w₁ ++ v 0).length := by omega
    have hi_w₁ : i < w₁.length := by omega
    rw [List.getElem_append_left hi_pre, List.getElem_append_left hi_w₁] at hzi
    simpa [w₁] using hzi
  · have hzd := hzcyl (w₁ ++ v 0).length (by simp)
    rw [List.getElem_append_right le_rfl] at hzd
    rw [← hlen_pre]
    simpa using hzd

private lemma bddAbove_matchLengths_of_hasSubshiftSpecificationWith
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hβ : 1 < β) {t : ℕ}
    (hspec : HasSubshiftSpecificationWith (alphaBetaShift α β) t) :
    (∀ n ∈ upperMatchLengths α β, n ≤ t) ∧ (∀ n ∈ lowerMatchLengths α β, n ≤ t) := by
  have hu_mem : lowerExpansion α β ∈ alphaBetaShift α β := lowerExpansion_mem_alphaBetaShift α β
  have hv_mem : upperExpansion α β ∈ alphaBetaShift α β := upperExpansion_mem_alphaBetaShift hα0 hβ
  have hu0_lang := singleton_at_zero_mem_subshiftLanguage hu_mem
  have hv0_lang := singleton_at_zero_mem_subshiftLanguage hv_mem
  have h0_ne := lowerExpansion_zero_ne_upperExpansion_zero hα0 hα1 hβ
  have hpick : ∀ target : Fin (alphaBetaAlphabetSize α β),
      ∃ d : Fin (alphaBetaAlphabetSize α β),
        [d] ∈ subshiftLanguage (alphaBetaShift α β) ∧ d ≠ target := fun target ↦ by
    by_cases h : target = lowerExpansion α β 0
    · exact ⟨upperExpansion α β 0, hv0_lang, fun heq ↦ h0_ne (h.symm.trans heq.symm)⟩
    · exact ⟨lowerExpansion α β 0, hu0_lang, fun heq ↦ h heq.symm⟩
  refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · by_contra! htn
    rcases mem_upperMatchLengths_iff.mp hn with ⟨_, j, hj, hmatch⟩
    obtain ⟨d, hd_lang, hd_ne⟩ := hpick (upperExpansion α β t)
    obtain ⟨z, hzX, hz_pre, hz_jt⟩ := exists_glue_prefix_and_tail_digit hspec hu_mem hj hd_lang
    rw [carrier_alphaBetaShift_eq_lex_interval hα0 hβ] at hzX
    have hz0 : toLex (lowerExpansion α β) ≤ toLex z := by simpa using (hzX 0).1
    have hlow_sh := toLex_shift_le_of_prefix_eq hz0 fun i hi ↦ (hz_pre i hi).symm
    have hsqueeze := eq_of_toLex_sandwich hlow_sh (hzX j).2 (m := n + 1) fun r hr ↦
      (hmatch r (Nat.lt_succ_iff.mp hr)).symm
    exact hd_ne (hz_jt.symm.trans (hsqueeze t (Nat.lt_succ_of_lt htn)))
  · by_contra! htn
    rcases mem_lowerMatchLengths_iff.mp hn with ⟨_, j, hj, hmatch⟩
    obtain ⟨d, hd_lang, hd_ne⟩ := hpick (lowerExpansion α β t)
    obtain ⟨z, hzX, hz_pre, hz_jt⟩ := exists_glue_prefix_and_tail_digit hspec hv_mem hj hd_lang
    rw [carrier_alphaBetaShift_eq_lex_interval hα0 hβ] at hzX
    have hz0 : toLex z ≤ toLex (upperExpansion α β) := by simpa using (hzX 0).2
    have hupp_sh := toLex_shift_le_of_prefix_eq hz0 hz_pre
    have hsqueeze := eq_of_toLex_sandwich (hzX j).1 hupp_sh (m := n + 1) fun r hr ↦
      hmatch r (Nat.lt_succ_iff.mp hr)
    have hzt' := (hsqueeze t (Nat.lt_succ_of_lt htn)).trans (hmatch t htn.le).symm
    exact hd_ne (hz_jt.symm.trans hzt')
end Necessity

/-! ### Sufficiency: bounded match lengths imply uniform cylinder expansion -/

section Sufficiency
variable {α β : ℝ}

private noncomputable def lowerOrbit (α β : ℝ) (p : ℕ) : ℝ := (alphaBetaTransform α β)^[p] 0
private noncomputable def upperOrbit (α β : ℝ) (q : ℕ) : ℝ := (upperAlphaBetaTransform α β)^[q] 1

private lemma lowerOrbit_mem_Ico (α β : ℝ) (p : ℕ) : lowerOrbit α β p ∈ Set.Ico (0 : ℝ) 1 :=
  iterate_alphaBetaTransform_mem_Ico α β ⟨le_rfl, zero_lt_one⟩ p

private lemma upperOrbit_mem_Ioc (hα0 : 0 ≤ α) (hβ : 1 < β) (q : ℕ) :
    upperOrbit α β q ∈ Set.Ioc (0 : ℝ) 1 :=
  iterate_upperAlphaBetaTransform_mem_Ioc hα0 hβ ⟨zero_lt_one, le_rfl⟩ q

private lemma lowerExpansion_digit_bounds (hα0 : 0 ≤ α) (hβ : 1 < β) (p : ℕ) :
    ((lowerExpansion α β p : ℕ) : ℝ) ≤ β * lowerOrbit α β p + α ∧
      β * lowerOrbit α β p + α < ((lowerExpansion α β p : ℕ) : ℝ) + 1 ∧
      lowerOrbit α β (p + 1) =
        β * lowerOrbit α β p + α - ((lowerExpansion α β p : ℕ) : ℝ) := by
  have hx0 : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
  have hfl : ⌊β * lowerOrbit α β p + α⌋ = ((lowerExpansion α β p : ℕ) : ℤ) := by
    rw [lowerExpansion_apply]; exact (intCast_alphaBetaCoding hα0 hβ hx0 p).symm
  obtain ⟨h1, h2⟩ := Int.floor_eq_iff.mp hfl
  rw [Int.cast_natCast] at h1 h2
  have hrec := alphaBetaTransform_iterate_succ_eq hα0 hβ hx0 p
  rw [← lowerExpansion_apply] at hrec
  refine ⟨h1, h2, ?_⟩
  dsimp only [lowerOrbit]; linarith

private lemma upperExpansion_digit_bounds (hα0 : 0 ≤ α) (hβ : 1 < β) (q : ℕ) :
    ((upperExpansion α β q : ℕ) : ℝ) < β * upperOrbit α β q + α ∧
      β * upperOrbit α β q + α ≤ ((upperExpansion α β q : ℕ) : ℝ) + 1 ∧
      upperOrbit α β (q + 1) =
        β * upperOrbit α β q + α - ((upperExpansion α β q : ℕ) : ℝ) := by
  have hy := upperOrbit_mem_Ioc hα0 hβ q
  have h1 : 1 ≤ Nat.ceil (β * upperOrbit α β q + α) := Nat.ceil_pos.mpr (by nlinarith [hy.1])
  have hval : (upperExpansion α β q : ℕ) = Nat.ceil (β * upperOrbit α β q + α) - 1 :=
    val_upperExpansion hα0 hβ q
  have hceil : Nat.ceil (β * upperOrbit α β q + α) = (upperExpansion α β q : ℕ) + 1 := by omega
  obtain ⟨hc1, hc2⟩ := (Nat.ceil_eq_iff (Nat.succ_ne_zero _)).mp hceil
  simp only [Nat.succ_sub_one] at hc1; push_cast at hc2
  have hrec := upperAlphaBetaTransform_one_iterate_succ_eq hα0 hβ q
  refine ⟨hc1, hc2, ?_⟩
  dsimp only [upperOrbit]; linarith

private lemma lowerExpansion_lt_upperExpansion_of_orbit_lt (hα0 : 0 ≤ α) (hβ : 1 < β)
    {p q : ℕ} (hlt : lowerOrbit α β p < upperOrbit α β q)
    (hne : lowerExpansion α β p ≠ upperExpansion α β q) :
    lowerExpansion α β p < upperExpansion α β q := by
  by_contra hnot
  have hgt : upperExpansion α β q < lowerExpansion α β p :=
    lt_of_le_of_ne (not_lt.mp hnot) hne.symm
  have hcast : ((upperExpansion α β q : ℕ) : ℝ) + 1 ≤ ((lowerExpansion α β p : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Fin.lt_def.mp hgt)
  nlinarith [(lowerExpansion_digit_bounds hα0 hβ p).1,
    (upperExpansion_digit_bounds hα0 hβ q).2.1]

private lemma Ico_inter_alphaBetaInterval_eq (hα0 : 0 ≤ α) (hβ : 1 < β)
    {c d : ℝ} (hc0 : 0 ≤ c) (hd1 : d ≤ 1) (e : Fin (alphaBetaAlphabetSize α β)) :
    Set.Ico c d ∩ alphaBetaInterval α β e =
      Set.Ico (max c (((e.1 : ℝ) - α) / β)) (min d (((e.1 : ℝ) + 1 - α) / β)) := by
  have hβ0 : 0 < β := by linarith
  ext x; simp only [mem_inter_iff, Set.mem_Ico]
  refine ⟨fun ⟨⟨hxc, hxd⟩, hxe⟩ ↦ ?_, fun ⟨hx1, hx2⟩ ↦ ?_⟩
  · have hxIco : x ∈ Set.Ico (0 : ℝ) 1 := ⟨hc0.trans hxc, hxd.trans_le hd1⟩
    obtain ⟨h1, h2⟩ := Int.floor_eq_iff.mp
      ((mem_alphaBetaInterval_iff_floor_eq hα0 hβ hxIco e).mp hxe)
    rw [Int.cast_natCast] at h1 h2
    exact ⟨max_le hxc ((div_le_iff₀ hβ0).mpr (by linarith)),
      lt_min hxd ((lt_div_iff₀ hβ0).mpr (by linarith))⟩
  · have hxc : c ≤ x := (le_max_left _ _).trans hx1
    have hxd : x < d := hx2.trans_le (min_le_left _ _)
    have hxIco : x ∈ Set.Ico (0 : ℝ) 1 := ⟨hc0.trans hxc, hxd.trans_le hd1⟩
    have hld : ((e.1 : ℝ) - α) / β ≤ x := (le_max_right _ _).trans hx1
    have hrd : x < ((e.1 : ℝ) + 1 - α) / β := hx2.trans_le (min_le_right _ _)
    rw [div_le_iff₀ hβ0] at hld; rw [lt_div_iff₀ hβ0] at hrd
    refine ⟨⟨hxc, hxd⟩, (mem_alphaBetaInterval_iff_floor_eq hα0 hβ hxIco e).mpr ?_⟩
    exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩

/-- One-step affine interval transition for `codingCylinder α β (w ++ [e])` whenever the image of
`codingCylinder α β w` under `T_{\alpha,\beta}^{|w|}` is `Set.Ico c d` ($0 \le c \le d \le 1$). -/
private lemma image_codingCylinder_append_singleton (hα0 : 0 ≤ α) (hβ : 1 < β)
    {w : List (Fin (alphaBetaAlphabetSize α β))} {c d : ℝ} (hc0 : 0 ≤ c) (hd1 : d ≤ 1)
    (himg : (alphaBetaTransform α β)^[w.length] '' codingCylinder α β w = Set.Ico c d)
    (e : Fin (alphaBetaAlphabetSize α β)) :
    let L' := max c (((e.1 : ℝ) - α) / β)
    let R' := min d (((e.1 : ℝ) + 1 - α) / β)
    ((codingCylinder α β (w ++ [e])).Nonempty ↔ L' < R') ∧
      (L' < R' →
        0 ≤ β * L' + α - (e.1 : ℝ) ∧
        β * L' + α - (e.1 : ℝ) < β * R' + α - (e.1 : ℝ) ∧
        β * R' + α - (e.1 : ℝ) ≤ 1 ∧
        (alphaBetaTransform α β)^[(w ++ [e]).length] '' codingCylinder α β (w ++ [e]) =
          Set.Ico (β * L' + α - (e.1 : ℝ)) (β * R' + α - (e.1 : ℝ))) := by
  have hβ0 : 0 < β := by linarith
  let ld := ((e.1 : ℝ) - α) / β; let rd := ((e.1 : ℝ) + 1 - α) / β
  let L' := max c ld; let R' := min d rd
  have hcyl_eq : codingCylinder α β (w ++ [e]) =
      {x ∈ codingCylinder α β w |
        (alphaBetaTransform α β)^[w.length] x ∈ alphaBetaInterval α β e} := by
    ext x; exact mem_codingCylinder_append_singleton_iff hα0 hβ w e
  have hmid : (alphaBetaTransform α β)^[w.length] '' codingCylinder α β (w ++ [e]) =
      Set.Ico L' R' := by
    rw [hcyl_eq, ← Ico_inter_alphaBetaInterval_eq hα0 hβ hc0 hd1 e, ← himg]
    ext y; simp only [mem_image, Set.mem_ofPred_eq, mem_inter_iff]
    exact ⟨fun ⟨x, ⟨hxw, hxe⟩, hxy⟩ ↦ ⟨⟨x, hxw, hxy⟩, hxy ▸ hxe⟩,
      fun ⟨⟨x, hxw, hxy⟩, hye⟩ ↦ ⟨x, ⟨hxw, hxy.symm ▸ hye⟩, hxy⟩⟩
  have hne_iff : (codingCylinder α β (w ++ [e])).Nonempty ↔ L' < R' := by
    rw [← Set.image_nonempty (f := (alphaBetaTransform α β)^[w.length]), hmid, Set.nonempty_Ico]
  refine ⟨hne_iff, fun hLR ↦ ?_⟩
  have hc'0 : 0 ≤ β * L' + α - (e.1 : ℝ) := by
    have hldL : ((e.1 : ℝ) - α) / β ≤ L' := le_max_right c ld
    rw [div_le_iff₀ hβ0] at hldL; linarith
  have hd'1 : β * R' + α - (e.1 : ℝ) ≤ 1 := by
    have hRrd : R' ≤ ((e.1 : ℝ) + 1 - α) / β := min_le_right d rd
    rw [le_div_iff₀ hβ0] at hRrd; linarith
  refine ⟨hc'0, by nlinarith, hd'1, ?_⟩
  have hlen : (w ++ [e]).length = w.length + 1 := by rw [List.length_append, List.length_singleton]
  have hcomp : (alphaBetaTransform α β)^[(w ++ [e]).length] =
      alphaBetaTransform α β ∘ (alphaBetaTransform α β)^[w.length] := by
    ext x; rw [hlen, Function.iterate_succ_apply']; rfl
  rw [hcomp, Set.image_comp, hmid]
  ext y
  simp only [mem_image, Set.mem_Ico]
  refine ⟨fun ⟨z, ⟨hz1, hz2⟩, hzy⟩ ↦ ?_, fun ⟨hy1, hy2⟩ ↦ ?_⟩
  · have hzIco : z ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨hc0.trans ((le_max_left c ld).trans hz1), (hz2.trans_le (min_le_left d rd)).trans_le hd1⟩
    have hzld : ((e.1 : ℝ) - α) / β ≤ z := (le_max_right c ld).trans hz1
    have hzrd : z < ((e.1 : ℝ) + 1 - α) / β := hz2.trans_le (min_le_right d rd)
    rw [div_le_iff₀ hβ0] at hzld; rw [lt_div_iff₀ hβ0] at hzrd
    have hfl : ⌊β * z + α⌋ = (e.1 : ℤ) :=
      Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [← hzy, alphaBetaTransform_eq_sub_floor, hfl, Int.cast_natCast]
    exact ⟨by nlinarith, by nlinarith⟩
  · let z := (y + (e.1 : ℝ) - α) / β
    have hzL : L' ≤ z := (le_div_iff₀ hβ0).mpr (by linarith)
    have hzR : z < R' := (div_lt_iff₀ hβ0).mpr (by linarith)
    have hzld : ((e.1 : ℝ) - α) / β ≤ z := (le_max_right c ld).trans hzL
    have hzrd : z < ((e.1 : ℝ) + 1 - α) / β := hzR.trans_le (min_le_right d rd)
    rw [div_le_iff₀ hβ0] at hzld; rw [lt_div_iff₀ hβ0] at hzrd
    have hfl : ⌊β * z + α⌋ = (e.1 : ℤ) :=
      Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    refine ⟨z, ⟨hzL, hzR⟩, ?_⟩
    rw [alphaBetaTransform_eq_sub_floor, hfl, Int.cast_natCast]
    dsimp [z]; field_simp [hβ0.ne']; ring

private def EndpointMatchInv (α β : ℝ) (p q : ℕ) : Prop :=
  lowerOrbit α β p < upperOrbit α β q ∧
    (1 ≤ p → 1 ≤ q →
      (q < p ∧ ∀ r < q, upperExpansion α β r = lowerExpansion α β (p - q + r)) ∨
      (p < q ∧ ∀ r < p, lowerExpansion α β r = upperExpansion α β (q - p + r)))

/-- Every nonempty cylinder has image $[T_{\alpha,\beta}^p(0), \widetilde{T}_{\alpha,\beta}^q(1))$
with $(p, q)$ satisfying the endpoint prefix-agreement invariant `EndpointMatchInv α β p q`. -/
private lemma exists_orbit_endpoints_with_matchInv (hα0 : 0 ≤ α) (hα1 : α < 1) (hβ : 1 < β)
    (w : List (Fin (alphaBetaAlphabetSize α β))) (hne : (codingCylinder α β w).Nonempty) :
    ∃ p q : ℕ, EndpointMatchInv α β p q ∧
      (alphaBetaTransform α β)^[w.length] '' codingCylinder α β w =
        Set.Ico (lowerOrbit α β p) (upperOrbit α β q) := by
  have hβ0 : 0 < β := by linarith
  induction w using List.reverseRecOn with
  | nil =>
    exact ⟨0, 0, ⟨zero_lt_one, fun hp _ ↦ absurd hp (by omega)⟩, by simp [lowerOrbit, upperOrbit]⟩
  | append_singleton w d ih =>
    rcases hne with ⟨x₀, hx₀⟩
    have hw_ne : (codingCylinder α β w).Nonempty :=
      ⟨x₀, ((mem_codingCylinder_append_singleton_iff hα0 hβ w d).mp hx₀).1⟩
    obtain ⟨p, q, ⟨hpq_lt, hpq_inv⟩, himg⟩ := ih hw_ne
    have hp0 : 0 ≤ lowerOrbit α β p := (lowerOrbit_mem_Ico α β p).1
    have hq1 : upperOrbit α β q ≤ 1 := (upperOrbit_mem_Ioc hα0 hβ q).2
    have hstep := image_codingCylinder_append_singleton hα0 hβ hp0 hq1 himg d
    have hLR : max (lowerOrbit α β p) (((d.1 : ℝ) - α) / β) <
        min (upperOrbit α β q) (((d.1 : ℝ) + 1 - α) / β) := hstep.1.mp ⟨x₀, hx₀⟩
    obtain ⟨_, hc'd', _, himg'⟩ := hstep.2 hLR
    let ld := ((d.1 : ℝ) - α) / β; let rd := ((d.1 : ℝ) + 1 - α) / β
    have hp_choice : ∃ p' : ℕ,
        lowerOrbit α β p' = β * max (lowerOrbit α β p) ld + α - (d.1 : ℝ) ∧
        (1 ≤ p' → p' = p + 1 ∧ lowerExpansion α β p = d) := by
      rcases le_or_gt (lowerOrbit α β p) ld with hle | hlt
      · refine ⟨0, ?_, fun hp' ↦ absurd hp' (by omega)⟩
        rw [max_eq_right hle]; dsimp [ld]; change (0 : ℝ) = _; field_simp [hβ0.ne']; ring
      · have hLrd : lowerOrbit α β p < rd :=
          (max_eq_left hlt.le ▸ hLR).trans_le (min_le_right _ _)
        rw [div_lt_iff₀ hβ0] at hlt; rw [lt_div_iff₀ hβ0] at hLrd
        have hfl : ⌊β * lowerOrbit α β p + α⌋ = (d.1 : ℤ) :=
          Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
        have hd_eq : lowerExpansion α β p = d := by
          apply Fin.ext
          have hcast := intCast_alphaBetaCoding hα0 hβ ⟨le_rfl, zero_lt_one⟩ p
          change ((lowerExpansion α β p : ℕ) : ℤ) = ⌊β * lowerOrbit α β p + α⌋ at hcast
          exact Int.ofNat.inj (hcast.trans hfl)
        refine ⟨p + 1, ?_, fun _ ↦ ⟨rfl, hd_eq⟩⟩
        rw [max_eq_left (show ld ≤ lowerOrbit α β p by rw [div_le_iff₀ hβ0]; linarith)]
        have hrec := (lowerExpansion_digit_bounds hα0 hβ p).2.2; rwa [hd_eq] at hrec
    have hq_choice : ∃ q' : ℕ,
        upperOrbit α β q' = β * min (upperOrbit α β q) rd + α - (d.1 : ℝ) ∧
        (1 ≤ q' → q' = q + 1 ∧ upperExpansion α β q = d) := by
      rcases le_or_gt rd (upperOrbit α β q) with hle | hlt
      · refine ⟨0, ?_, fun hq' ↦ absurd hq' (by omega)⟩
        rw [min_eq_right hle]; dsimp [rd]; change (1 : ℝ) = _; field_simp [hβ0.ne']; ring
      · have hldR : ld < upperOrbit α β q :=
          (le_max_right _ _).trans_lt (min_eq_left hlt.le ▸ hLR)
        rw [div_lt_iff₀ hβ0] at hldR; rw [lt_div_iff₀ hβ0] at hlt
        have hceil : Nat.ceil (β * upperOrbit α β q + α) = d.1 + 1 :=
          (Nat.ceil_eq_iff (Nat.succ_ne_zero _)).mpr
            ⟨by simp only [Nat.succ_sub_one]; linarith, by push_cast; linarith⟩
        have hd_eq : upperExpansion α β q = d := by
          apply Fin.ext; rw [val_upperExpansion hα0 hβ q]
          change Nat.ceil (β * upperOrbit α β q + α) - 1 = d.1; omega
        refine ⟨q + 1, ?_, fun _ ↦ ⟨rfl, hd_eq⟩⟩
        rw [min_eq_left (show upperOrbit α β q ≤ rd by rw [le_div_iff₀ hβ0]; linarith)]
        have hrec := (upperExpansion_digit_bounds hα0 hβ q).2.2; rwa [hd_eq] at hrec
    obtain ⟨p', hp'_eq, hp'_pos⟩ := hp_choice
    obtain ⟨q', hq'_eq, hq'_pos⟩ := hq_choice
    refine ⟨p', q', ⟨by rwa [hp'_eq, hq'_eq], fun hp'1 hq'1 ↦ ?_⟩, by rwa [hp'_eq, hq'_eq]⟩
    obtain ⟨rfl, hp_dig⟩ := hp'_pos hp'1
    obtain ⟨rfl, hq_dig⟩ := hq'_pos hq'1
    have hpq_dig : upperExpansion α β q = lowerExpansion α β p := hq_dig.trans hp_dig.symm
    rcases Nat.eq_zero_or_pos p with rfl | hp_pos_p
    · rcases Nat.eq_zero_or_pos q with rfl | hq_pos_q
      · exact absurd hpq_dig (lowerExpansion_zero_ne_upperExpansion_zero hα0 hα1 hβ).symm
      · refine Or.inr ⟨by omega, fun r hr ↦ ?_⟩
        have hr0 : r = 0 := by omega
        subst hr0; simpa using hpq_dig.symm
    · rcases Nat.eq_zero_or_pos q with rfl | hq_pos_q
      · refine Or.inl ⟨by omega, fun r hr ↦ ?_⟩
        have hr0 : r = 0 := by omega
        subst hr0; simpa using hpq_dig
      · rcases hpq_inv hp_pos_p hq_pos_q with ⟨hqp, hmatch⟩ | ⟨hpq, hmatch⟩
        · refine Or.inl ⟨by omega, fun r hr ↦ ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
          · rw [Nat.succ_sub_succ_eq_sub]; exact hmatch r hlt
          · rw [Nat.succ_sub_succ_eq_sub, Nat.sub_add_cancel hqp.le]; exact hpq_dig
        · refine Or.inr ⟨by omega, fun r hr ↦ ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
          · rw [Nat.succ_sub_succ_eq_sub]; exact hmatch r hlt
          · rw [Nat.succ_sub_succ_eq_sub, Nat.sub_add_cancel hpq.le]; exact hpq_dig.symm

/-- Stepping along $m$ common digits of `lowerExpansion α β (p + ·)` and
`upperExpansion α β (q + ·)` advances the cylinder image to
$[T_{\alpha,\beta}^{p+m}(0), \widetilde{T}_{\alpha,\beta}^{q+m}(1))$. -/
private lemma step_common_digits (hα0 : 0 ≤ α) (hβ : 1 < β)
    {w : List (Fin (alphaBetaAlphabetSize α β))} {p q : ℕ}
    (hne : (codingCylinder α β w).Nonempty)
    (hLR : lowerOrbit α β p < upperOrbit α β q)
    (himg : (alphaBetaTransform α β)^[w.length] '' codingCylinder α β w =
      Set.Ico (lowerOrbit α β p) (upperOrbit α β q)) :
    ∀ {m : ℕ}, (∀ s < m, upperExpansion α β (q + s) = lowerExpansion α β (p + s)) →
      let v := List.ofFn (fun s : Fin m ↦ upperExpansion α β (q + s.1))
      (codingCylinder α β (w ++ v)).Nonempty ∧
        lowerOrbit α β (p + m) < upperOrbit α β (q + m) ∧
        (alphaBetaTransform α β)^[(w ++ v).length] '' codingCylinder α β (w ++ v) =
          Set.Ico (lowerOrbit α β (p + m)) (upperOrbit α β (q + m))
  | 0, _ => ⟨by simpa using hne, by simpa using hLR, by simpa using himg⟩
  | m + 1, hagree => by
    have hβ0 : 0 < β := by linarith
    obtain ⟨hne_m, hLR_m, himg_m⟩ :=
      step_common_digits hα0 hβ hne hLR himg fun s hs ↦ hagree s (Nat.lt_succ_of_lt hs)
    let v₀ := List.ofFn (fun s : Fin m ↦ upperExpansion α β (q + s.1))
    let e := upperExpansion α β (q + m)
    have he_eq : e = lowerExpansion α β (p + m) := hagree m (Nat.lt_succ_self m)
    have hv_eq : List.ofFn (fun s : Fin (m + 1) ↦ upperExpansion α β (q + s.1)) = v₀ ++ [e] := by
      rw [List.ofFn_succ', List.concat_eq_append]
      simp [Fin.val_castSucc, v₀, e]
    dsimp only
    rw [hv_eq, ← List.append_assoc]
    have hp0 : 0 ≤ lowerOrbit α β (p + m) := (lowerOrbit_mem_Ico α β (p + m)).1
    have hq1 : upperOrbit α β (q + m) ≤ 1 := (upperOrbit_mem_Ioc hα0 hβ (q + m)).2
    have hlow_b := lowerExpansion_digit_bounds hα0 hβ (p + m)
    have hupp_b := upperExpansion_digit_bounds hα0 hβ (q + m)
    rw [← he_eq] at hlow_b
    have hL' : max (lowerOrbit α β (p + m)) (((e.1 : ℝ) - α) / β) = lowerOrbit α β (p + m) :=
      max_eq_left ((div_le_iff₀ hβ0).mpr (by linarith [hlow_b.1]))
    have hR' : min (upperOrbit α β (q + m)) (((e.1 : ℝ) + 1 - α) / β) =
        upperOrbit α β (q + m) :=
      min_eq_left ((le_div_iff₀ hβ0).mpr (by linarith [hupp_b.2.1]))
    have hstep := image_codingCylinder_append_singleton hα0 hβ hp0 hq1 himg_m e
    have hLR' : max (lowerOrbit α β (p + m)) (((e.1 : ℝ) - α) / β) <
        min (upperOrbit α β (q + m)) (((e.1 : ℝ) + 1 - α) / β) := by rwa [hL', hR']
    obtain ⟨_, hlt_next, _, himg_next⟩ := hstep.2 hLR'
    rw [hL', hR', ← hlow_b.2.2, ← hupp_b.2.2] at hlt_next himg_next
    exact ⟨hstep.1.mpr hLR', by simpa [Nat.add_assoc] using hlt_next,
      by simpa [Nat.add_assoc, v₀] using himg_next⟩

/-- If $M \ge 1$ bounds all match lengths strictly (`∀ n ≥ M`, $n$ lies in neither match-length
set), then every nonempty cylinder can be extended in at most $M + 1$ steps to an orbit-endpoint
interval $[T_{\alpha,\beta}^{p'}(0), \widetilde{T}_{\alpha,\beta}^{q'}(1))$ with
$p' \le M + 1$ and $q' \le M + 1$. -/
private lemma reduce_orbit_endpoints_le_bound (hα0 : 0 ≤ α) (hα1 : α < 1) (hβ : 1 < β)
    {M : ℕ} (hM1 : 1 ≤ M)
    (huM : M ∉ upperMatchLengths α β) (hvM : M ∉ lowerMatchLengths α β)
    {u : List (Fin (alphaBetaAlphabetSize α β))} (hne : (codingCylinder α β u).Nonempty) :
    ∃ (v₁ : List (Fin (alphaBetaAlphabetSize α β))) (p' q' : ℕ),
      v₁.length ≤ M + 1 ∧ p' ≤ M + 1 ∧ q' ≤ M + 1 ∧
      (codingCylinder α β (u ++ v₁)).Nonempty ∧
      lowerOrbit α β p' < upperOrbit α β q' ∧
      (alphaBetaTransform α β)^[(u ++ v₁).length] '' codingCylinder α β (u ++ v₁) =
        Set.Ico (lowerOrbit α β p') (upperOrbit α β q') := by
  have hβ0 : 0 < β := by linarith
  obtain ⟨p, q, ⟨hpq_lt, hpq_inv⟩, himg⟩ := exists_orbit_endpoints_with_matchInv hα0 hα1 hβ u hne
  by_cases hp_le : p ≤ M + 1
  · by_cases hq_le : q ≤ M + 1
    · exact ⟨[], p, q, Nat.zero_le _, hp_le, hq_le, by simpa using hne, hpq_lt, by simpa using himg⟩
    · have hq_gt : M + 1 < q := Nat.lt_of_not_ge hq_le
      have hp_le_M : p ≤ M ∧ ∀ r < p, lowerExpansion α β r = upperExpansion α β (q - p + r) := by
        rcases Nat.eq_zero_or_pos p with rfl | hp_pos
        · exact ⟨Nat.zero_le M, fun _ hr ↦ absurd hr (by omega)⟩
        · rcases hpq_inv hp_pos (by omega) with ⟨hqp, _⟩ | ⟨hpq, hmatch⟩
          · omega
          · refine ⟨?_, hmatch⟩
            by_contra hpM; exact hvM ⟨hM1, q - p, by omega, fun r hr ↦ hmatch r (by omega)⟩
      rcases hp_le_M with ⟨hpM, hp_match⟩
      have hex : ∃ m, m ≤ M - p ∧
          lowerExpansion α β (p + m) ≠ upperExpansion α β (q + m) := by
        by_contra! hall
        refine hvM ⟨hM1, q - p, by omega, fun r hr ↦ ?_⟩
        rcases lt_or_ge r p with hlt | hge
        · exact hp_match r hlt
        · have h1 := hall (r - p) (by omega)
          have hpr : p + (r - p) = r := Nat.add_sub_cancel' hge
          have hqr : q + (r - p) = q - p + r := by omega
          rwa [hpr, hqr] at h1
      classical
      let m := Nat.find hex
      have hm_le : m ≤ M - p := (Nat.find_spec hex).1
      have hm_ne : lowerExpansion α β (p + m) ≠ upperExpansion α β (q + m) := (Nat.find_spec hex).2
      have hm_eq : ∀ s < m, upperExpansion α β (q + s) = lowerExpansion α β (p + s) := fun s hs ↦ by
        have hmin := Nat.find_min hex hs; push Not at hmin; exact (hmin (hs.le.trans hm_le)).symm
      obtain ⟨hne_m, hLR_m, himg_m⟩ := step_common_digits hα0 hβ hne hpq_lt himg hm_eq
      let v₀ := List.ofFn (fun s : Fin m ↦ upperExpansion α β (q + s.1))
      have hlt_dig := lowerExpansion_lt_upperExpansion_of_orbit_lt hα0 hβ hLR_m hm_ne
      let e := lowerExpansion α β (p + m)
      have hlow_b := lowerExpansion_digit_bounds hα0 hβ (p + m)
      have hupp_b := upperExpansion_digit_bounds hα0 hβ (q + m)
      have he_lt_upp : (e.1 : ℝ) + 1 ≤ ((upperExpansion α β (q + m) : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Fin.lt_def.mp hlt_dig)
      have hp0 : 0 ≤ lowerOrbit α β (p + m) := (lowerOrbit_mem_Ico α β (p + m)).1
      have hq1 : upperOrbit α β (q + m) ≤ 1 := (upperOrbit_mem_Ioc hα0 hβ (q + m)).2
      have hL' : max (lowerOrbit α β (p + m)) (((e.1 : ℝ) - α) / β) = lowerOrbit α β (p + m) :=
        max_eq_left ((div_le_iff₀ hβ0).mpr (by linarith [hlow_b.1]))
      have hR' : min (upperOrbit α β (q + m)) (((e.1 : ℝ) + 1 - α) / β) =
          ((e.1 : ℝ) + 1 - α) / β :=
        min_eq_right ((div_le_iff₀ hβ0).mpr (by linarith [hupp_b.1, he_lt_upp]))
      have hLR' : max (lowerOrbit α β (p + m)) (((e.1 : ℝ) - α) / β) <
          min (upperOrbit α β (q + m)) (((e.1 : ℝ) + 1 - α) / β) := by
        rw [hL', hR', lt_div_iff₀ hβ0]; linarith [hlow_b.2.1]
      have hstep := image_codingCylinder_append_singleton hα0 hβ hp0 hq1 himg_m e
      obtain ⟨_, hlt_end, _, himg_end⟩ := hstep.2 hLR'
      have hright_one : β * (((e.1 : ℝ) + 1 - α) / β) + α - (e.1 : ℝ) = upperOrbit α β 0 := by
        change _ = (1 : ℝ); field_simp [hβ0.ne']; ring
      rw [hL', hR', ← hlow_b.2.2, hright_one] at hlt_end himg_end
      refine ⟨v₀ ++ [e], p + m + 1, 0, ?_, by omega, Nat.zero_le _, ?_, hlt_end, ?_⟩
      · rw [List.length_append, List.length_ofFn, List.length_singleton]; omega
      · rw [← List.append_assoc]; exact hstep.1.mpr hLR'
      · rw [← List.append_assoc]; exact himg_end
  · have hp_gt : M + 1 < p := Nat.lt_of_not_ge hp_le
    have hq_le_M : q ≤ M ∧ ∀ r < q, upperExpansion α β r = lowerExpansion α β (p - q + r) := by
      rcases Nat.eq_zero_or_pos q with rfl | hq_pos
      · exact ⟨Nat.zero_le M, fun _ hr ↦ absurd hr (by omega)⟩
      · rcases hpq_inv (by omega) hq_pos with ⟨hqp, hmatch⟩ | ⟨hpq, hmatch⟩
        · refine ⟨?_, hmatch⟩
          by_contra hqM; exact huM ⟨hM1, p - q, by omega, fun r hr ↦ hmatch r (by omega)⟩
        · exact absurd ⟨hM1, q - p, by omega, fun r hr ↦ hmatch r (by omega)⟩ hvM
    rcases hq_le_M with ⟨hqM, hq_match⟩
    have hex : ∃ m, m ≤ M - q ∧
        upperExpansion α β (q + m) ≠ lowerExpansion α β (p + m) := by
      by_contra! hall
      refine huM ⟨hM1, p - q, by omega, fun r hr ↦ ?_⟩
      rcases lt_or_ge r q with hlt | hge
      · exact hq_match r hlt
      · have h1 := hall (r - q) (by omega)
        have hqr : q + (r - q) = r := Nat.add_sub_cancel' hge
        have hpr : p + (r - q) = p - q + r := by omega
        rwa [hqr, hpr] at h1
    classical
    let m := Nat.find hex
    have hm_le : m ≤ M - q := (Nat.find_spec hex).1
    have hm_ne : upperExpansion α β (q + m) ≠ lowerExpansion α β (p + m) := (Nat.find_spec hex).2
    have hm_eq : ∀ s < m, upperExpansion α β (q + s) = lowerExpansion α β (p + s) := fun s hs ↦ by
      have hmin := Nat.find_min hex hs; push Not at hmin; exact hmin (hs.le.trans hm_le)
    obtain ⟨hne_m, hLR_m, himg_m⟩ := step_common_digits hα0 hβ hne hpq_lt himg hm_eq
    let v₀ := List.ofFn (fun s : Fin m ↦ upperExpansion α β (q + s.1))
    have hlt_dig := lowerExpansion_lt_upperExpansion_of_orbit_lt hα0 hβ hLR_m hm_ne.symm
    let e := upperExpansion α β (q + m)
    have hlow_b := lowerExpansion_digit_bounds hα0 hβ (p + m)
    have hupp_b := upperExpansion_digit_bounds hα0 hβ (q + m)
    have hlow_lt_e : ((lowerExpansion α β (p + m) : ℕ) : ℝ) + 1 ≤ (e.1 : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Fin.lt_def.mp hlt_dig)
    have hp0 : 0 ≤ lowerOrbit α β (p + m) := (lowerOrbit_mem_Ico α β (p + m)).1
    have hq1 : upperOrbit α β (q + m) ≤ 1 := (upperOrbit_mem_Ioc hα0 hβ (q + m)).2
    have hL' : max (lowerOrbit α β (p + m)) (((e.1 : ℝ) - α) / β) = ((e.1 : ℝ) - α) / β :=
      max_eq_right ((le_div_iff₀ hβ0).mpr (by linarith [hlow_b.2.1, hlow_lt_e]))
    have hR' : min (upperOrbit α β (q + m)) (((e.1 : ℝ) + 1 - α) / β) = upperOrbit α β (q + m) :=
      min_eq_left ((le_div_iff₀ hβ0).mpr (by linarith [hupp_b.2.1]))
    have hLR' : max (lowerOrbit α β (p + m)) (((e.1 : ℝ) - α) / β) <
        min (upperOrbit α β (q + m)) (((e.1 : ℝ) + 1 - α) / β) := by
      rw [hL', hR', div_lt_iff₀ hβ0]; linarith [hupp_b.1]
    have hstep := image_codingCylinder_append_singleton hα0 hβ hp0 hq1 himg_m e
    obtain ⟨_, hlt_end, _, himg_end⟩ := hstep.2 hLR'
    have hleft_zero : β * (((e.1 : ℝ) - α) / β) + α - (e.1 : ℝ) = lowerOrbit α β 0 := by
      change _ = (0 : ℝ); field_simp [hβ0.ne']; ring
    rw [hL', hR', hleft_zero, ← hupp_b.2.2] at hlt_end himg_end
    refine ⟨v₀ ++ [e], 0, q + m + 1, ?_, Nat.zero_le _, by omega, ?_, hlt_end, ?_⟩
    · rw [List.length_append, List.length_ofFn, List.length_singleton]; omega
    · rw [← List.append_assoc]; exact hstep.1.mpr hLR'
    · rw [← List.append_assoc]; exact himg_end

private noncomputable def unitDigit (α β : ℝ) (hα0 : 0 ≤ α) (hβ : 2 < β) :
    Fin (alphaBetaAlphabetSize α β) :=
  ⟨1, lt_of_lt_of_le (by decide : 1 < 3) (three_le_alphaBetaAlphabetSize hα0 hβ)⟩

/-- Appending digit `1` (`unitDigit`) when $\beta > 2$ preserves full cylinder image $[0, 1)$. -/
private lemma image_codingCylinder_append_unitDigit (hα0 : 0 ≤ α) (hα1 : α < 1) (hβ : 2 < β)
    {w : List (Fin (alphaBetaAlphabetSize α β))}
    (himg : (alphaBetaTransform α β)^[w.length] '' codingCylinder α β w = Set.Ico (0 : ℝ) 1) :
    (codingCylinder α β (w ++ [unitDigit α β hα0 hβ])).Nonempty ∧
      (alphaBetaTransform α β)^[(w ++ [unitDigit α β hα0 hβ]).length] ''
        codingCylinder α β (w ++ [unitDigit α β hα0 hβ]) = Set.Ico (0 : ℝ) 1 := by
  have hβ1 : 1 < β := by linarith
  have hβ0 : 0 < β := by linarith
  let e := unitDigit α β hα0 hβ
  have he_val : (e.1 : ℝ) = 1 := by simp [e, unitDigit]
  have hstep := image_codingCylinder_append_singleton hα0 hβ1 le_rfl le_rfl himg e
  have hL' : max (0 : ℝ) (((e.1 : ℝ) - α) / β) = ((1 : ℝ) - α) / β := by
    rw [he_val]; exact max_eq_right (div_nonneg (by linarith) hβ0.le)
  have hR' : min (1 : ℝ) (((e.1 : ℝ) + 1 - α) / β) = ((2 : ℝ) - α) / β := by
    rw [he_val, show (1 : ℝ) + 1 - α = 2 - α by ring]
    exact min_eq_right ((div_le_one hβ0).mpr (by linarith))
  have hLR : max (0 : ℝ) (((e.1 : ℝ) - α) / β) < min (1 : ℝ) (((e.1 : ℝ) + 1 - α) / β) := by
    rw [hL', hR']; exact (div_lt_div_iff_of_pos_right hβ0).mpr (by linarith)
  obtain ⟨_, _, _, himg'⟩ := hstep.2 hLR
  rw [hL', hR', he_val] at himg'
  have hc0 : β * (((1 : ℝ) - α) / β) + α - 1 = 0 := by field_simp [hβ0.ne']; ring
  have hd1 : β * (((2 : ℝ) - α) / β) + α - 1 = 1 := by field_simp [hβ0.ne']; ring
  rw [hc0, hd1] at himg'
  exact ⟨hstep.1.mpr hLR, himg'⟩

private lemma image_codingCylinder_append_replicate_unitDigit
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hβ : 2 < β)
    {w : List (Fin (alphaBetaAlphabetSize α β))}
    (himg : (alphaBetaTransform α β)^[w.length] '' codingCylinder α β w = Set.Ico (0 : ℝ) 1) :
    ∀ k : ℕ,
      (alphaBetaTransform α β)^[(w ++ List.replicate k (unitDigit α β hα0 hβ)).length] ''
        codingCylinder α β (w ++ List.replicate k (unitDigit α β hα0 hβ)) = Set.Ico (0 : ℝ) 1
  | 0 => by simpa using himg
  | k + 1 => by
    have ih := image_codingCylinder_append_replicate_unitDigit hα0 hα1 hβ himg k
    rw [List.replicate_succ', ← List.append_assoc]
    exact (image_codingCylinder_append_unitDigit hα0 hα1 hβ ih).2

/-- General one-step expansion lemma for $\beta > 2$: every nonempty interval $[c, d) \subseteq
[0, 1]$ either covers an entire interior branch (reaching $[0, 1)$ in one step) or admits a branch
expanding its length by at least $\beta / 2$. -/
private lemma step_expand_or_full_Ico (hα0 : 0 ≤ α) (hβ : 2 < β)
    {w : List (Fin (alphaBetaAlphabetSize α β))} {c d : ℝ}
    (hc0 : 0 ≤ c) (hcd : c < d) (hd1 : d ≤ 1)
    (himg : (alphaBetaTransform α β)^[w.length] '' codingCylinder α β w = Set.Ico c d) :
    ∃ e : Fin (alphaBetaAlphabetSize α β),
      (codingCylinder α β (w ++ [e])).Nonempty ∧
      ((alphaBetaTransform α β)^[(w ++ [e]).length] '' codingCylinder α β (w ++ [e]) =
          Set.Ico (0 : ℝ) 1 ∨
        ∃ c' d' : ℝ, 0 ≤ c' ∧ c' < d' ∧ d' ≤ 1 ∧ (β / 2) * (d - c) ≤ d' - c' ∧
          (alphaBetaTransform α β)^[(w ++ [e]).length] '' codingCylinder α β (w ++ [e]) =
            Set.Ico c' d') := by
  have hβ1 : 1 < β := by linarith
  have hβ0 : 0 < β := by linarith
  let z₀ := β * c + α; let z₁ := β * d + α
  have hz_diff : z₁ - z₀ = β * (d - c) := by dsimp [z₀, z₁]; ring
  have hz0_nonneg : 0 ≤ z₀ := by nlinarith
  have hz1_le_ceil : z₁ ≤ (alphaBetaAlphabetSize α β : ℝ) := by
    rw [alphaBetaAlphabetSize_eq_ceil hα0 hβ1]
    exact (show z₁ ≤ α + β by dsimp [z₁]; nlinarith).trans (Nat.le_ceil (α + β))
  let j₀ : ℕ := (⌊z₀⌋).toNat
  have hj0_int : (j₀ : ℤ) = ⌊z₀⌋ := Int.toNat_of_nonneg (Int.floor_nonneg.mpr hz0_nonneg)
  have hj0_le : (j₀ : ℝ) ≤ z₀ := by
    have h := Int.floor_le z₀; rwa [← hj0_int, Int.cast_natCast] at h
  have hz0_lt_j0 : z₀ < (j₀ : ℝ) + 1 := by
    have h := Int.lt_floor_add_one z₀; rwa [← hj0_int, Int.cast_natCast] at h
  have hj0_fin : j₀ < alphaBetaAlphabetSize α β := by
    exact_mod_cast (show (j₀ : ℝ) < (alphaBetaAlphabetSize α β : ℝ) by nlinarith)
  rcases le_or_gt ((j₀ : ℝ) + 2) z₁ with hcaseA | hnotA
  · have hj1_fin : j₀ + 1 < alphaBetaAlphabetSize α β := by
      exact_mod_cast (show ((j₀ + 1 : ℕ) : ℝ) < (alphaBetaAlphabetSize α β : ℝ) by
        push_cast; linarith)
    let e : Fin (alphaBetaAlphabetSize α β) := ⟨j₀ + 1, hj1_fin⟩
    have he_cast : (e.1 : ℝ) = (j₀ : ℝ) + 1 := by dsimp [e]; push_cast; rfl
    have hstep := image_codingCylinder_append_singleton hα0 hβ1 hc0 hd1 himg e
    have hL' : max c (((e.1 : ℝ) - α) / β) = ((e.1 : ℝ) - α) / β :=
      max_eq_right ((le_div_iff₀ hβ0).mpr (by rw [he_cast]; dsimp [z₀] at hz0_lt_j0; linarith))
    have hR' : min d (((e.1 : ℝ) + 1 - α) / β) = ((e.1 : ℝ) + 1 - α) / β :=
      min_eq_right ((div_le_iff₀ hβ0).mpr (by rw [he_cast]; dsimp [z₁] at hcaseA; linarith))
    have hLR : max c (((e.1 : ℝ) - α) / β) < min d (((e.1 : ℝ) + 1 - α) / β) := by
      rw [hL', hR']; exact (div_lt_div_iff_of_pos_right hβ0).mpr (by linarith)
    obtain ⟨_, _, _, himg'⟩ := hstep.2 hLR; rw [hL', hR'] at himg'
    have hc'0 : β * (((e.1 : ℝ) - α) / β) + α - (e.1 : ℝ) = 0 := by field_simp [hβ0.ne']; ring
    have hd'1 : β * (((e.1 : ℝ) + 1 - α) / β) + α - (e.1 : ℝ) = 1 := by field_simp [hβ0.ne']; ring
    rw [hc'0, hd'1] at himg'
    exact ⟨e, hstep.1.mpr hLR, Or.inl himg'⟩
  · have hbranch : ∀ e : Fin (alphaBetaAlphabetSize α β),
        (d - c) / 2 ≤ min d (((e.1 : ℝ) + 1 - α) / β) - max c (((e.1 : ℝ) - α) / β) →
        (codingCylinder α β (w ++ [e])).Nonempty ∧
          ∃ c' d' : ℝ, 0 ≤ c' ∧ c' < d' ∧ d' ≤ 1 ∧ (β / 2) * (d - c) ≤ d' - c' ∧
            (alphaBetaTransform α β)^[(w ++ [e]).length] '' codingCylinder α β (w ++ [e]) =
              Set.Ico c' d' := fun e hlen_ge ↦ by
      have hstep := image_codingCylinder_append_singleton hα0 hβ1 hc0 hd1 himg e
      have hLR : max c (((e.1 : ℝ) - α) / β) < min d (((e.1 : ℝ) + 1 - α) / β) := by linarith
      obtain ⟨hc'0, hc'd', hd'1, himg'⟩ := hstep.2 hLR
      exact ⟨hstep.1.mpr hLR, _, _, hc'0, hc'd', hd'1, by nlinarith, himg'⟩
    rcases le_or_gt z₁ ((j₀ : ℝ) + 1) with hcaseB | hcaseC
    · let e : Fin (alphaBetaAlphabetSize α β) := ⟨j₀, hj0_fin⟩
      have he_cast : (e.1 : ℝ) = (j₀ : ℝ) := rfl
      have hL' : max c (((e.1 : ℝ) - α) / β) = c :=
        max_eq_left ((div_le_iff₀ hβ0).mpr (by rw [he_cast]; dsimp [z₀] at hj0_le; linarith))
      have hR' : min d (((e.1 : ℝ) + 1 - α) / β) = d :=
        min_eq_left ((le_div_iff₀ hβ0).mpr (by rw [he_cast]; dsimp [z₁] at hcaseB; linarith))
      obtain ⟨hne', hex'⟩ := hbranch e (by rw [hL', hR']; linarith)
      exact ⟨e, hne', Or.inr hex'⟩
    · rcases le_or_gt ((z₁ - z₀) / 2) (((j₀ : ℝ) + 1) - z₀) with hleft | hright
      · let e : Fin (alphaBetaAlphabetSize α β) := ⟨j₀, hj0_fin⟩
        have he_cast : (e.1 : ℝ) = (j₀ : ℝ) := rfl
        have hL' : max c (((e.1 : ℝ) - α) / β) = c :=
          max_eq_left ((div_le_iff₀ hβ0).mpr (by rw [he_cast]; dsimp [z₀] at hj0_le; linarith))
        have hR' : min d (((e.1 : ℝ) + 1 - α) / β) = ((e.1 : ℝ) + 1 - α) / β :=
          min_eq_right ((div_le_iff₀ hβ0).mpr (by rw [he_cast]; dsimp [z₁] at hcaseC; linarith))
        have hge : (d - c) / 2 ≤ (((e.1 : ℝ) + 1 - α) / β) - c := by
          have hhalf : β * ((d - c) / 2) ≤ (j₀ : ℝ) + 1 - z₀ := by linarith
          have h1 : (((e.1 : ℝ) + 1 - α) / β) - c = ((j₀ : ℝ) + 1 - z₀) / β := by
            rw [he_cast]; dsimp [z₀]; field_simp [hβ0.ne']; ring
          rw [h1]; exact (le_div_iff₀' hβ0).mpr hhalf
        obtain ⟨hne', hex'⟩ := hbranch e (by rwa [hL', hR'])
        exact ⟨e, hne', Or.inr hex'⟩
      · have hj1_fin : j₀ + 1 < alphaBetaAlphabetSize α β := by
          exact_mod_cast (show ((j₀ + 1 : ℕ) : ℝ) < (alphaBetaAlphabetSize α β : ℝ) by
            push_cast; linarith)
        let e : Fin (alphaBetaAlphabetSize α β) := ⟨j₀ + 1, hj1_fin⟩
        have he_cast : (e.1 : ℝ) = (j₀ : ℝ) + 1 := by dsimp [e]; push_cast; rfl
        have hL' : max c (((e.1 : ℝ) - α) / β) = ((e.1 : ℝ) - α) / β :=
          max_eq_right ((le_div_iff₀ hβ0).mpr (by rw [he_cast]; dsimp [z₀] at hz0_lt_j0; linarith))
        have hR' : min d (((e.1 : ℝ) + 1 - α) / β) = d :=
          min_eq_left ((le_div_iff₀ hβ0).mpr (by rw [he_cast]; dsimp [z₁] at hnotA; linarith))
        have hge : (d - c) / 2 ≤ d - (((e.1 : ℝ) - α) / β) := by
          have hhalf : β * ((d - c) / 2) ≤ z₁ - ((j₀ : ℝ) + 1) := by linarith
          have h1 : d - (((e.1 : ℝ) - α) / β) = (z₁ - ((j₀ : ℝ) + 1)) / β := by
            rw [he_cast]; dsimp [z₁]; field_simp [hβ0.ne']; ring
          rw [h1]; exact (le_div_iff₀' hβ0).mpr hhalf
        obtain ⟨hne', hex'⟩ := hbranch e (by rwa [hL', hR'])
        exact ⟨e, hne', Or.inr hex'⟩

private lemma iterate_expand_or_full_Ico (hα0 : 0 ≤ α) (hα1 : α < 1) (hβ : 2 < β)
    {w : List (Fin (alphaBetaAlphabetSize α β))} {c d : ℝ}
    (hc0 : 0 ≤ c) (hcd : c < d) (hd1 : d ≤ 1) (hne : (codingCylinder α β w).Nonempty)
    (himg : (alphaBetaTransform α β)^[w.length] '' codingCylinder α β w = Set.Ico c d) :
    ∀ k : ℕ, ∃ v : List (Fin (alphaBetaAlphabetSize α β)),
      v.length = k ∧ (codingCylinder α β (w ++ v)).Nonempty ∧
      ((alphaBetaTransform α β)^[(w ++ v).length] '' codingCylinder α β (w ++ v) =
          Set.Ico (0 : ℝ) 1 ∨
        ∃ c' d' : ℝ, 0 ≤ c' ∧ c' < d' ∧ d' ≤ 1 ∧ (β / 2) ^ k * (d - c) ≤ d' - c' ∧
          (alphaBetaTransform α β)^[(w ++ v).length] '' codingCylinder α β (w ++ v) =
            Set.Ico c' d')
  | 0 => ⟨[], rfl, by simpa using hne,
      Or.inr ⟨c, d, hc0, hcd, hd1, by simp, by simpa using himg⟩⟩
  | k + 1 => by
    obtain ⟨v, hv_len, hne_v, hfull | ⟨c', d', hc'0, hc'd', hd'1, hgrow, himg_v⟩⟩ :=
      iterate_expand_or_full_Ico hα0 hα1 hβ hc0 hcd hd1 hne himg k
    · obtain ⟨hne_u, himg_u⟩ := image_codingCylinder_append_unitDigit hα0 hα1 hβ hfull
      rw [List.append_assoc] at hne_u himg_u
      exact ⟨v ++ [unitDigit α β hα0 hβ], by simp [hv_len], hne_u, Or.inl himg_u⟩
    · obtain ⟨e, hne_e, hfull_e | ⟨c'', d'', hc''0, hc''d'', hd''1, hgrow_e, himg_e⟩⟩ :=
        step_expand_or_full_Ico hα0 hβ hc'0 hc'd' hd'1 himg_v
      · rw [List.append_assoc] at hne_e hfull_e
        exact ⟨v ++ [e], by simp [hv_len], hne_e, Or.inl hfull_e⟩
      · rw [List.append_assoc] at hne_e himg_e
        refine ⟨v ++ [e], by simp [hv_len], hne_e,
          Or.inr ⟨c'', d'', hc''0, hc''d'', hd''1, ?_, himg_e⟩⟩
        have hmul := mul_le_mul_of_nonneg_left hgrow (show 0 ≤ β / 2 by linarith)
        rw [pow_succ']; linarith

private lemma one_add_mul_le_pow {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ n : ℕ, 1 + (n : ℝ) * δ ≤ (1 + δ) ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := one_add_mul_le_pow hδ n
    have hmul : (1 + (n : ℝ) * δ) * (1 + δ) ≤ (1 + δ) ^ (n + 1) := by rw [pow_succ]; nlinarith
    have hnn : 0 ≤ (n : ℝ) * δ * δ := by positivity
    have hexp : (1 + (n : ℝ) * δ) * (1 + δ) =
        1 + ((n : ℝ) + 1) * δ + (n : ℝ) * δ * δ := by ring
    push_cast; linarith

private lemma exists_pow_mul_gt_one {r η : ℝ} (hr : 1 < r) (hη : 0 < η) :
    ∃ S : ℕ, 1 < r ^ S * η := by
  let δ := r - 1
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hηδ : 0 < η * δ := mul_pos hη hδ
  obtain ⟨S, hS⟩ := exists_nat_gt (1 / (η * δ))
  have hgt : 1 < (S : ℝ) * (η * δ) := (div_lt_iff₀ hηδ).mp hS
  have hbern : 1 + (S : ℝ) * δ ≤ r ^ S := by simpa [δ] using one_add_mul_le_pow hδ.le S
  have hmul := mul_le_mul_of_nonneg_right hbern hη.le
  exact ⟨S, by nlinarith⟩

private lemma hasSubshiftSpecification_of_bddAbove_matchLengths
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hβ : 2 < β)
    (hu : BddAbove (upperMatchLengths α β)) (hv : BddAbove (lowerMatchLengths α β)) :
    HasSubshiftSpecification (alphaBetaShift α β) := by
  have hβ1 : 1 < β := by linarith
  rcases hu with ⟨M₁, hM₁⟩; rcases hv with ⟨M₂, hM₂⟩
  let M : ℕ := max 1 (max M₁ M₂ + 1)
  have hM1 : 1 ≤ M := le_max_left _ _
  have huM : M ∉ upperMatchLengths α β := fun h ↦ by have := hM₁ h; omega
  have hvM : M ∉ lowerMatchLengths α β := fun h ↦ by have := hM₂ h; omega
  classical
  let F : Finset (ℕ × ℕ) :=
    (Finset.range (M + 2) ×ˢ Finset.range (M + 2)).filter
      (fun pq ↦ lowerOrbit α β pq.1 < upperOrbit α β pq.2)
  have h00_mem : ((0 : ℕ), (0 : ℕ)) ∈ F := by
    simp only [F, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by omega, by omega⟩, zero_lt_one⟩
  have hF_ne : F.Nonempty := ⟨(0, 0), h00_mem⟩
  let gaps : Finset ℝ := F.image (fun pq ↦ upperOrbit α β pq.2 - lowerOrbit α β pq.1)
  let η : ℝ := gaps.min' (hF_ne.image _)
  have hη_pos : 0 < η := by
    rcases Finset.mem_image.mp (Finset.min'_mem gaps (hF_ne.image _)) with ⟨pq, hpqF, h_eq⟩
    have hlt : lowerOrbit α β pq.1 < upperOrbit α β pq.2 := (Finset.mem_filter.mp hpqF).2
    linarith
  obtain ⟨S, hS⟩ := exists_pow_mul_gt_one (r := β / 2) (by linarith) hη_pos
  let t : ℕ := (M + 1) + S
  refine ⟨t, hasSubshiftSpecificationWith_of_forall_prependWord (by omega) fun u hu_lang ↦ ?_⟩
  have hu_cyl := (mem_subshiftLanguage_alphaBetaShift_iff α β |>.mp hu_lang).2
  obtain ⟨v₁, p', q', hv₁_len, hp'_le, hq'_le, hne₁, hLR₁, himg₁⟩ :=
    reduce_orbit_endpoints_le_bound hα0 hα1 hβ1 hM1 huM hvM hu_cyl
  have hpq'_mem : (p', q') ∈ F := by
    simp only [F, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by omega, by omega⟩, hLR₁⟩
  have hη_le : η ≤ upperOrbit α β q' - lowerOrbit α β p' :=
    Finset.min'_le gaps _ (Finset.mem_image_of_mem _ hpq'_mem)
  have hp'0 : 0 ≤ lowerOrbit α β p' := (lowerOrbit_mem_Ico α β p').1
  have hq'1 : upperOrbit α β q' ≤ 1 := (upperOrbit_mem_Ioc hα0 hβ1 q').2
  obtain ⟨v₂, hv₂_len, _, hfull₂ | ⟨c', d', hc'0, _, hd'1, hgrow, _⟩⟩ :=
    iterate_expand_or_full_Ico hα0 hα1 hβ hp'0 hLR₁ hq'1 hne₁ himg₁ S
  · let pad := List.replicate ((M + 1) - v₁.length) (unitDigit α β hα0 hβ)
    let v := v₁ ++ v₂ ++ pad
    have hv_len : v.length = t := by
      dsimp [v, pad, t]; rw [List.length_append, List.length_append, hv₂_len, List.length_replicate]
      omega
    have hfull_pad :=
      image_codingCylinder_append_replicate_unitDigit hα0 hα1 hβ hfull₂ ((M + 1) - v₁.length)
    have hassoc : u ++ v₁ ++ v₂ ++ pad = u ++ v := by simp [v, List.append_assoc]
    rw [hassoc] at hfull_pad
    exact ⟨v, hv_len, fun y hy ↦
      prependWord_mem_alphaBetaShift_of_image_codingCylinder hfull_pad hy⟩
  · exfalso
    have hpow_pos : 0 < (β / 2) ^ S := pow_pos (by linarith) S
    have h1 := mul_le_mul_of_nonneg_left hη_le hpow_pos.le
    linarith
end Sufficiency

/-! ### Main specification criterion and empty-match-set corollaries -/

/-- **Endpoint match-length criterion for specification of $(\alpha,\beta)$-shifts**: for
$0 \le \alpha < 1$ and $\beta > 2$, $\Sigma_{\alpha,\beta}$ satisfies `HasSubshiftSpecification`
if and only if both $D(\underline{u}^{\alpha,\beta})$ and $D(\underline{v}^{\alpha,\beta})$ are
bounded above. -/
theorem hasSubshiftSpecification_alphaBetaShift_iff {α β : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hβ : 2 < β) :
    HasSubshiftSpecification (alphaBetaShift α β) ↔
      BddAbove (upperMatchLengths α β) ∧ BddAbove (lowerMatchLengths α β) := by
  refine ⟨fun ⟨t, hspec⟩ ↦ ?_, fun ⟨hu, hv⟩ ↦
    hasSubshiftSpecification_of_bddAbove_matchLengths hα0 hα1 hβ hu hv⟩
  obtain ⟨hu, hv⟩ :=
    bddAbove_matchLengths_of_hasSubshiftSpecificationWith hα0 hα1 (by linarith) hspec
  exact ⟨⟨t, hu⟩, ⟨t, hv⟩⟩

/-- If both $D(\underline{u}^{\alpha,\beta})$ and $D(\underline{v}^{\alpha,\beta})$ are empty for
$0 \le \alpha < 1$ and $\beta > 2$, then $\Sigma_{\alpha,\beta}$ has the specification property. -/
theorem hasSubshiftSpecification_alphaBetaShift_of_eq_empty {α β : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hβ : 2 < β)
    (hu : upperMatchLengths α β = ∅) (hv : lowerMatchLengths α β = ∅) :
    HasSubshiftSpecification (alphaBetaShift α β) :=
  (hasSubshiftSpecification_alphaBetaShift_iff hα0 hα1 hβ).mpr
    ⟨hu ▸ bddAbove_empty, hv ▸ bddAbove_empty⟩

/-- Concrete interior-parameter benchmark: for $\alpha = 1/3 \in (0, 1)$ and $\beta = 3 > 2$, the
endpoint expansions are $\underline{u}^{1/3, 3} = 0 1^\infty$ and
$\underline{v}^{1/3, 3} = 3 1^\infty$, so both match-length sets are empty and
$\Sigma_{1/3, 3}$ has the specification property. -/
theorem hasSubshiftSpecification_alphaBetaShift_one_third_three :
    HasSubshiftSpecification (alphaBetaShift (1 / 3) 3) := by
  have hα0 : (0 : ℝ) ≤ 1 / 3 := by norm_num
  have hα1 : (1 / 3 : ℝ) < 1 := by norm_num
  have hβ1 : (1 : ℝ) < 3 := by norm_num
  have hβ2 : (2 : ℝ) < 3 := by norm_num
  have hlow := lowerExpansion_eq_of_orbit hα0 hβ1
    (u := fun n ↦ if n = 0 then 0 else 1) (x := fun n ↦ if n = 0 then 0 else 1 / 3) rfl
    (fun n ↦ by split_ifs <;> constructor <;> norm_num)
    (fun n ↦ by rcases n with _ | n <;> norm_num)
  have hupp := upperExpansion_eq_of_orbit hα0 hβ1
    (v := fun n ↦ if n = 0 then 3 else 1) (y := fun n ↦ if n = 0 then 1 else 1 / 3) rfl
    (fun n ↦ by split_ifs <;> constructor <;> norm_num)
    (fun n ↦ by rcases n with _ | n <;> norm_num)
  refine hasSubshiftSpecification_alphaBetaShift_of_eq_empty hα0 hα1 hβ2
    (upperMatchLengths_eq_empty_of_forall_ne fun j hj heq ↦ ?_)
    (lowerMatchLengths_eq_empty_of_forall_ne fun j hj heq ↦ ?_)
  · have h1 := congrArg Fin.val heq
    rw [(hupp 0).2, (hlow j).2] at h1
    have hj0 : j ≠ 0 := by omega
    simp [hj0] at h1
  · have h1 := congrArg Fin.val heq
    rw [(hlow 0).2, (hupp j).2] at h1
    have hj0 : j ≠ 0 := by omega
    simp [hj0] at h1

end Papers.arxiv_2403_14230
