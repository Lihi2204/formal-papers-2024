module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhefan Li, Pingyi Fan, "Multi-answer
   Constrained Optimal Querying: Maximum Information Gain Coding", arXiv:2405.16753 (v1),
   https://arxiv.org/abs/2405.16753v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16753.DecisionTree

/-!
# Near-Optimality of Unconstrained Maximum Information Gain Coding (MIGC)

Formalizes the symbol-by-symbol codeword length bound and expected query-length optimality bounds
for unconstrained $D$-ary Maximum Information Gain Coding (`arXiv:2405.16753v1`, Section III-C):
- **Lemma 2** (`lemma_two_codeLength_le_shannonCodeLength`, `lemma_two_ceil_log_form`): every
  symbol `x : X` in a valid unconstrained MIGC decision tree satisfies
  $L_D(x) \le \lceil -\log_D p(x) \rceil$, i.e., its MIGC codeword is no longer than its
  Shannon ceiling codeword;
- **Remark 1** (`remark_one_root_contradiction`): root-node mass contradiction
  $1 + p_{k+1(1)} \le 1$ closing the downward induction in Lemma 2;
- **Theorem 1** (`theorem_one_expectedCodeLength_le_shannon`): the expected codeword length of
  unconstrained MIGC satisfies $L_m \le L_s$;
- **Corollary 1** (`corollary_one_expectedCodeLength_lt_entropy_add_one`) and
  `migc_expectedCodeLength_sandwiched`: $H_D(p) \le L_m < H_D(p) + 1$.

## Main declarations
- `remark_one_root_contradiction`
- `lemma_two_codeLength_le_shannonCodeLength`, `lemma_two_ceil_log_form`
- `theorem_one_expectedCodeLength_le_shannon`
- `corollary_one_expectedCodeLength_lt_entropy_add_one`
- `migc_expectedCodeLength_sandwiched`

## Source correspondence
In `MIGC.tex` (`arXiv:2405.16753v1`, Section III-C):
- Theorem 1 (`MIGC.tex:358-360`): `theorem_one_expectedCodeLength_le_shannon`
- Corollary 1 (`MIGC.tex:364-366`): `corollary_one_expectedCodeLength_lt_entropy_add_one`,
  `migc_expectedCodeLength_sandwiched`
- Lemma 2 (`MIGC.tex:372-374`, proof `MIGC.tex:384-464`, Figure 4 `proof2.png`):
  `lemma_two_codeLength_le_shannonCodeLength`, `lemma_two_ceil_log_form`
- Remark 1 (`MIGC.tex:397-399`): `remark_one_root_contradiction`

## Formalization Notes
Repairs the Section III-C discrepancies documented in `README.md#formalization-notes` and
`Papers/arxiv_2405_16753/Errata.lean`: Lemma 2 (`MIGC.tex:373`) is repaired from
$\lceil \log p \rceil$ to $\lceil -\log_D p \rceil$, its proof (`MIGC.tex:387-399`) relaxes
strict sibling ordering $p_{n(i)} < p_{n(j)}$ to non-strict $p_{n(i)} \le p_{n(j)}$ and
restricts $p_{k+1(1)}$ to strictly positive-mass parts so $p_{k+1(1)} > 0$ holds when $D$
exceeds the support size, and Corollary 1 (`MIGC.tex:364-366`) uses explicit base-$D$ entropy.
-/

public section

noncomputable section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2405_16753

section Helpers

variable {X : Type*} {D : ℕ}

private lemma support_nodeAlong_take_succ_subset [DecidableEq X] {t : DecisionTree D X}
    (hval : t.IsValidTree) {x : X} (hx : x ∈ t.support) {m : ℕ} (hm : m < t.codeLength x) :
    (t.nodeAlong ((t.codeword x).take (m + 1))).support ⊆
      (t.nodeAlong ((t.codeword x).take m)).support := by
  obtain ⟨ch, hnode, _, hnext⟩ := DecisionTree.nodeAlong_take_eq_branch hval hx hm
  rw [hnode, hnext, DecisionTree.support_branch]
  exact Finset.subset_biUnion_of_mem (fun j ↦ (ch j).support) (Finset.mem_univ _)

private lemma support_nodeAlong_take_anti [DecidableEq X] {t : DecisionTree D X}
    (hval : t.IsValidTree) {x : X} (hx : x ∈ t.support) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ t.codeLength x) :
    (t.nodeAlong ((t.codeword x).take b)).support ⊆
      (t.nodeAlong ((t.codeword x).take a)).support := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := support_nodeAlong_take_succ_subset hval hx (m := a + k) (by omega)
    have hprev := ih (by omega) (by omega)
    simpa [Nat.add_assoc] using hstep.trans hprev

private lemma inv_pow_le_toReal_of_shannonCodeLength_le {D : ℕ} (hD : 2 ≤ D) {p : PMF X}
    {x : X} (hp : p x ≠ 0) {k : ℕ} (hsk : InformationTheory.shannonCodeLength D p x ≤ k) :
    (1 / (D : ℝ)) ^ k ≤ (p x).toReal := by
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hlogD_pos : 0 < Real.log D := Real.log_pos (by exact_mod_cast (by omega : 1 < D))
  have hpx_pos : 0 < (p x).toReal := ENNReal.toReal_pos hp (p.apply_ne_top x)
  rw [InformationTheory.shannonCodeLength_of_ne_zero D hp, Nat.ceil_le] at hsk
  have hmul : -Real.log (p x).toReal ≤ (k : ℝ) * Real.log D :=
    (div_le_iff₀ hlogD_pos).mp hsk
  have hexp : Real.exp (-(k : ℝ) * Real.log D) ≤ Real.exp (Real.log (p x).toReal) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [Real.exp_log hpx_pos] at hexp
  have hexp_lhs : Real.exp (-(k : ℝ) * Real.log D) = (1 / (D : ℝ)) ^ k := by
    rw [show -(k : ℝ) * Real.log D = (k : ℝ) * (-Real.log D) by ring,
      Real.exp_nat_mul, Real.exp_neg, Real.exp_log hD_pos, ← one_div]
  rwa [hexp_lhs] at hexp

end Helpers

section Optimality

variable {X : Type*}

/-- **Remark 1 (`arXiv:2405.16753v1`, Section III-C)**: at the root node ($n = 0$), the inductive
lower bound $p_{0(1)} \ge 1 + p_{k+1(1)}$ contradicts $p_{0(1)} = 1$ and $p_{k+1(1)} > 0$. -/
theorem remark_one_root_contradiction {δ : ℝ} (hδ : 0 < δ) (hle : (1 : ℝ) + δ ≤ 1) : False := by
  linarith

/-- **Lemma 2 (`arXiv:2405.16753v1`, Section III-C)**: in any valid unconstrained $D$-ary MIGC
decision tree ($D \ge 2$) for a full-support distribution `p : PMF X`, the codeword length of
every symbol `x : X` is at most its Shannon ceiling codeword length
$\lceil -\log_D p(x) \rceil$. -/
theorem lemma_two_codeLength_le_shannonCodeLength [Fintype X] [DecidableEq X] {D : ℕ}
    (hD : 2 ≤ D) {p : PMF X} (hp : ∀ x : X, p x ≠ 0) {t : DecisionTree D X}
    (hmigc : t.IsMIGCTree p) (hval : t.IsValidFor (Finset.univ : Finset X)) (x : X) :
    t.codeLength x ≤ InformationTheory.shannonCodeLength D p x := by
  classical
  rw [DecisionTree.isValidFor_iff] at hval
  by_contra hnot
  push Not at hnot
  set L : ℕ := t.codeLength x
  set k : ℕ := L - 1
  have hL_eq : L = k + 1 := by omega
  have hsk : InformationTheory.shannonCodeLength D p x ≤ k := by omega
  have hpx_ge : (1 / (D : ℝ)) ^ k ≤ (p x).toReal :=
    inv_pow_le_toReal_of_shannonCodeLength_le hD (hp x) hsk
  have hx_supp : x ∈ t.support := hval.2.symm ▸ Finset.mem_univ x
  have hk_lt : k < t.codeLength x := by omega
  obtain ⟨ch_k, hVk_eq, hx_jk, _⟩ := DecisionTree.nodeAlong_take_eq_branch hval.1 hx_supp hk_lt
  set j_star : Fin D := (t.codeword x)[k]'(by simpa [DecisionTree.codeLength_def] using hk_lt)
  have hmigc_k : (t.nodeAlong ((t.codeword x).take k)).IsMIGCTree p :=
    DecisionTree.isMIGCTree_nodeAlong_take hmigc hx_supp (by omega)
  rw [hVk_eq, DecisionTree.isMIGCTree_branch] at hmigc_k
  obtain ⟨hcard_k, _, ⟨S_k, hSk_parts, hSk_opt⟩, _⟩ := hmigc_k
  obtain ⟨_, j₁, j₂, hj₁₂, hpos₁, hpos₂⟩ :=
    hSk_opt.exists_two_pos_parts hD hcard_k (fun y _ ↦ hp y)
  have hj_min_ex : ∃ j_min : Fin D, j_min ≠ j_star ∧ 0 < subsetProb p (S_k.parts j_min) := by
    by_cases hj₁ : j₁ = j_star
    · exact ⟨j₂, hj₁ ▸ hj₁₂.symm, hpos₂⟩
    · exact ⟨j₁, hj₁, hpos₁⟩
  obtain ⟨j_min, hj_min_ne, hδ⟩ := hj_min_ex
  set δ : ℝ := subsetProb p (S_k.parts j_min)
  have hj_star_ge : (1 / (D : ℝ)) ^ k ≤ subsetProb p (S_k.parts j_star) := by
    have hx_part : x ∈ S_k.parts j_star := by rw [hSk_parts]; exact hx_jk
    have hmono := subsetProb_mono p (Finset.singleton_subset_iff.mpr hx_part)
    rw [subsetProb_singleton] at hmono
    exact hpx_ge.trans hmono
  have hind : ∀ d ≤ k,
      (1 / (D : ℝ)) ^ (k - d) + δ ≤
        subsetProb p (t.nodeAlong ((t.codeword x).take (k - d))).support := by
    intro d
    induction d with
    | zero =>
      intro _
      simp only [Nat.sub_zero]
      rw [hVk_eq]
      have hdisj_parts : Disjoint (S_k.parts j_star) (S_k.parts j_min) :=
        S_k.disjoint hj_min_ne.symm
      have hunion_sub : S_k.parts j_star ∪ S_k.parts j_min ⊆ (DecisionTree.branch ch_k).support :=
        Finset.union_subset (S_k.parts_subset j_star) (S_k.parts_subset j_min)
      have hmono := subsetProb_mono p hunion_sub
      rw [subsetProb_union_of_disjoint p hdisj_parts] at hmono
      linarith
    | succ d ih =>
      intro hd1
      set m : ℕ := k - (d + 1)
      have hkd : k - d = m + 1 := by omega
      have hIH : (1 / (D : ℝ)) ^ (m + 1) + δ ≤
          subsetProb p (t.nodeAlong ((t.codeword x).take (m + 1))).support := by
        simpa [hkd] using ih (by omega)
      have hm_lt : m < t.codeLength x := by omega
      obtain ⟨ch_m, hVm_eq, _, hVm1_eq⟩ :=
        DecisionTree.nodeAlong_take_eq_branch hval.1 hx_supp hm_lt
      set j_m : Fin D :=
        (t.codeword x)[m]'(by simpa [DecisionTree.codeLength_def] using hm_lt)
      have hmigc_m : (t.nodeAlong ((t.codeword x).take m)).IsMIGCTree p :=
        DecisionTree.isMIGCTree_nodeAlong_take hmigc hx_supp (by omega)
      rw [hVm_eq, DecisionTree.isMIGCTree_branch] at hmigc_m
      obtain ⟨_, _, ⟨S_m, hSm_parts, hSm_opt⟩, _⟩ := hmigc_m
      have hSm_jm_eq : S_m.parts j_m = (t.nodeAlong ((t.codeword x).take (m + 1))).support := by
        rw [hSm_parts j_m, hVm1_eq]
      have hSm_jm_ge : (1 / (D : ℝ)) ^ (m + 1) + δ ≤ subsetProb p (S_m.parts j_m) := by
        rwa [hSm_jm_eq]
      have hA_sub_Sm : S_k.parts j_min ⊆ S_m.parts j_m := by
        rw [hSm_jm_eq]
        have h1 : S_k.parts j_min ⊆ (t.nodeAlong ((t.codeword x).take k)).support := by
          rw [hVk_eq]
          exact S_k.parts_subset j_min
        have h2 := support_nodeAlong_take_anti hval.1 hx_supp (a := m + 1) (b := k)
          (by omega) (by omega)
        exact h1.trans h2
      have hother_ge : ∀ s : Fin D, s ≠ j_m →
          (1 / (D : ℝ)) ^ (m + 1) ≤ subsetProb p (S_m.parts s) := by
        intro s hs_ne
        have hbal := hSm_opt.prob_sub_le_of_subset hs_ne.symm hA_sub_Sm hδ
        linarith
      have hsum_parts : subsetProb p (DecisionTree.branch ch_m).support =
          ∑ j : Fin D, subsetProb p (S_m.parts j) :=
        (sum_subsetProb_parts p S_m).symm
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j_m)] at hsum_parts
      have herase_ge : ((D - 1 : ℕ) : ℝ) * (1 / (D : ℝ)) ^ (m + 1) ≤
          ∑ j ∈ Finset.univ.erase j_m, subsetProb p (S_m.parts j) := by
        have hcard_erase : (Finset.univ.erase j_m).card = D - 1 := by
          simp
        calc ((D - 1 : ℕ) : ℝ) * (1 / (D : ℝ)) ^ (m + 1)
            = ∑ _ ∈ Finset.univ.erase j_m, (1 / (D : ℝ)) ^ (m + 1) := by
              rw [Finset.sum_const, hcard_erase, nsmul_eq_mul]
          _ ≤ ∑ j ∈ Finset.univ.erase j_m, subsetProb p (S_m.parts j) :=
              Finset.sum_le_sum fun s hs ↦ hother_ge s (Finset.mem_erase.mp hs).1
      have hD_pos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
      have hDm1_cast : ((D - 1 : ℕ) : ℝ) = (D : ℝ) - 1 := by
        simpa using Nat.cast_sub (show 1 ≤ D by omega)
      rw [hDm1_cast] at herase_ge
      have hpow_step : (D : ℝ) * (1 / (D : ℝ)) ^ (m + 1) = (1 / (D : ℝ)) ^ m := by
        rw [pow_succ', ← mul_assoc, mul_one_div_cancel hD_pos.ne', one_mul]
      change (1 / (D : ℝ)) ^ m + δ ≤
        subsetProb p (t.nodeAlong ((t.codeword x).take m)).support
      rw [hVm_eq, hsum_parts]
      nlinarith
  have hroot := hind k le_rfl
  simp only [Nat.sub_self, pow_zero, List.take_zero, DecisionTree.nodeAlong_nil, hval.2,
    subsetProb_univ] at hroot
  exact remark_one_root_contradiction hδ hroot

/-- **Lemma 2 (explicit ceiling-logarithm form, `arXiv:2405.16753v1`, Section III-C)**: every
symbol `x : X` in a valid unconstrained $D$-ary MIGC decision tree satisfies
$L_D(x) \le \lceil -\log p(x) / \log D \rceil$. -/
theorem lemma_two_ceil_log_form [Fintype X] [DecidableEq X] {D : ℕ}
    (hD : 2 ≤ D) {p : PMF X} (hp : ∀ x : X, p x ≠ 0) {t : DecisionTree D X}
    (hmigc : t.IsMIGCTree p) (hval : t.IsValidFor (Finset.univ : Finset X)) (x : X) :
    (t.codeLength x : ℝ) ≤ ⌈-Real.log (p x).toReal / Real.log D⌉₊ := by
  have hle := lemma_two_codeLength_le_shannonCodeLength hD hp hmigc hval x
  rw [InformationTheory.shannonCodeLength_of_ne_zero D (hp x)] at hle
  exact Nat.cast_le.mpr hle

/-- **Theorem 1 (`arXiv:2405.16753v1`, Section III-C)**: for $D \ge 2$ and any full-support
distribution `p : PMF X`, the expected codeword length $L_m$ of any valid unconstrained MIGC
decision tree is at most the expected codeword length $L_s$ of Shannon coding. -/
theorem theorem_one_expectedCodeLength_le_shannon [Fintype X] [DecidableEq X] {D : ℕ}
    (hD : 2 ≤ D) {p : PMF X} (hp : ∀ x : X, p x ≠ 0) {t : DecisionTree D X}
    (hmigc : t.IsMIGCTree p) (hval : t.IsValidFor (Finset.univ : Finset X)) :
    InformationTheory.expectedCodeLength p t.codeLength ≤
      InformationTheory.expectedCodeLength p (InformationTheory.shannonCodeLength D p) := by
  rw [InformationTheory.expectedCodeLength_def, InformationTheory.expectedCodeLength_def]
  refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  exact Nat.cast_le.mpr (lemma_two_codeLength_le_shannonCodeLength hD hp hmigc hval x)

/-- **Corollary 1 (`arXiv:2405.16753v1`, Section III-C)**: for $D \ge 2$ and any full-support
distribution `p : PMF X`, the expected codeword length $L_m$ of any valid unconstrained MIGC
decision tree satisfies $L_m < H_D(p) + 1$. -/
theorem corollary_one_expectedCodeLength_lt_entropy_add_one [Fintype X] [DecidableEq X] {D : ℕ}
    (hD : 2 ≤ D) {p : PMF X} (hp : ∀ x : X, p x ≠ 0) {t : DecisionTree D X}
    (hmigc : t.IsMIGCTree p) (hval : t.IsValidFor (Finset.univ : Finset X)) :
    InformationTheory.expectedCodeLength p t.codeLength <
      InformationTheory.pmfEntropyBase D p + 1 :=
  (theorem_one_expectedCodeLength_le_shannon hD hp hmigc hval).trans_lt
    (InformationTheory.expectedCodeLength_shannonCodeLength_lt hD hp)

/-- **Two-sided near-optimality sandwich (`arXiv:2405.16753v1`, Section III-C)**: any valid
unconstrained $D$-ary MIGC decision tree ($D \ge 2$) on a full-support distribution `p : PMF X`
satisfies $H_D(p) \le L_m < H_D(p) + 1$. -/
theorem migc_expectedCodeLength_sandwiched [Fintype X] [DecidableEq X] {D : ℕ}
    (hD : 2 ≤ D) {p : PMF X} (hp : ∀ x : X, p x ≠ 0) {t : DecisionTree D X}
    (hmigc : t.IsMIGCTree p) (hval : t.IsValidFor (Finset.univ : Finset X)) :
    InformationTheory.pmfEntropyBase D p ≤ InformationTheory.expectedCodeLength p t.codeLength ∧
      InformationTheory.expectedCodeLength p t.codeLength <
        InformationTheory.pmfEntropyBase D p + 1 :=
  ⟨hval.pmfEntropyBase_le_expectedCodeLength hD p,
    corollary_one_expectedCodeLength_lt_entropy_add_one hD hp hmigc hval⟩

end Optimality

end Papers.arxiv_2405_16753

end
