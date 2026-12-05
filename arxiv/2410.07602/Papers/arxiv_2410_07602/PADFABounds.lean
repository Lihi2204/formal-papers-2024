module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Shibata, Masakazu Ishihata, Shunsuke
   Inenaga, "Packed Acyclic Deterministic Finite Automata", arXiv:2410.07602,
   https://arxiv.org/abs/2410.07602. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_07602.PADFA
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Time and Space Complexity Bounds for PADFAs

Formalization of Section 3.2 (`main.tex:633-780`) and Section 1.1 (`main.tex:253-290`) of
Shibata, Ishihata, and Inenaga, *Packed Acyclic Deterministic Finite Automata* (`arXiv:2410.07602`):

* **Lemma 1 (`lem:PADFA:iterations`, `main.tex:647-649`)**: Algorithm 2 executes at most
  `1 + 2 ⌊log₂ k⌋` loop iterations.
* **Lemma 2 (`lem:PADFA:traversing_heavy`, `main.tex:661-663`)**: total Word-RAM operations spent
  traversing heavy edges is `O(m / α + log k)`.
* **Lemma 3 (`lem:PADFA:traversing_light`, `main.tex:679-681`)**: total Word-RAM operations spent
  traversing light edges is `O(log k)`.
* **Theorem 1 (`thm:PADFA:Time`, `main.tex:258-261`)**: pattern searching in a PADFA for any ADFA
  runs in `O(m / α + log k)` Word-RAM operations.
* **Corollary 1 (`cor:optimal_time`, `main.tex:272-275`)**: when `m ∈ Ω(α log k)`, pattern
  searching achieves the optimal packed-string time `O(m / α)`.
* **Theorem 2 (`thm:PADFA:Space`, `main.tex:263-266`)**: a PADFA for any well-formed `$`-terminated
  ADFA (in particular, any minADFA) consumes `n (1 + ⌈log₂ σ⌉) + O(k (log n + log σ)) + o(n)` bits,
  including all BST and destination array offset directories.
* **Corollary 2 (`cor:space_when_k_small`, `main.tex:280-283`)**: for any family of minADFAs (or
  well-formed `$`-terminated ADFAs) with `max(k log n, k log σ) = o(n)`, PADFA space is
  `n (1 + ⌈log₂ σ⌉) + o(n)` bits.

## Main results

* `Papers.arxiv_2410_07602.lemma1_iterations`
* `Papers.arxiv_2410_07602.lemma2_traversing_heavy`, `lemma2_traversing_heavy_real`
* `Papers.arxiv_2410_07602.lemma3_traversing_light`, `lemma3_traversing_light_real`
* `Papers.arxiv_2410_07602.theorem1_padfa_time`, `theorem1_padfa_time_real`
* `Papers.arxiv_2410_07602.corollary1_optimal_time`, `corollary1_optimal_time_real`
* `Papers.arxiv_2410_07602.theorem2_padfa_space`, `theorem2_padfa_space_exists`
* `Papers.arxiv_2410_07602.corollary2_space_when_k_small`
-/

public section

namespace Papers.arxiv_2410_07602

/-! ## Elementary Logarithm Helpers -/

private theorem nat_log_le_real_logb_of_pos {k : ℕ} (hk : 1 ≤ k) :
    (Nat.log 2 k : ℝ) ≤ Real.logb 2 (k : ℝ) := by
  have hpow : (2 : ℝ) ^ Nat.log 2 k ≤ (k : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : k ≠ 0)
  rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by positivity)]
  simpa using hpow

private theorem real_logb_le_nat_log_add_one {k : ℕ} (hk : 1 ≤ k) :
    Real.logb 2 (k : ℝ) ≤ (Nat.log 2 k : ℝ) + 1 := by
  have hlt : (k : ℝ) < (2 : ℝ) ^ (Nat.log 2 k + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by omega : 1 < 2) k
  have hle : (k : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 k + 1) := le_of_lt hlt
  rw [Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (by positivity),
    show ((Nat.log 2 k : ℝ) + 1) = ((Nat.log 2 k + 1 : ℕ) : ℝ) by push_cast; rfl,
    Real.rpow_natCast]
  exact hle

private theorem clog_mul_le (a b : ℕ) : Nat.clog 2 (a * b) ≤ Nat.clog 2 a + Nat.clog 2 b := by
  rw [Nat.clog_le_iff_le_pow (by omega : 1 < 2), Nat.pow_add]
  exact Nat.mul_le_mul (Nat.le_pow_clog (by omega) a) (Nat.le_pow_clog (by omega) b)

private theorem clog_le_self (m : ℕ) : Nat.clog 2 m ≤ m := by
  rw [Nat.clog_le_iff_le_pow (by omega : 1 < 2)]
  exact Nat.le_of_lt (Nat.lt_two_pow_self (n := m))

private theorem clog_le_two_mul_real_logb {m : ℕ} (hm : 2 ≤ m) :
    (Nat.clog 2 m : ℝ) ≤ 2 * Real.logb 2 (m : ℝ) := by
  have hclog_le : Nat.clog 2 m ≤ Nat.log 2 m + 1 := by
    rw [Nat.clog_le_iff_le_pow (by omega : 1 < 2)]
    exact Nat.le_of_lt (Nat.lt_pow_succ_log_self (by omega : 1 < 2) m)
  have hlog_ge : (1 : ℝ) ≤ Real.logb 2 (m : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by positivity)]
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    simpa using this
  have hnat_le := nat_log_le_real_logb_of_pos (by omega : 1 ≤ m)
  have hcast : (Nat.clog 2 m : ℝ) ≤ (Nat.log 2 m : ℝ) + 1 := by exact_mod_cast hclog_le
  linarith

/-! ## Time Complexity: Lemmas 1–3, Theorem 1, and Corollary 1 -/

section TimeComplexity

variable {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α] [LinearOrder α]

/-- **Lemma 1 (`lem:PADFA:iterations`, `main.tex:647-649`)**:
The number of loop iterations `I` in Algorithm 2 (`PADFA.search`) is at most `1 + 2 ⌊log₂ k⌋`,
where `k = A.languageCard`. -/
theorem lemma1_iterations {A : ADFA V α} {endSym padSym : α} (hwf : A.IsWellFormed)
    (hend : A.EndSymTerminated endSym) {P : List α} (hP : padSym ∉ P) {α_pack : ℕ}
    (hα : 1 ≤ α_pack) :
    ((PADFA.build A padSym hwf.acyclic hwf.uniqueSource).search P α_pack).iterations ≤
      1 + 2 * Nat.log 2 A.languageCard := by
  have h := (PADFA.search_build_spec hwf.acyclic hwf.uniqueSource hP hα).2.1
  rwa [ADFA.outPathCount_start_eq_languageCard hwf hend] at h

/-- **Lemma 2 (`lem:PADFA:traversing_heavy`, `main.tex:661-663`, exact `ℕ` form)**:
Total Word-RAM operations spent traversing heavy edges in Algorithm 2 is at most
`m / α + 2 + 4 ⌊log₂ k⌋` (`O(m / α + log k)`). -/
theorem lemma2_traversing_heavy {A : ADFA V α} {endSym padSym : α} (hwf : A.IsWellFormed)
    (hend : A.EndSymTerminated endSym) {P : List α} (hP : padSym ∉ P) {α_pack : ℕ}
    (hα : 1 ≤ α_pack) :
    ((PADFA.build A padSym hwf.acyclic hwf.uniqueSource).search P α_pack).heavySteps ≤
      P.length / α_pack + 2 + 4 * Nat.log 2 A.languageCard := by
  set res := (PADFA.build A padSym hwf.acyclic hwf.uniqueSource).search P α_pack
  have hiter : res.iterations ≤ 1 + 2 * Nat.log 2 A.languageCard :=
    lemma1_iterations hwf hend hP hα
  have hmul : α_pack * res.heavySteps ≤ P.length + 2 * α_pack * res.iterations :=
    (PADFA.search_build_spec hwf.acyclic hwf.uniqueSource hP hα).2.2.1
  have hdiv : res.heavySteps ≤ P.length / α_pack + 2 * res.iterations := by
    have hlt : α_pack * res.heavySteps < (P.length / α_pack + 2 * res.iterations + 1) * α_pack := by
      have hmod := Nat.lt_div_mul_add (a := P.length) (b := α_pack) (by omega)
      have hexp : (P.length / α_pack + 2 * res.iterations + 1) * α_pack =
          (P.length / α_pack * α_pack + α_pack) + 2 * α_pack * res.iterations := by ring
      omega
    have hmul_comm : res.heavySteps * α_pack <
        (P.length / α_pack + 2 * res.iterations + 1) * α_pack := by
      rw [Nat.mul_comm]; exact hlt
    have hlt2 := Nat.lt_of_mul_lt_mul_right hmul_comm
    omega
  omega

/-- **Lemma 2 (`lem:PADFA:traversing_heavy`, `main.tex:661-663`, real `log₂` form)**. -/
theorem lemma2_traversing_heavy_real {A : ADFA V α} {endSym padSym : α} (hwf : A.IsWellFormed)
    (hend : A.EndSymTerminated endSym) {P : List α} (hP : padSym ∉ P) {α_pack : ℕ}
    (hα : 1 ≤ α_pack) :
    (((PADFA.build A padSym hwf.acyclic hwf.uniqueSource).search P α_pack).heavySteps : ℝ) ≤
      (P.length : ℝ) / (α_pack : ℝ) + 4 * Real.logb 2 (A.languageCard : ℝ) + 2 := by
  have hnat := lemma2_traversing_heavy hwf hend hP hα
  have hk_pos : 1 ≤ A.languageCard := ADFA.languageCard_pos hwf hend
  have hlog := nat_log_le_real_logb_of_pos hk_pos
  have hdiv : ((P.length / α_pack : ℕ) : ℝ) ≤ (P.length : ℝ) / (α_pack : ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self P.length α_pack
  have hcast :
      (((PADFA.build A padSym hwf.acyclic hwf.uniqueSource).search P α_pack).heavySteps : ℝ) ≤
      ((P.length / α_pack : ℕ) : ℝ) + 2 + 4 * (Nat.log 2 A.languageCard : ℝ) := by
    exact_mod_cast hnat
  linarith

/-- **Lemma 3 (`lem:PADFA:traversing_light`, `main.tex:679-681`, real `log₂` form)**:
Total Word-RAM operations spent traversing light edges in Algorithm 2 is at most
`37 + 92 log₂ k` (`O(log k)`). -/
theorem lemma3_traversing_light_real {A : ADFA V α} {endSym padSym : α} (hwf : A.IsWellFormed)
    (hend : A.EndSymTerminated endSym) {P : List α} (hP : padSym ∉ P) {α_pack : ℕ}
    (hα : 1 ≤ α_pack) :
    (((PADFA.build A padSym hwf.acyclic hwf.uniqueSource).search P α_pack).lightSteps : ℝ) ≤
      37 + 92 * Real.logb 2 (A.languageCard : ℝ) := by
  set res := (PADFA.build A padSym hwf.acyclic hwf.uniqueSource).search P α_pack
  have hlight := (PADFA.search_build_spec hwf.acyclic hwf.uniqueSource hP hα).2.2.2
  rw [ADFA.outPathCount_start_eq_languageCard hwf hend] at hlight
  have hiter : res.iterations ≤ 1 + 2 * Nat.log 2 A.languageCard :=
    lemma1_iterations hwf hend hP hα
  have hk_pos : 1 ≤ A.languageCard := ADFA.languageCard_pos hwf hend
  have hlog := nat_log_le_real_logb_of_pos hk_pos
  have hiter_r : (res.iterations : ℝ) ≤ 1 + 2 * (Nat.log 2 A.languageCard : ℝ) := by
    exact_mod_cast hiter
  linarith

/-- **Lemma 3 (`lem:PADFA:traversing_light`, `main.tex:679-681`, exact `ℕ` form)**:
Total Word-RAM operations spent traversing light edges in Algorithm 2 is at most
`129 + 92 ⌊log₂ k⌋` (`O(log k)`). -/
theorem lemma3_traversing_light {A : ADFA V α} {endSym padSym : α} (hwf : A.IsWellFormed)
    (hend : A.EndSymTerminated endSym) {P : List α} (hP : padSym ∉ P) {α_pack : ℕ}
    (hα : 1 ≤ α_pack) :
    ((PADFA.build A padSym hwf.acyclic hwf.uniqueSource).search P α_pack).lightSteps ≤
      129 + 92 * Nat.log 2 A.languageCard := by
  have hr := lemma3_traversing_light_real hwf hend hP hα
  have hk_pos : 1 ≤ A.languageCard := ADFA.languageCard_pos hwf hend
  have hup := real_logb_le_nat_log_add_one hk_pos
  have hbound :
      (((PADFA.build A padSym hwf.acyclic hwf.uniqueSource).search P α_pack).lightSteps : ℝ) ≤
      ((129 + 92 * Nat.log 2 A.languageCard : ℕ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast hbound

/-- **Theorem 1 (`thm:PADFA:Time`, `main.tex:258-261`, exact `ℕ` form)**:
Pattern searching in a PADFA for any well-formed `$`-terminated ADFA runs in at most
`m / α + 96 ⌊log₂ k⌋ + 132` Word-RAM operations (`O(m / α + log k)`). -/
theorem theorem1_padfa_time {A : ADFA V α} {endSym padSym : α} (hwf : A.IsWellFormed)
    (hend : A.EndSymTerminated endSym) {P : List α} (hP : padSym ∉ P) {α_pack : ℕ}
    (hα : 1 ≤ α_pack) :
    ((PADFA.build A padSym hwf.acyclic hwf.uniqueSource).search P α_pack).totalSteps ≤
      P.length / α_pack + 96 * Nat.log 2 A.languageCard + 132 := by
  rw [PADFA.SearchResult.totalSteps_eq]
  have hH := lemma2_traversing_heavy hwf hend hP hα
  have hL := lemma3_traversing_light hwf hend hP hα
  omega

/-- **Theorem 1 (`thm:PADFA:Time`, `main.tex:258-261`, real `log₂` form)**:
Pattern searching runs in at most `m / α + 96 log₂ k + 40` Word-RAM operations
(`O(m / α + log k)`). -/
theorem theorem1_padfa_time_real {A : ADFA V α} {endSym padSym : α} (hwf : A.IsWellFormed)
    (hend : A.EndSymTerminated endSym) {P : List α} (hP : padSym ∉ P) {α_pack : ℕ}
    (hα : 1 ≤ α_pack) :
    (((PADFA.build A padSym hwf.acyclic hwf.uniqueSource).search P α_pack).totalSteps : ℝ) ≤
      (P.length : ℝ) / (α_pack : ℝ) + 96 * Real.logb 2 (A.languageCard : ℝ) + 40 := by
  rw [PADFA.SearchResult.totalSteps_eq]
  push_cast
  have hH := lemma2_traversing_heavy_real hwf hend hP hα
  have hL := lemma3_traversing_light_real hwf hend hP hα
  linarith

/-- **Corollary 1 (`cor:optimal_time`, `main.tex:272-275`, real form)**:
Whenever `m ≥ c · α · (1 + log₂ k)` (`m ∈ Ω(α log k)` for a constant `c > 0`), pattern searching
in a PADFA takes at most `(1 + 96 / c) · (m / α)` Word-RAM operations (`O(m / α)`). -/
theorem corollary1_optimal_time_real {A : ADFA V α} {endSym padSym : α} (hwf : A.IsWellFormed)
    (hend : A.EndSymTerminated endSym) {P : List α} (hP : padSym ∉ P) {α_pack : ℕ}
    (hα : 1 ≤ α_pack) {c : ℝ} (hc : 0 < c)
    (hm : c * (α_pack : ℝ) * (1 + Real.logb 2 (A.languageCard : ℝ)) ≤ (P.length : ℝ)) :
    (((PADFA.build A padSym hwf.acyclic hwf.uniqueSource).search P α_pack).totalSteps : ℝ) ≤
      (1 + 96 / c) * ((P.length : ℝ) / (α_pack : ℝ)) := by
  have hT := theorem1_padfa_time_real hwf hend hP hα
  have hα_pos : (0 : ℝ) < (α_pack : ℝ) := by exact_mod_cast hα
  have hdiv_ge : 1 + Real.logb 2 (A.languageCard : ℝ) ≤
      ((P.length : ℝ) / (α_pack : ℝ)) / c := by
    rw [le_div_iff₀ hc, le_div_iff₀ hα_pos]
    have hmul_eq : (1 + Real.logb 2 (A.languageCard : ℝ)) * c * (α_pack : ℝ) =
        c * (α_pack : ℝ) * (1 + Real.logb 2 (A.languageCard : ℝ)) := by ring
    linarith
  have hk_pos : 1 ≤ A.languageCard := ADFA.languageCard_pos hwf hend
  have hlog_nonneg : 0 ≤ Real.logb 2 (A.languageCard : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hk_pos)
  have h96 : 96 * Real.logb 2 (A.languageCard : ℝ) + 40 ≤
      96 * (1 + Real.logb 2 (A.languageCard : ℝ)) := by linarith
  have h96_bound : 96 * (1 + Real.logb 2 (A.languageCard : ℝ)) ≤
      (96 / c) * ((P.length : ℝ) / (α_pack : ℝ)) := by
    have : (96 / c) * ((P.length : ℝ) / (α_pack : ℝ)) =
        96 * (((P.length : ℝ) / (α_pack : ℝ)) / c) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hdiv_ge (by norm_num)
  linarith

/-- **Corollary 1 (`cor:optimal_time`, `main.tex:272-275`, exact `ℕ` form)**:
Whenever `α · (1 + ⌊log₂ k⌋) ≤ c · m`, pattern searching takes at most
`(1 + 132 · c) · (m / α + 1)` Word-RAM operations (`O(m / α)`). -/
theorem corollary1_optimal_time {A : ADFA V α} {endSym padSym : α} (hwf : A.IsWellFormed)
    (hend : A.EndSymTerminated endSym) {P : List α} (hP : padSym ∉ P) {α_pack c : ℕ}
    (hα : 1 ≤ α_pack) (hm : α_pack * (1 + Nat.log 2 A.languageCard) ≤ c * P.length) :
    ((PADFA.build A padSym hwf.acyclic hwf.uniqueSource).search P α_pack).totalSteps ≤
      (1 + 132 * c) * (P.length / α_pack + 1) := by
  have hT := theorem1_padfa_time hwf hend hP hα
  have hq : 1 + Nat.log 2 A.languageCard ≤ c * (P.length / α_pack + 1) := by
    have hlt : P.length < (P.length / α_pack + 1) * α_pack := by
      have h1 := Nat.lt_div_mul_add (a := P.length) (b := α_pack) (by omega)
      have h2 : (P.length / α_pack + 1) * α_pack = P.length / α_pack * α_pack + α_pack := by ring
      omega
    have h1 : α_pack * (1 + Nat.log 2 A.languageCard) ≤
        α_pack * (c * (P.length / α_pack + 1)) := by
      calc α_pack * (1 + Nat.log 2 A.languageCard)
          ≤ c * P.length := hm
        _ ≤ c * ((P.length / α_pack + 1) * α_pack) := Nat.mul_le_mul_left c (Nat.le_of_lt hlt)
        _ = α_pack * (c * (P.length / α_pack + 1)) := by ring
    exact Nat.le_of_mul_le_mul_left h1 (by omega)
  calc ((PADFA.build A padSym hwf.acyclic hwf.uniqueSource).search P α_pack).totalSteps
      ≤ P.length / α_pack + 96 * Nat.log 2 A.languageCard + 132 := hT
    _ ≤ (P.length / α_pack + 1) + 132 * (1 + Nat.log 2 A.languageCard) := by omega
    _ ≤ (P.length / α_pack + 1) + 132 * (c * (P.length / α_pack + 1)) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left 132 hq) _
    _ = (1 + 132 * c) * (P.length / α_pack + 1) := by ring

end TimeComplexity

/-! ## Space Complexity: Theorem 2 and Corollary 2 -/

/-- Universal constant `C_bst` extracted from `property3_bst_space_linear`. -/
private noncomputable def bstSpaceConst : ℕ :=
  Classical.choose property3_bst_space_linear

private theorem bstSpaceConst_spec (s σ : ℕ) (hσ : 2 ≤ σ) :
    (2 + Nat.clog 2 σ) * s + fidOverheadBound (2 * s) ≤ bstSpaceConst * s * Nat.clog 2 σ :=
  Classical.choose_spec property3_bst_space_linear s σ hσ

/-- Universal multiplicative constant `C_S` for the `O(k (log n + log σ))` term of Theorem 2. -/
noncomputable def padfaSpaceConst : ℕ :=
  4 * bstSpaceConst + 4 * Nat.clog 2 (bstSpaceConst + 1) + 24

/-- **Theorem 2 (`thm:PADFA:Space`, `main.tex:263-266`)**:
For any well-formed `$`-terminated ADFA (in particular, any minADFA) with `n = |V|` states,
alphabet size `σ = |Σ| ≥ 2`, and `k = A.languageCard` accepted strings, the PADFA consumes at most
`n (1 + ⌈log₂ σ⌉) + C_S · k · (⌈log₂(n + 1)⌉ + ⌈log₂ σ⌉) + fidOverheadBound n` bits
(where `fidOverheadBound n = o(n)` by `property5_fid_space_isLittleO`). -/
theorem theorem2_padfa_space {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α] [LinearOrder α]
    {A : ADFA V α} {endSym padSym : α} (hσ : 2 ≤ Fintype.card α) (hwf : A.IsWellFormed)
    (hend : A.EndSymTerminated endSym) :
    (PADFA.build A padSym hwf.acyclic hwf.uniqueSource).totalBits (Fintype.card α) ≤
      Fintype.card V * (1 + Nat.clog 2 (Fintype.card α)) +
      padfaSpaceConst * A.languageCard *
        (Nat.clog 2 (Fintype.card V + 1) + Nat.clog 2 (Fintype.card α)) +
      fidOverheadBound (Fintype.card V) := by
  set D := PADFA.build A padSym hwf.acyclic hwf.uniqueSource with hD_def
  set n := Fintype.card V with hn_def
  set σ := Fintype.card α
  set k := A.languageCard
  have hclog_σ : 1 ≤ Nat.clog 2 σ := Nat.clog_pos (by omega) (by omega)
  have hL_le_4k : A.lightEdges.card ≤ 4 * k := ADFA.lemma5_bound_light hwf hend
  have hL_le_nσ : A.lightEdges.card ≤ n * σ := by
    have h1 := Finset.card_le_univ A.lightEdges
    rwa [Fintype.card_prod] at h1
  rw [PADFA.totalBits_eq, PackedString.bitSize_eq,
    PADFA.heavyString_length_build, PADFA.numStates_build, PADFA.dests_length_build_eq]
  simp only [← hD_def, ← hn_def]
  have hfid : D.lightBitFID.totalBits ≤ n + fidOverheadBound n :=
    PADFA.lightBitFID_totalBits_build_le A padSym hwf.acyclic hwf.uniqueSource
  have hbstLen : D.bsts.length ≤ 4 * k :=
    (PADFA.bsts_length_build_le A padSym hwf.acyclic hwf.uniqueSource).trans hL_le_4k
  have hdestSum_le_L : (D.dests.map List.length).sum ≤ A.lightEdges.card :=
    PADFA.sum_dests_length_build_le A padSym hwf.acyclic hwf.uniqueSource
  have hdestSum_le_4k : (D.dests.map List.length).sum ≤ 4 * k := hdestSum_le_L.trans hL_le_4k
  -- Bound concatenated BST data bits: ≤ bstSpaceConst * |L| * ⌈log₂ σ⌉
  have hbstData_le_L : (D.bsts.map fun b ↦ b.totalBits σ).sum ≤
      bstSpaceConst * A.lightEdges.card * Nat.clog 2 σ := by
    have h1 := PADFA.sum_bsts_totalBits_build_le A padSym hwf.acyclic hwf.uniqueSource σ
    calc (D.bsts.map fun b ↦ b.totalBits σ).sum
        ≤ ∑ v : V, ((2 + Nat.clog 2 σ) * (A.lightEdgesFrom v).card +
            fidOverheadBound (2 * (A.lightEdgesFrom v).card)) := h1
      _ ≤ ∑ v : V, bstSpaceConst * (A.lightEdgesFrom v).card * Nat.clog 2 σ :=
          Finset.sum_le_sum fun v _ ↦ bstSpaceConst_spec _ σ hσ
      _ = ∑ v : V, (bstSpaceConst * Nat.clog 2 σ) * (A.lightEdgesFrom v).card := by
          refine Finset.sum_congr rfl fun v _ ↦ by ring
      _ = (bstSpaceConst * Nat.clog 2 σ) * ∑ v : V, (A.lightEdgesFrom v).card :=
          (Finset.mul_sum _ _ _).symm
      _ = bstSpaceConst * A.lightEdges.card * Nat.clog 2 σ := by
          rw [ADFA.sum_card_lightEdgesFrom]; ring
  have hbstData_le_4k : (D.bsts.map fun b ↦ b.totalBits σ).sum ≤
      4 * bstSpaceConst * k * Nat.clog 2 σ := by
    calc (D.bsts.map fun b ↦ b.totalBits σ).sum
        ≤ bstSpaceConst * A.lightEdges.card * Nat.clog 2 σ := hbstData_le_L
      _ ≤ bstSpaceConst * (4 * k) * Nat.clog 2 σ :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hL_le_4k)
      _ = 4 * bstSpaceConst * k * Nat.clog 2 σ := by ring
  -- Bound BST offset bit-width: ≤ clog(C_bst + 1) + clog(n + 1) + 2 clog(σ)
  have hbstOff_w : Nat.clog 2 ((D.bsts.map fun b ↦ b.totalBits σ).sum + 1) ≤
      Nat.clog 2 (bstSpaceConst + 1) + Nat.clog 2 (n + 1) + 2 * Nat.clog 2 σ := by
    have hprod : (D.bsts.map fun b ↦ b.totalBits σ).sum + 1 ≤
        (bstSpaceConst + 1) * (n + 1) * σ * σ := by
      have h1 : (D.bsts.map fun b ↦ b.totalBits σ).sum ≤ bstSpaceConst * (n * σ) * σ := by
        calc (D.bsts.map fun b ↦ b.totalBits σ).sum
            ≤ bstSpaceConst * A.lightEdges.card * Nat.clog 2 σ := hbstData_le_L
          _ ≤ bstSpaceConst * (n * σ) * σ :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ hL_le_nσ) (clog_le_self σ)
      have h2 : 1 ≤ σ * σ := Nat.mul_pos (by omega) (by omega)
      have h3 : bstSpaceConst * (n * σ) * σ + 1 ≤ (bstSpaceConst + 1) * (n + 1) * σ * σ := by
        have hexp : (bstSpaceConst + 1) * (n + 1) * σ * σ =
            bstSpaceConst * (n * σ) * σ + bstSpaceConst * (σ * σ) + n * (σ * σ) + σ * σ := by ring
        omega
      omega
    calc Nat.clog 2 ((D.bsts.map fun b ↦ b.totalBits σ).sum + 1)
        ≤ Nat.clog 2 (((bstSpaceConst + 1) * (n + 1)) * (σ * σ)) := by
          apply Nat.clog_mono_right
          calc (D.bsts.map fun b ↦ b.totalBits σ).sum + 1
              ≤ (bstSpaceConst + 1) * (n + 1) * σ * σ := hprod
            _ = ((bstSpaceConst + 1) * (n + 1)) * (σ * σ) := by ring
      _ ≤ Nat.clog 2 ((bstSpaceConst + 1) * (n + 1)) + Nat.clog 2 (σ * σ) := clog_mul_le _ _
      _ ≤ (Nat.clog 2 (bstSpaceConst + 1) + Nat.clog 2 (n + 1)) +
            (Nat.clog 2 σ + Nat.clog 2 σ) :=
          Nat.add_le_add (clog_mul_le _ _) (clog_mul_le _ _)
      _ = Nat.clog 2 (bstSpaceConst + 1) + Nat.clog 2 (n + 1) + 2 * Nat.clog 2 σ := by ring
  -- Bound destination offset bit-width: ≤ clog(n + 1) + clog(σ)
  have hdestOff_w : Nat.clog 2 ((D.dests.map List.length).sum + 1) ≤
      Nat.clog 2 (n + 1) + Nat.clog 2 σ := by
    have hprod : (D.dests.map List.length).sum + 1 ≤ (n + 1) * σ := by
      have : (n + 1) * σ = n * σ + σ := by ring
      omega
    exact (Nat.clog_mono_right 2 hprod).trans (clog_mul_le (n + 1) σ)
  -- Combine all 6 terms
  have hbstOff_le : D.bsts.length * Nat.clog 2 ((D.bsts.map fun b ↦ b.totalBits σ).sum + 1) ≤
      (4 * k) * (Nat.clog 2 (bstSpaceConst + 1) + Nat.clog 2 (n + 1) + 2 * Nat.clog 2 σ) :=
    Nat.mul_le_mul hbstLen hbstOff_w
  have hdestData_le : (D.dests.map List.length).sum * Nat.clog 2 (n + 1) ≤
      (4 * k) * Nat.clog 2 (n + 1) :=
    Nat.mul_le_mul_right _ hdestSum_le_4k
  have hdestOff_le : D.bsts.length * Nat.clog 2 ((D.dests.map List.length).sum + 1) ≤
      (4 * k) * (Nat.clog 2 (n + 1) + Nat.clog 2 σ) :=
    Nat.mul_le_mul hbstLen hdestOff_w
  have hconst_absorb : 4 * k * Nat.clog 2 (bstSpaceConst + 1) ≤
      4 * Nat.clog 2 (bstSpaceConst + 1) * k * Nat.clog 2 σ := by
    calc 4 * k * Nat.clog 2 (bstSpaceConst + 1)
        = 4 * Nat.clog 2 (bstSpaceConst + 1) * k * 1 := by ring
      _ ≤ 4 * Nat.clog 2 (bstSpaceConst + 1) * k * Nat.clog 2 σ :=
          Nat.mul_le_mul_left _ hclog_σ
  unfold padfaSpaceConst
  have hcomb :
      n * Nat.clog 2 σ + (n + fidOverheadBound n) +
      4 * bstSpaceConst * k * Nat.clog 2 σ +
      4 * k * (Nat.clog 2 (bstSpaceConst + 1) + Nat.clog 2 (n + 1) + 2 * Nat.clog 2 σ) +
      4 * k * Nat.clog 2 (n + 1) +
      4 * k * (Nat.clog 2 (n + 1) + Nat.clog 2 σ) ≤
      n * (1 + Nat.clog 2 σ) +
      (4 * bstSpaceConst + 4 * Nat.clog 2 (bstSpaceConst + 1) + 24) * k *
        (Nat.clog 2 (n + 1) + Nat.clog 2 σ) +
      fidOverheadBound n := by
    have h1 : 4 * k * (Nat.clog 2 (bstSpaceConst + 1) + Nat.clog 2 (n + 1) + 2 * Nat.clog 2 σ) =
        4 * k * Nat.clog 2 (bstSpaceConst + 1) + 4 * k * Nat.clog 2 (n + 1) +
        8 * k * Nat.clog 2 σ := by ring
    have h2 : n * (1 + Nat.clog 2 σ) = n * Nat.clog 2 σ + n := by ring
    have h3 : (4 * bstSpaceConst + 4 * Nat.clog 2 (bstSpaceConst + 1) + 24) * k *
          (Nat.clog 2 (n + 1) + Nat.clog 2 σ) =
        4 * bstSpaceConst * k * Nat.clog 2 (n + 1) +
        4 * Nat.clog 2 (bstSpaceConst + 1) * k * Nat.clog 2 (n + 1) +
        24 * k * Nat.clog 2 (n + 1) +
        4 * bstSpaceConst * k * Nat.clog 2 σ +
        4 * Nat.clog 2 (bstSpaceConst + 1) * k * Nat.clog 2 σ +
        24 * k * Nat.clog 2 σ := by ring
    have h4 : 4 * k * (Nat.clog 2 (n + 1) + Nat.clog 2 σ) =
        4 * k * Nat.clog 2 (n + 1) + 4 * k * Nat.clog 2 σ := by ring
    have h5 : 12 * (k * Nat.clog 2 (n + 1)) ≤ 24 * (k * Nat.clog 2 (n + 1)) := by omega
    have h6 : 4 * k * Nat.clog 2 (n + 1) = 4 * (k * Nat.clog 2 (n + 1)) := by ring
    have h7 : 24 * k * Nat.clog 2 (n + 1) = 24 * (k * Nat.clog 2 (n + 1)) := by ring
    have h8 : 8 * k * Nat.clog 2 σ = 8 * (k * Nat.clog 2 σ) := by ring
    have h9 : 4 * k * Nat.clog 2 σ = 4 * (k * Nat.clog 2 σ) := by ring
    have h10 : 24 * k * Nat.clog 2 σ = 24 * (k * Nat.clog 2 σ) := by ring
    omega
  omega

/-- Lower bound matching the leading term of Theorem 2: every PADFA stores `T` (`n ⌈log₂ σ⌉` bits)
and `B` (`n` bits), so its total space is always at least `n (1 + ⌈log₂ σ⌉)` bits. -/
theorem padfa_totalBits_ge {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α] [LinearOrder α]
    (A : ADFA V α) (padSym : α) (hacyc : A.IsAcyclic) (hsrc : A.UniqueSource) :
    Fintype.card V * (1 + Nat.clog 2 (Fintype.card α)) ≤
      (PADFA.build A padSym hacyc hsrc).totalBits (Fintype.card α) := by
  rw [PADFA.totalBits_eq, PackedString.bitSize_eq, PADFA.heavyString_length_build]
  have h1 : Fintype.card V ≤ (PADFA.build A padSym hacyc hsrc).lightBitFID.totalBits := by
    rw [← PADFA.lightBitFID_length_build A padSym hacyc hsrc]
    exact FID.bits_length_le_totalBits _
  have hmul : Fintype.card V * (1 + Nat.clog 2 (Fintype.card α)) =
      Fintype.card V * Nat.clog 2 (Fintype.card α) + Fintype.card V := by ring
  omega

/-- **Corollary 2 (`cor:space_when_k_small`, `main.tex:280-283`)**:
For any asymptotic family of well-formed `$`-terminated ADFAs (in particular, minADFAs) with
`n(t) → ∞`, alphabet size `σ(t) ≥ 2`, and `max(k(t) log₂(n(t) + 1), k(t) log₂ σ(t)) = o(n(t))`,
the excess PADFA space above `n(t) (1 + ⌈log₂ σ(t)⌉)` is `o(n(t))`, so the PADFA consumes
`n(t) (1 + ⌈log₂ σ(t)⌉) + o(n(t))` bits. -/
theorem corollary2_space_when_k_small
    {V : ℕ → Type*} {α : ℕ → Type*}
    [∀ t, Fintype (V t)] [∀ t, DecidableEq (V t)]
    [∀ t, Fintype (α t)] [∀ t, LinearOrder (α t)]
    (A : ∀ t, ADFA (V t) (α t)) (endSym padSym : ∀ t, α t)
    (hσ : ∀ t, 2 ≤ Fintype.card (α t))
    (hwf : ∀ t, (A t).IsWellFormed)
    (hend : ∀ t, (A t).EndSymTerminated (endSym t))
    (hn_tend : Filter.Tendsto (fun t ↦ Fintype.card (V t)) Filter.atTop Filter.atTop)
    (hk_small :
      (fun t ↦ max (((A t).languageCard : ℝ) * Real.logb 2 ((Fintype.card (V t) : ℝ) + 1))
                   (((A t).languageCard : ℝ) * Real.logb 2 (Fintype.card (α t) : ℝ)))
      =o[Filter.atTop] (fun t ↦ (Fintype.card (V t) : ℝ))) :
    (fun t ↦
      (((PADFA.build (A t) (padSym t) (hwf t).acyclic (hwf t).uniqueSource).totalBits
          (Fintype.card (α t)) : ℝ) -
        (Fintype.card (V t) : ℝ) * (1 + (Nat.clog 2 (Fintype.card (α t)) : ℝ))))
    =o[Filter.atTop] (fun t ↦ (Fintype.card (V t) : ℝ)) := by
  have hfid_o : (fun t ↦ (fidOverheadBound (Fintype.card (V t)) : ℝ)) =o[Filter.atTop]
      (fun t ↦ (Fintype.card (V t) : ℝ)) :=
    property5_fid_space_isLittleO.comp_tendsto hn_tend
  have hcomb_o :
      (fun t ↦
        (4 * padfaSpaceConst : ℝ) *
          max (((A t).languageCard : ℝ) * Real.logb 2 ((Fintype.card (V t) : ℝ) + 1))
              (((A t).languageCard : ℝ) * Real.logb 2 (Fintype.card (α t) : ℝ)) +
        (fidOverheadBound (Fintype.card (V t)) : ℝ))
      =o[Filter.atTop] (fun t ↦ (Fintype.card (V t) : ℝ)) :=
    (hk_small.const_mul_left (4 * padfaSpaceConst : ℝ)).add hfid_o
  refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
  filter_upwards [hcomb_o.bound hc] with t ht
  set n := Fintype.card (V t)
  set σ := Fintype.card (α t)
  set k := (A t).languageCard
  set tot := (PADFA.build (A t) (padSym t) (hwf t).acyclic (hwf t).uniqueSource).totalBits σ
  have hn_pos : 1 ≤ n := Fintype.card_pos_iff.mpr ⟨(A t).start⟩
  have hge : n * (1 + Nat.clog 2 σ) ≤ tot :=
    padfa_totalBits_ge (A t) (padSym t) (hwf t).acyclic (hwf t).uniqueSource
  have hle : tot ≤ n * (1 + Nat.clog 2 σ) +
      padfaSpaceConst * k * (Nat.clog 2 (n + 1) + Nat.clog 2 σ) + fidOverheadBound n :=
    theorem2_padfa_space (hσ t) (hwf t) (hend t)
  have hnonneg : (0 : ℝ) ≤ (tot : ℝ) - (n : ℝ) * (1 + (Nat.clog 2 σ : ℝ)) := by
    have hge_r : (n : ℝ) * (1 + (Nat.clog 2 σ : ℝ)) ≤ (tot : ℝ) := by exact_mod_cast hge
    linarith
  have hcl_n : (Nat.clog 2 (n + 1) : ℝ) ≤ 2 * Real.logb 2 ((n : ℝ) + 1) := by
    simpa [Nat.cast_add, Nat.cast_one] using clog_le_two_mul_real_logb (by omega : 2 ≤ n + 1)
  have hcl_σ : (Nat.clog 2 σ : ℝ) ≤ 2 * Real.logb 2 (σ : ℝ) :=
    clog_le_two_mul_real_logb (hσ t)
  have hlog_n_nonneg : 0 ≤ Real.logb 2 ((n : ℝ) + 1) := by
    have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
    exact Real.logb_nonneg (by norm_num) (by linarith)
  have hlog_σ_nonneg : 0 ≤ Real.logb 2 (σ : ℝ) := by
    have hσ_r : (2 : ℝ) ≤ (σ : ℝ) := by exact_mod_cast hσ t
    exact Real.logb_nonneg (by norm_num) (by linarith)
  have hmax_nonneg : (0 : ℝ) ≤
      max ((k : ℝ) * Real.logb 2 ((n : ℝ) + 1)) ((k : ℝ) * Real.logb 2 (σ : ℝ)) :=
    le_max_of_le_left (mul_nonneg (Nat.cast_nonneg k) hlog_n_nonneg)
  have hle_r : (tot : ℝ) - (n : ℝ) * (1 + (Nat.clog 2 σ : ℝ)) ≤
      (4 * padfaSpaceConst : ℝ) *
        max ((k : ℝ) * Real.logb 2 ((n : ℝ) + 1)) ((k : ℝ) * Real.logb 2 (σ : ℝ)) +
      (fidOverheadBound n : ℝ) := by
    have h1 : (tot : ℝ) ≤ (n : ℝ) * (1 + (Nat.clog 2 σ : ℝ)) +
        (padfaSpaceConst : ℝ) * (k : ℝ) * ((Nat.clog 2 (n + 1) : ℝ) + (Nat.clog 2 σ : ℝ)) +
        (fidOverheadBound n : ℝ) := by exact_mod_cast hle
    have h2 : (k : ℝ) * ((Nat.clog 2 (n + 1) : ℝ) + (Nat.clog 2 σ : ℝ)) ≤
        4 * max ((k : ℝ) * Real.logb 2 ((n : ℝ) + 1)) ((k : ℝ) * Real.logb 2 (σ : ℝ)) := by
      have ha : (k : ℝ) * Real.logb 2 ((n : ℝ) + 1) ≤
          max ((k : ℝ) * Real.logb 2 ((n : ℝ) + 1)) ((k : ℝ) * Real.logb 2 (σ : ℝ)) :=
        le_max_left _ _
      have hb : (k : ℝ) * Real.logb 2 (σ : ℝ) ≤
          max ((k : ℝ) * Real.logb 2 ((n : ℝ) + 1)) ((k : ℝ) * Real.logb 2 (σ : ℝ)) :=
        le_max_right _ _
      have hkn : (k : ℝ) * (Nat.clog 2 (n + 1) : ℝ) ≤
          2 * ((k : ℝ) * Real.logb 2 ((n : ℝ) + 1)) := by
        have := mul_le_mul_of_nonneg_left hcl_n (Nat.cast_nonneg k); linarith
      have hkσ : (k : ℝ) * (Nat.clog 2 σ : ℝ) ≤ 2 * ((k : ℝ) * Real.logb 2 (σ : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hcl_σ (Nat.cast_nonneg k); linarith
      linarith
    have h3 : (padfaSpaceConst : ℝ) * (k : ℝ) * ((Nat.clog 2 (n + 1) : ℝ) + (Nat.clog 2 σ : ℝ)) ≤
        (4 * padfaSpaceConst : ℝ) *
          max ((k : ℝ) * Real.logb 2 ((n : ℝ) + 1)) ((k : ℝ) * Real.logb 2 (σ : ℝ)) := by
      have := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg padfaSpaceConst)
      linarith
    linarith
  have hrhs_nonneg : (0 : ℝ) ≤
      (4 * padfaSpaceConst : ℝ) *
        max ((k : ℝ) * Real.logb 2 ((n : ℝ) + 1)) ((k : ℝ) * Real.logb 2 (σ : ℝ)) +
      (fidOverheadBound n : ℝ) := by
    positivity
  rw [Real.norm_of_nonneg hnonneg]
  rw [Real.norm_of_nonneg hrhs_nonneg] at ht
  exact hle_r.trans ht

end Papers.arxiv_2410_07602
