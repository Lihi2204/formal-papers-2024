module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Bakhtawar, C. Carminati, S. Marmi,
   "Global and local minima of $\alpha$-Brjuno functions", arXiv:2401.17679 (v2),
   https://arxiv.org/abs/2401.17679, DOI: https://doi.org/10.1007/s00605-025-02074-1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17679.ContinuedFractionBridge
import Papers.arxiv_2401_17679.CylinderParametrization
import Papers.arxiv_2401_17679.LowerSemicontinuity
import Papers.arxiv_2401_17679.MMYComparison
import Papers.arxiv_2401_17679.GeneralComparison
import PaperLib.Algebra.ContinuedFractions.Comparison
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Classical Brjuno Approximation, Mean Value Property, and Graph Closure

Formalization of Section 3.3 (Proposition 3.5, Corollary 3.6, Lemma 3.8, and Corollary 3.9) of
Bakhtawar--Carminati--Marmi (`arXiv:2401.17679v2`, `BCM.tex:597-728`)
for all $\alpha \in \mathbb{Q} \cap (0, 1]$:

- `cfPerturb`, `cfPerturb_def`, `lt_cfPerturb_of_even`, `cfPerturb_lt_of_odd`, `tendsto_cfPerturb`,
  `tendsto_classicalBrjunoSeries_cfPerturb`: Lemma 3.8(i) (`\label{lm1}`, convergence of
  $\xi_n = [a_0; a_1, \dots, a_{n-1}, 1 + a_n, 1, 1, 1, \dots]$ and $\tilde{B}(\xi_n)$).
- `exists_classicalBrjunoSeries_approx`: Lemma 3.8(ii) (`\label{lm1}`, two-sided approximation for
  $\tilde{B}$).
- `tendsto_brjunoFun_cfPerturb_of_pos`: Lemma 3.8(i) (`\label{lm1}`, convergence $B_q(\xi_n) \to
  B_q(\xi)$ for $q \in \mathbb{Q} \cap (0, 1]$).
- `exists_brjunoFun_approx_of_pos`, `exists_brjunoFun_approx`: Lemma 3.8(ii) (`\label{lm1}`,
  two-sided approximation for $B_q$, $q \in \mathbb{Q} \cap (0, 1]$).
- `brjunoFun_intermediate_value_of_pos`, `brjunoFun_intermediate_value`: Proposition 3.5
  (`\label{mean}`, Darboux property for $B_q$, $q \in \mathbb{Q} \cap (0, 1]$).
- `closure_brjunoFun_graph_eq_epigraph_of_pos`, `closure_brjunoFun_graph_eq_epigraph`:
  Corollary 3.6 (closure of graph equals closed epigraph for $q \in \mathbb{Q} \cap (0, 1]$).
- `cor_3_9_literal_nonvacuous`, `not_isOpen_sublevel_brjunoFun`,
  `connectedComponentIn_sublevel_brjunoFun_eq_singleton`, `not_cor_3_9_literal`: literal sublevel
  disproof of Corollary 3.9 (`\label{level}`, `BCM.tex:719-725`).
- `isOpen_superlevel_brjunoFun_of_pos`, `brjunoFun_eq_of_Ioo_subset_superlevel`,
  `exists_Ioo_connectedComponentIn_brjunoFun_gt`, `cor_3_9_superlevel_nonvacuous`: sharp superlevel
  repair of Corollary 3.9 on $\{x \mid B_q(x) > \rho\}$.

## Implementation notes

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization notes

1. In `BCM.tex:719-727`, Corollary 3.9 states
   that for $\alpha \in \mathbb{Q} \cap (0, 1]$ and $\rho > 0$, a nonempty connected component
   $V = (\xi_0, \xi_1)$ of the "open set" $A_\rho := \{x : B_\alpha(x) < \rho\}$ satisfies
   $B_\alpha(\xi_0) = B_\alpha(\xi_1) = \rho$, and the proof at `BCM.tex:724-727` cites lower
   semicontinuity for openness of $A_\rho$ and deduces $B_\alpha(\xi_i) \le \rho$. Because
   $B_\alpha(\mathbb{Q}) = \{+\infty\}$ (`brjunoFun_rat`) and $\mathbb{Q}$ is dense in $\mathbb{R}$,
   the sublevel set $\{x : B_\alpha(x) < \rho\}$ is neither open (`not_isOpen_sublevel_brjunoFun`)
   nor contains any nonempty open interval, and every nonempty connected component is a singleton
   (`connectedComponentIn_sublevel_brjunoFun_eq_singleton`), refuting the literal statement
   (`not_cor_3_9_literal`). The intended open set with $B_\alpha(\xi_i) \le \rho$ on its boundary
   is the superlevel set $U_\rho := \{x : B_\alpha(x) > \rho\}$
   (`isOpen_superlevel_brjunoFun_of_pos`), on which Corollary 3.9 holds sharply
   (`brjunoFun_eq_of_Ioo_subset_superlevel`, `exists_Ioo_connectedComponentIn_brjunoFun_gt`).
2. At `BCM.tex:600`, Proposition 3.5 omits the parameter constraint $\alpha \in (0, 1]$ from the
   subsection heading $\alpha \in (0, 1] \cap \mathbb{Q}$ (`BCM.tex:597`).
-/

public section

open Filter Finset Set Topology
open scoped ENNReal

namespace Papers.arxiv_2401_17679

/-! ### Classical Brjuno Series Approximation (Lemma 3.8) -/

section ClassicalApproximation

private noncomputable def classicalTerm (a : ℕ → ℕ) (k : ℕ) : ℝ :=
  Real.log (a (k + 1) : ℝ) / (GenContFract.cfDenSeq a k : ℝ)

private lemma classicalTerm_nonneg {a : ℕ → ℕ} (ha : ∀ i, 1 ≤ i → 1 ≤ a i) (k : ℕ) :
    0 ≤ classicalTerm a k := by
  have h1 : (1 : ℝ) ≤ a (k + 1) := by exact_mod_cast ha (k + 1) (Nat.succ_pos k)
  have hden : (0 : ℝ) < GenContFract.cfDenSeq a k :=
    Nat.cast_pos.mpr (GenContFract.cfDenSeq_pos fun j hj _ ↦ ha j hj)
  exact div_nonneg (Real.log_nonneg h1) hden.le

private lemma summable_of_tsum_ofReal_ne_top {g : ℕ → ℝ} (hg : ∀ k, 0 ≤ g k)
    (htop : (∑' k : ℕ, ENNReal.ofReal (g k)) ≠ ⊤) : Summable g := by
  refine summable_of_sum_range_le hg (c := (∑' k : ℕ, ENNReal.ofReal (g k)).toReal) fun n ↦ ?_
  have hle : ENNReal.ofReal (∑ k ∈ Finset.range n, g k) ≤
      ENNReal.ofReal (∑' k : ℕ, ENNReal.ofReal (g k)).toReal := by
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hg k, ENNReal.ofReal_toReal htop]
    exact sum_le_tsum (Finset.range n)
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle

private lemma tsum_ofReal_eq_ofReal_tsum {g : ℕ → ℝ} (hg : ∀ k, 0 ≤ g k) (hs : Summable g) :
    (∑' k : ℕ, ENNReal.ofReal (g k)) = ENNReal.ofReal (∑' k : ℕ, g k) := by
  have heq : (fun n ↦ ∑ k ∈ Finset.range n, ENNReal.ofReal (g k)) =
      fun n ↦ ENNReal.ofReal (∑ k ∈ Finset.range n, g k) :=
    funext fun n ↦ (ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hg k).symm
  have ht2 : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, ENNReal.ofReal (g k)) atTop
      (𝓝 (ENNReal.ofReal (∑' k : ℕ, g k))) := by
    rw [heq]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hs.hasSum.tendsto_sum_nat
  exact tendsto_nhds_unique (ENNReal.tendsto_nat_tsum fun k ↦ ENNReal.ofReal (g k)) ht2

private lemma classicalBrjunoSeries_eq_ofReal_tsum {x : ℝ} (hx : Irrational x)
    (hs : Summable (classicalTerm (GenContFract.cfDigit (Int.fract x)))) :
    classicalBrjunoSeries x =
      ENNReal.ofReal (∑' k : ℕ, classicalTerm (GenContFract.cfDigit (Int.fract x)) k) := by
  have hf_irr : Irrational (Int.fract x) := by rw [Int.fract]; exact hx.sub_intCast ⌊x⌋
  have ha : ∀ i, 1 ≤ i → 1 ≤ GenContFract.cfDigit (Int.fract x) i :=
    (GenContFract.irrational_iff_forall_one_le_cfDigit
      ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩).mp hf_irr
  rw [classicalBrjunoSeries_of_irrational hx]
  exact tsum_ofReal_eq_ofReal_tsum (classicalTerm_nonneg ha) hs

private lemma classicalTerm_perturb_props {a : ℕ → ℕ} (ha : ∀ i, 1 ≤ i → 1 ≤ a i) {m : ℕ}
    (hm : 1 ≤ m) :
    let b : ℕ → ℕ := fun j ↦ if j ≤ m then a j else if j = m + 1 then a (m + 1) + 1 else 1
    (∀ i, 1 ≤ i → 1 ≤ b i) ∧
    (∀ k, 1 ≤ k → k < m + 1 → a k = b k) ∧
    a (m + 1) < b (m + 1) ∧
    (∀ k < m, classicalTerm b k = classicalTerm a k) ∧
    (0 ≤ classicalTerm b m - classicalTerm a m ∧
      classicalTerm b m - classicalTerm a m ≤ Real.log 2 / (GenContFract.cfDenSeq a m : ℝ)) ∧
    (∀ k, m + 1 ≤ k → classicalTerm b k = 0) := by
  dsimp only
  set b : ℕ → ℕ := fun j ↦ if j ≤ m then a j else if j = m + 1 then a (m + 1) + 1 else 1
  have hb : ∀ i, 1 ≤ i → 1 ≤ b i := fun i hi ↦ by
    dsimp only [b]; split_ifs <;> [exact ha i hi; omega; exact le_rfl]
  have hpre : ∀ k, 1 ≤ k → k < m + 1 → a k = b k := fun k _ hk2 ↦ by
    dsimp only [b]; split_ifs <;> [rfl; omega; omega]
  have hlt : a (m + 1) < b (m + 1) := by dsimp only [b]; split_ifs <;> omega
  have hk_lt : ∀ k < m, classicalTerm b k = classicalTerm a k := fun k hk ↦ by
    have hdig : b (k + 1) = a (k + 1) := (hpre (k + 1) (Nat.succ_pos k) (by omega)).symm
    have hden : GenContFract.cfDenSeq b k = GenContFract.cfDenSeq a k :=
      GenContFract.cfDenSeq_congr fun j hj1 hj2 ↦ (hpre j hj1 (by omega)).symm
    simp only [classicalTerm, hdig, hden]
  have hdiff : 0 ≤ classicalTerm b m - classicalTerm a m ∧
      classicalTerm b m - classicalTerm a m ≤ Real.log 2 / (GenContFract.cfDenSeq a m : ℝ) := by
    have hm_den : GenContFract.cfDenSeq b m = GenContFract.cfDenSeq a m :=
      GenContFract.cfDenSeq_congr fun j hj1 hj2 ↦ (hpre j hj1 (by omega)).symm
    have hm_dig : b (m + 1) = a (m + 1) + 1 := by dsimp only [b]; split_ifs <;> [omega; rfl; omega]
    have ha1 : (1 : ℝ) ≤ a (m + 1) := by exact_mod_cast ha (m + 1) (by omega)
    have hq_pos : (0 : ℝ) < GenContFract.cfDenSeq a m :=
      Nat.cast_pos.mpr (GenContFract.cfDenSeq_pos fun j hj _ ↦ ha j hj)
    simp only [classicalTerm, hm_den, hm_dig, Nat.cast_add, Nat.cast_one]
    rw [← sub_div, ← Real.log_div (by linarith) (by linarith)]
    exact ⟨div_nonneg (Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith))) hq_pos.le,
      div_le_div_of_nonneg_right
        (Real.log_le_log (by positivity) ((div_le_iff₀ (by linarith)).mpr (by linarith)))
        hq_pos.le⟩
  have hk_ge : ∀ k, m + 1 ≤ k → classicalTerm b k = 0 := fun k hk ↦ by
    have h1 : b (k + 1) = 1 := by dsimp only [b]; split_ifs <;> [omega; omega; rfl]
    simp [classicalTerm, h1]
  exact ⟨hb, hpre, hlt, hk_lt, hdiff, hk_ge⟩


/-- Explicit continued-fraction perturbation sequence
$\xi_n = [a_0; a_1, \dots, a_{n-1}, 1 + a_n, 1, 1, 1, \dots]$ from Lemma 3.8 (`\label{lm1}`,
`BCM.tex:655`), where $a_0 = \lfloor \xi \rfloor$ and $a_k$ (`1 ≤ k`) are the regular partial
quotients of `Int.fract ξ` (with $[1 + a_0; 1, 1, 1, \dots]$ at $n = 0$). -/
noncomputable def cfPerturb (ξ : ℝ) (n : ℕ) : ℝ :=
  GenContFract.infEvalInt (if n = 0 then ⌊ξ⌋ + 1 else ⌊ξ⌋)
    (fun j ↦ if j < n then GenContFract.cfDigit (Int.fract ξ) j
      else if j = n then 1 + GenContFract.cfDigit (Int.fract ξ) n else 1)

theorem cfPerturb_def (ξ : ℝ) (n : ℕ) :
    cfPerturb ξ n =
      GenContFract.infEvalInt (if n = 0 then ⌊ξ⌋ + 1 else ⌊ξ⌋)
        (fun j ↦ if j < n then GenContFract.cfDigit (Int.fract ξ) j
          else if j = n then 1 + GenContFract.cfDigit (Int.fract ξ) n else 1) := by
  rfl

private lemma cfPerturb_digits_ge_one {ξ : ℝ} (hξ : Irrational ξ) (n : ℕ) :
    ∀ i, 1 ≤ i → 1 ≤ if i < n then GenContFract.cfDigit (Int.fract ξ) i
      else if i = n then 1 + GenContFract.cfDigit (Int.fract ξ) n else 1 := by
  intro i hi
  split_ifs with h1 h2
  · exact one_le_cfDigit_fract hξ hi
  · omega
  · exact le_rfl

private lemma irrational_cfPerturb {ξ : ℝ} (hξ : Irrational ξ) (n : ℕ) :
    Irrational (cfPerturb ξ n) := by
  rw [cfPerturb_def]
  exact GenContFract.irrational_infEvalInt _ (cfPerturb_digits_ge_one hξ n)

private lemma cfPerturb_eq_add_of_pos {ξ : ℝ} (hξ : Irrational ξ) {n : ℕ} (hn : 1 ≤ n) :
    cfPerturb ξ n = (⌊ξ⌋ : ℝ) + GenContFract.infEvalInt 0
      (fun j ↦ if j < n then GenContFract.cfDigit (Int.fract ξ) j
        else if j = n then 1 + GenContFract.cfDigit (Int.fract ξ) n else 1) := by
  rw [cfPerturb_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  exact GenContFract.infEvalInt_eq_add _ (cfPerturb_digits_ge_one hξ n)

private lemma fract_cfPerturb_of_pos {ξ : ℝ} (hξ : Irrational ξ) {n : ℕ} (hn : 1 ≤ n) :
    Int.fract (cfPerturb ξ n) = GenContFract.infEvalInt 0
      (fun j ↦ if j < n then GenContFract.cfDigit (Int.fract ξ) j
        else if j = n then 1 + GenContFract.cfDigit (Int.fract ξ) n else 1) := by
  have hb := cfPerturb_digits_ge_one hξ n
  rw [cfPerturb_eq_add_of_pos hξ hn, add_comm, Int.fract_add_intCast,
    Int.fract_eq_self.mpr ⟨(GenContFract.infEvalInt_zero_pos hb).le,
      GenContFract.infEvalInt_zero_lt_one hb⟩]

private lemma cfDigit_fract_cfPerturb {ξ : ℝ} (hξ : Irrational ξ) {n : ℕ} (hn : 1 ≤ n) {j : ℕ}
    (hj : 1 ≤ j) :
    GenContFract.cfDigit (Int.fract (cfPerturb ξ n)) j =
      if j < n then GenContFract.cfDigit (Int.fract ξ) j
      else if j = n then 1 + GenContFract.cfDigit (Int.fract ξ) n else 1 := by
  rw [fract_cfPerturb_of_pos hξ hn]
  exact GenContFract.cfDigit_infEvalInt_zero (cfPerturb_digits_ge_one hξ n) hj

/-- For irrational $\xi$ and even $n \in \mathbb{N}$, $\xi < \xi_n$ (Lemma 3.8, `BCM.tex:668`). -/
theorem lt_cfPerturb_of_even {ξ : ℝ} (hξ : Irrational ξ) {n : ℕ} (hn : Even n) :
    ξ < cfPerturb ξ n := by
  rcases n with _ | m
  · rw [cfPerturb_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      GenContFract.infEvalInt_eq_add _ (cfPerturb_digits_ge_one hξ 0)]
    have hpos := GenContFract.infEvalInt_zero_pos (cfPerturb_digits_ge_one hξ 0)
    have hlt := Int.lt_floor_add_one ξ
    push_cast; linarith
  · set a := GenContFract.cfDigit (Int.fract ξ)
    have ha : ∀ i, 1 ≤ i → 1 ≤ a i := fun i hi ↦ one_le_cfDigit_fract hξ hi
    have hb := cfPerturb_digits_ge_one hξ (m + 1)
    have hf_eq : Int.fract ξ = GenContFract.infEvalInt 0 a :=
      GenContFract.eq_infEvalInt_of_one_le_cfDigit ⟨Int.fract_nonneg ξ, Int.fract_lt_one ξ⟩ ha
    have hpre : ∀ k, 1 ≤ k → k < m + 1 → a k =
        if k < m + 1 then a k else if k = m + 1 then 1 + a (m + 1) else 1 := fun k _ hk ↦
      (ite_eq_left_iff.mpr fun h ↦ absurd hk h).symm
    have hne : a (m + 1) ≠
        if m + 1 < m + 1 then a (m + 1) else if m + 1 = m + 1 then 1 + a (m + 1) else 1 := by
      simp [a]
    have hcmp := (GenContFract.infEvalInt_lt_iff_of_prefix_eq 0 (Nat.succ_pos m) ha hb hpre hne).mpr
      (Or.inl ⟨hn, by simp [a]⟩)
    rw [← hf_eq] at hcmp
    rw [cfPerturb_eq_add_of_pos hξ (Nat.succ_pos m)]
    linarith [Int.floor_add_fract ξ]

/-- For irrational $\xi$ and odd $n \in \mathbb{N}$, $\xi_n < \xi$ (Lemma 3.8, `BCM.tex:668`). -/
theorem cfPerturb_lt_of_odd {ξ : ℝ} (hξ : Irrational ξ) {n : ℕ} (hn : Odd n) :
    cfPerturb ξ n < ξ := by
  rcases n with _ | m
  · exact absurd hn (by simp)
  · set a := GenContFract.cfDigit (Int.fract ξ)
    have ha : ∀ i, 1 ≤ i → 1 ≤ a i := fun i hi ↦ one_le_cfDigit_fract hξ hi
    have hb := cfPerturb_digits_ge_one hξ (m + 1)
    have hf_eq : Int.fract ξ = GenContFract.infEvalInt 0 a :=
      GenContFract.eq_infEvalInt_of_one_le_cfDigit ⟨Int.fract_nonneg ξ, Int.fract_lt_one ξ⟩ ha
    have hpre : ∀ k, 1 ≤ k → k < m + 1 →
        (if k < m + 1 then a k else if k = m + 1 then 1 + a (m + 1) else 1) = a k :=
      fun k _ hk ↦ ite_eq_left_iff.mpr fun h ↦ absurd hk h
    have hne : (if m + 1 < m + 1 then a (m + 1)
        else if m + 1 = m + 1 then 1 + a (m + 1) else 1) ≠ a (m + 1) := by
      simp [a]
    have hcmp := (GenContFract.infEvalInt_lt_iff_of_prefix_eq 0 (Nat.succ_pos m) hb ha hpre hne).mpr
      (Or.inr ⟨hn, by simp [a]⟩)
    rw [← hf_eq] at hcmp
    rw [cfPerturb_eq_add_of_pos hξ (Nat.succ_pos m)]
    linarith [Int.floor_add_fract ξ]

/-- **Lemma 3.8(i) (`\label{lm1}`, convergence of $\xi_n$)**: for every irrational
$\xi \in \mathbb{R}$, `cfPerturb ξ n` converges to $\xi$ as $n \to \infty$. -/
theorem tendsto_cfPerturb {ξ : ℝ} (hξ : Irrational ξ) :
    Tendsto (cfPerturb ξ) atTop (nhds ξ) := by
  set f : ℝ := Int.fract ξ
  set a : ℕ → ℕ := GenContFract.cfDigit f
  have ha : ∀ i, 1 ≤ i → 1 ≤ a i := fun i hi ↦ one_le_cfDigit_fract hξ hi
  have hf_eq : f = GenContFract.infEvalInt 0 a :=
    GenContFract.eq_infEvalInt_of_one_le_cfDigit ⟨Int.fract_nonneg ξ, Int.fract_lt_one ξ⟩ ha
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  rw [eventually_atTop]
  refine ⟨N + 2, fun n hn ↦ ?_⟩
  set b : ℕ → ℕ := fun j ↦ if j < n then a j else if j = n then 1 + a n else 1
  have hb : ∀ i, 1 ≤ i → 1 ≤ b i := cfPerturb_digits_ge_one hξ n
  have hsub : cfPerturb ξ n - ξ =
      GenContFract.infEvalInt 0 b - GenContFract.infEvalInt 0 a := by
    rw [cfPerturb_eq_add_of_pos hξ (by omega : 1 ≤ n)]
    have hfl := Int.floor_add_fract ξ
    change (⌊ξ⌋ : ℝ) + GenContFract.infEvalInt 0 b - ξ = _
    rw [← hf_eq]
    linarith
  have hpre : ∀ k, 1 ≤ k → k ≤ n - 1 → a k = b k := fun k _ hk2 ↦ by
    dsimp only [b]; exact (ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h).symm
  have hgap := GenContFract.abs_infEvalInt_sub_lt_of_prefix_eq_same_digit 0 (by omega : 1 ≤ n - 1)
    ha hb hpre
  have hq_ge : (N : ℝ) + 1 ≤ (GenContFract.cfDenSeq a (n - 1) : ℝ) := by
    have h1 : n - 1 ≤ GenContFract.cfDenSeq a (n - 1) :=
      GenContFract.le_cfDenSeq fun j hj _ ↦ ha j hj
    exact_mod_cast (by omega : N + 1 ≤ n - 1).trans h1
  have hq_ge1 : (1 : ℝ) ≤ GenContFract.cfDenSeq a (n - 1) := by
    exact_mod_cast GenContFract.cfDenSeq_pos fun j hj _ ↦ ha j hj
  have hq_pred_nn : (0 : ℝ) ≤ GenContFract.cfDenSeq a (n - 1 - 1) := Nat.cast_nonneg _
  have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hden_ge : (N : ℝ) + 1 ≤ (GenContFract.cfDenSeq a (n - 1) : ℝ) *
      ((GenContFract.cfDenSeq a (n - 1) : ℝ) + GenContFract.cfDenSeq a (n - 1 - 1)) := by
    nlinarith
  rw [Real.dist_eq, hsub, abs_sub_comm]
  exact hgap.trans ((one_div_le_one_div_of_le hN_pos hden_ge).trans_lt hN)

private lemma classicalBrjunoSeries_cfPerturb_succ {ξ : ℝ} (hξ : Irrational ξ) {m : ℕ}
    (hm : 1 ≤ m) :
    let a := GenContFract.cfDigit (Int.fract ξ)
    let b : ℕ → ℕ := fun j ↦ if j ≤ m then a j else if j = m + 1 then a (m + 1) + 1 else 1
    classicalBrjunoSeries (cfPerturb ξ (m + 1)) =
      ENNReal.ofReal ((∑ k ∈ Finset.range m, classicalTerm a k) + classicalTerm b m) ∧
    0 ≤ classicalTerm b m - classicalTerm a m ∧
    classicalTerm b m - classicalTerm a m ≤ Real.log 2 / (GenContFract.cfDenSeq a m : ℝ) := by
  dsimp only
  set a : ℕ → ℕ := GenContFract.cfDigit (Int.fract ξ)
  set b : ℕ → ℕ := fun j ↦ if j ≤ m then a j else if j = m + 1 then a (m + 1) + 1 else 1
  have ha : ∀ i, 1 ≤ i → 1 ≤ a i := fun i hi ↦ one_le_cfDigit_fract hξ hi
  obtain ⟨hb, _, _, hk_lt, hdiff, hk_ge⟩ := classicalTerm_perturb_props ha hm
  have hdig_eq : ∀ j, (if j < m + 1 then a j else if j = m + 1 then 1 + a (m + 1) else 1) =
      b j := fun j ↦ by dsimp only [b]; split_ifs <;> omega
  have hξ'_irr : Irrational (cfPerturb ξ (m + 1)) := irrational_cfPerturb hξ (m + 1)
  have hξ'_fract : Int.fract (cfPerturb ξ (m + 1)) = GenContFract.infEvalInt 0 b := by
    rw [fract_cfPerturb_of_pos hξ (Nat.succ_pos m)]
    congr 1; ext j; exact hdig_eq j
  have hterm_b_eq :
      classicalTerm (GenContFract.cfDigit (Int.fract (cfPerturb ξ (m + 1)))) =
        classicalTerm b := by
    ext k; rw [hξ'_fract]
    have hdig : GenContFract.cfDigit (GenContFract.infEvalInt 0 b) (k + 1) = b (k + 1) :=
      GenContFract.cfDigit_infEvalInt_zero hb (Nat.succ_pos k)
    have hden : GenContFract.cfDenSeq (GenContFract.cfDigit (GenContFract.infEvalInt 0 b)) k =
        GenContFract.cfDenSeq b k :=
      GenContFract.cfDenSeq_congr fun j hj _ ↦ GenContFract.cfDigit_infEvalInt_zero hb hj
    simp only [classicalTerm, hdig, hden]
  have hb_sum :
      Summable (classicalTerm (GenContFract.cfDigit (Int.fract (cfPerturb ξ (m + 1))))) := by
    rw [hterm_b_eq]; exact summable_of_ne_finset_zero (s := Finset.range (m + 1)) fun k hk ↦
      hk_ge k (by simpa [Finset.mem_range, not_lt] using hk)
  refine ⟨?_, hdiff.1, hdiff.2⟩
  rw [classicalBrjunoSeries_eq_ofReal_tsum hξ'_irr hb_sum, hterm_b_eq,
    tsum_eq_sum (s := Finset.range (m + 1)) fun k hk ↦
      hk_ge k (by simpa [Finset.mem_range, not_lt] using hk),
    Finset.sum_range_succ, Finset.sum_congr rfl fun k hk ↦ hk_lt k (Finset.mem_range.mp hk)]

/-- **Lemma 3.8(i) (`\label{lm1}`, classical Brjuno series convergence)**: for every irrational
$\xi \in \mathbb{R}$, $\tilde{B}(\xi_n) \to \tilde{B}(\xi)$ in $\mathbb{R}_{\ge 0}^\infty$
(covering both $\tilde{B}(\xi) < \infty$ and $\tilde{B}(\xi) = \top$). -/
theorem tendsto_classicalBrjunoSeries_cfPerturb {ξ : ℝ} (hξ : Irrational ξ) :
    Tendsto (fun n ↦ classicalBrjunoSeries (cfPerturb ξ n)) atTop
      (nhds (classicalBrjunoSeries ξ)) := by
  set a : ℕ → ℕ := GenContFract.cfDigit (Int.fract ξ)
  have ha : ∀ i, 1 ≤ i → 1 ≤ a i := fun i hi ↦ one_le_cfDigit_fract hξ hi
  by_cases htop : classicalBrjunoSeries ξ = ⊤
  · rw [htop]
    have hsum_top : (∑' k : ℕ, ENNReal.ofReal (classicalTerm a k)) = ⊤ := by
      simpa [classicalBrjunoSeries_of_irrational hξ, a, classicalTerm] using htop
    have hts : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, ENNReal.ofReal (classicalTerm a k)) atTop
        (𝓝 ⊤) := by
      have ht := ENNReal.tendsto_nat_tsum (fun k ↦ ENNReal.ofReal (classicalTerm a k))
      rwa [hsum_top] at ht
    refine tendsto_nhds_top_mono hts ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    obtain ⟨heq, hdiff0, _⟩ := classicalBrjunoSeries_cfPerturb_succ hξ (by omega : 1 ≤ m)
    rw [heq, Finset.sum_range_succ,
      ← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ classicalTerm_nonneg ha k,
      ← ENNReal.ofReal_add (Finset.sum_nonneg fun k _ ↦ classicalTerm_nonneg ha k)
        (classicalTerm_nonneg ha m)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · have ha_sum : Summable (classicalTerm a) := by
      refine summable_of_tsum_ofReal_ne_top (classicalTerm_nonneg ha) ?_
      simpa [classicalBrjunoSeries_of_irrational hξ, a, classicalTerm] using htop
    have h_ne : ∀ᶠ n in atTop, classicalBrjunoSeries (cfPerturb ξ n) ≠ ⊤ := by
      filter_upwards [eventually_ge_atTop 2] with n hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [(classicalBrjunoSeries_cfPerturb_succ hξ (by omega : 1 ≤ m)).1]
      exact ENNReal.ofReal_ne_top
    have h_toReal : Tendsto (fun n ↦ (classicalBrjunoSeries (cfPerturb ξ n)).toReal) atTop
        (𝓝 (classicalBrjunoSeries ξ).toReal) := by
      have ht_tail : Tendsto
          (fun n ↦ (∑' k : ℕ, classicalTerm a k) - ∑ k ∈ Finset.range n, classicalTerm a k)
          atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := ∑' k : ℕ, classicalTerm a k)).sub
          ha_sum.hasSum.tendsto_sum_nat
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (ht_tail (Iio_mem_nhds (half_pos hε)))
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      obtain ⟨N₁, hN₁⟩ := exists_nat_one_div_lt (show 0 < ε / (2 * Real.log 2) by positivity)
      rw [eventually_atTop]
      refine ⟨max N₀ N₁ + 2, fun n hn ↦ ?_⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have hm1 : 1 ≤ m := by omega
      obtain ⟨heq, hdiff0, hdiff_le⟩ := classicalBrjunoSeries_cfPerturb_succ hξ hm1
      have hsh : (fun j ↦ classicalTerm a (j + (m + 1))) =
          fun j ↦ classicalTerm a (m + 1 + j) := funext fun j ↦ by congr 1; ring
      have ha_split := ha_sum.sum_add_tsum_nat_add (m + 1)
      rw [Finset.sum_range_succ, hsh] at ha_split
      set b : ℕ → ℕ := fun j ↦ if j ≤ m then a j else if j = m + 1 then a (m + 1) + 1 else 1
      have hnn1 : 0 ≤ ∑ k ∈ Finset.range m, classicalTerm a k + classicalTerm b m := by
        linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.range m) ↦ classicalTerm_nonneg ha k,
          classicalTerm_nonneg ha m, hdiff0]
      have htail_nn : 0 ≤ ∑' j : ℕ, classicalTerm a (m + 1 + j) :=
        tsum_nonneg fun j ↦ classicalTerm_nonneg ha (m + 1 + j)
      have htail_lt : ∑' j : ℕ, classicalTerm a (m + 1 + j) < ε / 2 := by
        have hm_mem : (∑' k : ℕ, classicalTerm a k) -
            ∑ k ∈ Finset.range (m + 1), classicalTerm a k < ε / 2 := hN₀ (m + 1) (by omega)
        rw [Finset.sum_range_succ] at hm_mem
        linarith
      have hm_le_q : (m : ℝ) ≤ (GenContFract.cfDenSeq a m : ℝ) := by
        exact_mod_cast GenContFract.le_cfDenSeq fun j hj _ ↦ ha j hj
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
      have hlog_lt : Real.log 2 / (GenContFract.cfDenSeq a m : ℝ) < ε / 2 := by
        have h1 := (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast (by omega : N₁ + 1 ≤ m) : ((N₁ : ℝ) + 1) ≤ m)).trans_lt hN₁
        have h2 := mul_lt_mul_of_pos_left h1 hlog2_pos
        rw [mul_one_div, show Real.log 2 * (ε / (2 * Real.log 2)) = ε / 2 by
          field_simp [hlog2_pos.ne']] at h2
        exact (div_le_div_of_nonneg_left hlog2_pos.le hm_pos hm_le_q).trans_lt h2
      rw [Real.dist_eq, heq, classicalBrjunoSeries_eq_ofReal_tsum hξ ha_sum,
        ENNReal.toReal_ofReal hnn1,
        ENNReal.toReal_ofReal (tsum_nonneg (classicalTerm_nonneg ha)), ← ha_split,
        show ∑ k ∈ Finset.range m, classicalTerm a k + classicalTerm b m -
          (∑ k ∈ Finset.range m, classicalTerm a k + classicalTerm a m +
            ∑' j : ℕ, classicalTerm a (m + 1 + j)) =
          (classicalTerm b m - classicalTerm a m) - ∑' j : ℕ, classicalTerm a (m + 1 + j) by ring]
      exact (abs_sub _ _).trans_lt
        (by rw [abs_of_nonneg hdiff0, abs_of_nonneg htail_nn]; linarith)
    have h_ofReal := ENNReal.continuous_ofReal.continuousAt.tendsto.comp h_toReal
    rw [ENNReal.ofReal_toReal htop] at h_ofReal
    exact h_ofReal.congr' (h_ne.mono fun n hn ↦ ENNReal.ofReal_toReal hn)

/-- **Lemma 3.8(ii) (`\label{lm1}`, classical case)**: For every $\xi \in \mathbb{R}$ with
$\tilde{B}(\xi) < \infty$ and every $\varepsilon > 0$, there exist $\xi^+ \in (\xi, \xi +
\varepsilon)$ and $\xi^- \in (\xi - \varepsilon, \xi)$ with $\tilde{B}(\xi^\pm) < \infty$ and
$|\tilde{B}(\xi^\pm) - \tilde{B}(\xi)| < \varepsilon$. -/
theorem exists_classicalBrjunoSeries_approx {ξ : ℝ} (hξ : classicalBrjunoSeries ξ ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ξPlus ∈ Ioo ξ (ξ + ε), ∃ ξMinus ∈ Ioo (ξ - ε) ξ,
      classicalBrjunoSeries ξPlus ≠ ⊤ ∧ classicalBrjunoSeries ξMinus ≠ ⊤ ∧
      |(classicalBrjunoSeries ξPlus).toReal - (classicalBrjunoSeries ξ).toReal| < ε ∧
      |(classicalBrjunoSeries ξMinus).toReal - (classicalBrjunoSeries ξ).toReal| < ε := by
  have hξ_irr : Irrational ξ := by
    by_contra hnot; exact hξ (classicalBrjunoSeries_of_not_irrational hnot)
  have h1 : ∀ᶠ n in atTop, |cfPerturb ξ n - ξ| < ε := by
    simpa [Real.dist_eq] using (tendsto_cfPerturb hξ_irr) (Metric.ball_mem_nhds _ hε)
  have h2 : ∀ᶠ n in atTop, classicalBrjunoSeries (cfPerturb ξ n) ≠ ⊤ :=
    Filter.Eventually.mono ((tendsto_classicalBrjunoSeries_cfPerturb hξ_irr)
      (Iio_mem_nhds (lt_top_iff_ne_top.mpr hξ))) fun _ hn ↦ hn.ne
  have h3 : ∀ᶠ n in atTop,
      |(classicalBrjunoSeries (cfPerturb ξ n)).toReal - (classicalBrjunoSeries ξ).toReal| < ε :=
    Filter.Eventually.mono (((ENNReal.continuousAt_toReal hξ).tendsto.comp
      (tendsto_classicalBrjunoSeries_cfPerturb hξ_irr)) (Metric.ball_mem_nhds _ hε))
      fun _ hz ↦ by simpa only [Metric.mem_ball, Real.dist_eq, Function.comp_apply] using hz
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h1.and (h2.and h3))
  have hP := hN (2 * N) (by omega)
  have hM := hN (2 * N + 1) (by omega)
  exact ⟨cfPerturb ξ (2 * N), ⟨lt_cfPerturb_of_even hξ_irr ⟨N, by ring⟩,
      by linarith [(abs_lt.mp hP.1).2]⟩,
    cfPerturb ξ (2 * N + 1), ⟨by linarith [(abs_lt.mp hM.1).1],
      cfPerturb_lt_of_odd hξ_irr ⟨N, by ring⟩⟩,
    hP.2.1, hM.2.1, hP.2.2, hM.2.2⟩

end ClassicalApproximation

/-! ### $\alpha$-Brjuno Approximation (Lemma 3.8) -/

section AlphaApproximation

private lemma exists_decay_rate_of_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      ∀ x : ℝ, Irrational x → ∀ n : ℕ, alphaBeta α x (n + 1) ≤ r ^ n := by
  by_cases hgt : goldenInv < α
  · refine ⟨goldenInv, goldenInv_pos, goldenInv_lt_one, fun x hx n ↦ ?_⟩
    exact (alphaBeta_le_alphaBar_mul_goldenInv_pow hgt hα1 hx n).trans
      (mul_le_of_le_one_left (pow_nonneg goldenInv_pos.le n) (alphaBar_le_one hα0.le hα1))
  · push Not at hgt
    refine ⟨alphaDecayEta α, alphaDecayEta_pos α,
      alphaDecayEta_lt_one hα0 (hgt.trans_lt goldenInv_lt_one), fun x hx n ↦ ?_⟩
    exact (alphaBeta_le_alphaBar_mul_eta_pow hα0 hgt hx n).trans
      (mul_le_of_le_one_left (pow_nonneg (alphaDecayEta_pos α).le n)
        (alphaBar_le_one hα0.le hα1))

private lemma brjunoFun_eq_partialSum_add_of_rat_irrational (q : ℚ) (hα0 : 0 < (q : ℝ))
    (hα1 : (q : ℝ) ≤ 1) {z : ℝ} (hz : Irrational z) (N : ℕ) :
    brjunoFun (q : ℝ) z =
      ENNReal.ofReal (brjunoPartialSum (q : ℝ) z N) +
        ENNReal.ofReal (alphaBeta (q : ℝ) z (N + 1)) *
          brjunoFun (q : ℝ) (alphaOrbit (q : ℝ) z (N + 1)) := by
  set α : ℝ := (q : ℝ)
  set z₀ : ℝ := alphaMod α z
  have hz₀_irr : Irrational z₀ := irrational_alphaMod hz
  have hz₀_pos : 0 < z₀ := by
    rw [show z₀ = alphaOrbit α z 0 from (alphaOrbit_zero α z).symm]
    exact alphaOrbit_pos_of_irrational hz 0
  have hz₀_lt : z₀ < alphaBar α := alphaMod_lt_alphaBar_of_rat_irrational q hz
  have horb : ∀ j : ℕ, alphaOrbit α z₀ j = alphaOrbit α z j := fun j ↦ by
    induction j with
    | zero =>
      rw [alphaOrbit_zero, alphaOrbit_zero,
        alphaMod_eq_self_of_lt_alphaBar hα0.le hα1 hz₀_pos.le hz₀_lt]
    | succ j ih => simp only [alphaOrbit_succ, ih]
  have hbeta : ∀ j : ℕ, alphaBeta α z₀ j = alphaBeta α z j := fun j ↦ by
    induction j with
    | zero => simp only [alphaBeta_zero]
    | succ j ih => simp only [alphaBeta_succ, ih, horb]
  have hf_eq : brjunoFun α z₀ = brjunoFun α z := by
    rw [brjunoFun_of_irrational hz₀_irr, brjunoFun_of_irrational hz]
    congr 1 with j; rw [hbeta j, horb j]
  have hps_eq : brjunoPartialSum α z₀ N = brjunoPartialSum α z N := by
    simp only [brjunoPartialSum_def]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hbeta j, horb j]
  have hit_eq : (alphaGaussMap α)^[N + 1] z₀ = alphaOrbit α z (N + 1) := by
    rw [← alphaOrbit_eq_iterate_of_lt_alphaBar hα0.le hα1 hz₀_pos.le hz₀_lt (N + 1), horb]
  have hmain := brjunoFun_eq_partialSum_add_of_rat q hα0.le hα1 hz₀_irr hz₀_pos hz₀_lt N
  rwa [hf_eq, hps_eq, hbeta (N + 1), hit_eq] at hmain

private lemma brjunoFun_tail_ne_top_of_pos (q : ℚ) (hα0 : 0 < (q : ℝ)) (hα1 : (q : ℝ) ≤ 1)
    {z : ℝ} (hz : Irrational z) (hz_top : brjunoFun (q : ℝ) z ≠ ⊤) (N : ℕ) :
    brjunoFun (q : ℝ) (alphaOrbit (q : ℝ) z (N + 1)) ≠ ⊤ := by
  have heq := brjunoFun_eq_partialSum_add_of_rat_irrational q hα0 hα1 hz N
  intro htop
  have hbeta_pos : 0 < alphaBeta (q : ℝ) z (N + 1) :=
    alphaBeta_pos_of_orbit_ne_zero fun k _ ↦ (irrational_alphaOrbit hz k).ne_zero
  rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hbeta_pos).ne', add_top] at heq
  exact hz_top heq

private lemma brjunoFun_toReal_eq_partialSum_add_of_pos (q : ℚ) (hα0 : 0 < (q : ℝ))
    (hα1 : (q : ℝ) ≤ 1) {z : ℝ} (hz : Irrational z) (hz_top : brjunoFun (q : ℝ) z ≠ ⊤) (N : ℕ) :
    (brjunoFun (q : ℝ) z).toReal = brjunoPartialSum (q : ℝ) z N +
      alphaBeta (q : ℝ) z (N + 1) * (brjunoFun (q : ℝ) (alphaOrbit (q : ℝ) z (N + 1))).toReal := by
  have hy_top := brjunoFun_tail_ne_top_of_pos q hα0 hα1 hz hz_top N
  rw [brjunoFun_eq_partialSum_add_of_rat_irrational q hα0 hα1 hz N,
    ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hy_top),
    ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (brjunoPartialSum_nonneg_of_nonneg hα0.le hα1 hz N),
    ENNReal.toReal_ofReal (alphaBeta_nonneg (q : ℝ) z (N + 1))]

private lemma continuousAt_and_eventually_alphaTailNonzero :
    ∀ {T : List (ℤ × ℤ)} {y₀ : ℝ}, AlphaTailNonzero T y₀ →
      ContinuousAt (alphaTailAction T) y₀ ∧ ∀ᶠ y in nhds y₀, AlphaTailNonzero T y
  | [], _, _ =>
    ⟨by rw [show alphaTailAction [] = id from funext alphaTailAction_nil]; exact continuousAt_id,
      Filter.Eventually.of_forall fun _ ↦ alphaTailNonzero_nil _⟩
  | (a, ε) :: rest, y₀, h => by
    rcases (alphaTailNonzero_cons a ε rest y₀).mp h with ⟨h0, hrest⟩
    have ⟨hcont, hev⟩ := continuousAt_and_eventually_alphaTailNonzero hrest
    have hc : ContinuousAt (fun y : ℝ ↦ (a : ℝ) + (ε : ℝ) * alphaTailAction rest y) y₀ :=
      continuousAt_const.add (continuousAt_const.mul hcont)
    refine ⟨?_, ?_⟩
    · rw [show alphaTailAction ((a, ε) :: rest) =
        fun y : ℝ ↦ ((a : ℝ) + (ε : ℝ) * alphaTailAction rest y)⁻¹ from
        funext fun y ↦ alphaTailAction_cons a ε rest y]
      exact hc.inv₀ h0
    · filter_upwards [hc.eventually_ne h0, hev] with y hy0 hyrest
      exact (alphaTailNonzero_cons a ε rest y).mpr ⟨hy0, hyrest⟩

private lemma abs_brjunoFun_toReal_sub_classical_le_of_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {H : ℝ} (hH_pos : 0 < H)
    (hH : ∀ y : ℝ, brjunoFun α y ≤ classicalBrjunoSeries y + ENNReal.ofReal H ∧
      classicalBrjunoSeries y ≤ brjunoFun α y + ENNReal.ofReal H)
    {y : ℝ} (hy : brjunoFun α y ≠ ⊤) :
    |(brjunoFun α y).toReal - (classicalBrjunoSeries y).toReal| ≤ H := by
  have hy_cl := (brjunoFun_ne_top_iff_classicalBrjunoSeries_ne_top_of_pos hα0 hα1 y).mp hy
  have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hy_cl, ENNReal.ofReal_ne_top⟩) (hH y).1
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hy, ENNReal.ofReal_ne_top⟩) (hH y).2
  rw [ENNReal.toReal_add hy_cl ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hH_pos.le] at h1
  rw [ENNReal.toReal_add hy ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hH_pos.le] at h2
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private lemma alphaSign_eq_one_or_neg_one_local (α x : ℝ) (n : ℕ) :
    alphaSign α x n = 1 ∨ alphaSign α x n = -1 := by
  cases n <;> simp only [alphaSign_zero, alphaSign_succ] <;> split_ifs <;> simp

private lemma alphaOrbit_blockAction_eq {α : ℝ} {a₀ε₀ : ℤ × ℤ} {S : List (ℤ × ℤ)}
    (hε₀ : a₀ε₀.2 = 1 ∨ a₀ε₀.2 = -1) (hS : ∀ p ∈ S, p.2 = 1 ∨ p.2 = -1)
    {y : ℝ} (hy_nz : AlphaTailNonzero S y)
    (hcyl : alphaBlockAction a₀ε₀ S y ∈ alphaCylinder α a₀ε₀ S) :
    alphaOrbit α (alphaBlockAction a₀ε₀ S y) S.length = y := by
  set ξ' : ℝ := alphaBlockAction a₀ε₀ S y
  have hmem := (mem_alphaCylinder_iff α a₀ε₀ S ξ').mp hcyl
  obtain ⟨_, hy'_nz, hξ'_eq⟩ := eq_alphaBlockAction_of_orbit_ne_zero α ξ' (n := S.length)
    fun k _ ↦ (irrational_alphaOrbit hmem.1 k).ne_zero
  rw [hmem.2.2] at hy'_nz; rw [hmem.2.1, hmem.2.2] at hξ'_eq
  have hsub := alphaBlockAction_sub a₀ε₀ S hy'_nz hy_nz
  rw [← hξ'_eq, sub_self] at hsub
  set res := blockCoeffs a₀ε₀ S
  have hden := mul_ne_zero (blockCoeffs_den_ne_zero a₀ε₀ S y hy_nz)
    (blockCoeffs_den_ne_zero a₀ε₀ S (alphaOrbit α ξ' S.length) hy'_nz)
  have hdet : ((res.2.1 * res.2.2.1 - res.1 * res.2.2.2 : ℤ) : ℝ) ≠ 0 := by
    rcases blockCoeffs_det hε₀ hS with h | h <;> rw [h] <;> norm_num
  have hnum := congrArg (· * (((res.2.2.1 : ℝ) + (res.2.2.2 : ℝ) * y) *
    ((res.2.2.1 : ℝ) + (res.2.2.2 : ℝ) * alphaOrbit α ξ' S.length))) hsub.symm
  rw [zero_mul, div_mul_cancel₀ _ hden] at hnum
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hnum).resolve_left hdet)).symm

/-- **Lemma 3.8**: For $\alpha \in \mathbb{Q} \cap (0, 1]$, every point
$\xi \in \mathbb{R}$ with $B_\alpha(\xi) < \infty$ and every $\varepsilon > 0$ admit points
$\xi^+ \in (\xi, \xi + \varepsilon)$ and $\xi^- \in (\xi - \varepsilon, \xi)$ such that
$B_\alpha(\xi^\pm) < \infty$ and $|B_\alpha(\xi^\pm) - B_\alpha(\xi)| < \varepsilon$. -/
theorem exists_brjunoFun_approx_of_pos {q : ℚ} (hα0 : 0 < (q : ℝ)) (hα1 : (q : ℝ) ≤ 1)
    {ξ : ℝ} (hξ : brjunoFun (q : ℝ) ξ ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ ξPlus ∈ Ioo ξ (ξ + ε), ∃ ξMinus ∈ Ioo (ξ - ε) ξ,
      brjunoFun (q : ℝ) ξPlus ≠ ⊤ ∧ brjunoFun (q : ℝ) ξMinus ≠ ⊤ ∧
      |(brjunoFun (q : ℝ) ξPlus).toReal - (brjunoFun (q : ℝ) ξ).toReal| < ε ∧
      |(brjunoFun (q : ℝ) ξMinus).toReal - (brjunoFun (q : ℝ) ξ).toReal| < ε := by
  set α : ℝ := (q : ℝ)
  have hξ_irr : Irrational ξ := by
    by_contra hnot; exact hξ (brjunoFun_of_not_irrational hnot)
  obtain ⟨H, hH_pos, hH⟩ := exists_bound_abs_brjunoFun_sub_classicalBrjunoSeries hα0 hα1
  obtain ⟨r, hr_pos, hr_lt, hr_bound⟩ := exists_decay_rate_of_pos hα0 hα1
  have ht_pow : Tendsto (fun n : ℕ ↦ r ^ n * (2 * H + 2)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt).mul_const (2 * H + 2)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht_pow (Iio_mem_nhds (by positivity : 0 < ε / 4)))
  have hN_pow : r ^ N * (2 * H + 2) < ε / 4 := hN N le_rfl
  set y₀ : ℝ := alphaOrbit α ξ (N + 1)
  set a₀ε₀ : ℤ × ℤ := (alphaDigit α ξ 0, alphaSign α ξ 0)
  set S : List (ℤ × ℤ) := alphaPrefix α ξ (N + 1)
  have hS_len : S.length = N + 1 := alphaPrefix_length α ξ (N + 1)
  have hy₀_top : brjunoFun α y₀ ≠ ⊤ := brjunoFun_tail_ne_top_of_pos q hα0 hα1 hξ_irr hξ N
  have hy₀_cl_top := (brjunoFun_ne_top_iff_classicalBrjunoSeries_ne_top_of_pos hα0 hα1 y₀).mp
    hy₀_top
  have hε₀ : a₀ε₀.2 = 1 ∨ a₀ε₀.2 = -1 := alphaSign_eq_one_or_neg_one_local α ξ 0
  have hS_signs : ∀ p ∈ S, p.2 = 1 ∨ p.2 = -1 := fun p hp ↦ by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
    rw [alphaPrefix_getElem α ξ (N + 1) hj]
    exact alphaSign_eq_one_or_neg_one_local α ξ (j + 1)
  have hξ_cyl : ξ ∈ alphaCylinder α a₀ε₀ S :=
    (mem_alphaCylinder_iff α a₀ε₀ S ξ).mpr ⟨hξ_irr, rfl, by simp [S, hS_len]⟩
  obtain ⟨U₁, hU₁_open, hξ_U₁, hU₁_cyl, _⟩ :=
    exists_open_contDiffOn_brjunoPartialSum_alphaCylinder q a₀ε₀ S hξ_cyl
  set M₀ : ℝ := (brjunoFun α y₀).toReal
  have hps_ev : ∀ᶠ z in nhds ξ, |brjunoPartialSum α z N - brjunoPartialSum α ξ N| < ε / 4 := by
    have hm : ∀ᶠ z in nhds ξ,
        brjunoPartialSum α z N ∈ Metric.ball (brjunoPartialSum α ξ N) (ε / 4) :=
      (contDiffAt_brjunoPartialSum_of_rat_irrational_of_pos q hα0 hα1 hξ_irr
        N).continuousAt.tendsto (Metric.ball_mem_nhds _ (by positivity))
    exact hm.mono fun z hz ↦ by simpa only [Metric.mem_ball, Real.dist_eq] using hz
  have hbt_ev : ∀ᶠ z in nhds ξ,
      |alphaBeta α z (N + 1) - alphaBeta α ξ (N + 1)| < (ε / 4) / (M₀ + 1) := by
    have hm : ∀ᶠ z in nhds ξ,
        alphaBeta α z (N + 1) ∈ Metric.ball (alphaBeta α ξ (N + 1)) ((ε / 4) / (M₀ + 1)) :=
      (contDiffAt_alphaBeta_of_rat_irrational q hξ_irr (N + 1)).continuousAt.tendsto
        (Metric.ball_mem_nhds _ (by positivity))
    exact hm.mono fun z hz ↦ by simpa only [Metric.mem_ball, Real.dist_eq] using hz
  have hU₁_ev : ∀ᶠ z in nhds ξ, z ∈ U₁ := hU₁_open.mem_nhds hξ_U₁
  have hIoo_ev : ∀ᶠ z in nhds ξ, z ∈ Ioo (ξ - ε) (ξ + ε) :=
    Ioo_mem_nhds (by linarith) (by linarith)
  have h_U_ev : ∀ᶠ z in nhds ξ, z ∈ U₁ ∧ z ∈ Ioo (ξ - ε) (ξ + ε) ∧
      |brjunoPartialSum α z N - brjunoPartialSum α ξ N| < ε / 4 ∧
      |alphaBeta α z (N + 1) - alphaBeta α ξ (N + 1)| < (ε / 4) / (M₀ + 1) :=
    hU₁_ev.and (hIoo_ev.and (hps_ev.and hbt_ev))
  obtain ⟨U, hU_sub, hU_open, hξ_U⟩ := mem_nhds_iff.mp h_U_ev
  obtain ⟨_, hy₀_nz, hξ_eq⟩ := eq_alphaBlockAction_of_orbit_ne_zero α ξ (n := N + 1)
    fun k _ ↦ (irrational_alphaOrbit hξ_irr k).ne_zero
  set res := blockCoeffs a₀ε₀ S
  set D : ℝ → ℝ := fun y ↦ (res.2.2.1 : ℝ) + (res.2.2.2 : ℝ) * y
  have hD₀ : D y₀ ≠ 0 := blockCoeffs_den_ne_zero a₀ε₀ S y₀ hy₀_nz
  have hD_cont : Continuous (fun y ↦ D y * D y₀) :=
    (continuous_const.add (continuous_const.mul continuous_id)).mul continuous_const
  have hy_ev_nz : ∀ᶠ y in nhds y₀, AlphaTailNonzero S y :=
    (continuousAt_and_eventually_alphaTailNonzero hy₀_nz).2
  have hact_ev : ∀ᶠ y in nhds y₀, alphaBlockAction a₀ε₀ S y ∈ U :=
    (hasDerivAt_alphaBlockAction a₀ε₀ S hy_ev_nz).continuousAt.tendsto
      (hU_open.mem_nhds (by rwa [← hξ_eq]))
  obtain ⟨δy, hδy_pos, hδy_ball⟩ := Metric.mem_nhds_iff.mp (hy_ev_nz.and (hact_ev.and
    (hD_cont.continuousAt.eventually (Ioi_mem_nhds (mul_self_pos.mpr hD₀)))))
  obtain ⟨yPlus, hyPlus_mem, yMinus, hyMinus_mem, hyPlus_cl, hyMinus_cl, hyPlus_val, hyMinus_val⟩ :=
    exists_classicalBrjunoSeries_approx hy₀_cl_top (lt_min hδy_pos zero_lt_one)
  have h_lift : ∀ {y : ℝ}, y ∈ Ioo (y₀ - min δy 1) (y₀ + min δy 1) →
      classicalBrjunoSeries y ≠ ⊤ →
      |(classicalBrjunoSeries y).toReal - (classicalBrjunoSeries y₀).toReal| < min δy 1 →
      let ξ' : ℝ := alphaBlockAction a₀ε₀ S y
      ξ' ∈ Ioo (ξ - ε) (ξ + ε) ∧ brjunoFun α ξ' ≠ ⊤ ∧
      |(brjunoFun α ξ').toReal - (brjunoFun α ξ).toReal| < ε ∧
      (ξ' - ξ = ((res.2.1 * res.2.2.1 - res.1 * res.2.2.2 : ℤ) : ℝ) *
        (y - y₀) / (D y * D y₀) ∧ 0 < D y * D y₀) := by
    intro y hy_Ioo hy_cl hy_cl_val ξ'
    have hy_ball : y ∈ Metric.ball y₀ δy := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hy_Ioo.1, min_le_left δy 1], by linarith [hy_Ioo.2, min_le_left δy 1]⟩
    obtain ⟨hy_nz, hξ'_U, hDy⟩ := hδy_ball hy_ball
    have hξ'_mem := hU_sub hξ'_U
    have hy_irr : Irrational y := by
      by_contra hnot; exact hy_cl (classicalBrjunoSeries_of_not_irrational hnot)
    have hξ'_irr : Irrational ξ' := (irrational_alphaBlockAction_iff hε₀ hS_signs hy_nz).mpr hy_irr
    have horb_eq : alphaOrbit α ξ' (N + 1) = y := by
      simpa [hS_len] using alphaOrbit_blockAction_eq hε₀ hS_signs hy_nz
        (hU₁_cyl ⟨hξ'_mem.1, hξ'_irr⟩)
    have hy_top := (brjunoFun_ne_top_iff_classicalBrjunoSeries_ne_top_of_pos hα0 hα1 y).mpr hy_cl
    have hξ'_top : brjunoFun α ξ' ≠ ⊤ := by
      rw [brjunoFun_eq_partialSum_add_of_rat_irrational q hα0 hα1 hξ'_irr N, horb_eq]
      exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hy_top⟩
    have hy_toReal_diff : |(brjunoFun α y).toReal - M₀| ≤ 2 * H + 1 := by
      have h1 := abs_brjunoFun_toReal_sub_classical_le_of_pos hα0 hα1 hH_pos hH hy_top
      have h2 := abs_brjunoFun_toReal_sub_classical_le_of_pos hα0 hα1 hH_pos hH hy₀_top
      have h3 : |(classicalBrjunoSeries y).toReal - (classicalBrjunoSeries y₀).toReal| ≤ 1 :=
        hy_cl_val.le.trans (min_le_right _ _)
      rw [abs_sub_comm] at h2
      linarith [abs_sub_le (brjunoFun α y).toReal (classicalBrjunoSeries y).toReal M₀,
        abs_sub_le (classicalBrjunoSeries y).toReal (classicalBrjunoSeries y₀).toReal M₀]
    have h_diff_eq : (brjunoFun α ξ').toReal - (brjunoFun α ξ).toReal =
        (brjunoPartialSum α ξ' N - brjunoPartialSum α ξ N) +
        alphaBeta α ξ' (N + 1) * ((brjunoFun α y).toReal - M₀) +
        (alphaBeta α ξ' (N + 1) - alphaBeta α ξ (N + 1)) * M₀ := by
      rw [brjunoFun_toReal_eq_partialSum_add_of_pos q hα0 hα1 hξ'_irr hξ'_top N, horb_eq,
        brjunoFun_toReal_eq_partialSum_add_of_pos q hα0 hα1 hξ_irr hξ N]
      dsimp only [M₀, y₀]; ring
    have hterm2 : |alphaBeta α ξ' (N + 1) * ((brjunoFun α y).toReal - M₀)| < ε / 4 := by
      rw [abs_mul, abs_of_nonneg (alphaBeta_nonneg α ξ' (N + 1))]
      have h1 := mul_le_mul (hr_bound ξ' hξ'_irr N) hy_toReal_diff (abs_nonneg _)
        (pow_nonneg hr_pos.le N)
      have h2 : r ^ N * (2 * H + 1) ≤ r ^ N * (2 * H + 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hr_pos.le N)
      linarith
    have hterm3 : |(alphaBeta α ξ' (N + 1) - alphaBeta α ξ (N + 1)) * M₀| < ε / 4 := by
      have hM₀_nn : 0 ≤ M₀ := ENNReal.toReal_nonneg
      rw [abs_mul, abs_of_nonneg hM₀_nn]
      have h1 := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one : M₀ ≤ M₀ + 1)
        (abs_nonneg (alphaBeta α ξ' (N + 1) - alphaBeta α ξ (N + 1)))
      have h2 := mul_lt_mul_of_pos_right hξ'_mem.2.2.2 (by linarith : 0 < M₀ + 1)
      rw [div_mul_cancel₀ _ (by linarith)] at h2; exact h1.trans_lt h2
    have hval_lt : |(brjunoFun α ξ').toReal - (brjunoFun α ξ).toReal| < ε := by
      rw [h_diff_eq]
      linarith [hξ'_mem.2.2.1, abs_add_le (brjunoPartialSum α ξ' N - brjunoPartialSum α ξ N +
        alphaBeta α ξ' (N + 1) * ((brjunoFun α y).toReal - M₀))
        ((alphaBeta α ξ' (N + 1) - alphaBeta α ξ (N + 1)) * M₀),
        abs_add_le (brjunoPartialSum α ξ' N - brjunoPartialSum α ξ N)
          (alphaBeta α ξ' (N + 1) * ((brjunoFun α y).toReal - M₀))]
    refine ⟨hξ'_mem.2.1, hξ'_top, hval_lt, ?_, hDy⟩
    have hsub := alphaBlockAction_sub a₀ε₀ S hy₀_nz hy_nz; rwa [← hξ_eq] at hsub
  have hmin_pos : 0 < min δy 1 := lt_min hδy_pos zero_lt_one
  have hP := h_lift ⟨by linarith [hyPlus_mem.1], hyPlus_mem.2⟩ hyPlus_cl hyPlus_val
  have hM := h_lift ⟨hyMinus_mem.1, by linarith [hyMinus_mem.2]⟩ hyMinus_cl hyMinus_val
  rcases blockCoeffs_det hε₀ hS_signs with hdet | hdet
  · have hgt : ξ < alphaBlockAction a₀ε₀ S yPlus := by
      have := hP.2.2.2.1; rw [hdet, Int.cast_one] at this
      linarith [div_pos (mul_pos one_pos (sub_pos.mpr hyPlus_mem.1)) hP.2.2.2.2]
    have hlt : alphaBlockAction a₀ε₀ S yMinus < ξ := by
      have := hM.2.2.2.1; rw [hdet, Int.cast_one] at this
      linarith [div_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg one_pos (sub_neg.mpr hyMinus_mem.2)) hM.2.2.2.2]
    exact ⟨_, ⟨hgt, hP.1.2⟩, _, ⟨hM.1.1, hlt⟩, hP.2.1, hM.2.1, hP.2.2.1, hM.2.2.1⟩
  · have hgt : ξ < alphaBlockAction a₀ε₀ S yMinus := by
      have := hM.2.2.2.1; rw [hdet, Int.cast_neg, Int.cast_one] at this
      linarith [div_pos (mul_pos_of_neg_of_neg (by norm_num : (-1 : ℝ) < 0)
        (sub_neg.mpr hyMinus_mem.2)) hM.2.2.2.2]
    have hlt : alphaBlockAction a₀ε₀ S yPlus < ξ := by
      have := hP.2.2.2.1; rw [hdet, Int.cast_neg, Int.cast_one] at this
      linarith [div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num : (-1 : ℝ) < 0)
        (sub_pos.mpr hyPlus_mem.1)) hP.2.2.2.2]
    exact ⟨_, ⟨hgt, hM.1.2⟩, _, ⟨hP.1.1, hlt⟩, hM.2.1, hP.2.1, hM.2.2.1, hP.2.2.1⟩

/-- **Lemma 3.8 (`\label{lm1}`, $[1/2, 1]$ specialization)**: two-sided approximation for $B_q$
when $q \in \mathbb{Q} \cap [1/2, 1]$. -/
theorem exists_brjunoFun_approx {q : ℚ} (hα0 : 1 / 2 ≤ (q : ℝ)) (hα1 : (q : ℝ) ≤ 1)
    {ξ : ℝ} (hξ : brjunoFun (q : ℝ) ξ ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ ξPlus ∈ Ioo ξ (ξ + ε), ∃ ξMinus ∈ Ioo (ξ - ε) ξ,
      brjunoFun (q : ℝ) ξPlus ≠ ⊤ ∧ brjunoFun (q : ℝ) ξMinus ≠ ⊤ ∧
      |(brjunoFun (q : ℝ) ξPlus).toReal - (brjunoFun (q : ℝ) ξ).toReal| < ε ∧
      |(brjunoFun (q : ℝ) ξMinus).toReal - (brjunoFun (q : ℝ) ξ).toReal| < ε :=
  exists_brjunoFun_approx_of_pos (by linarith) hα1 hξ hε

private lemma infEvalInt_congr_pos {a₀ : ℤ} {a a' : ℕ → ℕ} (h : ∀ i, 1 ≤ i → a i = a' i) :
    GenContFract.infEvalInt a₀ a = GenContFract.infEvalInt a₀ a' := by
  have heq : GenContFract.finEvalInt a₀ a = GenContFract.finEvalInt a₀ a' := by
    ext n; simp only [GenContFract.finEvalInt_def, GenContFract.finEvalList_def, List.map_map]
    congr 2; exact List.map_congr_left fun i _ ↦ by simp [h (i + 1) (by omega)]
  simp only [GenContFract.infEvalInt_def, heq]

private lemma cfTailEval_cfPerturb {ξ : ℝ} (hξ : Irrational ξ) {b₀ b₁ K n : ℕ}
    (hb₀ : 1 ≤ b₀) (hb₁ : 1 ≤ b₁) (hK : 1 ≤ K) (hn : K ≤ n) :
    cfTailEval (cfPerturb ξ n) b₀ b₁ K = cfPerturb (cfTailEval ξ b₀ b₁ K) (n - K + 3) := by
  set y : ℝ := cfTailEval ξ b₀ b₁ K
  have hy_bd := cfTailEval_bounds hξ b₀ b₁ K hb₀ hb₁ hK
  have hy_fl : ⌊y⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hy_bd.1.le, hy_bd.2.1⟩
  have hy_fr : Int.fract y = y := Int.fract_eq_self.mpr ⟨hy_bd.1.le, hy_bd.2.1⟩
  have hts_ge : ∀ i, 1 ≤ i → 1 ≤ cfTailSeq ξ b₀ b₁ K i := fun i hi ↦ by
    rcases i with _ | _ | _ | j
    · omega
    · rw [cfTailSeq_one]; exact hb₀
    · rw [cfTailSeq_two]; exact hb₁
    · rw [cfTailSeq_add_three, cfA_apply]; exact one_le_cfDigit_fract hξ (by omega)
  have hy_irr : Irrational y := by
    dsimp only [y]; rw [cfTailEval_def]; exact GenContFract.irrational_infEvalInt 0 hts_ge
  have hdig_y : ∀ i, 1 ≤ i → GenContFract.cfDigit (Int.fract y) i = cfTailSeq ξ b₀ b₁ K i := by
    intro i hi; rw [hy_fr]; dsimp only [y]; rw [cfTailEval_def]
    exact GenContFract.cfDigit_infEvalInt_zero hts_ge hi
  rw [cfTailEval_def, cfPerturb_eq_add_of_pos hy_irr (by omega : 1 ≤ n - K + 3), hy_fl,
    Int.cast_zero, zero_add]
  refine infEvalInt_congr_pos fun i hi ↦ ?_
  have hn1 : 1 ≤ n := hK.trans hn
  rcases i with _ | _ | _ | j
  · omega
  · rw [cfTailSeq_one, ite_eq_left_iff.mpr fun h ↦ absurd (by omega : 1 < n - K + 3) h,
      hdig_y 1 le_rfl, cfTailSeq_one]
  · rw [cfTailSeq_two, ite_eq_left_iff.mpr fun h ↦ absurd (by omega : 2 < n - K + 3) h,
      hdig_y 2 (by omega), cfTailSeq_two]
  · rw [cfTailSeq_add_three, cfA_apply, cfDigit_fract_cfPerturb hξ hn1 (by omega : 1 ≤ K + j)]
    have hdig_j := hdig_y (j + 3) (by omega)
    rw [cfTailSeq_add_three, cfA_apply] at hdig_j
    split_ifs with h1 h2 h3 h4 <;> try omega
    · exact hdig_j.symm
    · rw [show n - K + 3 = j + 3 by omega, hdig_j, show K + j = n by omega]

private lemma tendsto_fract_cfPerturb {ξ : ℝ} (hξ : Irrational ξ) :
    Tendsto (fun n ↦ Int.fract (cfPerturb ξ n)) atTop (𝓝 (Int.fract ξ)) := by
  have h_eq : (fun n ↦ Int.fract (cfPerturb ξ n)) =ᶠ[atTop] fun n ↦ cfPerturb ξ n - (⌊ξ⌋ : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [fract_cfPerturb_of_pos hξ hn, cfPerturb_eq_add_of_pos hξ hn]; ring
  refine Tendsto.congr' h_eq.symm ?_
  rw [Int.fract]; exact (tendsto_cfPerturb hξ).sub_const (⌊ξ⌋ : ℝ)

private lemma tendsto_cfTailEval_cfPerturb {ξ : ℝ} (hξ : Irrational ξ) {b₀ b₁ K : ℕ}
    (hb₀ : 1 ≤ b₀) (hb₁ : 1 ≤ b₁) (hK : 1 ≤ K) :
    Tendsto (fun n ↦ cfTailEval (cfPerturb ξ n) b₀ b₁ K) atTop (𝓝 (cfTailEval ξ b₀ b₁ K)) := by
  have hy_irr : Irrational (cfTailEval ξ b₀ b₁ K) := by
    rw [cfTailEval_def]
    exact GenContFract.irrational_infEvalInt 0 fun i hi ↦ by
      rcases i with _ | _ | _ | j
      · omega
      · rw [cfTailSeq_one]; exact hb₀
      · rw [cfTailSeq_two]; exact hb₁
      · rw [cfTailSeq_add_three, cfA_apply]; exact one_le_cfDigit_fract hξ (by omega)
  have h_idx : Tendsto (fun n : ℕ ↦ n - K + 3) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨N + K, fun n hn ↦ by omega⟩
  have h_eq : (fun n ↦ cfTailEval (cfPerturb ξ n) b₀ b₁ K) =ᶠ[atTop]
      fun n ↦ cfPerturb (cfTailEval ξ b₀ b₁ K) (n - K + 3) :=
    (eventually_ge_atTop K).mono fun n hn ↦ cfTailEval_cfPerturb hξ hb₀ hb₁ hK hn
  exact ((tendsto_cfPerturb hy_irr).comp h_idx).congr' h_eq.symm

private lemma cfState_cfPerturb_eventually_eq (q : ℚ) (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) ≤ 1)
    {ξ : ℝ} (hξ : Irrational ξ) :
    ∀ M : ℕ, ∀ᶠ n in atTop, cfState (q : ℝ) (cfPerturb ξ n) M = cfState (q : ℝ) ξ M
  | 0 => by
    have hf_irr : Irrational (Int.fract ξ) := by rw [Int.fract]; exact hξ.sub_intCast ⌊ξ⌋
    have hf_ne : Int.fract ξ ≠ alphaBar (q : ℝ) := by
      rcases le_total (q : ℝ) (1 - (q : ℝ)) with h | h
      · rw [alphaBar_def, max_eq_right h, show (1 : ℝ) - (q : ℝ) =
          ((1 - q : ℚ) : ℝ) by push_cast; rfl]
        exact hf_irr.ne_rat (1 - q)
      · rw [alphaBar_def, max_eq_left h]; exact hf_irr.ne_rat q
    have h_cmp : ∀ᶠ n in atTop,
        (Int.fract (cfPerturb ξ n) < alphaBar (q : ℝ)) ↔ (Int.fract ξ < alphaBar (q : ℝ)) := by
      rcases lt_or_gt_of_ne hf_ne with hlt | hgt
      · exact Filter.Eventually.mono ((tendsto_fract_cfPerturb hξ) (Iio_mem_nhds hlt))
          fun n hn ↦ iff_of_true hn hlt
      · exact Filter.Eventually.mono ((tendsto_fract_cfPerturb hξ) (Ioi_mem_nhds hgt))
          fun n hn ↦ iff_of_false (not_lt.mpr hn.le) (not_lt.mpr hgt.le)
    filter_upwards [eventually_ge_atTop 4, h_cmp] with n hn4 hcmp
    rw [cfState_zero, cfState_zero, cfA_apply, cfA_apply, cfA_apply,
      cfDigit_fract_cfPerturb hξ (by omega) (by omega),
      cfDigit_fract_cfPerturb hξ (by omega) (by omega),
      cfDigit_fract_cfPerturb hξ (by omega) (by omega),
      ite_eq_left_iff.mpr fun h ↦ absurd (by omega : 1 < n) h,
      ite_eq_left_iff.mpr fun h ↦ absurd (by omega : 2 < n) h,
      ite_eq_left_iff.mpr fun h ↦ absurd (by omega : 3 < n) h,
      ← cfA_apply, ← cfA_apply, ← cfA_apply]
    simp only [hcmp]
  | M + 1 => by
    have ih := cfState_cfPerturb_eventually_eq q hq0 hq1 hξ M
    rcases cfState_inv hq0 hq1 hξ M with ⟨_, hb', hK, _⟩
    set st := cfState (q : ℝ) ξ M
    have hst_eq : cfState (q : ℝ) ξ M = st := rfl
    have hK_ge3 : 3 ≤ st.2.2 := hK
    have hb₂ : 1 ≤ cfA ξ st.2.2 := by rw [cfA_apply]; exact one_le_cfDigit_fract hξ (by omega)
    have hz_irr : Irrational (cfTailEval ξ st.2.1 (cfA ξ st.2.2) (st.2.2 + 1)) := by
      rw [cfTailEval_def]
      exact GenContFract.irrational_infEvalInt 0 fun i hi ↦ by
        rcases i with _ | _ | _ | j
        · omega
        · rw [cfTailSeq_one]; exact hb'
        · rw [cfTailSeq_two]; exact hb₂
        · rw [cfTailSeq_add_three, cfA_apply]; exact one_le_cfDigit_fract hξ (by omega)
    have hz_ne : cfTailEval ξ st.2.1 (cfA ξ st.2.2) (st.2.2 + 1) ≠ (q : ℝ) := hz_irr.ne_rat q
    have ht := tendsto_cfTailEval_cfPerturb hξ hb' hb₂ (by omega : 1 ≤ st.2.2 + 1)
    have h_cmp : ∀ᶠ n in atTop,
        (cfTailEval (cfPerturb ξ n) st.2.1 (cfA ξ st.2.2) (st.2.2 + 1) < (q : ℝ)) ↔
          (cfTailEval ξ st.2.1 (cfA ξ st.2.2) (st.2.2 + 1) < (q : ℝ)) := by
      rcases lt_or_gt_of_ne hz_ne with hlt | hgt
      · exact Filter.Eventually.mono (ht (Iio_mem_nhds hlt)) fun n hn ↦ iff_of_true hn hlt
      · exact Filter.Eventually.mono (ht (Ioi_mem_nhds hgt)) fun n hn ↦
          iff_of_false (not_lt.mpr hn.le) (not_lt.mpr hgt.le)
    filter_upwards [ih, eventually_ge_atTop (st.2.2 + 2), h_cmp] with n hst hnK hcmp
    have hK0 : cfA (cfPerturb ξ n) st.2.2 = cfA ξ st.2.2 := by
      rw [cfA_apply, cfA_apply, cfDigit_fract_cfPerturb hξ (by omega) (by omega),
        ite_eq_left_iff.mpr fun h ↦ absurd (by omega : st.2.2 < n) h]
    have hK1 : cfA (cfPerturb ξ n) (st.2.2 + 1) = cfA ξ (st.2.2 + 1) := by
      rw [cfA_apply, cfA_apply, cfDigit_fract_cfPerturb hξ (by omega) (by omega),
        ite_eq_left_iff.mpr fun h ↦ absurd (by omega : st.2.2 + 1 < n) h]
    rw [cfState_succ, cfState_succ]; dsimp only
    rw [hst, hst_eq, hK0, hK1]
    simp only [hcmp]

private lemma eventually_brjunoFun_cfPerturb_ne_top_and_abs_lt {q : ℚ} (hq0 : 0 < (q : ℝ))
    (hq1 : (q : ℝ) ≤ 1) {ξ : ℝ} (hξ : Irrational ξ) (hξ_top : brjunoFun (q : ℝ) ξ ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, brjunoFun (q : ℝ) (cfPerturb ξ n) ≠ ⊤ ∧
      |(brjunoFun (q : ℝ) (cfPerturb ξ n)).toReal - (brjunoFun (q : ℝ) ξ).toReal| < ε := by
  set α : ℝ := (q : ℝ)
  obtain ⟨H, hH_pos, hH⟩ := exists_bound_abs_brjunoFun_sub_classicalBrjunoSeries hq0 hq1
  obtain ⟨r, hr_pos, hr_lt, hr_bound⟩ := exists_decay_rate_of_pos hq0 hq1
  have ht_pow : Tendsto (fun n : ℕ ↦ r ^ n * (2 * H + 2)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt).mul_const (2 * H + 2)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht_pow (Iio_mem_nhds (by positivity : 0 < ε / 4)))
  have hN_pow : r ^ N * (2 * H + 2) < ε / 4 := hN N le_rfl
  set y₀ : ℝ := alphaOrbit α ξ (N + 1)
  set M₀ : ℝ := (brjunoFun α y₀).toReal
  have hy₀_top : brjunoFun α y₀ ≠ ⊤ := brjunoFun_tail_ne_top_of_pos q hq0 hq1 hξ hξ_top N
  have hy₀_cl_top := (brjunoFun_ne_top_iff_classicalBrjunoSeries_ne_top_of_pos hq0 hq1 y₀).mp
    hy₀_top
  have hy₀_irr : Irrational y₀ := irrational_alphaOrbit hξ (N + 1)
  set st := cfState α ξ (N + 1)
  rcases cfState_inv hq0 hq1 hξ (N + 1) with ⟨hst1, hst2, hst3, hy₀_tail, _⟩
  have hst3_ge : 3 ≤ st.2.2 := hst3
  have h_idx : Tendsto (fun n : ℕ ↦ n - st.2.2 + 3) atTop atTop :=
    tendsto_atTop_atTop.mpr fun K ↦ ⟨K + st.2.2, fun n hn ↦ by omega⟩
  have ht_tail : Tendsto (fun n ↦ classicalBrjunoSeries (cfPerturb y₀ (n - st.2.2 + 3))) atTop
      (𝓝 (classicalBrjunoSeries y₀)) :=
    (tendsto_classicalBrjunoSeries_cfPerturb hy₀_irr).comp h_idx
  have h_tail_ne : ∀ᶠ n in atTop, classicalBrjunoSeries (cfPerturb y₀ (n - st.2.2 + 3)) ≠ ⊤ :=
    Filter.Eventually.mono (ht_tail (Iio_mem_nhds (lt_top_iff_ne_top.mpr hy₀_cl_top)))
      fun _ hn ↦ hn.ne
  have h_tail_val : ∀ᶠ n in atTop,
      |(classicalBrjunoSeries (cfPerturb y₀ (n - st.2.2 + 3))).toReal -
        (classicalBrjunoSeries y₀).toReal| < 1 :=
    Filter.Eventually.mono (((ENNReal.continuousAt_toReal hy₀_cl_top).tendsto.comp ht_tail)
      (Metric.ball_mem_nhds _ one_pos))
      fun _ hz ↦ by simpa only [Metric.mem_ball, Real.dist_eq, Function.comp_apply] using hz
  have hps_ev : ∀ᶠ n in atTop,
      |brjunoPartialSum α (cfPerturb ξ n) N - brjunoPartialSum α ξ N| < ε / 4 :=
    Filter.Eventually.mono (((contDiffAt_brjunoPartialSum_of_rat_irrational_of_pos q hq0 hq1 hξ
      N).continuousAt.tendsto.comp (tendsto_cfPerturb hξ))
      (Metric.ball_mem_nhds (brjunoPartialSum α ξ N) (by positivity : 0 < ε / 4)))
      fun _ hz ↦ by
        dsimp only [α]; simpa only [Metric.mem_ball, Real.dist_eq, Function.comp_apply] using hz
  have hbt_ev : ∀ᶠ n in atTop,
      |alphaBeta α (cfPerturb ξ n) (N + 1) - alphaBeta α ξ (N + 1)| < (ε / 4) / (M₀ + 1) :=
    Filter.Eventually.mono (((contDiffAt_alphaBeta_of_rat_irrational q hξ
      (N + 1)).continuousAt.tendsto.comp (tendsto_cfPerturb hξ))
      (Metric.ball_mem_nhds (alphaBeta α ξ (N + 1)) (by positivity : 0 < (ε / 4) / (M₀ + 1))))
      fun _ hz ↦ by
        dsimp only [α]; simpa only [Metric.mem_ball, Real.dist_eq, Function.comp_apply] using hz
  filter_upwards [cfState_cfPerturb_eventually_eq q hq0 hq1 hξ (N + 1),
    eventually_ge_atTop st.2.2, h_tail_ne, h_tail_val, hps_ev, hbt_ev] with
    n hst hnK hy_cl hy_cl_val hps hbt
  set ξn := cfPerturb ξ n
  set yn := alphaOrbit α ξn (N + 1)
  have hξn_irr : Irrational ξn := irrational_cfPerturb hξ n
  have horb_eq : yn = cfPerturb y₀ (n - st.2.2 + 3) := by
    have h1 := (cfState_inv hq0 hq1 hξn_irr (N + 1)).2.2.2.1
    have hst' : cfState α ξn (N + 1) = st := hst
    have hy₀_tail' : cfTailEval ξ st.1 st.2.1 st.2.2 = y₀ := hy₀_tail.symm
    rw [hst'] at h1
    rw [show yn = alphaOrbit α ξn (N + 1) from rfl, h1, ← hy₀_tail']
    exact cfTailEval_cfPerturb hξ hst1 hst2 (by omega : 1 ≤ st.2.2) hnK
  rw [← horb_eq] at hy_cl hy_cl_val
  have hy_top := (brjunoFun_ne_top_iff_classicalBrjunoSeries_ne_top_of_pos hq0 hq1 yn).mpr hy_cl
  have hξn_top : brjunoFun α ξn ≠ ⊤ := by
    rw [brjunoFun_eq_partialSum_add_of_rat_irrational q hq0 hq1 hξn_irr N]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hy_top⟩
  have hy_toReal_diff : |(brjunoFun α yn).toReal - M₀| ≤ 2 * H + 1 := by
    have h1 := abs_brjunoFun_toReal_sub_classical_le_of_pos hq0 hq1 hH_pos hH hy_top
    have h2 := abs_brjunoFun_toReal_sub_classical_le_of_pos hq0 hq1 hH_pos hH hy₀_top
    rw [abs_sub_comm] at h2
    linarith [abs_sub_le (brjunoFun α yn).toReal (classicalBrjunoSeries yn).toReal M₀,
      abs_sub_le (classicalBrjunoSeries yn).toReal (classicalBrjunoSeries y₀).toReal M₀]
  have h_diff_eq : (brjunoFun α ξn).toReal - (brjunoFun α ξ).toReal =
      (brjunoPartialSum α ξn N - brjunoPartialSum α ξ N) +
      alphaBeta α ξn (N + 1) * ((brjunoFun α yn).toReal - M₀) +
      (alphaBeta α ξn (N + 1) - alphaBeta α ξ (N + 1)) * M₀ := by
    rw [brjunoFun_toReal_eq_partialSum_add_of_pos q hq0 hq1 hξn_irr hξn_top N,
      brjunoFun_toReal_eq_partialSum_add_of_pos q hq0 hq1 hξ hξ_top N]
    dsimp only [M₀, y₀, yn]; ring
  have hterm2 : |alphaBeta α ξn (N + 1) * ((brjunoFun α yn).toReal - M₀)| < ε / 4 := by
    rw [abs_mul, abs_of_nonneg (alphaBeta_nonneg α ξn (N + 1))]
    have h1 := mul_le_mul (hr_bound ξn hξn_irr N) hy_toReal_diff (abs_nonneg _)
      (pow_nonneg hr_pos.le N)
    have h2 : r ^ N * (2 * H + 1) ≤ r ^ N * (2 * H + 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hr_pos.le N)
    linarith
  have hterm3 : |(alphaBeta α ξn (N + 1) - alphaBeta α ξ (N + 1)) * M₀| < ε / 4 := by
    have hM₀_nn : 0 ≤ M₀ := ENNReal.toReal_nonneg
    rw [abs_mul, abs_of_nonneg hM₀_nn]
    have h1 := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one : M₀ ≤ M₀ + 1)
      (abs_nonneg (alphaBeta α ξn (N + 1) - alphaBeta α ξ (N + 1)))
    have h2 := mul_lt_mul_of_pos_right hbt (by linarith : 0 < M₀ + 1)
    rw [div_mul_cancel₀ _ (by linarith)] at h2; exact h1.trans_lt h2
  refine ⟨hξn_top, ?_⟩
  rw [h_diff_eq]
  linarith [abs_add_le (brjunoPartialSum α ξn N - brjunoPartialSum α ξ N +
    alphaBeta α ξn (N + 1) * ((brjunoFun α yn).toReal - M₀))
    ((alphaBeta α ξn (N + 1) - alphaBeta α ξ (N + 1)) * M₀),
    abs_add_le (brjunoPartialSum α ξn N - brjunoPartialSum α ξ N)
      (alphaBeta α ξn (N + 1) * ((brjunoFun α yn).toReal - M₀))]

/-- **Lemma 3.8(i) (`\label{lm1}`, $\alpha$-Brjuno convergence)**: for every rational
parameter $q \in \mathbb{Q} \cap (0, 1]$ and irrational $\xi \in \mathbb{R}$,
$B_q(\xi_n) \to B_q(\xi)$ in $\mathbb{R}_{\ge 0}^\infty$ (covering both finite
$B_q(\xi) < \infty$ and $B_q(\xi) = \top$). -/
theorem tendsto_brjunoFun_cfPerturb_of_pos {q : ℚ} (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) ≤ 1)
    {ξ : ℝ} (hξ : Irrational ξ) :
    Tendsto (fun n ↦ brjunoFun (q : ℝ) (cfPerturb ξ n)) atTop (nhds (brjunoFun (q : ℝ) ξ)) := by
  by_cases htop : brjunoFun (q : ℝ) ξ = ⊤
  · rw [htop, nhds_top_basis.tendsto_right_iff]
    intro c hc
    have hlsc := brjunoFun_lowerSemicontinuous_of_pos q hq0 hq1
    have hc' : c < brjunoFun (q : ℝ) ξ := by rw [htop]; exact hc
    exact (tendsto_cfPerturb hξ) (hlsc ξ c hc')
  · have h_ne : ∀ᶠ n in atTop, brjunoFun (q : ℝ) (cfPerturb ξ n) ≠ ⊤ :=
      (eventually_brjunoFun_cfPerturb_ne_top_and_abs_lt hq0 hq1 hξ htop one_pos).mono fun _ h ↦ h.1
    have h_toReal : Tendsto (fun n ↦ (brjunoFun (q : ℝ) (cfPerturb ξ n)).toReal) atTop
        (𝓝 (brjunoFun (q : ℝ) ξ).toReal) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      exact (eventually_brjunoFun_cfPerturb_ne_top_and_abs_lt hq0 hq1 hξ htop hε).mono
        fun _ h ↦ by simpa [Real.dist_eq] using h.2
    have h_ofReal := ENNReal.continuous_ofReal.continuousAt.tendsto.comp h_toReal
    rw [ENNReal.ofReal_toReal htop] at h_ofReal
    exact h_ofReal.congr' (h_ne.mono fun _ hn ↦ ENNReal.ofReal_toReal hn)

end AlphaApproximation

/-! ### Mean Value Property and Graph Closure (Proposition 3.5, Corollary 3.6) -/

section MeanValueAndClosure

/-- **Proposition 3.5 (`\label{mean}`, Mean Value Theorem for $B_\alpha$)**: for
$\alpha \in \mathbb{Q} \cap (0, 1]$, $a < b$, and any $\gamma \in \mathbb{R}_{\ge 0}^\infty$
strictly between $B_\alpha(a)$ and $B_\alpha(b)$, there exists $\xi \in (a, b)$ such that
$B_\alpha(\xi) = \gamma$. -/
theorem brjunoFun_intermediate_value_of_pos {q : ℚ} (hα0 : 0 < (q : ℝ)) (hα1 : (q : ℝ) ≤ 1)
    {a b : ℝ} (hab : a < b) {γ : ℝ≥0∞}
    (hγ : (brjunoFun (q : ℝ) a < γ ∧ γ < brjunoFun (q : ℝ) b) ∨
          (brjunoFun (q : ℝ) b < γ ∧ γ < brjunoFun (q : ℝ) a)) :
    ∃ ξ ∈ Ioo a b, brjunoFun (q : ℝ) ξ = γ := by
  have hlsc := brjunoFun_lowerSemicontinuous_of_pos q hα0 hα1
  set S : Set ℝ := Icc a b ∩ {x : ℝ | brjunoFun (q : ℝ) x ≤ γ}
  have hS_closed : IsClosed S := isClosed_Icc.inter (hlsc.isClosed_preimage γ)
  have hS_bddAbove : BddAbove S := ⟨b, fun _ hx ↦ hx.1.2⟩
  have hS_bddBelow : BddBelow S := ⟨a, fun _ hx ↦ hx.1.1⟩
  rcases hγ with ⟨ha_lt, hγ_lt_b⟩ | ⟨hb_lt, hγ_lt_a⟩
  · have hγ_top : γ ≠ ⊤ := (hγ_lt_b.trans_le le_top).ne
    set ξ : ℝ := sSup S
    have hξ_mem : ξ ∈ S := hS_closed.csSup_mem ⟨a, ⟨le_rfl, hab.le⟩, ha_lt.le⟩ hS_bddAbove
    have hξ_lt_b : ξ < b := lt_of_le_of_ne hξ_mem.1.2 fun h ↦
      not_lt_of_ge (h ▸ hξ_mem).2 hγ_lt_b
    have hξ_eq : brjunoFun (q : ℝ) ξ = γ := by
      refine le_antisymm hξ_mem.2 (le_of_not_gt fun h_lt ↦ ?_)
      have hξ_top : brjunoFun (q : ℝ) ξ ≠ ⊤ := (h_lt.trans_le le_top).ne
      set δ : ℝ := min (b - ξ) (γ.toReal - (brjunoFun (q : ℝ) ξ).toReal)
      have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hξ_lt_b)
        (sub_pos.mpr (ENNReal.toReal_strict_mono hγ_top h_lt))
      obtain ⟨ξPlus, hξPlus_mem, _, _, hξPlus_top, _, hξPlus_val, _⟩ :=
        exists_brjunoFun_approx_of_pos hα0 hα1 hξ_top hδ_pos
      have hle1 : δ ≤ b - ξ := min_le_left _ _
      have hle2 : δ ≤ γ.toReal - (brjunoFun (q : ℝ) ξ).toReal := min_le_right _ _
      have hξPlus_S : ξPlus ∈ S :=
        ⟨⟨hξ_mem.1.1.trans hξPlus_mem.1.le, by linarith [hξPlus_mem.2]⟩,
          (ENNReal.toReal_le_toReal hξPlus_top hγ_top).mp (by linarith [(abs_lt.mp hξPlus_val).2])⟩
      exact not_lt_of_ge (le_csSup hS_bddAbove hξPlus_S) hξPlus_mem.1
    exact ⟨ξ, ⟨lt_of_le_of_ne hξ_mem.1.1 fun h ↦ by rw [h, hξ_eq] at ha_lt; exact lt_irrefl _ ha_lt,
      hξ_lt_b⟩, hξ_eq⟩
  · have hγ_top : γ ≠ ⊤ := (hγ_lt_a.trans_le le_top).ne
    set ξ : ℝ := sInf S
    have hξ_mem : ξ ∈ S := hS_closed.csInf_mem ⟨b, ⟨hab.le, le_rfl⟩, hb_lt.le⟩ hS_bddBelow
    have ha_lt_ξ : a < ξ := lt_of_le_of_ne hξ_mem.1.1 fun h ↦
      not_lt_of_ge (h ▸ hξ_mem).2 hγ_lt_a
    have hξ_eq : brjunoFun (q : ℝ) ξ = γ := by
      refine le_antisymm hξ_mem.2 (le_of_not_gt fun h_lt ↦ ?_)
      have hξ_top : brjunoFun (q : ℝ) ξ ≠ ⊤ := (h_lt.trans_le le_top).ne
      set δ : ℝ := min (ξ - a) (γ.toReal - (brjunoFun (q : ℝ) ξ).toReal)
      have hδ_pos : 0 < δ := lt_min (sub_pos.mpr ha_lt_ξ)
        (sub_pos.mpr (ENNReal.toReal_strict_mono hγ_top h_lt))
      obtain ⟨_, _, ξMinus, hξMinus_mem, _, hξMinus_top, _, hξMinus_val⟩ :=
        exists_brjunoFun_approx_of_pos hα0 hα1 hξ_top hδ_pos
      have hle1 : δ ≤ ξ - a := min_le_left _ _
      have hle2 : δ ≤ γ.toReal - (brjunoFun (q : ℝ) ξ).toReal := min_le_right _ _
      have hξMinus_S : ξMinus ∈ S :=
        ⟨⟨by linarith [hξMinus_mem.1], hξMinus_mem.2.le.trans hξ_mem.1.2⟩,
          (ENNReal.toReal_le_toReal hξMinus_top hγ_top).mp
            (by linarith [(abs_lt.mp hξMinus_val).2])⟩
      exact not_lt_of_ge (csInf_le hS_bddBelow hξMinus_S) hξMinus_mem.2
    exact ⟨ξ, ⟨ha_lt_ξ, lt_of_le_of_ne hξ_mem.1.2 fun h ↦ by
      rw [← h, hξ_eq] at hb_lt; exact lt_irrefl _ hb_lt⟩, hξ_eq⟩

/-- **Proposition 3.5 (`\label{mean}`, $[1/2, 1]$ specialization)**: intermediate value theorem for
$B_q$ when $q \in \mathbb{Q} \cap [1/2, 1]$. -/
theorem brjunoFun_intermediate_value {q : ℚ} (hα0 : 1 / 2 ≤ (q : ℝ)) (hα1 : (q : ℝ) ≤ 1)
    {a b : ℝ} (hab : a < b) {γ : ℝ≥0∞}
    (hγ : (brjunoFun (q : ℝ) a < γ ∧ γ < brjunoFun (q : ℝ) b) ∨
          (brjunoFun (q : ℝ) b < γ ∧ γ < brjunoFun (q : ℝ) a)) :
    ∃ ξ ∈ Ioo a b, brjunoFun (q : ℝ) ξ = γ :=
  brjunoFun_intermediate_value_of_pos (by linarith) hα1 hab hγ

/-- **Corollary 3.6**: For $\alpha \in \mathbb{Q} \cap (0, 1]$, the closure of the graph
$\{(x, y) \in \mathbb{R}^2 \mid y = B_\alpha(x)\}$ equals the closed epigraph
$\{(x, y) \in \mathbb{R}^2 \mid B_\alpha(x) \le y\}$. -/
theorem closure_brjunoFun_graph_eq_epigraph_of_pos {q : ℚ} (hα0 : 0 < (q : ℝ))
    (hα1 : (q : ℝ) ≤ 1) :
    closure {p : ℝ × ℝ | brjunoFun (q : ℝ) p.1 = ENNReal.ofReal p.2} =
      {p : ℝ × ℝ | brjunoFun (q : ℝ) p.1 ≤ ENNReal.ofReal p.2} := by
  set E : Set (ℝ × ℝ) := {p : ℝ × ℝ | brjunoFun (q : ℝ) p.1 ≤ ENNReal.ofReal p.2}
  have hlsc := brjunoFun_lowerSemicontinuous_of_pos q hα0 hα1
  have hE_closed : IsClosed E := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro p₀ hp₀
    have hlt : ENNReal.ofReal p₀.2 < brjunoFun (q : ℝ) p₀.1 := lt_of_not_ge hp₀
    set r₀ : ℝ := max p₀.2 0
    have hof_r₀ : ENNReal.ofReal r₀ = ENNReal.ofReal p₀.2 := by
      rcases le_total p₀.2 0 with h | h
      · simp [r₀, max_eq_right h, ENNReal.ofReal_of_nonpos h]
      · simp [r₀, max_eq_left h]
    set r : ℝ := if brjunoFun (q : ℝ) p₀.1 = ⊤ then r₀ + 1 else
      (r₀ + (brjunoFun (q : ℝ) p₀.1).toReal) / 2
    have h_r : r₀ < r ∧ ENNReal.ofReal r < brjunoFun (q : ℝ) p₀.1 := by
      dsimp only [r]; split_ifs with htop
      · exact ⟨by linarith, by rw [htop]; exact ENNReal.ofReal_lt_top⟩
      · have h1 := ENNReal.toReal_strict_mono htop (by rwa [hof_r₀] : ENNReal.ofReal r₀ < _)
        rw [ENNReal.toReal_ofReal (le_max_right p₀.2 0)] at h1
        exact ⟨by linarith, (ENNReal.ofReal_lt_iff_lt_toReal (by linarith [le_max_right p₀.2 0])
          htop).mpr (by linarith)⟩
    refine ⟨{p : ℝ × ℝ | ENNReal.ofReal r < brjunoFun (q : ℝ) p.1} ∩ {p | p.2 < r},
      fun p ⟨h1, h2⟩ hle ↦ not_lt_of_ge (hle.trans (ENNReal.ofReal_le_ofReal h2.le)) h1,
      ((hlsc.isOpen_preimage (ENNReal.ofReal r)).preimage continuous_fst).inter
        (isOpen_Iio.preimage continuous_snd),
      ⟨h_r.2, (le_max_left p₀.2 0).trans_lt h_r.1⟩⟩
  refine Subset.antisymm (closure_minimal (fun _ hp ↦ hp.le) hE_closed) fun p hp ↦ ?_
  change brjunoFun (q : ℝ) p.1 ≤ ENNReal.ofReal p.2 at hp
  rcases eq_or_lt_of_le hp with heq | hlt
  · exact subset_closure heq
  · rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (lt_add_of_pos_right p.1 hε)
    have hγ : brjunoFun (q : ℝ) p.1 < ENNReal.ofReal p.2 ∧
        ENNReal.ofReal p.2 < brjunoFun (q : ℝ) (r : ℝ) :=
      ⟨hlt, by rw [brjunoFun_rat]; exact ENNReal.ofReal_lt_top⟩
    obtain ⟨ξ', hξ', hval⟩ := brjunoFun_intermediate_value_of_pos hα0 hα1 hr1 (Or.inl hγ)
    refine ⟨(ξ', p.2), hval, ?_⟩
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt]
    refine ⟨?_, by simpa [Real.dist_eq] using hε⟩
    dsimp only; exact ⟨by linarith [hξ'.2, hr2], by linarith [hξ'.1, hε]⟩

/-- **Corollary 3.6 (`[1/2, 1]` specialization)**: closure of the graph of $B_q$ equals the
closed epigraph for $q \in \mathbb{Q} \cap [1/2, 1]$. -/
theorem closure_brjunoFun_graph_eq_epigraph {q : ℚ} (hα0 : 1 / 2 ≤ (q : ℝ))
    (hα1 : (q : ℝ) ≤ 1) :
    closure {p : ℝ × ℝ | brjunoFun (q : ℝ) p.1 = ENNReal.ofReal p.2} =
      {p : ℝ × ℝ | brjunoFun (q : ℝ) p.1 ≤ ENNReal.ofReal p.2} :=
  closure_brjunoFun_graph_eq_epigraph_of_pos (by linarith) hα1

end MeanValueAndClosure

/-! ### Level-Set Components: Corollary 3.9 Disproof & Superlevel Repair -/

section LevelSets

private lemma brjunoFun_one_goldenInv_lt_five :
    brjunoFun ((1 : ℚ) : ℝ) goldenInv < ENNReal.ofReal 5 := by
  rw [Rat.cast_one, brjunoFun_goldenInv goldenInv_lt_one le_rfl]
  have hg_pos := goldenInv_pos
  have hg_half := one_half_lt_goldenInv
  have hlog : -Real.log goldenInv < 1 := by
    have hinv_lt : goldenInv⁻¹ < 2 := (inv_lt_comm₀ hg_pos (by norm_num)).mpr (by linarith)
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hg_pos)
    rw [Real.log_inv] at h1
    linarith
  have hden : (1 : ℝ) / 4 < 1 - goldenInv := by
    rw [← goldenInv_sq]
    nlinarith
  have hdiv : -Real.log goldenInv / (1 - goldenInv) < 5 := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hdiv

/-- Non-vacuity witness for the literal sublevel hypothesis of Corollary 3.9:
at $q = 1$ and $\rho = 5$, $B_1(g) < 5$. -/
theorem cor_3_9_literal_nonvacuous :
    ∃ (q : ℚ) (ρ a : ℝ), 0 < (q : ℝ) ∧ (q : ℝ) ≤ 1 ∧ 0 < ρ ∧
      brjunoFun (q : ℝ) a < ENNReal.ofReal ρ :=
  ⟨1, 5, goldenInv, by norm_num, by norm_num, by norm_num, brjunoFun_one_goldenInv_lt_five⟩

/-- Every nonempty connected component of a sublevel set $\{x \mid B_q(x) < \rho\}$ is a
singleton $\{a\}$, since $B_q(\mathbb{Q}) = \{\top\}$. -/
theorem connectedComponentIn_sublevel_brjunoFun_eq_singleton {q : ℚ} {ρ a : ℝ}
    (ha : brjunoFun (q : ℝ) a < ENNReal.ofReal ρ) :
    connectedComponentIn {x : ℝ | brjunoFun (q : ℝ) x < ENNReal.ofReal ρ} a = {a} := by
  set A : Set ℝ := {x : ℝ | brjunoFun (q : ℝ) x < ENNReal.ofReal ρ}
  refine Subset.antisymm (fun x hx ↦ ?_) (singleton_subset_iff.mpr (mem_connectedComponentIn ha))
  rw [mem_singleton_iff]
  by_contra hne
  have hord := (isPreconnected_connectedComponentIn (x := a) (F := A)).ordConnected
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hlt
    have hrA : (r : ℝ) ∈ A :=
      connectedComponentIn_subset A a (hord.out hx (mem_connectedComponentIn ha) ⟨hr1.le, hr2.le⟩)
    change brjunoFun (q : ℝ) (r : ℝ) < ENNReal.ofReal ρ at hrA
    rw [brjunoFun_rat] at hrA
    exact lt_irrefl ⊤ (hrA.trans_le le_top)
  · obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hlt
    have hrA : (r : ℝ) ∈ A :=
      connectedComponentIn_subset A a (hord.out (mem_connectedComponentIn ha) hx ⟨hr1.le, hr2.le⟩)
    change brjunoFun (q : ℝ) (r : ℝ) < ENNReal.ofReal ρ at hrA
    rw [brjunoFun_rat] at hrA
    exact lt_irrefl ⊤ (hrA.trans_le le_top)

/-- No nonempty sublevel set $\{x \mid B_q(x) < \rho\}$ is open in $\mathbb{R}$, refuting the
openness assertion in Corollary 3.9 (`\label{level}`, `BCM.tex:720, 724`). -/
theorem not_isOpen_sublevel_brjunoFun {q : ℚ} {ρ : ℝ}
    (hne : ({x : ℝ | brjunoFun (q : ℝ) x < ENNReal.ofReal ρ}).Nonempty) :
    ¬ IsOpen {x : ℝ | brjunoFun (q : ℝ) x < ENNReal.ofReal ρ} := by
  intro hopen
  obtain ⟨a, ha⟩ := hne
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen a ha
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (lt_add_of_pos_right a hδ)
  have hrA : (r : ℝ) ∈ {x : ℝ | brjunoFun (q : ℝ) x < ENNReal.ofReal ρ} :=
    hball (by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hr1)]; linarith)
  rw [Set.mem_ofPred_eq, brjunoFun_rat] at hrA
  exact lt_irrefl ⊤ (hrA.trans_le le_top)

/-- **Corollary 3.9 (`\label{level}`, `BCM.tex:719-725`) — Literal Sublevel Disproof**: for the
literal sublevel set $A_\rho := \{x \mid B_q(x) < \rho\}$, (1) whenever $A_\rho \neq \emptyset$,
$A_\rho$ is not open, (2) $A_\rho$ contains no nonempty open interval $(\xi_0, \xi_1)$, and (3) a
nonempty connected component of $A_\rho$ is never an open interval $(\xi_0, \xi_1)$ containing its
base point. -/
theorem not_cor_3_9_literal :
    (∀ (q : ℚ) (ρ : ℝ),
      ({x : ℝ | brjunoFun (q : ℝ) x < ENNReal.ofReal ρ}).Nonempty →
      ¬ IsOpen {x : ℝ | brjunoFun (q : ℝ) x < ENNReal.ofReal ρ}) ∧
    (∀ (q : ℚ) (ρ ξ₀ ξ₁ : ℝ), ξ₀ < ξ₁ →
      ¬ (Ioo ξ₀ ξ₁ ⊆ {x : ℝ | brjunoFun (q : ℝ) x < ENNReal.ofReal ρ})) ∧
    ¬ (∀ (q : ℚ) (ρ a : ℝ), 0 < (q : ℝ) → (q : ℝ) ≤ 1 → 0 < ρ →
      brjunoFun (q : ℝ) a < ENNReal.ofReal ρ →
      ∃ ξ₀ ξ₁ : ℝ, ξ₀ < a ∧ a < ξ₁ ∧
        connectedComponentIn {x : ℝ | brjunoFun (q : ℝ) x < ENNReal.ofReal ρ} a = Ioo ξ₀ ξ₁) := by
  refine ⟨fun _ _ hne ↦ not_isOpen_sublevel_brjunoFun hne, fun q ρ ξ₀ ξ₁ hξ hsub ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hξ
    have hrA := hsub ⟨hr1, hr2⟩
    rw [Set.mem_ofPred_eq, brjunoFun_rat] at hrA
    exact lt_irrefl ⊤ (hrA.trans_le le_top)
  · obtain ⟨ξ₀, ξ₁, hξ0, hξ1, hcomp⟩ := h 1 5 goldenInv (by norm_num) (by norm_num) (by norm_num)
      brjunoFun_one_goldenInv_lt_five
    rw [connectedComponentIn_sublevel_brjunoFun_eq_singleton brjunoFun_one_goldenInv_lt_five]
      at hcomp
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hξ0
    have hr_in : (r : ℝ) ∈ ({goldenInv} : Set ℝ) := by rw [hcomp]; exact ⟨hr1, hr2.trans hξ1⟩
    rw [mem_singleton_iff] at hr_in
    have hirr : Irrational goldenInv := by
      rw [goldenInv_eq_goldenRatio_sub_one]
      simpa [sub_eq_add_neg] using Real.goldenRatio_irrational.add_intCast (-1)
    exact hirr.ne_rat r hr_in.symm

/-- Openness of the superlevel set $U_\rho := \{x \in \mathbb{R} \mid B_q(x) > \rho\}$ for
$q \in \mathbb{Q} \cap (0, 1]$, by lower semicontinuity of $B_q$ (Proposition 3.2). -/
theorem isOpen_superlevel_brjunoFun_of_pos {q : ℚ} (hα0 : 0 < (q : ℝ)) (hα1 : (q : ℝ) ≤ 1)
    (ρ : ℝ) :
    IsOpen {x : ℝ | ENNReal.ofReal ρ < brjunoFun (q : ℝ) x} :=
  (brjunoFun_lowerSemicontinuous_of_pos q hα0 hα1).isOpen_preimage (ENNReal.ofReal ρ)

/-- **Corollary 3.9 (`\label{level}`, sharp superlevel repair)**: for $q \in \mathbb{Q} \cap
(0, 1]$, $\rho > 0$, and a nonempty open interval $(\xi_0, \xi_1) \subseteq U_\rho :=
\{x \mid B_q(x) > \rho\}$ whose endpoints lie outside $U_\rho$, one has
$B_q(\xi_0) = B_q(\xi_1) = \rho$. -/
theorem brjunoFun_eq_of_Ioo_subset_superlevel {q : ℚ} (hα0 : 0 < (q : ℝ)) (hα1 : (q : ℝ) ≤ 1)
    {ρ ξ₀ ξ₁ : ℝ} (hρ : 0 < ρ) (hξ : ξ₀ < ξ₁)
    (hsub : Ioo ξ₀ ξ₁ ⊆ {x : ℝ | ENNReal.ofReal ρ < brjunoFun (q : ℝ) x})
    (h₀ : ξ₀ ∉ {x : ℝ | ENNReal.ofReal ρ < brjunoFun (q : ℝ) x})
    (h₁ : ξ₁ ∉ {x : ℝ | ENNReal.ofReal ρ < brjunoFun (q : ℝ) x}) :
    brjunoFun (q : ℝ) ξ₀ = ENNReal.ofReal ρ ∧ brjunoFun (q : ℝ) ξ₁ = ENNReal.ofReal ρ := by
  have hle₀ : brjunoFun (q : ℝ) ξ₀ ≤ ENNReal.ofReal ρ := not_lt.mp h₀
  have hle₁ : brjunoFun (q : ℝ) ξ₁ ≤ ENNReal.ofReal ρ := not_lt.mp h₁
  refine ⟨le_antisymm hle₀ (le_of_not_gt fun hlt₀ ↦ ?_),
      le_antisymm hle₁ (le_of_not_gt fun hlt₁ ↦ ?_)⟩
  · have htop₀ : brjunoFun (q : ℝ) ξ₀ ≠ ⊤ := (hlt₀.trans_le le_top).ne
    have hto_lt₀ : (brjunoFun (q : ℝ) ξ₀).toReal < ρ := by
      simpa [ENNReal.toReal_ofReal hρ.le] using
        ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hlt₀
    set δ₀ : ℝ := min (ξ₁ - ξ₀) (ρ - (brjunoFun (q : ℝ) ξ₀).toReal)
    have hδ₀_pos : 0 < δ₀ := lt_min (sub_pos.mpr hξ) (sub_pos.mpr hto_lt₀)
    obtain ⟨ξPlus, hξPlus_mem, _, _, hξPlus_top, _, hξPlus_val, _⟩ :=
      exists_brjunoFun_approx_of_pos hα0 hα1 htop₀ hδ₀_pos
    have hle1 : δ₀ ≤ ξ₁ - ξ₀ := min_le_left _ _
    have hle2 : δ₀ ≤ ρ - (brjunoFun (q : ℝ) ξ₀).toReal := min_le_right _ _
    have hξPlus_Ioo : ξPlus ∈ Ioo ξ₀ ξ₁ := ⟨hξPlus_mem.1, by linarith [hξPlus_mem.2]⟩
    have hξPlus_gt : ENNReal.ofReal ρ < brjunoFun (q : ℝ) ξPlus := hsub hξPlus_Ioo
    have hξPlus_real : (brjunoFun (q : ℝ) ξPlus).toReal < ρ := by
      linarith [(abs_lt.mp hξPlus_val).2]
    have hξPlus_lt : brjunoFun (q : ℝ) ξPlus < ENNReal.ofReal ρ := by
      rw [← ENNReal.ofReal_toReal hξPlus_top]
      exact (ENNReal.ofReal_lt_ofReal_iff hρ).mpr hξPlus_real
    exact not_lt_of_gt hξPlus_gt hξPlus_lt
  · have htop₁ : brjunoFun (q : ℝ) ξ₁ ≠ ⊤ := (hlt₁.trans_le le_top).ne
    have hto_lt₁ : (brjunoFun (q : ℝ) ξ₁).toReal < ρ := by
      simpa [ENNReal.toReal_ofReal hρ.le] using
        ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hlt₁
    set δ₁ : ℝ := min (ξ₁ - ξ₀) (ρ - (brjunoFun (q : ℝ) ξ₁).toReal)
    have hδ₁_pos : 0 < δ₁ := lt_min (sub_pos.mpr hξ) (sub_pos.mpr hto_lt₁)
    obtain ⟨_, _, ξMinus, hξMinus_mem, _, hξMinus_top, _, hξMinus_val⟩ :=
      exists_brjunoFun_approx_of_pos hα0 hα1 htop₁ hδ₁_pos
    have hle1 : δ₁ ≤ ξ₁ - ξ₀ := min_le_left _ _
    have hle2 : δ₁ ≤ ρ - (brjunoFun (q : ℝ) ξ₁).toReal := min_le_right _ _
    have hξMinus_Ioo : ξMinus ∈ Ioo ξ₀ ξ₁ := ⟨by linarith [hξMinus_mem.1], hξMinus_mem.2⟩
    have hξMinus_gt : ENNReal.ofReal ρ < brjunoFun (q : ℝ) ξMinus := hsub hξMinus_Ioo
    have hξMinus_real : (brjunoFun (q : ℝ) ξMinus).toReal < ρ := by
      linarith [(abs_lt.mp hξMinus_val).2]
    have hξMinus_lt : brjunoFun (q : ℝ) ξMinus < ENNReal.ofReal ρ := by
      rw [← ENNReal.ofReal_toReal hξMinus_top]
      exact (ENNReal.ofReal_lt_ofReal_iff hρ).mpr hξMinus_real
    exact not_lt_of_gt hξMinus_gt hξMinus_lt

/-- **Corollary 3.9 (`\label{level}`, connected-component form on superlevel set)**: for
$q \in \mathbb{Q} \cap (0, 1]$, $\rho > 0$, and $a \in U_\rho := \{x \mid B_q(x) > \rho\}$, if
$U_\rho \neq \mathbb{R}$ (there exists $b \in \mathbb{R}$ with $B_q(b) \le \rho$), then the
connected component of $U_\rho$ containing $a$ is a bounded open interval $(\xi_0, \xi_1)$ with
$\xi_0 < a < \xi_1$ and $B_q(\xi_0) = B_q(\xi_1) = \rho$. -/
theorem exists_Ioo_connectedComponentIn_brjunoFun_gt {q : ℚ} (hα0 : 0 < (q : ℝ))
    (hα1 : (q : ℝ) ≤ 1) {ρ a : ℝ} (hρ : 0 < ρ)
    (ha : ENNReal.ofReal ρ < brjunoFun (q : ℝ) a)
    (hb : ∃ b : ℝ, brjunoFun (q : ℝ) b ≤ ENNReal.ofReal ρ) :
    ∃ ξ₀ ξ₁ : ℝ, ξ₀ < a ∧ a < ξ₁ ∧
      connectedComponentIn {x : ℝ | ENNReal.ofReal ρ < brjunoFun (q : ℝ) x} a = Ioo ξ₀ ξ₁ ∧
      brjunoFun (q : ℝ) ξ₀ = ENNReal.ofReal ρ ∧ brjunoFun (q : ℝ) ξ₁ = ENNReal.ofReal ρ := by
  set U : Set ℝ := {x : ℝ | ENNReal.ofReal ρ < brjunoFun (q : ℝ) x}
  set V : Set ℝ := connectedComponentIn U a
  have hU_open : IsOpen U := isOpen_superlevel_brjunoFun_of_pos hα0 hα1 ρ
  have hV_open : IsOpen V := hU_open.connectedComponentIn
  have haV : a ∈ V := mem_connectedComponentIn ha
  have hV_conn : IsConnected V := ⟨⟨a, haV⟩, isPreconnected_connectedComponentIn⟩
  obtain ⟨b, hb_le⟩ := hb
  set k₀ : ℤ := ⌊a - b⌋ - 1
  set k₁ : ℤ := ⌈a - b⌉ + 1
  set x₀ : ℝ := b + (k₀ : ℤ)
  set x₁ : ℝ := b + (k₁ : ℤ)
  have hx₀_lt : x₀ < a := by
    have hfl : (⌊a - b⌋ : ℝ) ≤ a - b := Int.floor_le _
    dsimp only [x₀, k₀]; push_cast; linarith
  have hx₁_gt : a < x₁ := by
    have hcl : a - b ≤ (⌈a - b⌉ : ℝ) := Int.le_ceil _
    dsimp only [x₁, k₁]; push_cast; linarith
  have hx₀_not_U : x₀ ∉ U := by
    change ¬ (ENNReal.ofReal ρ < brjunoFun (q : ℝ) (b + (k₀ : ℤ)))
    rw [brjunoFun_add_intCast]; exact not_lt_of_ge hb_le
  have hx₁_not_U : x₁ ∉ U := by
    change ¬ (ENNReal.ofReal ρ < brjunoFun (q : ℝ) (b + (k₁ : ℤ)))
    rw [brjunoFun_add_intCast]; exact not_lt_of_ge hb_le
  have hV_sub_Ioo : V ⊆ Ioo x₀ x₁ := fun x hx ↦ by
    have hord := hV_conn.isPreconnected.ordConnected
    refine ⟨lt_of_not_ge fun hle ↦ hx₀_not_U (connectedComponentIn_subset U a
      (hord.out hx haV ⟨hle, hx₀_lt.le⟩)),
      lt_of_not_ge fun hle ↦ hx₁_not_U (connectedComponentIn_subset U a
      (hord.out haV hx ⟨hx₁_gt.le, hle⟩))⟩
  have hV_bddBelow : BddBelow V := ⟨x₀, fun _ hx ↦ (hV_sub_Ioo hx).1.le⟩
  have hV_bddAbove : BddAbove V := ⟨x₁, fun _ hx ↦ (hV_sub_Ioo hx).2.le⟩
  set ξ₀ : ℝ := sInf V
  set ξ₁ : ℝ := sSup V
  have hV_eq : V = Ioo ξ₀ ξ₁ := by
    refine Subset.antisymm (fun x hx ↦ ?_)
      (hV_conn.Ioo_csInf_csSup_subset hV_bddBelow hV_bddAbove)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hV_open x hx
    have hm : x - δ / 2 ∈ V :=
      hball (by rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]; linarith)
    have hp : x + δ / 2 ∈ V :=
      hball (by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; linarith)
    exact ⟨lt_of_le_of_lt (csInf_le hV_bddBelow hm) (by linarith),
      lt_of_lt_of_le (by linarith) (le_csSup hV_bddAbove hp)⟩
  have ha_Ioo : a ∈ Ioo ξ₀ ξ₁ := hV_eq ▸ haV
  have hξ : ξ₀ < ξ₁ := ha_Ioo.1.trans ha_Ioo.2
  have hξ₀_not_U : ξ₀ ∉ U := by
    intro hξ₀_U
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open ξ₀ hξ₀_U
    have hIoo_sub_U : Ioo (ξ₀ - ε) (ξ₀ + ε) ⊆ U := fun z hz ↦
      hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hz.1],
        by linarith [hz.2]⟩)
    set m : ℝ := min (ξ₀ + ε / 2) ((ξ₀ + ξ₁) / 2)
    have hm_gt : ξ₀ < m := lt_min (by linarith) (by linarith)
    have hm1 : m ∈ Ioo (ξ₀ - ε) (ξ₀ + ε) :=
      ⟨by linarith, (min_le_left _ _).trans_lt (by linarith)⟩
    have hm2 : m ∈ V := by
      rw [hV_eq]; exact ⟨hm_gt, (min_le_right _ _).trans_lt (by linarith)⟩
    have hpre : IsPreconnected (Ioo (ξ₀ - ε) (ξ₀ + ε) ∪ V) :=
      isPreconnected_Ioo.union m hm1 hm2 isPreconnected_connectedComponentIn
    have hsub_V : Ioo (ξ₀ - ε) (ξ₀ + ε) ∪ V ⊆ V :=
      hpre.subset_connectedComponentIn (Or.inr haV) (union_subset hIoo_sub_U
        (connectedComponentIn_subset U a))
    have hξ₀_V : ξ₀ ∈ V := hsub_V (Or.inl ⟨by linarith, by linarith⟩)
    rw [hV_eq] at hξ₀_V
    exact lt_irrefl ξ₀ hξ₀_V.1
  have hξ₁_not_U : ξ₁ ∉ U := by
    intro hξ₁_U
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open ξ₁ hξ₁_U
    have hIoo_sub_U : Ioo (ξ₁ - ε) (ξ₁ + ε) ⊆ U := fun z hz ↦
      hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hz.1],
        by linarith [hz.2]⟩)
    set m : ℝ := max (ξ₁ - ε / 2) ((ξ₀ + ξ₁) / 2)
    have hm1 : m ∈ Ioo (ξ₁ - ε) (ξ₁ + ε) :=
      ⟨(by linarith : ξ₁ - ε < ξ₁ - ε / 2).trans_le (le_max_left _ _),
        max_lt (by linarith) (by linarith)⟩
    have hm2 : m ∈ V := by
      rw [hV_eq]; exact ⟨(by linarith : ξ₀ < (ξ₀ + ξ₁) / 2).trans_le (le_max_right _ _),
        max_lt (by linarith) (by linarith)⟩
    have hpre : IsPreconnected (Ioo (ξ₁ - ε) (ξ₁ + ε) ∪ V) :=
      isPreconnected_Ioo.union m hm1 hm2 isPreconnected_connectedComponentIn
    have hsub_V : Ioo (ξ₁ - ε) (ξ₁ + ε) ∪ V ⊆ V :=
      hpre.subset_connectedComponentIn (Or.inr haV) (union_subset hIoo_sub_U
        (connectedComponentIn_subset U a))
    have hξ₁_V : ξ₁ ∈ V := hsub_V (Or.inl ⟨by linarith, by linarith⟩)
    rw [hV_eq] at hξ₁_V
    exact lt_irrefl ξ₁ hξ₁_V.2
  have hIoo_sub : Ioo ξ₀ ξ₁ ⊆ U := hV_eq ▸ connectedComponentIn_subset U a
  exact ⟨ξ₀, ξ₁, ha_Ioo.1, ha_Ioo.2, hV_eq,
    brjunoFun_eq_of_Ioo_subset_superlevel hα0 hα1 hρ hξ hIoo_sub hξ₀_not_U hξ₁_not_U⟩

/-- Non-vacuity witness for the sharp superlevel repair of Corollary 3.9:
at $q = 1$, $\rho = 5$, $a = 1/2$, and $b = g$, $B_1(1/2) = \top > 5$ and $B_1(g) < 5$. -/
theorem cor_3_9_superlevel_nonvacuous :
    ∃ (q : ℚ) (ρ a b : ℝ), 0 < (q : ℝ) ∧ (q : ℝ) ≤ 1 ∧ 0 < ρ ∧
      ENNReal.ofReal ρ < brjunoFun (q : ℝ) a ∧ brjunoFun (q : ℝ) b ≤ ENNReal.ofReal ρ :=
  ⟨1, 5, 1 / 2, goldenInv, by norm_num, by norm_num, by norm_num,
    by rw [show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num, brjunoFun_rat]
       exact ENNReal.ofReal_lt_top,
    brjunoFun_one_goldenInv_lt_five.le⟩

end LevelSets

end Papers.arxiv_2401_17679
