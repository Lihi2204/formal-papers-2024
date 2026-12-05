module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind Rameshwar, Anshoo Tandon, Abhay
   Sharma, "Optimal Tree-Based Mechanisms for Differentially Private Approximate CDFs",
   arXiv:2409.18573, https://arxiv.org/abs/2409.18573, DOI:
   https://doi.org/10.1109/tit.2026.3704677. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2409_18573.OptimalBranching
public import Papers.arxiv_2409_18573.TreeError

import Mathlib.Analysis.MeanInequalities
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integer Branching Factors and Optimal Tree Heights for Approximate CDF Mechanisms

This module formalizes Section V (`integer.tex`) and Appendix C
(`intnoncommon.tex`) of Rameshwar, Tandon, and Sharma
(`arXiv:2409.18573`) under standard Lean axioms:

1. **Exhaustive search bound (`integer.tex:8-9`)**: any ordered factorization of $K$ into
   $\overline{m}$ integers $n_i \ge 2$ satisfies $\overline{m} \le \Omega(K)$
   (`height_le_cardFactors_of_prod_eq`), and the number of such factorizations is at most
   $\Omega(K)^{\Omega(K)}$ (`card_factorizations_le_cardFactors_self_pow`).
2. **Balanced exponents for prime powers**: discrete convexity of
   $k \mapsto p^k$ (`pow_succ_add_pow_pred_lt`), optimality of `balancedExponents` for
   `primePowerBranchObj` (`primePowerBranchObj_balancedExponents_le`), uniqueness among monotone
   tuples (`primePowerBranchObj_eq_balancedExponents_iff`), and optimality for `sqL2Error` of
   `treeCDFMechanism` (`sqL2Error_treeCDFMechanism_primePower_le`).
3. **Optimal tree heights**: equal-budget factor $g_{\overline{m}}$ (`heightAuxObj`), AM-GM bound
   (`heightAuxObj_ge_uniform`), integer minimum $h(\overline{m})$ (`minIntHeightObj`, plus
   `nontrivialMinIntHeightObj`), optimal heights (`IsOptimalTreeHeight`, `optimalTreeHeight`),
   bounds around $\beta^\star \in (16, 17)$, exact values for $p^t$ ($p \ge 17$) and
   $2 \le \overline{K} \le 16$, root enclosures, and worked examples $2^{20}$ and $3^{6t}$.
4. **Non-common optimal integer branching (`\label{lem:intnoncommon}`, Appendix C)**: for prime
   $t \ge 11$ and $\overline{K} = 2^t$, explicit unequal integer branching vectors achieve less
   than $\frac{1}{3}$ of the squared $\ell_2$-error of every common integer branching
   $\beta \ge 2$ (`exists_nonCommon_lt_one_third_common`).

## Main declarations

- `Papers.arxiv_2409_18573.intFactorizations`,
  `Papers.arxiv_2409_18573.nontrivialFactorizations`,
  `Papers.arxiv_2409_18573.height_le_cardFactors_of_prod_eq`,
  `Papers.arxiv_2409_18573.card_factorizations_le_cardFactors_self_pow`.
- `Papers.arxiv_2409_18573.primePowerBranchObj`, `Papers.arxiv_2409_18573.balancedExponents`,
  `Papers.arxiv_2409_18573.primePowerBranchObj_balancedExponents_le`,
  `Papers.arxiv_2409_18573.primePowerBranchObj_eq_balancedExponents_iff`,
  `Papers.arxiv_2409_18573.sqL2Error_treeCDFMechanism_primePower_le`.
- `Papers.arxiv_2409_18573.heightAuxObj`, `Papers.arxiv_2409_18573.heightAuxObj_ge_uniform`,
  `Papers.arxiv_2409_18573.minIntHeightObj`, `Papers.arxiv_2409_18573.IsOptimalTreeHeight`,
  `Papers.arxiv_2409_18573.optimalTreeHeight`.
- `Papers.arxiv_2409_18573.le_of_isOptimalTreeHeight_of_ge_seventeen`,
  `Papers.arxiv_2409_18573.le_of_isOptimalTreeHeight_of_le_sixteen`,
  `Papers.arxiv_2409_18573.eq_of_isOptimalTreeHeight_prime_pow`,
  `Papers.arxiv_2409_18573.eq_one_of_isOptimalTreeHeight_le_sixteen`,
  `Papers.arxiv_2409_18573.bounds_of_isOptimalTreeHeight`.
- `Papers.arxiv_2409_18573.exists_nonCommon_heightAuxObj_lt_one_third_common`,
  `Papers.arxiv_2409_18573.exists_nonCommon_lt_one_third_common`.

## Source correspondence

- `integer.tex:8-9`: `height_le_cardFactors_of_prod_eq`,
  `card_factorizations_le_cardFactors_self_pow`.
- `\eqref{eq:optint1}`, `\label{thm:intbranch}` (`integer.tex:25-53`): `primePowerBranchObj`,
  `balancedExponents`, `primePowerBranchObj_balancedExponents_le`,
  `primePowerBranchObj_eq_balancedExponents_iff`, `sqL2Error_treeCDFMechanism_primePower_le`.
- `\label{lem:helperint}` (`integer.tex:58-74`): `heightAuxObj`, `heightAuxObj_ge_uniform`.
- `\eqref{eq:moptdef}`, `\label{thm:helperint1}` (`integer.tex:75-102`): `minIntHeightObj`,
  `IsOptimalTreeHeight`, `optimalTreeHeight`, `le_of_isOptimalTreeHeight_of_ge_seventeen`,
  `le_of_isOptimalTreeHeight_of_le_sixteen`.
- `\label{cor:int1}`, `\label{cor:int2}` (`integer.tex:104-117`):
  `eq_of_isOptimalTreeHeight_prime_pow`, `eq_one_of_isOptimalTreeHeight_le_sixteen`,
  `bounds_of_isOptimalTreeHeight`, `isOptimalTreeHeight_two_pow_twenty`,
  `isOptimalTreeHeight_three_pow_six_mul`.
- `\label{lem:intnoncommon}`, `\label{app:intnoncommon}` (`integer.tex:120-127`,
  `intnoncommon.tex`): `common_branching_two_pow_prime`, `cube_lt_two_pow_sub_one`,
  `exists_nonCommon_lt_one_third_common`.

## Formalization Notes

- `\label{thm:intbranch}` (`integer.tex:39`): writes $m - \rho < i \le \overline{m}$ rather than
  $\overline{m} - \rho < i \le \overline{m}$; `balancedExponents` uses $\overline{m} - \rho$.
- `\label{thm:helperint1}` (`integer.tex:90`), `\label{cor:int1}` (`integer.tex:106`), and
  `\label{cor:int2}` (`integer.tex:111`): upper bounds for $b \le 16$ / $\overline{K} \le 16$
  require $b \ge 2$ ($\overline{K} \ge 2$), since at $\overline{K} = 1$, $h(\overline{m}) = 0$
  for all $\overline{m} \ge 1$.
- `intnoncommon.tex:28`: writes $(s + 1)^2 (15s + 7) < 16 s^3 + 48 s^2$ for $t = 4s + 3$, which
  does not hold at $s = 2$ ($333 > 320$), whereas $3 (s + 1)^2 (15s + 7) < (4s + 3)^3$ holds for
  every $s \ge 0$.
-/

@[expose] public section

namespace Papers.arxiv_2409_18573

open scoped BigOperators

/-! ### Ordered Integer Factorizations and Exhaustive Search Bound -/

section ExhaustiveSearch

/-- Ordered positive-integer factorizations $\mathbf{n} \in \{1, \dots, K\}^{\overline{m}}$ with
$\prod_i n_i = K$. -/
def intFactorizations (K mBar : ℕ) : Finset (Fin mBar → ℕ) :=
  (Fintype.piFinset fun _ : Fin mBar ↦ Finset.Icc 1 K).filter fun n ↦ ∏ i, n i = K

lemma intFactorizations_def (K mBar : ℕ) :
    intFactorizations K mBar =
      (Fintype.piFinset fun _ : Fin mBar ↦ Finset.Icc 1 K).filter fun n ↦ ∏ i, n i = K := rfl

@[simp] lemma mem_intFactorizations {K mBar : ℕ} {n : Fin mBar → ℕ} :
    n ∈ intFactorizations K mBar ↔ (∀ i : Fin mBar, 1 ≤ n i) ∧ ∏ i : Fin mBar, n i = K := by
  rw [intFactorizations_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun ⟨hmem, hprod⟩ ↦ ⟨fun i ↦ (Finset.mem_Icc.mp (hmem i)).1, hprod⟩, ?_⟩
  rintro ⟨hge, hprod⟩
  have hpos : 0 < K := hprod ▸ Finset.prod_pos fun j _ ↦ hge j
  exact ⟨fun i ↦ Finset.mem_Icc.mpr ⟨hge i,
    Nat.le_of_dvd hpos (hprod ▸ Finset.dvd_prod_of_mem n (Finset.mem_univ i))⟩, hprod⟩

/-- Ordered nontrivial integer factorizations ($n_i \ge 2$ for all $i$) of $K$ of height
`mBar`. -/
def nontrivialFactorizations (K mBar : ℕ) : Finset (Fin mBar → ℕ) :=
  (intFactorizations K mBar).filter fun n ↦ ∀ i : Fin mBar, 2 ≤ n i

lemma nontrivialFactorizations_def (K mBar : ℕ) :
    nontrivialFactorizations K mBar =
      (intFactorizations K mBar).filter fun n ↦ ∀ i : Fin mBar, 2 ≤ n i := rfl

@[simp] lemma mem_nontrivialFactorizations {K mBar : ℕ} {n : Fin mBar → ℕ} :
    n ∈ nontrivialFactorizations K mBar ↔
      (∀ i : Fin mBar, 2 ≤ n i) ∧ ∏ i : Fin mBar, n i = K := by
  rw [nontrivialFactorizations_def, Finset.mem_filter, mem_intFactorizations]
  exact ⟨fun ⟨⟨_, hp⟩, h2⟩ ↦ ⟨h2, hp⟩,
    fun ⟨h2, hp⟩ ↦ ⟨⟨fun i ↦ le_trans (by decide) (h2 i), hp⟩, h2⟩⟩

private lemma cardFactors_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    ArithmeticFunction.cardFactors (∏ i ∈ s, f i) =
      ∑ i ∈ s, ArithmeticFunction.cardFactors (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, f i ≠ 0 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha,
      ArithmeticFunction.cardFactors_mul ha0 (Finset.prod_ne_zero_iff.mpr hs0),
      Finset.sum_insert ha, ih hs0]

private lemma one_le_cardFactors_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    1 ≤ ArithmeticFunction.cardFactors k := by
  rw [ArithmeticFunction.cardFactors_apply]
  by_contra h
  have hnil := List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos h)
  rw [Nat.primeFactorsList_eq_nil] at hnil
  omega

/-- Any ordered factorization of $K$ into `mBar` integers $n_i \ge 2$ satisfies
$\overline{m} \le \Omega(K)$. -/
theorem height_le_cardFactors_of_prod_eq {K mBar : ℕ} {n : Fin mBar → ℕ}
    (hn : ∀ i : Fin mBar, 2 ≤ n i) (hProd : ∏ i : Fin mBar, n i = K) :
    mBar ≤ ArithmeticFunction.cardFactors K := by
  rw [← hProd, cardFactors_finset_prod Finset.univ n (fun i _ ↦ by have := hn i; omega)]
  simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ one_le_cardFactors_of_two_le (hn i)

private lemma card_intFactorizations_le_pow :
    ∀ (ω K mBar : ℕ), 1 ≤ K → ArithmeticFunction.cardFactors K = ω →
      (intFactorizations K mBar).card ≤ mBar ^ ω
  | 0, K, mBar, hK, hω => by
    rw [ArithmeticFunction.cardFactors_apply, List.length_eq_zero_iff,
      Nat.primeFactorsList_eq_nil] at hω
    obtain rfl : K = 1 := by omega
    rw [pow_zero]
    refine Finset.card_le_one.mpr fun n₁ hn₁ n₂ hn₂ ↦ funext fun i ↦ ?_
    rw [mem_intFactorizations, Finset.prod_eq_one_iff] at hn₁ hn₂
    exact (hn₁.2 i (Finset.mem_univ i)).trans (hn₂.2 i (Finset.mem_univ i)).symm
  | ω + 1, K, mBar, hK, hω => by
    classical
    have hK2 : 2 ≤ K := by
      by_contra hlt; obtain rfl : K = 1 := by omega
      rw [ArithmeticFunction.cardFactors_one] at hω; omega
    set p := K.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hp_dvd : p ∣ K := Nat.minFac_dvd K
    set K' := K / p
    have hpK' : p * K' = K := Nat.mul_div_cancel' hp_dvd
    have hK'1 : 1 ≤ K' := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hpK'; omega
    have hω' : ArithmeticFunction.cardFactors K' = ω := by
      have hm := ArithmeticFunction.cardFactors_mul hp.ne_zero (by omega : K' ≠ 0)
      rw [hpK', ArithmeticFunction.cardFactors_apply_prime hp] at hm; omega
    have hex_idx : ∀ x : {n // n ∈ intFactorizations K mBar}, ∃ i : Fin mBar, p ∣ x.1 i := by
      intro x
      have hd : p ∣ ∏ i : Fin mBar, x.1 i := (mem_intFactorizations.mp x.2).2.symm ▸ hp_dvd
      obtain ⟨i, _, hi⟩ := hp.prime.exists_mem_finset_dvd hd
      exact ⟨i, hi⟩
    let step (x : {n // n ∈ intFactorizations K mBar}) :
        Fin mBar × {n' // n' ∈ intFactorizations K' mBar} :=
      let i := Classical.choose (hex_idx x)
      (i, ⟨Function.update x.1 i (x.1 i / p), mem_intFactorizations.mpr ⟨fun j ↦ by
        have hmem := mem_intFactorizations.mp x.2
        by_cases hji : j = i
        · rw [hji, Function.update_self]
          obtain ⟨q, hq⟩ := Classical.choose_spec (hex_idx x)
          have hq' : x.1 i = p * q := hq
          have hq1 : 1 ≤ q := Nat.pos_of_ne_zero fun h0 ↦ by
            have := hmem.1 i; rw [h0, mul_zero] at hq'; omega
          rw [hq', Nat.mul_div_right _ hp.pos]; exact hq1
        · rw [Function.update_of_ne hji]; exact hmem.1 j, by
        have hmem := mem_intFactorizations.mp x.2
        have hi_dvd : p ∣ x.1 i := Classical.choose_spec (hex_idx x)
        refine Nat.eq_of_mul_eq_mul_left hp.pos ?_
        have herase :
            ∏ j ∈ Finset.univ.erase i, Function.update x.1 i (x.1 i / p) j =
              ∏ j ∈ Finset.univ.erase i, x.1 j :=
          Finset.prod_congr rfl fun j hj ↦
            Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self,
          ← mul_assoc, Nat.mul_div_cancel' hi_dvd, herase,
          Finset.mul_prod_erase Finset.univ x.1 (Finset.mem_univ i), hmem.2, hpK']⟩⟩)
    have hinj : Function.Injective step := by
      intro x₁ x₂ hEq
      have hi_eq : Classical.choose (hex_idx x₁) = Classical.choose (hex_idx x₂) :=
        congrArg Prod.fst hEq
      have hupd_eq :
          Function.update x₁.1 (Classical.choose (hex_idx x₁))
              (x₁.1 (Classical.choose (hex_idx x₁)) / p) =
            Function.update x₂.1 (Classical.choose (hex_idx x₂))
              (x₂.1 (Classical.choose (hex_idx x₂)) / p) :=
        congrArg (Subtype.val ∘ Prod.snd) hEq
      ext j
      by_cases hj : j = Classical.choose (hex_idx x₁)
      · subst hj
        have hval := congr_fun hupd_eq (Classical.choose (hex_idx x₁))
        have hd₁ := Classical.choose_spec (hex_idx x₁)
        have hd₂ := Classical.choose_spec (hex_idx x₂)
        rw [← hi_eq] at hd₂ hval
        simp only [Function.update_self] at hval
        rw [← Nat.mul_div_cancel' hd₁, hval, Nat.mul_div_cancel' hd₂]
      · have hval := congr_fun hupd_eq j
        rw [Function.update_of_ne hj, Function.update_of_ne (hi_eq ▸ hj)] at hval
        exact hval
    have hcard := Fintype.card_le_of_injective step hinj
    simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] at hcard
    exact le_trans hcard (by
      rw [pow_succ']
      exact Nat.mul_le_mul_left mBar (card_intFactorizations_le_pow ω K' mBar hK'1 hω'))

/-- The number of nontrivial ordered factorizations of $K$ of height `mBar` is at most
$\Omega(K)^{\Omega(K)}$. -/
theorem card_nontrivialFactorizations_le_cardFactors_self_pow (K mBar : ℕ) :
    (nontrivialFactorizations K mBar).card ≤
      ArithmeticFunction.cardFactors K ^ ArithmeticFunction.cardFactors K := by
  by_cases hne : (nontrivialFactorizations K mBar).Nonempty
  · obtain ⟨n₀, hn₀⟩ := hne
    obtain ⟨hn₀_ge, hn₀_prod⟩ := mem_nontrivialFactorizations.mp hn₀
    have hm_le := height_le_cardFactors_of_prod_eq hn₀_ge hn₀_prod
    have hK1 : 1 ≤ K :=
      hn₀_prod ▸ Finset.one_le_prod fun i _ ↦ le_trans (by decide) (hn₀_ge i)
    exact le_trans (Finset.card_filter_le _ _)
      (le_trans (card_intFactorizations_le_pow _ K mBar hK1 rfl) (Nat.pow_le_pow_left hm_le _))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

/-- Exhaustive search complexity bound (`integer.tex:8-9`): the cardinality of
$\{n : \mathrm{Fin}\,\overline{m} \to \mathbb{N} \mid (\forall i,\, 2 \le n_i) \land
\prod_i n_i = K\}$ is at most $\Omega(K)^{\Omega(K)}$. -/
theorem card_factorizations_le_cardFactors_self_pow (K mBar : ℕ) :
    Nat.card {n : Fin mBar → ℕ // (∀ i : Fin mBar, 2 ≤ n i) ∧ ∏ i : Fin mBar, n i = K} ≤
      ArithmeticFunction.cardFactors K ^ ArithmeticFunction.cardFactors K := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ mem_nontrivialFactorizations.symm),
    Nat.card_eq_fintype_card, Fintype.card_coe]
  exact card_nontrivialFactorizations_le_cardFactors_self_pow K mBar

end ExhaustiveSearch

/-! ### Balanced Exponents for Prime-Power Bin Counts -/

section PrimePowerBranching

/-- Integer exponent objective $\overline{E}(\mathbf{t}) = \sum_{i=0}^{\overline{m}-1} p^{t_i}$
for prime-power bin counts $\overline{K} = p^t$ (`\eqref{eq:optint1}`). -/
def primePowerBranchObj (p : ℕ) {mBar : ℕ} (tVec : Fin mBar → ℕ) : ℕ :=
  ∑ i : Fin mBar, p ^ tVec i

lemma primePowerBranchObj_def (p : ℕ) {mBar : ℕ} (tVec : Fin mBar → ℕ) :
    primePowerBranchObj p tVec = ∑ i : Fin mBar, p ^ tVec i := rfl

@[simp] lemma primePowerBranchObj_apply (p : ℕ) {mBar : ℕ} (tVec : Fin mBar → ℕ) :
    primePowerBranchObj p tVec = ∑ i : Fin mBar, p ^ tVec i := rfl

/-- Canonical non-decreasing balanced exponent tuple $\mathbf{t}^\star$ summing to $t$. -/
def balancedExponents (mBar t : ℕ) (i : Fin mBar) : ℕ :=
  if i.1 < mBar - t % mBar then t / mBar else t / mBar + 1

lemma balancedExponents_def (mBar t : ℕ) :
    balancedExponents mBar t =
      fun i : Fin mBar ↦ if i.1 < mBar - t % mBar then t / mBar else t / mBar + 1 := rfl

@[simp] lemma balancedExponents_apply (mBar t : ℕ) (i : Fin mBar) :
    balancedExponents mBar t i =
      if i.1 < mBar - t % mBar then t / mBar else t / mBar + 1 := rfl

/-- When `mBar` divides `t`, `balancedExponents mBar t` equals the constant tuple `t / mBar`. -/
theorem balancedExponents_of_dvd {mBar t : ℕ} (hdvd : mBar ∣ t) :
    balancedExponents mBar t = fun _ ↦ t / mBar := by
  funext i
  rw [balancedExponents_apply, Nat.mod_eq_zero_of_dvd hdvd, Nat.sub_zero]
  simp [i.2]

/-- `balancedExponents mBar t` is non-decreasing. -/
theorem monotone_balancedExponents (mBar t : ℕ) : Monotone (balancedExponents mBar t) := by
  intro i j hij
  have hij' : i.1 ≤ j.1 := Fin.le_def.mp hij
  simp only [balancedExponents_apply]
  split_ifs <;> omega

/-- For `0 < mBar`, the entries of `balancedExponents mBar t` sum to `t`. -/
theorem sum_balancedExponents {mBar : ℕ} (hm : 0 < mBar) (t : ℕ) :
    ∑ i : Fin mBar, balancedExponents mBar t i = t := by
  have hsplit : (mBar - t % mBar) + t % mBar = mBar := Nat.sub_add_cancel (Nat.mod_lt t hm).le
  simp_rw [balancedExponents_apply]
  rw [Fin.sum_univ_eq_sum_range
    (fun k ↦ if k < mBar - t % mBar then t / mBar else t / mBar + 1),
    show Finset.range mBar = Finset.range ((mBar - t % mBar) + t % mBar) from
      congrArg Finset.range hsplit.symm,
    Finset.sum_range_add]
  have hleft :
      (∑ x ∈ Finset.range (mBar - t % mBar),
        if x < mBar - t % mBar then t / mBar else t / mBar + 1) =
        (mBar - t % mBar) * (t / mBar) := by
    trans ∑ _x ∈ Finset.range (mBar - t % mBar), t / mBar
    · exact Finset.sum_congr rfl fun x hx ↦ by simp [Finset.mem_range.mp hx]
    · simp
  have hright :
      (∑ x ∈ Finset.range (t % mBar),
        if mBar - t % mBar + x < mBar - t % mBar then t / mBar else t / mBar + 1) =
        (t % mBar) * (t / mBar + 1) := by
    trans ∑ _x ∈ Finset.range (t % mBar), (t / mBar + 1)
    · exact Finset.sum_congr rfl fun x _ ↦ by simp
    · simp
  rw [hleft, hright]
  calc
    (mBar - t % mBar) * (t / mBar) + (t % mBar) * (t / mBar + 1)
        = ((mBar - t % mBar) + t % mBar) * (t / mBar) + t % mBar := by ring
    _ = mBar * (t / mBar) + t % mBar := by rw [hsplit]
    _ = t := Nat.div_add_mod t mBar

/-- Product identity $\prod_i p^{t_i^\star} = p^t$ for `balancedExponents` when `0 < mBar`. -/
theorem prod_pow_balancedExponents (p : ℕ) {mBar : ℕ} (hm : 0 < mBar) (t : ℕ) :
    ∏ i : Fin mBar, p ^ balancedExponents mBar t i = p ^ t := by
  rw [Finset.prod_pow_eq_pow_sum, sum_balancedExponents hm t]

/-- When `0 < mBar` and `mBar ≤ t` (as forced whenever $t_i \ge 1$ and $\sum_i t_i = t$), every
entry of `balancedExponents mBar t` is at least $1$. -/
theorem one_le_balancedExponents {mBar t : ℕ} (hm : 0 < mBar) (ht : mBar ≤ t) (i : Fin mBar) :
    1 ≤ balancedExponents mBar t i := by
  have hdiv : 1 ≤ t / mBar := Nat.div_pos ht hm
  rw [balancedExponents_apply]
  split_ifs <;> omega

/-- Discrete strict convexity of $k \mapsto p^k$ (`integer.tex:50`): for $p \ge 2$ and
$a + 2 \le b$, $p^{a+1} + p^{b-1} < p^a + p^b$. -/
theorem pow_succ_add_pow_pred_lt {p a b : ℕ} (hp : 2 ≤ p) (hab : a + 2 ≤ b) :
    p ^ (a + 1) + p ^ (b - 1) < p ^ a + p ^ b := by
  have hlt_pow : p ^ a < p ^ (b - 1) :=
    Nat.pow_lt_pow_right (by omega : 1 < p) (by omega : a < b - 1)
  have hmul_lt : p ^ a * (p - 1) < p ^ (b - 1) * (p - 1) :=
    Nat.mul_lt_mul_of_pos_right hlt_pow (by omega : 0 < p - 1)
  have hb_eq : p ^ b = p ^ (b - 1) + p ^ (b - 1) * (p - 1) := by
    conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ]
    zify [show 1 ≤ p by omega]; ring
  have ha_eq : p ^ (a + 1) = p ^ a + p ^ a * (p - 1) := by
    rw [pow_succ]; zify [show 1 ≤ p by omega]; ring
  omega

private lemma pow_int_subgradient_lt {p : ℤ} (hp : 2 ≤ p) {τ x : ℕ}
    (hx : x ≠ τ ∧ x ≠ τ + 1) :
    p ^ τ + (p ^ (τ + 1) - p ^ τ) * ((x : ℤ) - (τ : ℤ)) < p ^ x := by
  by_cases hlt : x < τ
  · have hdown : ∀ (d y : ℕ), y + (d + 1) = τ →
        p ^ τ + (p ^ (τ + 1) - p ^ τ) * ((y : ℤ) - (τ : ℤ)) < p ^ y := by
      intro d
      induction d with
      | zero =>
        intro y hy; subst hy
        have hpos : (0 : ℤ) < p ^ y * (p - 1) ^ 2 :=
          mul_pos (pow_pos (by linarith) y) (sq_pos_of_pos (by linarith))
        have hid :
            p ^ y - (p ^ (y + 1) + (p ^ (y + 1 + 1) - p ^ (y + 1)) * ((y : ℤ) - ↑(y + 1))) =
              p ^ y * (p - 1) ^ 2 := by push_cast; ring
        linarith
      | succ d ih =>
        intro y hy
        have ih' := ih (y + 1) (by omega)
        have hdiff : p ^ y * (p - 1) < p ^ τ * (p - 1) :=
          mul_lt_mul_of_pos_right (pow_lt_pow_right₀ (by linarith) (by omega)) (by linarith)
        have hy1 : p ^ (y + 1) = p ^ y + p ^ y * (p - 1) := by rw [pow_succ]; ring
        have hτ1 : p ^ (τ + 1) - p ^ τ = p ^ τ * (p - 1) := by rw [pow_succ]; ring
        have hexp :
            (p ^ (τ + 1) - p ^ τ) * (↑(y + 1) - (τ : ℤ)) =
              (p ^ (τ + 1) - p ^ τ) * ((y : ℤ) - (τ : ℤ)) + (p ^ (τ + 1) - p ^ τ) := by
          push_cast; ring
        linarith
    exact hdown (τ - x - 1) x (by omega)
  · obtain ⟨k, rfl⟩ : ∃ k, x = τ + 2 + k := ⟨x - (τ + 2), by omega⟩
    clear hx hlt
    induction k with
    | zero =>
      have hpos : (0 : ℤ) < p ^ τ * (p - 1) ^ 2 :=
        mul_pos (pow_pos (by linarith) τ) (sq_pos_of_pos (by linarith))
      have hid :
          p ^ (τ + 2 + 0) - (p ^ τ + (p ^ (τ + 1) - p ^ τ) * (↑(τ + 2 + 0) - (τ : ℤ))) =
            p ^ τ * (p - 1) ^ 2 := by push_cast; ring
      linarith
    | succ k ih =>
      have hdiff : p ^ τ * (p - 1) < p ^ (τ + 2 + k) * (p - 1) :=
        mul_lt_mul_of_pos_right (pow_lt_pow_right₀ (by linarith) (by omega)) (by linarith)
      have hstep : p ^ (τ + 2 + (k + 1)) = p ^ (τ + 2 + k) + p ^ (τ + 2 + k) * (p - 1) := by
        rw [show τ + 2 + (k + 1) = (τ + 2 + k) + 1 by omega, pow_succ]; ring
      have hτ1 : p ^ (τ + 1) - p ^ τ = p ^ τ * (p - 1) := by rw [pow_succ]; ring
      have hexp :
          (p ^ (τ + 1) - p ^ τ) * (↑(τ + 2 + (k + 1)) - (τ : ℤ)) =
            (p ^ (τ + 1) - p ^ τ) * (↑(τ + 2 + k) - (τ : ℤ)) + (p ^ (τ + 1) - p ^ τ) := by
        push_cast; ring
      linarith

private lemma pow_int_subgradient_le {p : ℤ} (hp : 2 ≤ p) (τ x : ℕ) :
    p ^ τ + (p ^ (τ + 1) - p ^ τ) * ((x : ℤ) - (τ : ℤ)) ≤ p ^ x := by
  by_cases h0 : x = τ
  · subst h0; simp
  · by_cases h1 : x = τ + 1
    · subst h1; push_cast; ring_nf; exact le_rfl
    · exact (pow_int_subgradient_lt hp ⟨h0, h1⟩).le

private lemma sum_subgradient_eq (p : ℤ) {mBar t : ℕ} {f : Fin mBar → ℕ}
    (hf : ∑ i : Fin mBar, f i = t) :
    (∑ i : Fin mBar,
      (p ^ (t / mBar) + (p ^ (t / mBar + 1) - p ^ (t / mBar)) * ((f i : ℤ) - (t / mBar : ℤ)))) =
      (mBar : ℤ) * p ^ (t / mBar) +
        (p ^ (t / mBar + 1) - p ^ (t / mBar)) * ((t : ℤ) - (mBar : ℤ) * (t / mBar : ℤ)) := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, Finset.sum_sub_distrib, ← Nat.cast_sum, hf, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma primePowerBranchObj_balancedExponents_int_eq (p : ℕ) {mBar : ℕ} (hm : 0 < mBar)
    (t : ℕ) :
    ((primePowerBranchObj p (balancedExponents mBar t) : ℕ) : ℤ) =
      (mBar : ℤ) * (p : ℤ) ^ (t / mBar) +
        ((p : ℤ) ^ (t / mBar + 1) - (p : ℤ) ^ (t / mBar)) *
          ((t : ℤ) - (mBar : ℤ) * (t / mBar : ℤ)) := by
  rw [primePowerBranchObj_def, Nat.cast_sum]
  have hpoint : ∀ i : Fin mBar,
      ((p ^ balancedExponents mBar t i : ℕ) : ℤ) =
        (p : ℤ) ^ (t / mBar) + ((p : ℤ) ^ (t / mBar + 1) - (p : ℤ) ^ (t / mBar)) *
          ((balancedExponents mBar t i : ℤ) - (t / mBar : ℤ)) := by
    intro i; rw [balancedExponents_apply]; split_ifs <;> push_cast <;> ring
  simp_rw [hpoint]
  exact sum_subgradient_eq (p : ℤ) (sum_balancedExponents hm t)

/-- Optimality of `balancedExponents mBar t` for `\eqref{eq:optint1}`:
for $p \ge 2$, $\overline{m} \ge 1$, and any tuple $\mathbf{t}$ with $\sum_i t_i = t$,
`balancedExponents mBar t` minimizes `primePowerBranchObj p`. -/
theorem primePowerBranchObj_balancedExponents_le {p mBar t : ℕ} (hp : 2 ≤ p) (hm : 1 ≤ mBar)
    {tVec : Fin mBar → ℕ} (ht : ∑ i : Fin mBar, tVec i = t) :
    primePowerBranchObj p (balancedExponents mBar t) ≤ primePowerBranchObj p tVec := by
  zify
  rw [primePowerBranchObj_balancedExponents_int_eq p hm t, ← sum_subgradient_eq (p : ℤ) ht,
    primePowerBranchObj_def, Nat.cast_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Nat.cast_pow]
  exact pow_int_subgradient_le (by exact_mod_cast hp) (t / mBar) (tVec i)

private lemma card_filter_val_ge (mBar c : ℕ) :
    (Finset.univ.filter fun j : Fin mBar ↦ c ≤ j.1).card = mBar - c := by
  refine (Finset.card_bij (fun j _ ↦ j.1 - c)
    (fun j hj ↦ by
      have := (Finset.mem_filter.mp hj).2
      rw [Finset.mem_range]; have := j.2; omega)
    (fun j₁ hj₁ j₂ hj₂ hEq ↦ by
      have := (Finset.mem_filter.mp hj₁).2
      have := (Finset.mem_filter.mp hj₂).2
      ext; omega)
    (fun k hk ↦ by
      rw [Finset.mem_range] at hk
      exact ⟨⟨c + k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right _ _⟩,
        by dsimp; omega⟩)).trans (Finset.card_range _)

/-- Uniqueness of `balancedExponents mBar t` among non-decreasing integer exponent tuples summing
to $t$. -/
theorem primePowerBranchObj_eq_balancedExponents_iff {p mBar t : ℕ} (hp : 2 ≤ p) (hm : 1 ≤ mBar)
    {tVec : Fin mBar → ℕ} (ht : ∑ i : Fin mBar, tVec i = t) (hmono : Monotone tVec) :
    primePowerBranchObj p tVec = primePowerBranchObj p (balancedExponents mBar t) ↔
      tVec = balancedExponents mBar t := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hpz : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
  have htwo_vals : ∀ i : Fin mBar, tVec i = t / mBar ∨ tVec i = t / mBar + 1 := by
    intro i₀
    by_contra hnot; push Not at hnot
    have hsum_lt :
        (∑ i : Fin mBar,
          ((p : ℤ) ^ (t / mBar) + ((p : ℤ) ^ (t / mBar + 1) - (p : ℤ) ^ (t / mBar)) *
            ((tVec i : ℤ) - (t / mBar : ℤ)))) <
          ∑ i : Fin mBar, ((p ^ tVec i : ℕ) : ℤ) := by
      refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
      · rw [Nat.cast_pow]; exact pow_int_subgradient_le hpz _ _
      · rw [Nat.cast_pow]; exact pow_int_subgradient_lt hpz hnot
    rw [sum_subgradient_eq (p : ℤ) ht, ← primePowerBranchObj_balancedExponents_int_eq p hm t,
      ← Nat.cast_sum, ← primePowerBranchObj_def, heq] at hsum_lt
    exact lt_irrefl _ hsum_lt
  have hcard_hi :
      (Finset.univ.filter fun i : Fin mBar ↦ tVec i = t / mBar + 1).card = t % mBar := by
    have hpoint : ∀ i : Fin mBar,
        tVec i = t / mBar + (if tVec i = t / mBar + 1 then 1 else 0) := by
      intro i
      rcases htwo_vals i with h0 | h1
      · simp [h0]
      · simp [h1]
    have hsum := ht
    conv_lhs at hsum => rw [Finset.sum_congr rfl fun i _ ↦ hpoint i]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.sum_boole, Nat.cast_id] at hsum
    exact Nat.add_left_cancel (hsum.trans (Nat.div_add_mod t mBar).symm)
  funext i
  rw [balancedExponents_apply]
  split_ifs with hi_lt
  · rcases htwo_vals i with h0 | h1
    · exact h0
    · exfalso
      have hsub :
          (Finset.univ.filter fun j : Fin mBar ↦ i.1 ≤ j.1) ⊆
            Finset.univ.filter fun j : Fin mBar ↦ tVec j = t / mBar + 1 := by
        intro j hj
        rw [Finset.mem_filter] at hj ⊢
        have hle := hmono (Fin.le_def.mpr hj.2)
        refine ⟨Finset.mem_univ j, ?_⟩
        rcases htwo_vals j with hj0 | hj1 <;> omega
      have hle_ρ : mBar - i.1 ≤ t % mBar := by
        have hc := Finset.card_le_card hsub
        rwa [card_filter_val_ge, hcard_hi] at hc
      have hmod_lt : t % mBar < mBar := Nat.mod_lt t hm
      omega
  · rcases htwo_vals i with h0 | h1
    · exfalso
      have hsub :
          (Finset.univ.filter fun j : Fin mBar ↦ tVec j = t / mBar + 1) ⊆
            Finset.univ.filter fun j : Fin mBar ↦ i.1 + 1 ≤ j.1 := by
        intro j hj
        rw [Finset.mem_filter] at hj ⊢
        refine ⟨Finset.mem_univ j, ?_⟩
        by_contra hlt_ji
        have hle := hmono (Fin.le_def.mpr (by omega : j.1 ≤ i.1))
        omega
      have hρ_le : t % mBar ≤ mBar - (i.1 + 1) := by
        have hc := Finset.card_le_card hsub
        rwa [hcard_hi, card_filter_val_ge] at hc
      have hi_lt_m : i.1 < mBar := i.2
      omega
    · exact h1

end PrimePowerBranching

/-! ### Auxiliary Tree-Height Objective, $h(\overline{m})$, and Optimal Heights -/

section HeightBounds

/-- Equal-budget auxiliary tree-height objective
$g_{\overline{m}}(\mathbf{n}) = \overline{m}^2 \sum_{i=0}^{\overline{m}-1} (n_i - 1)$
(`integer.tex:58`). -/
def heightAuxObj {mBar : ℕ} (n : Fin mBar → ℝ) : ℝ :=
  (mBar : ℝ) ^ 2 * ∑ i : Fin mBar, (n i - 1)

lemma heightAuxObj_def {mBar : ℕ} (n : Fin mBar → ℝ) :
    heightAuxObj n = (mBar : ℝ) ^ 2 * ∑ i : Fin mBar, (n i - 1) := rfl

@[simp] lemma heightAuxObj_apply {mBar : ℕ} (n : Fin mBar → ℝ) :
    heightAuxObj n = (mBar : ℝ) ^ 2 * ∑ i : Fin mBar, (n i - 1) := rfl

/-- On a constant branching vector $\beta \cdot \mathbf{1}$, `heightAuxObj` equals
$\overline{m}^3 (\beta - 1)$. -/
theorem heightAuxObj_const (mBar : ℕ) (β : ℝ) :
    heightAuxObj (fun _ : Fin mBar ↦ β) = (mBar : ℝ) ^ 3 * (β - 1) := by
  rw [heightAuxObj_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Equal-budget squared $\ell_2$-error factorization (`integer.tex:56-58`): under equal level
budgets $\varepsilon / \overline{m}$, `sqL2Error` of `treeCDFMechanism` equals
$\frac{4 K}{N^2 \varepsilon^2} g_{\overline{m}}(\mathbf{n})$. -/
theorem sqL2Error_treeCDFMechanism_equalBudget_eq {N K mBar : ℕ} (hm : 0 < mBar) {a b : ℝ}
    (hab : a < b) (n : Fin mBar → ℕ) (hn : ∀ i : Fin mBar, 0 < n i)
    (hProd : ∏ i : Fin mBar, n i = K) {εTotal : ℝ} (hε : 0 < εTotal) (hN : 0 < N)
    {x : Fin N → ℝ} (hx : InInterval a b x) :
    sqL2Error (treeCDFMechanism a b mBar n hProd (fun _ ↦ εTotal / (mBar : ℝ)))
        (approxCDF a b K) x =
      4 * (K : ℝ) / ((N : ℝ) ^ 2 * εTotal ^ 2) * heightAuxObj (fun i ↦ (n i : ℝ)) := by
  have hm_pos : (0 : ℝ) < (mBar : ℝ) := Nat.cast_pos.mpr hm
  have hm_ne : (mBar : ℝ) ≠ 0 := hm_pos.ne'
  have hε_ne : εTotal ≠ 0 := hε.ne'
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  rw [sqL2Error_treeCDFMechanism hab n hn hProd (fun _ ↦ div_pos hε hm_pos) hx,
    heightAuxObj_def]
  have hsum :
      (∑ r : Fin mBar, ((n r : ℝ) - 1) / (εTotal / (mBar : ℝ)) ^ 2) =
        ((mBar : ℝ) ^ 2 / εTotal ^ 2) * ∑ r : Fin mBar, ((n r : ℝ) - 1) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by field_simp [hm_ne, hε_ne]
  rw [hsum]
  field_simp [hm_ne, hε_ne, hN_ne]

/-- For prime-power bin counts $K = p^t$ under equal level budgets, `balancedExponents mBar t`
minimizes `sqL2Error (treeCDFMechanism ...)` over all prime-power branching vectors
$n_i = p^{t_i}$ with $\sum_i t_i = t$. -/
theorem sqL2Error_treeCDFMechanism_primePower_le {N p mBar t : ℕ} (hN : 0 < N) (hp : 2 ≤ p)
    (hm : 1 ≤ mBar) {a b εTotal : ℝ} (hab : a < b) (hε : 0 < εTotal)
    {x : Fin N → ℝ} (hx : InInterval a b x) {tVec : Fin mBar → ℕ}
    (ht_sum : ∑ i : Fin mBar, tVec i = t) (hProd : ∏ i : Fin mBar, p ^ tVec i = p ^ t) :
    sqL2Error
        (treeCDFMechanism a b mBar (fun i ↦ p ^ balancedExponents mBar t i)
          (prod_pow_balancedExponents p hm t) (fun _ ↦ εTotal / (mBar : ℝ)))
        (approxCDF a b (p ^ t)) x ≤
      sqL2Error
        (treeCDFMechanism a b mBar (fun i ↦ p ^ tVec i) hProd (fun _ ↦ εTotal / (mBar : ℝ)))
        (approxCDF a b (p ^ t)) x := by
  have hp_pos : ∀ k : ℕ, 0 < p ^ k := fun k ↦ Nat.pow_pos (by omega)
  rw [sqL2Error_treeCDFMechanism_equalBudget_eq hm hab _ (fun _ ↦ hp_pos _) _ hε hN hx,
    sqL2Error_treeCDFMechanism_equalBudget_eq hm hab _ (fun _ ↦ hp_pos _) _ hε hN hx]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [heightAuxObj_def, heightAuxObj_def]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  simp only [Finset.sum_sub_distrib, sub_le_sub_iff_right]
  have hle_nat := primePowerBranchObj_balancedExponents_le hp hm ht_sum
  rw [primePowerBranchObj_def, primePowerBranchObj_def] at hle_nat
  exact_mod_cast hle_nat

/-- AM-GM lower bound for `heightAuxObj` (`\label{lem:helperint}`, `integer.tex:60-74`): for
$\overline{m} \ge 1$ and non-negative reals $n_i$ with $\prod_i n_i = \overline{K}$,
$g_{\overline{m}}(\overline{K}^{1/\overline{m}} \cdot \mathbf{1}) \le
g_{\overline{m}}(\mathbf{n})$. -/
theorem heightAuxObj_ge_uniform {mBar : ℕ} (hm : 0 < mBar) {KBar : ℝ} {n : Fin mBar → ℝ}
    (hn : ∀ i : Fin mBar, 0 ≤ n i) (hProd : ∏ i : Fin mBar, n i = KBar) :
    heightAuxObj (fun _ : Fin mBar ↦ KBar ^ ((1 : ℝ) / (mBar : ℝ))) ≤ heightAuxObj n := by
  have hm_pos : (0 : ℝ) < (mBar : ℝ) := Nat.cast_pos.mpr hm
  have hm_ne : (mBar : ℝ) ≠ 0 := hm_pos.ne'
  let w : Fin mBar → ℝ := fun _ ↦ (1 : ℝ) / (mBar : ℝ)
  have hw0 : ∀ i ∈ (Finset.univ : Finset (Fin mBar)), 0 ≤ w i := fun _ _ ↦ by positivity
  have hw1 : ∑ i ∈ (Finset.univ : Finset (Fin mBar)), w i = 1 := by simp [w, hm_ne]
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ w n hw0 hw1 (fun i _ ↦ hn i)
  have hgeom :
      (∏ i ∈ (Finset.univ : Finset (Fin mBar)), n i ^ w i) = KBar ^ ((1 : ℝ) / (mBar : ℝ)) := by
    dsimp only [w]
    rw [Real.finsetProd_rpow Finset.univ n (fun i _ ↦ hn i), hProd]
  have harith :
      (∑ i ∈ (Finset.univ : Finset (Fin mBar)), w i * n i) =
        (∑ i : Fin mBar, n i) / (mBar : ℝ) := by
    dsimp only [w]; rw [← Finset.mul_sum, one_div_mul_eq_div]
  rw [hgeom, harith, le_div_iff₀ hm_pos] at hamgm
  rw [heightAuxObj_const, heightAuxObj_def, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  nlinarith [sq_nonneg (mBar : ℝ)]

/-- Nonemptiness of `intFactorizations KBar mBar` when $1 \le \overline{K}$ and
$1 \le \overline{m}$. -/
theorem intFactorizations_nonempty {KBar mBar : ℕ} (hK : 1 ≤ KBar) (hm : 1 ≤ mBar) :
    (intFactorizations KBar mBar).Nonempty := by
  refine ⟨fun i : Fin mBar ↦ if i.1 = 0 then KBar else 1, mem_intFactorizations.mpr ⟨?_, ?_⟩⟩
  · intro i; split_ifs <;> omega
  · rw [Finset.prod_eq_single (⟨0, hm⟩ : Fin mBar)]
    · simp
    · intro j _ hj; simp [show j.1 ≠ 0 from fun h ↦ hj (Fin.ext h)]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

/-- Minimum $h(\overline{m})$ of `heightAuxObj` over positive-integer factorizations of `KBar` of
height `mBar` (`integer.tex:75`), returning $0$ when `KBar = 0` or `mBar = 0`. -/
noncomputable def minIntHeightObj (KBar mBar : ℕ) : ℝ :=
  if h : 1 ≤ KBar ∧ 1 ≤ mBar then
    (intFactorizations KBar mBar).inf' (intFactorizations_nonempty h.1 h.2)
      (fun n ↦ heightAuxObj (fun i : Fin mBar ↦ (n i : ℝ)))
  else 0

lemma minIntHeightObj_def (KBar mBar : ℕ) :
    minIntHeightObj KBar mBar =
      if h : 1 ≤ KBar ∧ 1 ≤ mBar then
        (intFactorizations KBar mBar).inf' (intFactorizations_nonempty h.1 h.2)
          (fun n ↦ heightAuxObj (fun i : Fin mBar ↦ (n i : ℝ)))
      else 0 := rfl

/-- Any positive-integer factorization of `KBar` of height `mBar ≥ 1` has `heightAuxObj` at least
`minIntHeightObj KBar mBar`. -/
theorem minIntHeightObj_le {KBar mBar : ℕ} (hm : 1 ≤ mBar) {n : Fin mBar → ℕ}
    (hn : ∀ i : Fin mBar, 1 ≤ n i) (hProd : ∏ i : Fin mBar, n i = KBar) :
    minIntHeightObj KBar mBar ≤ heightAuxObj (fun i : Fin mBar ↦ (n i : ℝ)) := by
  have hK : 1 ≤ KBar := hProd ▸ Finset.one_le_prod fun i _ ↦ hn i
  rw [minIntHeightObj_def]
  simp only [hK, hm, and_self, ↓reduceDIte]
  exact Finset.inf'_le _ (mem_intFactorizations.mpr ⟨hn, hProd⟩)

/-- Attainment of `minIntHeightObj KBar mBar` by a positive-integer factorization of `KBar`. -/
theorem exists_eq_minIntHeightObj {KBar mBar : ℕ} (hK : 1 ≤ KBar) (hm : 1 ≤ mBar) :
    ∃ n : Fin mBar → ℕ,
      (∀ i : Fin mBar, 1 ≤ n i) ∧ (∏ i : Fin mBar, n i = KBar) ∧
        heightAuxObj (fun i : Fin mBar ↦ (n i : ℝ)) = minIntHeightObj KBar mBar := by
  rw [minIntHeightObj_def]
  simp only [hK, hm, and_self, ↓reduceDIte]
  obtain ⟨n, hn_mem, hn_eq⟩ := Finset.exists_mem_eq_inf' (intFactorizations_nonempty hK hm)
    (fun n : Fin mBar → ℕ ↦ heightAuxObj (fun i : Fin mBar ↦ (n i : ℝ)))
  obtain ⟨hn1, hn_prod⟩ := mem_intFactorizations.mp hn_mem
  exact ⟨n, hn1, hn_prod, hn_eq.symm⟩

/-- Continuous relaxation lower bound
$\overline{m}^3 (\overline{K}^{1/\overline{m}} - 1) \le h(\overline{m})$ (`integer.tex:75`). -/
theorem uniform_le_minIntHeightObj {KBar mBar : ℕ} (hK : 1 ≤ KBar) (hm : 1 ≤ mBar) :
    (mBar : ℝ) ^ 3 * ((KBar : ℝ) ^ ((1 : ℝ) / (mBar : ℝ)) - 1) ≤
      minIntHeightObj KBar mBar := by
  obtain ⟨n, _, hprod, heq⟩ := exists_eq_minIntHeightObj hK hm
  rw [← heq, ← heightAuxObj_const]
  exact heightAuxObj_ge_uniform hm (fun i ↦ Nat.cast_nonneg (n i)) (by exact_mod_cast hprod)

/-- Exact evaluation $h(\overline{m}) = \overline{m}^3 (b - 1)$ when
$\overline{K} = b^{\overline{m}}$ for $b \ge 1$ and $\overline{m} \ge 1$ (`integer.tex:75`). -/
theorem minIntHeightObj_eq_of_pow {KBar b mBar : ℕ} (hb : 1 ≤ b) (hm : 1 ≤ mBar)
    (hK : KBar = b ^ mBar) :
    minIntHeightObj KBar mBar = (mBar : ℝ) ^ 3 * ((b : ℝ) - 1) := by
  have hK1 : 1 ≤ KBar := hK ▸ Nat.one_le_pow mBar b hb
  refine le_antisymm ?_ ?_
  · simpa only [heightAuxObj_const] using
      minIntHeightObj_le (KBar := KBar) hm (n := fun _ ↦ b) (fun _ ↦ hb) (by simp [hK])
  · have hunif := uniform_le_minIntHeightObj hK1 hm
    have hm_ne : (mBar : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
    have hrpow : (KBar : ℝ) ^ ((1 : ℝ) / (mBar : ℝ)) = (b : ℝ) := by
      rw [hK, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg b),
        mul_one_div_cancel hm_ne, Real.rpow_one]
    rwa [hrpow] at hunif

/-- Nontrivial ($n_i \ge 2$) factorizations of `KBar` of height `mBar` exist whenever
`2 ≤ KBar` and `1 ≤ mBar ≤ Ω(KBar)`. -/
theorem nontrivialFactorizations_nonempty :
    ∀ {mBar KBar : ℕ}, 2 ≤ KBar → 1 ≤ mBar → mBar ≤ ArithmeticFunction.cardFactors KBar →
      (nontrivialFactorizations KBar mBar).Nonempty
  | 0, _, _, hm, _ => by omega
  | 1, KBar, hK, _, _ =>
    ⟨fun _ ↦ KBar, mem_nontrivialFactorizations.mpr ⟨fun _ ↦ hK, by simp⟩⟩
  | m + 2, KBar, hK, _, hm_le => by
    set p := KBar.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hp_dvd : p ∣ KBar := Nat.minFac_dvd KBar
    set K' := KBar / p
    have hpK' : p * K' = KBar := Nat.mul_div_cancel' hp_dvd
    have hK'_pos : 0 < K' := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hpK'; omega
    have hω_eq : ArithmeticFunction.cardFactors KBar = 1 + ArithmeticFunction.cardFactors K' := by
      rw [← hpK', ArithmeticFunction.cardFactors_mul hp.ne_zero hK'_pos.ne',
        ArithmeticFunction.cardFactors_apply_prime hp]
    have hm'_le : m + 1 ≤ ArithmeticFunction.cardFactors K' := by omega
    have hK'2 : 2 ≤ K' := by
      by_contra hlt
      have hK'1 : K' = 1 := by omega
      rw [hK'1, ArithmeticFunction.cardFactors_one] at hm'_le; omega
    obtain ⟨n', hn'⟩ := nontrivialFactorizations_nonempty hK'2 (by omega) hm'_le
    obtain ⟨hn'2, hn'prod⟩ := mem_nontrivialFactorizations.mp hn'
    refine ⟨Fin.cons p n', mem_nontrivialFactorizations.mpr ⟨fun i ↦ ?_, ?_⟩⟩
    · exact Fin.cases hp.two_le (fun j ↦ hn'2 j) i
    · rw [Fin.prod_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]
      rw [hn'prod, hpK']

/-- Minimum of `heightAuxObj` over nontrivial integer factorizations ($n_i \ge 2$) when
`2 ≤ KBar` and `1 ≤ mBar ≤ Ω(KBar)`. -/
noncomputable def nontrivialMinIntHeightObj (KBar mBar : ℕ) : ℝ :=
  if h : 2 ≤ KBar ∧ 1 ≤ mBar ∧ mBar ≤ ArithmeticFunction.cardFactors KBar then
    (nontrivialFactorizations KBar mBar).inf'
      (nontrivialFactorizations_nonempty h.1 h.2.1 h.2.2)
      (fun n ↦ heightAuxObj (fun i : Fin mBar ↦ (n i : ℝ)))
  else 0

lemma nontrivialMinIntHeightObj_def (KBar mBar : ℕ) :
    nontrivialMinIntHeightObj KBar mBar =
      if h : 2 ≤ KBar ∧ 1 ≤ mBar ∧ mBar ≤ ArithmeticFunction.cardFactors KBar then
        (nontrivialFactorizations KBar mBar).inf'
          (nontrivialFactorizations_nonempty h.1 h.2.1 h.2.2)
          (fun n ↦ heightAuxObj (fun i : Fin mBar ↦ (n i : ℝ)))
      else 0 := rfl

/-- Subset bound `minIntHeightObj KBar mBar ≤ nontrivialMinIntHeightObj KBar mBar` for
`2 ≤ KBar` and `1 ≤ mBar ≤ Ω(KBar)`. -/
theorem minIntHeightObj_le_nontrivialMinIntHeightObj {KBar mBar : ℕ} (hK : 2 ≤ KBar)
    (hm : 1 ≤ mBar) (hm_le : mBar ≤ ArithmeticFunction.cardFactors KBar) :
    minIntHeightObj KBar mBar ≤ nontrivialMinIntHeightObj KBar mBar := by
  rw [nontrivialMinIntHeightObj_def]
  simp only [hK, hm, hm_le, and_self, ↓reduceDIte]
  obtain ⟨n, hn_mem, hn_eq⟩ := Finset.exists_mem_eq_inf'
    (nontrivialFactorizations_nonempty hK hm hm_le)
    (fun n : Fin mBar → ℕ ↦ heightAuxObj (fun i : Fin mBar ↦ (n i : ℝ)))
  obtain ⟨hn2, hn_prod⟩ := mem_nontrivialFactorizations.mp hn_mem
  rw [hn_eq]
  exact minIntHeightObj_le hm (fun i ↦ le_trans (by decide) (hn2 i)) hn_prod

/-- Global optimality predicate $\overline{m}_{\mathrm{OPT}} \in \arg\min_{\overline{m} \ge 1}
h(\overline{m})$ (`\eqref{eq:moptdef}`). -/
def IsOptimalTreeHeight (KBar mOpt : ℕ) : Prop :=
  1 ≤ mOpt ∧ ∀ mBar : ℕ, 1 ≤ mBar → minIntHeightObj KBar mOpt ≤ minIntHeightObj KBar mBar

@[simp] lemma isOptimalTreeHeight_iff (KBar mOpt : ℕ) :
    IsOptimalTreeHeight KBar mOpt ↔
      1 ≤ mOpt ∧ ∀ mBar : ℕ, 1 ≤ mBar → minIntHeightObj KBar mOpt ≤ minIntHeightObj KBar mBar :=
  Iff.rfl

private lemma sq_le_minIntHeightObj_of_two_le {KBar mBar : ℕ} (hK : 2 ≤ KBar) (hm : 1 ≤ mBar) :
    (mBar : ℝ) ^ 2 ≤ minIntHeightObj KBar mBar := by
  obtain ⟨n, hn1, hprod, heq⟩ := exists_eq_minIntHeightObj (by omega : 1 ≤ KBar) hm
  have hex2 : ∃ i₀ : Fin mBar, 2 ≤ n i₀ := by
    by_contra hnot; push Not at hnot
    have hp1 : ∏ i : Fin mBar, n i = 1 :=
      Finset.prod_eq_one fun i _ ↦ by have := hn1 i; have := hnot i; omega
    omega
  obtain ⟨i₀, hi₀⟩ := hex2
  have hsum_ge1 : (1 : ℝ) ≤ ∑ i : Fin mBar, ((n i : ℝ) - 1) := by
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun i : Fin mBar ↦ (n i : ℝ) - 1)
      (fun i _ ↦ sub_nonneg.mpr (by exact_mod_cast hn1 i)) (Finset.mem_univ i₀))
    have : (2 : ℝ) ≤ (n i₀ : ℝ) := by exact_mod_cast hi₀
    linarith
  rw [← heq, heightAuxObj_def]
  nlinarith [sq_nonneg (mBar : ℝ)]

/-- For every $\overline{K} \ge 1$, there exists an optimal tree height
$\overline{m}_{\mathrm{OPT}} \ge 1$. -/
theorem exists_isOptimalTreeHeight {KBar : ℕ} (hK : 1 ≤ KBar) :
    ∃ mOpt : ℕ, IsOptimalTreeHeight KBar mOpt := by
  rcases eq_or_lt_of_le hK with rfl | hK2
  · refine ⟨1, le_rfl, fun mBar hm ↦ ?_⟩
    have h1 : minIntHeightObj 1 1 = 0 := by
      simpa using minIntHeightObj_eq_of_pow (KBar := 1) (b := 1) (mBar := 1) le_rfl le_rfl rfl
    have hm0 : minIntHeightObj 1 mBar = 0 := by
      simpa using minIntHeightObj_eq_of_pow (KBar := 1) (b := 1) (mBar := mBar) le_rfl hm
        (one_pow mBar).symm
    rw [h1, hm0]
  · obtain ⟨mOpt, hm_mem, hm_min⟩ :=
      Finset.exists_min_image (Finset.Icc 1 KBar) (minIntHeightObj KBar)
        (Finset.nonempty_Icc.mpr hK)
    refine ⟨mOpt, (Finset.mem_Icc.mp hm_mem).1, fun mBar hmBar ↦ ?_⟩
    by_cases hle : mBar ≤ KBar
    · exact hm_min mBar (Finset.mem_Icc.mpr ⟨hmBar, hle⟩)
    · have hopt_le_1 := hm_min 1 (Finset.mem_Icc.mpr ⟨le_rfl, hK⟩)
      have h1_val : minIntHeightObj KBar 1 = (KBar : ℝ) - 1 := by
        simpa using minIntHeightObj_eq_of_pow (KBar := KBar) (b := KBar) (mBar := 1) hK le_rfl
          (pow_one KBar).symm
      have hsq_lb := sq_le_minIntHeightObj_of_two_le hK2 hmBar
      have hgt : (KBar : ℝ) < (mBar : ℝ) := by exact_mod_cast not_le.mp hle
      have hK_ge1 : (1 : ℝ) ≤ (KBar : ℝ) := by exact_mod_cast hK
      nlinarith

/-- Least positive integer height $\overline{m}_{\mathrm{OPT}}(\overline{K})$ minimizing
`minIntHeightObj KBar` (defaulting to $0$ at `KBar = 0`). -/
noncomputable def optimalTreeHeight (KBar : ℕ) : ℕ := by
  classical
  exact if h : 1 ≤ KBar then Nat.find (exists_isOptimalTreeHeight h) else 0

lemma optimalTreeHeight_def (KBar : ℕ) :
    optimalTreeHeight KBar = by
      classical
      exact if h : 1 ≤ KBar then Nat.find (exists_isOptimalTreeHeight h) else 0 := rfl

/-- `optimalTreeHeight KBar` satisfies `IsOptimalTreeHeight` for every `1 ≤ KBar`. -/
theorem isOptimalTreeHeight_optimalTreeHeight {KBar : ℕ} (hK : 1 ≤ KBar) :
    IsOptimalTreeHeight KBar (optimalTreeHeight KBar) := by
  classical
  rw [optimalTreeHeight_def]
  simp only [hK, ↓reduceDIte]
  exact Nat.find_spec (exists_isOptimalTreeHeight hK)

/-- For $\overline{K} > 1$ and $\overline{m} \ge 1$,
$\overline{m}^3 (\overline{K}^{1/\overline{m}} - 1) =
(\log \overline{K})^3 f(\overline{K}^{1/\overline{m}})$ (`integer.tex:96`). -/
theorem uniform_heightAuxObj_eq_log_cube_mul_branchingFactorFactor {KBar : ℝ} (hK : 1 < KBar)
    {mBar : ℕ} (hm : 1 ≤ mBar) :
    (mBar : ℝ) ^ 3 * (KBar ^ ((1 : ℝ) / (mBar : ℝ)) - 1) =
      (Real.log KBar) ^ 3 * branchingFactorFactor (KBar ^ ((1 : ℝ) / (mBar : ℝ))) := by
  have hK0 : 0 < KBar := lt_trans zero_lt_one hK
  have hm_ne : (mBar : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  have hlogK_ne : Real.log KBar ≠ 0 := (Real.log_pos hK).ne'
  rw [branchingFactorFactor_def, Real.log_rpow hK0]
  field_simp [hm_ne, hlogK_ne]

private lemma minIntHeightObj_pow_eq_log_cube {KBar b mTilde : ℕ} (hb2 : 2 ≤ b)
    (hmTilde : 1 ≤ mTilde) (hK : KBar = b ^ mTilde) :
    minIntHeightObj KBar mTilde =
      (Real.log (KBar : ℝ)) ^ 3 * branchingFactorFactor (b : ℝ) := by
  have hb_gt1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hKr_gt1 : (1 : ℝ) < (KBar : ℝ) := by
    rw [hK, Nat.cast_pow]; exact one_lt_pow₀ hb_gt1 (by omega)
  have hmT_ne : (mTilde : ℝ) ≠ 0 := (Nat.cast_pos.mpr hmTilde).ne'
  have hb_eq : (KBar : ℝ) ^ ((1 : ℝ) / (mTilde : ℝ)) = (b : ℝ) := by
    rw [hK, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel hmT_ne, Real.rpow_one]
  rw [minIntHeightObj_eq_of_pow (by omega) hmTilde hK, ← hb_eq,
    uniform_heightAuxObj_eq_log_cube_mul_branchingFactorFactor hKr_gt1 hmTilde]

/-- Lower bound on optimal tree height when an integer root $b \ge 17$ exists
(`\label{thm:helperint1}`, first claim, `integer.tex:88`). -/
theorem le_of_isOptimalTreeHeight_of_ge_seventeen {KBar b mTilde mOpt : ℕ} (hmTilde : 1 ≤ mTilde)
    (hb : 17 ≤ b) (hK : KBar = b ^ mTilde) (hOpt : IsOptimalTreeHeight KBar mOpt) :
    mTilde ≤ mOpt := by
  by_contra hlt_not
  have hlt : mOpt < mTilde := not_le.mp hlt_not
  have hmOpt1 : 1 ≤ mOpt := hOpt.1
  have hb_gt1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hKr_gt1 : (1 : ℝ) < (KBar : ℝ) := by
    rw [hK, Nat.cast_pow]; exact one_lt_pow₀ hb_gt1 (by omega)
  have hmOpt_pos : (0 : ℝ) < (mOpt : ℝ) := Nat.cast_pos.mpr hmOpt1
  have hrpow_eq :
      (KBar : ℝ) ^ ((1 : ℝ) / (mOpt : ℝ)) = (b : ℝ) ^ ((mTilde : ℝ) / (mOpt : ℝ)) := by
    rw [hK, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_one_div]
  have hβ_gt_b : (b : ℝ) < (KBar : ℝ) ^ ((1 : ℝ) / (mOpt : ℝ)) := by
    rw [hrpow_eq]
    simpa only [Real.rpow_one] using
      (Real.rpow_lt_rpow_left_iff hb_gt1).mpr ((one_lt_div hmOpt_pos).mpr (by exact_mod_cast hlt))
  have hopt_le_b : optimalBranchingFactor ≤ (b : ℝ) :=
    le_trans optimalBranchingFactor_mem_Ioo.2.le (by exact_mod_cast hb)
  have hf_lt :=
    strictMonoOn_branchingFactorFactor_Ici hopt_le_b (le_trans hopt_le_b hβ_gt_b.le) hβ_gt_b
  have hlog_pos : 0 < (Real.log (KBar : ℝ)) ^ 3 := pow_pos (Real.log_pos hKr_gt1) 3
  have hmOpt_lb :
      (Real.log (KBar : ℝ)) ^ 3 *
          branchingFactorFactor ((KBar : ℝ) ^ ((1 : ℝ) / (mOpt : ℝ))) ≤
        minIntHeightObj KBar mOpt := by
    rw [← uniform_heightAuxObj_eq_log_cube_mul_branchingFactorFactor hKr_gt1 hmOpt1]
    exact uniform_le_minIntHeightObj (by exact_mod_cast hKr_gt1.le) hmOpt1
  have hstrict : minIntHeightObj KBar mTilde < minIntHeightObj KBar mOpt := by
    rw [minIntHeightObj_pow_eq_log_cube (by omega) hmTilde hK]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hf_lt hlog_pos) hmOpt_lb
  exact not_le_of_gt hstrict (hOpt.2 mTilde hmTilde)

/-- Upper bound on optimal tree height when an integer root $2 \le b \le 16$ exists
(`\label{thm:helperint1}`, second claim, `integer.tex:90`). -/
theorem le_of_isOptimalTreeHeight_of_le_sixteen {KBar b mTilde mOpt : ℕ} (hmTilde : 1 ≤ mTilde)
    (hb2 : 2 ≤ b) (hb16 : b ≤ 16) (hK : KBar = b ^ mTilde)
    (hOpt : IsOptimalTreeHeight KBar mOpt) :
    mOpt ≤ mTilde := by
  by_contra hgt_not
  have hgt : mTilde < mOpt := not_le.mp hgt_not
  have hmOpt1 : 1 ≤ mOpt := hOpt.1
  have hb_gt1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hKr_gt1 : (1 : ℝ) < (KBar : ℝ) := by
    rw [hK, Nat.cast_pow]; exact one_lt_pow₀ hb_gt1 (by omega)
  have hmOpt_pos : (0 : ℝ) < (mOpt : ℝ) := Nat.cast_pos.mpr hmOpt1
  have hrpow_eq :
      (KBar : ℝ) ^ ((1 : ℝ) / (mOpt : ℝ)) = (b : ℝ) ^ ((mTilde : ℝ) / (mOpt : ℝ)) := by
    rw [hK, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_one_div]
  have hβ_gt1 : (1 : ℝ) < (KBar : ℝ) ^ ((1 : ℝ) / (mOpt : ℝ)) := by
    rw [hrpow_eq]
    simpa only [Real.rpow_zero] using (Real.rpow_lt_rpow_left_iff hb_gt1).mpr
      (div_pos (Nat.cast_pos.mpr hmTilde) hmOpt_pos)
  have hβ_lt_b : (KBar : ℝ) ^ ((1 : ℝ) / (mOpt : ℝ)) < (b : ℝ) := by
    rw [hrpow_eq]
    simpa only [Real.rpow_one] using (Real.rpow_lt_rpow_left_iff hb_gt1).mpr
      ((div_lt_one hmOpt_pos).mpr (by exact_mod_cast hgt))
  have hb_le_opt : (b : ℝ) ≤ optimalBranchingFactor :=
    le_trans (by exact_mod_cast hb16) optimalBranchingFactor_mem_Ioo.1.le
  have hf_lt := strictAntiOn_branchingFactorFactor_Icc
    ⟨hβ_gt1, le_trans hβ_lt_b.le hb_le_opt⟩ ⟨hb_gt1, hb_le_opt⟩ hβ_lt_b
  have hlog_pos : 0 < (Real.log (KBar : ℝ)) ^ 3 := pow_pos (Real.log_pos hKr_gt1) 3
  have hmOpt_lb :
      (Real.log (KBar : ℝ)) ^ 3 *
          branchingFactorFactor ((KBar : ℝ) ^ ((1 : ℝ) / (mOpt : ℝ))) ≤
        minIntHeightObj KBar mOpt := by
    rw [← uniform_heightAuxObj_eq_log_cube_mul_branchingFactorFactor hKr_gt1 hmOpt1]
    exact uniform_le_minIntHeightObj (by exact_mod_cast hKr_gt1.le) hmOpt1
  have hstrict : minIntHeightObj KBar mTilde < minIntHeightObj KBar mOpt := by
    rw [minIntHeightObj_pow_eq_log_cube hb2 hmTilde hK]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hf_lt hlog_pos) hmOpt_lb
  exact not_le_of_gt hstrict (hOpt.2 mTilde hmTilde)

private lemma mul_pred_le_pow_pred {p : ℕ} (hp : 1 ≤ p) (a : ℕ) : a * (p - 1) ≤ p ^ a - 1 := by
  suffices h : a * (p - 1) + 1 ≤ p ^ a by omega
  induction a with
  | zero => simp
  | succ a ih =>
    have h1 : 1 ≤ p ^ a := Nat.one_le_pow a p hp
    zify [hp] at ih ⊢
    rw [pow_succ]
    nlinarith

/-- Exact optimal tree height $\overline{m}_{\mathrm{OPT}} = t$ when $\overline{K} = p^t$ for
prime $p \ge 17$ and $t \ge 1$ (`\label{cor:int1}`, first claim, `integer.tex:106`). -/
theorem eq_of_isOptimalTreeHeight_prime_pow {p t mOpt : ℕ} (hp : p.Prime) (hp17 : 17 ≤ p)
    (ht : 1 ≤ t) (hOpt : IsOptimalTreeHeight (p ^ t) mOpt) :
    mOpt = t := by
  refine le_antisymm ?_ (le_of_isOptimalTreeHeight_of_ge_seventeen ht hp17 rfl hOpt)
  by_contra hgt_not
  have hgt : t < mOpt := not_le.mp hgt_not
  obtain ⟨n, hn1, hprod, heq⟩ :=
    exists_eq_minIntHeightObj (Nat.one_le_pow t p (by omega)) hOpt.1
  have hex_exp : ∀ i : Fin mOpt, ∃ a : ℕ, n i = p ^ a := fun i ↦ by
    obtain ⟨a, _, ha⟩ :=
      (Nat.dvd_prime_pow hp).mp (hprod ▸ Finset.dvd_prod_of_mem n (Finset.mem_univ i))
    exact ⟨a, ha⟩
  let a : Fin mOpt → ℕ := fun i ↦ Classical.choose (hex_exp i)
  have ha_eq : ∀ i : Fin mOpt, n i = p ^ a i := fun i ↦ Classical.choose_spec (hex_exp i)
  have ha_sum : ∑ i : Fin mOpt, a i = t := by
    refine Nat.pow_right_injective hp.one_lt ?_
    dsimp only
    rw [← Finset.prod_pow_eq_pow_sum]
    simpa only [← ha_eq] using hprod
  have hsum_nat : t * (p - 1) ≤ ∑ i : Fin mOpt, (n i - 1) := by
    rw [← ha_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦ (ha_eq i).symm ▸ mul_pred_le_pow_pred (by omega) (a i)
  have hsum_real : (t : ℝ) * ((p : ℝ) - 1) ≤ ∑ i : Fin mOpt, ((n i : ℝ) - 1) := by
    have hcast : (((t * (p - 1) : ℕ) : ℝ)) ≤ (((∑ i : Fin mOpt, (n i - 1)) : ℕ) : ℝ) := by
      exact_mod_cast hsum_nat
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one, Nat.cast_sum] at hcast
    exact le_trans hcast (le_of_eq (Finset.sum_congr rfl fun i _ ↦ by
      rw [Nat.cast_sub (hn1 i), Nat.cast_one]))
  have hmOpt_lb : (mOpt : ℝ) ^ 2 * ((t : ℝ) * ((p : ℝ) - 1)) ≤ minIntHeightObj (p ^ t) mOpt := by
    rw [← heq, heightAuxObj_def]
    exact mul_le_mul_of_nonneg_left hsum_real (sq_nonneg _)
  have htp_pos : 0 < (t : ℝ) * ((p : ℝ) - 1) := by
    have : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have : (17 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp17
    nlinarith
  have hsq_lt : (t : ℝ) ^ 2 < (mOpt : ℝ) ^ 2 :=
    pow_lt_pow_left₀ (by exact_mod_cast hgt) (Nat.cast_nonneg t) (by decide)
  have hstrict : minIntHeightObj (p ^ t) t < minIntHeightObj (p ^ t) mOpt := by
    rw [minIntHeightObj_eq_of_pow (by omega) ht rfl]
    refine lt_of_lt_of_le ?_ hmOpt_lb
    calc
      (t : ℝ) ^ 3 * ((p : ℝ) - 1) = (t : ℝ) ^ 2 * ((t : ℝ) * ((p : ℝ) - 1)) := by ring
      _ < (mOpt : ℝ) ^ 2 * ((t : ℝ) * ((p : ℝ) - 1)) := mul_lt_mul_of_pos_right hsq_lt htp_pos
  exact not_le_of_gt hstrict (hOpt.2 t ht)

/-- Specialization of `eq_of_isOptimalTreeHeight_prime_pow` to `optimalTreeHeight`. -/
theorem optimalTreeHeight_prime_pow {p t : ℕ} (hp : p.Prime) (hp17 : 17 ≤ p) (ht : 1 ≤ t) :
    optimalTreeHeight (p ^ t) = t :=
  eq_of_isOptimalTreeHeight_prime_pow hp hp17 ht
    (isOptimalTreeHeight_optimalTreeHeight (Nat.one_le_pow t p (by omega)))

/-- Nontrivial-factorization ($n_i \ge 2$) optimality of height $t$ for $\overline{K} = p^t$ when
$p \ge 17$ is prime: for any $1 \le \overline{m} \le \Omega(p^t)$ with $\overline{m} \neq t$,
`nontrivialMinIntHeightObj (p ^ t) t < nontrivialMinIntHeightObj (p ^ t) mBar`. -/
theorem nontrivialMinIntHeightObj_prime_pow_lt {p t mBar : ℕ} (hp : p.Prime) (hp17 : 17 ≤ p)
    (ht : 1 ≤ t) (hm : 1 ≤ mBar) (hm_le : mBar ≤ ArithmeticFunction.cardFactors (p ^ t))
    (hne : mBar ≠ t) :
    nontrivialMinIntHeightObj (p ^ t) t < nontrivialMinIntHeightObj (p ^ t) mBar := by
  have hω : ArithmeticFunction.cardFactors (p ^ t) = t := by
    rw [ArithmeticFunction.cardFactors_pow, ArithmeticFunction.cardFactors_apply_prime hp,
      mul_one]
  have hpt2 : 2 ≤ p ^ t := le_trans (by omega : 2 ≤ p) (Nat.le_self_pow (by omega) p)
  have ht_le_t : t ≤ ArithmeticFunction.cardFactors (p ^ t) := by omega
  have ht_nontriv_le :
      nontrivialMinIntHeightObj (p ^ t) t ≤ (t : ℝ) ^ 3 * ((p : ℝ) - 1) := by
    rw [nontrivialMinIntHeightObj_def]
    simp only [hpt2, ht, ht_le_t, and_self, ↓reduceDIte]
    have hmem : (fun _ : Fin t ↦ p) ∈ nontrivialFactorizations (p ^ t) t :=
      mem_nontrivialFactorizations.mpr ⟨fun _ ↦ by omega, by simp⟩
    exact le_trans (Finset.inf'_le _ hmem) (heightAuxObj_const t (p : ℝ)).le
  have hnot_opt : ¬ IsOptimalTreeHeight (p ^ t) mBar :=
    fun hOpt ↦ hne (eq_of_isOptimalTreeHeight_prime_pow hp hp17 ht hOpt)
  obtain ⟨mOpt, hmOpt⟩ := exists_isOptimalTreeHeight (by omega : 1 ≤ p ^ t)
  have hmOpt_eq : mOpt = t := eq_of_isOptimalTreeHeight_prime_pow hp hp17 ht hmOpt
  rw [hmOpt_eq] at hmOpt
  have hstrict_min : minIntHeightObj (p ^ t) t < minIntHeightObj (p ^ t) mBar := by
    refine lt_of_le_of_ne (hmOpt.2 mBar hm) fun heq ↦ hnot_opt ⟨hm, fun k hk ↦ ?_⟩
    rw [← heq]
    exact hmOpt.2 k hk
  rw [minIntHeightObj_eq_of_pow (by omega) ht rfl] at hstrict_min
  exact lt_of_le_of_lt ht_nontriv_le
    (lt_of_lt_of_le hstrict_min (minIntHeightObj_le_nontrivialMinIntHeightObj hpt2 hm hm_le))

/-- Exact optimal tree height $\overline{m}_{\mathrm{OPT}} = 1$ for $2 \le \overline{K} \le 16$
(`\label{cor:int1}`, second claim, `integer.tex:106`). -/
theorem eq_one_of_isOptimalTreeHeight_le_sixteen {KBar mOpt : ℕ} (hK2 : 2 ≤ KBar)
    (hK16 : KBar ≤ 16) (hOpt : IsOptimalTreeHeight KBar mOpt) :
    mOpt = 1 :=
  le_antisymm
    (le_of_isOptimalTreeHeight_of_le_sixteen le_rfl hK2 hK16 (pow_one KBar).symm hOpt)
    hOpt.1

/-- Specialization of `eq_one_of_isOptimalTreeHeight_le_sixteen` to `optimalTreeHeight`. -/
theorem optimalTreeHeight_eq_one_of_le_sixteen {KBar : ℕ} (hK2 : 2 ≤ KBar) (hK16 : KBar ≤ 16) :
    optimalTreeHeight KBar = 1 :=
  eq_one_of_isOptimalTreeHeight_le_sixteen hK2 hK16
    (isOptimalTreeHeight_optimalTreeHeight (by omega))

/-- Two-sided integer-root enclosure on optimal tree height (`\label{cor:int2}`,
`integer.tex:109-112`): if $\overline{K} = b_1^{m_1} = b_2^{m_2}$ with $m_1, m_2 \ge 1$,
$b_1 \ge 17$, and $2 \le b_2 \le 16$, then $m_1 \le \overline{m}_{\mathrm{OPT}} \le m_2$. -/
theorem bounds_of_isOptimalTreeHeight {KBar b₁ b₂ m₁ m₂ mOpt : ℕ} (hm₁ : 1 ≤ m₁)
    (hm₂ : 1 ≤ m₂) (hb₁ : 17 ≤ b₁) (hb₂_low : 2 ≤ b₂) (hb₂_high : b₂ ≤ 16)
    (hK₁ : KBar = b₁ ^ m₁) (hK₂ : KBar = b₂ ^ m₂) (hOpt : IsOptimalTreeHeight KBar mOpt) :
    m₁ ≤ mOpt ∧ mOpt ≤ m₂ :=
  ⟨le_of_isOptimalTreeHeight_of_ge_seventeen hm₁ hb₁ hK₁ hOpt,
    le_of_isOptimalTreeHeight_of_le_sixteen hm₂ hb₂_low hb₂_high hK₂ hOpt⟩

/-- Worked example $\overline{K} = 2^{20}$ (`integer.tex:114`): $\overline{m}_{\mathrm{OPT}} \in
\{4, 5\}$. -/
theorem isOptimalTreeHeight_two_pow_twenty {mOpt : ℕ}
    (hOpt : IsOptimalTreeHeight (2 ^ 20) mOpt) :
    mOpt = 4 ∨ mOpt = 5 := by
  have hb := bounds_of_isOptimalTreeHeight (KBar := 2 ^ 20) (b₁ := 32) (b₂ := 16) (m₁ := 4)
    (m₂ := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
    (by norm_num) hOpt
  omega

/-- Worked example $\overline{K} = 3^{6t}$ (`integer.tex:116`): for $t \ge 1$,
$2t \le \overline{m}_{\mathrm{OPT}} \le 3t$. -/
theorem isOptimalTreeHeight_three_pow_six_mul {t mOpt : ℕ} (ht : 1 ≤ t)
    (hOpt : IsOptimalTreeHeight (3 ^ (6 * t)) mOpt) :
    2 * t ≤ mOpt ∧ mOpt ≤ 3 * t := by
  have h1 : 3 ^ (6 * t) = 27 ^ (2 * t) := by
    rw [show (27 : ℕ) = 3 ^ 3 by norm_num, ← pow_mul]; congr 1; omega
  have h2 : 3 ^ (6 * t) = 9 ^ (3 * t) := by
    rw [show (9 : ℕ) = 3 ^ 2 by norm_num, ← pow_mul]; congr 1; omega
  exact bounds_of_isOptimalTreeHeight (by omega) (by omega) (by decide) (by decide) (by decide)
    h1 h2 hOpt

end HeightBounds

/-! ### Non-Common Optimal Integer Branching (`\label{lem:intnoncommon}` & Appendix C) -/

section NonCommonBranching

/-- For prime $t$, the only common integer branching factors $\beta \ge 2$ of $\overline{K} = 2^t$
with height $m \ge 1$ are $(m, \beta) = (t, 2)$ and $(m, \beta) = (1, 2^t)$
(`intnoncommon.tex:5`). -/
theorem common_branching_two_pow_prime {t mCommon β : ℕ} (ht : t.Prime) (hm : 1 ≤ mCommon)
    (hβ : 2 ≤ β) (hCommon : ∏ _ : Fin mCommon, β = 2 ^ t) :
    (mCommon = t ∧ β = 2) ∨ (mCommon = 1 ∧ β = 2 ^ t) := by
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hCommon
  have hdvd : β ∣ 2 ^ t := hCommon ▸ dvd_pow_self β (by omega : mCommon ≠ 0)
  obtain ⟨d, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  have hd1 : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with rfl | hpos
    · simp at hβ
    · exact hpos
  rw [← pow_mul] at hCommon
  have hmul : d * mCommon = t := Nat.pow_right_injective (by decide : 1 < 2) hCommon
  rcases ht.eq_one_or_self_of_dvd d ⟨mCommon, hmul.symm⟩ with rfl | rfl
  · exact Or.inl ⟨by omega, by norm_num⟩
  · exact Or.inr ⟨by have := ht.pos; nlinarith, rfl⟩

/-- For every integer $t \ge 11$, $t^3 < 2^t - 1$ (`intnoncommon.tex:15-16`). -/
theorem cube_lt_two_pow_sub_one {t : ℕ} (ht : 11 ≤ t) : t ^ 3 < 2 ^ t - 1 := by
  suffices h : t ^ 3 + 1 < 2 ^ t by omega
  obtain ⟨k, rfl⟩ : ∃ k, t = 11 + k := ⟨t - 11, by omega⟩
  clear ht
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hstep : (11 + (k + 1)) ^ 3 + 1 < 2 * ((11 + k) ^ 3 + 1) := by
      ring_nf; omega
    calc
      (11 + (k + 1)) ^ 3 + 1 < 2 * ((11 + k) ^ 3 + 1) := hstep
      _ < 2 * 2 ^ (11 + k) := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = 2 ^ (11 + (k + 1)) := by
        rw [show 11 + (k + 1) = (11 + k) + 1 by omega, pow_succ']

/-- Auxiliary-objective form of `\label{lem:intnoncommon}` (`intnoncommon.tex:5-31`): for prime
$t \ge 11$, there exists a non-constant integer branching vector $\mathbf{n}$ ($n_i \ge 2$,
$\prod_i n_i = 2^t$) whose `heightAuxObj` is strictly less than $\frac{1}{3}$ of `heightAuxObj`
for every common integer branching factor $\beta \ge 2$. -/
theorem exists_nonCommon_heightAuxObj_lt_one_third_common {t : ℕ} (ht : t.Prime)
    (ht11 : 11 ≤ t) :
    ∃ (mBar : ℕ) (_ : 2 ≤ mBar) (n : Fin mBar → ℕ) (_ : ∀ i, 2 ≤ n i)
      (_ : ∏ i, n i = 2 ^ t) (i₁ i₂ : Fin mBar),
      n i₁ ≠ n i₂ ∧
      ∀ (mCommon β : ℕ), 1 ≤ mCommon → 2 ≤ β → (∏ _ : Fin mCommon, β = 2 ^ t) →
        heightAuxObj (fun i ↦ (n i : ℝ)) <
          (1 / 3 : ℝ) * heightAuxObj (fun _ : Fin mCommon ↦ (β : ℝ)) := by
  have hcommon_lb : ∀ (mCommon β : ℕ), 1 ≤ mCommon → 2 ≤ β → (∏ _ : Fin mCommon, β = 2 ^ t) →
      (t : ℝ) ^ 3 ≤ heightAuxObj (fun _ : Fin mCommon ↦ (β : ℝ)) := by
    intro mCommon β hm hβ hprod
    rw [heightAuxObj_const]
    rcases common_branching_two_pow_prime ht hm hβ hprod with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · norm_num
    · have hlt_nat := cube_lt_two_pow_sub_one ht11
      have hpow_ge1 : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by decide)
      have hlt_real : ((t ^ 3 : ℕ) : ℝ) < ((2 ^ t - 1 : ℕ) : ℝ) := by exact_mod_cast hlt_nat
      rw [Nat.cast_pow, Nat.cast_sub hpow_ge1, Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_one] at hlt_real
      norm_num; linarith
  have hodd : t % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one t with h0 | h1
    · exfalso
      have h2t :=
        (ht.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h0)).resolve_left (by decide)
      omega
    · exact h1
  set s := t / 4
  rcases (by omega : t % 4 = 1 ∨ t % 4 = 3) with h1 | h3
  · have ht_eq : t = 4 * s + 1 := by omega
    have hs3 : 3 ≤ s := by omega
    let n : Fin s → ℕ := fun i ↦ if i.1 + 1 < s then 16 else 32
    have hn2 : ∀ i : Fin s, 2 ≤ n i := fun i ↦ by dsimp [n]; split_ifs <;> decide
    have hs_split : (s - 1) + 1 = s := by omega
    have hprod : ∏ i : Fin s, n i = 2 ^ t := by
      rw [Fin.prod_univ_eq_prod_range (fun k ↦ if k + 1 < s then 16 else 32),
        show Finset.range s = Finset.range ((s - 1) + 1) from congrArg Finset.range hs_split.symm,
        Finset.prod_range_succ]
      have hinit : (∏ x ∈ Finset.range (s - 1), if x + 1 < s then 16 else 32) = 16 ^ (s - 1) := by
        trans ∏ _x ∈ Finset.range (s - 1), 16
        · exact Finset.prod_congr rfl fun x hx ↦ by
            have := Finset.mem_range.mp hx; simp [show x + 1 < s by omega]
        · simp
      rw [hinit]
      simp only [hs_split, lt_self_iff_false, ↓reduceIte]
      rw [show (16 : ℕ) = 2 ^ 4 by norm_num, show (32 : ℕ) = 2 ^ 5 by norm_num,
        ← pow_mul, ← pow_add, show 4 * (s - 1) + 5 = t by omega]
    have hsum_val :
        heightAuxObj (fun i : Fin s ↦ (n i : ℝ)) = 15 * (s : ℝ) ^ 3 + 16 * (s : ℝ) ^ 2 := by
      rw [heightAuxObj_def,
        Fin.sum_univ_eq_sum_range (fun k ↦ (((if k + 1 < s then 16 else 32 : ℕ) : ℝ) - 1)),
        show Finset.range s = Finset.range ((s - 1) + 1) from congrArg Finset.range hs_split.symm,
        Finset.sum_range_succ]
      have hinit :
          (∑ x ∈ Finset.range (s - 1), (((if x + 1 < s then 16 else 32 : ℕ) : ℝ) - 1)) =
            ((s - 1 : ℕ) : ℝ) * 15 := by
        trans ∑ _x ∈ Finset.range (s - 1), (15 : ℝ)
        · exact Finset.sum_congr rfl fun x hx ↦ by
            have := Finset.mem_range.mp hx; norm_num [show x + 1 < s by omega]
        · norm_num
      rw [hinit]
      simp only [hs_split, lt_self_iff_false, ↓reduceIte]
      rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]; ring
    have hstrict_t : heightAuxObj (fun i : Fin s ↦ (n i : ℝ)) < (1 / 3 : ℝ) * (t : ℝ) ^ 3 := by
      rw [hsum_val, ht_eq]; push_cast
      have : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs3
      nlinarith [sq_nonneg (s : ℝ)]
    refine ⟨s, by omega, n, hn2, hprod, ⟨0, by omega⟩, ⟨s - 1, by omega⟩, ?_, ?_⟩
    · dsimp [n]; simp [show 0 + 1 < s by omega, show ¬ (s - 1 + 1 < s) by omega]
    · intro mCommon β hm hβ hcomm
      exact lt_of_lt_of_le hstrict_t
        (mul_le_mul_of_nonneg_left (hcommon_lb mCommon β hm hβ hcomm) (by positivity))
  · have ht_eq : t = 4 * s + 3 := by omega
    have hs2 : 2 ≤ s := by omega
    let n : Fin (s + 1) → ℕ := fun i ↦ if i.1 = 0 then 8 else 16
    have hn2 : ∀ i : Fin (s + 1), 2 ≤ n i := fun i ↦ by dsimp [n]; split_ifs <;> decide
    have hprod : ∏ i : Fin (s + 1), n i = 2 ^ t := by
      rw [Fin.prod_univ_succ]
      have htail : (∏ i : Fin s, n i.succ) = 16 ^ s := by simp [n]
      rw [htail]
      change 8 * 16 ^ s = 2 ^ t
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num, show (16 : ℕ) = 2 ^ 4 by norm_num,
        ← pow_mul, ← pow_add, ht_eq, add_comm]
    have hsum_val :
        heightAuxObj (fun i : Fin (s + 1) ↦ (n i : ℝ)) =
          ((s : ℝ) + 1) ^ 2 * (15 * (s : ℝ) + 7) := by
      rw [heightAuxObj_def, Fin.sum_univ_succ]
      have htail : (∑ i : Fin s, ((n i.succ : ℝ) - 1)) = (s : ℝ) * 15 := by simp [n]; ring
      rw [htail]
      change (((s + 1 : ℕ) : ℝ)) ^ 2 * (((8 : ℝ) - 1) + (s : ℝ) * 15) = _
      push_cast; ring
    have hstrict_t :
        heightAuxObj (fun i : Fin (s + 1) ↦ (n i : ℝ)) < (1 / 3 : ℝ) * (t : ℝ) ^ 3 := by
      rw [hsum_val, ht_eq]; push_cast
      have : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs2
      nlinarith [sq_nonneg (s : ℝ)]
    refine ⟨s + 1, by omega, n, hn2, hprod, ⟨0, by omega⟩, ⟨1, by omega⟩, by simp [n], ?_⟩
    intro mCommon β hm hβ hcomm
    exact lt_of_lt_of_le hstrict_t
      (mul_le_mul_of_nonneg_left (hcommon_lb mCommon β hm hβ hcomm) (by positivity))

/-- For prime $t \ge 11$, $\overline{K} = 2^t$, $N \ge 1$, $a < b$, $\varepsilon > 0$, and
$x \in [a, b)^N$, an equal-budget `treeCDFMechanism` with unequal integer branching factors
($n_i \ge 2$) achieves expected squared $\ell_2$-error strictly below $\frac{1}{3}$ of every
equal-budget common-branching mechanism with $\beta \ge 2$. -/
theorem exists_nonCommon_lt_one_third_common {t N : ℕ} (ht : t.Prime) (ht11 : 11 ≤ t)
    (hN : 0 < N) {a b εTotal : ℝ} (hab : a < b) (hε : 0 < εTotal)
    {x : Fin N → ℝ} (hx : InInterval a b x) :
    ∃ (mBar : ℕ) (_ : 2 ≤ mBar) (n : Fin mBar → ℕ) (_ : ∀ i, 2 ≤ n i)
      (hProd : ∏ i, n i = 2 ^ t) (i₁ i₂ : Fin mBar),
      n i₁ ≠ n i₂ ∧
      ∀ (mCommon β : ℕ) (_ : 1 ≤ mCommon) (_ : 2 ≤ β)
        (hCommon : ∏ _ : Fin mCommon, β = 2 ^ t),
        sqL2Error
          (treeCDFMechanism a b mBar n hProd (fun _ ↦ εTotal / (mBar : ℝ)))
          (approxCDF a b (2 ^ t)) x <
        (1 / 3 : ℝ) * sqL2Error
          (treeCDFMechanism a b mCommon (fun _ ↦ β) hCommon
            (fun _ ↦ εTotal / (mCommon : ℝ)))
          (approxCDF a b (2 ^ t)) x := by
  obtain ⟨mBar, hm2, n, hn2, hProd, i₁, i₂, hne, hbound⟩ :=
    exists_nonCommon_heightAuxObj_lt_one_third_common ht ht11
  refine ⟨mBar, hm2, n, hn2, hProd, i₁, i₂, hne, ?_⟩
  intro mCommon β hmCommon hβ hCommon
  rw [sqL2Error_treeCDFMechanism_equalBudget_eq (by omega) hab n
      (fun i ↦ by have := hn2 i; omega) hProd hε hN hx,
    sqL2Error_treeCDFMechanism_equalBudget_eq hmCommon hab (fun _ ↦ β)
      (fun _ ↦ by omega) hCommon hε hN hx]
  have hc_pos : 0 < 4 * ((2 ^ t : ℕ) : ℝ) / ((N : ℝ) ^ 2 * εTotal ^ 2) := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    positivity
  have hlt := mul_lt_mul_of_pos_left (hbound mCommon β hmCommon hβ hCommon) hc_pos
  linarith

end NonCommonBranching

end Papers.arxiv_2409_18573
