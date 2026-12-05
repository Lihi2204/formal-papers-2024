module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Carmosino, Ronald Fagin, Neil
   Immerman, Phokion Kolaitis, Jonathan Lenchner, Rik Sengupta, "On the Number of Quantifiers
   Needed to Define Boolean Functions", arXiv:2407.00688, https://arxiv.org/abs/2407.00688.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_00688.Strings
public import Papers.arxiv_2407_00688.StringOneVsOneLower
public import Papers.arxiv_2407_00688.StringAllVsAllLower
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Main Theorems (Theorems A and B) on Boolean Function Definability

This module assembles the headline theorems of Section 1 of
*On the Number of Quantifiers Needed to Define Boolean Functions* (`arXiv:2407.00688`):

## Main definitions

- `IsSparseFamily`: families `{f_n}_{n ≥ 1}` of Boolean functions on `n`-bit strings whose
  accepting sets `{w | f_n(w) = true}` have cardinality bounded by a polynomial `c * n^k`.

## Main results

- `theoremA_upper`, `theoremA_lower` (**Theorem A**, `thm-A`): every Boolean function on `n`-bit
  strings is definable with `(1 + ε) n / log₂ n + O_ε(1)` quantifiers (additive term independent
  of `n`), and for all sufficiently large `n` there exist Boolean functions requiring at least
  `n / log₂ n` quantifiers.
- `theoremB_uniform_constant_false`: formal refutation (under standard Lean axioms) of the
  literal claim in Theorem B (`01intro.tex:38-39`) that the `O_ε(1)` additive constant is
  independent of the choice of sparse family `{f_n}` — even among linearly sparse families
  with `|f_n⁻¹(1)| → ∞`.
- `theoremB_upper` (**Theorem B**, repaired Upper Bound): for every `ε > 0` and every sparse
  family `{f_n}`, there is a constant `C` (depending on `ε` and the sparsity bound of `{f_n}`,
  independent of `n`) such that every `f_n` is definable with at most `(1 + ε) log₂ n + C`
  quantifiers.
- `theoremB_lower` (**Theorem B**, Lower Bound): there is a sparse family `{f_n}` (with
  `|f_n⁻¹(1)| = 1`) requiring at least `⌊log₂ n⌋` quantifiers for all `n ≥ 4`, and exact
  `log₂ n` quantifiers whenever `n = 2^k` (`k ≥ 2`).
- `nonvacuity_witness`: joint non-degenerate witness showing the definitions and hypotheses are
  simultaneously satisfiable on nontrivial inputs.
-/

public section

namespace Papers.arxiv_2407_00688

open FirstOrder Language Filter

/-! ### Sparse families of Boolean functions -/

private theorem definesBooleanFunction_iff_separates {n : ℕ} (hn : 1 ≤ n)
    {φ : stringLang.Sentence} {f : Cslib.BooleanFunction n} :
    DefinesBooleanFunction hn φ f ↔
      Separates φ (stringBoardSet hn { w | f w = true })
        (stringBoardSet hn { w | f w = false }) := by
  rw [definesBooleanFunction_iff, separates_iff]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rintro _ ⟨w, hw, rfl⟩; exact (h w).2 hw
    · rintro _ ⟨w, hw, rfl⟩ hsat; have ht := (h w).1 hsat; rw [hw] at ht; cases ht
  · rintro ⟨hT, hF⟩ w
    constructor
    · intro hsat
      cases hf : f w with
      | true => rfl
      | false => exact (hF _ ⟨w, hf, rfl⟩ hsat).elim
    · intro hf; exact hT _ ⟨w, hf, rfl⟩

/-- A family `{f_n}_{n ≥ 1}` of Boolean functions on `n`-bit strings is *sparse* if there exist
constants `c, k : ℕ` such that `|f_n⁻¹(true)| ≤ c * n^k` for all `n ≥ 1` (Section 1). -/
def IsSparseFamily (F : ∀ n : ℕ, 1 ≤ n → Cslib.BooleanFunction n) : Prop :=
  ∃ c k : ℕ, ∀ n (hn : 1 ≤ n), { w : Cslib.BitString n | F n hn w = true }.ncard ≤ c * n ^ k

/-! ### Theorem A (`thm-A`) -/

/-- **Theorem A (Upper Bound, `thm-A`)**: for every `ε > 0`, there exists `C : ℝ` (depending only
on `ε`, independent of `n`) such that every Boolean function `f` on `n`-bit strings (`n ≥ 1`) is
defined by a `τ_string`-sentence with at most `(1 + ε) n / log₂ n + C` quantifiers. -/
theorem theoremA_upper {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ {n : ℕ} (hn : 1 ≤ n) (f : Cslib.BooleanFunction n),
      ∃ φ : stringLang.Sentence,
        DefinesBooleanFunction hn φ f ∧
        (quantifierCount φ : ℝ) ≤ (1 + ε) * ((n : ℝ) / Real.logb 2 n) + C := by
  obtain ⟨C, hC⟩ := all_vs_all_upper hε
  refine ⟨C, fun {n} hn f => ?_⟩
  have hdisj : Disjoint { w : Cslib.BitString n | f w = true }
      { w : Cslib.BitString n | f w = false } :=
    Set.disjoint_left.2 fun w h1 h2 => by
      change f w = true at h1; change f w = false at h2; rw [h1] at h2; cases h2
  obtain ⟨φ, hsep, hle⟩ := hC hn _ _ hdisj
  exact ⟨φ, (definesBooleanFunction_iff_separates hn).2 hsep, hle⟩

/-- **Theorem A (Lower Bound, `thm-A`)**: for all sufficiently large `n`, there exists a Boolean
function `f` on `n`-bit strings such that every `τ_string`-sentence defining `f` has at least
`n / log₂ n` quantifiers. -/
theorem theoremA_lower :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ {n : ℕ} (hn1 : 1 ≤ n), N ≤ n →
      ∃ f : Cslib.BooleanFunction n,
        ∀ φ : stringLang.Sentence,
          DefinesBooleanFunction hn1 φ f →
          (n : ℝ) / Real.logb 2 n ≤ (quantifierCount φ : ℝ) := by
  obtain ⟨N, hN2, hN⟩ := all_vs_all_lower
  refine ⟨N, hN2, fun {n} hn1 hn => ?_⟩
  obtain ⟨S, _, _, hhard⟩ := hN hn1 hn
  classical
  let f : Cslib.BooleanFunction n := fun w => decide (w ∈ S)
  refine ⟨f, fun φ hdef => hhard φ ?_⟩
  have hT : { w : Cslib.BitString n | f w = true } = S := by
    ext w; simp [f]
  have hF : { w : Cslib.BitString n | f w = false } = Sᶜ := by
    ext w; simp [f]
  have hsep := (definesBooleanFunction_iff_separates hn1).1 hdef
  rwa [hT, hF] at hsep

/-! ### Theorem B (`thm-B`): counterexample to family-uniform `C`, repaired upper bound, and
lower bound -/

/-- **Counterexample to the literal family-uniform constant clause of Theorem B**
(`01intro.tex:38-39`): for every `ε > 0` and every proposed constant `C : ℝ` independent of the
sparse family, there exists a sparse family `F` — in fact linearly sparse (`|F_n⁻¹(1)| ≤ c * n`)
with `|F_n⁻¹(1)| → ∞` — and an input length `n₀ ≥ 2` such that `F n₀` cannot be defined by any
`τ_string`-sentence with at most `(1 + ε) log₂ n₀ + C` quantifiers. -/
theorem theoremB_uniform_constant_false {ε : ℝ} (hε : 0 < ε) (C : ℝ) :
    ∃ (F : ∀ n : ℕ, 1 ≤ n → Cslib.BooleanFunction n),
      IsSparseFamily F ∧
      Tendsto (fun n => if h : 1 ≤ n then { w : Cslib.BitString n | F n h w = true }.ncard else 0)
        atTop atTop ∧
      ∃ (n₀ : ℕ) (hn₀ : 2 ≤ n₀),
        ∀ φ : stringLang.Sentence,
          DefinesBooleanFunction (by omega : 1 ≤ n₀) φ (F n₀ (by omega)) →
          (1 + ε) * Real.logb 2 n₀ + C < (quantifierCount φ : ℝ) := by
  obtain ⟨N₁, hN₁2, hlower⟩ := theoremA_lower
  -- Pick `n₀ ≥ max N₁ 8` such that `(1 + ε) log₂ n₀ + C < n₀ / log₂ n₀`.
  have hlo := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).bound
    (show 0 < Real.log 2 / Real.sqrt (2 * (1 + ε)) by positivity)
  have hlo_nat : ∀ᶠ n : ℕ in atTop,
      ‖Real.log (n : ℝ)‖ ≤
        (Real.log 2 / Real.sqrt (2 * (1 + ε))) * ‖(n : ℝ) ^ ((1 : ℝ) / 2)‖ :=
    tendsto_natCast_atTop_atTop.eventually hlo
  have hlog_big : ∀ᶠ n : ℕ in atTop, (2 * (|C| + 1)) / (1 + ε) < Real.logb 2 n := by
    have htend : Tendsto (fun n : ℕ => Real.logb 2 n) atTop atTop := by
      have : (fun n : ℕ => Real.logb 2 n) = fun n : ℕ => Real.log (n : ℝ) / Real.log 2 := by
        funext n; rfl
      rw [this]
      exact (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const
        (Real.log_pos (by norm_num))
    exact htend.eventually (eventually_gt_atTop (2 * (|C| + 1) / (1 + ε)))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
    ((hlo_nat.and hlog_big).and (eventually_ge_atTop (max N₁ 8)))
  let n₀ := N₂
  obtain ⟨⟨hlog_bd, hlog_gt⟩, hn₀_ge⟩ := hN₂ n₀ (le_refl n₀)
  have hn₀_N₁ : N₁ ≤ n₀ := le_trans (le_max_left _ _) hn₀_ge
  have hn₀_8 : 8 ≤ n₀ := le_trans (le_max_right _ _) hn₀_ge
  obtain ⟨g, hg⟩ := hlower (by omega : 1 ≤ n₀) hn₀_N₁
  classical
  let F : ∀ n : ℕ, 1 ≤ n → Cslib.BooleanFunction n := fun n _ =>
    if h : n = n₀ then h ▸ g else fun w => decide (∃ i : Fin n, w = oneAt i)
  have hcard_ne : ∀ n (hn : 1 ≤ n), n ≠ n₀ →
      { w : Cslib.BitString n | F n hn w = true }.ncard = n := by
    intro n hn hne
    have hset : { w : Cslib.BitString n | F n hn w = true } = Set.range (oneAt (n := n)) := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_range, F, hne, ↓reduceDIte, decide_eq_true_eq]
      exact exists_congr fun _ => eq_comm
    rw [hset, Set.ncard_range_of_injective (fun i j h => by
      by_contra hne'; exact oneAt_ne_of_ne hne' h)]
    simp
  refine ⟨F, ?_, ?_, n₀, by omega, ?_⟩
  · -- Linearly sparse: `|F_n⁻¹(true)| ≤ 2^n₀ * n^1` for all `n ≥ 1`.
    refine ⟨2 ^ n₀, 1, fun n hn => ?_⟩
    by_cases hne : n = n₀
    · subst hne
      calc { w : Cslib.BitString n₀ | F n₀ hn w = true }.ncard
          ≤ (Set.univ : Set (Cslib.BitString n₀)).ncard :=
            Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
        _ = 2 ^ n₀ := ncard_univ_bitString n₀
        _ ≤ 2 ^ n₀ * n₀ ^ 1 := by
            rw [pow_one]
            exact Nat.le_mul_of_pos_right _ (by omega)
    · rw [hcard_ne n hn hne, pow_one]
      exact Nat.le_mul_of_pos_left n (Nat.pos_of_ne_zero (by positivity))
  · -- `|F_n⁻¹(true)| → ∞` (equals `n` for all `n > n₀`).
    refine tendsto_atTop_atTop.2 fun b => ⟨max (n₀ + 1) b, fun n hn => ?_⟩
    have hn1 : 1 ≤ n := by omega
    have hne : n ≠ n₀ := by omega
    simp only [hn1, ↓reduceDIte]
    rw [hcard_ne n hn1 hne]
    omega
  · -- Hard instance at `n₀`.
    intro φ hdef
    have hFn0 : F n₀ (by omega) = g := by simp [F]
    rw [hFn0] at hdef
    have hge := hg φ hdef
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogn_pos : 0 < Real.log (n₀ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n₀))
    have hlogb_pos : 0 < Real.logb 2 n₀ := div_pos hlogn_pos hlog2_pos
    have hsq : (Real.logb 2 n₀) ^ 2 ≤ (n₀ : ℝ) / (2 * (1 + ε)) := by
      have h1 : ‖Real.log (n₀ : ℝ)‖ = Real.log (n₀ : ℝ) := Real.norm_of_nonneg hlogn_pos.le
      have h2 : ‖(n₀ : ℝ) ^ ((1 : ℝ) / 2)‖ = (n₀ : ℝ) ^ ((1 : ℝ) / 2) :=
        Real.norm_of_nonneg (by positivity)
      rw [h1, h2] at hlog_bd
      have hdiv : Real.logb 2 n₀ ≤
          (1 / Real.sqrt (2 * (1 + ε))) * (n₀ : ℝ) ^ ((1 : ℝ) / 2) := by
        simp only [Real.logb]
        rw [div_le_iff₀ hlog2_pos]
        calc Real.log (n₀ : ℝ) ≤ (Real.log 2 / Real.sqrt (2 * (1 + ε))) *
              (n₀ : ℝ) ^ ((1 : ℝ) / 2) := hlog_bd
          _ = 1 / Real.sqrt (2 * (1 + ε)) * (n₀ : ℝ) ^ ((1 : ℝ) / 2) * Real.log 2 := by ring
      have hsq' := pow_le_pow_left₀ hlogb_pos.le hdiv 2
      rw [mul_pow, one_div, inv_pow, Real.sq_sqrt (by positivity),
        ← Real.rpow_natCast ((n₀ : ℝ) ^ _), ← Real.rpow_mul (by positivity)] at hsq'
      norm_num at hsq'
      simpa [div_eq_inv_mul] using hsq'
    have h1 : 2 * (1 + ε) * Real.logb 2 n₀ ≤ (n₀ : ℝ) / Real.logb 2 n₀ := by
      rw [le_div_iff₀ hlogb_pos]
      have hmul := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 2 * (1 + ε) by positivity)
      rw [mul_div_cancel₀ _ (by positivity)] at hmul
      linarith
    have h2 : C < (1 + ε) * Real.logb 2 n₀ := by
      have hlt := (div_lt_iff₀ (by positivity : 0 < 1 + ε)).1 hlog_gt
      have hcomm : Real.logb 2 (n₀ : ℝ) * (1 + ε) = (1 + ε) * Real.logb 2 (n₀ : ℝ) := mul_comm _ _
      have hC : C ≤ |C| := le_abs_self C
      have hC0 : 0 ≤ |C| := abs_nonneg C
      linarith
    linarith

/-- **Theorem B (Repaired Upper Bound, `thm-B`)**: for every `ε > 0` and every sparse family
`F = {f_n}_{n ≥ 1}`, there exists a constant `C : ℝ` (depending on `ε` and the polynomial sparsity
bound of `F`, independent of `n`) such that for every `n ≥ 1`, `f_n` is defined by a
`τ_string`-sentence with at most `(1 + ε) log₂ n + C` quantifiers. -/
theorem theoremB_upper {ε : ℝ} (hε : 0 < ε)
    {F : ∀ n : ℕ, 1 ≤ n → Cslib.BooleanFunction n} (hF : IsSparseFamily F) :
    ∃ C : ℝ, ∀ {n : ℕ} (hn : 1 ≤ n),
      ∃ φ : stringLang.Sentence,
        DefinesBooleanFunction hn φ (F n hn) ∧
        (quantifierCount φ : ℝ) ≤ (1 + ε) * Real.logb 2 n + C := by
  obtain ⟨c, k, hck⟩ := hF
  obtain ⟨C, hC⟩ := poly_many_vs_all_general (c := max 1 c) (k := k) (le_max_left _ _) hε
  refine ⟨C, fun {n} hn => ?_⟩
  have hle : { w : Cslib.BitString n | F n hn w = true }.ncard ≤ max 1 c * n ^ k :=
    (hck n hn).trans (Nat.mul_le_mul_right _ (le_max_right _ _))
  obtain ⟨φ, hsep, hqc⟩ := hC hn _ hle
  have hcomp : ({ w : Cslib.BitString n | F n hn w = true })ᶜ =
      { w : Cslib.BitString n | F n hn w = false } := by
    ext w; simp
  rw [hcomp] at hsep
  exact ⟨φ, (definesBooleanFunction_iff_separates hn).2 hsep, hqc⟩

/-- **Theorem B (Lower Bound, `thm-B`)**: there exists a sparse family `F` (with `|F_n⁻¹(1)| = 1`
for all `n ≥ 1`) such that for every `n ≥ 4`, every sentence defining `F n` requires at least
`⌊log₂ n⌋ = Nat.log 2 n` quantifiers — and therefore at least `log₂ n` quantifiers whenever `n`
is a power of two (`n = 2^k`, `k ≥ 2`). -/
theorem theoremB_lower :
    ∃ F : ∀ n : ℕ, 1 ≤ n → Cslib.BooleanFunction n,
      IsSparseFamily F ∧
      (∀ {n : ℕ} (hn : 4 ≤ n) (φ : stringLang.Sentence),
        DefinesBooleanFunction (by omega : 1 ≤ n) φ (F n (by omega)) →
        Nat.log 2 n ≤ quantifierCount φ) ∧
      (∀ {k : ℕ}, 2 ≤ k → ∀ (φ : stringLang.Sentence),
        DefinesBooleanFunction (Nat.one_le_two_pow) φ (F (2 ^ k) Nat.one_le_two_pow) →
        Real.logb 2 ((2 ^ k : ℕ) : ℝ) ≤ (quantifierCount φ : ℝ)) := by
  let F : ∀ n : ℕ, 1 ≤ n → Cslib.BooleanFunction n := fun n hn =>
    if h : 4 ≤ n then fun w => decide (w = oneAt ⟨n / 2 - 1, by omega⟩)
    else fun _ => false
  refine ⟨F, ?_, ?_, ?_⟩
  · refine ⟨1, 0, fun n hn => ?_⟩
    by_cases h4 : 4 ≤ n
    · have hset : { w : Cslib.BitString n | F n hn w = true } =
          {oneAt ⟨n / 2 - 1, by omega⟩} := by
        ext w; simp [F, h4]
      rw [hset, Set.ncard_singleton]; norm_num
    · have hset : { w : Cslib.BitString n | F n hn w = true } = ∅ := by
        ext w; simp [F, h4]
      rw [hset, Set.ncard_empty]; norm_num
  · intro n hn φ hdef
    have h4 : 4 ≤ n := hn
    have hsep : Separates φ {stringBoard (by omega : 1 ≤ n) (oneAt ⟨n / 2 - 1, by omega⟩)}
        {stringBoard (by omega : 1 ≤ n) (oneAt ⟨n / 2, by omega⟩)} := by
      rw [separates_iff]
      have hiff := (definesBooleanFunction_iff (by omega : 1 ≤ n)).1 hdef
      refine ⟨?_, ?_⟩
      · rintro _ rfl
        rw [hiff]
        simp [F, h4]
      · rintro _ rfl hsat
        have ht := (hiff _).1 hsat
        simp only [F, h4, ↓reduceDIte, decide_eq_true_eq] at ht
        exact oneAt_ne_of_ne (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
          ht.symm
    by_contra hlt
    have hqr : Cslib.Logic.FO.quantifierRank φ ≤ Nat.log 2 n - 1 :=
      (quantifierRank_le_quantifierCount φ).trans (by omega)
    have hef := efDuplicatorWins_oneAt_mid hn
    exact hsep.right rfl ((hef.satisfies_iff hqr).1 (hsep.left rfl))
  · intro k hk φ hdef
    have h4 : 4 ≤ 2 ^ k := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    have hsep : Separates φ
        {stringBoard Nat.one_le_two_pow (oneAt (n := 2 ^ k) ⟨2 ^ k / 2 - 1, by omega⟩)}
        {stringBoard Nat.one_le_two_pow (oneAt (n := 2 ^ k) ⟨2 ^ k / 2, by omega⟩)} := by
      rw [separates_iff]
      have hiff := (definesBooleanFunction_iff Nat.one_le_two_pow).1 hdef
      refine ⟨?_, ?_⟩
      · rintro _ rfl; rw [hiff]; simp [F, h4]
      · rintro _ rfl hsat
        have ht := (hiff _).1 hsat
        simp only [F, h4, ↓reduceDIte, decide_eq_true_eq] at ht
        exact oneAt_ne_of_ne (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
          ht.symm
    have hlog_eq : Nat.log 2 (2 ^ k) = k := Nat.log_pow (by norm_num) k
    have hqc : k ≤ quantifierCount φ := by
      by_contra hlt
      have hqr : Cslib.Logic.FO.quantifierRank φ ≤ Nat.log 2 (2 ^ k) - 1 := by
        rw [hlog_eq]
        exact (quantifierRank_le_quantifierCount φ).trans (by omega)
      have hef := efDuplicatorWins_oneAt_mid h4
      exact hsep.right rfl ((hef.satisfies_iff hqr).1 (hsep.left rfl))
    have hreal : Real.logb 2 ((2 ^ k : ℕ) : ℝ) = (k : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    rw [hreal]
    exact_mod_cast hqc

/-! ### Joint non-vacuity witness -/

/-- Joint non-degenerate witness demonstrating that `IsSparseFamily`, `DefinesBooleanFunction`,
`Separates`, `MSGameWins`, and `EFDuplicatorWins` are simultaneously satisfied on concrete
nontrivial instances (`n = 4`). -/
theorem nonvacuity_witness :
    ∃ (F : ∀ n : ℕ, 1 ≤ n → Cslib.BooleanFunction n) (φ : stringLang.Sentence),
      IsSparseFamily F ∧
      DefinesBooleanFunction (by omega : 1 ≤ 4) φ (F 4 (by omega)) ∧
      2 ≤ quantifierCount φ ∧
      MSGameWins stringLang (quantifierCount φ)
        (stringBoardSet (by omega : 1 ≤ 4) { w | F 4 (by omega) w = true })
        (stringBoardSet (by omega : 1 ≤ 4) { w | F 4 (by omega) w = false }) ∧
      EFDuplicatorWins 1
        (stringBoard (by omega : 1 ≤ 4) (oneAt ⟨1, by omega⟩))
        (stringBoard (by omega : 1 ≤ 4) (oneAt ⟨2, by omega⟩)) := by
  obtain ⟨F, hsparse, hlow, _⟩ := theoremB_lower
  obtain ⟨C, hC⟩ := theoremB_upper (ε := 1) (by norm_num) hsparse
  obtain ⟨φ, hdef, _⟩ := hC (by omega : 1 ≤ 4)
  have h2 : 2 ≤ quantifierCount φ := by
    have := hlow (le_refl 4) φ hdef
    have hlog4 : Nat.log 2 4 = 2 := by decide
    omega
  have hms : MSGameWins stringLang (quantifierCount φ)
      (stringBoardSet (by omega : 1 ≤ 4) { w | F 4 (by omega) w = true })
      (stringBoardSet (by omega : 1 ≤ 4) { w | F 4 (by omega) w = false }) :=
    (msGameWins_iff_exists_quantifierCount_le (L := stringLang)).2
      ⟨φ, le_refl _, (definesBooleanFunction_iff_separates (by omega : 1 ≤ 4)).1 hdef⟩
  have hef : EFDuplicatorWins 1
      (stringBoard (by omega : 1 ≤ 4) (oneAt ⟨1, by omega⟩))
      (stringBoard (by omega : 1 ≤ 4) (oneAt ⟨2, by omega⟩)) := by
    simpa [show Nat.log 2 4 - 1 = 1 by decide] using efDuplicatorWins_oneAt_mid (le_refl 4)
  exact ⟨F, φ, hsparse, hdef, h2, hms, hef⟩

end Papers.arxiv_2407_00688
