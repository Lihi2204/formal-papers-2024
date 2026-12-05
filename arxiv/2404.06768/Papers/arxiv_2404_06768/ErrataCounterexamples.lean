module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wajid M. Shaikh, Rupali S. Jain, B.
   Surendranath Reddy, Bhagyashri S. Patil, Sahar M. A. Maqbol, "A new approach to construct
   minimal linear codes over $\mathbb{F}_{3}$", arXiv:2404.06768 (v1),
   https://arxiv.org/abs/2404.06768. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06768.CharacteristicFunctionCode
public import Papers.arxiv_2404_06768.Preliminaries
public import Papers.arxiv_2404_06768.TernaryFunctionCode

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexamples for Compiled-Source Discrepancies in arXiv:2404.06768v1

This module provides compiling Lean 4 counterexamples on genuine coding-theoretic carriers
(satisfying all standing hypotheses of the paper) for the mathematical discrepancies in
`construnction_of_codes_over_Ternary_functions.tex`
(`arXiv:2404.06768v1`):

1. **Covering-relation orientation (`erratum_lemma_2_5_orientation`)**:
   In Section 2, Definition 2.2 defines $w_2 \preceq w_1$ to mean
   $\mathrm{Supp}(w_1) \subseteq \mathrm{Supp}(w_2)$, whereas Lemma 2.5 writes
   $w_1 \preceq w_2$ on the left-hand side of the weight-sum identity
   $\sum_{c \in \mathbb{F}_q^*} \mathrm{wt}(w_2 + c w_1) =
   (q - 1)\mathrm{wt}(w_2) - \mathrm{wt}(w_1)$.
   On $\mathbb{F}_3^2$, $w_1 = (1, 0)$ and $w_2 = (1, 1)$ satisfy
   $\mathrm{Supp}(w_1) \subseteq \mathrm{Supp}(w_2)$ and the weight-sum identity, whereas
   $\mathrm{Supp}(w_2) \subseteq \mathrm{Supp}(w_1)$ fails.
2. **Omitted $f(0) = 0$ hypothesis and $\alpha = 0$ zero-word weight
   (`erratum_thm_2_6_missing_zero`, `erratum_thm_2_6_alpha_zero_weight`)**:
   In Section 2, Theorem 2.6 assumes only $f(x) \neq w \cdot x$ for all
   $w \in \mathbb{F}_3^n$ (omitting $f(0) = 0$) and writes $\{3^n - 3^{n-1} \mid \alpha = 0,\,
   w \in \mathbb{F}_3^n\}$ for the $\alpha = 0$ branch. For $f = \mathbf{1}_{\{0\}}$ on
   $\mathbb{F}_3^2$ (`originIndicatorTwo`), $f(x) \neq w \cdot x$ for all $w \in \mathbb{F}_3^2$,
   yet $\dim \mathscr{C}_f = 2 \neq 3$ and weight $1$ (predicted at $(\alpha, w) = (\pm 1, 0)$)
   has multiplicity $0$. Even when $f(0) = 0$, $(\alpha, w) = (0, 0)$ yields the zero codeword of
   weight $0 \neq 3^n - 3^{n-1}$.
3. **Omitted $f(0) = 0$ hypothesis in the Walsh minimality criterion
   (`erratum_thm_2_7_missing_zero`)**:
   In Section 2, Theorem 2.7 likewise omits $f(0) = 0$. For `originIndicatorTwo`
   on $\mathbb{F}_3^2$, $\mathscr{C}_f$ is a $1$-minimal $[8, 2]_3$ code (failing dimension
   $n + 1 = 3$), and the pairwise distinct triple $w_1 = (0, 0)$, $w_2 = (1, 0)$, $w_3 = (2, 0)$
   with $w_1 + w_2 + w_3 = 0$ satisfies
   $\mathrm{Re}(\widehat{f}(w_1)) + \mathrm{Re}(\widehat{f}(w_2)) - 2\mathrm{Re}(\widehat{f}(w_3))
   = 9 = 3^2$, falsifying the equivalence even if dimension is disregarded.
4. **Transposed multiplicities in Tables 1 and 2 (`erratum_table2_multiplicities`,
   `erratum_table1_multiplicities`)**:
   Instantiating both constructions on the Desarguesian $2$-spread in $\mathbb{F}_3^4$ at
   $(n, t, s) = (4, 2, 1)$ verifies that the multiplicities of the two nontrivial weights
   $3^n - 3^{n-1} - \delta$ and $3^n - 3^{n-1} + 3^t - \delta$ ($\delta = 2s$ in Table 2 of
   Theorem 3.3 / `\label{3.1}`; $\delta = s$ in Table 1 of Theorem 4.1 / `\label{2.1}`) are
   transposed in the source tables.
5. **Code length $2^n - 1$ vs. $3^n - 1$ (`erratum_code_length_two_pow`)**:
   The final minimality theorems of Sections 3 and 4 state that $\mathscr{C}_f$ is a
   $[2^n - 1, n + 1]$ minimal linear code over $\mathbb{F}_3$, whereas the evaluation code is
   defined on $\mathbb{F}_3^n \setminus \{0\}$ of length $3^n - 1 \neq 2^n - 1$ ($728 \neq 63$ at
   $n = 6$).

## Main declarations

* `Papers.arxiv_2404_06768.erratum_lemma_2_5_orientation`
* `Papers.arxiv_2404_06768.originIndicatorTwo`
* `Papers.arxiv_2404_06768.erratum_thm_2_6_missing_zero`
* `Papers.arxiv_2404_06768.erratum_thm_2_6_alpha_zero_weight`
* `Papers.arxiv_2404_06768.erratum_thm_2_7_missing_zero`
* `Papers.arxiv_2404_06768.desarguesianSpreadTwoFour`
* `Papers.arxiv_2404_06768.erratum_table2_multiplicities`
* `Papers.arxiv_2404_06768.erratum_table1_multiplicities`
* `Papers.arxiv_2404_06768.erratum_code_length_two_pow`

## Source correspondence

* `construnction_of_codes_over_Ternary_functions.tex`
  (`arXiv:2404.06768v1`):
  * Section 2, Definition 2.2 (line 92) and Lemma 2.5 (`\label{1.1}`, line 105):
    `erratum_lemma_2_5_orientation`.
  * Section 2, Theorem 2.6 (`\label{1.2}`, lines 110–116):
    `erratum_thm_2_6_missing_zero`, `erratum_thm_2_6_alpha_zero_weight`.
  * Section 2, Theorem 2.7 (`\label{1.3}`, lines 117–127):
    `erratum_thm_2_7_missing_zero`.
  * Section 3, Theorem 3.3 (`\label{3.1}`, Table 2, lines 174–175):
    `erratum_table2_multiplicities`.
  * Section 4, Theorem 4.1 (`\label{2.1}`, Table 1, lines 361–362):
    `erratum_table1_multiplicities`.
  * Section 3, unlabelled Theorem (line 322) and Section 4, unlabelled Theorem (line 503):
    `erratum_code_length_two_pow`.

## Formalization Notes

See `README.md#formalization-notes` for the complete list of compiled-source discrepancies
and repaired statements.
-/

@[expose] public section

namespace Papers.arxiv_2404_06768

/-! ### 1. Covering-Relation Orientation -/

/-- Counterexample to the reversed covering-relation symbol orientation: on $\mathbb{F}_3^2$,
$w_1 = (1, 0)$ and $w_2 = (1, 1)$ satisfy $\mathrm{supp}(w_1) \subseteq \mathrm{supp}(w_2)$
(`TauCeti.CoversWord w₂ w₁`) and the covering-weight sum identity, while
$\mathrm{supp}(w_2) \subseteq \mathrm{supp}(w_1)$ (`TauCeti.CoversWord w₁ w₂`) is false. -/
theorem erratum_lemma_2_5_orientation :
    let w₁ : Fin 2 → ZMod 3 := ![1, 0]
    let w₂ : Fin 2 → ZMod 3 := ![1, 1]
    TauCeti.CoversWord w₂ w₁ ∧
      (∑ c : (ZMod 3)ˣ, hammingNorm (w₂ + (c : ZMod 3) • w₁) =
        (Fintype.card (ZMod 3) - 1) * hammingNorm w₂ - hammingNorm w₁) ∧
      ¬ TauCeti.CoversWord w₁ w₂ := by
  dsimp only
  open PaperLib.InformationTheory.Coding in
  have hcov : TauCeti.CoversWord (![1, 1] : Fin 2 → ZMod 3) ![1, 0] := by
    rw [coversWord_iff]
    intro i hi
    fin_cases i <;> simp at hi ⊢
  have hsum := (coversWord_weight_sum (![1, 0] : Fin 2 → ZMod 3) ![1, 1]).mp hcov
  open PaperLib.InformationTheory.Coding in
  have hnot : ¬ TauCeti.CoversWord (![1, 0] : Fin 2 → ZMod 3) ![1, 1] := by
    rw [coversWord_iff]
    intro hsub
    have h1 : (1 : Fin 2) ∈ wordSupport (![1, 1] : Fin 2 → ZMod 3) := by simp
    have h1' := hsub h1
    simp at h1'
  exact ⟨hcov, hsum, hnot⟩

/-! ### 2. Omitted $f(0) = 0$ Normalization and $\alpha = 0$ Zero-Word Weight -/

/-- Indicator function $\mathbf{1}_{\{0\}} : \mathbb{F}_3^2 \to \mathbb{F}_3$ taking value $1$ at
$0$ and $0$ on all nonzero vectors. -/
def originIndicatorTwo (x : Fin 2 → ZMod 3) : ZMod 3 :=
  if x = 0 then 1 else 0

/-- `originIndicatorTwo` is not a linear functional $x \mapsto w \cdot x$ on $\mathbb{F}_3^2$. -/
theorem originIndicatorTwo_not_linear :
    ∀ w : Fin 2 → ZMod 3, originIndicatorTwo ≠ fun x ↦ w ⬝ᵥ x := by
  intro w h
  have h0 := congrFun h 0
  simp [originIndicatorTwo] at h0

private noncomputable def dualSimplexTwoMap :
    (Fin 2 → ZMod 3) →ₗ[ZMod 3] ({x : Fin 2 → ZMod 3 // x ≠ 0} → ZMod 3) where
  toFun w x := w ⬝ᵥ x.1
  map_add' w₁ w₂ := by
    ext x
    simp [add_dotProduct]
  map_smul' c w := by
    ext x
    simp [smul_dotProduct]

private lemma dualSimplexTwoMap_injective : Function.Injective dualSimplexTwoMap := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro w hw
  rw [LinearMap.mem_ker] at hw
  ext i
  have hi_ne : (Pi.single i (1 : ZMod 3) : Fin 2 → ZMod 3) ≠ 0 := by
    intro h0
    have := congrFun h0 i
    simp at this
  have hval := congrFun hw ⟨Pi.single i 1, hi_ne⟩
  fin_cases i <;> simpa [dualSimplexTwoMap] using hval

private lemma genericEvalCode_originIndicatorTwo_eq :
    TauCeti.genericEvalCode (ZMod 3) 2 originIndicatorTwo =
      LinearMap.range dualSimplexTwoMap := by
  ext c
  rw [TauCeti.mem_genericEvalCode_iff, LinearMap.mem_range]
  constructor
  · rintro ⟨α, w, rfl⟩
    refine ⟨w, ?_⟩
    ext ⟨x, hx⟩
    simp [dualSimplexTwoMap, originIndicatorTwo, hx]
  · rintro ⟨w, rfl⟩
    refine ⟨0, w, ?_⟩
    ext ⟨x, hx⟩
    simp [dualSimplexTwoMap]

private lemma hammingNorm_dualSimplexTwoMap {w : Fin 2 → ZMod 3} (hw : w ≠ 0) :
    hammingNorm (dualSimplexTwoMap w) = 6 := by
  have heq : dualSimplexTwoMap w =
      TauCeti.genericEvalMap (ZMod 3) 2 (fun _ ↦ 0) (0, w) := by
    ext ⟨x, hx⟩
    simp [dualSimplexTwoMap]
  rw [heq, TauCeti.hammingNorm_genericEvalMap_zero_left (by decide : 1 ≤ 2) (fun _ ↦ 0) hw]
  norm_num

/-- Counterexample to the dimension and weight-distribution formulas without $f(0) = 0$:
for `originIndicatorTwo` on $\mathbb{F}_3^2$, $f(x) \neq w \cdot x$ for all $w \in \mathbb{F}_3^2$,
yet $\dim_{\mathbb{F}_3} \mathscr{C}_f = 2 \neq 3$ and weight $1$ has multiplicity $0$ (whereas
the unnormalized Walsh formula at $(\alpha, w) = (\pm 1, 0)$ predicts weight $1$). -/
theorem erratum_thm_2_6_missing_zero :
    (∀ w : Fin 2 → ZMod 3, originIndicatorTwo ≠ fun x ↦ w ⬝ᵥ x) ∧
      Module.finrank (ZMod 3) (TauCeti.genericEvalCode (ZMod 3) 2 originIndicatorTwo) ≠ 2 + 1 ∧
      Set.weightDistribution
        (TauCeti.genericEvalCode (ZMod 3) 2 originIndicatorTwo :
          Set ({x : Fin 2 → ZMod 3 // x ≠ 0} → ZMod 3)) 1 = 0 := by
  refine ⟨originIndicatorTwo_not_linear, ?_, ?_⟩
  · rw [genericEvalCode_originIndicatorTwo_eq,
      LinearMap.finrank_range_of_inj dualSimplexTwoMap_injective,
      Module.finrank_fin_fun]
    omega
  · rw [Set.weightDistribution_def, Nat.card_eq_zero]
    left
    refine ⟨fun ⟨c, hc, hwt⟩ ↦ ?_⟩
    rw [SetLike.mem_coe, genericEvalCode_originIndicatorTwo_eq, LinearMap.mem_range] at hc
    obtain ⟨w, rfl⟩ := hc
    by_cases hw : w = 0
    · subst hw
      have h0 : dualSimplexTwoMap 0 = 0 := map_zero _
      rw [h0, hammingNorm_zero] at hwt
      omega
    · rw [hammingNorm_dualSimplexTwoMap hw] at hwt
      omega

/-- Counterexample for the $\alpha = 0$ weight multiset at $w = 0$: for every $n \ge 1$ and
every $f : \mathbb{F}_3^n \to \mathbb{F}_3$ with $f(0) = 0$, the codeword at $(\alpha, w) = (0, 0)$
has Hamming weight $0 \neq 3^n - 3^{n-1}$. -/
theorem erratum_thm_2_6_alpha_zero_weight {n : ℕ} (hn : 1 ≤ n)
    (f : (Fin n → ZMod 3) → ZMod 3) :
    hammingNorm (TauCeti.genericEvalMap (ZMod 3) n f (0, 0)) = 0 ∧
      hammingNorm (TauCeti.genericEvalMap (ZMod 3) n f (0, 0)) ≠ 3 ^ n - 3 ^ (n - 1) := by
  have h0 : TauCeti.genericEvalMap (ZMod 3) n f (0, 0) = 0 := map_zero _
  rw [h0, hammingNorm_zero]
  refine ⟨rfl, ?_⟩
  have hpow : 3 ^ (n - 1) < 3 ^ n :=
    Nat.pow_lt_pow_right (by decide : 1 < 3) (by omega)
  omega

private lemma ternaryWalsh_originIndicatorTwo {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    (w : Fin 2 → ZMod 3) :
    TauCeti.ternaryWalsh ζ originIndicatorTwo w =
      (ζ - 1) + if -w = 0 then (3 ^ 2 : ℂ) else 0 := by
  rw [TauCeti.ternaryWalsh_def,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 2 → ZMod 3))]
  have h0 : ζ ^ (originIndicatorTwo 0 - w ⬝ᵥ (0 : Fin 2 → ZMod 3)).val = ζ := by
    simp [originIndicatorTwo, ZMod.val_one]
  have herase :
      (∑ x ∈ (Finset.univ : Finset (Fin 2 → ZMod 3)).erase 0,
        ζ ^ (originIndicatorTwo x - w ⬝ᵥ x).val) =
      (∑ x : Fin 2 → ZMod 3, ζ ^ ((-w) ⬝ᵥ x).val) - 1 := by
    have hfull := Finset.add_sum_erase (Finset.univ : Finset (Fin 2 → ZMod 3))
      (fun x ↦ ζ ^ ((-w) ⬝ᵥ x).val) (Finset.mem_univ (0 : Fin 2 → ZMod 3))
    have h0' : ζ ^ ((-w) ⬝ᵥ (0 : Fin 2 → ZMod 3)).val = 1 := by simp
    have hcongr :
        (∑ x ∈ (Finset.univ : Finset (Fin 2 → ZMod 3)).erase 0,
          ζ ^ (originIndicatorTwo x - w ⬝ᵥ x).val) =
        ∑ x ∈ (Finset.univ : Finset (Fin 2 → ZMod 3)).erase 0,
          ζ ^ ((-w) ⬝ᵥ x).val := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
      simp [originIndicatorTwo, hx0, sub_eq_add_neg, neg_dotProduct]
    rw [hcongr]
    linear_combination hfull - h0'
  rw [h0, herase, TauCeti.sum_pow_val_dotProduct hζ (-w)]
  ring

/-- Counterexample to the ternary Walsh minimality criterion without $f(0) = 0$: for
`originIndicatorTwo` on $\mathbb{F}_3^2$, $f(x) \neq w \cdot x$ for all $w \in \mathbb{F}_3^2$
and $\mathscr{C}_f$ is a $1$-minimal linear code (of dimension $2 \neq 3$), yet the pairwise
distinct triple $w_1 = (0, 0)$, $w_2 = (1, 0)$, $w_3 = (2, 0)$ with $w_1 + w_2 + w_3 = 0$
satisfies $\mathrm{Re}(\widehat{f}(w_1)) + \mathrm{Re}(\widehat{f}(w_2)) -
2\,\mathrm{Re}(\widehat{f}(w_3)) = 3^2$. -/
theorem erratum_thm_2_7_missing_zero :
    let ζ : ℂ := ZMod.stdAddChar (N := 3) 1
    let w₁ : Fin 2 → ZMod 3 := ![0, 0]
    let w₂ : Fin 2 → ZMod 3 := ![1, 0]
    let w₃ : Fin 2 → ZMod 3 := ![2, 0]
    (∀ w : Fin 2 → ZMod 3, originIndicatorTwo ≠ fun x ↦ w ⬝ᵥ x) ∧
      (TauCeti.genericEvalCode (ZMod 3) 2 originIndicatorTwo).IsMinimalCode 1 ∧
      Module.finrank (ZMod 3) (TauCeti.genericEvalCode (ZMod 3) 2 originIndicatorTwo) ≠ 2 + 1 ∧
      w₁ ≠ w₂ ∧ w₁ ≠ w₃ ∧ w₂ ≠ w₃ ∧ w₁ + w₂ + w₃ = 0 ∧
      (TauCeti.ternaryWalsh ζ originIndicatorTwo w₁).re +
        (TauCeti.ternaryWalsh ζ originIndicatorTwo w₂).re -
        2 * (TauCeti.ternaryWalsh ζ originIndicatorTwo w₃).re = (3 ^ 2 : ℝ) := by
  dsimp only
  let ζ : ℂ := ZMod.stdAddChar (N := 3) 1
  have hζ : IsPrimitiveRoot ζ 3 := TauCeti.isPrimitiveRoot_stdAddChar_one_three
  have hreζ : ζ.re = -1 / 2 := TauCeti.re_eq_neg_half hζ
  have hmin : (TauCeti.genericEvalCode (ZMod 3) 2 originIndicatorTwo).IsMinimalCode 1 := by
    rw [TauCeti.LinearCode.isMinimalCode_one_iff_forall_coversWord]
    intro c₂ hc₂ hc₂_ne c₁ hc₁ hc₁_ne hcov
    rw [genericEvalCode_originIndicatorTwo_eq, LinearMap.mem_range] at hc₁ hc₂
    obtain ⟨u₁, rfl⟩ := hc₁
    obtain ⟨u₂, rfl⟩ := hc₂
    have hu₁ : u₁ ≠ 0 := fun h ↦ hc₁_ne (by simp [h])
    have hu₂ : u₂ ≠ 0 := fun h ↦ hc₂_ne (by simp [h])
    open PaperLib.InformationTheory.Coding in
    have hsupp_eq : wordSupport (dualSimplexTwoMap u₁) =
        wordSupport (dualSimplexTwoMap u₂) := by
      apply Finset.eq_of_subset_of_card_le hcov
      rw [card_wordSupport, card_wordSupport,
        hammingNorm_dualSimplexTwoMap hu₁, hammingNorm_dualSimplexTwoMap hu₂]
    open PaperLib.InformationTheory.Coding in
    obtain ⟨i₀, hi₀⟩ : (wordSupport (dualSimplexTwoMap u₁)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      apply hc₁_ne
      rw [← hammingNorm_eq_zero, ← card_wordSupport, hemp, Finset.card_empty]
    have h1_ne : dualSimplexTwoMap u₁ i₀ ≠ 0 :=
      PaperLib.InformationTheory.Coding.mem_wordSupport.mp hi₀
    have h2_ne : dualSimplexTwoMap u₂ i₀ ≠ 0 :=
      PaperLib.InformationTheory.Coding.mem_wordSupport.mp (hsupp_eq ▸ hi₀)
    let a : (ZMod 3)ˣ := Units.mk0 (dualSimplexTwoMap u₁ i₀ * (dualSimplexTwoMap u₂ i₀)⁻¹)
      (mul_ne_zero h1_ne (inv_ne_zero h2_ne))
    refine ⟨a, ?_⟩
    by_contra hdiff
    have hsub_ne : u₁ - (a : ZMod 3) • u₂ ≠ 0 := by
      intro h0
      apply hdiff
      have hmap : dualSimplexTwoMap (u₁ - (a : ZMod 3) • u₂) = 0 := by
        rw [h0, map_zero]
      rw [map_sub, map_smul] at hmap
      exact sub_eq_zero.mp hmap
    have hnorm6 : hammingNorm (dualSimplexTwoMap (u₁ - (a : ZMod 3) • u₂)) = 6 :=
      hammingNorm_dualSimplexTwoMap hsub_ne
    open PaperLib.InformationTheory.Coding in
    have hsub_supp : wordSupport (dualSimplexTwoMap (u₁ - (a : ZMod 3) • u₂)) ⊆
        (wordSupport (dualSimplexTwoMap u₂)).erase i₀ := by
      intro j hj
      rw [Finset.mem_erase]
      refine ⟨?_, ?_⟩
      · intro hji₀
        subst hji₀
        have hj0 := mem_wordSupport.mp hj
        simp only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, a,
          Units.val_mk0, inv_mul_cancel_right₀ h2_ne, sub_self] at hj0
        exact hj0 rfl
      · have hj0 := mem_wordSupport.mp hj
        simp only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hj0
        by_contra hnot2
        have h2z : dualSimplexTwoMap u₂ j = 0 :=
          not_not.mp (mt mem_wordSupport.mpr hnot2)
        have h1z : dualSimplexTwoMap u₁ j = 0 :=
          not_not.mp (mt mem_wordSupport.mpr (hsupp_eq.symm ▸ hnot2))
        simp [h1z, h2z] at hj0
    have hcard_le := Finset.card_le_card hsub_supp
    rw [Finset.card_erase_of_mem (hsupp_eq ▸ hi₀),
      PaperLib.InformationTheory.Coding.card_wordSupport,
      PaperLib.InformationTheory.Coding.card_wordSupport, hnorm6,
      hammingNorm_dualSimplexTwoMap hu₂] at hcard_le
    omega
  have h12 : (![0, 0] : Fin 2 → ZMod 3) ≠ ![1, 0] := by decide
  have h13 : (![0, 0] : Fin 2 → ZMod 3) ≠ ![2, 0] := by decide
  have h23 : (![1, 0] : Fin 2 → ZMod 3) ≠ ![2, 0] := by decide
  have hsum : (![0, 0] : Fin 2 → ZMod 3) + ![1, 0] + ![2, 0] = 0 := by decide
  have hw1 : (TauCeti.ternaryWalsh ζ originIndicatorTwo ![0, 0]).re = 15 / 2 := by
    rw [ternaryWalsh_originIndicatorTwo hζ]
    have h0 : -(![0, 0] : Fin 2 → ZMod 3) = 0 := by decide
    simp only [h0, ↓reduceIte, Complex.add_re, Complex.sub_re, Complex.one_re, hreζ]
    norm_num
  have hw2 : (TauCeti.ternaryWalsh ζ originIndicatorTwo ![1, 0]).re = -3 / 2 := by
    rw [ternaryWalsh_originIndicatorTwo hζ]
    have hne : -(![1, 0] : Fin 2 → ZMod 3) ≠ 0 := by decide
    simp only [hne, ↓reduceIte, add_zero, Complex.sub_re, Complex.one_re, hreζ]
    norm_num
  have hw3 : (TauCeti.ternaryWalsh ζ originIndicatorTwo ![2, 0]).re = -3 / 2 := by
    rw [ternaryWalsh_originIndicatorTwo hζ]
    have hne : -(![2, 0] : Fin 2 → ZMod 3) ≠ 0 := by decide
    simp only [hne, ↓reduceIte, add_zero, Complex.sub_re, Complex.one_re, hreζ]
    norm_num
  refine ⟨originIndicatorTwo_not_linear, hmin, erratum_thm_2_6_missing_zero.2.1,
    h12, h13, h23, hsum, ?_⟩
  rw [hw1, hw2, hw3]
  norm_num

/-! ### 3. Transposed Weight Multiplicities and Code Length $3^n - 1$ vs. $2^n - 1$ -/

/-- The Desarguesian $2$-spread in $\mathbb{F}_3^4$, consisting of $3^2 + 1 = 10$ pairwise
disjoint $2$-dimensional subspaces. -/
noncomputable def desarguesianSpreadTwoFour :
    Fin 10 → Submodule (ZMod 3) (Fin 4 → ZMod 3) :=
  fun i ↦ SubspaceCode.desarguesianSpread (ZMod 3) (by decide : 1 ≤ 2)
    (finCongr (by rw [ZMod.card]; norm_num) i)

/-- Counterexample to the transposed multiplicities in Table 2 (Section 3): for the
Desarguesian $2$-spread in $\mathbb{F}_3^4$ with $(n, t, s) = (4, 2, 1)$, weight
$3^4 - 3^3 - 2 = 52$ has multiplicity $128 \neq 32$, whereas weight
$3^4 - 3^3 + 3^2 - 2 = 61$ has multiplicity $32 \neq 128$. -/
theorem erratum_table2_multiplicities :
    let idx : Fin (2 * 1) → Fin 10 := Fin.castLE (by decide : 2 * 1 ≤ 10)
    let C := TauCeti.genericEvalCode (ZMod 3) 4
      (ternarySpreadFun desarguesianSpreadTwoFour idx)
    Set.weightDistribution (C : Set ({x : Fin 4 → ZMod 3 // x ≠ 0} → ZMod 3))
        (3 ^ 4 - 3 ^ (4 - 1) - 2 * 1) = 128 ∧
      128 ≠ 4 * 1 * (3 ^ 2 - 1) ∧
      Set.weightDistribution (C : Set ({x : Fin 4 → ZMod 3 // x ≠ 0} → ZMod 3))
        (3 ^ 4 - 3 ^ (4 - 1) + 3 ^ 2 - 2 * 1) = 32 ∧
      32 ≠ 2 * (3 ^ 2 + 1 - 2 * 1) * (3 ^ 2 - 1) := by
  dsimp only
  have hW : SubspaceCode.IsPartialSpreadFamily 2 desarguesianSpreadTwoFour :=
    (SubspaceCode.isPartialSpreadFamily_desarguesianSpread (ZMod 3)
      (by decide : 1 ≤ 2)).comp_injective
      (finCongr (by rw [ZMod.card]; norm_num)).injective
  have hidx : Function.Injective (Fin.castLE (by decide : 2 * 1 ≤ 10)) :=
    Fin.castLE_injective _
  have hwd52 := ternarySpreadCode_weightDistribution (n := 4) (t := 2) (s := 1)
    rfl (by decide) (by decide) hW hidx (3 ^ 4 - 3 ^ (4 - 1) - 2 * 1)
  have hwd61 := ternarySpreadCode_weightDistribution (n := 4) (t := 2) (s := 1)
    rfl (by decide) (by decide) hW hidx (3 ^ 4 - 3 ^ (4 - 1) + 3 ^ 2 - 2 * 1)
  norm_num at hwd52 hwd61
  exact ⟨hwd52, by decide, hwd61, by decide⟩

/-- Counterexample to the transposed multiplicities in Table 1 (Section 4): for the
Desarguesian $2$-spread in $\mathbb{F}_3^4$ with $(n, t, s) = (4, 2, 1)$, weight
$3^4 - 3^3 - 1 = 53$ has multiplicity $144 \neq 16$, whereas weight
$3^4 - 3^3 + 3^2 - 1 = 62$ has multiplicity $16 \neq 144$. -/
theorem erratum_table1_multiplicities :
    let idx : Fin 1 → Fin 10 := Fin.castLE (by decide : 1 ≤ 10)
    let C := TauCeti.genericEvalCode (ZMod 3) 4
      (charSpreadFun desarguesianSpreadTwoFour idx)
    Set.weightDistribution (C : Set ({x : Fin 4 → ZMod 3 // x ≠ 0} → ZMod 3))
        (3 ^ 4 - 3 ^ (4 - 1) - 1) = 144 ∧
      144 ≠ 2 * 1 * (3 ^ 2 - 1) ∧
      Set.weightDistribution (C : Set ({x : Fin 4 → ZMod 3 // x ≠ 0} → ZMod 3))
        (3 ^ 4 - 3 ^ (4 - 1) + 3 ^ 2 - 1) = 16 ∧
      16 ≠ 2 * (3 ^ 2 + 1 - 1) * (3 ^ 2 - 1) := by
  dsimp only
  have hW : SubspaceCode.IsPartialSpreadFamily 2 desarguesianSpreadTwoFour :=
    (SubspaceCode.isPartialSpreadFamily_desarguesianSpread (ZMod 3)
      (by decide : 1 ≤ 2)).comp_injective
      (finCongr (by rw [ZMod.card]; norm_num)).injective
  have hidx : Function.Injective (Fin.castLE (by decide : 1 ≤ 10)) :=
    Fin.castLE_injective _
  have hwd53 := charSpreadCode_weightDistribution (n := 4) (t := 2) (s := 1)
    rfl (by decide) (by decide) hW hidx (3 ^ 4 - 3 ^ (4 - 1) - 1)
  have hwd62 := charSpreadCode_weightDistribution (n := 4) (t := 2) (s := 1)
    rfl (by decide) (by decide) hW hidx (3 ^ 4 - 3 ^ (4 - 1) + 3 ^ 2 - 1)
  norm_num at hwd53 hwd62
  exact ⟨hwd53, by decide, hwd62, by decide⟩

/-- Counterexample to the $[2^n - 1, n + 1]$ code length stated in the final minimality theorems:
for every $n \ge 1$, the punctured ambient space $\mathbb{F}_3^n \setminus \{0\}$ has
cardinality $3^n - 1 \neq 2^n - 1$ ($728 \neq 63$ at $n = 6$). -/
theorem erratum_code_length_two_pow {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card {x : Fin n → ZMod 3 // x ≠ 0} = 3 ^ n - 1 ∧
      Fintype.card {x : Fin n → ZMod 3 // x ≠ 0} ≠ 2 ^ n - 1 ∧
      Fintype.card {x : Fin 6 → ZMod 3 // x ≠ 0} = 728 ∧
      (728 : ℕ) ≠ 2 ^ 6 - 1 := by
  refine ⟨genericEvalCode_length n, ?_, genericEvalCode_length 6, by decide⟩
  rw [genericEvalCode_length n]
  have hlt : 2 ^ n < 3 ^ n := Nat.pow_lt_pow_left (by decide : 2 < 3) (by omega)
  have h2 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
  omega

end Papers.arxiv_2404_06768
