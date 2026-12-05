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

public import PaperLib.InformationTheory.Coding.WalshCode
public import PaperLib.InformationTheory.Cryptography.SecretSharing.MasseyScheme
public import Mathlib.InformationTheory.Hamming

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith

/-!
# Preliminaries: Minimal Linear Codes and Ternary Walsh Criterion

This module formalizes the coding-theoretic preliminaries from Sections 1 and 2 of Shaikh, Jain,
Reddy, Patil, and Maqbol, *"A new approach to construct minimal linear codes over $\mathbb{F}_{3}$"*
(`arXiv:2404.06768v1`):

1. **Ashikhmin–Barg sufficient condition (`ashikhminBarg`, `ashikhminBarg_fin`)**: for any prime
   $p$ and linear code $\mathcal{C} \le \mathbb{F}_p^\iota$, if
   $\frac{w_{\min}(\mathcal{C})}{w_{\max}(\mathcal{C})} > \frac{p - 1}{p}$, then $\mathcal{C}$ is
   a $1$-minimal linear code (`TauCeti.LinearCode.IsMinimalCode C 1`).
2. **Covering-weight characterization (`coversWord_weight_sum`)**: over any finite field $K$ of
   order $q$, a word $w_2 \in K^n$ covers $w_1 \in K^n$
   ($\mathrm{supp}(w_1) \subseteq \mathrm{supp}(w_2)$, modeled by `TauCeti.CoversWord w₂ w₁`) if
   and only if
   $\sum_{c \in K^\times} \mathrm{wt}(w_2 + c w_1) = (q - 1)\,\mathrm{wt}(w_2) - \mathrm{wt}(w_1)$.
3. **Generic ternary evaluation code $\mathscr{C}_f$ (`genericEvalCode_length`,
   `genericEvalCode_finrank`, `genericEvalCode_weightMultiset`,
   `genericEvalCode_weightDistribution`)**: for $f : \mathbb{F}_3^n \to \mathbb{F}_3$ with
   $f(0) = 0$ and $f(x) \neq w \cdot x$ for all $w \in \mathbb{F}_3^n$, the linear code
   $\mathscr{C}_f = \{(\alpha f(x) + w \cdot x)_{x \in \mathbb{F}_3^n \setminus \{0\}} \mid
   \alpha \in \mathbb{F}_3,\, w \in \mathbb{F}_3^n\}$
   (`TauCeti.genericEvalCode (ZMod 3) n f`) has length $3^n - 1$, dimension $n + 1$, and exact
   weight multiset and weight distribution determined by the ternary Walsh transform
   $\widehat{f}(w) = \sum_{x \in \mathbb{F}_3^n} \zeta^{f(x) - w \cdot x}$
   (`TauCeti.ternaryWalsh ζ f w`) for any primitive cube root of unity $\zeta \in \mathbb{C}$.
4. **Ternary Walsh-sum criterion for $1$-minimality (`genericEvalCode_isMinimalCode_iff`)**: under
   $f(0) = 0$ and nonlinearity of $f$, $\mathscr{C}_f$ is $1$-minimal if and only if for all
   pairwise distinct $w_1, w_2, w_3 \in \mathbb{F}_3^n$ with $w_1 + w_2 + w_3 = 0$, neither
   $\mathrm{Re}(\widehat{f}(w_1)) + \mathrm{Re}(\widehat{f}(w_2)) + \mathrm{Re}(\widehat{f}(w_3))$
   nor $\mathrm{Re}(\widehat{f}(w_1)) + \mathrm{Re}(\widehat{f}(w_2)) -
   2\,\mathrm{Re}(\widehat{f}(w_3))$ equals $3^n$.

## Main declarations

- `Papers.arxiv_2404_06768.ashikhminBarg`, `Papers.arxiv_2404_06768.ashikhminBarg_fin`:
  Ashikhmin–Barg weight-ratio sufficient condition for $1$-minimal linear codes over $\mathbb{F}_p$.
- `Papers.arxiv_2404_06768.coversWord_weight_sum`: covering-weight sum identity over finite
  fields.
- `Papers.arxiv_2404_06768.genericEvalCode_length`,
  `Papers.arxiv_2404_06768.genericEvalCode_finrank`,
  `Papers.arxiv_2404_06768.genericEvalCode_weightMultiset`,
  `Papers.arxiv_2404_06768.genericEvalCode_weightDistribution`: length, dimension, weight
  multiset, and weight distribution of $\mathscr{C}_f$ over $\mathbb{F}_3$.
- `Papers.arxiv_2404_06768.genericEvalCode_isMinimalCode_iff`: Heng–Ding–Zhou ternary Walsh-sum
  equivalence for $1$-minimality of $\mathscr{C}_f$.

## Source correspondence

- `construnction_of_codes_over_Ternary_functions.tex`
  (`arXiv:2404.06768v1`):
  - Section 1, Lemma 1.1: `ashikhminBarg`, `ashikhminBarg_fin`.
  - Section 1, Equation `\label{eq1.1}`: `TauCeti.genericEvalMap`, `TauCeti.genericEvalCode`.
  - Section 2, Definitions 2.1–2.4: `TauCeti.wordSupport`, `hammingNorm`,
    `TauCeti.CoversWord`, `TauCeti.IsMinimalCodeword`, `TauCeti.LinearCode.IsMinimalCode`,
    `TauCeti.LinearCode.isMinimalCode_one_iff_forall_coversWord`, `TauCeti.ternaryWalsh`.
  - Section 2, Lemma 2.5: `coversWord_weight_sum`.
  - Section 2, Theorem 2.6: `genericEvalCode_length`, `genericEvalCode_finrank`,
    `genericEvalCode_weightMultiset`, `genericEvalCode_weightDistribution`.
  - Section 2, Theorem 2.7: `genericEvalCode_isMinimalCode_iff`.

## Formalization Notes

1. **Covering-relation orientation (Section 2, Definition 2.2 vs. Lemma 2.5 / `\label{1.1}`)**:
   Definition 2.2 defines $w_2 \preceq w_1$ ("$w_2$ covers $w_1$") by
   $\mathrm{Supp}(w_1) \subseteq \mathrm{Supp}(w_2)$, whereas Lemma 2.5 writes $w_1 \preceq w_2$ on
   the left-hand side of
   $\sum_{c \in \mathbb{F}_q^*} \mathrm{wt}(w_2 + c w_1) =
   (q - 1)\,\mathrm{wt}(w_2) - \mathrm{wt}(w_1)$,
   which characterizes $\mathrm{Supp}(w_1) \subseteq \mathrm{Supp}(w_2)$
   (`TauCeti.CoversWord w₂ w₁`, i.e., $w_2 \preceq w_1$ in Definition 2.2).
2. **Normalization $f(0) = 0$ and zero-codeword weight (Section 2, Theorem 2.6 / `\label{1.2}`)**:
   Theorem 2.6 omits the normalization hypothesis $f(0) = 0$ from the cited Heng–Ding–Zhou
   theorem: without $f(0) = 0$, the indicator function $f(0) = 1$, $f(x) = 0$ ($x \neq 0$)
   satisfies $f(x) \neq w \cdot x$ for all $w$ while $\dim \mathscr{C}_f = n \neq n + 1$, and even
   when $\dim \mathscr{C}_f = n + 1$ the Walsh weight formula is shifted by $1$ because the $x = 0$
   term of $\widehat{f}(w)$ is $\zeta_3^{f(0)}$ rather than $1$. In addition, the $\alpha = 0$
   term $\{3^n - 3^{n-1} \mid \alpha = 0,\, w \in \mathbb{F}_3^n\}$ of the weight multiset assigns
   weight $3^n - 3^{n-1}$ to $w = 0$ as well, whereas $(\alpha, w) = (0, 0)$ yields the zero
   codeword of weight $0$ and only the $3^n - 1$ nonzero vectors
   $w \in \mathbb{F}_3^n \setminus \{0\}$ have weight $3^n - 3^{n-1}$.
3. **Normalization $f(0) = 0$ (Section 2, Theorem 2.7 / `\label{1.3}`)**:
   Theorem 2.7 likewise omits $f(0) = 0$: for $n = 2$ and $f = \mathbf{1}_{\{0\}}$
   (`originIndicatorTwo`), $f(x) \neq w \cdot x$ for all $w \in \mathbb{F}_3^2$ and
   $\mathscr{C}_f$ is a $1$-minimal $[8, 2]_3$ linear code (of dimension $2 \neq 3$),
   yet $w_1 = (0, 0)$, $w_2 = (1, 0)$, $w_3 = (2, 0)$ satisfy $w_1 + w_2 + w_3 = 0$ and
   $\mathrm{Re}(\widehat{f}(w_1)) + \mathrm{Re}(\widehat{f}(w_2)) -
   2\,\mathrm{Re}(\widehat{f}(w_3)) = \frac{15}{2} - \frac{3}{2} - 2(-\frac{3}{2}) = 9 = 3^2$.
-/

public section

namespace TauCeti
export PaperLib.InformationTheory.Cryptography (maxNonzeroWeight)
export PaperLib.InformationTheory.Coding (CoversWord)
end TauCeti

namespace Papers.arxiv_2404_06768

/-- **Ashikhmin–Barg sufficient condition**: for a prime $p$ and a linear code
$\mathcal{C} \le \mathbb{F}_p^\iota$, if
$\frac{w_{\min}(\mathcal{C})}{w_{\max}(\mathcal{C})} > \frac{p - 1}{p}$, then $\mathcal{C}$ is
$1$-minimal. -/
theorem ashikhminBarg {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]
    (C : TauCeti.LinearCode (ZMod p) ι)
    (hratio : ((p : ℝ) - 1) / (p : ℝ) <
      ((C : Set (ι → ZMod p)).hammingMinDist : ℝ) / (TauCeti.maxNonzeroWeight C : ℝ)) :
    C.IsMinimalCode 1 := by
  have hp : p.Prime := Fact.out
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hC : C ≠ ⊥ := by
    intro hbot
    rw [hbot, Submodule.bot_coe, Set.hammingMinDist_singleton, Nat.cast_zero, zero_div] at hratio
    have hpos : (0 : ℝ) < ((p : ℝ) - 1) / (p : ℝ) := div_pos (by linarith) (by linarith)
    exact lt_asymm hratio hpos
  have hratio' : ((Fintype.card (ZMod p) : ℝ) - 1) / (Fintype.card (ZMod p) : ℝ) <
      ((C : Set (ι → ZMod p)).hammingMinDist : ℝ) / (TauCeti.maxNonzeroWeight C : ℝ) := by
    simpa [ZMod.card] using hratio
  open PaperLib.InformationTheory.Cryptography in
  exact LinearCode.isMinimalCode_one_of_minDist_div_maxNonzeroWeight_gt hC hratio'

/-- Finite-coordinate specialization of `ashikhminBarg` to codes in $\mathbb{F}_p^n$. -/
theorem ashikhminBarg_fin {p n : ℕ} [Fact p.Prime]
    (C : TauCeti.LinearCode (ZMod p) (Fin n))
    (hratio : ((p : ℝ) - 1) / (p : ℝ) <
      ((C : Set (Fin n → ZMod p)).hammingMinDist : ℝ) / (TauCeti.maxNonzeroWeight C : ℝ)) :
    C.IsMinimalCode 1 :=
  ashikhminBarg C hratio

/-- **Covering-weight characterization**: over a finite field $K$ of order $q$, $w_2$ covers $w_1$
($\mathrm{supp}(w_1) \subseteq \mathrm{supp}(w_2)$) if and only if
$\sum_{c \in K^\times} \mathrm{wt}(w_2 + c w_1) = (q - 1)\,\mathrm{wt}(w_2) - \mathrm{wt}(w_1)$. -/
theorem coversWord_weight_sum {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {n : ℕ} (w₁ w₂ : Fin n → K) :
    TauCeti.CoversWord w₂ w₁ ↔
      ∑ c : Kˣ, hammingNorm (w₂ + (c : K) • w₁) =
        (Fintype.card K - 1) * hammingNorm w₂ - hammingNorm w₁ :=
  TauCeti.coversWord_iff_sum_units_hammingNorm_eq_sub w₁ w₂

/-- **Length of the ternary generic evaluation code**: the punctured coordinate space
$\mathbb{F}_3^n \setminus \{0\}$ has cardinality $3^n - 1$. -/
theorem genericEvalCode_length (n : ℕ) :
    Fintype.card {x : Fin n → ZMod 3 // x ≠ 0} = 3 ^ n - 1 := by
  rw [TauCeti.card_nonzeroFinVec, ZMod.card]

/-- **Dimension of the ternary generic evaluation code**: when $f : \mathbb{F}_3^n \to \mathbb{F}_3$
satisfies $f(0) = 0$ and is not of the form $x \mapsto w \cdot x$, the linear code $\mathscr{C}_f$
has dimension $n + 1$. -/
theorem genericEvalCode_finrank {n : ℕ} {f : (Fin n → ZMod 3) → ZMod 3}
    (hf0 : f 0 = 0) (hf_nlin : ∀ w : Fin n → ZMod 3, f ≠ fun x ↦ w ⬝ᵥ x) :
    Module.finrank (ZMod 3) (TauCeti.genericEvalCode (ZMod 3) n f) = n + 1 :=
  TauCeti.finrank_genericEvalCode_of_not_linear hf0 hf_nlin

/-- **Weight multiset of the ternary generic evaluation code**: when $f(0) = 0$ and $f$ is not
linear, the real-cast Hamming weights of the codewords of $\mathscr{C}_f$ decompose into $\{0\}$,
$3^n - 1$ copies of $3^n - 3^{n-1}$ (from $\alpha = 0$, $w \neq 0$), and the two Walsh families
$2(3^{n-1} - \mathrm{Re}(\widehat{f}(\pm w))/3)$ for $w \in \mathbb{F}_3^n$. -/
theorem genericEvalCode_weightMultiset {n : ℕ} {f : (Fin n → ZMod 3) → ZMod 3}
    (hf0 : f 0 = 0) (hf_nlin : ∀ w : Fin n → ZMod 3, f ≠ fun x ↦ w ⬝ᵥ x)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) :
    ((Finset.univ : Finset (TauCeti.genericEvalCode (ZMod 3) n f)).val.map fun c ↦
        (hammingNorm c.1 : ℝ)) =
      ({0} : Multiset ℝ) +
        Multiset.replicate (3 ^ n - 1) ((3 ^ n - 3 ^ (n - 1) : ℕ) : ℝ) +
        ((Finset.univ : Finset (Fin n → ZMod 3)).val.map fun w ↦
          2 * ((3 ^ (n - 1) : ℝ) - (TauCeti.ternaryWalsh ζ f w).re / 3)) +
        ((Finset.univ : Finset (Fin n → ZMod 3)).val.map fun w ↦
          2 * ((3 ^ (n - 1) : ℝ) - (TauCeti.ternaryWalsh ζ f (-w)).re / 3)) :=
  TauCeti.weightMultiset_genericEvalCode hf0 hf_nlin hζ

/-- **Weight distribution of the ternary generic evaluation code**: when $f(0) = 0$ and $f$ is not
linear, the number of codewords of Hamming weight $k$ in $\mathscr{C}_f$ equals the indicator of
$k = 0$, plus $3^n - 1$ when $k = 3^n - 3^{n-1}$, plus twice the count of $w \in \mathbb{F}_3^n$
satisfying $2(3^{n-1} - \mathrm{Re}(\widehat{f}(w))/3) = k$. -/
theorem genericEvalCode_weightDistribution {n : ℕ} {f : (Fin n → ZMod 3) → ZMod 3}
    (hf0 : f 0 = 0) (hf_nlin : ∀ w : Fin n → ZMod 3, f ≠ fun x ↦ w ⬝ᵥ x)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) (k : ℕ) :
    Set.weightDistribution
        (TauCeti.genericEvalCode (ZMod 3) n f : Set ({x : Fin n → ZMod 3 // x ≠ 0} → ZMod 3))
        k =
      (if k = 0 then 1 else 0) +
      (if k = 3 ^ n - 3 ^ (n - 1) then 3 ^ n - 1 else 0) +
      2 * ((Finset.univ : Finset (Fin n → ZMod 3)).filter fun w ↦
        2 * ((3 ^ (n - 1) : ℝ) - (TauCeti.ternaryWalsh ζ f w).re / 3) = (k : ℝ)).card :=
  TauCeti.weightDistribution_genericEvalCode_eq_add hf0 hf_nlin hζ k

/-- **Ternary Walsh-sum criterion for $1$-minimality**: when $f(0) = 0$ and $f$ is not linear,
$\mathscr{C}_f$ is a $1$-minimal linear code if and only if for all pairwise distinct
$w_1, w_2, w_3 \in \mathbb{F}_3^n$ with $w_1 + w_2 + w_3 = 0$, neither
$\mathrm{Re}(\widehat{f}(w_1)) + \mathrm{Re}(\widehat{f}(w_2)) + \mathrm{Re}(\widehat{f}(w_3))$ nor
$\mathrm{Re}(\widehat{f}(w_1)) + \mathrm{Re}(\widehat{f}(w_2)) - 2\,\mathrm{Re}(\widehat{f}(w_3))$
equals $3^n$. -/
theorem genericEvalCode_isMinimalCode_iff {n : ℕ} {f : (Fin n → ZMod 3) → ZMod 3}
    (hf0 : f 0 = 0) (hf_nlin : ∀ w : Fin n → ZMod 3, f ≠ fun x ↦ w ⬝ᵥ x)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) :
    (TauCeti.genericEvalCode (ZMod 3) n f).IsMinimalCode 1 ↔
      ∀ w₁ w₂ w₃ : Fin n → ZMod 3,
        w₁ ≠ w₂ → w₁ ≠ w₃ → w₂ ≠ w₃ → w₁ + w₂ + w₃ = 0 →
          (TauCeti.ternaryWalsh ζ f w₁).re + (TauCeti.ternaryWalsh ζ f w₂).re +
            (TauCeti.ternaryWalsh ζ f w₃).re ≠ (3 ^ n : ℝ) ∧
          (TauCeti.ternaryWalsh ζ f w₁).re + (TauCeti.ternaryWalsh ζ f w₂).re -
            2 * (TauCeti.ternaryWalsh ζ f w₃).re ≠ (3 ^ n : ℝ) :=
  TauCeti.isMinimalCode_one_genericEvalCode_iff hf0 hf_nlin hζ

end Papers.arxiv_2404_06768
