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

public import PaperLib.InformationTheory.Coding.PartialSpread
public import PaperLib.InformationTheory.Coding.WalshCode
public import PaperLib.InformationTheory.Cryptography.SecretSharing.MasseyScheme
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic
public import TauCeti.InformationTheory.Coding.Weight.Enumerator

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Minimal Ternary Linear Codes from Characteristic Functions on Partial Spreads

This module formalizes Section 4 of Wajid M. Shaikh, Rupali S. Jain, B. Surendranath Reddy,
Bhagyashri S. Patil, and Sahar M. A. Maqbol, *"A new approach to construct minimal linear codes
over $\mathbb{F}_{3}$"* (`arXiv:2404.06768v1`):

1. **Characteristic functions on partial spreads**: given a partial $t$-spread family
   $W : \kappa \to \mathrm{Submodule}\, \mathbb{F}_3\, \mathbb{F}_3^n$ and an injective indexing
   $\mathrm{idx} : \mathrm{Fin}\, s \to \kappa$ ($1 \le t$, $1 \le s$), each subspace $W_i$
   defines an atom $f_i(x) = 1$ for $x \in W_i \setminus \{0\}$ and $0$ otherwise
   (`charSpreadAtom`), and their sum $f(x) = \sum_{k=1}^s f_{i_k}(x)$ (`charSpreadFun`) vanishes
   at $0$, evaluates to $1$ on $\bigcup_{k=1}^s (W_{i_k} \setminus \{0\})$ and $0$ outside,
   satisfies $f(-x) = f(x)$, and is not a linear functional on $\mathbb{F}_3^n$.
2. **Ternary Walsh transform and weight distribution**: for $n = 2t$, $1 \le t$, $1 \le s$, and
   any primitive cube root of unity $\zeta \in \mathbb{C}$, `charSpreadFun_walsh_re` determines
   $\mathrm{Re}(\hat{f}(w))$ in the three cases $w = 0$, $w \notin W_{i_k}^\perp$ for all $k$,
   and $w \in W_{i_k}^\perp \setminus \{0\}$ for some $k$. From this we establish the code
   length $3^n - 1$, dimension $n + 1$, and exact weight distribution of the generic evaluation
   code $\mathscr{C}_f$ over $\mathbb{F}_3$ for all $k \in \mathbb{N}$ (including parameter
   choices where weights collide), as well as the strict weight ordering and individual
   multiplicities when $s \le 3^{t-2}$ and $6 \le n$.
3. **Minimality and violation of the Ashikhmin–Barg condition**: for $n = 2t \ge 6$ and
   $s \notin \{1, 3^t, 3^t + 1\}$, `charSpreadFun_walsh_sum_ne` and `charSpreadFun_walsh_diff_ne`
   verify the Heng–Ding–Zhou ternary Walsh-sum conditions, proving that $\mathscr{C}_f$ is a
   $[3^n - 1, n + 1]$ $1$-minimal linear code (`charSpreadCode_isMinimalCode`). When
   $s \le 3^{t-2}$, its minimum and maximum nonzero weights are $s(3^t - 1)$ and
   $3^n - 3^{n-1} + 3^t - s$, satisfying $w_{\min} / w_{\max} \le 1/3 < 2/3$.
4. **Concrete Desarguesian instantiation**: specializing to the Desarguesian $3$-spread in
   $\mathbb{F}_3^6$ at $n = 6, t = 3, s = 2$ yields an explicit $[728, 7]$ $1$-minimal ternary
   linear code with $w_{\min} = 52$, $w_{\max} = 511$, and $w_{\min} / w_{\max} = 52/511 \le 1/3$.

## Main declarations

* `Papers.arxiv_2404_06768.charSpreadAtom`, `Papers.arxiv_2404_06768.charSpreadAtom_def`,
  `Papers.arxiv_2404_06768.charSpreadAtom_zero`,
  `Papers.arxiv_2404_06768.charSpreadAtom_of_mem`,
  `Papers.arxiv_2404_06768.charSpreadAtom_of_notMem`,
  `Papers.arxiv_2404_06768.charSpreadAtom_neg`: characteristic function $f_i$ of a subspace.
* `Papers.arxiv_2404_06768.charSpreadFun`, `Papers.arxiv_2404_06768.charSpreadFun_def`,
  `Papers.arxiv_2404_06768.charSpreadFun_zero`, `Papers.arxiv_2404_06768.charSpreadFun_of_mem`,
  `Papers.arxiv_2404_06768.charSpreadFun_of_notMem`,
  `Papers.arxiv_2404_06768.charSpreadFun_neg`,
  `Papers.arxiv_2404_06768.charSpreadFun_not_linear`: combined characteristic function $f$ on a
  partial spread subfamily and its nonlinearity.
* `Papers.arxiv_2404_06768.charSpreadFun_walsh_re`,
  `Papers.arxiv_2404_06768.charSpreadFun_walsh_re_zero`,
  `Papers.arxiv_2404_06768.charSpreadFun_walsh_re_notMem_dual`,
  `Papers.arxiv_2404_06768.charSpreadFun_walsh_re_mem_dual`: real part of the ternary Walsh
  transform $\hat{f}(w)$.
* `Papers.arxiv_2404_06768.charSpreadCode_length`,
  `Papers.arxiv_2404_06768.charSpreadCode_finrank`,
  `Papers.arxiv_2404_06768.charSpreadCode_weightDistribution`,
  `Papers.arxiv_2404_06768.charSpreadCode_weights_lt`,
  `Papers.arxiv_2404_06768.charSpreadCode_weightDistribution_zero`,
  `Papers.arxiv_2404_06768.charSpreadCode_weightDistribution_minDist`,
  `Papers.arxiv_2404_06768.charSpreadCode_weightDistribution_sub`,
  `Papers.arxiv_2404_06768.charSpreadCode_weightDistribution_mid`,
  `Papers.arxiv_2404_06768.charSpreadCode_weightDistribution_maxWeight`,
  `Papers.arxiv_2404_06768.charSpreadCode_weightDistribution_eq_zero`: parameters and weight
  distribution of $\mathscr{C}_f$.
* `Papers.arxiv_2404_06768.charSpreadFun_walsh_sum_ne`,
  `Papers.arxiv_2404_06768.charSpreadFun_walsh_diff_ne`,
  `Papers.arxiv_2404_06768.charSpreadCode_isMinimalCode`,
  `Papers.arxiv_2404_06768.charSpreadCode_minDist_eq`,
  `Papers.arxiv_2404_06768.charSpreadCode_maxNonzeroWeight_eq`,
  `Papers.arxiv_2404_06768.charSpreadCode_violates_ashikhminBarg`: Walsh-sum inequalities,
  $1$-minimality, extremal weights, and Ashikhmin–Barg violation.
* `Papers.arxiv_2404_06768.desarguesianSpreadCharFunSix`,
  `Papers.arxiv_2404_06768.desarguesianSpreadCharCodeSix_params`: concrete $[728, 7]$ Desarguesian
  spread instantiation at $n = 6, t = 3, s = 2$.

## Source correspondence

* `construnction_of_codes_over_Ternary_functions.tex`
  (`arXiv:2404.06768v1`, Section 4):
  * Equation `\label{eq3.1}` (lines 338–348): `charSpreadAtom`, `charSpreadFun`,
    `charSpreadFun_zero`, `charSpreadFun_of_mem`, `charSpreadFun_of_notMem`,
    `charSpreadFun_neg`, `charSpreadFun_not_linear`.
  * Theorem 4.1 (`\label{2.1}`, Table 1, lines 350–414): `charSpreadFun_walsh_re`,
    `charSpreadCode_length`, `charSpreadCode_finrank`, `charSpreadCode_weightDistribution`,
    `charSpreadCode_weights_lt`, `charSpreadCode_weightDistribution_zero`,
    `charSpreadCode_weightDistribution_minDist`, `charSpreadCode_weightDistribution_sub`,
    `charSpreadCode_weightDistribution_mid`, `charSpreadCode_weightDistribution_maxWeight`,
    `charSpreadCode_weightDistribution_eq_zero`.
  * Lemma 4.2 (`\label{2.2}`, lines 416–453): `charSpreadFun_walsh_sum_ne`.
  * Lemma 4.3 (`\label{2.3}`, lines 454–500): `charSpreadFun_walsh_diff_ne`.
  * Theorem 4.4 (lines 502–514): `charSpreadCode_isMinimalCode`, `charSpreadCode_minDist_eq`,
    `charSpreadCode_maxNonzeroWeight_eq`, `charSpreadCode_violates_ashikhminBarg`.
  * Concrete Desarguesian instantiation ($n = 6, t = 3, s = 2$):
    `desarguesianSpreadCharFunSix`, `desarguesianSpreadCharCodeSix_params`.

## Formalization Notes

In `construnction_of_codes_over_Ternary_functions.tex`
(`arXiv:2404.06768v1`, Section 4):

1. **Transposed multiplicities in Table 1 (Theorem 4.1, lines 361–362)**: Table 1 lists
   multiplicity $2s(3^t - 1)$ for weight $3^n - 3^{n-1} - s$ and multiplicity
   $2(3^t + 1 - s)(3^t - 1)$ for weight $3^n - 3^{n-1} + 3^t - s$. As shown by the Walsh values
   in the proof of Theorem 4.1 (and in agreement with Table 2 of Section 3), the
   $(3^t + 1 - s)(3^t - 1)$ vectors $w \notin \bigcup_{k=1}^s W_{i_k}^\perp$ give
   $\mathrm{Re}(\hat{f}(w)) = \frac{3}{2}s$ and weight $3^n - 3^{n-1} - s$ with multiplicity
   $2(3^t + 1 - s)(3^t - 1)$, while the $s(3^t - 1)$ vectors
   $w \in \bigcup_{k=1}^s W_{i_k}^\perp \setminus \{0\}$ give
   $\mathrm{Re}(\hat{f}(w)) = -\frac{3^{t+1}}{2} + \frac{3}{2}s$ and weight
   $3^n - 3^{n-1} + 3^t - s$ with multiplicity $2s(3^t - 1)$.
2. **Code length typography in Theorem 4.4 (line 503)**: The statement of Theorem 4.4 writes
   $[2^n - 1, n + 1]$ in place of $[3^n - 1, n + 1]$ (cf. Theorem 4.1, line 351).
3. **Minor proof-presentation notes**: Case II of Theorem 4.1 (line 385) picks an auxiliary spread
   subspace $W_{i_{s+1}}$ outside $\mathcal{A}$ (which is absent when $s = 3^t + 1$, where Case II
   is empty; the indicator decomposition in `charSpreadFun_walsh_re` handles all
   $1 \le s \le 3^t + 1$ uniformly), and Case I(a) of Lemma 4.3 (line 465) omits the leading
   $3^n$ term in the intermediate display.
-/

@[expose] public section

namespace TauCeti
export PaperLib.InformationTheory.Cryptography (maxNonzeroWeight)
end TauCeti

namespace Papers.arxiv_2404_06768

/-! ### 1. Characteristic Functions on Partial Spreads -/

section CharacteristicFunction

/-- The characteristic function $f_i : \mathbb{F}_3^n \to \mathbb{F}_3$ attached to a subspace
$W_i \le \mathbb{F}_3^n$, taking value $1$ on $W_i \setminus \{0\}$ and $0$ otherwise. -/
noncomputable def charSpreadAtom {n : ℕ} {κ : Type*}
    (W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)) (i : κ)
    (x : Fin n → ZMod 3) : ZMod 3 :=
  let _ : Decidable (x ∈ W i) := Classical.propDecidable (x ∈ W i)
  if x = 0 then 0 else if x ∈ W i then 1 else 0

/-- Definitional expansion of `charSpreadAtom`. -/
theorem charSpreadAtom_def {n : ℕ} {κ : Type*}
    (W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)) (i : κ)
    (x : Fin n → ZMod 3) :
    charSpreadAtom W i x =
      (let _ : Decidable (x ∈ W i) := Classical.propDecidable (x ∈ W i)
       if x = 0 then 0 else if x ∈ W i then 1 else 0) :=
  rfl

/-- `charSpreadAtom` vanishes at the origin. -/
@[simp]
theorem charSpreadAtom_zero {n : ℕ} {κ : Type*}
    (W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)) (i : κ) :
    charSpreadAtom W i 0 = 0 := by
  simp [charSpreadAtom_def]

/-- `charSpreadAtom W i` takes the value $1$ on nonzero vectors of $W_i$. -/
theorem charSpreadAtom_of_mem {n : ℕ} {κ : Type*}
    (W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)) (i : κ)
    {x : Fin n → ZMod 3} (hx0 : x ≠ 0) (hxW : x ∈ W i) :
    charSpreadAtom W i x = 1 := by
  classical
  rw [charSpreadAtom_def]
  simp [hx0, hxW]

/-- `charSpreadAtom W i` vanishes outside $W_i$. -/
theorem charSpreadAtom_of_notMem {n : ℕ} {κ : Type*}
    (W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)) (i : κ)
    {x : Fin n → ZMod 3} (hxW : x ∉ W i) :
    charSpreadAtom W i x = 0 := by
  classical
  rw [charSpreadAtom_def]
  simp [hxW]

/-- `charSpreadAtom` is an even function: $f_i(-x) = f_i(x)$. -/
@[simp]
theorem charSpreadAtom_neg {n : ℕ} {κ : Type*}
    (W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)) (i : κ)
    (x : Fin n → ZMod 3) :
    charSpreadAtom W i (-x) = charSpreadAtom W i x := by
  classical
  simp only [charSpreadAtom_def, neg_eq_zero, Submodule.neg_mem_iff]

/-- The combined characteristic function $f(x) = \sum_{k=1}^s f_{i_k}(x)$ attached to an
indexed subfamily of subspaces $W_{i_1}, \dots, W_{i_s} \le \mathbb{F}_3^n$. -/
noncomputable def charSpreadFun {n s : ℕ} {κ : Type*}
    (W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)) (idx : Fin s → κ)
    (x : Fin n → ZMod 3) : ZMod 3 :=
  ∑ k : Fin s, charSpreadAtom W (idx k) x

/-- Definitional expansion of `charSpreadFun`. -/
theorem charSpreadFun_def {n s : ℕ} {κ : Type*}
    (W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)) (idx : Fin s → κ)
    (x : Fin n → ZMod 3) :
    charSpreadFun W idx x = ∑ k : Fin s, charSpreadAtom W (idx k) x :=
  rfl

/-- `charSpreadFun` vanishes at the origin. -/
@[simp]
theorem charSpreadFun_zero {n s : ℕ} {κ : Type*}
    (W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)) (idx : Fin s → κ) :
    charSpreadFun W idx 0 = 0 := by
  simp [charSpreadFun_def]

/-- On any nonzero vector $x \in W_{i_k}$ belonging to one of the selected subspaces of a
partial $t$-spread family, `charSpreadFun W idx x` equals $1$. -/
theorem charSpreadFun_of_mem {n t s : ℕ} {κ : Type*}
    {W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)}
    (hW : SubspaceCode.IsPartialSpreadFamily t W)
    {idx : Fin s → κ} (hidx : Function.Injective idx)
    (k : Fin s) {x : Fin n → ZMod 3} (hxW : x ∈ W (idx k)) (hx0 : x ≠ 0) :
    charSpreadFun W idx x = 1 := by
  rw [charSpreadFun_def, Finset.sum_eq_single k]
  · exact charSpreadAtom_of_mem W (idx k) hx0 hxW
  · intro j _ hjk
    have hdisj : Disjoint (W (idx j)) (W (idx k)) := hW.2.1 (hidx.ne hjk)
    have hnot : x ∉ W (idx j) := fun hxj ↦
      hx0 (Submodule.disjoint_def.mp hdisj x hxj hxW)
    exact charSpreadAtom_of_notMem W (idx j) hnot
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- On any vector $x$ outside all selected subspaces $W_{i_k}$, `charSpreadFun W idx x`
equals $0$. -/
theorem charSpreadFun_of_notMem {n s : ℕ} {κ : Type*}
    (W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)) (idx : Fin s → κ)
    {x : Fin n → ZMod 3} (hx : ∀ k : Fin s, x ∉ W (idx k)) :
    charSpreadFun W idx x = 0 := by
  rw [charSpreadFun_def]
  exact Finset.sum_eq_zero fun k _ ↦ charSpreadAtom_of_notMem W (idx k) (hx k)

/-- `charSpreadFun` is an even function: $f(-x) = f(x)$. -/
@[simp]
theorem charSpreadFun_neg {n s : ℕ} {κ : Type*}
    (W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)) (idx : Fin s → κ)
    (x : Fin n → ZMod 3) :
    charSpreadFun W idx (-x) = charSpreadFun W idx x := by
  simp [charSpreadFun_def]

/-- For $1 \le t$ and $1 \le s$, `charSpreadFun W idx` is not a linear functional
$x \mapsto v \cdot x$ on $\mathbb{F}_3^n$. -/
theorem charSpreadFun_not_linear {n t s : ℕ} {κ : Type*}
    (ht : 1 ≤ t) (hs : 1 ≤ s)
    {W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)}
    (hW : SubspaceCode.IsPartialSpreadFamily t W)
    {idx : Fin s → κ} (hidx : Function.Injective idx) :
    ∀ v : Fin n → ZMod 3, charSpreadFun W idx ≠ fun x ↦ v ⬝ᵥ x := by
  intro v hlin
  let k₀ : Fin s := ⟨0, by omega⟩
  have hne_bot : W (idx k₀) ≠ ⊥ := by
    intro hbot
    have hdim := hW.1 (idx k₀)
    rw [hbot, finrank_bot] at hdim
    omega
  obtain ⟨x, hxW, hx0⟩ := (Submodule.ne_bot_iff _).mp hne_bot
  have hfx : charSpreadFun W idx x = 1 := charSpreadFun_of_mem hW hidx k₀ hxW hx0
  have hfneg : charSpreadFun W idx (-x) = 1 := by
    rw [charSpreadFun_neg, hfx]
  have hvx : v ⬝ᵥ x = 1 := by
    have h := congrFun hlin x
    simpa [hfx] using h.symm
  have hvneg : v ⬝ᵥ (-x) = 1 := by
    have h := congrFun hlin (-x)
    simpa [hfneg] using h.symm
  rw [dotProduct_neg, hvx] at hvneg
  exact absurd hvneg (by decide)

end CharacteristicFunction

/-! ### 2. Ternary Walsh Transform and Weight Distribution -/

section WalshAndWeightDistribution

private lemma le_three_pow_succ_of_injective {n t s : ℕ} {κ : Type*}
    (hn : n = 2 * t) (ht : 1 ≤ t)
    {W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)}
    (hW : SubspaceCode.IsPartialSpreadFamily t W)
    {idx : Fin s → κ} (hidx : Function.Injective idx) :
    s ≤ 3 ^ t + 1 := by
  have hcard := (hW.comp_injective hidx).card_le ht
    (by rw [Module.finrank_fin_fun, hn])
  simpa [Nat.card_zmod] using hcard

private lemma card_filter_mem_ne_zero {n : ℕ}
    (U : Submodule (ZMod 3) (Fin n → ZMod 3)) [DecidablePred (· ∈ U)] :
    (Finset.univ.filter (fun x : Fin n → ZMod 3 ↦ x ∈ U ∧ x ≠ 0)).card =
      3 ^ Module.finrank (ZMod 3) U - 1 := by
  classical
  have hcardU : Fintype.card U = 3 ^ Module.finrank (ZMod 3) U := by
    have h := Module.card_eq_pow_finrank (K := ZMod 3) (V := U)
    simpa [ZMod.card] using h
  have hbij : (Finset.univ.filter (fun x : Fin n → ZMod 3 ↦ x ∈ U ∧ x ≠ 0)).card =
      (Finset.univ.erase (0 : U)).card := by
    refine Finset.card_bij (fun x hx ↦ ⟨x, (Finset.mem_filter.mp hx).2.1⟩)
      (fun x hx ↦ Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_filter.mp hx).2.2
        (congrArg Subtype.val h), Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun u hu ↦ ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2,
        fun h ↦ (Finset.mem_erase.mp hu).1 (Subtype.ext h)⟩, rfl⟩)
  rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcardU]

private noncomputable def walshAtomDiff {n : ℕ} {κ : Type*}
    (W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)) (i : κ)
    (ζ : ℂ) (w x : Fin n → ZMod 3) : ℂ :=
  let _ : Decidable (x ∈ W i) := Classical.propDecidable (x ∈ W i)
  if x ∈ W i ∧ x ≠ 0 then ζ ^ (1 - w ⬝ᵥ x).val - ζ ^ (-w ⬝ᵥ x).val else 0

private lemma walshAtomDiff_of_mem {n : ℕ} {κ : Type*}
    (W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)) (i : κ)
    (ζ : ℂ) (w : Fin n → ZMod 3) {x : Fin n → ZMod 3}
    (hxW : x ∈ W i) (hx0 : x ≠ 0) :
    walshAtomDiff W i ζ w x = ζ ^ (1 - w ⬝ᵥ x).val - ζ ^ (-w ⬝ᵥ x).val := by
  classical
  simp [walshAtomDiff, hxW, hx0]

private lemma walshAtomDiff_of_notMem {n : ℕ} {κ : Type*}
    (W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)) (i : κ)
    (ζ : ℂ) (w : Fin n → ZMod 3) {x : Fin n → ZMod 3} (hxW : x ∉ W i) :
    walshAtomDiff W i ζ w x = 0 := by
  classical
  simp [walshAtomDiff, hxW]

private lemma walshAtomDiff_zero {n : ℕ} {κ : Type*}
    (W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)) (i : κ)
    (ζ : ℂ) (w : Fin n → ZMod 3) :
    walshAtomDiff W i ζ w 0 = 0 := by
  classical
  simp [walshAtomDiff]

private lemma sum_walshAtomDiff {n : ℕ} {κ : Type*}
    (W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)) (i : κ)
    [DecidablePred (· ∈ W i)] (ζ : ℂ) (w : Fin n → ZMod 3) :
    ∑ x : Fin n → ZMod 3, walshAtomDiff W i ζ w x =
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → ZMod 3 ↦ x ∈ W i ∧ x ≠ 0),
        (ζ ^ (1 - w ⬝ᵥ x).val - ζ ^ (-w ⬝ᵥ x).val) := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs with hx
  · exact walshAtomDiff_of_mem W i ζ w hx.1 hx.2
  · by_cases hxW : x ∈ W i
    · have hx0 : x = 0 := by
        by_contra hne
        exact hx ⟨hxW, hne⟩
      subst hx0
      exact walshAtomDiff_zero W i ζ w
    · exact walshAtomDiff_of_notMem W i ζ w hxW

private lemma term_walsh_eq_add_sum {n t s : ℕ} {κ : Type*}
    {W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)}
    (hW : SubspaceCode.IsPartialSpreadFamily t W)
    {idx : Fin s → κ} (hidx : Function.Injective idx)
    (ζ : ℂ) (w x : Fin n → ZMod 3) :
    ζ ^ (charSpreadFun W idx x - w ⬝ᵥ x).val =
      ζ ^ (-w ⬝ᵥ x).val + ∑ k : Fin s, walshAtomDiff W (idx k) ζ w x := by
  by_cases hx0 : x = 0
  · subst hx0
    simp [charSpreadFun_zero, walshAtomDiff_zero]
  · by_cases hex : ∃ k : Fin s, x ∈ W (idx k)
    · obtain ⟨k₀, hk₀⟩ := hex
      rw [charSpreadFun_of_mem hW hidx k₀ hk₀ hx0, Finset.sum_eq_single k₀]
      · rw [walshAtomDiff_of_mem W (idx k₀) ζ w hk₀ hx0]
        ring
      · intro k _ hkk₀
        have hdisj : Disjoint (W (idx k)) (W (idx k₀)) := hW.2.1 (hidx.ne hkk₀)
        have hnot : x ∉ W (idx k) := fun hxk ↦
          hx0 (Submodule.disjoint_def.mp hdisj x hxk hk₀)
        exact walshAtomDiff_of_notMem W (idx k) ζ w hnot
      · intro hk
        exact absurd (Finset.mem_univ k₀) hk
    · push Not at hex
      rw [charSpreadFun_of_notMem W idx hex, zero_sub, neg_dotProduct,
        Finset.sum_eq_zero fun k _ ↦ walshAtomDiff_of_notMem W (idx k) ζ w (hex k), add_zero]

private lemma subspace_walsh_contrib_re {n t : ℕ} (ht : 1 ≤ t)
    (U : Submodule (ZMod 3) (Fin n → ZMod 3)) [DecidablePred (· ∈ U)]
    (hdim : Module.finrank (ZMod 3) U = t)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) (w : Fin n → ZMod 3)
    [Decidable (w ∈ Submodule.euclideanDual U)] :
    (∑ x ∈ Finset.univ.filter (fun x : Fin n → ZMod 3 ↦ x ∈ U ∧ x ≠ 0),
        (ζ ^ (1 - w ⬝ᵥ x).val - ζ ^ (-w ⬝ᵥ x).val)).re =
      if w ∈ Submodule.euclideanDual U then -(3 / 2 : ℝ) * ((3 ^ t : ℝ) - 1) else (3 / 2 : ℝ) := by
  split_ifs with hw
  · have hconst : ∀ x ∈ Finset.univ.filter (fun x : Fin n → ZMod 3 ↦ x ∈ U ∧ x ≠ 0),
        ζ ^ (1 - w ⬝ᵥ x).val - ζ ^ (-w ⬝ᵥ x).val = ζ - 1 := by
      intro x hx
      have hxU : x ∈ U := (Finset.mem_filter.mp hx).2.1
      have hdot : w ⬝ᵥ x = 0 := Submodule.mem_euclideanDual'.mp hw x hxU
      have hv1 : (1 : ZMod 3).val = 1 := rfl
      have hv0 : (0 : ZMod 3).val = 0 := rfl
      rw [neg_dotProduct, hdot, sub_zero, neg_zero, hv1, hv0, pow_one, pow_zero]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_filter_mem_ne_zero U, hdim,
      nsmul_eq_mul]
    have h1 : 1 ≤ 3 ^ t :=
      le_trans (by decide : 1 ≤ 3) (Nat.pow_le_pow_right (by decide : 1 ≤ 3) ht)
    have hcast : ((3 ^ t - 1 : ℕ) : ℂ) = ((3 ^ t : ℝ) - 1 : ℝ) := by
      rw [Nat.cast_sub h1]
      push_cast
      rfl
    rw [hcast, Complex.re_ofReal_mul]
    simp only [Complex.sub_re, Complex.one_re, TauCeti.re_eq_neg_half hζ]
    ring
  · let ψ : AddChar (ZMod 3) ℂ := AddChar.zmodChar 3 hζ.pow_eq_one
    have hψ1 : ψ 1 = ζ := by
      have hv1 : (1 : ZMod 3).val = 1 := rfl
      rw [AddChar.zmodChar_apply, hv1, pow_one]
    have hψ : ψ ≠ 1 := by
      intro h1
      have h1_apply : ψ 1 = (1 : AddChar (ZMod 3) ℂ) 1 := DFunLike.congr_fun h1 1
      rw [hψ1, one_apply] at h1_apply
      exact hζ.ne_one (by omega) h1_apply
    have hψ_val : ∀ a : ZMod 3, ζ ^ a.val = ψ a := fun a ↦
      (AddChar.zmodChar_apply hζ.pow_eq_one a).symm
    rw [Finset.sum_sub_distrib]
    have hs1 : (∑ x ∈ Finset.univ.filter (fun x : Fin n → ZMod 3 ↦ x ∈ U ∧ x ≠ 0),
        ζ ^ (1 - w ⬝ᵥ x).val) = -ψ 1 := by
      simp_rw [hψ_val]
      exact Submodule.sum_addChar_sub_dotProduct_ne_zero_of_notMem_euclideanDual hψ U hw 1
    have hs0 : (∑ x ∈ Finset.univ.filter (fun x : Fin n → ZMod 3 ↦ x ∈ U ∧ x ≠ 0),
        ζ ^ (-w ⬝ᵥ x).val) = -ψ 0 := by
      have hrew : ∀ x : Fin n → ZMod 3, ζ ^ (-w ⬝ᵥ x).val = ψ (0 - w ⬝ᵥ x) := fun x ↦ by
        rw [zero_sub, neg_dotProduct, hψ_val]
      simp_rw [hrew]
      exact Submodule.sum_addChar_sub_dotProduct_ne_zero_of_notMem_euclideanDual hψ U hw 0
    have hψ0 : ψ 0 = 1 := AddChar.map_zero_eq_one ψ
    rw [hs1, hs0, hψ1, hψ0]
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re, TauCeti.re_eq_neg_half hζ]
    ring

private lemma charSpreadFun_walsh_re_formula {n t s : ℕ} {κ : Type*} (ht : 1 ≤ t)
    {W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)}
    (hW : SubspaceCode.IsPartialSpreadFamily t W)
    {idx : Fin s → κ} (hidx : Function.Injective idx)
    [∀ k, DecidablePred (· ∈ Submodule.euclideanDual (W (idx k)))]
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) (w : Fin n → ZMod 3) :
    (TauCeti.ternaryWalsh ζ (charSpreadFun W idx) w).re =
      (if w = 0 then (3 ^ n : ℝ) else 0) +
        ∑ k : Fin s,
          if w ∈ Submodule.euclideanDual (W (idx k)) then
            -(3 / 2 : ℝ) * ((3 ^ t : ℝ) - 1)
          else (3 / 2 : ℝ) := by
  classical
  rw [TauCeti.ternaryWalsh_def]
  simp_rw [term_walsh_eq_add_sum hW hidx ζ w]
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  have hfirst : (∑ x : Fin n → ZMod 3, ζ ^ (-w ⬝ᵥ x).val) =
      if w = 0 then (3 ^ n : ℂ) else 0 := by
    rw [TauCeti.sum_pow_val_dotProduct hζ (-w)]
    by_cases hw0 : w = 0 <;> simp [hw0]
  rw [hfirst, Complex.add_re, Complex.re_sum]
  congr 1
  · by_cases hw0 : w = 0
    · simp only [hw0, ↓reduceIte]
      have hcast : ((3 : ℂ) ^ n) = (((3 : ℝ) ^ n : ℝ) : ℂ) := by
        rw [Complex.ofReal_pow, Complex.ofReal_ofNat]
      rw [hcast, Complex.ofReal_re]
    · simp [hw0]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sum_walshAtomDiff, subspace_walsh_contrib_re ht (W (idx k)) (hW.1 (idx k)) hζ w]

private lemma finrank_euclideanDual_spread {n t : ℕ}
    (hn : n = 2 * t) (U : Submodule (ZMod 3) (Fin n → ZMod 3))
    (hdim : Module.finrank (ZMod 3) U = t) :
    Module.finrank (ZMod 3) (Submodule.euclideanDual U) = t := by
  have h := Submodule.finrank_add_finrank_euclideanDual U
  rw [hdim, Fintype.card_fin] at h
  omega

private lemma disjoint_euclideanDual_spread {n t : ℕ}
    (hn : n = 2 * t) {U V : Submodule (ZMod 3) (Fin n → ZMod 3)}
    (hU : Module.finrank (ZMod 3) U = t) (hV : Module.finrank (ZMod 3) V = t)
    (hdisj : Disjoint U V) :
    Disjoint (Submodule.euclideanDual U) (Submodule.euclideanDual V) :=
  Submodule.disjoint_euclideanDual_of_disjoint_of_finrank_add_eq hdisj
    (by rw [hU, hV, Fintype.card_fin, hn, two_mul])

/-- Three-case formula for the real part of the ternary Walsh transform $\hat{f}(w)$ of
`charSpreadFun W idx`. -/
theorem charSpreadFun_walsh_re {n t s : ℕ} {κ : Type*}
    (hn : n = 2 * t) (ht : 1 ≤ t) (hs : 1 ≤ s)
    {W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)}
    (hW : SubspaceCode.IsPartialSpreadFamily t W)
    {idx : Fin s → κ} (hidx : Function.Injective idx)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) (w : Fin n → ZMod 3) :
    (w = 0 →
      (TauCeti.ternaryWalsh ζ (charSpreadFun W idx) w).re =
        (3 ^ n : ℝ) - (3 / 2) * (s : ℝ) * ((3 ^ t : ℝ) - 1)) ∧
    ((∀ k : Fin s, w ∉ Submodule.euclideanDual (W (idx k))) →
      (TauCeti.ternaryWalsh ζ (charSpreadFun W idx) w).re = (3 / 2) * (s : ℝ)) ∧
    ((∃ k : Fin s, w ∈ Submodule.euclideanDual (W (idx k)) ∧ w ≠ 0) →
      (TauCeti.ternaryWalsh ζ (charSpreadFun W idx) w).re =
        -((3 ^ (t + 1) : ℝ) / 2) + (3 / 2) * (s : ℝ)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    rw [charSpreadFun_walsh_re_formula ht hW hidx hζ 0]
    simp only [↓reduceIte, Submodule.zero_mem, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  · intro hall
    have hw0 : w ≠ 0 := by
      rintro rfl
      exact hall ⟨0, by omega⟩ (Submodule.euclideanDual _).zero_mem
    rw [charSpreadFun_walsh_re_formula ht hW hidx hζ w, ite_eq_right (fun h ↦ absurd h hw0),
      zero_add]
    have hconst : ∀ k ∈ (Finset.univ : Finset (Fin s)),
        (if w ∈ Submodule.euclideanDual (W (idx k)) then
          -(3 / 2 : ℝ) * ((3 ^ t : ℝ) - 1)
        else (3 / 2 : ℝ)) = (3 / 2 : ℝ) := fun k _ ↦ by
      simp [hall k]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  · rintro ⟨k₀, hk₀, hw0⟩
    rw [charSpreadFun_walsh_re_formula ht hW hidx hζ w, ite_eq_right (fun h ↦ absurd h hw0),
      zero_add, ← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
    have hterm0 : (if w ∈ Submodule.euclideanDual (W (idx k₀)) then
        -(3 / 2 : ℝ) * ((3 ^ t : ℝ) - 1)
      else (3 / 2 : ℝ)) = -(3 / 2 : ℝ) * ((3 ^ t : ℝ) - 1) := by
      simp [hk₀]
    have hrest : (∑ k ∈ (Finset.univ : Finset (Fin s)).erase k₀,
        if w ∈ Submodule.euclideanDual (W (idx k)) then
          -(3 / 2 : ℝ) * ((3 ^ t : ℝ) - 1)
        else (3 / 2 : ℝ)) = ((s - 1 : ℕ) : ℝ) * (3 / 2 : ℝ) := by
      have hconst : ∀ k ∈ (Finset.univ : Finset (Fin s)).erase k₀,
          (if w ∈ Submodule.euclideanDual (W (idx k)) then
            -(3 / 2 : ℝ) * ((3 ^ t : ℝ) - 1)
          else (3 / 2 : ℝ)) = (3 / 2 : ℝ) := by
        intro k hk
        have hne : k ≠ k₀ := (Finset.mem_erase.mp hk).1
        have hdisj := disjoint_euclideanDual_spread hn (hW.1 (idx k)) (hW.1 (idx k₀))
          (hW.2.1 (hidx.ne hne))
        have hnot : w ∉ Submodule.euclideanDual (W (idx k)) := fun hwk ↦
          hw0 (Submodule.disjoint_def.mp hdisj w hwk hk₀)
        simp [hnot]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    rw [hterm0, hrest, Nat.cast_sub hs, Nat.cast_one, pow_succ]
    ring

/-- Real part of the ternary Walsh transform $\hat{f}(w)$ at $w = 0$. -/
theorem charSpreadFun_walsh_re_zero {n t s : ℕ} {κ : Type*}
    (hn : n = 2 * t) (ht : 1 ≤ t) (hs : 1 ≤ s)
    {W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)}
    (hW : SubspaceCode.IsPartialSpreadFamily t W)
    {idx : Fin s → κ} (hidx : Function.Injective idx)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) :
    (TauCeti.ternaryWalsh ζ (charSpreadFun W idx) 0).re =
      (3 ^ n : ℝ) - (3 / 2) * (s : ℝ) * ((3 ^ t : ℝ) - 1) :=
  (charSpreadFun_walsh_re hn ht hs hW hidx hζ 0).1 rfl

/-- Real part of the ternary Walsh transform $\hat{f}(w)$ when $w \notin W_{i_k}^\perp$ for all
$k \in \{1, \dots, s\}$. -/
theorem charSpreadFun_walsh_re_notMem_dual {n t s : ℕ} {κ : Type*}
    (hn : n = 2 * t) (ht : 1 ≤ t) (hs : 1 ≤ s)
    {W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)}
    (hW : SubspaceCode.IsPartialSpreadFamily t W)
    {idx : Fin s → κ} (hidx : Function.Injective idx)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) {w : Fin n → ZMod 3}
    (hw : ∀ k : Fin s, w ∉ Submodule.euclideanDual (W (idx k))) :
    (TauCeti.ternaryWalsh ζ (charSpreadFun W idx) w).re = (3 / 2) * (s : ℝ) :=
  (charSpreadFun_walsh_re hn ht hs hW hidx hζ w).2.1 hw

/-- Real part of the ternary Walsh transform $\hat{f}(w)$ when $w \in W_{i_k}^\perp \setminus \{0\}$
for some $k \in \{1, \dots, s\}$. -/
theorem charSpreadFun_walsh_re_mem_dual {n t s : ℕ} {κ : Type*}
    (hn : n = 2 * t) (ht : 1 ≤ t) (hs : 1 ≤ s)
    {W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)}
    (hW : SubspaceCode.IsPartialSpreadFamily t W)
    {idx : Fin s → κ} (hidx : Function.Injective idx)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) {w : Fin n → ZMod 3}
    (hw : ∃ k : Fin s, w ∈ Submodule.euclideanDual (W (idx k)) ∧ w ≠ 0) :
    (TauCeti.ternaryWalsh ζ (charSpreadFun W idx) w).re =
      -((3 ^ (t + 1) : ℝ) / 2) + (3 / 2) * (s : ℝ) :=
  (charSpreadFun_walsh_re hn ht hs hW hidx hζ w).2.2 hw

/-- The generic evaluation code $\mathscr{C}_f$ over $\mathbb{F}_3^n$ has length $3^n - 1$. -/
theorem charSpreadCode_length (n : ℕ) :
    Fintype.card {x : Fin n → ZMod 3 // x ≠ 0} = 3 ^ n - 1 := by
  rw [TauCeti.card_nonzeroFinVec, ZMod.card]

/-- For $1 \le t$ and $1 \le s$, the generic evaluation code $\mathscr{C}_f$ of
`charSpreadFun W idx` has dimension $n + 1$. -/
theorem charSpreadCode_finrank {n t s : ℕ} {κ : Type*}
    (ht : 1 ≤ t) (hs : 1 ≤ s)
    {W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)}
    (hW : SubspaceCode.IsPartialSpreadFamily t W)
    {idx : Fin s → κ} (hidx : Function.Injective idx) :
    Module.finrank (ZMod 3)
      (TauCeti.genericEvalCode (ZMod 3) n (charSpreadFun W idx)) = n + 1 :=
  TauCeti.finrank_genericEvalCode_of_not_linear
    (charSpreadFun_zero W idx) (charSpreadFun_not_linear ht hs hW hidx)

private lemma card_filter_eq_cast {α : Type*} (S : Finset α) (g : α → ℝ) (c : ℕ)
    (hg : ∀ x ∈ S, g x = (c : ℝ)) (k : ℕ) :
    (S.filter (fun x ↦ g x = (k : ℝ))).card = if k = c then S.card else 0 := by
  classical
  split_ifs with hkc
  · subst hkc
    rw [Finset.filter_true_of_mem hg]
  · rw [Finset.filter_false_of_mem
      (fun x hx heq ↦ hkc (Nat.cast_injective (heq.symm.trans (hg x hx)))), Finset.card_empty]

private lemma card_dual_union_ne_zero {n t s : ℕ} {κ : Type*}
    (hn : n = 2 * t)
    {W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)}
    (hW : SubspaceCode.IsPartialSpreadFamily t W)
    {idx : Fin s → κ} (hidx : Function.Injective idx)
    [DecidablePred (fun w : Fin n → ZMod 3 ↦
      ∃ k : Fin s, w ∈ Submodule.euclideanDual (W (idx k)) ∧ w ≠ 0)] :
    (Finset.univ.filter (fun w : Fin n → ZMod 3 ↦
      ∃ k : Fin s, w ∈ Submodule.euclideanDual (W (idx k)) ∧ w ≠ 0)).card =
      s * (3 ^ t - 1) := by
  classical
  let piece : Fin s → Finset (Fin n → ZMod 3) :=
    fun k ↦ Finset.univ.filter (fun w ↦ w ∈ Submodule.euclideanDual (W (idx k)) ∧ w ≠ 0)
  have heq : Finset.univ.filter (fun w : Fin n → ZMod 3 ↦
      ∃ k : Fin s, w ∈ Submodule.euclideanDual (W (idx k)) ∧ w ≠ 0) =
      Finset.univ.biUnion piece := by
    ext w
    simp [piece]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin s)) : Set (Fin s)) piece := by
    intro k₁ _ k₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro w hw₁ hw₂
    have h1 := (Finset.mem_filter.mp hw₁).2
    have h2 := (Finset.mem_filter.mp hw₂).2
    have hdj := disjoint_euclideanDual_spread hn (hW.1 (idx k₁)) (hW.1 (idx k₂))
      (hW.2.1 (hidx.ne hne))
    exact h1.2 (Submodule.disjoint_def.mp hdj w h1.1 h2.1)
  have hconst : ∀ k ∈ (Finset.univ : Finset (Fin s)), (piece k).card = 3 ^ t - 1 := fun k _ ↦ by
    rw [card_filter_mem_ne_zero, finrank_euclideanDual_spread hn (W (idx k)) (hW.1 (idx k))]
  rw [heq, Finset.card_biUnion hdisj, Finset.sum_congr rfl hconst, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Exact sum-of-indicators weight distribution formula for the generic evaluation code
$\mathscr{C}_f$ of `charSpreadFun W idx`, valid for every $k \in \mathbb{N}$ (including parameter
regimes where weights collide). -/
theorem charSpreadCode_weightDistribution {n t s : ℕ} {κ : Type*}
    (hn : n = 2 * t) (ht : 1 ≤ t) (hs : 1 ≤ s)
    {W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)}
    (hW : SubspaceCode.IsPartialSpreadFamily t W)
    {idx : Fin s → κ} (hidx : Function.Injective idx) (k : ℕ) :
    Set.weightDistribution
        (TauCeti.genericEvalCode (ZMod 3) n (charSpreadFun W idx) :
          Set ({x : Fin n → ZMod 3 // x ≠ 0} → ZMod 3)) k =
      (if k = 0 then 1 else 0) +
      (if k = s * (3 ^ t - 1) then 2 else 0) +
      (if k = 3 ^ n - 3 ^ (n - 1) then 3 ^ n - 1 else 0) +
      (if k = 3 ^ n - 3 ^ (n - 1) - s then 2 * (3 ^ t + 1 - s) * (3 ^ t - 1) else 0) +
      (if k = 3 ^ n - 3 ^ (n - 1) + 3 ^ t - s then 2 * s * (3 ^ t - 1) else 0) := by
  classical
  let ζ := ZMod.stdAddChar (N := 3) 1
  have hζ : IsPrimitiveRoot ζ 3 := TauCeti.isPrimitiveRoot_stdAddChar_one_three
  have hf0 : charSpreadFun W idx 0 = 0 := charSpreadFun_zero W idx
  have hfnlin := charSpreadFun_not_linear ht hs hW hidx
  rw [TauCeti.weightDistribution_genericEvalCode_eq_add hf0 hfnlin hζ k]
  let g : (Fin n → ZMod 3) → ℝ :=
    fun w ↦ 2 * ((3 ^ (n - 1) : ℝ) - (TauCeti.ternaryWalsh ζ (charSpreadFun W idx) w).re / 3)
  let S₀ : Finset (Fin n → ZMod 3) := {0}
  let S_in : Finset (Fin n → ZMod 3) := Finset.univ.filter (fun w ↦
    ∃ j : Fin s, w ∈ Submodule.euclideanDual (W (idx j)) ∧ w ≠ 0)
  let S_out : Finset (Fin n → ZMod 3) := Finset.univ.filter (fun w ↦
    ∀ j : Fin s, w ∉ Submodule.euclideanDual (W (idx j)))
  have hdisj_0_in : Disjoint S₀ S_in := by
    rw [Finset.disjoint_left]
    intro w hw₀ hwin
    rw [Finset.mem_singleton] at hw₀
    exact (Finset.mem_filter.mp hwin).2.choose_spec.2 hw₀
  have hdisj_0in_out : Disjoint (S₀ ∪ S_in) S_out := by
    rw [Finset.disjoint_left]
    intro w hw₀in hwout
    have hall := (Finset.mem_filter.mp hwout).2
    rcases Finset.mem_union.mp hw₀in with hw₀ | hwin
    · rw [Finset.mem_singleton] at hw₀
      subst hw₀
      exact hall ⟨0, by omega⟩ (Submodule.euclideanDual _).zero_mem
    · obtain ⟨j, hj, _⟩ := (Finset.mem_filter.mp hwin).2
      exact hall j hj
  have hunion : S₀ ∪ S_in ∪ S_out = Finset.univ := by
    ext w
    simp only [S₀, S_in, S_out, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true]
    by_cases hw0 : w = 0
    · exact Or.inl (Or.inl hw0)
    · by_cases hex : ∃ j : Fin s, w ∈ Submodule.euclideanDual (W (idx j))
      · obtain ⟨j, hj⟩ := hex
        exact Or.inl (Or.inr ⟨j, hj, hw0⟩)
      · push Not at hex
        exact Or.inr hex
  have hcard_in : S_in.card = s * (3 ^ t - 1) := card_dual_union_ne_zero hn hW hidx
  have hs_le : s ≤ 3 ^ t + 1 := le_three_pow_succ_of_injective hn ht hW hidx
  have h1t : 1 ≤ 3 ^ t := Nat.one_le_pow t 3 (by decide)
  have h1n : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
  have hcard_out : S_out.card = (3 ^ t + 1 - s) * (3 ^ t - 1) := by
    have htot : (S₀ ∪ S_in ∪ S_out).card = (Finset.univ : Finset (Fin n → ZMod 3)).card :=
      congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj_0in_out, Finset.card_union_of_disjoint hdisj_0_in,
      Finset.card_singleton, hcard_in, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      ZMod.card] at htot
    have hprod : (3 ^ t + 1) * (3 ^ t - 1) = 3 ^ n - 1 := by
      apply Nat.cast_injective (R := ℤ)
      rw [Nat.cast_mul, Nat.cast_sub h1t, Nat.cast_sub h1n, hn, two_mul, pow_add]
      push_cast
      ring
    have hsplit : (3 ^ t + 1 - s) * (3 ^ t - 1) + s * (3 ^ t - 1) = (3 ^ t + 1) * (3 ^ t - 1) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hs_le]
    omega
  have hpow : 3 ^ n = 3 * 3 ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ m => simp [pow_succ']
  have hpowR : (3 ^ n : ℝ) = 3 * (3 ^ (n - 1) : ℝ) := by exact_mod_cast hpow
  have hle1 : 3 ^ (n - 1) ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
  have h3t_le : 3 ^ t ≤ 3 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hs_sub : s ≤ 3 ^ n - 3 ^ (n - 1) := by
    calc s ≤ 3 ^ t + 1 := hs_le
      _ ≤ 3 ^ t + 3 ^ t := Nat.add_le_add_left h1t _
      _ ≤ 3 ^ (n - 1) + 3 ^ (n - 1) := Nat.add_le_add h3t_le h3t_le
      _ = 3 ^ n - 3 ^ (n - 1) := by omega
  have hg₀ : ∀ w ∈ S₀, g w = ((s * (3 ^ t - 1) : ℕ) : ℝ) := by
    intro w hw
    rw [Finset.mem_singleton] at hw
    subst hw
    dsimp [g]
    rw [charSpreadFun_walsh_re_zero hn ht hs hW hidx hζ,
      Nat.cast_mul, Nat.cast_sub h1t, Nat.cast_one, hpowR]
    push_cast
    ring
  have hg_in : ∀ w ∈ S_in, g w = ((3 ^ n - 3 ^ (n - 1) + 3 ^ t - s : ℕ) : ℝ) := by
    intro w hw
    dsimp [g]
    rw [charSpreadFun_walsh_re_mem_dual hn ht hs hW hidx hζ (Finset.mem_filter.mp hw).2,
      Nat.cast_sub (Nat.le_add_right_of_le hs_sub), Nat.cast_add, Nat.cast_sub hle1, pow_succ]
    simp only [Nat.cast_pow, Nat.cast_ofNat] at hpowR ⊢
    linarith
  have hg_out : ∀ w ∈ S_out, g w = ((3 ^ n - 3 ^ (n - 1) - s : ℕ) : ℝ) := by
    intro w hw
    dsimp [g]
    rw [charSpreadFun_walsh_re_notMem_dual hn ht hs hW hidx hζ (Finset.mem_filter.mp hw).2,
      Nat.cast_sub hs_sub, Nat.cast_sub hle1]
    simp only [Nat.cast_pow, Nat.cast_ofNat] at hpowR ⊢
    linarith
  have hdisj1 : Disjoint (S₀.filter (fun w ↦ g w = (k : ℝ)) ∪ S_in.filter (fun w ↦ g w = (k : ℝ)))
      (S_out.filter (fun w ↦ g w = (k : ℝ))) := by
    rw [← Finset.filter_union]
    exact Finset.disjoint_filter_filter hdisj_0in_out
  have hfilt_union : ((Finset.univ : Finset (Fin n → ZMod 3)).filter
      (fun w ↦ g w = (k : ℝ))).card =
      (S₀.filter (fun w ↦ g w = (k : ℝ))).card +
      (S_in.filter (fun w ↦ g w = (k : ℝ))).card +
      (S_out.filter (fun w ↦ g w = (k : ℝ))).card := by
    rw [← hunion, Finset.filter_union, Finset.filter_union,
      Finset.card_union_of_disjoint hdisj1,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_0_in)]
  change (if k = 0 then 1 else 0) + (if k = 3 ^ n - 3 ^ (n - 1) then 3 ^ n - 1 else 0) +
      2 * ((Finset.univ : Finset (Fin n → ZMod 3)).filter (fun w ↦ g w = (k : ℝ))).card = _
  rw [hfilt_union, card_filter_eq_cast S₀ g (s * (3 ^ t - 1)) hg₀ k,
    card_filter_eq_cast S_in g (3 ^ n - 3 ^ (n - 1) + 3 ^ t - s) hg_in k,
    card_filter_eq_cast S_out g (3 ^ n - 3 ^ (n - 1) - s) hg_out k,
    Finset.card_singleton, hcard_in, hcard_out]
  simp only [mul_add, mul_ite, mul_zero, mul_one, ← mul_assoc]
  abel

private lemma spread_three_pow_identities {n t : ℕ} (hn : n = 2 * t) (hn6 : 6 ≤ n) :
    3 ≤ t ∧ 3 ≤ 3 ^ (t - 2) ∧ 3 ^ t = 9 * 3 ^ (t - 2) ∧
      3 ^ (t + 1) = 27 * 3 ^ (t - 2) ∧ 3 ^ n = 81 * (3 ^ (t - 2)) ^ 2 ∧
      3 ^ n - 3 ^ (n - 1) = 54 * (3 ^ (t - 2)) ^ 2 := by
  have ht3 : 3 ≤ t := by omega
  have hM3 : 3 ≤ 3 ^ (t - 2) := by
    calc 3 = 3 ^ 1 := (pow_one 3).symm
      _ ≤ 3 ^ (t - 2) := Nat.pow_le_pow_right (by decide) (by omega)
  have ht_eq : 3 ^ t = 9 * 3 ^ (t - 2) := by
    have hsplit : t = (t - 2) + 2 := by omega
    conv_lhs => rw [hsplit, pow_add]
    ring
  have ht1_eq : 3 ^ (t + 1) = 27 * 3 ^ (t - 2) := by
    rw [pow_succ, ht_eq]
    ring
  have hn_eq : 3 ^ n = 81 * (3 ^ (t - 2)) ^ 2 := by
    rw [hn, two_mul, pow_add, ht_eq]
    ring
  have hsub_eq : 3 ^ n - 3 ^ (n - 1) = 54 * (3 ^ (t - 2)) ^ 2 := by
    have hpow : 3 ^ n = 3 * 3 ^ (n - 1) := by
      cases n with
      | zero => omega
      | succ m => simp [pow_succ']
    omega
  exact ⟨ht3, hM3, ht_eq, ht1_eq, hn_eq, hsub_eq⟩

/-- When $n = 2t \ge 6$ and $1 \le s \le 3^{t-2}$, the five nonzero-multiplicity weights of
$\mathscr{C}_f$ are strictly increasing:
$0 < s(3^t - 1) < 3^n - 3^{n-1} - s < 3^n - 3^{n-1} < 3^n - 3^{n-1} + 3^t - s$. -/
theorem charSpreadCode_weights_lt {n t s : ℕ}
    (hn : n = 2 * t) (hn6 : 6 ≤ n) (hs : 1 ≤ s) (hs_le : s ≤ 3 ^ (t - 2)) :
    0 < s * (3 ^ t - 1) ∧
      s * (3 ^ t - 1) < 3 ^ n - 3 ^ (n - 1) - s ∧
      3 ^ n - 3 ^ (n - 1) - s < 3 ^ n - 3 ^ (n - 1) ∧
      3 ^ n - 3 ^ (n - 1) < 3 ^ n - 3 ^ (n - 1) + 3 ^ t - s := by
  obtain ⟨_, hM3, ht_eq, _, _, hsub_eq⟩ := spread_three_pow_identities hn hn6
  set M := 3 ^ (t - 2)
  have h1 : 0 < s * (3 ^ t - 1) := by
    have : 26 ≤ 3 ^ t - 1 := by omega
    exact Nat.mul_pos hs (by omega)
  have hMM : M ≤ M ^ 2 := by
    rw [sq]
    exact Nat.le_mul_of_pos_left M (by omega)
  have hM2 : 9 ≤ M ^ 2 := by
    have : 3 * 3 ≤ M * M := Nat.mul_le_mul hM3 hM3
    linarith [sq M]
  have hm : s * (3 ^ t - 1) ≤ 9 * M ^ 2 := by
    have hle1 : s * (3 ^ t - 1) ≤ M * (9 * M) := by
      rw [ht_eq]
      exact Nat.mul_le_mul hs_le (Nat.sub_le _ _)
    linarith [show M * (9 * M) = 9 * M ^ 2 by ring]
  refine ⟨h1, ?_, ?_, ?_⟩
  · rw [hsub_eq]; omega
  · rw [hsub_eq]; omega
  · rw [hsub_eq, ht_eq]; omega

private lemma sum_five_indicators_of_lt {a b c d m₀ m₁ m₂ m₃ m₄ : ℕ}
    (h0a : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    ((if (0 : ℕ) = 0 then m₀ else 0) + (if 0 = a then m₁ else 0) +
      (if 0 = c then m₂ else 0) + (if 0 = b then m₃ else 0) + (if 0 = d then m₄ else 0) = m₀) ∧
    ((if a = 0 then m₀ else 0) + (if a = a then m₁ else 0) +
      (if a = c then m₂ else 0) + (if a = b then m₃ else 0) + (if a = d then m₄ else 0) = m₁) ∧
    ((if b = 0 then m₀ else 0) + (if b = a then m₁ else 0) +
      (if b = c then m₂ else 0) + (if b = b then m₃ else 0) + (if b = d then m₄ else 0) = m₃) ∧
    ((if c = 0 then m₀ else 0) + (if c = a then m₁ else 0) +
      (if c = c then m₂ else 0) + (if c = b then m₃ else 0) + (if c = d then m₄ else 0) = m₂) ∧
    ((if d = 0 then m₀ else 0) + (if d = a then m₁ else 0) +
      (if d = c then m₂ else 0) + (if d = b then m₃ else 0) + (if d = d then m₄ else 0) = m₄) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> split_ifs <;> omega

/-- Multiplicity $A_0(\mathscr{C}_f) = 1$ at weight $0$ when $n = 2t \ge 6$ and
$1 \le s \le 3^{t-2}$. -/
theorem charSpreadCode_weightDistribution_zero {n t s : ℕ} {κ : Type*}
    (hn : n = 2 * t) (hn6 : 6 ≤ n) (hs : 1 ≤ s) (hs_le : s ≤ 3 ^ (t - 2))
    {W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)}
    (hW : SubspaceCode.IsPartialSpreadFamily t W)
    {idx : Fin s → κ} (hidx : Function.Injective idx) :
    Set.weightDistribution
        (TauCeti.genericEvalCode (ZMod 3) n (charSpreadFun W idx) :
          Set ({x : Fin n → ZMod 3 // x ≠ 0} → ZMod 3)) 0 = 1 := by
  obtain ⟨h01, h12, h23, h34⟩ := charSpreadCode_weights_lt hn hn6 hs hs_le
  rw [charSpreadCode_weightDistribution hn (by omega) hs hW hidx]
  exact (sum_five_indicators_of_lt h01 h12 h23 h34).1

/-- Multiplicity $A_{s(3^t - 1)}(\mathscr{C}_f) = 2$ when $n = 2t \ge 6$ and
$1 \le s \le 3^{t-2}$. -/
theorem charSpreadCode_weightDistribution_minDist {n t s : ℕ} {κ : Type*}
    (hn : n = 2 * t) (hn6 : 6 ≤ n) (hs : 1 ≤ s) (hs_le : s ≤ 3 ^ (t - 2))
    {W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)}
    (hW : SubspaceCode.IsPartialSpreadFamily t W)
    {idx : Fin s → κ} (hidx : Function.Injective idx) :
    Set.weightDistribution
        (TauCeti.genericEvalCode (ZMod 3) n (charSpreadFun W idx) :
          Set ({x : Fin n → ZMod 3 // x ≠ 0} → ZMod 3))
        (s * (3 ^ t - 1)) = 2 := by
  obtain ⟨h01, h12, h23, h34⟩ := charSpreadCode_weights_lt hn hn6 hs hs_le
  rw [charSpreadCode_weightDistribution hn (by omega) hs hW hidx]
  exact (sum_five_indicators_of_lt h01 h12 h23 h34).2.1

/-- Multiplicity $A_{3^n - 3^{n-1} - s}(\mathscr{C}_f) = 2(3^t + 1 - s)(3^t - 1)$ when
$n = 2t \ge 6$ and $1 \le s \le 3^{t-2}$. -/
theorem charSpreadCode_weightDistribution_sub {n t s : ℕ} {κ : Type*}
    (hn : n = 2 * t) (hn6 : 6 ≤ n) (hs : 1 ≤ s) (hs_le : s ≤ 3 ^ (t - 2))
    {W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)}
    (hW : SubspaceCode.IsPartialSpreadFamily t W)
    {idx : Fin s → κ} (hidx : Function.Injective idx) :
    Set.weightDistribution
        (TauCeti.genericEvalCode (ZMod 3) n (charSpreadFun W idx) :
          Set ({x : Fin n → ZMod 3 // x ≠ 0} → ZMod 3))
        (3 ^ n - 3 ^ (n - 1) - s) =
      2 * (3 ^ t + 1 - s) * (3 ^ t - 1) := by
  obtain ⟨h01, h12, h23, h34⟩ := charSpreadCode_weights_lt hn hn6 hs hs_le
  rw [charSpreadCode_weightDistribution hn (by omega) hs hW hidx]
  exact (sum_five_indicators_of_lt h01 h12 h23 h34).2.2.1

/-- Multiplicity $A_{3^n - 3^{n-1}}(\mathscr{C}_f) = 3^n - 1$ when $n = 2t \ge 6$ and
$1 \le s \le 3^{t-2}$. -/
theorem charSpreadCode_weightDistribution_mid {n t s : ℕ} {κ : Type*}
    (hn : n = 2 * t) (hn6 : 6 ≤ n) (hs : 1 ≤ s) (hs_le : s ≤ 3 ^ (t - 2))
    {W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)}
    (hW : SubspaceCode.IsPartialSpreadFamily t W)
    {idx : Fin s → κ} (hidx : Function.Injective idx) :
    Set.weightDistribution
        (TauCeti.genericEvalCode (ZMod 3) n (charSpreadFun W idx) :
          Set ({x : Fin n → ZMod 3 // x ≠ 0} → ZMod 3))
        (3 ^ n - 3 ^ (n - 1)) = 3 ^ n - 1 := by
  obtain ⟨h01, h12, h23, h34⟩ := charSpreadCode_weights_lt hn hn6 hs hs_le
  rw [charSpreadCode_weightDistribution hn (by omega) hs hW hidx]
  exact (sum_five_indicators_of_lt h01 h12 h23 h34).2.2.2.1

/-- Multiplicity $A_{3^n - 3^{n-1} + 3^t - s}(\mathscr{C}_f) = 2s(3^t - 1)$ when $n = 2t \ge 6$
and $1 \le s \le 3^{t-2}$. -/
theorem charSpreadCode_weightDistribution_maxWeight {n t s : ℕ} {κ : Type*}
    (hn : n = 2 * t) (hn6 : 6 ≤ n) (hs : 1 ≤ s) (hs_le : s ≤ 3 ^ (t - 2))
    {W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)}
    (hW : SubspaceCode.IsPartialSpreadFamily t W)
    {idx : Fin s → κ} (hidx : Function.Injective idx) :
    Set.weightDistribution
        (TauCeti.genericEvalCode (ZMod 3) n (charSpreadFun W idx) :
          Set ({x : Fin n → ZMod 3 // x ≠ 0} → ZMod 3))
        (3 ^ n - 3 ^ (n - 1) + 3 ^ t - s) =
      2 * s * (3 ^ t - 1) := by
  obtain ⟨h01, h12, h23, h34⟩ := charSpreadCode_weights_lt hn hn6 hs hs_le
  rw [charSpreadCode_weightDistribution hn (by omega) hs hW hidx]
  exact (sum_five_indicators_of_lt h01 h12 h23 h34).2.2.2.2

/-- Vanishing of $A_k(\mathscr{C}_f)$ for all weights $k$ outside the five support weights. -/
theorem charSpreadCode_weightDistribution_eq_zero {n t s : ℕ} {κ : Type*}
    (hn : n = 2 * t) (ht : 1 ≤ t) (hs : 1 ≤ s)
    {W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)}
    (hW : SubspaceCode.IsPartialSpreadFamily t W)
    {idx : Fin s → κ} (hidx : Function.Injective idx) {k : ℕ}
    (hk0 : k ≠ 0) (hk1 : k ≠ s * (3 ^ t - 1))
    (hk2 : k ≠ 3 ^ n - 3 ^ (n - 1) - s) (hk3 : k ≠ 3 ^ n - 3 ^ (n - 1))
    (hk4 : k ≠ 3 ^ n - 3 ^ (n - 1) + 3 ^ t - s) :
    Set.weightDistribution
        (TauCeti.genericEvalCode (ZMod 3) n (charSpreadFun W idx) :
          Set ({x : Fin n → ZMod 3 // x ≠ 0} → ZMod 3)) k = 0 := by
  rw [charSpreadCode_weightDistribution hn ht hs hW hidx k]
  simp [hk0, hk1, hk2, hk3, hk4]

end WalshAndWeightDistribution

/-! ### 3. Walsh-Sum Inequalities, 1-Minimality, and Ashikhmin–Barg Violation -/

section MinimalityAndAshikhminBarg

private lemma walsh_re_neg {n s : ℕ} {κ : Type*}
    (W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)) (idx : Fin s → κ)
    (ζ : ℂ) (w : Fin n → ZMod 3) :
    (TauCeti.ternaryWalsh ζ (charSpreadFun W idx) (-w)).re =
      (TauCeti.ternaryWalsh ζ (charSpreadFun W idx) w).re := by
  rw [TauCeti.ternaryWalsh_def, TauCeti.ternaryWalsh_def, Complex.re_sum, Complex.re_sum]
  refine Fintype.sum_bijective Neg.neg neg_involutive.bijective _ _ fun x ↦ ?_
  rw [charSpreadFun_neg, neg_dotProduct, dotProduct_neg]

private lemma walsh_re_nonzero_cases {n t s : ℕ} {κ : Type*}
    (hn : n = 2 * t) (ht : 1 ≤ t) (hs : 1 ≤ s)
    {W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)}
    (hW : SubspaceCode.IsPartialSpreadFamily t W)
    {idx : Fin s → κ} (hidx : Function.Injective idx)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) {w : Fin n → ZMod 3} (hw : w ≠ 0) :
    (TauCeti.ternaryWalsh ζ (charSpreadFun W idx) w).re = (3 / 2) * (s : ℝ) ∨
      (TauCeti.ternaryWalsh ζ (charSpreadFun W idx) w).re =
        -((3 ^ (t + 1) : ℝ) / 2) + (3 / 2) * (s : ℝ) := by
  by_cases hex : ∃ k : Fin s, w ∈ Submodule.euclideanDual (W (idx k))
  · obtain ⟨k, hk⟩ := hex
    exact Or.inr (charSpreadFun_walsh_re_mem_dual hn ht hs hW hidx hζ ⟨k, hk, hw⟩)
  · push Not at hex
    exact Or.inl (charSpreadFun_walsh_re_notMem_dual hn ht hs hW hidx hζ hex)

private lemma walsh_re_nonzero_bounds {n t s : ℕ} {κ : Type*}
    (hn : n = 2 * t) (ht : 1 ≤ t) (hs : 1 ≤ s)
    {W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)}
    (hW : SubspaceCode.IsPartialSpreadFamily t W)
    {idx : Fin s → κ} (hidx : Function.Injective idx)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) {w : Fin n → ZMod 3} (hw : w ≠ 0) :
    -((3 ^ (t + 1) : ℝ) / 2) + (3 / 2) * (s : ℝ) ≤
        (TauCeti.ternaryWalsh ζ (charSpreadFun W idx) w).re ∧
      (TauCeti.ternaryWalsh ζ (charSpreadFun W idx) w).re ≤ (3 / 2) * (s : ℝ) := by
  have hpow : (0 : ℝ) < (3 ^ (t + 1) : ℝ) := by positivity
  rcases walsh_re_nonzero_cases hn ht hs hW hidx hζ hw with h | h <;> rw [h] <;>
    constructor <;> linarith

private lemma walsh_sum_zero_pair_ne {n t s : ℕ} {κ : Type*}
    (hn : n = 2 * t) (hn6 : 6 ≤ n) (hs : 1 ≤ s) (hs_ne1 : s ≠ 1)
    {W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)}
    (hW : SubspaceCode.IsPartialSpreadFamily t W)
    {idx : Fin s → κ} (hidx : Function.Injective idx)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) {w : Fin n → ZMod 3} (hw : w ≠ 0) :
    (TauCeti.ternaryWalsh ζ (charSpreadFun W idx) 0).re +
      (TauCeti.ternaryWalsh ζ (charSpreadFun W idx) w).re +
      (TauCeti.ternaryWalsh ζ (charSpreadFun W idx) (-w)).re ≠ (3 ^ n : ℝ) := by
  obtain ⟨_, hM3, ht_eq, ht1_eq, _, _⟩ := spread_three_pow_identities hn hn6
  have ht : 1 ≤ t := by omega
  have hs2 : (2 : ℝ) ≤ (s : ℝ) := by
    have : 2 ≤ s := by omega
    exact_mod_cast this
  have hM3R : (3 : ℝ) ≤ (3 ^ (t - 2) : ℝ) := by exact_mod_cast hM3
  have htR : (3 ^ t : ℝ) = 9 * (3 ^ (t - 2) : ℝ) := by exact_mod_cast ht_eq
  have ht1R : (3 ^ (t + 1) : ℝ) = 27 * (3 ^ (t - 2) : ℝ) := by exact_mod_cast ht1_eq
  rw [walsh_re_neg W idx ζ w, charSpreadFun_walsh_re_zero hn ht hs hW hidx hζ]
  rcases walsh_re_nonzero_cases hn ht hs hW hidx hζ hw with h | h <;> rw [h]
  · intro heq
    nlinarith
  · intro heq
    nlinarith

/-- First Heng–Ding–Zhou ternary Walsh-sum inequality for `charSpreadFun W idx`:
$\mathrm{Re}(\hat{f}(w_1)) + \mathrm{Re}(\hat{f}(w_2)) + \mathrm{Re}(\hat{f}(w_3)) \neq 3^n$
for all pairwise distinct $w_1, w_2, w_3 \in \mathbb{F}_3^n$ with $w_1 + w_2 + w_3 = 0$. -/
theorem charSpreadFun_walsh_sum_ne {n t s : ℕ} {κ : Type*}
    (hn : n = 2 * t) (hn6 : 6 ≤ n) (hs : 1 ≤ s)
    (hs_ne1 : s ≠ 1) (hs_ne_pow : s ≠ 3 ^ t) (hs_ne_succ : s ≠ 3 ^ t + 1)
    {W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)}
    (hW : SubspaceCode.IsPartialSpreadFamily t W)
    {idx : Fin s → κ} (hidx : Function.Injective idx)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    {w₁ w₂ w₃ : Fin n → ZMod 3}
    (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h23 : w₂ ≠ w₃)
    (hsum : w₁ + w₂ + w₃ = 0) :
    (TauCeti.ternaryWalsh ζ (charSpreadFun W idx) w₁).re +
      (TauCeti.ternaryWalsh ζ (charSpreadFun W idx) w₂).re +
      (TauCeti.ternaryWalsh ζ (charSpreadFun W idx) w₃).re ≠ (3 ^ n : ℝ) := by
  have ht : 1 ≤ t := by omega
  by_cases hw1 : w₁ = 0
  · subst hw1
    have hw2 : w₂ ≠ 0 := h12.symm
    have hw3 : w₃ = -w₂ := by
      calc w₃ = (0 + w₂ + w₃) - w₂ := by abel
        _ = -w₂ := by rw [hsum]; abel
    rw [hw3]
    exact walsh_sum_zero_pair_ne hn hn6 hs hs_ne1 hW hidx hζ hw2
  · by_cases hw2 : w₂ = 0
    · subst hw2
      have hw3 : w₃ ≠ 0 := h23.symm
      have hw1' : w₁ = -w₃ := by
        calc w₁ = (w₁ + 0 + w₃) - w₃ := by abel
          _ = -w₃ := by rw [hsum]; abel
      have hcomm :
          (TauCeti.ternaryWalsh ζ (charSpreadFun W idx) (-w₃)).re +
            (TauCeti.ternaryWalsh ζ (charSpreadFun W idx) 0).re +
            (TauCeti.ternaryWalsh ζ (charSpreadFun W idx) w₃).re =
          (TauCeti.ternaryWalsh ζ (charSpreadFun W idx) 0).re +
            (TauCeti.ternaryWalsh ζ (charSpreadFun W idx) w₃).re +
            (TauCeti.ternaryWalsh ζ (charSpreadFun W idx) (-w₃)).re := by ring
      rw [hw1', hcomm]
      exact walsh_sum_zero_pair_ne hn hn6 hs hs_ne1 hW hidx hζ hw3
    · by_cases hw3 : w₃ = 0
      · subst hw3
        have hw2' : w₂ = -w₁ := by
          calc w₂ = (w₁ + w₂ + 0) - w₁ := by abel
            _ = -w₁ := by rw [hsum]; abel
        have hcomm :
            (TauCeti.ternaryWalsh ζ (charSpreadFun W idx) w₁).re +
              (TauCeti.ternaryWalsh ζ (charSpreadFun W idx) (-w₁)).re +
              (TauCeti.ternaryWalsh ζ (charSpreadFun W idx) 0).re =
            (TauCeti.ternaryWalsh ζ (charSpreadFun W idx) 0).re +
              (TauCeti.ternaryWalsh ζ (charSpreadFun W idx) w₁).re +
              (TauCeti.ternaryWalsh ζ (charSpreadFun W idx) (-w₁)).re := by ring
        rw [hw2', hcomm]
        exact walsh_sum_zero_pair_ne hn hn6 hs hs_ne1 hW hidx hζ hw1
      · have hs_le : s ≤ 3 ^ t + 1 := le_three_pow_succ_of_injective hn ht hW hidx
        have hs_lt : s < 3 ^ t := by omega
        obtain ⟨_, hM3, ht_eq, _, hn_eq, _⟩ := spread_three_pow_identities hn hn6
        have hM3R : (3 : ℝ) ≤ (3 ^ (t - 2) : ℝ) := by exact_mod_cast hM3
        have htR : (3 ^ t : ℝ) = 9 * (3 ^ (t - 2) : ℝ) := by exact_mod_cast ht_eq
        have hnR : (3 ^ n : ℝ) = 81 * (3 ^ (t - 2) : ℝ) ^ 2 := by exact_mod_cast hn_eq
        have hsR : (s : ℝ) < (3 ^ t : ℝ) := by exact_mod_cast hs_lt
        have hb1 := (walsh_re_nonzero_bounds hn ht hs hW hidx hζ hw1).2
        have hb2 := (walsh_re_nonzero_bounds hn ht hs hW hidx hζ hw2).2
        have hb3 := (walsh_re_nonzero_bounds hn ht hs hW hidx hζ hw3).2
        intro heq
        nlinarith [show w₁ ≠ w₃ from h13]

private lemma walsh_diff_first_zero_ne {n t s : ℕ} {κ : Type*}
    (hn : n = 2 * t) (hn6 : 6 ≤ n) (hs : 1 ≤ s) (hs_ne1 : s ≠ 1)
    {W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)}
    (hW : SubspaceCode.IsPartialSpreadFamily t W)
    {idx : Fin s → κ} (hidx : Function.Injective idx)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) {w : Fin n → ZMod 3} (hw : w ≠ 0) :
    (TauCeti.ternaryWalsh ζ (charSpreadFun W idx) 0).re +
      (TauCeti.ternaryWalsh ζ (charSpreadFun W idx) (-w)).re -
      2 * (TauCeti.ternaryWalsh ζ (charSpreadFun W idx) w).re ≠ (3 ^ n : ℝ) := by
  obtain ⟨_, hM3, ht_eq, _, _, _⟩ := spread_three_pow_identities hn hn6
  have ht : 1 ≤ t := by omega
  have hM3R : (3 : ℝ) ≤ (3 ^ (t - 2) : ℝ) := by exact_mod_cast hM3
  have htR : (3 ^ t : ℝ) = 9 * (3 ^ (t - 2) : ℝ) := by exact_mod_cast ht_eq
  have hs1R : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hs_ne1R : (s : ℝ) ≠ 1 := by exact_mod_cast hs_ne1
  have ht1_split : (3 ^ (t + 1) : ℝ) = 3 * (3 ^ t : ℝ) := by
    rw [pow_succ]
    ring
  rw [walsh_re_neg W idx ζ w, charSpreadFun_walsh_re_zero hn ht hs hW hidx hζ]
  rcases walsh_re_nonzero_cases hn ht hs hW hidx hζ hw with h | h <;> rw [h]
  · intro heq
    nlinarith
  · intro heq
    rw [ht1_split] at heq
    have hmul : 3 * (3 ^ t : ℝ) * ((s : ℝ) - 1) = 0 := by linarith
    have hpos : (0 : ℝ) < 3 * (3 ^ t : ℝ) := by positivity
    rcases mul_eq_zero.mp hmul with h0 | h0
    · linarith
    · exact hs_ne1R (sub_eq_zero.mp h0)

/-- Second Heng–Ding–Zhou ternary Walsh-sum inequality for `charSpreadFun W idx`:
$\mathrm{Re}(\hat{f}(w_1)) + \mathrm{Re}(\hat{f}(w_2)) - 2\,\mathrm{Re}(\hat{f}(w_3)) \neq 3^n$
for all pairwise distinct $w_1, w_2, w_3 \in \mathbb{F}_3^n$ with $w_1 + w_2 + w_3 = 0$. -/
theorem charSpreadFun_walsh_diff_ne {n t s : ℕ} {κ : Type*}
    (hn : n = 2 * t) (hn6 : 6 ≤ n) (hs : 1 ≤ s)
    (hs_ne1 : s ≠ 1) (hs_ne_pow : s ≠ 3 ^ t) (hs_ne_succ : s ≠ 3 ^ t + 1)
    {W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)}
    (hW : SubspaceCode.IsPartialSpreadFamily t W)
    {idx : Fin s → κ} (hidx : Function.Injective idx)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    {w₁ w₂ w₃ : Fin n → ZMod 3}
    (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h23 : w₂ ≠ w₃)
    (hsum : w₁ + w₂ + w₃ = 0) :
    (TauCeti.ternaryWalsh ζ (charSpreadFun W idx) w₁).re +
      (TauCeti.ternaryWalsh ζ (charSpreadFun W idx) w₂).re -
      2 * (TauCeti.ternaryWalsh ζ (charSpreadFun W idx) w₃).re ≠ (3 ^ n : ℝ) := by
  have ht : 1 ≤ t := by omega
  by_cases hw1 : w₁ = 0
  · subst hw1
    have hw3 : w₃ ≠ 0 := h13.symm
    have hw2 : w₂ = -w₃ := by
      calc w₂ = (0 + w₂ + w₃) - w₃ := by abel
        _ = -w₃ := by rw [hsum]; abel
    rw [hw2]
    exact walsh_diff_first_zero_ne hn hn6 hs hs_ne1 hW hidx hζ hw3
  · by_cases hw2 : w₂ = 0
    · subst hw2
      have hw3 : w₃ ≠ 0 := h23.symm
      have hw1' : w₁ = -w₃ := by
        calc w₁ = (w₁ + 0 + w₃) - w₃ := by abel
          _ = -w₃ := by rw [hsum]; abel
      rw [hw1', add_comm (TauCeti.ternaryWalsh ζ (charSpreadFun W idx) (-w₃)).re]
      exact walsh_diff_first_zero_ne hn hn6 hs hs_ne1 hW hidx hζ hw3
    · by_cases hw3 : w₃ = 0
      · subst hw3
        have hw2' : w₂ = -w₁ := by
          calc w₂ = (w₁ + w₂ + 0) - w₁ := by abel
            _ = -w₁ := by rw [hsum]; abel
        rw [hw2', walsh_re_neg W idx ζ w₁,
          charSpreadFun_walsh_re_zero hn ht hs hW hidx hζ]
        have hs_ne_powR : (s : ℝ) ≠ (3 ^ t : ℝ) := by exact_mod_cast hs_ne_pow
        have hs_ne_succR : (s : ℝ) ≠ (3 ^ t : ℝ) + 1 := by exact_mod_cast hs_ne_succ
        have hn_split : (3 ^ n : ℝ) = (3 ^ t : ℝ) * (3 ^ t : ℝ) := by
          rw [hn, two_mul, pow_add]
        have ht1_split : (3 ^ (t + 1) : ℝ) = 3 * (3 ^ t : ℝ) := by
          rw [pow_succ, mul_comm]
        have hpos : (0 : ℝ) < 3 * (3 ^ t : ℝ) := by positivity
        rcases walsh_re_nonzero_cases hn ht hs hW hidx hζ hw1 with h | h <;> rw [h]
        · intro heq
          apply hs_ne_powR
          have hmul : 3 * (3 ^ t : ℝ) * ((s : ℝ) - (3 ^ t : ℝ)) = 0 := by linarith
          rcases mul_eq_zero.mp hmul with h0 | h0
          · linarith
          · exact sub_eq_zero.mp h0
        · intro heq
          apply hs_ne_succR
          have hmul : 3 * (3 ^ t : ℝ) * ((s : ℝ) - ((3 ^ t : ℝ) + 1)) = 0 := by linarith
          rcases mul_eq_zero.mp hmul with h0 | h0
          · linarith
          · exact sub_eq_zero.mp h0
      · obtain ⟨_, hM3, _, ht1_eq, hn_eq, _⟩ := spread_three_pow_identities hn hn6
        have hM3R : (3 : ℝ) ≤ (3 ^ (t - 2) : ℝ) := by exact_mod_cast hM3
        have ht1R : (3 ^ (t + 1) : ℝ) = 27 * (3 ^ (t - 2) : ℝ) := by exact_mod_cast ht1_eq
        have hnR : (3 ^ n : ℝ) = 81 * (3 ^ (t - 2) : ℝ) ^ 2 := by exact_mod_cast hn_eq
        have hb1 := (walsh_re_nonzero_bounds hn ht hs hW hidx hζ hw1).2
        have hb2 := (walsh_re_nonzero_bounds hn ht hs hW hidx hζ hw2).2
        have hb3 := (walsh_re_nonzero_bounds hn ht hs hW hidx hζ hw3).1
        intro heq
        nlinarith [show w₁ ≠ w₂ from h12]

/-- For $n = 2t \ge 6$ and $s \notin \{1, 3^t, 3^t + 1\}$, the generic evaluation code
$\mathscr{C}_f$ of `charSpreadFun W idx` is a $[3^n - 1, n + 1]$ $1$-minimal linear code
over $\mathbb{F}_3$. -/
theorem charSpreadCode_isMinimalCode {n t s : ℕ} {κ : Type*}
    (hn : n = 2 * t) (hn6 : 6 ≤ n) (hs : 1 ≤ s)
    (hs_ne1 : s ≠ 1) (hs_ne_pow : s ≠ 3 ^ t) (hs_ne_succ : s ≠ 3 ^ t + 1)
    {W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)}
    (hW : SubspaceCode.IsPartialSpreadFamily t W)
    {idx : Fin s → κ} (hidx : Function.Injective idx) :
    Fintype.card {x : Fin n → ZMod 3 // x ≠ 0} = 3 ^ n - 1 ∧
      Module.finrank (ZMod 3)
        (TauCeti.genericEvalCode (ZMod 3) n (charSpreadFun W idx)) = n + 1 ∧
      (TauCeti.genericEvalCode (ZMod 3) n (charSpreadFun W idx)).IsMinimalCode 1 := by
  have ht : 1 ≤ t := by omega
  refine ⟨charSpreadCode_length n, charSpreadCode_finrank ht hs hW hidx, ?_⟩
  rw [TauCeti.isMinimalCode_one_genericEvalCode_iff
    (charSpreadFun_zero W idx) (charSpreadFun_not_linear ht hs hW hidx)
    TauCeti.isPrimitiveRoot_stdAddChar_one_three]
  intro w₁ w₂ w₃ h12 h13 h23 hsum
  exact ⟨charSpreadFun_walsh_sum_ne hn hn6 hs hs_ne1 hs_ne_pow hs_ne_succ hW hidx
      TauCeti.isPrimitiveRoot_stdAddChar_one_three h12 h13 h23 hsum,
    charSpreadFun_walsh_diff_ne hn hn6 hs hs_ne1 hs_ne_pow hs_ne_succ hW hidx
      TauCeti.isPrimitiveRoot_stdAddChar_one_three h12 h13 h23 hsum⟩

private lemma charSpreadCode_ne_bot {n t s : ℕ} {κ : Type*}
    (ht : 1 ≤ t) (hs : 1 ≤ s)
    {W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)}
    (hW : SubspaceCode.IsPartialSpreadFamily t W)
    {idx : Fin s → κ} (hidx : Function.Injective idx) :
    TauCeti.genericEvalCode (ZMod 3) n (charSpreadFun W idx) ≠ ⊥ := by
  intro hbot
  have hdim := charSpreadCode_finrank ht hs hW hidx
  rw [hbot, finrank_bot] at hdim
  omega

/-- Minimum Hamming distance $w_{\min}(\mathscr{C}_f) = s(3^t - 1)$ when $n = 2t \ge 6$ and
$1 \le s \le 3^{t-2}$. -/
theorem charSpreadCode_minDist_eq {n t s : ℕ} {κ : Type*}
    (hn : n = 2 * t) (hn6 : 6 ≤ n) (hs : 1 ≤ s) (hs_le : s ≤ 3 ^ (t - 2))
    {W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)}
    (hW : SubspaceCode.IsPartialSpreadFamily t W)
    {idx : Fin s → κ} (hidx : Function.Injective idx) :
    Set.hammingMinDist
        (TauCeti.genericEvalCode (ZMod 3) n (charSpreadFun W idx) :
          Set ({x : Fin n → ZMod 3 // x ≠ 0} → ZMod 3)) =
      s * (3 ^ t - 1) := by
  have ht : 1 ≤ t := by omega
  let C := TauCeti.genericEvalCode (ZMod 3) n (charSpreadFun W idx)
  have hC : C ≠ ⊥ := charSpreadCode_ne_bot ht hs hW hidx
  have hE : C.toAddSubgroup ≠ ⊥ := fun h ↦ hC (Submodule.ext fun x ↦ by
    have hx := SetLike.ext_iff.mp h x
    simpa using hx)
  have hCfin : (C : Set ({x : Fin n → ZMod 3 // x ≠ 0} → ZMod 3)).Finite := Set.toFinite _
  obtain ⟨h01, h12, h23, h34⟩ := charSpreadCode_weights_lt hn hn6 hs hs_le
  apply le_antisymm
  · have hne0 : Set.weightDistribution
        (C : Set ({x : Fin n → ZMod 3 // x ≠ 0} → ZMod 3)) (s * (3 ^ t - 1)) ≠ 0 := by
      rw [charSpreadCode_weightDistribution_minDist hn hn6 hs hs_le hW hidx]
      decide
    obtain ⟨c, hcC, hcw⟩ := (Set.weightDistribution_ne_zero_iff hCfin).mp hne0
    have hc0 : c ≠ 0 := by
      intro h0
      rw [h0, hammingNorm_zero] at hcw
      omega
    exact hcw ▸ Set.hammingMinDist_le_hammingNorm C.zero_mem hcC hc0
  · refine (Set.le_hammingMinDist_iff_hammingNorm hE).mpr fun c hcC hc0 ↦ ?_
    have hkne0 : hammingNorm c ≠ 0 := hammingNorm_ne_zero_iff.mpr hc0
    have hwd : Set.weightDistribution
        (C : Set ({x : Fin n → ZMod 3 // x ≠ 0} → ZMod 3)) (hammingNorm c) ≠ 0 :=
      (Set.weightDistribution_ne_zero_iff hCfin).mpr ⟨c, hcC, rfl⟩
    by_contra hlt
    push Not at hlt
    apply hwd
    exact charSpreadCode_weightDistribution_eq_zero hn ht hs hW hidx hkne0
      (by omega) (by omega) (by omega) (by omega)

/-- Maximum nonzero Hamming weight $w_{\max}(\mathscr{C}_f) = 3^n - 3^{n-1} + 3^t - s$ when
$n = 2t \ge 6$ and $1 \le s \le 3^{t-2}$. -/
theorem charSpreadCode_maxNonzeroWeight_eq {n t s : ℕ} {κ : Type*}
    (hn : n = 2 * t) (hn6 : 6 ≤ n) (hs : 1 ≤ s) (hs_le : s ≤ 3 ^ (t - 2))
    {W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)}
    (hW : SubspaceCode.IsPartialSpreadFamily t W)
    {idx : Fin s → κ} (hidx : Function.Injective idx) :
    TauCeti.maxNonzeroWeight
        (TauCeti.genericEvalCode (ZMod 3) n (charSpreadFun W idx)) =
      3 ^ n - 3 ^ (n - 1) + 3 ^ t - s := by
  have ht : 1 ≤ t := by omega
  let C := TauCeti.genericEvalCode (ZMod 3) n (charSpreadFun W idx)
  have hCfin : (C : Set ({x : Fin n → ZMod 3 // x ≠ 0} → ZMod 3)).Finite := Set.toFinite _
  obtain ⟨h01, h12, h23, h34⟩ := charSpreadCode_weights_lt hn hn6 hs hs_le
  apply le_antisymm
  · refine PaperLib.InformationTheory.Cryptography.maxNonzeroWeight_le_iff.mpr fun c hcC hc0 ↦ ?_
    have hkne0 : hammingNorm c ≠ 0 := hammingNorm_ne_zero_iff.mpr hc0
    have hwd : Set.weightDistribution
        (C : Set ({x : Fin n → ZMod 3 // x ≠ 0} → ZMod 3)) (hammingNorm c) ≠ 0 :=
      (Set.weightDistribution_ne_zero_iff hCfin).mpr ⟨c, hcC, rfl⟩
    by_contra hgt
    push Not at hgt
    apply hwd
    exact charSpreadCode_weightDistribution_eq_zero hn ht hs hW hidx hkne0
      (by omega) (by omega) (by omega) (by omega)
  · have hne0 : Set.weightDistribution
        (C : Set ({x : Fin n → ZMod 3 // x ≠ 0} → ZMod 3))
        (3 ^ n - 3 ^ (n - 1) + 3 ^ t - s) ≠ 0 := by
      rw [charSpreadCode_weightDistribution_maxWeight hn hn6 hs hs_le hW hidx]
      have : 26 ≤ 3 ^ t - 1 := by
        obtain ⟨_, hM3, ht_eq, _, _, _⟩ := spread_three_pow_identities hn hn6
        omega
      exact Nat.mul_ne_zero (Nat.mul_ne_zero (by decide) (by omega)) (by omega)
    obtain ⟨c, hcC, hcw⟩ := (Set.weightDistribution_ne_zero_iff hCfin).mp hne0
    exact hcw ▸ PaperLib.InformationTheory.Cryptography.hammingNorm_le_maxNonzeroWeight hcC

/-- Violation of the Ashikhmin–Barg condition: when $n = 2t \ge 6$ and $1 \le s \le 3^{t-2}$,
the code $\mathscr{C}_f$ satisfies $w_{\min} / w_{\max} \le 1/3 < 2/3$. -/
theorem charSpreadCode_violates_ashikhminBarg {n t s : ℕ} {κ : Type*}
    (hn : n = 2 * t) (hn6 : 6 ≤ n) (hs : 1 ≤ s) (hs_le : s ≤ 3 ^ (t - 2))
    {W : κ → Submodule (ZMod 3) (Fin n → ZMod 3)}
    (hW : SubspaceCode.IsPartialSpreadFamily t W)
    {idx : Fin s → κ} (hidx : Function.Injective idx) :
    (Set.hammingMinDist
        (TauCeti.genericEvalCode (ZMod 3) n (charSpreadFun W idx) :
          Set ({x : Fin n → ZMod 3 // x ≠ 0} → ZMod 3)) : ℝ) /
      (TauCeti.maxNonzeroWeight
        (TauCeti.genericEvalCode (ZMod 3) n (charSpreadFun W idx)) : ℝ) ≤ 1 / 3 ∧
    (Set.hammingMinDist
        (TauCeti.genericEvalCode (ZMod 3) n (charSpreadFun W idx) :
          Set ({x : Fin n → ZMod 3 // x ≠ 0} → ZMod 3)) : ℝ) /
      (TauCeti.maxNonzeroWeight
        (TauCeti.genericEvalCode (ZMod 3) n (charSpreadFun W idx)) : ℝ) < 2 / 3 := by
  rw [charSpreadCode_minDist_eq hn hn6 hs hs_le hW hidx,
    charSpreadCode_maxNonzeroWeight_eq hn hn6 hs hs_le hW hidx]
  obtain ⟨h01, h12, h23, h34⟩ := charSpreadCode_weights_lt hn hn6 hs hs_le
  obtain ⟨_, hM3, ht_eq, _, _, hsub_eq⟩ := spread_three_pow_identities hn hn6
  have hden_pos : (0 : ℝ) < ((3 ^ n - 3 ^ (n - 1) + 3 ^ t - s : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < 3 ^ n - 3 ^ (n - 1) + 3 ^ t - s)
  have hnat : 3 * (s * (3 ^ t - 1)) ≤ 3 ^ n - 3 ^ (n - 1) + 3 ^ t - s := by
    set M := 3 ^ (t - 2)
    have hmul1 : s * (3 ^ t - 1) ≤ M * (9 * M) := by
      rw [ht_eq]
      exact Nat.mul_le_mul hs_le (Nat.sub_le _ _)
    have hmul2 : 3 * (s * (3 ^ t - 1)) ≤ 27 * M ^ 2 := by
      calc 3 * (s * (3 ^ t - 1)) ≤ 3 * (M * (9 * M)) := Nat.mul_le_mul_left 3 hmul1
        _ = 27 * M ^ 2 := by ring
    have hM2 : M ≤ M ^ 2 := by
      rw [sq]
      exact Nat.le_mul_of_pos_left M (by omega)
    have hrhs : 3 ^ n - 3 ^ (n - 1) + 3 ^ t - s = 54 * M ^ 2 + 9 * M - s := by
      rw [hsub_eq, ht_eq]
    rw [hrhs]
    omega
  have hreal : 3 * ((s * (3 ^ t - 1) : ℕ) : ℝ) ≤
      ((3 ^ n - 3 ^ (n - 1) + 3 ^ t - s : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hdiv : ((s * (3 ^ t - 1) : ℕ) : ℝ) /
      ((3 ^ n - 3 ^ (n - 1) + 3 ^ t - s : ℕ) : ℝ) ≤ 1 / 3 := by
    rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 3)]
    linarith
  exact ⟨hdiv, lt_of_le_of_lt hdiv (by norm_num)⟩

end MinimalityAndAshikhminBarg

/-! ### 4. Concrete Instantiation at $n = 6, t = 3, s = 2$ -/

section ConcreteInstantiation

/-- Concrete characteristic function on $\mathbb{F}_3^6$ built from two $3$-dimensional
subspaces of the Desarguesian $3$-spread (`n = 6, t = 3, s = 2`). -/
noncomputable def desarguesianSpreadCharFunSix : (Fin 6 → ZMod 3) → ZMod 3 :=
  charSpreadFun
    (SubspaceCode.desarguesianSpread (ZMod 3) (by decide : 1 ≤ 3))
    (Fin.castLE (by decide : 2 ≤ Fintype.card (ZMod 3) ^ 3 + 1))

/-- The ternary linear code $\mathscr{C}_f$ attached to `desarguesianSpreadCharFunSix` is a
$[728, 7]$ $1$-minimal code with $w_{\min} = 52$, $w_{\max} = 511$, and
$w_{\min} / w_{\max} \le 1/3 < 2/3$. -/
theorem desarguesianSpreadCharCodeSix_params :
    Fintype.card {x : Fin 6 → ZMod 3 // x ≠ 0} = 728 ∧
      Module.finrank (ZMod 3)
        (TauCeti.genericEvalCode (ZMod 3) 6 desarguesianSpreadCharFunSix) = 7 ∧
      (TauCeti.genericEvalCode (ZMod 3) 6 desarguesianSpreadCharFunSix).IsMinimalCode 1 ∧
      Set.hammingMinDist
        (TauCeti.genericEvalCode (ZMod 3) 6 desarguesianSpreadCharFunSix :
          Set ({x : Fin 6 → ZMod 3 // x ≠ 0} → ZMod 3)) = 52 ∧
      TauCeti.maxNonzeroWeight
        (TauCeti.genericEvalCode (ZMod 3) 6 desarguesianSpreadCharFunSix) = 511 ∧
      (Set.hammingMinDist
          (TauCeti.genericEvalCode (ZMod 3) 6 desarguesianSpreadCharFunSix :
            Set ({x : Fin 6 → ZMod 3 // x ≠ 0} → ZMod 3)) : ℝ) /
        (TauCeti.maxNonzeroWeight
          (TauCeti.genericEvalCode (ZMod 3) 6 desarguesianSpreadCharFunSix) : ℝ) ≤ 1 / 3 ∧
      (Set.hammingMinDist
          (TauCeti.genericEvalCode (ZMod 3) 6 desarguesianSpreadCharFunSix :
            Set ({x : Fin 6 → ZMod 3 // x ≠ 0} → ZMod 3)) : ℝ) /
        (TauCeti.maxNonzeroWeight
          (TauCeti.genericEvalCode (ZMod 3) 6 desarguesianSpreadCharFunSix) : ℝ) < 2 / 3 := by
  let W := SubspaceCode.desarguesianSpread (ZMod 3) (by decide : 1 ≤ 3)
  let idx : Fin 2 → Fin (Fintype.card (ZMod 3) ^ 3 + 1) :=
    Fin.castLE (by decide : 2 ≤ Fintype.card (ZMod 3) ^ 3 + 1)
  have hfun : charSpreadFun W idx = desarguesianSpreadCharFunSix := rfl
  have hW : SubspaceCode.IsPartialSpreadFamily 3 W :=
    SubspaceCode.isPartialSpreadFamily_desarguesianSpread (ZMod 3) (by decide : 1 ≤ 3)
  have hidx : Function.Injective idx := fun _ _ h ↦ Fin.ext (Fin.mk.inj h)
  have hn : (6 : ℕ) = 2 * 3 := rfl
  have hn6 : 6 ≤ 6 := le_rfl
  have hs : 1 ≤ 2 := by decide
  have hs_ne1 : 2 ≠ 1 := by decide
  have hs_ne_pow : 2 ≠ 3 ^ 3 := by decide
  have hs_ne_succ : 2 ≠ 3 ^ 3 + 1 := by decide
  have hs_le : 2 ≤ 3 ^ (3 - 2) := by decide
  obtain ⟨hlen, hdim, hmin⟩ :=
    charSpreadCode_isMinimalCode hn hn6 hs hs_ne1 hs_ne_pow hs_ne_succ hW hidx
  have hd := charSpreadCode_minDist_eq hn hn6 hs hs_le hW hidx
  have hw := charSpreadCode_maxNonzeroWeight_eq hn hn6 hs hs_le hW hidx
  obtain ⟨hv1, hv2⟩ := charSpreadCode_violates_ashikhminBarg hn hn6 hs hs_le hW hidx
  rw [hfun] at hdim hmin hd hw hv1 hv2
  exact ⟨hlen, hdim, hmin, hd, hw, hv1, hv2⟩

end ConcreteInstantiation

end Papers.arxiv_2404_06768
