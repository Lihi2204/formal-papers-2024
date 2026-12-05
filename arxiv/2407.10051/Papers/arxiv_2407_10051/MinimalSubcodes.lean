module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengzhen Zhao, Yanxun Chang, "The weight
   distributions of some linear codes derived from Kloosterman sums", arXiv:2407.10051 (v1),
   https://arxiv.org/abs/2407.10051. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Cryptography.SecretSharing.MasseyScheme
public import Papers.arxiv_2407_10051.CodeCD

import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Subcodes $C_{D1}$ and $C_{D2}$ and Minimal Linear Codes
Formalization of Corollaries 3.1 and 3.2 and Section 5 (minimal linear codes via Ashikhmin--Barg)
of Mengzhen Zhao and Yanxun Chang, *The weight distributions of some linear codes derived from
Kloosterman sums* (`arXiv:2407.10051v1`).
## Main declarations
- `codeCD1`, `finrank_codeCD1`, `finrank_eq_of_natCard_eq_pow`, `hammingMinDist_codeCD1`,
  `weightDistribution_codeCD1`, `weightPolynomial_codeCD1`, `isMinimalCodeword_codeCD1`,
  `isMinimalCode_one_codeCD1`.
- `higherPowerSpan`, `paramSubspaceCD2`, `codeCD2`, `codeCD2_eq_span_generators`, `finrank_codeCD2`,
  `freqCD2W1`, `freqCD2W3`, `freqCD2W4`, `weightDistribution_codeCD2_general`,
  `weightDistribution_codeCD2_of_dual_one_eq_zero`, `weightDistribution_codeCD2_eq_table2_iff`,
  `weightPolynomial_codeCD2_of_dual_one_eq_zero`, `card_nonzeroWeights_codeCD2_eq_three`,
  `hammingMinDist_codeCD2`, `maxNonzeroWeight_codeCD2`, `isMinimalCodeword_codeCD2`,
  `isMinimalCode_one_codeCD2`.
## Source correspondence
- `main.tex` (`arXiv:2407.10051v1`, Sections 3--5): `\label{1D}`
  (Corollary 3.1), `\label{2D}` (Corollary 3.2, Table 2), and Section 5 (Conclusion).
## Formalization Notes
- In the proof of Corollary 3.2 (`\label{2D}`, lines 442--444 of `arXiv:2407.10051v1`), the authors
  claim $d(C_{D2}^\perp) \ge 2$ ($A_1(C_{D2}^\perp) = 0$) for every root $\alpha$ of any monic
  irreducible polynomial of degree $m = 2t$ over $\mathbb{F}_p$. We prove the general formula
  `weightDistribution_codeCD2_general`, the dichotomy $A_1(C_{D2}^\perp) \in \{0, p - 1\}$,
  the sharp equivalence `weightDistribution_codeCD2_eq_table2_iff`, and unconditional three-weight,
  minimum/maximum weight, and minimality properties (`card_nonzeroWeights_codeCD2_eq_three`,
  `hammingMinDist_codeCD2`, `maxNonzeroWeight_codeCD2`, `isMinimalCode_one_codeCD2`). Concrete
  examples and the counterexample ($g(X) = X^6 + X^3 + 1$) are proved in `Examples.lean`. -/

@[expose] public section
namespace Papers.arxiv_2407_10051
open Finset Polynomial PaperLib.InformationTheory.Cryptography
/-! ### 1. Corollary 3.1 and Section 5 Minimality of $C_{D1}$ -/
section Corollary31
variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq Fq] (p t : ℕ) [Fact p.Prime] [Algebra
  (ZMod p) Fq]
/-- Ambient word space `WordCD Fq p t` on the defining set $D$. -/
abbrev WordCD : Type _ := definingSet Fq p t → ZMod p
/-- The subcode $C_{D1} = \{c(a, b) = (\mathrm{Tr}_1^m(a x + b y))_{(x, y) \in D} : a \in T, b \in
\mathbb{F}_q\}$ from Corollary 3.1 (`\label{1D}`, line 216). -/
noncomputable def codeCD1 (T : Submodule (ZMod p) Fq) : TauCeti.LinearCode (ZMod p) (definingSet Fq
  p t) := (T.prod ⊤).map (codewordMap Fq p t)
variable {Fq p t}
/-- Membership in `codeCD1 Fq p t T`. -/
@[simp, grind =] theorem mem_codeCD1_iff {T : Submodule (ZMod p) Fq} {c : WordCD Fq p t} : c ∈
    codeCD1 Fq p t T ↔ ∃ a ∈ T, ∃ b : Fq, codewordMap Fq p t (a, b) = c := by
  simp [codeCD1, Submodule.mem_map, Submodule.mem_prod, Prod.exists]
/-- `codeCD1 Fq p t T` is a subcode of `codeCD Fq p t`. -/
theorem codeCD1_le_codeCD (T : Submodule (ZMod p) Fq) : codeCD1 Fq p t T ≤ codeCD Fq p t := by
  rintro _ ⟨ab, _, rfl⟩; exact mem_codeCD_iff.mpr ⟨ab, rfl⟩
/-- **Corollary 3.1 (`\label{1D}`, dimension)**: for $t > 2$, $|\mathbb{F}_q| = p^{2t}$, and
$\dim_{\mathbb{F}_p}(T) = r$, $\dim_{\mathbb{F}_p}(C_{D1}) = 2t + r$. -/
theorem finrank_codeCD1 (ht : 2 < t) (hq : Fintype.card Fq = p ^ (2 * t)) (T : Submodule (ZMod p)
    Fq) {r : ℕ} (hr : Module.finrank (ZMod p) T = r) : Module.finrank (ZMod p) (codeCD1 Fq p t T) =
    2 * t + r := by
  rw [codeCD1, ← (Submodule.equivMapOfInjective (codewordMap Fq p t) (codewordMap_injective ht hq)
    (T.prod ⊤)).finrank_eq, (Submodule.prodEquiv T (⊤ : Submodule (ZMod p) Fq)).finrank_eq,
    Module.finrank_prod, hr, finrank_top, finrank_eq_two_mul hq, add_comm]
/-- **Corollary 3.1 (`\label{1D}`, cardinality)**: $|C_{D1}| = p^{2t + r}$. -/
theorem natCard_codeCD1 (ht : 2 < t) (hq : Fintype.card Fq = p ^ (2 * t)) (T : Submodule (ZMod p)
    Fq) {r : ℕ} (hr : Module.finrank (ZMod p) T = r) : Nat.card (codeCD1 Fq p t T) = p ^ (2 * t + r)
    := by rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := codeCD1 Fq p t T), finrank_codeCD1
            ht hq T hr, Nat.card_zmod]

omit [Fintype Fq] [DecidableEq Fq] in
/-- Equivalence between the paper's cardinality hypothesis $|T| = p^r$ (Corollary 3.1, line 217)
and $\dim_{\mathbb{F}_p}(T) = r$. -/
theorem finrank_eq_of_natCard_eq_pow [Finite Fq] (T : Submodule (ZMod p) Fq) {r : ℕ}
    (hcard : Nat.card T = p ^ r) : Module.finrank (ZMod p) T = r := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := T), Nat.card_zmod] at hcard
  exact Nat.pow_right_injective (Fact.out : p.Prime).one_lt hcard
omit [Fintype Fq] [DecidableEq Fq] in
/-- If $T \cap \mathbb{F}_p = \{0\}$, no element of $T$ belongs to $\mathbb{F}_p^\times$. -/
theorem not_memBaseFieldUnits_of_mem {T : Submodule (ZMod p) Fq} (hT_int : ∀ z : ZMod p, algebraMap
    (ZMod p) Fq z ∈ T → z = 0) {a : Fq} (ha : a ∈ T) : ¬ memBaseFieldUnits p a := by
  rintro ⟨z, hz, rfl⟩; exact hz (hT_int z ha)
/-- **Corollary 3.1 (`\label{1D}`, constant nonzero weight)**: if $T \cap \mathbb{F}_p = \{0\}$,
every nonzero codeword $c \in C_{D1}$ has weight $w_1 = p^{2(2t) - 2}(p - 1)$. -/
theorem hammingNorm_eq_weightW1_of_mem_codeCD1 (ht : 0 < t) (hq : Fintype.card Fq = p ^ (2 * t)) {T
    : Submodule (ZMod p) Fq} (hT_int : ∀ z : ZMod p, algebraMap (ZMod p) Fq z ∈ T → z = 0) {c :
    WordCD Fq p t} (hc : c ∈ codeCD1 Fq p t T) (hc0 : c ≠ 0) : hammingNorm c = weightW1 p t := by
  obtain ⟨a, ha, b, rfl⟩ := mem_codeCD1_iff.mp hc; have hab : (a, b) ≠ (0, 0) := fun h0 ↦ hc0
    (by rw [h0]; exact (codewordMap Fq p t).map_zero); apply Nat.cast_injective (R := ℤ); rw
    [hammingNorm_codewordMap, Nat.cast_sub (zeroCountD_le_card_definingSet a b), card_definingSet ht
    hq, zeroCountD_of_not_memBaseFieldUnits ht hq hab (not_memBaseFieldUnits_of_mem hT_int ha),
    coe_weightW1]; have hp1 : 1 ≤ p ^ (2 * (2 * t) - 1) := Nat.one_le_pow _ _ (Fact.out :
    p.Prime).pos; rw [Nat.cast_sub hp1, Nat.cast_pow, Nat.cast_one, show (p : ℤ) ^ (2 * (2 * t) - 1)
    = (p : ℤ) ^ (2 * (2 * t) - 2) * (p : ℤ) by rw [← pow_succ, show 2 * (2 * t) - 2 + 1 = 2 * (2 *
    t) - 1 by omega]]; ring
/-- For $t > 2$, `codeCD1 Fq p t T ≠ ⊥`. -/
theorem codeCD1_ne_bot (ht : 2 < t) (hq : Fintype.card Fq = p ^ (2 * t)) (T : Submodule (ZMod p) Fq)
    : codeCD1 Fq p t T ≠ ⊥ := by
  intro hbot; have hfin := finrank_codeCD1 ht hq T rfl; rw [hbot, finrank_bot] at hfin; omega
/-- **Corollary 3.1 (`\label{1D}`, weight distribution)**: when $T \cap \mathbb{F}_p = \{0\}$ and
$\dim_{\mathbb{F}_p}(T) = r$, the weight distribution of $C_{D1}$ is concentrated at $0, w_1$. -/
theorem weightDistribution_codeCD1 (ht : 2 < t) (hq : Fintype.card Fq = p ^ (2 * t)) {T : Submodule
    (ZMod p) Fq} (hT_int : ∀ z : ZMod p, algebraMap (ZMod p) Fq z ∈ T → z = 0) {r : ℕ} (hr :
    Module.finrank (ZMod p) T = r) (w : ℕ) : (codeCD1 Fq p t T : Set (WordCD Fq p
    t)).weightDistribution w = if w = 0 then 1 else if w = weightW1 p t then p ^ (2 * t + r) - 1
    else 0 := by
  rw [TauCeti.weightDistribution_eq_of_constant_weight (Set.toFinite _) (codeCD1 Fq p t T).zero_mem
    (fun c hc hc0 ↦ hammingNorm_eq_weightW1_of_mem_codeCD1 (by omega) hq hT_int hc hc0) w, show
    Nat.card (codeCD1 Fq p t T : Set (WordCD Fq p t)) = Nat.card (codeCD1 Fq p t T) from rfl,
    natCard_codeCD1 ht hq T hr]
/-- **Corollary 3.1 (`\label{1D}`, minimum distance)**: $d(C_{D1}) = w_1$. -/
theorem hammingMinDist_codeCD1 (ht : 2 < t) (hq : Fintype.card Fq = p ^ (2 * t)) {T : Submodule
    (ZMod p) Fq} (hT_int : ∀ z : ZMod p, algebraMap (ZMod p) Fq z ∈ T → z = 0) : (codeCD1 Fq p t T :
    Set (WordCD Fq p t)).hammingMinDist = weightW1 p t := by
  have hfin : (codeCD1 Fq p t T : Set (WordCD Fq p t)).Finite := Set.toFinite _; rw [show (codeCD1
    Fq p t T : Set (WordCD Fq p t)) = ((codeCD1 Fq p t T).toAddSubgroup : Set (WordCD Fq p t)) from
    rfl, Set.hammingMinDist_eq_sInf_weightDistribution hfin]; have hset : {w : ℕ | 0 < w ∧ (codeCD1
    Fq p t T : Set (WordCD Fq p t)).weightDistribution w ≠ 0} = {weightW1 p t} := by
    ext w; change (0 < w ∧ (codeCD1 Fq p t T : Set (WordCD Fq p t)).weightDistribution w ≠ 0) ↔ w =
      weightW1 p t; rw [weightDistribution_codeCD1 ht hq hT_int rfl w]; have hpow : 1 < p ^ (2 * t +
      Module.finrank (ZMod p) T) := Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt; have hw1
      : 0 < weightW1 p t := weightW1_pos; have hw1_ne : weightW1 p t ≠ 0 := hw1.ne'; have hsub_ne :
      p ^ (2 * t + Module.finrank (ZMod p) T) - 1 ≠ 0 := (by omega); by_cases hw0 : w = 0
    · subst hw0; simp [hw1_ne.symm]
    · by_cases hw : w = weightW1 p t <;> simp [hw0, hw, hw1, hw1_ne, hsub_ne]
  change sInf {w : ℕ | 0 < w ∧ (codeCD1 Fq p t T : Set (WordCD Fq p t)).weightDistribution w ≠ 0} =
    weightW1 p t; rw [hset, csInf_singleton]
/-- **Corollary 3.1 (`\label{1D}`, maximum weight)**: $w_{\max}(C_{D1}) = w_1$. -/
theorem maxNonzeroWeight_codeCD1 (ht : 2 < t) (hq : Fintype.card Fq = p ^ (2 * t)) {T : Submodule
    (ZMod p) Fq} (hT_int : ∀ z : ZMod p, algebraMap (ZMod p) Fq z ∈ T → z = 0) :
    maxNonzeroWeight (codeCD1 Fq p t T) = weightW1 p t := by
  obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff (codeCD1 Fq p t T)).mp (codeCD1_ne_bot ht hq T);
    refine le_antisymm (maxNonzeroWeight_le_iff.mpr fun x hx hx0 ↦
    (hammingNorm_eq_weightW1_of_mem_codeCD1 (by omega) hq hT_int hx hx0).le) ?_
  rw [← hammingNorm_eq_weightW1_of_mem_codeCD1 (by omega) hq hT_int hc hc0]; exact
    hammingNorm_le_maxNonzeroWeight hc
/-- **Corollary 3.1 (`\label{1D}`, weight polynomial)** of $C_{D1}$. -/
theorem weightPolynomial_codeCD1 (ht : 2 < t) (hq : Fintype.card Fq = p ^ (2 * t)) {T : Submodule
    (ZMod p) Fq} (hT_int : ∀ z : ZMod p, algebraMap (ZMod p) Fq z ∈ T → z = 0) {r : ℕ} (hr :
    Module.finrank (ZMod p) T = r) : (codeCD1 Fq p t T : Set (WordCD Fq p t)).weightPolynomial = 1 +
    Polynomial.C ((p ^ (2 * t + r) - 1 : ℕ) : ℤ) * Polynomial.X ^ weightW1 p t := by
  ext w; rw [Set.coeff_weightPolynomial, weightDistribution_codeCD1 ht hq hT_int hr w]; simp only
    [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow];
    have hw1 : weightW1 p t ≠ 0 := weightW1_pos.ne'; by_cases hw0 : w = 0
  · subst hw0; simp [hw1.symm]
  · by_cases hw : w = weightW1 p t <;> simp [hw0, hw, hw1]
/-- **Section 5 (lines 466--467, Ashikhmin--Barg inequality for $C_{D1}$)**: $(p - 1)
w_{\max}(C_{D1}) < p \, d(C_{D1})$ and $\frac{p - 1}{p} < \frac{d(C_{D1})}{w_{\max}(C_{D1})}$. -/
theorem ashikhminBarg_codeCD1 (ht : 2 < t) (hq : Fintype.card Fq = p ^ (2 * t)) {T : Submodule (ZMod
    p) Fq} (hT_int : ∀ z : ZMod p, algebraMap (ZMod p) Fq z ∈ T → z = 0) : (p - 1) *
    maxNonzeroWeight (codeCD1 Fq p t T) < p * (codeCD1 Fq p t T : Set (WordCD Fq p
    t)).hammingMinDist ∧ ((p : ℝ) - 1) / (p : ℝ) < ((codeCD1 Fq p t T : Set (WordCD Fq p
    t)).hammingMinDist : ℝ) / (maxNonzeroWeight (codeCD1 Fq p t T) : ℝ) := by
  rw [hammingMinDist_codeCD1 ht hq hT_int, maxNonzeroWeight_codeCD1 ht hq hT_int]; have hp_pos : 0 <
    p := (Fact.out : p.Prime).pos; have hw1_pos : 0 < weightW1 p t := weightW1_pos; refine
    ⟨Nat.mul_lt_mul_of_pos_right (Nat.sub_lt hp_pos zero_lt_one) hw1_pos, ?_⟩
  have hp_r : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos; have hw1_r : (0 : ℝ) < (weightW1 p t :
    ℝ) := Nat.cast_pos.mpr hw1_pos; rw [div_self hw1_r.ne', div_lt_iff₀ hp_r]; linarith
/-- **Section 5 (line 468, universal codeword minimality of $C_{D1}$)**: every nonzero codeword $c
\in C_{D1}$ is a minimal codeword (`IsMinimalCodeword`). -/
theorem isMinimalCodeword_codeCD1 (ht : 2 < t) (hq : Fintype.card Fq = p ^ (2 * t)) {T : Submodule
    (ZMod p) Fq} (hT_int : ∀ z : ZMod p, algebraMap (ZMod p) Fq z ∈ T → z = 0) {c : WordCD Fq p t}
    (hc : c ∈ codeCD1 Fq p t T) (hc0 : c ≠ 0) : IsMinimalCodeword (codeCD1 Fq p t T) c := by
  apply isMinimalCodeword_of_card_mul_minDist_gt _ hc hc0; rw [ZMod.card]; exact
    (ashikhminBarg_codeCD1 ht hq hT_int).1
/-- **Section 5 (line 468, $1$-minimality of $C_{D1}$)**: `codeCD1 Fq p t T` is a minimal linear
code (`TauCeti.LinearCode.IsMinimalCode (codeCD1 Fq p t T) 1`). -/
theorem isMinimalCode_one_codeCD1 (ht : 2 < t) (hq : Fintype.card Fq = p ^ (2 * t)) {T : Submodule
    (ZMod p) Fq} (hT_int : ∀ z : ZMod p, algebraMap (ZMod p) Fq z ∈ T → z = 0) : (codeCD1 Fq p t
    T).IsMinimalCode 1 := by apply LinearCode.isMinimalCode_one_of_card_mul_minDist_gt; rw
                               [ZMod.card]; exact (ashikhminBarg_codeCD1 ht hq hT_int).1
end Corollary31
/-! ### 2. Corollary 3.2: Subspace $C_{D2}$ and Section 5 Minimality -/
section Corollary32
variable (Fq : Type*) [Field Fq] (p t : ℕ) [Fact p.Prime] [Algebra (ZMod p) Fq]
/-- Subspace $H_\alpha = \mathrm{span}_{\mathbb{F}_p}\{\alpha^i : 1 \le i \le 2t - 1\}$. -/
def higherPowerSpan (α : Fq) : Submodule (ZMod p) Fq := Submodule.span (ZMod p) ((fun i : ℕ ↦ α ^ i)
  '' (Finset.Icc 1 (2 * t - 1) : Set ℕ))
/-- Definitional equation for `higherPowerSpan`. -/
theorem higherPowerSpan_def (α : Fq) : higherPowerSpan Fq p t α =
    Submodule.span (ZMod p) ((fun i : ℕ ↦ α ^ i) '' (Finset.Icc 1 (2 * t - 1) : Set ℕ)) := rfl
/-- The parameter subspace $P_{D2}(\alpha) = \mathrm{span}_{\mathbb{F}_p}(\{(\alpha^i, 0) : 1 \le i
\le 2t - 1\} \cup \{(0, \alpha^i) : 1 \le i \le 2t - 1\} \cup \{(1, 1)\}) \subseteq \mathbb{F}_q
\times \mathbb{F}_q$ generating $C_{D2}$ in Corollary 3.2 (`\label{2D}`, line 229). -/
def paramSubspaceCD2 (α : Fq) : Submodule (ZMod p) (Fq × Fq) := Submodule.span (ZMod p) (((fun i : ℕ
  ↦ (α ^ i, (0 : Fq))) '' (Finset.Icc 1 (2 * t - 1) : Set ℕ)) ∪ ((fun i : ℕ ↦ ((0 : Fq), α ^ i)) ''
  (Finset.Icc 1 (2 * t - 1) : Set ℕ)) ∪ {((1 : Fq), (1 : Fq))})
variable {Fq p t} {α : Fq} {f : Polynomial (ZMod p)}
/-- Equation (4.7) (line 437): $(a, b) \in P_{D2}(\alpha)$ iff $a = \nu + h_1, b = \nu + h_2$ with
$\nu \in \mathbb{F}_p, h_1, h_2 \in H_\alpha$. -/
theorem mem_paramSubspaceCD2_iff {ab : Fq × Fq} : ab ∈ paramSubspaceCD2 Fq p t α ↔ ∃ ν : ZMod p, ∃
    h₁ ∈ higherPowerSpan Fq p t α, ∃ h₂ ∈ higherPowerSpan Fq p t α, ab.1 = algebraMap (ZMod p) Fq ν
    + h₁ ∧ ab.2 = algebraMap (ZMod p) Fq ν + h₂ := by
  let S : Submodule (ZMod p) (Fq × Fq) := Submodule.span (ZMod p) {((1 : Fq), (1 : Fq))} ⊔
    (higherPowerSpan Fq p t α).prod (higherPowerSpan Fq p t α); have hEq : paramSubspaceCD2 Fq p t α
    = S := by
    dsimp only [paramSubspaceCD2, S]; apply le_antisymm
    · rw [Submodule.span_le]; rintro x ((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | hx0)
      · exact Submodule.mem_sup_right (Submodule.mem_prod.mpr ⟨Submodule.subset_span ⟨i, hi, rfl⟩,
          (higherPowerSpan Fq p t α).zero_mem⟩)
      · exact Submodule.mem_sup_right (Submodule.mem_prod.mpr ⟨(higherPowerSpan Fq p t α).zero_mem,
          Submodule.subset_span ⟨i, hi, rfl⟩⟩)
      · rw [Set.mem_singleton_iff] at hx0; subst hx0; exact Submodule.mem_sup_left
          (Submodule.subset_span (Set.mem_singleton _))
    · refine sup_le (Submodule.span_mono Set.subset_union_right) ?_
      rintro ⟨h₁, h₂⟩ ⟨hh₁, hh₂⟩; have hsplit : (h₁, h₂) = (h₁, (0 : Fq)) + ((0 : Fq), h₂) :=
        (by ext <;> simp); rw [hsplit]; refine Submodule.add_mem _ ?_ ?_
      · change h₁ ∈ (paramSubspaceCD2 Fq p t α).comap (LinearMap.inl (ZMod p) Fq Fq); refine
          (Submodule.span_le.mpr ?_) hh₁
        rintro _ ⟨i, hi, rfl⟩; exact Submodule.subset_span (Or.inl (Or.inl ⟨i, hi, rfl⟩))
      · change h₂ ∈ (paramSubspaceCD2 Fq p t α).comap (LinearMap.inr (ZMod p) Fq Fq); refine
          (Submodule.span_le.mpr ?_) hh₂
        rintro _ ⟨i, hi, rfl⟩; exact Submodule.subset_span (Or.inl (Or.inr ⟨i, hi, rfl⟩))
  rw [hEq]; simp only [S, Submodule.mem_sup, Submodule.mem_span_singleton, Submodule.mem_prod,
    Prod.exists, Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, ←
    Algebra.algebraMap_eq_smul_one]; exact ⟨fun ⟨_, _, ⟨ν, rfl, rfl⟩, h₁, h₂, ⟨hh₁, hh₂⟩, h1, h2⟩ ↦
    ⟨ν, h₁, hh₁, h₂, hh₂, h1.symm, h2.symm⟩, fun ⟨ν, h₁, hh₁, h₂, hh₂, h1, h2⟩ ↦ ⟨_, _, ⟨ν, rfl,
    rfl⟩, h₁, h₂, ⟨hh₁, hh₂⟩, h1.symm, h2.symm⟩⟩
variable [Fintype Fq]
/-- For a root $\alpha \in \mathbb{F}_q$ of a monic irreducible $f \in \mathbb{F}_p[X]$ of degree
$2t$, $(1, \alpha, \dots, \alpha^{2t - 1})$ is an $\mathbb{F}_p$-basis of $\mathbb{F}_q$. -/
noncomputable def basisOfIrreducibleRoot (hq : Fintype.card Fq = p ^ (2 * t)) (hf_monic : f.Monic)
    (hf_irr : Irreducible f) (hf_deg : f.natDegree = 2 * t) (hα_root : Polynomial.aeval α f = 0) :
    Module.Basis (Fin (2 * t)) (ZMod p) Fq := by
  have hmin : f = minpoly (ZMod p) α := minpoly.eq_of_irreducible_of_monic hf_irr hα_root hf_monic;
    have h2t_pos : 0 < 2 * t := hf_deg ▸ hf_irr.natDegree_pos; have : Nonempty (Fin (2 * t)) := ⟨⟨0,
    h2t_pos⟩⟩; have hlin : LinearIndependent (ZMod p) (fun i : Fin (2 * t) ↦ α ^ (i : ℕ)) := by
    rw [Fintype.linearIndependent_iff]; intro c hc; let g : Polynomial (ZMod p) := ∑ i : Fin (2 *
      t), Polynomial.C (c i) * Polynomial.X ^ (i : ℕ); have haeval : Polynomial.aeval α g = 0 :=
      (by simp only [g, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, ←
            Algebra.smul_def]; exact hc); have hdvd : f ∣ g := hmin ▸ minpoly.dvd (ZMod p) α haeval;
      have hg0 : g = 0 := by
      by_contra hne; have hdeg_le : f.natDegree ≤ g.natDegree := Polynomial.natDegree_le_of_dvd hdvd
        hne; have hdeg_lt : g.natDegree < 2 * t := by
        have h1 : g.natDegree ≤ (Finset.univ : Finset (Fin (2 * t))).sup fun i ↦ (Polynomial.C (c i)
          * Polynomial.X ^ (i : ℕ)).natDegree := Polynomial.natDegree_sum_le _ _; refine h1.trans_lt
          ((Finset.sup_lt_iff h2t_pos).mpr fun i _ ↦ ?_)
        exact (Polynomial.natDegree_C_mul_X_pow_le (c i) (i : ℕ)).trans_lt i.2
      omega
    intro i; have hcoeff : (Polynomial.lcoeff (ZMod p) (i : ℕ)) g = c i :=
      (by simp only [g, map_sum, Polynomial.lcoeff_apply]; rw [Finset.sum_eq_single i
            (fun j _ hji ↦ by simp [Fin.val_inj, hji.symm])
            (fun h ↦ (h (Finset.mem_univ i)).elim)]; simp); rw [Polynomial.lcoeff_apply] at hcoeff
    rw [← hcoeff, hg0, Polynomial.coeff_zero]
  exact basisOfLinearIndependentOfCardEqFinrank hlin
    (by rw [Fintype.card_fin, finrank_eq_two_mul hq])
@[simp] theorem basisOfIrreducibleRoot_apply (hq : Fintype.card Fq = p ^ (2 * t)) (hf_monic :
    f.Monic) (hf_irr : Irreducible f) (hf_deg : f.natDegree = 2 * t) (hα_root : Polynomial.aeval α f
    = 0) (i : Fin (2 * t)) : basisOfIrreducibleRoot hq hf_monic hf_irr hf_deg hα_root i = α ^ (i :
    ℕ) := by simp [basisOfIrreducibleRoot]
/-- The $0$-th coordinate functional $\mathrm{coord}_0 : \mathbb{F}_q \to_{\mathbb{F}_p}
\mathbb{F}_p$ with respect to the power basis $(1, \alpha, \dots, \alpha^{2t - 1})$. -/
noncomputable def powerBasisCoordZero (ht : 0 < t) (hq : Fintype.card Fq = p ^ (2 * t)) (hf_monic :
  f.Monic) (hf_irr : Irreducible f) (hf_deg : f.natDegree = 2 * t) (hα_root : Polynomial.aeval α f =
  0) : Fq →ₗ[ZMod p] ZMod p := (basisOfIrreducibleRoot hq hf_monic hf_irr hf_deg hα_root).coord ⟨0,
  by omega⟩
@[simp] theorem powerBasisCoordZero_algebraMap (ht : 0 < t) (hq : Fintype.card Fq = p ^ (2 * t))
    (hf_monic : f.Monic) (hf_irr : Irreducible f) (hf_deg : f.natDegree = 2 * t) (hα_root :
    Polynomial.aeval α f = 0) (z : ZMod p) : powerBasisCoordZero ht hq hf_monic hf_irr hf_deg
    hα_root (algebraMap (ZMod p) Fq z) = z := by
  let b := basisOfIrreducibleRoot hq hf_monic hf_irr hf_deg hα_root; have h1 : algebraMap (ZMod p)
    Fq z = z • b ⟨0, by omega⟩ :=
    (by rw [Algebra.algebraMap_eq_smul_one, basisOfIrreducibleRoot_apply, pow_zero]); rw
    [powerBasisCoordZero, h1, LinearMap.map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_eq_same, smul_eq_mul, mul_one]
theorem powerBasisCoordZero_pow_eq_zero (ht : 0 < t) (hq : Fintype.card Fq = p ^ (2 * t)) (hf_monic
    : f.Monic) (hf_irr : Irreducible f) (hf_deg : f.natDegree = 2 * t) (hα_root : Polynomial.aeval α
    f = 0) {i : ℕ} (hi : i ∈ Finset.Icc 1 (2 * t - 1)) : powerBasisCoordZero ht hq hf_monic hf_irr
    hf_deg hα_root (α ^ i) = 0 := by
  rw [Finset.mem_Icc] at hi; let b := basisOfIrreducibleRoot hq hf_monic hf_irr hf_deg hα_root; have
    hpow : α ^ i = b ⟨i, by omega⟩ := (basisOfIrreducibleRoot_apply hq hf_monic hf_irr hf_deg
    hα_root ⟨i, by omega⟩).symm; rw [powerBasisCoordZero, hpow, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_eq_of_ne]; intro h0; have : i = 0 := congrArg Fin.val
    h0.symm; omega
/-- Every $x \in \mathbb{F}_q$ satisfies $x - \mathrm{coord}_0(x) \in H_\alpha$. -/
theorem sub_algebraMap_powerBasisCoordZero_mem_higherPowerSpan (ht : 0 < t) (hq : Fintype.card Fq =
    p ^ (2 * t)) (hf_monic : f.Monic) (hf_irr : Irreducible f) (hf_deg : f.natDegree = 2 * t)
    (hα_root : Polynomial.aeval α f = 0) (x : Fq) : x - algebraMap (ZMod p) Fq (powerBasisCoordZero
    ht hq hf_monic hf_irr hf_deg hα_root x) ∈ higherPowerSpan Fq p t α := by
  let b := basisOfIrreducibleRoot hq hf_monic hf_irr hf_deg hα_root; let i0 : Fin (2 * t) := ⟨0, by
    omega⟩; have hsum := (b.sum_repr x).symm; rw [← Finset.add_sum_erase Finset.univ _
    (Finset.mem_univ i0)] at hsum; have hi0 : b.repr x i0 • b i0 = algebraMap (ZMod p) Fq
    (powerBasisCoordZero ht hq hf_monic hf_irr hf_deg hα_root x) :=
    (by rw [powerBasisCoordZero, Module.Basis.coord_apply, Algebra.algebraMap_eq_smul_one]; congr 1;
          exact (basisOfIrreducibleRoot_apply hq hf_monic hf_irr hf_deg hα_root i0).trans (pow_zero
          α)); have hsub : x - algebraMap (ZMod p) Fq (powerBasisCoordZero ht hq hf_monic hf_irr
    hf_deg hα_root x) = ∑ i ∈ Finset.univ.erase i0, b.repr x i • b i :=
    (by rw [← hi0]; linear_combination hsum); rw [hsub]; refine Submodule.sum_mem _ fun i hi ↦
    Submodule.smul_mem _ _ ?_
  have hi_ne : (i : ℕ) ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h0); rw [show b i = α ^
    (i : ℕ) from basisOfIrreducibleRoot_apply hq hf_monic hf_irr hf_deg hα_root i]; refine
    Submodule.subset_span ⟨(i : ℕ), ?_, rfl⟩
  rw [Finset.mem_coe, Finset.mem_Icc]; exact ⟨by omega, by have := i.2; omega⟩
/-- `higherPowerSpan Fq p t α` is the kernel of `powerBasisCoordZero`. -/
theorem higherPowerSpan_eq_ker_powerBasisCoordZero (ht : 0 < t) (hq : Fintype.card Fq = p ^ (2 * t))
    (hf_monic : f.Monic) (hf_irr : Irreducible f) (hf_deg : f.natDegree = 2 * t) (hα_root :
    Polynomial.aeval α f = 0) : higherPowerSpan Fq p t α = LinearMap.ker (powerBasisCoordZero ht hq
    hf_monic hf_irr hf_deg hα_root) := by
  apply le_antisymm
  · rw [higherPowerSpan, Submodule.span_le]; rintro _ ⟨i, hi, rfl⟩; exact
      powerBasisCoordZero_pow_eq_zero ht hq hf_monic hf_irr hf_deg hα_root hi
  · intro x hx; rw [LinearMap.mem_ker] at hx; simpa [hx] using
      sub_algebraMap_powerBasisCoordZero_mem_higherPowerSpan ht hq hf_monic hf_irr hf_deg hα_root x
/-- $H_\alpha \cap \mathbb{F}_p = \{0\}$. -/
theorem forall_algebraMap_mem_higherPowerSpan_eq_zero (ht : 0 < t) (hq : Fintype.card Fq = p ^ (2 *
    t)) (hf_monic : f.Monic) (hf_irr : Irreducible f) (hf_deg : f.natDegree = 2 * t) (hα_root :
    Polynomial.aeval α f = 0) (z : ZMod p) (hz : algebraMap (ZMod p) Fq z ∈ higherPowerSpan Fq p t
    α) : z = 0 := by rw [higherPowerSpan_eq_ker_powerBasisCoordZero ht hq hf_monic hf_irr hf_deg
                       hα_root, LinearMap.mem_ker, powerBasisCoordZero_algebraMap] at hz; exact hz
/-- $\dim_{\mathbb{F}_p}(H_\alpha) = 2t - 1$. -/
theorem finrank_higherPowerSpan (ht : 0 < t) (hq : Fintype.card Fq = p ^ (2 * t)) (hf_monic :
    f.Monic) (hf_irr : Irreducible f) (hf_deg : f.natDegree = 2 * t) (hα_root : Polynomial.aeval α f
    = 0) : Module.finrank (ZMod p) (higherPowerSpan Fq p t α) = 2 * t - 1 := by
  let c0 := powerBasisCoordZero ht hq hf_monic hf_irr hf_deg hα_root; have hsurj :
    Function.Surjective c0 := fun z ↦ ⟨algebraMap (ZMod p) Fq z, powerBasisCoordZero_algebraMap ht
    hq hf_monic hf_irr hf_deg hα_root z⟩; have hrk := LinearMap.finrank_range_add_finrank_ker c0; rw
    [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, ←
    higherPowerSpan_eq_ker_powerBasisCoordZero ht hq hf_monic hf_irr hf_deg hα_root,
    finrank_eq_two_mul hq] at hrk; omega
/-- `ab ∈ paramSubspaceCD2 Fq p t α` iff `coord₀(ab.1) = coord₀(ab.2)`. -/
theorem mem_paramSubspaceCD2_iff_powerBasisCoordZero_eq (ht : 0 < t) (hq : Fintype.card Fq = p ^ (2
    * t)) (hf_monic : f.Monic) (hf_irr : Irreducible f) (hf_deg : f.natDegree = 2 * t) (hα_root :
    Polynomial.aeval α f = 0) {ab : Fq × Fq} : ab ∈ paramSubspaceCD2 Fq p t α ↔ powerBasisCoordZero
    ht hq hf_monic hf_irr hf_deg hα_root ab.1 = powerBasisCoordZero ht hq hf_monic hf_irr hf_deg
    hα_root ab.2 := by
  let c0 := powerBasisCoordZero ht hq hf_monic hf_irr hf_deg hα_root; have hker :=
    higherPowerSpan_eq_ker_powerBasisCoordZero ht hq hf_monic hf_irr hf_deg hα_root; rw
    [mem_paramSubspaceCD2_iff]; constructor
  · rintro ⟨ν, h₁, hh₁, h₂, hh₂, h1, h2⟩; rw [hker, LinearMap.mem_ker] at hh₁ hh₂; change c0 ab.1 =
      c0 ab.2; rw [h1, h2, map_add, map_add, hh₁, hh₂]
  · intro heq; refine ⟨c0 ab.1, ab.1 - algebraMap (ZMod p) Fq (c0 ab.1),
      sub_algebraMap_powerBasisCoordZero_mem_higherPowerSpan ht hq hf_monic hf_irr hf_deg hα_root
      ab.1, ab.2 - algebraMap (ZMod p) Fq (c0 ab.2),
      sub_algebraMap_powerBasisCoordZero_mem_higherPowerSpan ht hq hf_monic hf_irr hf_deg hα_root
      ab.2, by ring, by rw [heq]; ring⟩
/-- `paramSubspaceCD2 Fq p t α` is the kernel of `(a, b) ↦ coord₀(a) - coord₀(b)`. -/
theorem paramSubspaceCD2_eq_ker_sub (ht : 0 < t) (hq : Fintype.card Fq = p ^ (2 * t)) (hf_monic :
    f.Monic) (hf_irr : Irreducible f) (hf_deg : f.natDegree = 2 * t) (hα_root : Polynomial.aeval α f
    = 0) : paramSubspaceCD2 Fq p t α = LinearMap.ker ((powerBasisCoordZero ht hq hf_monic hf_irr
    hf_deg hα_root).comp (LinearMap.fst (ZMod p) Fq Fq) - (powerBasisCoordZero ht hq hf_monic hf_irr
    hf_deg hα_root).comp (LinearMap.snd (ZMod p) Fq Fq)) := by
  ext ab; rw [mem_paramSubspaceCD2_iff_powerBasisCoordZero_eq ht hq hf_monic hf_irr hf_deg hα_root,
    LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.fst_apply, LinearMap.snd_apply, sub_eq_zero]
/-- $\dim_{\mathbb{F}_p}(P_{D2}(\alpha)) = 2(2t) - 1$. -/
theorem finrank_paramSubspaceCD2 (ht : 0 < t) (hq : Fintype.card Fq = p ^ (2 * t)) (hf_monic :
    f.Monic) (hf_irr : Irreducible f) (hf_deg : f.natDegree = 2 * t) (hα_root : Polynomial.aeval α f
    = 0) : Module.finrank (ZMod p) (paramSubspaceCD2 Fq p t α) = 2 * (2 * t) - 1 := by
  let c0 := powerBasisCoordZero ht hq hf_monic hf_irr hf_deg hα_root; let φ := c0.comp
    (LinearMap.fst (ZMod p) Fq Fq) - c0.comp (LinearMap.snd (ZMod p) Fq Fq); have hsurj :
    Function.Surjective φ := fun z ↦ ⟨(algebraMap (ZMod p) Fq z, 0), by simp [φ, c0,
    powerBasisCoordZero_algebraMap ht hq hf_monic hf_irr hf_deg hα_root z]⟩; have hrk :=
    LinearMap.finrank_range_add_finrank_ker φ; rw [LinearMap.range_eq_top.mpr hsurj, finrank_top,
    Module.finrank_self, ← paramSubspaceCD2_eq_ker_sub ht hq hf_monic hf_irr hf_deg hα_root,
    Module.finrank_prod, finrank_eq_two_mul hq] at hrk; omega
/-- For $(a, b) \in P_{D2}(\alpha)$ with $a \in \mathbb{F}_p^\times$, $b \neq 0$ (line 446). -/
theorem snd_ne_zero_of_mem_paramSubspaceCD2_of_memBaseFieldUnits (ht : 0 < t) (hq : Fintype.card Fq
    = p ^ (2 * t)) (hf_monic : f.Monic) (hf_irr : Irreducible f) (hf_deg : f.natDegree = 2 * t)
    (hα_root : Polynomial.aeval α f = 0) {ab : Fq × Fq} (hab : ab ∈ paramSubspaceCD2 Fq p t α) (ha :
    memBaseFieldUnits p ab.1) : ab.2 ≠ 0 := by
  rcases ha with ⟨z, hz, hza⟩; have heq := (mem_paramSubspaceCD2_iff_powerBasisCoordZero_eq ht hq
    hf_monic hf_irr hf_deg hα_root).mp hab; rw [← hza, powerBasisCoordZero_algebraMap] at heq; intro
    hb0; rw [hb0, map_zero] at heq; exact hz heq
variable (Fq p t) [DecidableEq Fq]
/-- The linear code $C_{D2}$ of Corollary 3.2 (`\label{2D}`, line 229). -/
noncomputable def codeCD2 (α : Fq) : TauCeti.LinearCode (ZMod p) (definingSet Fq p t) :=
  (paramSubspaceCD2 Fq p t α).map (codewordMap Fq p t)
/-- Euclidean dual code $C_{D2}^\perp$ of `codeCD2 Fq p t α`. -/
noncomputable abbrev codeCD2Dual (α : Fq) := Submodule.euclideanDual (codeCD2 Fq p t α)
variable {Fq p t} {α : Fq} {f : Polynomial (ZMod p)}
/-- Membership in `codeCD2 Fq p t α`. -/
@[simp, grind =] theorem mem_codeCD2_iff {c : WordCD Fq p t} : c ∈ codeCD2 Fq p t α ↔ ∃ ab ∈
    paramSubspaceCD2 Fq p t α, codewordMap Fq p t ab = c := by simp [codeCD2]
/-- `codeCD2 Fq p t α` is literally the $\mathbb{F}_p$-span of the paper's generating codewords
$\{c_{i, 1}, c_{i, 2} : 1 \le i \le 2t - 1\} \cup \{c_0\}$ (Corollary 3.2, line 229). -/
theorem codeCD2_eq_span_generators (α : Fq) : codeCD2 Fq p t α = Submodule.span (ZMod p) (((fun i :
    ℕ ↦ codewordMap Fq p t (α ^ i, 0)) '' (Finset.Icc 1 (2 * t - 1) : Set ℕ)) ∪ ((fun i : ℕ ↦
    codewordMap Fq p t (0, α ^ i)) '' (Finset.Icc 1 (2 * t - 1) : Set ℕ)) ∪ {codewordMap Fq p t (1,
    1)}) := by rw [codeCD2, paramSubspaceCD2, Submodule.map_span, Set.image_union, Set.image_union,
                 Set.image_singleton, Set.image_image, Set.image_image]
/-- `codeCD2 Fq p t α` is a subcode of `codeCD Fq p t`. -/
theorem codeCD2_le_codeCD (α : Fq) : codeCD2 Fq p t α ≤ codeCD Fq p t := by
  rintro _ ⟨ab, _, rfl⟩; exact mem_codeCD_iff.mpr ⟨ab, rfl⟩
/-- **Corollary 3.2 (`\label{2D}`, dimension)**: $\dim_{\mathbb{F}_p}(C_{D2}) = 2(2t) - 1$. -/
theorem finrank_codeCD2 (ht : 2 < t) (hq : Fintype.card Fq = p ^ (2 * t)) (hf_monic : f.Monic)
    (hf_irr : Irreducible f) (hf_deg : f.natDegree = 2 * t) (hα_root : Polynomial.aeval α f = 0) :
    Module.finrank (ZMod p) (codeCD2 Fq p t α) = 2 * (2 * t) - 1 := by
  rw [codeCD2, ← (Submodule.equivMapOfInjective (codewordMap Fq p t) (codewordMap_injective ht hq)
    (paramSubspaceCD2 Fq p t α)).finrank_eq, finrank_paramSubspaceCD2 (by omega) hq hf_monic hf_irr
    hf_deg hα_root]
/-- **Corollary 3.2 (`\label{2D}`, cardinality)**: for $t > 2$, $|C_{D2}| = p^{2(2t) - 1}$. -/
theorem natCard_codeCD2 (ht : 2 < t) (hq : Fintype.card Fq = p ^ (2 * t)) (hf_monic : f.Monic)
    (hf_irr : Irreducible f) (hf_deg : f.natDegree = 2 * t) (hα_root : Polynomial.aeval α f = 0) :
    Nat.card (codeCD2 Fq p t α) = p ^ (2 * (2 * t) - 1) := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := codeCD2 Fq p t α), finrank_codeCD2 ht hq
    hf_monic hf_irr hf_deg hα_root, Nat.card_zmod]
/-- Table 2 frequency $A_{w_1}(C_{D2}) = p^{2m - 1} - 1 - p^{m - 1}(p - 1)$. -/
def freqCD2W1 (p t : ℕ) : ℕ := p ^ (2 * (2 * t) - 1) - 1 - p ^ (2 * t - 1) * (p - 1)
variable (Fq p t)
/-- Table 2 frequency $A_{w_3}(C_{D2}) = (p - 1)(p^t + S - p + 1) p^{t - 2}$. -/
noncomputable def freqCD2W3 : ℕ := (((p : ℤ) - 1) * ((p : ℤ) ^ t + deltaCharSumInt Fq p t - (p : ℤ)
  + 1) * (p : ℤ) ^ (t - 2)).toNat
/-- Table 2 frequency $A_{w_4}(C_{D2}) = (p - 1)(p^{t + 1} - p^t + p - 1 - S) p^{t - 2}$. -/
noncomputable def freqCD2W4 : ℕ := (((p : ℤ) - 1) * ((p : ℤ) ^ (t + 1) - (p : ℤ) ^ t + (p : ℤ) - 1 -
  deltaCharSumInt Fq p t) * (p : ℤ) ^ (t - 2)).toNat
variable {Fq p t} {α : Fq} {f : Polynomial (ZMod p)}
/-- Definitional equation for `freqCD2W3`. -/
theorem freqCD2W3_def : freqCD2W3 Fq p t =
    (((p : ℤ) - 1) * ((p : ℤ) ^ t + deltaCharSumInt Fq p t - (p : ℤ) + 1) *
      (p : ℤ) ^ (t - 2)).toNat := rfl
/-- Definitional equation for `freqCD2W4`. -/
theorem freqCD2W4_def : freqCD2W4 Fq p t =
    (((p : ℤ) - 1) * ((p : ℤ) ^ (t + 1) - (p : ℤ) ^ t + (p : ℤ) - 1 - deltaCharSumInt Fq p t) *
      (p : ℤ) ^ (t - 2)).toNat := rfl
/-- For $t > 2$, $\mathbb{Z}$-cast formula for `freqCD2W1`. -/
theorem coe_freqCD2W1 (ht : 2 < t) : (freqCD2W1 p t : ℤ) = (p : ℤ) ^ (2 * (2 * t) - 1) - 1 - (p : ℤ)
    ^ (2 * t - 1) * ((p : ℤ) - 1) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le; have h1 : 1 ≤ p ^ (2 * (2 * t) - 1) :=
    Nat.one_le_pow _ _ (by omega); have h2 : p ^ (2 * t - 1) * (p - 1) + 1 ≤ p ^ (2 * (2 * t) - 1)
    := by
    calc p ^ (2 * t - 1) * (p - 1) + 1 ≤ p ^ (2 * t - 1) * (p - 1) + p ^ (2 * t - 1) :=
      Nat.add_le_add_left (Nat.one_le_pow _ _ (by omega)) _
      _ = p ^ (2 * t - 1) * p := by rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
      _ = p ^ (2 * t) := by rw [← pow_succ, show 2 * t - 1 + 1 = 2 * t by omega]
      _ ≤ p ^ (2 * (2 * t) - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [freqCD2W1, Nat.cast_sub (by omega), Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_sub (by omega), Nat.cast_one]
/-- Positivity of `freqCD2W1 p t` for $t > 2$. -/
theorem freqCD2W1_pos (ht : 2 < t) : 0 < freqCD2W1 p t := by
  have hp2 : (2 : ℤ) ≤ (p : ℤ) := (by exact_mod_cast (Fact.out : p.Prime).two_le); have hpow : (p :
    ℤ) ^ (2 * t - 1) * (p : ℤ) < (p : ℤ) ^ (2 * (2 * t) - 1) :=
    (by rw [← pow_succ, show 2 * t - 1 + 1 = 2 * t by omega]; exact pow_lt_pow_right₀ (by omega)
          (by omega)); have h1 : (1 : ℤ) ≤ (p : ℤ) ^ (2 * t - 1) := one_le_pow₀ (by omega); have
    hpos : (0 : ℤ) < (freqCD2W1 p t : ℤ) := (by rw [coe_freqCD2W1 ht]; nlinarith); exact_mod_cast
    hpos
/-- For $t > 2$, $\mathbb{Z}$-cast formula for `freqCD2W3`. -/
theorem coe_freqCD2W3 (ht : 2 < t) (hq : Fintype.card Fq = p ^ (2 * t)) : (freqCD2W3 Fq p t : ℤ) =
    ((p : ℤ) - 1) * ((p : ℤ) ^ t + deltaCharSumInt Fq p t - (p : ℤ) + 1) * (p : ℤ) ^ (t - 2) := by
  rw [freqCD2W3, Int.toNat_of_nonneg]; have hp2 : (2 : ℤ) ≤ (p : ℤ) :=
    (by exact_mod_cast (Fact.out : p.Prime).two_le); have hS := (deltaCharSumInt_bounds (Fq := Fq)
    ht hq).1; have h1 : 0 ≤ (p : ℤ) - 1 := (by omega); have h2 : 0 ≤ (p : ℤ) ^ t + deltaCharSumInt
    Fq p t - (p : ℤ) + 1 := (by omega); have h3 : 0 ≤ (p : ℤ) ^ (t - 2) := pow_nonneg (by omega) (t
    - 2); exact mul_nonneg (mul_nonneg h1 h2) h3
/-- Positivity of `freqCD2W3 Fq p t` for $t > 2$. -/
theorem freqCD2W3_pos (ht : 2 < t) (hq : Fintype.card Fq = p ^ (2 * t)) : 0 < freqCD2W3 Fq p t := by
  have hp2 : (2 : ℤ) ≤ (p : ℤ) := (by exact_mod_cast (Fact.out : p.Prime).two_le); have hS :=
    (deltaCharSumInt_bounds (Fq := Fq) ht hq).1; have h1 : 0 < (p : ℤ) - 1 := (by omega); have h2 :
    0 < (p : ℤ) ^ t + deltaCharSumInt Fq p t - (p : ℤ) + 1 := (by omega); have h3 : 0 < (p : ℤ) ^ (t
    - 2) := pow_pos (by omega) (t - 2); have hpos : (0 : ℤ) < (freqCD2W3 Fq p t : ℤ) :=
    (by rw [coe_freqCD2W3 ht hq]; exact mul_pos (mul_pos h1 h2) h3); exact_mod_cast hpos
/-- For $t > 2$, $\mathbb{Z}$-cast and lower bound for `freqCD2W4`. -/
theorem coe_freqCD2W4_and_sub_pos (ht : 2 < t) (hq : Fintype.card Fq = p ^ (2 * t)) : (freqCD2W4 Fq
    p t : ℤ) = ((p : ℤ) - 1) * ((p : ℤ) ^ (t + 1) - (p : ℤ) ^ t + (p : ℤ) - 1 - deltaCharSumInt Fq p
    t) * (p : ℤ) ^ (t - 2) ∧ 0 < ((p : ℤ) - 1) * ((p : ℤ) ^ (t + 1) - (p : ℤ) ^ t + (p : ℤ) - 1 -
    deltaCharSumInt Fq p t) * (p : ℤ) ^ (t - 2) - ((p : ℤ) - 1) * (p : ℤ) ^ (t - 1) := by
  have hp2 : (2 : ℤ) ≤ (p : ℤ) := (by exact_mod_cast (Fact.out : p.Prime).two_le); have hS :=
    (deltaCharSumInt_bounds (Fq := Fq) ht hq).2; have hpow : (p : ℤ) ^ (t - 1) = (p : ℤ) * (p : ℤ) ^
    (t - 2) := (by rw [← pow_succ', show t - 2 + 1 = t - 1 by omega]); have hpow2 : (p : ℤ) ^ (t +
    1) = (p : ℤ) * (p : ℤ) ^ t := pow_succ' (p : ℤ) t; have h1 : 0 < (p : ℤ) - 1 := (by omega); have
    h2 : 0 < (p : ℤ) ^ (t - 2) := pow_pos (by omega) (t - 2); have hpt : (p : ℤ) ^ t * 2 ≤ (p : ℤ) *
    (p : ℤ) ^ t := (by nlinarith [pow_nonneg (by omega : (0 : ℤ) ≤ p) t]); have h3 : 0 < (p : ℤ) ^
    (t + 1) - (p : ℤ) ^ t - 1 - deltaCharSumInt Fq p t := (by linarith); have hsub : ((p : ℤ) - 1) *
    ((p : ℤ) ^ (t + 1) - (p : ℤ) ^ t + (p : ℤ) - 1 - deltaCharSumInt Fq p t) * (p : ℤ) ^ (t - 2) -
    ((p : ℤ) - 1) * (p : ℤ) ^ (t - 1) = ((p : ℤ) - 1) * ((p : ℤ) ^ (t + 1) - (p : ℤ) ^ t - 1 -
    deltaCharSumInt Fq p t) * (p : ℤ) ^ (t - 2) := (by rw [hpow]; ring); have hsub_pos : 0 < ((p :
    ℤ) - 1) * ((p : ℤ) ^ (t + 1) - (p : ℤ) ^ t + (p : ℤ) - 1 - deltaCharSumInt Fq p t) * (p : ℤ) ^
    (t - 2) - ((p : ℤ) - 1) * (p : ℤ) ^ (t - 1) := (by rw [hsub]; exact mul_pos (mul_pos h1 h3) h2);
    have h4 : 0 ≤ ((p : ℤ) - 1) * (p : ℤ) ^ (t - 1) := mul_nonneg (by omega) (pow_nonneg (by omega)
    (t - 1)); exact ⟨Int.toNat_of_nonneg (by linarith), hsub_pos⟩
/-- For $t > 2$, $\mathbb{Z}$-cast formula for `freqCD2W4`. -/
theorem coe_freqCD2W4 (ht : 2 < t) (hq : Fintype.card Fq = p ^ (2 * t)) : (freqCD2W4 Fq p t : ℤ) =
  ((p : ℤ) - 1) * ((p : ℤ) ^ (t + 1) - (p : ℤ) ^ t + (p : ℤ) - 1 - deltaCharSumInt Fq p t) * (p : ℤ)
  ^ (t - 2) := (coe_freqCD2W4_and_sub_pos ht hq).1
/-- Positivity of `freqCD2W4 Fq p t` for $t > 2$. -/
theorem freqCD2W4_pos (ht : 2 < t) (hq : Fintype.card Fq = p ^ (2 * t)) : 0 < freqCD2W4 Fq p t := by
  have hp2 : (2 : ℤ) ≤ (p : ℤ) := (by exact_mod_cast (Fact.out : p.Prime).two_le); have h1 : 0 < ((p
    : ℤ) - 1) * (p : ℤ) ^ (t - 1) := mul_pos (by omega) (pow_pos (by omega) (t - 1)); have h2 :=
    (coe_freqCD2W4_and_sub_pos (Fq := Fq) ht hq).2; have hpos : (0 : ℤ) < (freqCD2W4 Fq p t : ℤ) :=
    (by rw [coe_freqCD2W4 ht hq]; linarith); exact_mod_cast hpos
omit [DecidableEq Fq] in
/-- Number of $(a, b) \in P_{D2}(\alpha)$ with $a \in \mathbb{F}_p^\times$ is $(p - 1) p^{2t - 1}$.
-/
private lemma card_paramSubspaceCD2_memBaseFieldUnits [DecidablePred (memBaseFieldUnits (Fq := Fq)
    p)] [DecidablePred (· ∈ paramSubspaceCD2 Fq p t α)] (ht : 0 < t) (hq : Fintype.card Fq = p ^ (2
    * t)) (hf_monic : f.Monic) (hf_irr : Irreducible f) (hf_deg : f.natDegree = 2 * t) (hα_root :
    Polynomial.aeval α f = 0) : ((Finset.univ : Finset (Fq × Fq)).filter fun ab : Fq × Fq ↦ ab ∈
    paramSubspaceCD2 Fq p t α ∧ memBaseFieldUnits p ab.1).card = (p - 1) * p ^ (2 * t - 1) := by
  classical
  let c0 := powerBasisCoordZero ht hq hf_monic hf_irr hf_deg hα_root; let A : Finset Fq :=
    Finset.univ.filter fun a : Fq ↦ memBaseFieldUnits p a; have hA_card : A.card = p - 1 := by
    have hA_eq : A = (Finset.univ.erase (0 : ZMod p)).image (algebraMap (ZMod p) Fq) :=
      (by ext a; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, and_true,
            Finset.mem_image, Finset.mem_erase, memBaseFieldUnits_iff]); rw [hA_eq,
      Finset.card_image_of_injective _ (algebraMap (ZMod p) Fq).injective, Finset.card_erase_of_mem
      (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have hmaps : ∀ ab ∈ (Finset.univ : Finset (Fq × Fq)).filter (fun ab : Fq × Fq ↦ ab ∈
    paramSubspaceCD2 Fq p t α ∧ memBaseFieldUnits p ab.1), ab.1 ∈ A := fun ab hab ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hab).2.2⟩; rw
    [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := A) hmaps]; have hfiber : ∀ a ∈ A,
    (((Finset.univ : Finset (Fq × Fq)).filter (fun ab : Fq × Fq ↦ ab ∈ paramSubspaceCD2 Fq p t α ∧
    memBaseFieldUnits p ab.1)).filter fun ab : Fq × Fq ↦ ab.1 = a).card = p ^ (2 * t - 1) := fun a
    ha ↦ by
    have ha_mem : memBaseFieldUnits p a := (Finset.mem_filter.mp ha).2; have hbij : ((((Finset.univ
      : Finset (Fq × Fq)).filter (fun ab : Fq × Fq ↦ ab ∈ paramSubspaceCD2 Fq p t α ∧
      memBaseFieldUnits p ab.1)).filter fun ab : Fq × Fq ↦ ab.1 = a).card) = (Finset.univ : Finset
      (higherPowerSpan Fq p t α)).card := by
      refine Finset.card_bij (fun ab _ ↦ ⟨ab.2 - algebraMap (ZMod p) Fq (c0 ab.2),
        sub_algebraMap_powerBasisCoordZero_mem_higherPowerSpan ht hq hf_monic hf_irr hf_deg hα_root
        ab.2⟩) (fun _ _ ↦ Finset.mem_univ _) (fun ab₁ hab₁ ab₂ hab₂ hsub ↦ ?_) (fun h _ ↦ ?_)
      · rw [Finset.mem_filter, Finset.mem_filter] at hab₁ hab₂; have hc1 :=
          (mem_paramSubspaceCD2_iff_powerBasisCoordZero_eq ht hq hf_monic hf_irr hf_deg hα_root).mp
          hab₁.1.2.1; have hc2 := (mem_paramSubspaceCD2_iff_powerBasisCoordZero_eq ht hq hf_monic
          hf_irr hf_deg hα_root).mp hab₂.1.2.1; have hval := congrArg Subtype.val hsub; dsimp only
          at hval; rw [← hc1, ← hc2, hab₁.2, hab₂.2] at hval; exact Prod.ext (hab₁.2.trans
          hab₂.2.symm) (sub_left_injective hval)
      · have hh0 : c0 h.1 = 0 :=
          (by let x : Fq := h.1; have hh : x ∈ higherPowerSpan Fq p t α := h.2; rw
                [higherPowerSpan_eq_ker_powerBasisCoordZero ht hq hf_monic hf_irr hf_deg hα_root,
                LinearMap.mem_ker] at hh; exact hh); refine ⟨(a, algebraMap (ZMod p) Fq (c0 a) +
          h.1), ?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_filter]; refine ⟨⟨Finset.mem_univ _, ?_, ha_mem⟩, rfl⟩
          rw [mem_paramSubspaceCD2_iff_powerBasisCoordZero_eq ht hq hf_monic hf_irr hf_deg hα_root];
            change c0 a = c0 (algebraMap (ZMod p) Fq (c0 a) + h.1); rw [map_add,
            powerBasisCoordZero_algebraMap, hh0, add_zero]
        · apply Subtype.ext; dsimp only; rw [map_add,
            powerBasisCoordZero_algebraMap, hh0, add_zero, add_sub_cancel_left]
    rw [hbij, Finset.card_univ, ← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod
      p), finrank_higherPowerSpan ht hq hf_monic hf_irr hf_deg hα_root, Nat.card_zmod]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, hA_card, smul_eq_mul]
/-- Every codeword of `codeCD2 Fq p t α` has weight in `{0, w₁, w₃, w₄}`. -/
theorem hammingNorm_mem_codeCD2_cases (ht : 2 < t) (hq : Fintype.card Fq = p ^ (2 * t)) (hf_monic :
    f.Monic) (hf_irr : Irreducible f) (hf_deg : f.natDegree = 2 * t) (hα_root : Polynomial.aeval α f
    = 0) {c : WordCD Fq p t} (hc : c ∈ codeCD2 Fq p t α) : hammingNorm c = 0 ∨ hammingNorm c =
    weightW1 p t ∨ hammingNorm c = weightW3 Fq p t ∨ hammingNorm c = weightW4 Fq p t := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fqˣ); have hord_g : orderOf (g : Fq) = p ^ (2 *
    t) - 1 := (by rw [orderOf_units, orderOf_eq_card_of_forall_mem_zpowers hg,
                    Nat.card_eq_fintype_card, Fintype.card_units, hq]); rcases mem_codeCD2_iff.mp hc
    with ⟨ab, hab_mem, rfl⟩; by_cases hab0 : ab = (0, 0)
  · subst hab0; left; change hammingNorm (codewordMap Fq p t 0) = 0; rw [map_zero, hammingNorm_zero]
  · right; have hwt := hammingNorm_codewordMap_eq (α := (g : Fq)) ht hq hord_g hab0; by_cases ha : ¬
      memBaseFieldUnits p ab.1
    · left; rw [hwt, ite_eq_left_iff.mpr fun h ↦ (h ha).elim]
    · push Not at ha; have hb : ab.2 ≠ 0 := snd_ne_zero_of_mem_paramSubspaceCD2_of_memBaseFieldUnits
        (by omega) hq hf_monic hf_irr hf_deg hα_root hab_mem ha; rw [hwt, ite_eq_right_iff.mpr fun h
        ↦ (h ha).elim, ite_eq_right_iff.mpr fun h ↦ (hb h).elim]; split_ifs
      · right; left; rfl
      · right; right; rfl
/-- Outside `{0, w₁, w₃, w₄}`, the weight distribution of `codeCD2 Fq p t α` vanishes. -/
theorem weightDistribution_codeCD2_eq_zero_of_not_mem (ht : 2 < t) (hq : Fintype.card Fq = p ^ (2 *
    t)) (hf_monic : f.Monic) (hf_irr : Irreducible f) (hf_deg : f.natDegree = 2 * t) (hα_root :
    Polynomial.aeval α f = 0) {w : ℕ} (hw0 : w ≠ 0) (hw1 : w ≠ weightW1 p t) (hw3 : w ≠ weightW3 Fq
    p t) (hw4 : w ≠ weightW4 Fq p t) : (codeCD2 Fq p t α : Set (WordCD Fq p t)).weightDistribution w
    = 0 := by
  by_contra hne; have hfin : (codeCD2 Fq p t α : Set (WordCD Fq p t)).Finite := Set.toFinite _;
    obtain ⟨c, hc, hcw⟩ := (Set.weightDistribution_ne_zero_iff hfin).mp hne; rcases
    hammingNorm_mem_codeCD2_cases ht hq hf_monic hf_irr hf_deg hα_root hc with h | h | h | h <;>
    simp_all
/-- Exact multiplicity $A_{w_1}(C_{D2}) = \mathrm{freqCD2W1}\ p\ t$ for $t > 2$. -/
theorem weightDistribution_codeCD2_w1 (ht : 2 < t) (hq : Fintype.card Fq = p ^ (2 * t)) (hf_monic :
    f.Monic) (hf_irr : Irreducible f) (hf_deg : f.natDegree = 2 * t) (hα_root : Polynomial.aeval α f
    = 0) : (codeCD2 Fq p t α : Set (WordCD Fq p t)).weightDistribution (weightW1 p t) = freqCD2W1 p
    t := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fqˣ); have hord_g : orderOf (g : Fq) = p ^ (2 *
    t) - 1 := (by rw [orderOf_units, orderOf_eq_card_of_forall_mem_zpowers hg,
                    Nat.card_eq_fintype_card, Fintype.card_units, hq]); have hfin : (codeCD2 Fq p t
    α : Set (WordCD Fq p t)).Finite := Set.toFinite _; rw [Set.weightDistribution_eq_card_filter
    hfin]; let P := (Finset.univ : Finset (Fq × Fq)).filter (· ∈ paramSubspaceCD2 Fq p t α); have
    hP_card : P.card = p ^ (2 * (2 * t) - 1) :=
    (by have hbij_P : P.card = (Finset.univ : Finset (paramSubspaceCD2 Fq p t α)).card :=
          Finset.card_bij (fun ab hab ↦ ⟨ab, (Finset.mem_filter.mp hab).2⟩) (fun _ _ ↦
          Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun x _ ↦ ⟨x.1,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, rfl⟩); rw [hbij_P, Finset.card_univ, ←
          Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod p),
          finrank_paramSubspaceCD2 (by omega) hq hf_monic hf_irr hf_deg hα_root, Nat.card_zmod]);
    have hbij : (hfin.toFinset.filter fun c ↦ hammingNorm c = weightW1 p t).card = ((P.erase (0,
    0)).filter fun ab : Fq × Fq ↦ ¬ memBaseFieldUnits p ab.1).card := by
    refine (Finset.card_bij (fun ab _ ↦ codewordMap Fq p t ab) (fun ab hab ↦ ?_) (fun ab₁ _ ab₂ _ h
      ↦ codewordMap_injective ht hq h) (fun c hc ↦ ?_)).symm
    · rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_filter] at hab; rw [Finset.mem_filter,
        Set.Finite.mem_toFinset]; refine ⟨mem_codeCD2_iff.mpr ⟨ab, hab.1.2.2, rfl⟩, ?_⟩
      rw [hammingNorm_codewordMap_eq (α := (g : Fq)) ht hq hord_g hab.1.1, ite_eq_left_iff.mpr fun h
        ↦ (h hab.2).elim]
    · rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hc; rcases hc with ⟨hc_mem, hwt⟩; rcases
        mem_codeCD2_iff.mp hc_mem with ⟨ab, hab_mem, rfl⟩; have hab0 : ab ≠ (0, 0) :=
        (by intro h0; subst h0; change hammingNorm (codewordMap Fq p t 0) = weightW1 p t at hwt; rw
              [map_zero, hammingNorm_zero] at hwt; exact weightW1_pos.ne hwt); have ha : ¬
        memBaseFieldUnits p ab.1 := by
        intro ha_mem; have hb : ab.2 ≠ 0 := snd_ne_zero_of_mem_paramSubspaceCD2_of_memBaseFieldUnits
          (by omega) hq hf_monic hf_irr hf_deg hα_root hab_mem ha_mem; rw
          [hammingNorm_codewordMap_eq (α := (g : Fq)) ht hq hord_g hab0, ite_eq_right_iff.mpr fun h
          ↦ (h ha_mem).elim, ite_eq_right_iff.mpr fun h ↦ (hb h).elim] at hwt; split_ifs at hwt
        · exact (weightW3_lt_weightW1 ht hq).ne hwt
        · exact (weightW1_lt_weightW4 ht hq).ne' hwt
      exact ⟨ab, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hab0, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hab_mem⟩⟩, ha⟩, rfl⟩
  rw [hbij]; have h0_mem : ((0, 0) : Fq × Fq) ∈ P.filter fun ab : Fq × Fq ↦ ¬ memBaseFieldUnits p
    ab.1 := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (paramSubspaceCD2 Fq p
    t α).zero_mem⟩, not_memBaseFieldUnits_zero⟩; have hfeq : ((P.erase (0, 0)).filter fun ab : Fq ×
    Fq ↦ ¬ memBaseFieldUnits p ab.1) = (P.filter fun ab : Fq × Fq ↦ ¬ memBaseFieldUnits p
    ab.1).erase (0, 0) := (by ext ab; simp only [Finset.mem_filter, Finset.mem_erase, and_assoc]);
    have hadd := Finset.card_filter_add_card_filter_not (s := P) (p := fun ab : Fq × Fq ↦
    memBaseFieldUnits p ab.1); have hP_units : (P.filter fun ab : Fq × Fq ↦ memBaseFieldUnits p
    ab.1).card = p ^ (2 * t - 1) * (p - 1) :=
    (by rw [mul_comm, ← card_paramSubspaceCD2_memBaseFieldUnits (by omega) hq hf_monic hf_irr hf_deg
          hα_root]; congr 1; ext ab; simp [P]); rw [hP_units, hP_card] at hadd; rw [hfeq,
    Finset.card_erase_of_mem h0_mem, freqCD2W1]; omega
/-- **General three-weight distribution of $C_{D2}$**: for any root $\alpha \in \mathbb{F}_q$ of any
monic irreducible polynomial $f \in \mathbb{F}_p[X]$ of degree $2t$ ($t > 2$),
- $A_0(C_{D2}) = 1$,
- $A_{w_1}(C_{D2}) = \mathrm{freqCD2W1}\ p\ t$,
- $A_{w_3}(C_{D2}) = \mathrm{freqCD2W3}\ Fq\ p\ t + A_1(C_{D2}^\perp) \, p^{t - 1}$,
- $(A_{w_4}(C_{D2}) : \mathbb{Z}) =
  (\mathrm{freqCD2W4}\ Fq\ p\ t : \mathbb{Z}) - (A_1(C_{D2}^\perp) : \mathbb{Z}) \, p^{t - 1}$. -/
theorem weightDistribution_codeCD2_general (ht : 2 < t) (hq : Fintype.card Fq = p ^ (2 * t))
    (hf_monic : f.Monic) (hf_irr : Irreducible f) (hf_deg : f.natDegree = 2 * t) (hα_root :
    Polynomial.aeval α f = 0) : (codeCD2 Fq p t α : Set (WordCD Fq p t)).weightDistribution 0 = 1 ∧
    (codeCD2 Fq p t α : Set (WordCD Fq p t)).weightDistribution (weightW1 p t) = freqCD2W1 p t ∧
    (codeCD2 Fq p t α : Set (WordCD Fq p t)).weightDistribution (weightW3 Fq p t) = freqCD2W3 Fq p t
    + (codeCD2Dual Fq p t α : Set (WordCD Fq p t)).weightDistribution 1 * p ^ (t - 1) ∧ ((codeCD2 Fq
    p t α : Set (WordCD Fq p t)).weightDistribution (weightW4 Fq p t) : ℤ) = (freqCD2W4 Fq p t : ℤ)
    - ((codeCD2Dual Fq p t α : Set (WordCD Fq p t)).weightDistribution 1 : ℤ) * (p : ℤ) ^ (t - 1) :=
    by
  let C := (codeCD2 Fq p t α : Set (WordCD Fq p t)); have hA0 : C.weightDistribution 0 = 1 :=
    Set.weightDistribution_zero (codeCD2 Fq p t α).zero_mem; have hA1 : C.weightDistribution
    (weightW1 p t) = freqCD2W1 p t := weightDistribution_codeCD2_w1 ht hq hf_monic hf_irr hf_deg
    hα_root; let n := Fintype.card (definingSet Fq p t); have hn_eq : n = p ^ (2 * (2 * t) - 1) - 1
    := (by dsimp [n]; rw [Fintype.card_coe, card_definingSet (by omega) hq]); let S4 : Finset ℕ :=
    {0, weightW3 Fq p t, weightW1 p t, weightW4 Fq p t}; have h03 : 0 < weightW3 Fq p t :=
    weightW3_pos ht hq; have h31 : weightW3 Fq p t < weightW1 p t := weightW3_lt_weightW1 ht hq;
    have h14 : weightW1 p t < weightW4 Fq p t := weightW1_lt_weightW4 ht hq; have hS4_sub : S4 ⊆
    Finset.range (n + 1) := by
    intro w hw; rw [Finset.mem_range]; simp only [S4, Finset.mem_insert, Finset.mem_singleton]
      at hw; have h4_le : weightW4 Fq p t < n + 1 := by
      have hp2 : (2 : ℤ) ≤ (p : ℤ) := (by exact_mod_cast (Fact.out : p.Prime).two_le); have hS :=
        (deltaCharSumInt_bounds (Fq := Fq) ht hq).2; have hpow1 : (p : ℤ) ^ (2 * (2 * t) - 1) = (p :
        ℤ) ^ (2 * (2 * t) - 2) * (p : ℤ) :=
        (by rw [← pow_succ, show 2 * (2 * t) - 2 + 1 = 2 * (2 * t) - 1 by omega]); have hpow2 : (p :
        ℤ) ^ (2 * (2 * t) - 2) = (p : ℤ) ^ (2 * t - 2) * (p : ℤ) ^ t * (p : ℤ) ^ t :=
        (by rw [show 2 * (2 * t) - 2 = (2 * t - 2) + t + t by omega, pow_add, pow_add]); have
        hn_cast : ((n + 1 : ℕ) : ℤ) = (p : ℤ) ^ (2 * (2 * t) - 1) :=
        (by have : 1 ≤ p ^ (2 * (2 * t) - 1) := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos; rw
              [hn_eq, Nat.sub_add_cancel this, Nat.cast_pow]); have h1 : 0 < (p : ℤ) ^ (2 * t - 2)
        := pow_pos (by omega) (2 * t - 2); have h2 : 2 * (p : ℤ) ^ t < (p : ℤ) ^ t * (p : ℤ) ^ t :=
        (by have : (8 : ℤ) ≤ (p : ℤ) ^ t := le_trans (by norm_num : (8 : ℤ) ≤ 2 ^ 3)
              ((pow_le_pow_left₀ (by omega) hp2 3).trans (pow_le_pow_right₀ (by omega) (by omega)));
              nlinarith); have hlt_int : (weightW4 Fq p t : ℤ) < ((n + 1 : ℕ) : ℤ) :=
        (by rw [coe_weightW4 ht hq, hn_cast, hpow1, hpow2]; nlinarith); exact_mod_cast hlt_int
    rcases hw with rfl | rfl | rfl | rfl <;> omega
  have hsum0 := pless_power_moment_zero (codeCD2 Fq p t α); have hsum1 := pless_power_moment_one
    (codeCD2 Fq p t α) (by rw [finrank_codeCD2 ht hq hf_monic hf_irr hf_deg hα_root]; omega); rw
    [finrank_codeCD2 ht hq hf_monic hf_irr hf_deg hα_root] at hsum0 hsum1; have hvanish0 : ∀ w ∈
    Finset.range (n + 1), w ∉ S4 → C.weightDistribution w = 0 :=
    (by intro w _ hw; simp only [S4, Finset.mem_insert, Finset.mem_singleton, not_or] at hw; exact
          weightDistribution_codeCD2_eq_zero_of_not_mem ht hq hf_monic hf_irr hf_deg hα_root hw.1
          hw.2.2.1 hw.2.1 hw.2.2.2); have hvanish1 : ∀ w ∈ Finset.range (n + 1), w ∉ S4 → (w : ℤ) *
    (C.weightDistribution w : ℤ) = 0 := fun w hw hnot ↦ by
    rw [hvanish0 w hw hnot, Nat.cast_zero, mul_zero]
  rw [← Finset.sum_subset hS4_sub hvanish0] at hsum0; rw [← Finset.sum_subset hS4_sub hvanish1]
    at hsum1; have hS4_sum0 : (∑ j ∈ S4, C.weightDistribution j) = C.weightDistribution 0 +
    C.weightDistribution (weightW3 Fq p t) + C.weightDistribution (weightW1 p t) +
    C.weightDistribution (weightW4 Fq p t) :=
    (by simp only [S4, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, h03.ne,
          (h03.trans h31).ne, ((h03.trans h31).trans h14).ne, h31.ne, (h31.trans h14).ne, h14.ne,
          or_self, not_false_eq_true, Finset.sum_singleton]; ring); have hS4_sum1 : (∑ j ∈ S4, (j :
    ℤ) * (C.weightDistribution j : ℤ)) = (weightW3 Fq p t : ℤ) * (C.weightDistribution (weightW3 Fq
    p t) : ℤ) + (weightW1 p t : ℤ) * (C.weightDistribution (weightW1 p t) : ℤ) + (weightW4 Fq p t :
    ℤ) * (C.weightDistribution (weightW4 Fq p t) : ℤ) :=
    (by simp only [S4, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, h03.ne,
          (h03.trans h31).ne, ((h03.trans h31).trans h14).ne, h31.ne, (h31.trans h14).ne, h14.ne,
          or_self, not_false_eq_true, Finset.sum_singleton, Nat.cast_zero, zero_mul]; ring); rw
    [hS4_sum0, hA0, hA1] at hsum0; rw [hS4_sum1, hA1] at hsum1; have hsum0_int :
    (C.weightDistribution (weightW3 Fq p t) : ℤ) + (C.weightDistribution (weightW4 Fq p t) : ℤ) = (p
    : ℤ) ^ (2 * t - 1) * ((p : ℤ) - 1) :=
    (by have hcast := congrArg (fun m : ℕ ↦ (m : ℤ)) hsum0; push_cast at hcast; rw [coe_freqCD2W1
          ht] at hcast; linarith); have hn_int : (n : ℤ) = (p : ℤ) ^ (2 * (2 * t) - 1) - 1 :=
    (by have : 1 ≤ p ^ (2 * (2 * t) - 1) := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos; rw [hn_eq,
          Nat.cast_sub this, Nat.cast_pow, Nat.cast_one]); change (weightW3 Fq p t : ℤ) *
    (C.weightDistribution (weightW3 Fq p t) : ℤ) + (weightW1 p t : ℤ) * (freqCD2W1 p t : ℤ) +
    (weightW4 Fq p t : ℤ) * (C.weightDistribution (weightW4 Fq p t) : ℤ) = (p : ℤ) ^ (2 * (2 * t) -
    1 - 1) * ((p : ℤ) * (n : ℤ) - (n : ℤ) - ((codeCD2Dual Fq p t α : Set (WordCD Fq p
    t)).weightDistribution 1 : ℤ)) at hsum1; rw [hn_int, coe_weightW1, coe_weightW3 ht hq,
    coe_weightW4 ht hq, coe_freqCD2W1 ht, show 2 * (2 * t) - 1 - 1 = 2 * (2 * t) - 2 by omega]
    at hsum1; have hf34_sum : (freqCD2W3 Fq p t : ℤ) + (freqCD2W4 Fq p t : ℤ) = (p : ℤ) ^ (2 * t -
    1) * ((p : ℤ) - 1) :=
    (by rw [coe_freqCD2W3 ht hq, coe_freqCD2W4 ht hq]; have hpow1 : (p : ℤ) ^ (t + 1) = (p : ℤ) ^ (t
          - 2) * (p : ℤ) ^ 3 := (by rw [← pow_add, show t - 2 + 3 = t + 1 by omega]); have hpow2 :
          (p : ℤ) ^ t = (p : ℤ) ^ (t - 2) * (p : ℤ) ^ 2 :=
          (by rw [← pow_add, show t - 2 + 2 = t by omega]); have hpow3 : (p : ℤ) ^ (2 * t - 1) = ((p
          : ℤ) ^ (t - 2)) ^ 2 * (p : ℤ) ^ 3 :=
          (by rw [← pow_mul, ← pow_add, show (t - 2) * 2 + 3 = 2 * t - 1 by omega]); rw [hpow1,
          hpow2, hpow3]; ring); have hA3_int : (C.weightDistribution (weightW3 Fq p t) : ℤ) =
    (freqCD2W3 Fq p t : ℤ) + ((codeCD2Dual Fq p t α : Set (WordCD Fq p t)).weightDistribution 1 : ℤ)
    * (p : ℤ) ^ (t - 1) := by
    have hp_pos : (0 : ℤ) < (p : ℤ) := (by exact_mod_cast (Fact.out : p.Prime).pos); have hpt3_ne :
      (p : ℤ) ^ (3 * t - 1) ≠ 0 := (pow_pos hp_pos (3 * t - 1)).ne'; apply mul_left_cancel₀ hpt3_ne;
      have hpow_a : (p : ℤ) ^ t = (p : ℤ) ^ (t - 2) * (p : ℤ) ^ 2 :=
      (by rw [← pow_add, show t - 2 + 2 = t by omega]); have hpow_b : (p : ℤ) ^ (t - 1) = (p : ℤ) ^
      (t - 2) * (p : ℤ) := (by rw [← pow_succ, show t - 2 + 1 = t - 1 by omega]); have hpow_c : (p :
      ℤ) ^ (2 * t - 2) = ((p : ℤ) ^ (t - 2)) ^ 2 * (p : ℤ) ^ 2 :=
      (by rw [← pow_mul, ← pow_add, show (t - 2) * 2 + 2 = 2 * t - 2 by omega]); have hpow_d : (p :
      ℤ) ^ (2 * t - 1) = ((p : ℤ) ^ (t - 2)) ^ 2 * (p : ℤ) ^ 3 :=
      (by rw [← pow_mul, ← pow_add, show (t - 2) * 2 + 3 = 2 * t - 1 by omega]); have hpow_e : (p :
      ℤ) ^ (3 * t - 1) = ((p : ℤ) ^ (t - 2)) ^ 3 * (p : ℤ) ^ 5 :=
      (by rw [← pow_mul, ← pow_add, show (t - 2) * 3 + 5 = 3 * t - 1 by omega]); have hpow_f : (p :
      ℤ) ^ (2 * (2 * t) - 2) = ((p : ℤ) ^ (t - 2)) ^ 4 * (p : ℤ) ^ 6 :=
      (by rw [← pow_mul, ← pow_add, show (t - 2) * 4 + 6 = 2 * (2 * t) - 2 by omega]); have hpow_g :
      (p : ℤ) ^ (2 * (2 * t) - 1) = ((p : ℤ) ^ (t - 2)) ^ 4 * (p : ℤ) ^ 7 :=
      (by rw [← pow_mul, ← pow_add, show (t - 2) * 4 + 7 = 2 * (2 * t) - 1 by omega]); have hf3 :=
      coe_freqCD2W3 (Fq := Fq) ht hq; rw [hpow_a] at hf3; rw [hpow_f, hpow_g, hpow_d, hpow_c,
      hpow_a] at hsum1; rw [hpow_d] at hsum0_int; rw [hpow_e, hpow_b, hf3]; linear_combination (((p
      : ℤ) ^ (t - 2)) ^ 2 * (p : ℤ) ^ 2 * ((((p : ℤ) ^ (t - 2)) ^ 2 * (p : ℤ) ^ 4 - 1) * ((p : ℤ) -
      1) + ((p : ℤ) ^ (t - 2) * (p : ℤ) ^ 2 + deltaCharSumInt Fq p t))) * hsum0_int - hsum1
  have hA3_nat : C.weightDistribution (weightW3 Fq p t) = freqCD2W3 Fq p t + (codeCD2Dual Fq p t α :
    Set (WordCD Fq p t)).weightDistribution 1 * p ^ (t - 1) := (by exact_mod_cast hA3_int); have
    hA4_int : (C.weightDistribution (weightW4 Fq p t) : ℤ) = (freqCD2W4 Fq p t : ℤ) - ((codeCD2Dual
    Fq p t α : Set (WordCD Fq p t)).weightDistribution 1 : ℤ) * (p : ℤ) ^ (t - 1) :=
    (by linarith [hsum0_int, hf34_sum, hA3_int]); exact ⟨hA0, hA1, hA3_nat, hA4_int⟩
/-- **Repaired Corollary 3.2 (`\label{2D}`, Table 2 weight distribution)**: when $A_1(C_{D2}^\perp)
= 0$, the weight distribution of $C_{D2}$ matches Table 2. -/
theorem weightDistribution_codeCD2_of_dual_one_eq_zero (ht : 2 < t) (hq : Fintype.card Fq = p ^ (2 *
    t)) (hf_monic : f.Monic) (hf_irr : Irreducible f) (hf_deg : f.natDegree = 2 * t) (hα_root :
    Polynomial.aeval α f = 0) (hdual : (codeCD2Dual Fq p t α : Set (WordCD Fq p
    t)).weightDistribution 1 = 0) (w : ℕ) : (codeCD2 Fq p t α : Set (WordCD Fq p
    t)).weightDistribution w = (if w = 0 then 1 else 0) + (if w = weightW1 p t then freqCD2W1 p t
    else 0) + (if w = weightW3 Fq p t then freqCD2W3 Fq p t else 0) + (if w = weightW4 Fq p t then
    freqCD2W4 Fq p t else 0) := by
  obtain ⟨h0, h1, h3, h4⟩ := weightDistribution_codeCD2_general ht hq hf_monic hf_irr hf_deg
    hα_root; rw [hdual, zero_mul, add_zero] at h3; rw [hdual, Nat.cast_zero, zero_mul, sub_zero]
    at h4; have h4_nat : (codeCD2 Fq p t α : Set (WordCD Fq p t)).weightDistribution (weightW4 Fq p
    t) = freqCD2W4 Fq p t := (by exact_mod_cast h4); have h03 : 0 < weightW3 Fq p t := weightW3_pos
    ht hq; have h31 : weightW3 Fq p t < weightW1 p t := weightW3_lt_weightW1 ht hq; have h14 :
    weightW1 p t < weightW4 Fq p t := weightW1_lt_weightW4 ht hq; by_cases hw0 : w = 0
  · subst hw0; simp [h0, h03.ne, (h03.trans h31).ne, ((h03.trans h31).trans h14).ne]
  · by_cases hw1 : w = weightW1 p t
    · subst hw1; simp [h1, (h03.trans h31).ne', h31.ne', h14.ne]
    · by_cases hw3 : w = weightW3 Fq p t
      · subst hw3; simp [h3, h03.ne', h31.ne, (h31.trans h14).ne]
      · by_cases hw4 : w = weightW4 Fq p t
        · subst hw4; simp [h4_nat, ((h03.trans h31).trans h14).ne', h14.ne', (h31.trans h14).ne']
        · rw [weightDistribution_codeCD2_eq_zero_of_not_mem ht hq hf_monic hf_irr hf_deg hα_root hw0
            hw1 hw3 hw4]; simp [hw0, hw1, hw3, hw4]
/-- **Repaired Corollary 3.2 (`\label{2D}`, Table 2 weight polynomial)**: when $A_1(C_{D2}^\perp) =
0$, the weight polynomial of $C_{D2}$ is given by Table 2. -/
theorem weightPolynomial_codeCD2_of_dual_one_eq_zero (ht : 2 < t) (hq : Fintype.card Fq = p ^ (2 *
    t)) (hf_monic : f.Monic) (hf_irr : Irreducible f) (hf_deg : f.natDegree = 2 * t) (hα_root :
    Polynomial.aeval α f = 0) (hdual : (codeCD2Dual Fq p t α : Set (WordCD Fq p
    t)).weightDistribution 1 = 0) : (codeCD2 Fq p t α : Set (WordCD Fq p t)).weightPolynomial = 1 +
    Polynomial.C (freqCD2W1 p t : ℤ) * Polynomial.X ^ weightW1 p t + Polynomial.C (freqCD2W3 Fq p t
    : ℤ) * Polynomial.X ^ weightW3 Fq p t + Polynomial.C (freqCD2W4 Fq p t : ℤ) * Polynomial.X ^
    weightW4 Fq p t := by
  ext w; rw [Set.coeff_weightPolynomial, weightDistribution_codeCD2_of_dual_one_eq_zero ht hq
    hf_monic hf_irr hf_deg hα_root hdual w]; simp only [Polynomial.coeff_add, Polynomial.coeff_one,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; push_cast; split_ifs <;> ring
/-- **Sharp equivalence for Corollary 3.2 (Table 2)**: the weight distribution of $C_{D2}$ equals
the Table 2 values if and only if $A_1(C_{D2}^\perp) = 0$. -/
theorem weightDistribution_codeCD2_eq_table2_iff (ht : 2 < t) (hq : Fintype.card Fq = p ^ (2 * t))
    (hf_monic : f.Monic) (hf_irr : Irreducible f) (hf_deg : f.natDegree = 2 * t)
    (hα_root : Polynomial.aeval α f = 0) :
    (∀ w : ℕ, (codeCD2 Fq p t α : Set (WordCD Fq p t)).weightDistribution w =
      (if w = 0 then 1 else 0) + (if w = weightW1 p t then freqCD2W1 p t else 0) +
      (if w = weightW3 Fq p t then freqCD2W3 Fq p t else 0) +
      (if w = weightW4 Fq p t then freqCD2W4 Fq p t else 0)) ↔
      (codeCD2Dual Fq p t α : Set (WordCD Fq p t)).weightDistribution 1 = 0 := by
  constructor
  · intro hall
    have hw3 := hall (weightW3 Fq p t)
    have h03 : 0 < weightW3 Fq p t := weightW3_pos ht hq
    have h31 : weightW3 Fq p t < weightW1 p t := weightW3_lt_weightW1 ht hq
    have h14 : weightW1 p t < weightW4 Fq p t := weightW1_lt_weightW4 ht hq
    simp only [h03.ne', h31.ne, (h31.trans h14).ne, ↓reduceIte, zero_add, add_zero] at hw3
    have hgen := (weightDistribution_codeCD2_general ht hq hf_monic hf_irr hf_deg hα_root).2.2.1
    rw [hw3] at hgen
    have hmul0 : (codeCD2Dual Fq p t α : Set (WordCD Fq p t)).weightDistribution 1 * p ^ (t - 1) =
        0 := by omega
    exact (mul_eq_zero.mp hmul0).resolve_right (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  · intro hdual
    exact weightDistribution_codeCD2_of_dual_one_eq_zero ht hq hf_monic hf_irr hf_deg hα_root hdual

/-- Characterization of coordinates $xy \in D$ orthogonal to every codeword of `codeCD2 Fq p t α`.
-/
theorem forall_mem_paramSubspaceCD2_trace_zero_imp (ht : 0 < t) (hq : Fintype.card Fq = p ^ (2
    * t)) (hf_monic : f.Monic) (hf_irr : Irreducible f) (hf_deg : f.natDegree = 2 * t) (hα_root :
    Polynomial.aeval α f = 0) {xy : definingSet Fq p t} (horth : ∀ (ab : Fq × Fq), ab ∈
    paramSubspaceCD2 Fq p t α → trace1m Fq p (ab.1 * xy.1.1 + ab.2 * xy.1.2) = 0) : xy.1.2 = -xy.1.1
    ∧ xy.1.1 ≠ 0 ∧ trace1m Fq p xy.1.1 ≠ 0 ∧ (∀ a : Fq, trace1m Fq p (a * xy.1.1) =
    powerBasisCoordZero ht hq hf_monic hf_irr hf_deg hα_root a * trace1m Fq p xy.1.1) ∧ trace1m Fq p
    xy.1.1 = -trace1m Fq p (xy.1.1 ^ (p ^ t - 1)) := by
  let c0 := powerBasisCoordZero ht hq hf_monic hf_irr hf_deg hα_root; have h1 (a : Fq) : trace1m Fq
    p (a * xy.1.1) = c0 a * trace1m Fq p xy.1.1 := by
    have ha_mem : (a - algebraMap (ZMod p) Fq (c0 a), (0 : Fq)) ∈ paramSubspaceCD2 Fq p t α :=
      (by rw [mem_paramSubspaceCD2_iff]; exact ⟨0, a - algebraMap (ZMod p) Fq (c0 a),
            sub_algebraMap_powerBasisCoordZero_mem_higherPowerSpan ht hq hf_monic hf_irr hf_deg
            hα_root a, 0, (higherPowerSpan Fq p t α).zero_mem, by simp, by simp⟩); have h0_tr :=
      horth _ ha_mem; simp only [zero_mul, add_zero, sub_mul, map_sub, trace1m_algebraMap_mul,
      sub_eq_zero] at h0_tr; exact h0_tr
  have h2 (b : Fq) : trace1m Fq p (b * xy.1.2) = c0 b * trace1m Fq p xy.1.2 := by
    have hb_mem : ((0 : Fq), b - algebraMap (ZMod p) Fq (c0 b)) ∈ paramSubspaceCD2 Fq p t α :=
      (by rw [mem_paramSubspaceCD2_iff]; exact ⟨0, 0, (higherPowerSpan Fq p t α).zero_mem, b -
            algebraMap (ZMod p) Fq (c0 b), sub_algebraMap_powerBasisCoordZero_mem_higherPowerSpan ht
            hq hf_monic hf_irr hf_deg hα_root b, by simp, by simp⟩); have h0_tr := horth _ hb_mem;
      simp only [zero_mul, zero_add, sub_mul, map_sub, trace1m_algebraMap_mul, sub_eq_zero]
      at h0_tr; exact h0_tr
  have h11 : ((1 : Fq), (1 : Fq)) ∈ paramSubspaceCD2 Fq p t α :=
    (by rw [mem_paramSubspaceCD2_iff_powerBasisCoordZero_eq ht hq hf_monic hf_irr hf_deg hα_root]);
    have hsum_tr : trace1m Fq p xy.1.1 + trace1m Fq p xy.1.2 = 0 :=
    (by have := horth ((1, 1)) h11; simpa [map_add] using this); obtain ⟨u, hu⟩ :=
    trace1m_surjective ht hq (1 : ZMod p); have hsum_zero : xy.1.1 + xy.1.2 = 0 :=
    (by by_contra hne; have htr1 : trace1m Fq p ((u * (xy.1.1 + xy.1.2)⁻¹) * (xy.1.1 + xy.1.2)) = 1
          := (by rw [inv_mul_cancel_right₀ hne, hu]); rw [mul_add, map_add, h1, h2, ← mul_add,
          hsum_tr, mul_zero] at htr1; exact zero_ne_one htr1); have hy_neg : xy.1.2 = -xy.1.1 :=
    eq_neg_of_add_eq_zero_right hsum_zero; have hx_ne : xy.1.1 ≠ 0 := fun hx0 ↦
    (mem_definingSet_iff.mp xy.2).1 (Prod.ext hx0 (by rw [hy_neg, hx0, neg_zero])); have htr_ne :
    trace1m Fq p xy.1.1 ≠ 0 := fun htr0 ↦ by
    have htr1 : trace1m Fq p ((u * (xy.1.1)⁻¹) * xy.1.1) = 1 :=
      (by rw [inv_mul_cancel_right₀ hx_ne, hu]); rw [h1, htr0, mul_zero] at htr1; exact zero_ne_one
      htr1
  have hdiv : p - 1 ∣ p ^ t - 1 := (by simpa using p.sub_dvd_pow_sub_pow 1 t); have hy_pow : xy.1.2
    ^ (p ^ t - 1) = xy.1.1 ^ (p ^ t - 1) :=
    (by rw [hy_neg, neg_eq_neg_one_mul, mul_pow, show (-1 : Fq) = algebraMap (ZMod p) Fq (-1) by
          simp, ← map_pow]; rcases hdiv with ⟨k, hk⟩; rw [hk, pow_mul, ZMod.pow_card_sub_one_eq_one
          (by simp), one_pow, map_one, one_mul]); have hD := (mem_definingSet_iff.mp xy.2).2; rw
    [hy_pow, map_add, add_eq_zero_iff_eq_neg] at hD; exact ⟨hy_neg, hx_ne, htr_ne, h1, hD⟩
/-- $A_1(C_{D2}^\perp) \in \{0, p - 1\}$. -/
theorem weightDistribution_one_euclideanDual_codeCD2_eq_zero_or_sub_one
    (ht : 0 < t) (hq : Fintype.card Fq = p ^ (2 * t)) (hf_monic : f.Monic) (hf_irr : Irreducible f)
      (hf_deg : f.natDegree = 2 * t) (hα_root : Polynomial.aeval α f = 0) : (codeCD2Dual Fq p t α :
      Set (WordCD Fq p t)).weightDistribution 1 = 0 ∨ (codeCD2Dual Fq p t α : Set (WordCD Fq p
      t)).weightDistribution 1 = p - 1 := by
  classical
  let Cperp := codeCD2Dual Fq p t α; by_cases h0 : (Cperp : Set (WordCD Fq p t)).weightDistribution
    1 = 0
  · exact Or.inl h0
  · right; have hfin : (Cperp : Set (WordCD Fq p t)).Finite := Set.toFinite _; obtain ⟨y₀, hy₀_dual,
      hy₀_wt⟩ := (Set.weightDistribution_ne_zero_iff hfin).mp h0; have hwt1_iff (y : WordCD Fq p t)
      : (y ∈ Cperp ∧ hammingNorm y = 1) ↔ ∃ xy : definingSet Fq p t, y xy ≠ 0 ∧ y = Pi.single xy (y
      xy) ∧ ∀ (ab : Fq × Fq), ab ∈ paramSubspaceCD2 Fq p t α → trace1m Fq p (ab.1 * xy.1.1 + ab.2 *
      xy.1.2) = 0 := by
      constructor
      · rintro ⟨hy_d, hy_w⟩; rw [hammingNorm, Finset.card_eq_one] at hy_w; obtain ⟨xy, hsupp⟩ :=
          hy_w; have hxy_mem : xy ∈ Finset.univ.filter (fun z : definingSet Fq p t ↦ y z ≠ 0) :=
          (by rw [hsupp]; exact Finset.mem_singleton_self xy); have hy_ne : y xy ≠ 0 :=
          (Finset.mem_filter.mp hxy_mem).2; have hy_s : y = Pi.single xy (y xy) := by
          ext z; by_cases hz : z = xy
          · subst hz; simp
          · rw [Pi.single_eq_of_ne hz]; by_contra hne; have : z ∈ ({xy} : Finset (definingSet Fq p
              t)) := (by rw [← hsupp]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩); exact
              hz (Finset.mem_singleton.mp this)
        refine ⟨xy, hy_ne, hy_s, fun ab hab ↦ ?_⟩
        have hdot := Submodule.mem_euclideanDual.mp hy_d (codewordMap Fq p t ab)
          (mem_codeCD2_iff.mpr ⟨ab, hab, rfl⟩); rw [hy_s, dotProduct, Finset.sum_eq_single xy (fun z
          _ hz ↦ by simp [Pi.single_eq_of_ne hz]) (fun hmem ↦ (hmem (Finset.mem_univ _)).elim),
          Pi.single_eq_same] at hdot; exact (mul_eq_zero.mp hdot).resolve_right hy_ne
      · rintro ⟨xy, hy_ne, hy_s, horth⟩; refine ⟨Submodule.mem_euclideanDual.mpr fun c hc ↦ ?_, ?_⟩
        · rcases mem_codeCD2_iff.mp hc with ⟨ab, hab, rfl⟩; rw [hy_s, dotProduct,
            Finset.sum_eq_single xy (fun z _ hz ↦ by simp [Pi.single_eq_of_ne hz]) (fun hmem ↦ (hmem
            (Finset.mem_univ _)).elim), Pi.single_eq_same, codewordMap_apply, horth ab hab,
            zero_mul]
        · rw [hy_s, hammingNorm, Finset.card_eq_one]; refine ⟨xy, ?_⟩; ext z
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]; by_cases
            hz : z = xy
          · subst hz; simp [hy_ne]
          · simp [hz]
    obtain ⟨xy₀, _, _, hxy₀_orth⟩ := (hwt1_iff y₀).mp ⟨hy₀_dual, hy₀_wt⟩; obtain ⟨hy₀_neg, _,
      htr₀_ne, h1_0, hD₀⟩ := forall_mem_paramSubspaceCD2_trace_zero_imp ht hq hf_monic hf_irr hf_deg
      hα_root hxy₀_orth; have huniq_xy (xy : definingSet Fq p t) (horth : ∀ (ab : Fq × Fq), ab ∈
      paramSubspaceCD2 Fq p t α → trace1m Fq p (ab.1 * xy.1.1 + ab.2 * xy.1.2) = 0) : xy = xy₀ := by
      obtain ⟨hy_neg, hx_ne, _, h1, hD⟩ := forall_mem_paramSubspaceCD2_trace_zero_imp ht hq hf_monic
        hf_irr hf_deg hα_root horth; obtain ⟨u, hu⟩ := trace1m_surjective ht hq (1 : ZMod p); let r
        : ZMod p := trace1m Fq p xy.1.1 * (trace1m Fq p xy₀.1.1)⁻¹; have hscale : xy.1.1 =
        algebraMap (ZMod p) Fq r * xy₀.1.1 :=
        (by by_contra hne; have hsub_ne : xy.1.1 - algebraMap (ZMod p) Fq r * xy₀.1.1 ≠ 0 :=
              sub_ne_zero.mpr hne; have htr1 : trace1m Fq p ((u * (xy.1.1 - algebraMap (ZMod p) Fq r
              * xy₀.1.1)⁻¹) * (xy.1.1 - algebraMap (ZMod p) Fq r * xy₀.1.1)) = 1 :=
              (by rw [inv_mul_cancel_right₀ hsub_ne, hu]); rw [mul_sub, map_sub, show (u * (xy.1.1 -
              algebraMap (ZMod p) Fq r * xy₀.1.1)⁻¹) * (algebraMap (ZMod p) Fq r * xy₀.1.1) =
              algebraMap (ZMod p) Fq r * ((u * (xy.1.1 - algebraMap (ZMod p) Fq r * xy₀.1.1)⁻¹) *
              xy₀.1.1) by ring, trace1m_algebraMap_mul, h1, h1_0] at htr1; dsimp [r] at htr1; rw
              [show trace1m Fq p xy.1.1 * (trace1m Fq p xy₀.1.1)⁻¹ * (powerBasisCoordZero ht hq
              hf_monic hf_irr hf_deg hα_root (u * (xy.1.1 - algebraMap (ZMod p) Fq (trace1m Fq p
              xy.1.1 * (trace1m Fq p xy₀.1.1)⁻¹) * xy₀.1.1)⁻¹) * trace1m Fq p xy₀.1.1) =
              powerBasisCoordZero ht hq hf_monic hf_irr hf_deg hα_root (u * (xy.1.1 - algebraMap
              (ZMod p) Fq (trace1m Fq p xy.1.1 * (trace1m Fq p xy₀.1.1)⁻¹) * xy₀.1.1)⁻¹) * (trace1m
              Fq p xy.1.1 * (trace1m Fq p xy₀.1.1 * (trace1m Fq p xy₀.1.1)⁻¹)) by ring,
              mul_inv_cancel₀ htr₀_ne, mul_one, sub_self] at htr1; exact zero_ne_one htr1); have
        hr_ne : r ≠ 0 := fun hr0 ↦ hx_ne (by rw [hscale, hr0, map_zero, zero_mul]); have hdiv : p -
        1 ∣ p ^ t - 1 := (by simpa using p.sub_dvd_pow_sub_pow 1 t); have hpow_eq : xy.1.1 ^ (p ^ t
        - 1) = xy₀.1.1 ^ (p ^ t - 1) :=
        (by rw [hscale, mul_pow, ← map_pow]; rcases hdiv with ⟨k, hk⟩; rw [hk, pow_mul,
              ZMod.pow_card_sub_one_eq_one hr_ne, one_pow, map_one, one_mul]); have hdiff_zero :
        xy.1.1 - xy₀.1.1 = 0 :=
        (by by_contra hne; have htr1 : trace1m Fq p ((u * (xy.1.1 - xy₀.1.1)⁻¹) * (xy.1.1 -
              xy₀.1.1)) = 1 := (by rw [inv_mul_cancel_right₀ hne, hu]); rw [mul_sub, map_sub, h1,
              h1_0, hD, hD₀, hpow_eq, sub_self] at htr1; exact zero_ne_one htr1); have hx_eq :
        xy.1.1 = xy₀.1.1 := sub_eq_zero.mp hdiff_zero; exact Subtype.ext (Prod.ext hx_eq
        (by rw [hy_neg, hy₀_neg, hx_eq]))
    rw [Set.weightDistribution_eq_card_filter hfin]; have hbij : (hfin.toFinset.filter fun y ↦
      hammingNorm y = 1).card = (Finset.univ.erase (0 : ZMod p)).card := by
      refine Finset.card_bij (fun y _ ↦ y xy₀) (fun y hy ↦ ?_) (fun y₁ hy₁ y₂ hy₂ heq ↦ ?_) (fun u
        hu ↦ ?_)
      · rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hy; obtain ⟨xy, hy_ne, _, horth⟩ :=
          (hwt1_iff y).mp hy; rw [← huniq_xy xy horth]; exact Finset.mem_erase.mpr ⟨hy_ne,
          Finset.mem_univ _⟩
      · rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hy₁ hy₂; obtain ⟨xy₁, _, hs₁, horth₁⟩ :=
          (hwt1_iff y₁).mp hy₁; obtain ⟨xy₂, _, hs₂, horth₂⟩ := (hwt1_iff y₂).mp hy₂; rw [huniq_xy
          xy₁ horth₁] at hs₁; rw [huniq_xy xy₂ horth₂] at hs₂; rw [hs₁, hs₂, heq]
      · have hu_ne : u ≠ 0 := (Finset.mem_erase.mp hu).1; let yu : WordCD Fq p t := Pi.single xy₀ u;
          refine ⟨yu, ?_, by simp [yu]⟩
        rw [Finset.mem_filter, Set.Finite.mem_toFinset]; exact (hwt1_iff yu).mpr ⟨xy₀, by simpa [yu]
          using hu_ne, by simp [yu], hxy₀_orth⟩
    rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
/-- In all cases (whether $A_1(C_{D2}^\perp) = 0$ or $A_1(C_{D2}^\perp) = p - 1$), all three nonzero
weights $w_1, w_3, w_4$ occur with strictly positive frequency in $C_{D2}$. -/
theorem weightDistribution_codeCD2_pos (ht : 2 < t) (hq : Fintype.card Fq = p ^ (2 * t)) (hf_monic :
    f.Monic) (hf_irr : Irreducible f) (hf_deg : f.natDegree = 2 * t) (hα_root : Polynomial.aeval α f
    = 0) : 0 < (codeCD2 Fq p t α : Set (WordCD Fq p t)).weightDistribution (weightW1 p t) ∧ 0 <
    (codeCD2 Fq p t α : Set (WordCD Fq p t)).weightDistribution (weightW3 Fq p t) ∧ 0 < (codeCD2 Fq
    p t α : Set (WordCD Fq p t)).weightDistribution (weightW4 Fq p t) := by
  obtain ⟨_, h1, h3, h4⟩ := weightDistribution_codeCD2_general ht hq hf_monic hf_irr hf_deg hα_root;
    have h1_pos : 0 < (codeCD2 Fq p t α : Set (WordCD Fq p t)).weightDistribution (weightW1 p t) :=
    (by rw [h1]; exact freqCD2W1_pos ht); have h3_pos : 0 < (codeCD2 Fq p t α : Set (WordCD Fq p
    t)).weightDistribution (weightW3 Fq p t) :=
    (by rw [h3]; exact Nat.add_pos_left (freqCD2W3_pos ht hq) _); have h4_pos : 0 < (codeCD2 Fq p t
    α : Set (WordCD Fq p t)).weightDistribution (weightW4 Fq p t) := by
    rcases weightDistribution_one_euclideanDual_codeCD2_eq_zero_or_sub_one (by omega) hq hf_monic
      hf_irr hf_deg hα_root with hd0 | hdp
    · rw [hd0, Nat.cast_zero, zero_mul, sub_zero] at h4; have h4' : (codeCD2 Fq p t α : Set (WordCD
        Fq p t)).weightDistribution (weightW4 Fq p t) = freqCD2W4 Fq p t := (by exact_mod_cast h4);
        rw [h4']; exact freqCD2W4_pos ht hq
    · rw [hdp, Nat.cast_sub (Fact.out : p.Prime).one_le, Nat.cast_one] at h4; obtain ⟨hf4, hsub_pos⟩
        := coe_freqCD2W4_and_sub_pos (Fq := Fq) ht hq; rw [hf4] at h4; have h4_int : (0 : ℤ) <
        ((codeCD2 Fq p t α : Set (WordCD Fq p t)).weightDistribution (weightW4 Fq p t) : ℤ) :=
        (by rw [h4]; exact hsub_pos); exact_mod_cast h4_int
  exact ⟨h1_pos, h3_pos, h4_pos⟩
/-- **Unconditional minimum distance of $C_{D2}$**: for every monic irreducible polynomial of degree
$2t$ ($t > 2$), $d(C_{D2}) = w_3 = \mathrm{weightW3}\ Fq\ p\ t$. -/
theorem hammingMinDist_codeCD2 (ht : 2 < t) (hq : Fintype.card Fq = p ^ (2 * t)) (hf_monic :
    f.Monic) (hf_irr : Irreducible f) (hf_deg : f.natDegree = 2 * t) (hα_root : Polynomial.aeval α f
    = 0) : (codeCD2 Fq p t α : Set (WordCD Fq p t)).hammingMinDist = weightW3 Fq p t := by
  have hfin : (codeCD2 Fq p t α : Set (WordCD Fq p t)).Finite := Set.toFinite _; rw [show (codeCD2
    Fq p t α : Set (WordCD Fq p t)) = ((codeCD2 Fq p t α).toAddSubgroup : Set (WordCD Fq p t)) from
    rfl, Set.hammingMinDist_eq_sInf_weightDistribution hfin]; obtain ⟨h1_pos, h3_pos, h4_pos⟩ :=
    weightDistribution_codeCD2_pos ht hq hf_monic hf_irr hf_deg hα_root; have h03 : 0 < weightW3 Fq
    p t := weightW3_pos ht hq; have h31 : weightW3 Fq p t < weightW1 p t := weightW3_lt_weightW1 ht
    hq; have h14 : weightW1 p t < weightW4 Fq p t := weightW1_lt_weightW4 ht hq; have hset : {w : ℕ
    | 0 < w ∧ (codeCD2 Fq p t α : Set (WordCD Fq p t)).weightDistribution w ≠ 0} = {weightW3 Fq p t,
    weightW1 p t, weightW4 Fq p t} := by
    ext w; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]; constructor
    · rintro ⟨hw_pos, hw_ne⟩; by_contra hnot; push Not at hnot; exact hw_ne
        (weightDistribution_codeCD2_eq_zero_of_not_mem ht hq hf_monic hf_irr hf_deg hα_root
        hw_pos.ne' hnot.2.1 hnot.1 hnot.2.2)
    · rintro (rfl | rfl | rfl)
      · exact ⟨h03, h3_pos.ne'⟩
      · exact ⟨h03.trans h31, h1_pos.ne'⟩
      · exact ⟨(h03.trans h31).trans h14, h4_pos.ne'⟩
  change sInf {w : ℕ | 0 < w ∧ (codeCD2 Fq p t α : Set (WordCD Fq p t)).weightDistribution w ≠ 0} =
    weightW3 Fq p t; rw [hset]; refine le_antisymm (Nat.sInf_le (by simp)) (le_csInf ⟨weightW3 Fq p
    t, by simp⟩ ?_)
  rintro w (rfl | rfl | rfl) <;> omega
/-- **Unconditional maximum nonzero weight of $C_{D2}$**: for every monic irreducible polynomial of
degree $2t$ ($t > 2$), $w_{\max}(C_{D2}) = w_4 = \mathrm{weightW4}\ Fq\ p\ t$. -/
theorem maxNonzeroWeight_codeCD2 (ht : 2 < t) (hq : Fintype.card Fq = p ^ (2 * t)) (hf_monic :
    f.Monic) (hf_irr : Irreducible f) (hf_deg : f.natDegree = 2 * t) (hα_root : Polynomial.aeval α f
    = 0) : maxNonzeroWeight (codeCD2 Fq p t α) = weightW4 Fq p t := by
  have hfin : (codeCD2 Fq p t α : Set (WordCD Fq p t)).Finite := Set.toFinite _; obtain ⟨_, _,
    h4_pos⟩ := weightDistribution_codeCD2_pos ht hq hf_monic hf_irr hf_deg hα_root; obtain ⟨c4, hc4,
    hwt4⟩ := (Set.weightDistribution_ne_zero_iff hfin).mp h4_pos.ne'; have h31 : weightW3 Fq p t <
    weightW1 p t := weightW3_lt_weightW1 ht hq; have h14 : weightW1 p t < weightW4 Fq p t :=
    weightW1_lt_weightW4 ht hq; refine le_antisymm (maxNonzeroWeight_le_iff.mpr fun c hc hc0
    ↦ ?_) ?_
  · rcases hammingNorm_mem_codeCD2_cases ht hq hf_monic hf_irr hf_deg hα_root hc with h | h | h | h
    <;>
      omega
  · rw [← hwt4]; exact hammingNorm_le_maxNonzeroWeight hc4
/-- For $t > 2$, `codeCD2 Fq p t α ≠ ⊥`. -/
theorem codeCD2_ne_bot (ht : 2 < t) (hq : Fintype.card Fq = p ^ (2 * t)) (hf_monic : f.Monic)
    (hf_irr : Irreducible f) (hf_deg : f.natDegree = 2 * t) (hα_root : Polynomial.aeval α f = 0) :
    codeCD2 Fq p t α ≠ ⊥ := by intro hbot; have hfin := finrank_codeCD2 ht hq hf_monic hf_irr hf_deg
                                 hα_root; rw [hbot, finrank_bot] at hfin; omega
/-- **Section 5 (line 468, Ashikhmin--Barg inequality for $C_{D2}$)**: $(p - 1) w_4 < p w_3$. -/
theorem mul_weightW4_lt_mul_weightW3 (ht : 2 < t) (hq : Fintype.card Fq = p ^ (2 * t)) : (p - 1) *
    weightW4 Fq p t < p * weightW3 Fq p t := by
  have hp2 : (2 : ℤ) ≤ (p : ℤ) := (by exact_mod_cast (Fact.out : p.Prime).two_le); have hS :=
    (deltaCharSumInt_bounds (Fq := Fq) ht hq).1; have hdiff : (p : ℤ) * (weightW3 Fq p t : ℤ) - ((p
    : ℤ) - 1) * (weightW4 Fq p t : ℤ) = (p : ℤ) ^ (2 * t - 2) * (((p : ℤ) - 1) * ((p : ℤ) ^ (2 * t)
    - (p : ℤ) ^ (t + 1) - (p : ℤ) ^ t - 1) + deltaCharSumInt Fq p t) :=
    (by rw [coe_weightW3 ht hq, coe_weightW4 ht hq]; have hpow1 : (p : ℤ) ^ (2 * (2 * t) - 2) = (p :
          ℤ) ^ (2 * t - 2) * (p : ℤ) ^ (2 * t) :=
          (by rw [← pow_add, show 2 * t - 2 + 2 * t = 2 * (2 * t) - 2 by omega]); have hpow2 : (p :
          ℤ) ^ (t + 1) = (p : ℤ) ^ t * (p : ℤ) := pow_succ (p : ℤ) t; rw [hpow1, hpow2]; ring); have
    h1 : 0 < (p : ℤ) ^ (2 * t - 2) := pow_pos (by omega) (2 * t - 2); have hpt : (p : ℤ) + 3 ≤ (p :
    ℤ) ^ t := by
    have hp3 : (p : ℤ) + 3 ≤ (p : ℤ) ^ 3 :=
      (by have : 0 ≤ ((p : ℤ) - 2) * ((p : ℤ) ^ 2 + 2 * (p : ℤ) + 3) := mul_nonneg (by omega)
            (by nlinarith); linarith); exact hp3.trans (pow_le_pow_right₀ (by omega) (by omega))
  have hpt_pos : 0 < (p : ℤ) ^ t := pow_pos (by omega) t; have h2t : 3 * (p : ℤ) ^ t ≤ (p : ℤ) ^ (2
    * t) - (p : ℤ) ^ (t + 1) :=
    (by have : (p : ℤ) ^ (2 * t) - (p : ℤ) ^ (t + 1) = (p : ℤ) ^ t * ((p : ℤ) ^ t - (p : ℤ)) :=
          (by rw [mul_comm 2 t, pow_mul, sq, pow_succ]; ring); rw [this]; nlinarith); have hle : (p
    : ℤ) ^ (2 * t) - (p : ℤ) ^ (t + 1) - (p : ℤ) ^ t - 1 ≤ ((p : ℤ) - 1) * ((p : ℤ) ^ (2 * t) - (p :
    ℤ) ^ (t + 1) - (p : ℤ) ^ t - 1) := le_mul_of_one_le_left (by linarith) (by omega); have hpos :
    (0 : ℤ) < (p : ℤ) * (weightW3 Fq p t : ℤ) - ((p : ℤ) - 1) * (weightW4 Fq p t : ℤ) :=
    (by rw [hdiff]; exact mul_pos h1 (by linarith)); have hcast : (((p - 1) * weightW4 Fq p t : ℕ) :
    ℤ) < ((p * weightW3 Fq p t : ℕ) : ℤ) :=
    (by push_cast [Nat.cast_sub (Fact.out : p.Prime).one_le]; linarith); exact_mod_cast hcast
/-- **Section 5 (line 468, Ashikhmin--Barg ratio for $C_{D2}$)**: $(p - 1)/p < d/w_{\max}$. -/
theorem ashikhminBarg_ratio_codeCD2 (ht : 2 < t) (hq : Fintype.card Fq = p ^ (2 * t)) (hf_monic :
    f.Monic) (hf_irr : Irreducible f) (hf_deg : f.natDegree = 2 * t) (hα_root : Polynomial.aeval α f
    = 0) : ((p : ℝ) - 1) / (p : ℝ) < ((codeCD2 Fq p t α : Set (WordCD Fq p t)).hammingMinDist : ℝ) /
    (maxNonzeroWeight (codeCD2 Fq p t α) : ℝ) := by
  rw [hammingMinDist_codeCD2 ht hq hf_monic hf_irr hf_deg hα_root, maxNonzeroWeight_codeCD2 ht hq
    hf_monic hf_irr hf_deg hα_root]; have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out :
    p.Prime).pos; have hw4_pos : (0 : ℝ) < (weightW4 Fq p t : ℝ) := Nat.cast_pos.mpr (weightW4_pos
    ht hq); rw [div_lt_div_iff₀ hp_pos hw4_pos]; have hlt := mul_weightW4_lt_mul_weightW3 (Fq := Fq)
    ht hq; have hcast : (((p - 1) * weightW4 Fq p t : ℕ) : ℝ) < ((p * weightW3 Fq p t : ℕ) : ℝ) :=
    (by exact_mod_cast hlt); push_cast [Nat.cast_sub (Fact.out : p.Prime).one_le] at hcast; linarith
/-- **Section 5 (line 468, codeword minimality of $C_{D2}$)**: every nonzero $c \in C_{D2}$ is
minimal (`IsMinimalCodeword`). -/
theorem isMinimalCodeword_codeCD2 (ht : 2 < t) (hq : Fintype.card Fq = p ^ (2 * t)) (hf_monic :
    f.Monic) (hf_irr : Irreducible f) (hf_deg : f.natDegree = 2 * t) (hα_root : Polynomial.aeval α f
    = 0) {c : WordCD Fq p t} (hc : c ∈ codeCD2 Fq p t α) (hc0 : c ≠ 0) : IsMinimalCodeword
    (codeCD2 Fq p t α) c := by
  apply isMinimalCodeword_of_card_mul_minDist_gt _ hc hc0; rw [ZMod.card,
    hammingMinDist_codeCD2 ht hq hf_monic hf_irr hf_deg hα_root, maxNonzeroWeight_codeCD2 ht hq
    hf_monic hf_irr hf_deg hα_root]; exact mul_weightW4_lt_mul_weightW3 ht hq
/-- **Section 5 (line 468, $1$-minimality of $C_{D2}$)**: for every monic irreducible polynomial of
degree $2t$ ($t > 2$), `codeCD2 Fq p t α` is a minimal linear code
(`TauCeti.LinearCode.IsMinimalCode (codeCD2 Fq p t α) 1`). -/
theorem isMinimalCode_one_codeCD2 (ht : 2 < t) (hq : Fintype.card Fq = p ^ (2 * t)) (hf_monic :
    f.Monic) (hf_irr : Irreducible f) (hf_deg : f.natDegree = 2 * t) (hα_root : Polynomial.aeval α f
    = 0) : (codeCD2 Fq p t α).IsMinimalCode 1 := by
  apply LinearCode.isMinimalCode_one_of_card_mul_minDist_gt; rw [ZMod.card,
    hammingMinDist_codeCD2 ht hq hf_monic hf_irr hf_deg hα_root, maxNonzeroWeight_codeCD2 ht hq
    hf_monic hf_irr hf_deg hα_root]; exact mul_weightW4_lt_mul_weightW3 ht hq

/-- **Corollary 3.2 (unconditional three-weight property)**: for every monic irreducible polynomial
$f \in \mathbb{F}_p[X]$ of degree $2t$ ($t > 2$) and every root $\alpha \in \mathbb{F}_q$ of $f$,
$C_{D2}$ has exactly three nonzero weights $\{w_3, w_1, w_4\}$ (even when $A_1(C_{D2}^\perp) \neq
0$). -/
theorem card_nonzeroWeights_codeCD2_eq_three (ht : 2 < t) (hq : Fintype.card Fq = p ^ (2 * t))
    (hf_monic : f.Monic) (hf_irr : Irreducible f) (hf_deg : f.natDegree = 2 * t)
    (hα_root : Polynomial.aeval α f = 0) :
    ((Finset.range ((definingSet Fq p t).card + 1)).filter fun w ↦
      0 < w ∧ (codeCD2 Fq p t α : Set (WordCD Fq p t)).weightDistribution w ≠ 0).card = 3 := by
  obtain ⟨h1_pos, h3_pos, h4_pos⟩ :=
    weightDistribution_codeCD2_pos ht hq hf_monic hf_irr hf_deg hα_root
  have h03 : 0 < weightW3 Fq p t := weightW3_pos ht hq
  have h31 : weightW3 Fq p t < weightW1 p t := weightW3_lt_weightW1 ht hq
  have h14 : weightW1 p t < weightW4 Fq p t := weightW1_lt_weightW4 ht hq
  let W : Finset ℕ := {weightW3 Fq p t, weightW1 p t, weightW4 Fq p t}
  have hfeq : ((Finset.range ((definingSet Fq p t).card + 1)).filter fun w ↦
      0 < w ∧ (codeCD2 Fq p t α : Set (WordCD Fq p t)).weightDistribution w ≠ 0) = W := by
    ext w
    simp only [W, Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hw_pos, hw_ne⟩
      by_contra hnot
      push Not at hnot
      exact hw_ne (weightDistribution_codeCD2_eq_zero_of_not_mem ht hq hf_monic hf_irr hf_deg
        hα_root hw_pos.ne' hnot.2.1 hnot.1 hnot.2.2)
    · intro hw
      have hne : (codeCD2 Fq p t α : Set (WordCD Fq p t)).weightDistribution w ≠ 0 := by
        rcases hw with rfl | rfl | rfl
        · exact h3_pos.ne'
        · exact h1_pos.ne'
        · exact h4_pos.ne'
      have hpos : 0 < w := by
        rcases hw with rfl | rfl | rfl
        · exact h03
        · exact h03.trans h31
        · exact (h03.trans h31).trans h14
      have hle : w < (definingSet Fq p t).card + 1 := by
        by_contra hgt
        have hgt' : Fintype.card (definingSet Fq p t) < w := by rw [Fintype.card_coe]; omega
        exact hne (Set.weightDistribution_eq_zero_of_card_lt hgt')
      exact ⟨hle, hpos, hne⟩
  rw [hfeq]
  simp [W, h31.ne, (h31.trans h14).ne, h14.ne]

end Corollary32
end Papers.arxiv_2407_10051
