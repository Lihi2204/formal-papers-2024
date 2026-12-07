module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuandong Tian, "Composing Global Solutions
   to Reasoning Tasks via Algebraic Objects in Neural Nets", arXiv:2410.01779 (v4),
   https://arxiv.org/abs/2410.01779v4. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2410_01779.PolyConstruction

/-!
# Single-Frequency Generators, Table 1 Evaluations, and Partial Solutions

This module formalizes single-frequency order-$1$ generators, all nine Table 1 rows and maximal
polynomials, the Section 5 remark pairings (including the corrected degree-11 evaluation of
$\mathbf{u}_{3\mathrm{c}} * \mathbf{u}_{4\mathrm{a}}$), and the generalized order-$3$ family
$\mathbf{z}_{\mathrm{syn},\alpha\beta}^{(k)}$ (`eq:synab`, `proofs2.tex:310`) from Section 5
and Appendices D.2–D.3 of `arXiv:2410.01779v4` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_01779.singleFreqGen`, `Papers.arxiv_2410_01779.genOne`–`genUNu`,
  `Papers.arxiv_2410_01779.Table1Eval`, `Papers.arxiv_2410_01779.table1NonDiagSPs`,
  `Papers.arxiv_2410_01779.genUNu_table1_order10_witness`,
  `Papers.arxiv_2410_01779.genU3c_mul_genU4a_degree_eleven`,
  `Papers.arxiv_2410_01779.solZUOne`–`solZNu`, `Papers.arxiv_2410_01779.solZSynAB`: Table 1
  generators, evaluations (`solZUOne_table1_eval`–`solZU4a_table1_eval`), order-10 and degree-11
  witnesses, five remark pairings, and `eq:synab` characterization.

## Source correspondence

* Section 5, Table 1 (`tab:poly-construction`) and Remarks (`neurips2025.tex:415-459`):
  `singleFreqRaw`, `singleFreqGen`, `genOne`–`genUNu`, `genOne_table1_eval`–`genUNu_table1_eval`,
  `table1NonDiagSPs`, `genUNu_table1_order10_witness`, `genU3c_mul_genU4a_table1_eval`,
  `genU3c_mul_genU4a_degree_eleven`, `solZUOne`–`solZNu`, `solZUOne_table1_eval`,
  `solZSyn_table1_eval`, `solZU3c_table1_eval`, `solZU3a_table1_eval`, `solZU4c_table1_eval`,
  `solZU4a_table1_eval`, `solZSyn_mul_solZU3c_hasZeroSet`, `solZSyn_mul_solZU3a_hasZeroSet`,
  `solZSyn_mul_solZU4a_hasZeroSet`, `solZNu_pm_I_mul_solZU3a_hasZeroSet`,
  `solZNu_pm_I_mul_solZU4a_hasZeroSet`.
* Appendix D.2 (`eq:synab`, `proofs2.tex:310`) and Appendix D.3 Remark (`proofs2.tex:468`):
  `solZSynAB`, `solZSynAB_one_one`, `solZSynAB_mul_solZNu_I_hasZeroSet`,
  `solZSynAB_hasZeroSet_setRc_iff`.

## Formalization Notes

* Section 5, Table 1 (`tab:poly-construction`, row $\mathbf{u}_\nu$ in `arXiv:2410.01779v4`,
  `neurips2025.tex:440`): for $[a, b, c] = [\nu, -\nu, -\bar{\nu}^2]$ with $|\nu| = 1$, the exact
  evaluations are $\bar{a}bc = a\bar{b}c = \bar{\nu}^2$ (rather than $\nu^2$) and
  $\bar{a}\bar{a}c = \bar{b}\bar{b}c = -\bar{\nu}^4$ (rather than $-\nu^4$). Table 1 omitted the
  conjugation bars in columns 1, 2, 8, and 9; see `genUNu_table1_eval` and
  `genUNu_table1_unconjugated_counterexample`.
* Section 5, Remark (`neurips2025.tex:448` in `arXiv:2410.01779v4`): claims
  $\mathbf{u}_{3\mathrm{c}} * \mathbf{u}_{4\mathrm{a}}$ yields a $10$-th degree polynomial. On
  `table1NonDiagSPs k` ($k \neq -k$), `evalOmega` consists of all $11$ non-trivial $12$-th roots of
  unity (`card = 11`, expanded degree $11$, order $12$), and on the $9$ Table 1 columns yields $8$
  distinct values (`genU3c_mul_genU4a_degree_eleven`).
-/

public section

namespace Papers.arxiv_2410_01779

open scoped BigOperators

/-! ### Single-Frequency Support Factor -/

/-- Single-frequency factor equal to $v$ at $+k$, $\bar{v}$ at $-k$ (when $k' \neq k$), and $0$
at all other frequencies. -/
def sfFactor {K : Type*} [Neg K] [DecidableEq K] (k k' : K) (v : ℂ) : ℂ :=
  if k' = k then v else if k' = -k then star v else 0
theorem sfFactor_def {K : Type*} [Neg K] [DecidableEq K] (k k' : K) (v : ℂ) :
    sfFactor k k' v = if k' = k then v else if k' = -k then star v else 0 := by rfl
@[simp] theorem sfFactor_self {K : Type*} [Neg K] [DecidableEq K] (k : K) (v : ℂ) :
    sfFactor k k v = v := by simp [sfFactor_def]
theorem sfFactor_neg {K : Type*} [Neg K] [DecidableEq K] {k : K} (hk : k ≠ -k) (v : ℂ) :
    sfFactor k (-k) v = star v := by simp [sfFactor_def, Ne.symm hk]
theorem sfFactor_of_ne {K : Type*} [Neg K] [DecidableEq K] {k k' : K}
    (h1 : k' ≠ k) (h2 : k' ≠ -k) (v : ℂ) : sfFactor k k' v = 0 := by simp [sfFactor_def, h1, h2]
theorem sfFactor_neg_freq {K : Type*} [AddCommGroup K] [DecidableEq K]
    {k : K} (hk : k ≠ -k) (k' : K) (v : ℂ) : sfFactor k (-k') v = star (sfFactor k k' v) := by
  have hnk : -k ≠ k := Ne.symm hk
  rw [sfFactor_def, sfFactor_def]
  by_cases h1 : k' = k
  · rw [h1]; simp [hnk]
  · by_cases h2 : k' = -k
    · rw [h2, neg_neg]; simp [hnk]
    · have hnk1 : -k' ≠ k := fun h => h2 (by rw [← h, neg_neg])
      have hnk2 : -k' ≠ -k := fun h => h1 (neg_inj.mp h)
      simp [h1, h2, hnk1, hnk2]
/-- Three-way frequency case split into $k' = k$, $k' = -k$, and $k' \notin \{k, -k\}$. -/
@[elab_as_elim] private theorem freq_cases {K : Type*} [AddCommGroup K] (k : K)
    {motive : K → Prop} (pos : motive k) (neg : motive (-k))
    (other : ∀ x, x ≠ k → x ≠ -k → motive x) (k' : K) : motive k' := by
  classical
  by_cases h1 : k' = k
  · exact h1 ▸ pos
  · by_cases h2 : k' = -k
    · exact h2 ▸ neg
    · exact other k' h1 h2
/-- Raw order-$1$ single-frequency Hermitian weight tensor supported at $\pm k$, taking values
$(a, b, c)$ at $+k$, $(\bar{a}, \bar{b}, \bar{c})$ at $-k$ ($k \neq -k$), and $0$ elsewhere. -/
def singleFreqRaw {K : Type*} [AddCommGroup K] [DecidableEq K]
    (k : K) (a b c : ℂ) : RawWeight K 1 := fun p k' _ => sfFactor k k' (paramTriple a b c p)
theorem singleFreqRaw_def {K : Type*} [AddCommGroup K] [DecidableEq K]
    (k : K) (a b c : ℂ) (p : ParamIndex) (k' : K) (j : Fin 1) :
    singleFreqRaw k a b c p k' j = sfFactor k k' (paramTriple a b c p) := by rfl
theorem singleFreqRaw_isHermitian {K : Type*} [AddCommGroup K] [DecidableEq K]
    {k : K} (hk : k ≠ -k) (a b c : ℂ) : (singleFreqRaw k a b c).IsHermitian :=
  fun p k' _ => sfFactor_neg_freq hk k' (paramTriple a b c p)
theorem singleFreqRaw_isZeroDC {K : Type*} [AddCommGroup K] [DecidableEq K]
    {k : K} (hk0 : k ≠ 0) (a b c : ℂ) : (singleFreqRaw k a b c).IsZeroDC :=
  fun _ _ => sfFactor_of_ne (Ne.symm hk0) (fun h => hk0 (neg_eq_zero.mp h.symm)) _
/-- Single-frequency order-$1$ weight $\mathbf{u}^{(k)} \in \mathcal{Z}$ supported at $\pm k$. -/
def singleFreqGen {K : Type*} [AddCommGroup K] [DecidableEq K]
    (k : K) (a b c : ℂ) : WeightSpace K := WeightSpace.ofRaw (singleFreqRaw k a b c)
theorem singleFreqGen_def {K : Type*} [AddCommGroup K] [DecidableEq K] (k : K) (a b c : ℂ) :
    singleFreqGen k a b c = WeightSpace.ofRaw (singleFreqRaw k a b c) := by rfl
@[simp] theorem singleFreqGen_ord {K : Type*} [AddCommGroup K] [DecidableEq K]
    (k : K) (a b c : ℂ) : (singleFreqGen k a b c).ord = 1 := by rfl
theorem singleFreqGen_isHermitian {K : Type*} [AddCommGroup K] [DecidableEq K]
    {k : K} (hk : k ≠ -k) (a b c : ℂ) : (singleFreqGen k a b c).IsHermitian :=
  singleFreqRaw_isHermitian hk a b c
theorem singleFreqGen_isZeroDC {K : Type*} [AddCommGroup K] [DecidableEq K]
    {k : K} (hk0 : k ≠ 0) (a b c : ℂ) : (singleFreqGen k a b c).IsZeroDC :=
  singleFreqRaw_isZeroDC hk0 a b c
theorem spCross_singleFreqGen {K : Type*} [AddCommGroup K] [DecidableEq K]
    (k₁ k₂ k₃ k : K) (a b c : ℂ) : spCross k₁ k₂ k₃ (singleFreqGen k a b c) =
      sfFactor k k₁ a * sfFactor k k₂ b * sfFactor k k₃ c := by
  simp [singleFreqGen_def, singleFreqRaw_def]
theorem spSelf_singleFreqGen {K : Type*} [AddCommGroup K] [DecidableEq K]
    (p : ParamIndex) (k₁ k₂ k₃ k : K) (a b c : ℂ) : spSelf p k₁ k₂ k₃ (singleFreqGen k a b c) =
      sfFactor k k₁ (paramTriple a b c p) * sfFactor k k₂ (paramTriple a b c p) *
        sfFactor k k₃ c := by simp [singleFreqGen_def, singleFreqRaw_def]
/-- Product of two order-$1$ single-frequency generators at the same frequency $k \neq -k$. -/
theorem singleFreqGen_mul {K : Type*} [AddCommGroup K] [DecidableEq K]
    {k : K} (hk : k ≠ -k) (a₁ b₁ c₁ a₂ b₂ c₂ : ℂ) :
    singleFreqGen k a₁ b₁ c₁ * singleFreqGen k a₂ b₂ c₂ =
      singleFreqGen k (a₁ * a₂) (b₁ * b₂) (c₁ * c₂) := by
  rw [singleFreqGen_def, singleFreqGen_def, singleFreqGen_def, ← WeightSpace.ofRaw_mul]
  refine WeightSpace.ofRaw_eq_of_equiv _ _ (Equiv.refl _) fun p k' _ => ?_
  change sfFactor k k' (paramTriple (a₁ * a₂) (b₁ * b₂) (c₁ * c₂) p) =
    sfFactor k k' (paramTriple a₁ b₁ c₁ p) * sfFactor k k' (paramTriple a₂ b₂ c₂ p)
  refine freq_cases k ?_ ?_ (fun x hx1 hx2 => by simp [sfFactor_of_ne hx1 hx2]) k'
  · cases p <;> simp
  · cases p <;> simp [sfFactor_neg hk]

/-! ### All Nine Table 1 Generators -/

/-- Single-frequency unit generator $\mathbf{1}_k$ with $[a, b, c] = [1, 1, 1]$. -/
def genOne {K : Type*} [AddCommGroup K] [DecidableEq K] (k : K) : WeightSpace K :=
  singleFreqGen k 1 1 1
/-- Single-frequency pseudo-unit generator $\tilde{\mathbf{1}}_k$ with $[-1, -1, 1]$. -/
def genPseudoOne {K : Type*} [AddCommGroup K] [DecidableEq K] (k : K) : WeightSpace K :=
  singleFreqGen k (-1) (-1) 1
/-- Single-frequency generator $\mathbf{u}_{\mathbf{1}}^{(k)}$ with $[1, -1, -1]$. -/
def genUOne {K : Type*} [AddCommGroup K] [DecidableEq K] (k : K) : WeightSpace K :=
  singleFreqGen k 1 (-1) (-1)
/-- Symmetric single-frequency generator $\mathbf{u}_{\mathrm{syn}}^{(k)}$ with
$[\omega_3, \omega_3, \omega_3]$. -/
noncomputable def genUSyn {K : Type*} [AddCommGroup K] [DecidableEq K] (k : K) : WeightSpace K :=
  singleFreqGen k omega3 omega3 omega3
/-- Single-frequency generator $\mathbf{u}_{3\mathrm{c}}^{(k)}$ with
$[\omega_3, \bar{\omega}_3, 1]$. -/
noncomputable def genU3c {K : Type*} [AddCommGroup K] [DecidableEq K] (k : K) : WeightSpace K :=
  singleFreqGen k omega3 (star omega3) 1
/-- Single-frequency generator $\mathbf{u}_{3\mathrm{a}}^{(k)}$ with
$[1, \omega_3, \bar{\omega}_3]$. -/
noncomputable def genU3a {K : Type*} [AddCommGroup K] [DecidableEq K] (k : K) : WeightSpace K :=
  singleFreqGen k 1 omega3 (star omega3)
/-- Single-frequency generator $\mathbf{u}_{4\mathrm{c}}^{(k)}$ with $[i, -i, 1]$. -/
def genU4c {K : Type*} [AddCommGroup K] [DecidableEq K] (k : K) : WeightSpace K :=
  singleFreqGen k Complex.I (-Complex.I) 1
/-- Single-frequency generator $\mathbf{u}_{4\mathrm{a}}^{(k)}$ with $[1, i, -i]$. -/
def genU4a {K : Type*} [AddCommGroup K] [DecidableEq K] (k : K) : WeightSpace K :=
  singleFreqGen k 1 Complex.I (-Complex.I)
/-- Parameterized single-frequency generator $\mathbf{u}_\nu^{(k)}$ with
$[\nu, -\nu, -\bar{\nu}^2]$. -/
def genUNu {K : Type*} [AddCommGroup K] [DecidableEq K] (k : K) (ν : ℂ) : WeightSpace K :=
  singleFreqGen k ν (-ν) (-(star ν ^ 2))

theorem genOne_def {K : Type*} [AddCommGroup K] [DecidableEq K] (k : K) :
    genOne k = singleFreqGen k 1 1 1 := by rfl
theorem genPseudoOne_def {K : Type*} [AddCommGroup K] [DecidableEq K] (k : K) :
    genPseudoOne k = singleFreqGen k (-1) (-1) 1 := by rfl
theorem genUOne_def {K : Type*} [AddCommGroup K] [DecidableEq K] (k : K) :
    genUOne k = singleFreqGen k 1 (-1) (-1) := by rfl
theorem genUSyn_def {K : Type*} [AddCommGroup K] [DecidableEq K] (k : K) :
    genUSyn k = singleFreqGen k omega3 omega3 omega3 := by rfl
theorem genU3c_def {K : Type*} [AddCommGroup K] [DecidableEq K] (k : K) :
    genU3c k = singleFreqGen k omega3 (star omega3) 1 := by rfl
theorem genU3a_def {K : Type*} [AddCommGroup K] [DecidableEq K] (k : K) :
    genU3a k = singleFreqGen k 1 omega3 (star omega3) := by rfl
theorem genU4c_def {K : Type*} [AddCommGroup K] [DecidableEq K] (k : K) :
    genU4c k = singleFreqGen k Complex.I (-Complex.I) 1 := by rfl
theorem genU4a_def {K : Type*} [AddCommGroup K] [DecidableEq K] (k : K) :
    genU4a k = singleFreqGen k 1 Complex.I (-Complex.I) := by rfl
theorem genUNu_def {K : Type*} [AddCommGroup K] [DecidableEq K] (k : K) (ν : ℂ) :
    genUNu k ν = singleFreqGen k ν (-ν) (-(star ν ^ 2)) := by rfl

@[simp] theorem genOne_ord {K : Type*} [AddCommGroup K] [DecidableEq K] (k : K) :
    (genOne k).ord = 1 := by rfl
@[simp] theorem genPseudoOne_ord {K : Type*} [AddCommGroup K] [DecidableEq K] (k : K) :
    (genPseudoOne k).ord = 1 := by rfl
@[simp] theorem genUOne_ord {K : Type*} [AddCommGroup K] [DecidableEq K] (k : K) :
    (genUOne k).ord = 1 := by rfl
@[simp] theorem genUSyn_ord {K : Type*} [AddCommGroup K] [DecidableEq K] (k : K) :
    (genUSyn k).ord = 1 := by rfl
@[simp] theorem genU3c_ord {K : Type*} [AddCommGroup K] [DecidableEq K] (k : K) :
    (genU3c k).ord = 1 := by rfl
@[simp] theorem genU3a_ord {K : Type*} [AddCommGroup K] [DecidableEq K] (k : K) :
    (genU3a k).ord = 1 := by rfl
@[simp] theorem genU4c_ord {K : Type*} [AddCommGroup K] [DecidableEq K] (k : K) :
    (genU4c k).ord = 1 := by rfl
@[simp] theorem genU4a_ord {K : Type*} [AddCommGroup K] [DecidableEq K] (k : K) :
    (genU4a k).ord = 1 := by rfl
@[simp] theorem genUNu_ord {K : Type*} [AddCommGroup K] [DecidableEq K] (k : K) (ν : ℂ) :
    (genUNu k ν).ord = 1 := by rfl

theorem genOne_isHermitian {K : Type*} [AddCommGroup K] [DecidableEq K] {k : K} (hk : k ≠ -k) :
    (genOne k).IsHermitian := singleFreqGen_isHermitian hk 1 1 1
theorem genPseudoOne_isHermitian {K : Type*} [AddCommGroup K] [DecidableEq K] {k : K}
    (hk : k ≠ -k) : (genPseudoOne k).IsHermitian := singleFreqGen_isHermitian hk (-1) (-1) 1
theorem genUOne_isHermitian {K : Type*} [AddCommGroup K] [DecidableEq K] {k : K} (hk : k ≠ -k) :
    (genUOne k).IsHermitian := singleFreqGen_isHermitian hk 1 (-1) (-1)
theorem genUSyn_isHermitian {K : Type*} [AddCommGroup K] [DecidableEq K] {k : K} (hk : k ≠ -k) :
    (genUSyn k).IsHermitian := singleFreqGen_isHermitian hk omega3 omega3 omega3
theorem genU3c_isHermitian {K : Type*} [AddCommGroup K] [DecidableEq K] {k : K} (hk : k ≠ -k) :
    (genU3c k).IsHermitian := singleFreqGen_isHermitian hk omega3 (star omega3) 1
theorem genU3a_isHermitian {K : Type*} [AddCommGroup K] [DecidableEq K] {k : K} (hk : k ≠ -k) :
    (genU3a k).IsHermitian := singleFreqGen_isHermitian hk 1 omega3 (star omega3)
theorem genU4c_isHermitian {K : Type*} [AddCommGroup K] [DecidableEq K] {k : K} (hk : k ≠ -k) :
    (genU4c k).IsHermitian := singleFreqGen_isHermitian hk Complex.I (-Complex.I) 1
theorem genU4a_isHermitian {K : Type*} [AddCommGroup K] [DecidableEq K] {k : K} (hk : k ≠ -k) :
    (genU4a k).IsHermitian := singleFreqGen_isHermitian hk 1 Complex.I (-Complex.I)
theorem genUNu_isHermitian {K : Type*} [AddCommGroup K] [DecidableEq K] {k : K} (hk : k ≠ -k)
    (ν : ℂ) : (genUNu k ν).IsHermitian := singleFreqGen_isHermitian hk ν (-ν) (-(star ν ^ 2))

theorem genOne_isZeroDC {K : Type*} [AddCommGroup K] [DecidableEq K] {k : K} (hk0 : k ≠ 0) :
    (genOne k).IsZeroDC := singleFreqGen_isZeroDC hk0 1 1 1
theorem genPseudoOne_isZeroDC {K : Type*} [AddCommGroup K] [DecidableEq K] {k : K} (hk0 : k ≠ 0) :
    (genPseudoOne k).IsZeroDC := singleFreqGen_isZeroDC hk0 (-1) (-1) 1
theorem genUOne_isZeroDC {K : Type*} [AddCommGroup K] [DecidableEq K] {k : K} (hk0 : k ≠ 0) :
    (genUOne k).IsZeroDC := singleFreqGen_isZeroDC hk0 1 (-1) (-1)
theorem genUSyn_isZeroDC {K : Type*} [AddCommGroup K] [DecidableEq K] {k : K} (hk0 : k ≠ 0) :
    (genUSyn k).IsZeroDC := singleFreqGen_isZeroDC hk0 omega3 omega3 omega3
theorem genU3c_isZeroDC {K : Type*} [AddCommGroup K] [DecidableEq K] {k : K} (hk0 : k ≠ 0) :
    (genU3c k).IsZeroDC := singleFreqGen_isZeroDC hk0 omega3 (star omega3) 1
theorem genU3a_isZeroDC {K : Type*} [AddCommGroup K] [DecidableEq K] {k : K} (hk0 : k ≠ 0) :
    (genU3a k).IsZeroDC := singleFreqGen_isZeroDC hk0 1 omega3 (star omega3)
theorem genU4c_isZeroDC {K : Type*} [AddCommGroup K] [DecidableEq K] {k : K} (hk0 : k ≠ 0) :
    (genU4c k).IsZeroDC := singleFreqGen_isZeroDC hk0 Complex.I (-Complex.I) 1
theorem genU4a_isZeroDC {K : Type*} [AddCommGroup K] [DecidableEq K] {k : K} (hk0 : k ≠ 0) :
    (genU4a k).IsZeroDC := singleFreqGen_isZeroDC hk0 1 Complex.I (-Complex.I)
theorem genUNu_isZeroDC {K : Type*} [AddCommGroup K] [DecidableEq K] {k : K} (hk0 : k ≠ 0)
    (ν : ℂ) : (genUNu k ν).IsZeroDC := singleFreqGen_isZeroDC hk0 ν (-ν) (-(star ν ^ 2))

@[simp] theorem genUNu_one {K : Type*} [AddCommGroup K] [DecidableEq K] (k : K) :
    genUNu k 1 = genUOne k := by rw [genUNu_def, genUOne_def]; simp
@[simp] theorem genUNu_I {K : Type*} [AddCommGroup K] [DecidableEq K] (k : K) :
    genUNu k Complex.I = genU4c k := by rw [genUNu_def, genU4c_def]; congr 1; simp

/-! ### Complete Table 1 Nine-Column Evaluations -/

/-- Exact ten-value Table 1 evaluation predicate on a weight $\mathbf{z}$ at frequency $k$:
$r_{kkk}$ together with the three $R_{\mathrm{c}}$, two $R_{\mathrm{n}}$, and four $R_*$
columns. -/
def Table1Eval {K : Type*} [Neg K] (k : K) (z : WeightSpace K)
    (v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉ : ℂ) : Prop :=
  spCross k k k z = v₀ ∧ spCross (-k) k k z = v₁ ∧ spCross k (-k) k z = v₂ ∧
  spCross k k (-k) z = v₃ ∧ spSelf .a (-k) k k z = v₄ ∧ spSelf .b (-k) k k z = v₅ ∧
  spSelf .a k k k z = v₆ ∧ spSelf .b k k k z = v₇ ∧
  spSelf .a (-k) (-k) k z = v₈ ∧ spSelf .b (-k) (-k) k z = v₉
theorem table1Eval_iff {K : Type*} [Neg K] (k : K) (z : WeightSpace K)
    (v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉ : ℂ) :
    Table1Eval k z v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉ ↔
      spCross k k k z = v₀ ∧ spCross (-k) k k z = v₁ ∧ spCross k (-k) k z = v₂ ∧
      spCross k k (-k) z = v₃ ∧ spSelf .a (-k) k k z = v₄ ∧ spSelf .b (-k) k k z = v₅ ∧
      spSelf .a k k k z = v₆ ∧ spSelf .b k k k z = v₇ ∧
      spSelf .a (-k) (-k) k z = v₈ ∧ spSelf .b (-k) (-k) k z = v₉ := by rfl
/-- Master Table 1 evaluation formula for any single-frequency generator $[a, b, c]$ at
$k \neq -k$. -/
theorem singleFreqGen_table1_eval {K : Type*} [AddCommGroup K] [DecidableEq K]
    {k : K} (hk : k ≠ -k) (a b c : ℂ) :
    Table1Eval k (singleFreqGen k a b c)
      (a * b * c) (star a * b * c) (a * star b * c) (a * b * star c)
      (star a * a * c) (star b * b * c) (a * a * c) (b * b * c)
      (star a * star a * c) (star b * star b * c) := by
  simp only [table1Eval_iff, spCross_singleFreqGen, spSelf_singleFreqGen, sfFactor_self,
    sfFactor_neg hk, paramTriple_a, paramTriple_b, and_self]
theorem genOne_table1_eval {K : Type*} [AddCommGroup K] [DecidableEq K] {k : K} (hk : k ≠ -k) :
    Table1Eval k (genOne k) 1 1 1 1 1 1 1 1 1 1 := by
  simpa [genOne_def] using singleFreqGen_table1_eval hk 1 1 1
theorem genPseudoOne_table1_eval {K : Type*} [AddCommGroup K] [DecidableEq K]
    {k : K} (hk : k ≠ -k) : Table1Eval k (genPseudoOne k) 1 1 1 1 1 1 1 1 1 1 := by
  simpa [genPseudoOne_def] using singleFreqGen_table1_eval hk (-1) (-1) 1
theorem genUOne_table1_eval {K : Type*} [AddCommGroup K] [DecidableEq K] {k : K} (hk : k ≠ -k) :
    Table1Eval k (genUOne k) 1 1 1 1 (-1) (-1) (-1) (-1) (-1) (-1) := by
  simpa [genUOne_def] using singleFreqGen_table1_eval hk 1 (-1) (-1)
theorem genUSyn_table1_eval {K : Type*} [AddCommGroup K] [DecidableEq K] {k : K} (hk : k ≠ -k) :
    Table1Eval k (genUSyn k) 1 omega3 omega3 omega3 omega3 omega3 1 1
      (star omega3) (star omega3) := by
  have h := singleFreqGen_table1_eval hk omega3 omega3 omega3
  have hc := omega3_cubed; have hms := omega3_mul_star
  rw [genUSyn_def, table1Eval_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    [ (rw [h.1]; linear_combination hc); (rw [h.2.1]; linear_combination omega3 * hms);
      (rw [h.2.2.1]; linear_combination omega3 * hms);
      (rw [h.2.2.2.1]; linear_combination omega3 * hms);
      (rw [h.2.2.2.2.1]; linear_combination omega3 * hms);
      (rw [h.2.2.2.2.2.1]; linear_combination omega3 * hms);
      (rw [h.2.2.2.2.2.2.1]; linear_combination hc);
      (rw [h.2.2.2.2.2.2.2.1]; linear_combination hc);
      (rw [h.2.2.2.2.2.2.2.2.1]; linear_combination star omega3 * hms);
      (rw [h.2.2.2.2.2.2.2.2.2]; linear_combination star omega3 * hms) ]
theorem genU3c_table1_eval {K : Type*} [AddCommGroup K] [DecidableEq K] {k : K} (hk : k ≠ -k) :
    Table1Eval k (genU3c k) 1 omega3 (star omega3) 1 1 1 (star omega3) omega3
      omega3 (star omega3) := by
  have h := singleFreqGen_table1_eval hk omega3 (star omega3) 1
  have hms := omega3_mul_star; have hs := star_omega3; have hs2 := star_omega3_sq
  rw [genU3c_def, table1Eval_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    [ (rw [h.1]; linear_combination hms); (rw [h.2.1]; linear_combination hs2);
      (rw [h.2.2.1, star_star]; linear_combination -hs);
      (rw [h.2.2.2.1, star_one]; linear_combination hms);
      (rw [h.2.2.2.2.1]; linear_combination hms);
      (rw [h.2.2.2.2.2.1, star_star]; linear_combination hms);
      (rw [h.2.2.2.2.2.2.1]; linear_combination -hs);
      (rw [h.2.2.2.2.2.2.2.1]; linear_combination hs2);
      (rw [h.2.2.2.2.2.2.2.2.1]; linear_combination hs2);
      (rw [h.2.2.2.2.2.2.2.2.2, star_star]; linear_combination -hs) ]
theorem genU3a_table1_eval {K : Type*} [AddCommGroup K] [DecidableEq K] {k : K} (hk : k ≠ -k) :
    Table1Eval k (genU3a k) 1 1 omega3 (star omega3) (star omega3) (star omega3)
      (star omega3) omega3 (star omega3) 1 := by
  have h := singleFreqGen_table1_eval hk 1 omega3 (star omega3)
  have hms := omega3_mul_star; have hs := star_omega3; have hs2 := star_omega3_sq
  rw [genU3a_def, table1Eval_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    [ (rw [h.1]; linear_combination hms); (rw [h.2.1, star_one]; linear_combination hms);
      (rw [h.2.2.1]; linear_combination hs2); (rw [h.2.2.2.1, star_star]; linear_combination -hs);
      (rw [h.2.2.2.2.1, star_one]; ring);
      (rw [h.2.2.2.2.2.1]; linear_combination star omega3 * hms);
      (rw [h.2.2.2.2.2.2.1]; ring); (rw [h.2.2.2.2.2.2.2.1]; linear_combination omega3 * hms);
      (rw [h.2.2.2.2.2.2.2.2.1, star_one]; ring);
      (rw [h.2.2.2.2.2.2.2.2.2]; linear_combination star_omega3_cubed) ]
theorem genU4c_table1_eval {K : Type*} [AddCommGroup K] [DecidableEq K] {k : K} (hk : k ≠ -k) :
    Table1Eval k (genU4c k) 1 (-1) (-1) 1 1 1 (-1) (-1) (-1) (-1) := by
  have h := singleFreqGen_table1_eval hk Complex.I (-Complex.I) 1
  rw [genU4c_def, table1Eval_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [h.1, h.2.1, h.2.2.1, h.2.2.2.1,
    h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2]
theorem genU4a_table1_eval {K : Type*} [AddCommGroup K] [DecidableEq K] {k : K} (hk : k ≠ -k) :
    Table1Eval k (genU4a k) 1 1 (-1) (-1) (-Complex.I) (-Complex.I)
      (-Complex.I) Complex.I (-Complex.I) Complex.I := by
  have h := singleFreqGen_table1_eval hk 1 Complex.I (-Complex.I)
  rw [genU4a_def, table1Eval_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [h.1, h.2.1, h.2.2.1, h.2.2.2.1,
    h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2]
/-- Sharp Table 1 evaluation for $\mathbf{u}_\nu^{(k)}$ with $|\nu| = 1$ and $k \neq -k$:
columns 1–2 evaluate to $\bar{\nu}^2$ and columns 8–9 evaluate to $-\bar{\nu}^4$. -/
theorem genUNu_table1_eval {K : Type*} [AddCommGroup K] [DecidableEq K]
    {k : K} (hk : k ≠ -k) {ν : ℂ} (hν : ‖ν‖ = 1) :
    Table1Eval k (genUNu k ν) 1 (star ν ^ 2) (star ν ^ 2) (ν ^ 4)
      (-(star ν ^ 2)) (-(star ν ^ 2)) (-1) (-1) (-(star ν ^ 4)) (-(star ν ^ 4)) := by
  have h := singleFreqGen_table1_eval hk ν (-ν) (-(star ν ^ 2))
  have hms := norm_one_mul_star hν
  rw [genUNu_def, table1Eval_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    [ (rw [h.1]; linear_combination (ν * star ν + 1) * hms);
      (rw [h.2.1]; linear_combination (star ν ^ 2) * hms);
      (rw [h.2.2.1, star_neg]; linear_combination (star ν ^ 2) * hms);
      (rw [h.2.2.2.1, star_neg, star_pow, star_star]; ring);
      (rw [h.2.2.2.2.1]; linear_combination -(star ν ^ 2) * hms);
      (rw [h.2.2.2.2.2.1, star_neg]; linear_combination -(star ν ^ 2) * hms);
      (rw [h.2.2.2.2.2.2.1]; linear_combination -(ν * star ν + 1) * hms);
      (rw [h.2.2.2.2.2.2.2.1]; linear_combination -(ν * star ν + 1) * hms);
      (rw [h.2.2.2.2.2.2.2.2.1]; ring); (rw [h.2.2.2.2.2.2.2.2.2, star_neg]; ring) ]
/-- Counterexample to the unconjugated entries $\nu^2$ (columns 1–2) and $-\nu^4$ (columns 8–9)
printed in Table 1 row $\mathbf{u}_\nu$: on $K = \mathbb{Z}/3\mathbb{Z}$, $k = 1$, and
$\nu = e^{i\pi/6}$, we have $|\nu| = 1$, $1 \neq -1$, $r_{1,1,1}(\mathbf{u}_\nu) = 1$, yet
$r_{-1,1,1}(\mathbf{u}_\nu) \neq \nu^2$ and $r_{a,-1,-1,1}(\mathbf{u}_\nu) \neq -\nu^4$. -/
theorem genUNu_table1_unconjugated_counterexample :
    let ν : ℂ := Complex.exp (((Real.pi / 6 : ℝ) : ℂ) * Complex.I)
    ‖ν‖ = 1 ∧ (1 : ZMod 3) ≠ -(1 : ZMod 3) ∧
      spCross (1 : ZMod 3) 1 1 (genUNu (1 : ZMod 3) ν) = 1 ∧
      spCross (-(1 : ZMod 3)) 1 1 (genUNu (1 : ZMod 3) ν) ≠ ν ^ 2 ∧
      spSelf .a (-(1 : ZMod 3)) (-(1 : ZMod 3)) 1 (genUNu (1 : ZMod 3) ν) ≠ -(ν ^ 4) := by
  intro ν
  have hν : ‖ν‖ = 1 := Complex.norm_exp_ofReal_mul_I (Real.pi / 6)
  have hk : (1 : ZMod 3) ≠ -(1 : ZMod 3) := by decide
  have ht := (table1Eval_iff _ _ _ _ _ _ _ _ _ _ _ _).mp (genUNu_table1_eval hk hν)
  have hν2_im : (ν ^ 2).im = Real.sqrt 3 / 2 := by
    have hsq : ν ^ 2 = Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
      dsimp only [ν]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [hsq, Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_three]
  have hν4_im : (ν ^ 4).im = Real.sqrt 3 / 2 := by
    have h4 : ν ^ 4 = omega3 := by
      dsimp only [ν]; rw [← Complex.exp_nat_mul, omega3_eq_exp_ofReal]; congr 1; push_cast; ring
    rw [h4, omega3_im]
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
  refine ⟨hν, hk, ht.1, ?_, ?_⟩
  · rw [ht.2.1]; intro heq
    have him := congrArg Complex.im heq
    rw [← star_pow, Complex.star_def, Complex.conj_im, hν2_im] at him; linarith
  · rw [ht.2.2.2.2.2.2.2.2.1]; intro heq
    have him := congrArg Complex.im heq
    rw [Complex.neg_im, Complex.neg_im, ← star_pow, Complex.star_def, Complex.conj_im,
      hν4_im] at him; linarith

private theorem spSelf_neg_of_isHermitian {K : Type*} [Neg K] (p : ParamIndex) (k₁ k₂ k : K)
    {z : WeightSpace K} (hz : z.IsHermitian) :
    spSelf p (-k₁) (-k₂) (-k) z = star (spSelf p k₁ k₂ k z) := by
  induction z using WeightSpace.ind with
  | ofRaw _ z =>
    have hz' : z.IsHermitian := hz
    rw [spSelf_ofRaw_eq, spSelf_ofRaw_eq, star_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hz' p k₁ j, hz' p k₂ j, hz' .c k j, star_mul, star_mul]; ring

/-- The $18$ single-frequency non-diagonal cubic sum potentials at $\pm k$ (the $9$ columns of
Table 1 and their frequency conjugates). -/
noncomputable def table1NonDiagSPs {K : Type*} [Neg K] (k : K) :
    Finset (WeightSpace K →+* ℂ) := by
  classical
  exact { spCross (-k) k k, spCross k (-k) k, spCross k k (-k),
    spCross k (-k) (-k), spCross (-k) k (-k), spCross (-k) (-k) k,
    spSelf .a (-k) k k, spSelf .b (-k) k k, spSelf .a k (-k) (-k), spSelf .b k (-k) (-k),
    spSelf .a k k k, spSelf .b k k k, spSelf .a (-k) (-k) (-k), spSelf .b (-k) (-k) (-k),
    spSelf .a (-k) (-k) k, spSelf .b (-k) (-k) k, spSelf .a k k (-k), spSelf .b k k (-k) }

private theorem evalOmega_table1NonDiagSPs_genUNu {K : Type*} [AddCommGroup K] [DecidableEq K]
    {k : K} (hk : k ≠ -k) {ν : ℂ} (hν : ‖ν‖ = 1) :
    evalOmega (table1NonDiagSPs k) (genUNu k ν) =
      {star ν ^ 2, ν ^ 4, ν ^ 2, star ν ^ 4,
        -(star ν ^ 2), -(ν ^ 2), -1, -(star ν ^ 4), -(ν ^ 4)} := by
  classical
  have ht := (table1Eval_iff _ _ _ _ _ _ _ _ _ _ _ _).mp (genUNu_table1_eval hk hν)
  have hh := genUNu_isHermitian hk ν
  have hc := fun a b c => spCross_neg_of_isHermitian a b c hh
  have hs := fun p a b c => spSelf_neg_of_isHermitian p a b c hh
  have hc1 : spCross k (-k) (-k) (genUNu k ν) = ν ^ 2 := by simpa [ht.2.1] using hc (-k) k k
  have hc2 : spCross (-k) k (-k) (genUNu k ν) = ν ^ 2 := by simpa [ht.2.2.1] using hc k (-k) k
  have hc3 : spCross (-k) (-k) k (genUNu k ν) = star ν ^ 4 := by
    simpa [ht.2.2.2.1] using hc k k (-k)
  have hs4 : spSelf .a k (-k) (-k) (genUNu k ν) = -(ν ^ 2) := by
    simpa [ht.2.2.2.2.1] using hs .a (-k) k k
  have hs5 : spSelf .b k (-k) (-k) (genUNu k ν) = -(ν ^ 2) := by
    simpa [ht.2.2.2.2.2.1] using hs .b (-k) k k
  have hs6 : spSelf .a (-k) (-k) (-k) (genUNu k ν) = -1 := by
    simpa [ht.2.2.2.2.2.2.1] using hs .a k k k
  have hs7 : spSelf .b (-k) (-k) (-k) (genUNu k ν) = -1 := by
    simpa [ht.2.2.2.2.2.2.2.1] using hs .b k k k
  have hs8 : spSelf .a k k (-k) (genUNu k ν) = -(ν ^ 4) := by
    simpa [ht.2.2.2.2.2.2.2.2.1] using hs .a (-k) (-k) k
  have hs9 : spSelf .b k k (-k) (genUNu k ν) = -(ν ^ 4) := by
    simpa [ht.2.2.2.2.2.2.2.2.2] using hs .b (-k) (-k) k
  refine Finset.Subset.antisymm (Finset.subset_iff.mpr fun x hx => ?_) ?_
  · rcases (mem_evalOmega _ _ _).mp hx with ⟨r, hr, rfl⟩
    rw [table1NonDiagSPs] at hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [ht.2.1, ht.2.2.1, ht.2.2.2.1, hc1, hc2, hc3, ht.2.2.2.2.1, ht.2.2.2.2.2.1,
        hs4, hs5, ht.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.1, hs6, hs7, ht.2.2.2.2.2.2.2.2.1,
        ht.2.2.2.2.2.2.2.2.2, hs8, hs9, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, mem_evalOmega]
    refine ⟨⟨_, ?_, ht.2.1⟩, ⟨_, ?_, ht.2.2.2.1⟩, ⟨_, ?_, hc1⟩, ⟨_, ?_, hc3⟩, ⟨_, ?_, ht.2.2.2.2.1⟩,
      ⟨_, ?_, hs4⟩, ⟨_, ?_, ht.2.2.2.2.2.2.1⟩, ⟨_, ?_, ht.2.2.2.2.2.2.2.2.1⟩, ⟨_, ?_, hs8⟩⟩ <;>
      simp [table1NonDiagSPs]

/-- Table 1 row $\mathbf{u}_\nu^{(k)}$ (`tab:poly-construction`) has at most $9$ evaluations on
`table1NonDiagSPs k`, and for $\nu = e^{i\pi/5}$ achieves cardinality $9$
($1 \notin \Omega_R(\mathbf{u}_\nu)$) and an expanded polynomial of degree $9$ and order $10$. -/
theorem genUNu_table1_order10_witness {K : Type*} [AddCommGroup K] [DecidableEq K]
    {k : K} (hk : k ≠ -k) :
    let ν : ℂ := Complex.exp (((Real.pi / 5 : ℝ) : ℂ) * Complex.I)
    let R := table1NonDiagSPs k
    (evalOmega R (genUNu k ν)).card = 9 ∧ (1 : ℂ) ∉ evalOmega R (genUNu k ν) ∧
      ∃ c : ℂ → ℂ, (∀ a : ℂ, (c a) ^ 3 = a) ∧
        (polyExpanded (∏ s ∈ evalOmega R (genUNu k ν), (Polynomial.X - Polynomial.C s))
          c (genUNu k ν) (genOne k)).ord = 10 := by
  intro ν R
  let ζ : ℤ → ℂ := fun m => Complex.exp (((m : ℝ) * (Real.pi / 5) : ℝ) * Complex.I)
  have hν : ‖ν‖ = 1 := Complex.norm_exp_ofReal_mul_I (Real.pi / 5)
  have hνζ : ν = ζ 1 := by dsimp [ν, ζ]; simp
  have hζ_add (m n : ℤ) : ζ (m + n) = ζ m * ζ n := by
    dsimp [ζ]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hζ_neg (m : ℤ) : star (ζ m) = ζ (-m) := by
    dsimp [ζ]; rw [← Complex.exp_conj]; congr 1
    rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
  have hζ_pow (m : ℤ) (n : ℕ) : (ζ m) ^ n = ζ (m * n) := by
    dsimp [ζ]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hζ0 : ζ 0 = 1 := by dsimp [ζ]; simp
  have hζ5 : ζ 5 = -1 := by
    dsimp [ζ]; rw [show ((5 : ℤ) : ℝ) * (Real.pi / 5) = Real.pi by push_cast; ring]
    exact Complex.exp_pi_mul_I
  have hζ10 : ζ 10 = 1 := by rw [show (10 : ℤ) = 5 + 5 by norm_num, hζ_add, hζ5]; norm_num
  have hmod (m : ℤ) : ζ (m + 10) = ζ m := by rw [hζ_add, hζ10, mul_one]
  have hneg (m : ℤ) : -(ζ m) = ζ (m + 5) := by rw [hζ_add, hζ5]; ring
  have hζ_inj : ∀ {a b : ℤ}, 0 ≤ a → a < 10 → 0 ≤ b → b < 10 → ζ a = ζ b → a = b := by
    intro a b ha0 ha10 hb0 hb10 heq
    rcases Complex.exp_eq_exp_iff_exists_int.mp heq with ⟨n, hn⟩
    have him : (a : ℝ) * (Real.pi / 5) = (b : ℝ) * (Real.pi / 5) + (n : ℝ) * (2 * Real.pi) := by
      simpa using congr_arg Complex.im hn
    have hpi := Real.pi_pos
    have ha' : (0 : ℝ) ≤ a ∧ (a : ℝ) < 10 := ⟨by exact_mod_cast ha0, by exact_mod_cast ha10⟩
    have hb' : (0 : ℝ) ≤ b ∧ (b : ℝ) < 10 := ⟨by exact_mod_cast hb0, by exact_mod_cast hb10⟩
    have hn' : (-1 : ℤ) < n ∧ n < 1 := ⟨by exact_mod_cast (by nlinarith : (-1 : ℝ) < n),
      by exact_mod_cast (by nlinarith : (n : ℝ) < 1)⟩
    have hn0 : n = 0 := by omega
    subst hn0; rw [Int.cast_zero, zero_mul, add_zero] at him
    exact_mod_cast mul_right_cancel₀ (div_ne_zero Real.pi_ne_zero (by norm_num)) him
  have heval : evalOmega R (genUNu k ν) = (Finset.Icc (1 : ℤ) 9).image ζ := by
    have h2 : ν ^ 2 = ζ 2 := by rw [hνζ, hζ_pow]; norm_num
    have h3 : ν ^ 4 = ζ 4 := by rw [hνζ, hζ_pow]; norm_num
    have h1 : star ν ^ 2 = ζ 8 := by rw [← star_pow, h2, hζ_neg, ← hmod (-2)]; norm_num
    have h4 : star ν ^ 4 = ζ 6 := by rw [← star_pow, h3, hζ_neg, ← hmod (-4)]; norm_num
    have hz3 : -(ζ 8) = ζ 3 := by rw [hneg 8, show (8 + 5 : ℤ) = 3 + 10 by norm_num, hmod]
    have hz1 : -(ζ 6) = ζ 1 := by rw [hneg 6, show (6 + 5 : ℤ) = 1 + 10 by norm_num, hmod]
    dsimp only [R]; rw [evalOmega_table1NonDiagSPs_genUNu hk hν, h1, h2, h3, h4, hz3, hneg 2,
      show (2 + 5 : ℤ) = 7 by norm_num, ← hζ5, hz1, hneg 4, show (4 + 5 : ℤ) = 9 by norm_num]
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        first | exact ⟨8, by omega, rfl⟩ | exact ⟨4, by omega, rfl⟩ | exact ⟨2, by omega, rfl⟩ |
          exact ⟨6, by omega, rfl⟩ | exact ⟨3, by omega, rfl⟩ | exact ⟨7, by omega, rfl⟩ |
          exact ⟨5, by omega, rfl⟩ | exact ⟨1, by omega, rfl⟩ | exact ⟨9, by omega, rfl⟩
    · rintro ⟨m, ⟨hm1, hm9⟩, rfl⟩
      rcases (by omega : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9)
        with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hmem : ∀ {m : ℤ}, m ∈ Finset.Icc (1 : ℤ) 9 → 0 ≤ m ∧ m < 10 := fun hm => by
    rw [Finset.mem_Icc] at hm; omega
  have hcard : (evalOmega R (genUNu k ν)).card = 9 := by
    rw [heval, Finset.card_image_of_injOn fun a ha b hb h =>
      hζ_inj (hmem ha).1 (hmem ha).2 (hmem hb).1 (hmem hb).2 h]
    decide
  have hnot1 : (1 : ℂ) ∉ evalOmega R (genUNu k ν) := by
    rw [heval, Finset.mem_image]; rintro ⟨m, hm, hm1⟩
    have := hζ_inj (hmem hm).1 (hmem hm).2 (le_refl 0) (by omega) (hm1.trans hζ0.symm)
    linarith [(Finset.mem_Icc.mp hm).1]
  obtain ⟨c, hc⟩ := exists_complex_cube_root
  exact ⟨hcard, hnot1, c, hc, by
    rw [(polyExpanded_evalOmega R c hc _ _ (genUNu_ord k ν) (genOne_ord k)).1, hcard]⟩

/-! ### Maximal Polynomials and Single-Frequency Partial Solutions -/

/-- Order-$2$ maximal polynomial $\mathbf{z}_{\mathbf{1}}^{(k)} = \mathbf{u}_{\mathbf{1}}^{(k)} +
\mathbf{1}_k$. -/
def solZUOne {K : Type*} [AddCommGroup K] [DecidableEq K] (k : K) : WeightSpace K :=
  genUOne k + genOne k
/-- Order-$3$ symmetric partial solution $\mathbf{z}_{\mathrm{syn}}^{(k)} =
(\mathbf{u}_{\mathrm{syn}}^{(k)})^2 + \mathbf{u}_{\mathrm{syn}}^{(k)} + \mathbf{1}_k$. -/
noncomputable def solZSyn {K : Type*} [AddCommGroup K] [DecidableEq K] (k : K) : WeightSpace K :=
  (genUSyn k) ^ 2 + genUSyn k + genOne k
/-- Order-$3$ maximal polynomial $\mathbf{z}_{3\mathrm{c}}^{(k)} =
(\mathbf{u}_{3\mathrm{c}}^{(k)})^2 + \mathbf{u}_{3\mathrm{c}}^{(k)} + \mathbf{1}_k$. -/
noncomputable def solZU3c {K : Type*} [AddCommGroup K] [DecidableEq K] (k : K) : WeightSpace K :=
  (genU3c k) ^ 2 + genU3c k + genOne k
/-- Order-$3$ maximal polynomial $\mathbf{z}_{3\mathrm{a}}^{(k)} =
(\mathbf{u}_{3\mathrm{a}}^{(k)})^2 + \mathbf{u}_{3\mathrm{a}}^{(k)} + \mathbf{1}_k$. -/
noncomputable def solZU3a {K : Type*} [AddCommGroup K] [DecidableEq K] (k : K) : WeightSpace K :=
  (genU3a k) ^ 2 + genU3a k + genOne k
/-- Order-$2$ maximal polynomial $\mathbf{z}_{4\mathrm{c}}^{(k)} = \mathbf{u}_{4\mathrm{c}}^{(k)}
+ \mathbf{1}_k$. -/
def solZU4c {K : Type*} [AddCommGroup K] [DecidableEq K] (k : K) : WeightSpace K :=
  genU4c k + genOne k
/-- Order-$4$ maximal polynomial $\mathbf{z}_{4\mathrm{a}}^{(k)} =
(\mathbf{u}_{4\mathrm{a}}^{(k)})^3 + (\mathbf{u}_{4\mathrm{a}}^{(k)})^2 +
\mathbf{u}_{4\mathrm{a}}^{(k)} + \mathbf{1}_k$. -/
noncomputable def solZU4a {K : Type*} [AddCommGroup K] [DecidableEq K] (k : K) : WeightSpace K :=
  (genU4a k) ^ 3 + (genU4a k) ^ 2 + genU4a k + genOne k
/-- Generalized order-$3$ partial solution $\mathbf{z}_{\mathrm{syn},\alpha\beta}^{(k)}$
(`eq:synab`, `proofs2.tex:310`). -/
noncomputable def solZSynAB {K : Type*} [AddCommGroup K] [DecidableEq K]
    (k : K) (α β : ℂ) : WeightSpace K :=
  singleFreqGen k (star omega3 * β) (star omega3 * star β) (star omega3) +
    singleFreqGen k (omega3 * α) (omega3 * star α) omega3 + genOne k
/-- Order-$2$ partial solution $\mathbf{z}_\nu^{(k)} = \mathbf{u}_\nu^{(k)} + \mathbf{1}_k$. -/
def solZNu {K : Type*} [AddCommGroup K] [DecidableEq K] (k : K) (ν : ℂ) : WeightSpace K :=
  genUNu k ν + genOne k

theorem solZUOne_def {K : Type*} [AddCommGroup K] [DecidableEq K] (k : K) :
    solZUOne k = genUOne k + genOne k := by rfl
theorem solZSyn_def {K : Type*} [AddCommGroup K] [DecidableEq K] (k : K) :
    solZSyn k = (genUSyn k) ^ 2 + genUSyn k + genOne k := by rfl
theorem solZU3c_def {K : Type*} [AddCommGroup K] [DecidableEq K] (k : K) :
    solZU3c k = (genU3c k) ^ 2 + genU3c k + genOne k := by rfl
theorem solZU3a_def {K : Type*} [AddCommGroup K] [DecidableEq K] (k : K) :
    solZU3a k = (genU3a k) ^ 2 + genU3a k + genOne k := by rfl
theorem solZU4c_def {K : Type*} [AddCommGroup K] [DecidableEq K] (k : K) :
    solZU4c k = genU4c k + genOne k := by rfl
theorem solZU4a_def {K : Type*} [AddCommGroup K] [DecidableEq K] (k : K) :
    solZU4a k = (genU4a k) ^ 3 + (genU4a k) ^ 2 + genU4a k + genOne k := by rfl
theorem solZSynAB_def {K : Type*} [AddCommGroup K] [DecidableEq K] (k : K) (α β : ℂ) :
    solZSynAB k α β =
      singleFreqGen k (star omega3 * β) (star omega3 * star β) (star omega3) +
        singleFreqGen k (omega3 * α) (omega3 * star α) omega3 + genOne k := by rfl
theorem solZNu_def {K : Type*} [AddCommGroup K] [DecidableEq K] (k : K) (ν : ℂ) :
    solZNu k ν = genUNu k ν + genOne k := by rfl

@[simp] theorem solZUOne_ord {K : Type*} [AddCommGroup K] [DecidableEq K] (k : K) :
    (solZUOne k).ord = 2 := by simp [solZUOne_def]
@[simp] theorem solZSyn_ord {K : Type*} [AddCommGroup K] [DecidableEq K] (k : K) :
    (solZSyn k).ord = 3 := by simp [solZSyn_def, sq]
@[simp] theorem solZU3c_ord {K : Type*} [AddCommGroup K] [DecidableEq K] (k : K) :
    (solZU3c k).ord = 3 := by simp [solZU3c_def, sq]
@[simp] theorem solZU3a_ord {K : Type*} [AddCommGroup K] [DecidableEq K] (k : K) :
    (solZU3a k).ord = 3 := by simp [solZU3a_def, sq]
@[simp] theorem solZU4c_ord {K : Type*} [AddCommGroup K] [DecidableEq K] (k : K) :
    (solZU4c k).ord = 2 := by simp [solZU4c_def]
@[simp] theorem solZU4a_ord {K : Type*} [AddCommGroup K] [DecidableEq K] (k : K) :
    (solZU4a k).ord = 4 := by simp [solZU4a_def, pow_succ, pow_zero]
@[simp] theorem solZSynAB_ord {K : Type*} [AddCommGroup K] [DecidableEq K] (k : K) (α β : ℂ) :
    (solZSynAB k α β).ord = 3 := by simp [solZSynAB_def]
@[simp] theorem solZNu_ord {K : Type*} [AddCommGroup K] [DecidableEq K] (k : K) (ν : ℂ) :
    (solZNu k ν).ord = 2 := by simp [solZNu_def]

theorem solZUOne_isHermitian {K : Type*} [AddCommGroup K] [DecidableEq K] {k : K} (hk : k ≠ -k) :
    (solZUOne k).IsHermitian := (genUOne_isHermitian hk).add (genOne_isHermitian hk)
theorem solZSyn_isHermitian {K : Type*} [AddCommGroup K] [DecidableEq K] {k : K} (hk : k ≠ -k) :
    (solZSyn k).IsHermitian :=
  (((genUSyn_isHermitian hk).pow 2).add (genUSyn_isHermitian hk)).add (genOne_isHermitian hk)
theorem solZU3c_isHermitian {K : Type*} [AddCommGroup K] [DecidableEq K] {k : K} (hk : k ≠ -k) :
    (solZU3c k).IsHermitian :=
  (((genU3c_isHermitian hk).pow 2).add (genU3c_isHermitian hk)).add (genOne_isHermitian hk)
theorem solZU3a_isHermitian {K : Type*} [AddCommGroup K] [DecidableEq K] {k : K} (hk : k ≠ -k) :
    (solZU3a k).IsHermitian :=
  (((genU3a_isHermitian hk).pow 2).add (genU3a_isHermitian hk)).add (genOne_isHermitian hk)
theorem solZU4c_isHermitian {K : Type*} [AddCommGroup K] [DecidableEq K] {k : K} (hk : k ≠ -k) :
    (solZU4c k).IsHermitian := (genU4c_isHermitian hk).add (genOne_isHermitian hk)
theorem solZU4a_isHermitian {K : Type*} [AddCommGroup K] [DecidableEq K] {k : K} (hk : k ≠ -k) :
    (solZU4a k).IsHermitian := by
  have h := genU4a_isHermitian hk
  exact (((h.pow 3).add (h.pow 2)).add h).add (genOne_isHermitian hk)
theorem solZSynAB_isHermitian {K : Type*} [AddCommGroup K] [DecidableEq K] {k : K} (hk : k ≠ -k)
    (α β : ℂ) : (solZSynAB k α β).IsHermitian :=
  ((singleFreqGen_isHermitian hk _ _ _).add (singleFreqGen_isHermitian hk _ _ _)).add
    (genOne_isHermitian hk)
theorem solZNu_isHermitian {K : Type*} [AddCommGroup K] [DecidableEq K] {k : K} (hk : k ≠ -k)
    (ν : ℂ) : (solZNu k ν).IsHermitian := (genUNu_isHermitian hk ν).add (genOne_isHermitian hk)

theorem solZUOne_isZeroDC {K : Type*} [AddCommGroup K] [DecidableEq K] {k : K} (hk0 : k ≠ 0) :
    (solZUOne k).IsZeroDC := (genUOne_isZeroDC hk0).add (genOne_isZeroDC hk0)
theorem solZSyn_isZeroDC {K : Type*} [AddCommGroup K] [DecidableEq K] {k : K} (hk0 : k ≠ 0) :
    (solZSyn k).IsZeroDC := by
  have h := genUSyn_isZeroDC hk0; rw [solZSyn_def, pow_two]
  exact ((h.mul h).add h).add (genOne_isZeroDC hk0)
theorem solZU3c_isZeroDC {K : Type*} [AddCommGroup K] [DecidableEq K] {k : K} (hk0 : k ≠ 0) :
    (solZU3c k).IsZeroDC := by
  have h := genU3c_isZeroDC hk0; rw [solZU3c_def, pow_two]
  exact ((h.mul h).add h).add (genOne_isZeroDC hk0)
theorem solZU3a_isZeroDC {K : Type*} [AddCommGroup K] [DecidableEq K] {k : K} (hk0 : k ≠ 0) :
    (solZU3a k).IsZeroDC := by
  have h := genU3a_isZeroDC hk0; rw [solZU3a_def, pow_two]
  exact ((h.mul h).add h).add (genOne_isZeroDC hk0)
theorem solZU4c_isZeroDC {K : Type*} [AddCommGroup K] [DecidableEq K] {k : K} (hk0 : k ≠ 0) :
    (solZU4c k).IsZeroDC := (genU4c_isZeroDC hk0).add (genOne_isZeroDC hk0)
theorem solZU4a_isZeroDC {K : Type*} [AddCommGroup K] [DecidableEq K] {k : K} (hk0 : k ≠ 0) :
    (solZU4a k).IsZeroDC := by
  have h1 := genU4a_isZeroDC hk0
  have h2 : ((genU4a k) ^ 2).IsZeroDC := by rw [pow_two]; exact h1.mul h1
  rw [solZU4a_def, pow_succ]; exact (((h2.mul h1).add h2).add h1).add (genOne_isZeroDC hk0)
theorem solZSynAB_isZeroDC {K : Type*} [AddCommGroup K] [DecidableEq K] {k : K} (hk0 : k ≠ 0)
    (α β : ℂ) : (solZSynAB k α β).IsZeroDC :=
  ((singleFreqGen_isZeroDC hk0 _ _ _).add (singleFreqGen_isZeroDC hk0 _ _ _)).add
    (genOne_isZeroDC hk0)
theorem solZNu_isZeroDC {K : Type*} [AddCommGroup K] [DecidableEq K] {k : K} (hk0 : k ≠ 0)
    (ν : ℂ) : (solZNu k ν).IsZeroDC := (genUNu_isZeroDC hk0 ν).add (genOne_isZeroDC hk0)

theorem solZNu_one_eq {K : Type*} [AddCommGroup K] [DecidableEq K] (k : K) :
    solZNu k 1 = genUOne k + genOne k := by rw [solZNu_def, genUNu_one]
theorem solZNu_I_eq {K : Type*} [AddCommGroup K] [DecidableEq K] (k : K) :
    solZNu k Complex.I = genU4c k + genOne k := by rw [solZNu_def, genUNu_I]

/-! ### Evaluations on $\mathbf{z}_{\mathrm{syn}}^{(k)}$ and $\mathbf{z}_\nu^{(k)}$ -/

private theorem omega3_cubic_sum_cases {K : Type*} [AddCommGroup K] [DecidableEq K]
    {k : K} (hk : k ≠ -k) (k₁ k₂ k₃ : K) :
    (sfFactor k k₁ omega3 * sfFactor k k₂ omega3 * sfFactor k k₃ omega3) ^ 2 +
      (sfFactor k k₁ omega3 * sfFactor k k₂ omega3 * sfFactor k k₃ omega3) +
      (sfFactor k k₁ 1 * sfFactor k k₂ 1 * sfFactor k k₃ 1) =
      if (k₁ = k ∧ k₂ = k ∧ k₃ = k) ∨ (k₁ = -k ∧ k₂ = -k ∧ k₃ = -k) then 3 else 0 := by
  have hnk : -k ≠ k := Ne.symm hk; have hc := omega3_cubed
  have hw := one_add_omega3_add_omega3_sq
  refine freq_cases k ?_ ?_ (fun x hx1 hx2 => by simp [sfFactor_of_ne hx1 hx2, hx1, hx2]) k₁ <;>
    refine freq_cases k ?_ ?_ (fun x hx1 hx2 => by simp [sfFactor_of_ne hx1 hx2, hx1, hx2]) k₂ <;>
    refine freq_cases k ?_ ?_ (fun x hx1 hx2 => by simp [sfFactor_of_ne hx1 hx2, hx1, hx2]) k₃ <;>
    simp only [sfFactor_self, sfFactor_neg hk, star_omega3, star_one, hk, hnk,
      and_self, true_or, or_true, false_and, and_false, or_self, ↓reduceIte] <;>
    first
    | linear_combination (omega3 ^ 3 + 2) * hc
    | linear_combination (omega3 ^ 5 + omega3 ^ 2 + omega3) * hc + hw
    | linear_combination (omega3 ^ 7 + omega3 ^ 4 + omega3 ^ 2 + omega3) * hc + hw
    | linear_combination (omega3 ^ 9 + omega3 ^ 6 + 2 * omega3 ^ 3 + 2) * hc
/-- Exact cross sum potential on $\mathbf{z}_{\mathrm{syn}}^{(k)}$. -/
theorem spCross_solZSyn {K : Type*} [AddCommGroup K] [DecidableEq K]
    {k : K} (hk : k ≠ -k) (k₁ k₂ k₃ : K) : spCross k₁ k₂ k₃ (solZSyn k) =
      if (k₁ = k ∧ k₂ = k ∧ k₃ = k) ∨ (k₁ = -k ∧ k₂ = -k ∧ k₃ = -k) then 3 else 0 := by
  rw [solZSyn_def, genUSyn_def, genOne_def, map_add, map_add, map_pow,
    spCross_singleFreqGen, spCross_singleFreqGen]
  exact omega3_cubic_sum_cases hk k₁ k₂ k₃
/-- Exact same-bank sum potential on $\mathbf{z}_{\mathrm{syn}}^{(k)}$. -/
theorem spSelf_solZSyn {K : Type*} [AddCommGroup K] [DecidableEq K]
    {k : K} (hk : k ≠ -k) (p : ParamIndex) (k₁ k₂ k₃ : K) : spSelf p k₁ k₂ k₃ (solZSyn k) =
      if (k₁ = k ∧ k₂ = k ∧ k₃ = k) ∨ (k₁ = -k ∧ k₂ = -k ∧ k₃ = -k) then 3 else 0 := by
  rw [solZSyn_def, genUSyn_def, genOne_def, map_add, map_add, map_pow,
    spSelf_singleFreqGen, spSelf_singleFreqGen]
  cases p <;> simp only [paramTriple_a, paramTriple_b, paramTriple_c] <;>
    exact omega3_cubic_sum_cases hk k₁ k₂ k₃
/-- The order-$3$ partial solution $\mathbf{z}_{\mathrm{syn}}^{(k)}$ vanishes on
$R_{\mathrm{c}} \cup R_{\mathrm{n}}$. -/
theorem solZSyn_hasZeroSet_rc_rn {K : Type*} [AddCommGroup K] [DecidableEq K]
    {k : K} (hk : k ≠ -k) : HasZeroSet (solZSyn k) (setRc K ∪ setRn K) := by
  rintro r (⟨k₁, k₂, k₃, hne, rfl⟩ | ⟨p, _, k', k₃, rfl⟩)
  · rw [spCross_solZSyn hk, ite_eq_right_iff]
    rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> exact False.elim (hne ⟨rfl, rfl⟩)
  · rw [spSelf_solZSyn hk, ite_eq_right_iff]
    rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩)
    · exact False.elim (hk (h2.symm.trans (by rw [h1])))
    · exact False.elim (hk ((neg_inj.mp h2).symm.trans h1))
theorem spCross_diag_solZSyn {K : Type*} [AddCommGroup K] [DecidableEq K]
    {k : K} (hk : k ≠ -k) (k' : K) :
    spCross k' k' k' (solZSyn k) = if k' = k ∨ k' = -k then 3 else 0 := by
  rw [spCross_solZSyn hk]; by_cases h : k' = k ∨ k' = -k
  · rcases h with rfl | rfl <;> simp [hk, Ne.symm hk]
  · push Not at h; simp [h.1, h.2]
/-- Diagonal same-bank potentials vanish on $\mathbf{z}_\nu^{(k)}$ for $|\nu| = 1$. -/
theorem spSelf_diag_solZNu_eq_zero {K : Type*} [AddCommGroup K] [DecidableEq K]
    {k : K} (hk : k ≠ -k) {ν : ℂ} (hν : ‖ν‖ = 1)
    {p : ParamIndex} (hp : p ∈ ({ParamIndex.a, ParamIndex.b} : Set ParamIndex)) :
    spSelf p k k k (solZNu k ν) = 0 ∧ spSelf p (-k) (-k) (-k) (solZNu k ν) = 0 := by
  have hν2 : ν ^ 2 * star ν ^ 2 = 1 := by rw [← mul_pow, norm_one_mul_star hν, one_pow]
  rcases hp with rfl | rfl <;> constructor <;>
  · rw [solZNu_def, genUNu_def, genOne_def, map_add, spSelf_singleFreqGen, spSelf_singleFreqGen]
    simp only [sfFactor_self, sfFactor_neg hk, paramTriple_a, paramTriple_b,
      star_neg, star_pow, star_star, star_one]
    linear_combination -hν2
/-- Diagonal cross potentials on $\mathbf{z}_\nu^{(k)}$ equal $2$ for $|\nu| = 1$. -/
theorem spCross_diag_solZNu {K : Type*} [AddCommGroup K] [DecidableEq K]
    {k : K} (hk : k ≠ -k) {ν : ℂ} (hν : ‖ν‖ = 1) :
    spCross k k k (solZNu k ν) = 2 ∧ spCross (-k) (-k) (-k) (solZNu k ν) = 2 := by
  have hν2 : ν ^ 2 * star ν ^ 2 = 1 := by rw [← mul_pow, norm_one_mul_star hν, one_pow]
  constructor <;>
  · rw [solZNu_def, genUNu_def, genOne_def, map_add, spCross_singleFreqGen, spCross_singleFreqGen]
    simp only [sfFactor_self, sfFactor_neg hk, star_neg, star_pow, star_star, star_one]
    linear_combination hν2
/-- The order-$6$ product $\mathbf{z}_{\mathrm{syn}}^{(k)} * \mathbf{z}_\nu^{(k)}$ vanishes on
$R_{\mathrm{c}} \cup R_{\mathrm{n}} \cup R_*$. -/
theorem solZSyn_mul_solZNu_hasZeroSet {K : Type*} [AddCommGroup K] [DecidableEq K]
    {k : K} (hk : k ≠ -k) {ν : ℂ} (hν : ‖ν‖ = 1) :
    HasZeroSet (solZSyn k * solZNu k ν) (setRc K ∪ setRn K ∪ setRstar K) := by
  rintro r (hrc_rn | ⟨p, hp, m, k', k₃, _, rfl⟩)
  · rw [map_mul, solZSyn_hasZeroSet_rc_rn hk r hrc_rn, zero_mul]
  · rw [map_mul]
    by_cases hdiag : (k' = k ∧ m - k' = k ∧ k₃ = k) ∨ (k' = -k ∧ m - k' = -k ∧ k₃ = -k)
    · rcases hdiag with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · rw [h2, h1, h3, (spSelf_diag_solZNu_eq_zero hk hν hp).1, mul_zero]
      · rw [h2, h1, h3, (spSelf_diag_solZNu_eq_zero hk hν hp).2, mul_zero]
    · rw [spSelf_solZSyn hk, ite_eq_right_iff.mpr fun h => False.elim (hdiag h), zero_mul]
/-- Diagonal signal potential on $\mathbf{z}_{\mathrm{syn}}^{(k)} * \mathbf{z}_\nu^{(k)}$. -/
theorem spCross_diag_solZSyn_mul_solZNu {K : Type*} [AddCommGroup K] [DecidableEq K]
    {k : K} (hk : k ≠ -k) {ν : ℂ} (hν : ‖ν‖ = 1) (k' : K) :
    spCross k' k' k' (solZSyn k * solZNu k ν) = if k' = k ∨ k' = -k then 6 else 0 := by
  rw [map_mul, spCross_diag_solZSyn hk k']; have hnu := spCross_diag_solZNu hk hν
  by_cases h1 : k' = k
  · subst h1; simp [hnu.1]; norm_num
  · by_cases h2 : k' = -k
    · subst h2; simp [hnu.2]; norm_num
    · simp [h1, h2]

/-! ### Single-Frequency Zero-Set Criterion and Section 5 Remark Pairings -/

/-- Predicate that all cubic sum potentials of $\mathbf{z}$ vanish outside $\{k, -k\}$. -/
def IsSingleFreqSupported {K : Type*} [Neg K] (k : K) (z : WeightSpace K) : Prop :=
  (∀ k₁ k₂ k₃ : K, (k₁ ≠ k ∧ k₁ ≠ -k) ∨ (k₂ ≠ k ∧ k₂ ≠ -k) ∨ (k₃ ≠ k ∧ k₃ ≠ -k) →
    spCross k₁ k₂ k₃ z = 0) ∧
  (∀ (p : ParamIndex) (k₁ k₂ k₃ : K),
    (k₁ ≠ k ∧ k₁ ≠ -k) ∨ (k₂ ≠ k ∧ k₂ ≠ -k) ∨ (k₃ ≠ k ∧ k₃ ≠ -k) → spSelf p k₁ k₂ k₃ z = 0)
theorem isSingleFreqSupported_singleFreqGen {K : Type*} [AddCommGroup K] [DecidableEq K]
    (k : K) (a b c : ℂ) : IsSingleFreqSupported k (singleFreqGen k a b c) := by
  constructor
  · intro k₁ k₂ k₃ h; rw [spCross_singleFreqGen]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [sfFactor_of_ne h1 h2]
  · intro p k₁ k₂ k₃ h; rw [spSelf_singleFreqGen]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [sfFactor_of_ne h1 h2]
theorem IsSingleFreqSupported.add {K : Type*} [Neg K] {k : K} {z₁ z₂ : WeightSpace K}
    (h₁ : IsSingleFreqSupported k z₁) (h₂ : IsSingleFreqSupported k z₂) :
    IsSingleFreqSupported k (z₁ + z₂) :=
  ⟨fun k₁ k₂ k₃ h => by rw [map_add, h₁.1 k₁ k₂ k₃ h, h₂.1 k₁ k₂ k₃ h, add_zero],
   fun p k₁ k₂ k₃ h => by rw [map_add, h₁.2 p k₁ k₂ k₃ h, h₂.2 p k₁ k₂ k₃ h, add_zero]⟩
theorem IsSingleFreqSupported.mul_left {K : Type*} [Neg K] {k : K} {z₁ : WeightSpace K}
    (z₂ : WeightSpace K) (h₁ : IsSingleFreqSupported k z₁) :
    IsSingleFreqSupported k (z₁ * z₂) :=
  ⟨fun k₁ k₂ k₃ h => by rw [map_mul, h₁.1 k₁ k₂ k₃ h, zero_mul],
   fun p k₁ k₂ k₃ h => by rw [map_mul, h₁.2 p k₁ k₂ k₃ h, zero_mul]⟩
theorem IsSingleFreqSupported.pow_succ {K : Type*} [Neg K] {k : K} {z : WeightSpace K}
    (hz : IsSingleFreqSupported k z) (n : ℕ) : IsSingleFreqSupported k (z ^ (n + 1)) := by
  rw [pow_succ']; exact hz.mul_left (z ^ n)
private theorem hasZeroSet_setRc_of_singleFreq {K : Type*} [AddCommGroup K]
    {k : K} {z : WeightSpace K} (hherm : z.IsHermitian) (hsupp : IsSingleFreqSupported k z)
    (h1 : spCross (-k) k k z = 0) (h2 : spCross k (-k) k z = 0) (h3 : spCross k k (-k) z = 0) :
    HasZeroSet z (setRc K) := by
  have hneg (a b c : K) (h : spCross a b c z = 0) : spCross (-a) (-b) (-c) z = 0 := by
    rw [spCross_neg_of_isHermitian a b c hherm, h, star_zero]
  have h1' : spCross k (-k) (-k) z = 0 := by simpa [neg_neg] using hneg (-k) k k h1
  have h2' : spCross (-k) k (-k) z = 0 := by simpa [neg_neg] using hneg k (-k) k h2
  have h3' : spCross (-k) (-k) k z = 0 := by simpa [neg_neg] using hneg k k (-k) h3
  rintro r ⟨k₁, k₂, k₃, hne, rfl⟩
  by_cases h1k : k₁ = k ∨ k₁ = -k
  · by_cases h2k : k₂ = k ∨ k₂ = -k
    · by_cases h3k : k₃ = k ∨ k₃ = -k
      · rcases h1k with hk1 | hk1 <;> rcases h2k with hk2 | hk2 <;> rcases h3k with hk3 | hk3 <;>
          rw [hk1, hk2, hk3]
        · exact False.elim (hne ⟨hk1.trans hk2.symm, hk2.trans hk3.symm⟩)
        · exact h3
        · exact h2
        · exact h1'
        · exact h1
        · exact h2'
        · exact h3'
        · exact False.elim (hne ⟨hk1.trans hk2.symm, hk2.trans hk3.symm⟩)
      · exact hsupp.1 k₁ k₂ k₃ (Or.inr (Or.inr (not_or.mp h3k)))
    · exact hsupp.1 k₁ k₂ k₃ (Or.inr (Or.inl (not_or.mp h2k)))
  · exact hsupp.1 k₁ k₂ k₃ (Or.inl (not_or.mp h1k))
/-- General single-frequency zero-set reduction: a Hermitian weight supported on $\pm k$ has
$0$-set $R_{\mathrm{c}} \cup R_{\mathrm{n}} \cup R_*$ whenever all nine Table 1 columns at $+k$
vanish. -/
theorem hasZeroSet_rc_rn_rstar_of_singleFreq {K : Type*} [AddCommGroup K]
    {k : K} {z : WeightSpace K} (hherm : z.IsHermitian) (hsupp : IsSingleFreqSupported k z)
    (h1 : spCross (-k) k k z = 0) (h2 : spCross k (-k) k z = 0) (h3 : spCross k k (-k) z = 0)
    (h4 : spSelf .a (-k) k k z = 0) (h5 : spSelf .b (-k) k k z = 0)
    (h6 : spSelf .a k k k z = 0) (h7 : spSelf .b k k k z = 0)
    (h8 : spSelf .a (-k) (-k) k z = 0) (h9 : spSelf .b (-k) (-k) k z = 0) :
    HasZeroSet z (setRc K ∪ setRn K ∪ setRstar K) := by
  have hself_neg (p : ParamIndex) (a b c : K) (h : spSelf p a b c z = 0) :
      spSelf p (-a) (-b) (-c) z = 0 := by
    rw [spSelf_neg_of_isHermitian p a b c hherm, h, star_zero]
  have hself_swap (p : ParamIndex) (a b c : K) : spSelf p b a c z = spSelf p a b c z := by
    induction z using WeightSpace.ind with
    | ofRaw _ w =>
      rw [spSelf_ofRaw_eq, spSelf_ofRaw_eq]; exact Finset.sum_congr rfl fun j _ => by ring
  rintro r ((hrc | ⟨p, hp, k', k₃, rfl⟩) | ⟨p, hp, m, k', k₃, hm, rfl⟩)
  · exact hasZeroSet_setRc_of_singleFreq hherm hsupp h1 h2 h3 r hrc
  · by_cases h' : k' = k ∨ k' = -k
    · by_cases h3k : k₃ = k ∨ k₃ = -k
      · have h45 : spSelf p (-k) k k z = 0 := hp.elim (fun h => h ▸ h4) (fun h => h ▸ h5)
        have h45' : spSelf p k (-k) (-k) z = 0 := by
          simpa [neg_neg] using hself_neg p (-k) k k h45
        rcases h' with hk' | hk' <;> rcases h3k with hk3 | hk3 <;> rw [hk', hk3]
        · rw [hself_swap]; exact h45
        · exact h45'
        · rw [neg_neg]; exact h45
        · rw [neg_neg, hself_swap]; exact h45'
      · exact hsupp.2 p k' (-k') k₃ (Or.inr (Or.inr (not_or.mp h3k)))
    · exact hsupp.2 p k' (-k') k₃ (Or.inl (not_or.mp h'))
  · by_cases h' : k' = k ∨ k' = -k
    · by_cases hm' : m - k' = k ∨ m - k' = -k
      · by_cases h3k : k₃ = k ∨ k₃ = -k
        · have h67 : spSelf p k k k z = 0 := hp.elim (fun h => h ▸ h6) (fun h => h ▸ h7)
          have h89 : spSelf p (-k) (-k) k z = 0 := hp.elim (fun h => h ▸ h8) (fun h => h ▸ h9)
          have h67' : spSelf p (-k) (-k) (-k) z = 0 := hself_neg p k k k h67
          have h89' : spSelf p k k (-k) z = 0 := by
            simpa [neg_neg] using hself_neg p (-k) (-k) k h89
          rcases h' with hk' | hk' <;> rcases hm' with hmk | hmk
          · rw [hmk, hk']; rcases h3k with hk3 | hk3 <;> rw [hk3]; exacts [h67, h89']
          · exact False.elim (hm (by rw [← sub_add_cancel m k', hmk, hk', neg_add_cancel]))
          · exact False.elim (hm (by rw [← sub_add_cancel m k', hmk, hk', add_neg_cancel]))
          · rw [hmk, hk']; rcases h3k with hk3 | hk3 <;> rw [hk3]; exacts [h89, h67']
        · exact hsupp.2 p k' (m - k') k₃ (Or.inr (Or.inr (not_or.mp h3k)))
      · exact hsupp.2 p k' (m - k') k₃ (Or.inr (Or.inl (not_or.mp hm')))
    · exact hsupp.2 p k' (m - k') k₃ (Or.inl (not_or.mp h'))
private theorem table1Eval_poly2 {K : Type*} [AddCommGroup K] [DecidableEq K]
    {k : K} (hk : k ≠ -k) (u : WeightSpace K) {v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉ : ℂ}
    (hu : Table1Eval k u v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉) :
    Table1Eval k (u + genOne k) (v₀ + 1) (v₁ + 1) (v₂ + 1) (v₃ + 1)
      (v₄ + 1) (v₅ + 1) (v₆ + 1) (v₇ + 1) (v₈ + 1) (v₉ + 1) := by
  have h1 := (table1Eval_iff _ _ _ _ _ _ _ _ _ _ _ _).mp (genOne_table1_eval hk)
  have hu' := (table1Eval_iff _ _ _ _ _ _ _ _ _ _ _ _).mp hu
  rw [table1Eval_iff]; simp_all only [map_add, and_self]
private theorem table1Eval_poly3 {K : Type*} [AddCommGroup K] [DecidableEq K]
    {k : K} (hk : k ≠ -k) (u : WeightSpace K) {v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉ : ℂ}
    (hu : Table1Eval k u v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉) :
    Table1Eval k (u ^ 2 + u + genOne k)
      (v₀ ^ 2 + v₀ + 1) (v₁ ^ 2 + v₁ + 1) (v₂ ^ 2 + v₂ + 1) (v₃ ^ 2 + v₃ + 1)
      (v₄ ^ 2 + v₄ + 1) (v₅ ^ 2 + v₅ + 1) (v₆ ^ 2 + v₆ + 1) (v₇ ^ 2 + v₇ + 1)
      (v₈ ^ 2 + v₈ + 1) (v₉ ^ 2 + v₉ + 1) := by
  have h1 := (table1Eval_iff _ _ _ _ _ _ _ _ _ _ _ _).mp (genOne_table1_eval hk)
  have hu' := (table1Eval_iff _ _ _ _ _ _ _ _ _ _ _ _).mp hu
  rw [table1Eval_iff]; simp_all only [map_add, map_pow, and_self]
private theorem table1Eval_poly4 {K : Type*} [AddCommGroup K] [DecidableEq K]
    {k : K} (hk : k ≠ -k) (u : WeightSpace K) {v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉ : ℂ}
    (hu : Table1Eval k u v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉) :
    Table1Eval k (u ^ 3 + u ^ 2 + u + genOne k)
      (v₀ ^ 3 + v₀ ^ 2 + v₀ + 1) (v₁ ^ 3 + v₁ ^ 2 + v₁ + 1) (v₂ ^ 3 + v₂ ^ 2 + v₂ + 1)
      (v₃ ^ 3 + v₃ ^ 2 + v₃ + 1) (v₄ ^ 3 + v₄ ^ 2 + v₄ + 1) (v₅ ^ 3 + v₅ ^ 2 + v₅ + 1)
      (v₆ ^ 3 + v₆ ^ 2 + v₆ + 1) (v₇ ^ 3 + v₇ ^ 2 + v₇ + 1) (v₈ ^ 3 + v₈ ^ 2 + v₈ + 1)
      (v₉ ^ 3 + v₉ ^ 2 + v₉ + 1) := by
  have h1 := (table1Eval_iff _ _ _ _ _ _ _ _ _ _ _ _).mp (genOne_table1_eval hk)
  have hu' := (table1Eval_iff _ _ _ _ _ _ _ _ _ _ _ _).mp hu
  rw [table1Eval_iff]; simp_all only [map_add, map_pow, and_self]
private theorem omega3_quad_zero : omega3 ^ 2 + omega3 + 1 = 0 := by
  linear_combination one_add_omega3_add_omega3_sq
private theorem star_omega3_quad_zero : (star omega3) ^ 2 + star omega3 + 1 = 0 := by
  linear_combination star_omega3_sq + star_omega3 + one_add_omega3_add_omega3_sq
private theorem one_quad_eq_three : (1 : ℂ) ^ 2 + 1 + 1 = 3 := by norm_num
theorem solZUOne_table1_eval {K : Type*} [AddCommGroup K] [DecidableEq K]
    {k : K} (hk : k ≠ -k) : Table1Eval k (solZUOne k) 2 2 2 2 0 0 0 0 0 0 := by
  have h := table1Eval_poly2 hk (genUOne k) (genUOne_table1_eval hk)
  norm_num at h; rwa [solZUOne_def]
theorem solZSyn_table1_eval {K : Type*} [AddCommGroup K] [DecidableEq K]
    {k : K} (hk : k ≠ -k) : Table1Eval k (solZSyn k) 3 0 0 0 0 0 3 3 0 0 := by
  have h := table1Eval_poly3 hk (genUSyn k) (genUSyn_table1_eval hk)
  rw [one_quad_eq_three, omega3_quad_zero, star_omega3_quad_zero] at h; rwa [solZSyn_def]
theorem solZU3c_table1_eval {K : Type*} [AddCommGroup K] [DecidableEq K]
    {k : K} (hk : k ≠ -k) : Table1Eval k (solZU3c k) 3 0 0 3 3 3 0 0 0 0 := by
  have h := table1Eval_poly3 hk (genU3c k) (genU3c_table1_eval hk)
  rw [one_quad_eq_three, omega3_quad_zero, star_omega3_quad_zero] at h; rwa [solZU3c_def]
theorem solZU3a_table1_eval {K : Type*} [AddCommGroup K] [DecidableEq K]
    {k : K} (hk : k ≠ -k) : Table1Eval k (solZU3a k) 3 3 0 0 0 0 0 0 0 3 := by
  have h := table1Eval_poly3 hk (genU3a k) (genU3a_table1_eval hk)
  rw [one_quad_eq_three, omega3_quad_zero, star_omega3_quad_zero] at h; rwa [solZU3a_def]
theorem solZU4c_table1_eval {K : Type*} [AddCommGroup K] [DecidableEq K]
    {k : K} (hk : k ≠ -k) : Table1Eval k (solZU4c k) 2 0 0 2 2 2 0 0 0 0 := by
  have h := table1Eval_poly2 hk (genU4c k) (genU4c_table1_eval hk)
  norm_num at h; rwa [solZU4c_def]
theorem solZU4a_table1_eval {K : Type*} [AddCommGroup K] [DecidableEq K]
    {k : K} (hk : k ≠ -k) : Table1Eval k (solZU4a k) 4 4 0 0 0 0 0 0 0 0 := by
  have h := table1Eval_poly4 hk (genU4a k) (genU4a_table1_eval hk)
  have h1 : (1 : ℂ) ^ 3 + 1 ^ 2 + 1 + 1 = 4 := by norm_num
  have hn1 : (-1 : ℂ) ^ 3 + (-1) ^ 2 + (-1) + 1 = 0 := by norm_num
  have hI : Complex.I ^ 3 + Complex.I ^ 2 + Complex.I + 1 = 0 := by
    linear_combination (Complex.I + 1) * Complex.I_sq
  have hnI : (-Complex.I) ^ 3 + (-Complex.I) ^ 2 + (-Complex.I) + 1 = 0 := by
    linear_combination (-Complex.I + 1) * Complex.I_sq
  rw [h1, hn1, hI, hnI] at h; rwa [solZU4a_def]
private theorem solZNu_pm_I_table1_eval {K : Type*} [AddCommGroup K] [DecidableEq K]
    {k : K} (hk : k ≠ -k) {ν : ℂ} (hν : ν = Complex.I ∨ ν = -Complex.I) :
    Table1Eval k (solZNu k ν) 2 0 0 2 2 2 0 0 0 0 := by
  have hnorm : ‖ν‖ = 1 := by rcases hν with rfl | rfl <;> simp
  have hu := (table1Eval_iff _ _ _ _ _ _ _ _ _ _ _ _).mp (genUNu_table1_eval hk hnorm)
  have h1 := (table1Eval_iff _ _ _ _ _ _ _ _ _ _ _ _).mp (genOne_table1_eval hk)
  have hs2 : star ν ^ 2 = -1 := by rcases hν with rfl | rfl <;> simp
  have h4 : ν ^ 4 = 1 := by
    rcases hν with rfl | rfl <;> linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
  have hs4 : star ν ^ 4 = 1 := by calc star ν ^ 4 = (star ν ^ 2) ^ 2 := by ring
    _ = 1 := by rw [hs2]; norm_num
  rw [solZNu_def, table1Eval_iff]; simp_all only [map_add, and_self]; norm_num
private theorem pairing_of_table1Eval {K : Type*} [AddCommGroup K] {k : K}
    {z₁ z₂ : WeightSpace K} (hh1 : z₁.IsHermitian) (hh2 : z₂.IsHermitian)
    (hs1 : IsSingleFreqSupported k z₁) {a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ : ℂ}
    {b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ : ℂ}
    (hA : Table1Eval k z₁ a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉)
    (hB : Table1Eval k z₂ b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉)
    (h1 : a₁ * b₁ = 0 := by norm_num) (h2 : a₂ * b₂ = 0 := by norm_num)
    (h3 : a₃ * b₃ = 0 := by norm_num) (h4 : a₄ * b₄ = 0 := by norm_num)
    (h5 : a₅ * b₅ = 0 := by norm_num) (h6 : a₆ * b₆ = 0 := by norm_num)
    (h7 : a₇ * b₇ = 0 := by norm_num) (h8 : a₈ * b₈ = 0 := by norm_num)
    (h9 : a₉ * b₉ = 0 := by norm_num) :
    HasZeroSet (z₁ * z₂) (setRc K ∪ setRn K ∪ setRstar K) ∧ spCross k k k (z₁ * z₂) = a₀ * b₀ := by
  have hA' := (table1Eval_iff _ _ _ _ _ _ _ _ _ _ _ _).mp hA
  have hB' := (table1Eval_iff _ _ _ _ _ _ _ _ _ _ _ _).mp hB
  refine ⟨hasZeroSet_rc_rn_rstar_of_singleFreq (hh1.mul hh2) (hs1.mul_left z₂) ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_, by rw [map_mul, hA'.1, hB'.1]⟩ <;> simp only [map_mul] <;>
    [rw [hA'.2.1, hB'.2.1, h1]; rw [hA'.2.2.1, hB'.2.2.1, h2];
     rw [hA'.2.2.2.1, hB'.2.2.2.1, h3]; rw [hA'.2.2.2.2.1, hB'.2.2.2.2.1, h4];
     rw [hA'.2.2.2.2.2.1, hB'.2.2.2.2.2.1, h5]; rw [hA'.2.2.2.2.2.2.1, hB'.2.2.2.2.2.2.1, h6];
     rw [hA'.2.2.2.2.2.2.2.1, hB'.2.2.2.2.2.2.2.1, h7];
     rw [hA'.2.2.2.2.2.2.2.2.1, hB'.2.2.2.2.2.2.2.2.1, h8];
     rw [hA'.2.2.2.2.2.2.2.2.2, hB'.2.2.2.2.2.2.2.2.2, h9]]
private theorem solZSyn_supp {K : Type*} [AddCommGroup K] [DecidableEq K] (k : K) :
    IsSingleFreqSupported k (solZSyn k) :=
  (((isSingleFreqSupported_singleFreqGen k _ _ _).pow_succ 1).add
    (isSingleFreqSupported_singleFreqGen k _ _ _)).add
    (isSingleFreqSupported_singleFreqGen k _ _ _)
private theorem solZNu_supp {K : Type*} [AddCommGroup K] [DecidableEq K] (k : K) (ν : ℂ) :
    IsSingleFreqSupported k (solZNu k ν) :=
  (isSingleFreqSupported_singleFreqGen k _ _ _).add (isSingleFreqSupported_singleFreqGen k _ _ _)
/-- Section 5 Remark pairing: $\mathbf{z}_{\mathrm{syn}}^{(k)} * \mathbf{z}_{3\mathrm{c}}^{(k)}$
vanishes on $R_{\mathrm{c}} \cup R_{\mathrm{n}} \cup R_*$ and has $r_{kkk} = 9$. -/
theorem solZSyn_mul_solZU3c_hasZeroSet {K : Type*} [AddCommGroup K] [DecidableEq K]
    {k : K} (hk : k ≠ -k) :
    HasZeroSet (solZSyn k * solZU3c k) (setRc K ∪ setRn K ∪ setRstar K) ∧
      spCross k k k (solZSyn k * solZU3c k) = 9 := by
  simpa [show (3 : ℂ) * 3 = 9 by norm_num] using
    pairing_of_table1Eval (solZSyn_isHermitian hk) (solZU3c_isHermitian hk) (solZSyn_supp k)
      (solZSyn_table1_eval hk) (solZU3c_table1_eval hk)
/-- Section 5 Remark pairing: $\mathbf{z}_{\mathrm{syn}}^{(k)} * \mathbf{z}_{3\mathrm{a}}^{(k)}$
vanishes on $R_{\mathrm{c}} \cup R_{\mathrm{n}} \cup R_*$ and has $r_{kkk} = 9$. -/
theorem solZSyn_mul_solZU3a_hasZeroSet {K : Type*} [AddCommGroup K] [DecidableEq K]
    {k : K} (hk : k ≠ -k) :
    HasZeroSet (solZSyn k * solZU3a k) (setRc K ∪ setRn K ∪ setRstar K) ∧
      spCross k k k (solZSyn k * solZU3a k) = 9 := by
  simpa [show (3 : ℂ) * 3 = 9 by norm_num] using
    pairing_of_table1Eval (solZSyn_isHermitian hk) (solZU3a_isHermitian hk) (solZSyn_supp k)
      (solZSyn_table1_eval hk) (solZU3a_table1_eval hk)
/-- Section 5 Remark pairing: $\mathbf{z}_{\mathrm{syn}}^{(k)} * \mathbf{z}_{4\mathrm{a}}^{(k)}$
vanishes on $R_{\mathrm{c}} \cup R_{\mathrm{n}} \cup R_*$ and has $r_{kkk} = 12$. -/
theorem solZSyn_mul_solZU4a_hasZeroSet {K : Type*} [AddCommGroup K] [DecidableEq K]
    {k : K} (hk : k ≠ -k) :
    HasZeroSet (solZSyn k * solZU4a k) (setRc K ∪ setRn K ∪ setRstar K) ∧
      spCross k k k (solZSyn k * solZU4a k) = 12 := by
  simpa [show (3 : ℂ) * 4 = 12 by norm_num] using
    pairing_of_table1Eval (solZSyn_isHermitian hk) (solZU4a_isHermitian hk) (solZSyn_supp k)
      (solZSyn_table1_eval hk) (solZU4a_table1_eval hk)
/-- Section 5 Remark pairing: for $\nu = \pm i$, $\mathbf{z}_\nu^{(k)} *
\mathbf{z}_{3\mathrm{a}}^{(k)}$ vanishes on $R_{\mathrm{c}} \cup R_{\mathrm{n}} \cup R_*$ and
has $r_{kkk} = 6$. -/
theorem solZNu_pm_I_mul_solZU3a_hasZeroSet {K : Type*} [AddCommGroup K] [DecidableEq K]
    {k : K} (hk : k ≠ -k) {ν : ℂ} (hν : ν = Complex.I ∨ ν = -Complex.I) :
    HasZeroSet (solZNu k ν * solZU3a k) (setRc K ∪ setRn K ∪ setRstar K) ∧
      spCross k k k (solZNu k ν * solZU3a k) = 6 := by
  simpa [show (2 : ℂ) * 3 = 6 by norm_num] using
    pairing_of_table1Eval (solZNu_isHermitian hk ν) (solZU3a_isHermitian hk) (solZNu_supp k ν)
      (solZNu_pm_I_table1_eval hk hν) (solZU3a_table1_eval hk)
/-- Section 5 Remark pairing: for $\nu = \pm i$, $\mathbf{z}_\nu^{(k)} *
\mathbf{z}_{4\mathrm{a}}^{(k)}$ vanishes on $R_{\mathrm{c}} \cup R_{\mathrm{n}} \cup R_*$ and
has $r_{kkk} = 8$. -/
theorem solZNu_pm_I_mul_solZU4a_hasZeroSet {K : Type*} [AddCommGroup K] [DecidableEq K]
    {k : K} (hk : k ≠ -k) {ν : ℂ} (hν : ν = Complex.I ∨ ν = -Complex.I) :
    HasZeroSet (solZNu k ν * solZU4a k) (setRc K ∪ setRn K ∪ setRstar K) ∧
      spCross k k k (solZNu k ν * solZU4a k) = 8 := by
  simpa [show (2 : ℂ) * 4 = 8 by norm_num] using
    pairing_of_table1Eval (solZNu_isHermitian hk ν) (solZU4a_isHermitian hk) (solZNu_supp k ν)
      (solZNu_pm_I_table1_eval hk hν) (solZU4a_table1_eval hk)

/-- Product of the generators $\mathbf{u}_{3\mathrm{c}}^{(k)}$ and
$\mathbf{u}_{4\mathrm{a}}^{(k)}$ at $k \neq -k$:
`singleFreqGen k omega3 (star omega3 * Complex.I) (-Complex.I)`. -/
theorem genU3c_mul_genU4a_eq {K : Type*} [AddCommGroup K] [DecidableEq K]
    {k : K} (hk : k ≠ -k) :
    genU3c k * genU4a k = singleFreqGen k omega3 (star omega3 * Complex.I) (-Complex.I) := by
  rw [genU3c_def, genU4a_def, singleFreqGen_mul hk, mul_one, one_mul]

/-- Exact Table 1 evaluations of $\mathbf{u}_{3\mathrm{c}}^{(k)} * \mathbf{u}_{4\mathrm{a}}^{(k)}$
at $k \neq -k$ across $r_{kkk}$ and the nine non-diagonal columns. -/
theorem genU3c_mul_genU4a_table1_eval {K : Type*} [AddCommGroup K] [DecidableEq K]
    {k : K} (hk : k ≠ -k) :
    Table1Eval k (genU3c k * genU4a k) 1 omega3 (-star omega3) (-1) (-Complex.I) (-Complex.I)
      (-(star omega3 * Complex.I)) (omega3 * Complex.I)
      (-(omega3 * Complex.I)) (star omega3 * Complex.I) := by
  rw [genU3c_mul_genU4a_eq hk]
  have h := singleFreqGen_table1_eval hk omega3 (star omega3 * Complex.I) (-Complex.I)
  have hw := omega3_mul_star; have hsw := star_omega3_mul
  have hs := star_omega3; have hs2 := star_omega3_sq; have hI2 := Complex.I_sq
  have hIs : star Complex.I = -Complex.I := by simp
  rw [table1Eval_iff]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h.1]; linear_combination (-Complex.I ^ 2) * hw - hI2
  · rw [h.2.1]; linear_combination (-Complex.I ^ 2) * hs2 - omega3 * hI2
  · rw [h.2.2.1, star_mul, star_star, hIs]
    linear_combination (-Complex.I ^ 2) * hs + star omega3 * hI2
  · rw [h.2.2.2.1, star_neg, hIs, neg_neg]
    linear_combination Complex.I ^ 2 * hw + hI2
  · rw [h.2.2.2.2.1]; linear_combination (-Complex.I) * hsw
  · rw [h.2.2.2.2.2.1, star_mul, star_star, hIs]
    linear_combination Complex.I ^ 3 * hw + Complex.I * hI2
  · rw [h.2.2.2.2.2.2.1]; linear_combination Complex.I * hs
  · rw [h.2.2.2.2.2.2.2.1]; linear_combination (-Complex.I ^ 3) * hs2 - omega3 * Complex.I * hI2
  · rw [h.2.2.2.2.2.2.2.2.1]; linear_combination (-Complex.I) * hs2
  · rw [h.2.2.2.2.2.2.2.2.2, star_mul, star_star, hIs]
    linear_combination Complex.I ^ 3 * hs - star omega3 * Complex.I * hI2

/-- Correction to the Section 5 remark (`neurips2025.tex:448` in `arXiv:2410.01779v4`), which
states that $\mathbf{u}_{3\mathrm{c}} * \mathbf{u}_{4\mathrm{a}}$ produces a $10$-th degree
polynomial: on `table1NonDiagSPs k` ($k \neq -k$), `evalOmega` equals all $11$ non-trivial $12$-th
roots of unity ($1 \notin \Omega_R$), giving a polynomial of degree $11$ (order $12$), and on the
$9$ un-conjugated Table 1 columns yields $8$ distinct values. -/
theorem genU3c_mul_genU4a_degree_eleven {K : Type*} [AddCommGroup K] [DecidableEq K]
    {k : K} (hk : k ≠ -k) :
    let R := table1NonDiagSPs k
    let u := genU3c k * genU4a k
    (evalOmega R u).card = 11 ∧ (1 : ℂ) ∉ evalOmega R u ∧
      ({omega3, -star omega3, -1, -Complex.I, -(star omega3 * Complex.I), omega3 * Complex.I,
          -(omega3 * Complex.I), star omega3 * Complex.I} : Finset ℂ).card = 8 ∧
      ∃ c : ℂ → ℂ, (∀ a : ℂ, (c a) ^ 3 = a) ∧
        (polyExpanded (∏ s ∈ evalOmega R u, (Polynomial.X - Polynomial.C s))
          c u (genOne k)).ord = 12 := by
  classical
  intro R u
  let ζ : ℤ → ℂ := fun m => Complex.exp (((m : ℝ) * (Real.pi / 6) : ℝ) * Complex.I)
  have hζ_add (m n : ℤ) : ζ (m + n) = ζ m * ζ n := by
    dsimp [ζ]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hζ_neg (m : ℤ) : star (ζ m) = ζ (-m) := by
    dsimp [ζ]; rw [← Complex.exp_conj]; congr 1
    rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
  have hζ0 : ζ 0 = 1 := by dsimp [ζ]; simp
  have hζ3 : ζ 3 = Complex.I := by
    dsimp [ζ]; rw [show ((3 : ℤ) : ℝ) * (Real.pi / 6) = Real.pi / 2 by push_cast; ring]
    exact Complex.ext (by rw [Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_two]; simp)
      (by rw [Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_two]; simp)
  have hζ4 : ζ 4 = omega3 := by
    dsimp [ζ]; rw [omega3_eq_exp_ofReal]; congr 3; push_cast; ring
  have hζ6 : ζ 6 = -1 := by
    dsimp [ζ]; rw [show ((6 : ℤ) : ℝ) * (Real.pi / 6) = Real.pi by push_cast; ring]
    exact Complex.exp_pi_mul_I
  have hζ12 : ζ 12 = 1 := by
    rw [show (12 : ℤ) = 6 + 6 by norm_num, hζ_add, hζ6]; norm_num
  have hmod (m : ℤ) : ζ (m + 12) = ζ m := by rw [hζ_add, hζ12, mul_one]
  have hneg (m : ℤ) : -(ζ m) = ζ (m + 6) := by rw [hζ_add, hζ6]; ring
  have hζ8 : star omega3 = ζ 8 := by rw [← hζ4, hζ_neg, ← hmod (-4)]; norm_num
  have hζ9 : -Complex.I = ζ 9 := by rw [← hζ3, hneg]; norm_num
  have hζ2 : -star omega3 = ζ 2 := by rw [hζ8, hneg, show (8 + 6 : ℤ) = 2 + 12 by norm_num, hmod]
  have hζ5 : -(star omega3 * Complex.I) = ζ 5 := by
    rw [hζ8, ← hζ3, ← hζ_add, hneg, show (8 + 3 + 6 : ℤ) = 5 + 12 by norm_num, hmod]
  have hζ7 : omega3 * Complex.I = ζ 7 := by rw [← hζ4, ← hζ3, ← hζ_add]; norm_num
  have hζ1 : -(omega3 * Complex.I) = ζ 1 := by
    rw [hζ7, hneg, show (7 + 6 : ℤ) = 1 + 12 by norm_num, hmod]
  have hζ11 : star omega3 * Complex.I = ζ 11 := by rw [hζ8, ← hζ3, ← hζ_add]; norm_num
  have hζ10 : star (-star omega3) = ζ 10 := by rw [hζ2, hζ_neg, ← hmod (-2)]; norm_num
  have hζ_inj : ∀ {a b : ℤ}, 0 ≤ a → a < 12 → 0 ≤ b → b < 12 → ζ a = ζ b → a = b := by
    intro a b ha0 ha12 hb0 hb12 heq
    rcases Complex.exp_eq_exp_iff_exists_int.mp heq with ⟨n, hn⟩
    have him : (a : ℝ) * (Real.pi / 6) = (b : ℝ) * (Real.pi / 6) + (n : ℝ) * (2 * Real.pi) := by
      simpa using congr_arg Complex.im hn
    have hpi := Real.pi_pos
    have ha' : (0 : ℝ) ≤ a ∧ (a : ℝ) < 12 := ⟨by exact_mod_cast ha0, by exact_mod_cast ha12⟩
    have hb' : (0 : ℝ) ≤ b ∧ (b : ℝ) < 12 := ⟨by exact_mod_cast hb0, by exact_mod_cast hb12⟩
    have hn' : (-1 : ℤ) < n ∧ n < 1 := ⟨by exact_mod_cast (by nlinarith : (-1 : ℝ) < n),
      by exact_mod_cast (by nlinarith : (n : ℝ) < 1)⟩
    have hn0 : n = 0 := by omega
    subst hn0; rw [Int.cast_zero, zero_mul, add_zero] at him
    exact_mod_cast mul_right_cancel₀ (div_ne_zero Real.pi_ne_zero (by norm_num)) him
  have ht := (table1Eval_iff _ _ _ _ _ _ _ _ _ _ _ _).mp (genU3c_mul_genU4a_table1_eval hk)
  change spCross k k k u = 1 ∧ spCross (-k) k k u = omega3 ∧
    spCross k (-k) k u = -star omega3 ∧ spCross k k (-k) u = -1 ∧
    spSelf .a (-k) k k u = -Complex.I ∧ spSelf .b (-k) k k u = -Complex.I ∧
    spSelf .a k k k u = -(star omega3 * Complex.I) ∧
    spSelf .b k k k u = omega3 * Complex.I ∧
    spSelf .a (-k) (-k) k u = -(omega3 * Complex.I) ∧
    spSelf .b (-k) (-k) k u = star omega3 * Complex.I at ht
  have hh : u.IsHermitian := (genU3c_isHermitian hk).mul (genU4a_isHermitian hk)
  have hc := fun a b c => spCross_neg_of_isHermitian a b c hh
  have hs := fun p a b c => spSelf_neg_of_isHermitian p a b c hh
  have hc1 : spCross k (-k) (-k) u = ζ 8 := by
    have h := hc (-k) k k; rw [ht.2.1, hζ8] at h; simpa using h
  have hc2 : spCross (-k) k (-k) u = ζ 10 := by
    have h := hc k (-k) k; rw [ht.2.2.1, hζ10] at h; simpa using h
  have hc3 : spCross (-k) (-k) k u = -1 := by
    have h := hc k k (-k); rw [ht.2.2.2.1, star_neg, star_one] at h; simpa using h
  have hs4 : spSelf .a k (-k) (-k) u = ζ 3 := by
    have h := hs .a (-k) k k
    rw [ht.2.2.2.2.1, star_neg, Complex.star_def, Complex.conj_I, neg_neg, ← hζ3] at h
    simpa using h
  have hs5 : spSelf .b k (-k) (-k) u = ζ 3 := by
    have h := hs .b (-k) k k
    rw [ht.2.2.2.2.2.1, star_neg, Complex.star_def, Complex.conj_I, neg_neg, ← hζ3] at h
    simpa using h
  have hs6 : spSelf .a (-k) (-k) (-k) u = ζ 7 := by
    have h := hs .a k k k
    rw [ht.2.2.2.2.2.2.1, hζ5, hζ_neg, ← hmod (-5)] at h; norm_num at h; exact h
  have hs7 : spSelf .b (-k) (-k) (-k) u = ζ 5 := by
    have h := hs .b k k k
    rw [ht.2.2.2.2.2.2.2.1, hζ7, hζ_neg, ← hmod (-7)] at h; norm_num at h; exact h
  have hs8 : spSelf .a k k (-k) u = ζ 11 := by
    have h := hs .a (-k) (-k) k
    rw [ht.2.2.2.2.2.2.2.2.1, hζ1, hζ_neg, ← hmod (-1)] at h; norm_num at h; exact h
  have hs9 : spSelf .b k k (-k) u = ζ 1 := by
    have h := hs .b (-k) (-k) k
    rw [ht.2.2.2.2.2.2.2.2.2, hζ11, hζ_neg, ← hmod (-11)] at h; norm_num at h; exact h
  have hsub1 : ∀ r ∈ R, r u ∈ (Finset.Icc (1 : ℤ) 11).image ζ := fun r hr => by
    dsimp [R, table1NonDiagSPs] at hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Finset.mem_image.mpr ⟨4, by decide, hζ4.trans ht.2.1.symm⟩
    · exact Finset.mem_image.mpr ⟨2, by decide, hζ2.symm.trans ht.2.2.1.symm⟩
    · exact Finset.mem_image.mpr ⟨6, by decide, hζ6.trans ht.2.2.2.1.symm⟩
    · exact Finset.mem_image.mpr ⟨8, by decide, hc1.symm⟩
    · exact Finset.mem_image.mpr ⟨10, by decide, hc2.symm⟩
    · exact Finset.mem_image.mpr ⟨6, by decide, hζ6.trans hc3.symm⟩
    · exact Finset.mem_image.mpr ⟨9, by decide, hζ9.symm.trans ht.2.2.2.2.1.symm⟩
    · exact Finset.mem_image.mpr ⟨9, by decide, hζ9.symm.trans ht.2.2.2.2.2.1.symm⟩
    · exact Finset.mem_image.mpr ⟨3, by decide, hs4.symm⟩
    · exact Finset.mem_image.mpr ⟨3, by decide, hs5.symm⟩
    · exact Finset.mem_image.mpr ⟨5, by decide, hζ5.symm.trans ht.2.2.2.2.2.2.1.symm⟩
    · exact Finset.mem_image.mpr ⟨7, by decide, hζ7.symm.trans ht.2.2.2.2.2.2.2.1.symm⟩
    · exact Finset.mem_image.mpr ⟨7, by decide, hs6.symm⟩
    · exact Finset.mem_image.mpr ⟨5, by decide, hs7.symm⟩
    · exact Finset.mem_image.mpr ⟨1, by decide, hζ1.symm.trans ht.2.2.2.2.2.2.2.2.1.symm⟩
    · exact Finset.mem_image.mpr ⟨11, by decide, hζ11.symm.trans ht.2.2.2.2.2.2.2.2.2.symm⟩
    · exact Finset.mem_image.mpr ⟨11, by decide, hs8.symm⟩
    · exact Finset.mem_image.mpr ⟨1, by decide, hs9.symm⟩
  have heval : evalOmega R u = (Finset.Icc (1 : ℤ) 11).image ζ := by
    refine Finset.Subset.antisymm (Finset.subset_iff.mpr fun x hx => ?_) ?_
    · rcases (mem_evalOmega _ _ _).mp hx with ⟨r, hr, rfl⟩; exact hsub1 r hr
    · rw [Finset.image_subset_iff]; intro m hm; rw [Finset.mem_Icc] at hm
      rw [mem_evalOmega]
      rcases (by omega : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨
          m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨_, by simp [R, table1NonDiagSPs], ht.2.2.2.2.2.2.2.2.1.trans hζ1⟩
      · exact ⟨_, by simp [R, table1NonDiagSPs], ht.2.2.1.trans hζ2⟩
      · exact ⟨_, by simp [R, table1NonDiagSPs], hs4⟩
      · exact ⟨_, by simp [R, table1NonDiagSPs], ht.2.1.trans hζ4.symm⟩
      · exact ⟨_, by simp [R, table1NonDiagSPs], ht.2.2.2.2.2.2.1.trans hζ5⟩
      · exact ⟨_, by simp [R, table1NonDiagSPs], ht.2.2.2.1.trans hζ6.symm⟩
      · exact ⟨_, by simp [R, table1NonDiagSPs], ht.2.2.2.2.2.2.2.1.trans hζ7⟩
      · exact ⟨_, by simp [R, table1NonDiagSPs], hc1⟩
      · exact ⟨_, by simp [R, table1NonDiagSPs], ht.2.2.2.2.1.trans hζ9⟩
      · exact ⟨_, by simp [R, table1NonDiagSPs], hc2⟩
      · exact ⟨_, by simp [R, table1NonDiagSPs], ht.2.2.2.2.2.2.2.2.2.trans hζ11⟩
  have hmem : ∀ {m : ℤ}, m ∈ Finset.Icc (1 : ℤ) 11 → 0 ≤ m ∧ m < 12 := fun hm => by
    rw [Finset.mem_Icc] at hm; omega
  have hcard : (evalOmega R u).card = 11 := by
    rw [heval, Finset.card_image_of_injOn fun a ha b hb h =>
      hζ_inj (hmem ha).1 (hmem ha).2 (hmem hb).1 (hmem hb).2 h]; decide
  have hnot1 : (1 : ℂ) ∉ evalOmega R u := by
    rw [heval, Finset.mem_image]; rintro ⟨m, hm, hm1⟩
    have := hζ_inj (hmem hm).1 (hmem hm).2 (le_refl 0) (by omega) (hm1.trans hζ0.symm)
    linarith [(Finset.mem_Icc.mp hm).1]
  have h9_eq : ({omega3, -star omega3, -1, -Complex.I, -(star omega3 * Complex.I),
      omega3 * Complex.I, -(omega3 * Complex.I), star omega3 * Complex.I} : Finset ℂ) =
      ({1, 2, 4, 5, 6, 7, 9, 11} : Finset ℤ).image ζ := by
    rw [hζ2, hζ9, hζ5, hζ1, hζ7, hζ11, ← hζ4, ← hζ6]
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        first | exact ⟨1, by simp, rfl⟩ | exact ⟨2, by simp, rfl⟩ | exact ⟨4, by simp, rfl⟩ |
          exact ⟨5, by simp, rfl⟩ | exact ⟨6, by simp, rfl⟩ | exact ⟨7, by simp, rfl⟩ |
          exact ⟨9, by simp, rfl⟩ | exact ⟨11, by simp, rfl⟩
    · rintro ⟨a, (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl), rfl⟩ <;> simp
  have hmem9 : ∀ {m : ℤ}, m ∈ ({1, 2, 4, 5, 6, 7, 9, 11} : Finset ℤ) → 0 ≤ m ∧ m < 12 :=
    fun hm => by simp only [Finset.mem_insert, Finset.mem_singleton] at hm; omega
  have hcard9 : ({omega3, -star omega3, -1, -Complex.I, -(star omega3 * Complex.I),
      omega3 * Complex.I, -(omega3 * Complex.I), star omega3 * Complex.I} : Finset ℂ).card = 8 := by
    rw [h9_eq, Finset.card_image_of_injOn fun a ha b hb h =>
      hζ_inj (hmem9 ha).1 (hmem9 ha).2 (hmem9 hb).1 (hmem9 hb).2 h]; decide
  obtain ⟨c, hc_cube⟩ := exists_complex_cube_root
  refine ⟨hcard, hnot1, hcard9, c, hc_cube, ?_⟩
  rw [(polyExpanded_evalOmega R c hc_cube u (genOne k)
    ((WeightSpace.ord_mul _ _).trans (by simp)) (genOne_ord k)).1, hcard]

/-! ### Generalized Order-3 Family $\mathbf{z}_{\mathrm{syn},\alpha\beta}^{(k)}$ (`eq:synab`) -/

/-- When $\alpha = \beta = 1$ and $k \neq -k$, $\mathbf{z}_{\mathrm{syn},1,1}^{(k)} =
\mathbf{z}_{\mathrm{syn}}^{(k)}$. -/
theorem solZSynAB_one_one {K : Type*} [AddCommGroup K] [DecidableEq K]
    {k : K} (hk : k ≠ -k) : solZSynAB k 1 1 = solZSyn k := by
  rw [solZSynAB_def, solZSyn_def, genUSyn_def, pow_two, singleFreqGen_mul hk]
  simp [star_omega3, sq]
private theorem solZSynAB_table1_eval {K : Type*} [AddCommGroup K] [DecidableEq K]
    {k : K} (hk : k ≠ -k) {α β : ℂ} (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1) :
    spCross k k k (solZSynAB k α β) = 3 ∧ spCross k k (-k) (solZSynAB k α β) = 0 ∧
      spSelf .a (-k) k k (solZSynAB k α β) = 0 ∧ spSelf .b (-k) k k (solZSynAB k α β) = 0 ∧
      spCross (-k) k k (solZSynAB k α β) = 1 + omega3 * star α ^ 2 + star omega3 * star β ^ 2 ∧
      spCross k (-k) k (solZSynAB k α β) = 1 + omega3 * α ^ 2 + star omega3 * β ^ 2 := by
  have hαm := norm_one_mul_star hα; have hβm := norm_one_mul_star hβ
  have hw3 := omega3_cubed; have hws3 := star_omega3_cubed
  have hwm := omega3_mul_star; have hsum := one_add_omega3_add_star_omega3
  rw [solZSynAB_def, genOne_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [map_add, spCross_singleFreqGen, spSelf_singleFreqGen, sfFactor_self,
      sfFactor_neg hk, paramTriple_a, paramTriple_b, star_mul, star_star, star_one] <;>
    try linear_combination (star omega3 * β * star β) * hwm + star omega3 * hβm +
      (omega3 * α * star α) * hwm + omega3 * hαm + hsum
  · linear_combination hws3 * (β * star β) + hβm + hw3 * (α * star α) + hαm
  · linear_combination (star omega3 * star β ^ 2) * hwm + (omega3 * star α ^ 2) * hwm
  · linear_combination (star omega3 * β ^ 2) * hwm + (omega3 * α ^ 2) * hwm
private theorem solZSynAB_supp {K : Type*} [AddCommGroup K] [DecidableEq K] (k : K) (α β : ℂ) :
    IsSingleFreqSupported k (solZSynAB k α β) :=
  ((isSingleFreqSupported_singleFreqGen k _ _ _).add
    (isSingleFreqSupported_singleFreqGen k _ _ _)).add
    (isSingleFreqSupported_singleFreqGen k _ _ _)
/-- For unit-modulus $\alpha, \beta$ and $k \neq -k$, the product
$\mathbf{z}_{\mathrm{syn},\alpha\beta}^{(k)} * \mathbf{z}_{\nu=i}^{(k)}$ vanishes on
$R_{\mathrm{c}} \cup R_{\mathrm{n}} \cup R_*$ and evaluates on $r_{k'k'k'}$ to $6$ for
$k' \in \{k, -k\}$ and $0$ otherwise. -/
theorem solZSynAB_mul_solZNu_I_hasZeroSet {K : Type*} [AddCommGroup K] [DecidableEq K]
    {k : K} (hk : k ≠ -k) {α β : ℂ} (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1) :
    HasZeroSet (solZSynAB k α β * solZNu k Complex.I) (setRc K ∪ setRn K ∪ setRstar K) ∧
      ∀ k' : K, spCross k' k' k' (solZSynAB k α β * solZNu k Complex.I) =
        if k' = k ∨ k' = -k then 6 else 0 := by
  have hA := solZSynAB_table1_eval hk hα hβ
  have hB := (table1Eval_iff _ _ _ _ _ _ _ _ _ _ _ _).mp (solZNu_pm_I_table1_eval hk (Or.inl rfl))
  have hsupp := (solZSynAB_supp k α β).mul_left (solZNu k Complex.I)
  have hherm := (solZSynAB_isHermitian hk α β).mul (solZNu_isHermitian hk Complex.I)
  refine ⟨hasZeroSet_rc_rn_rstar_of_singleFreq hherm hsupp
    (by rw [map_mul, hB.2.1, mul_zero]) (by rw [map_mul, hB.2.2.1, mul_zero])
    (by rw [map_mul, hA.2.1, zero_mul]) (by rw [map_mul, hA.2.2.1, zero_mul])
    (by rw [map_mul, hA.2.2.2.1, zero_mul]) (by rw [map_mul, hB.2.2.2.2.2.2.1, mul_zero])
    (by rw [map_mul, hB.2.2.2.2.2.2.2.1, mul_zero])
    (by rw [map_mul, hB.2.2.2.2.2.2.2.2.1, mul_zero])
    (by rw [map_mul, hB.2.2.2.2.2.2.2.2.2, mul_zero]), fun k' => ?_⟩
  refine freq_cases k ?_ ?_ (fun x hx1 hx2 => ?_) k'
  · simp only [true_or, ↓reduceIte, map_mul, hA.1, hB.1]; norm_num
  · simp only [or_true, ↓reduceIte, spCross_neg_of_isHermitian k k k hherm, map_mul, hA.1, hB.1]
    norm_num
  · simp only [hx1, hx2, or_self, ↓reduceIte]; exact hsupp.1 x x x (Or.inl ⟨hx1, hx2⟩)
private theorem unit_sum_omega3_eq_zero_cases {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (h : 1 + omega3 * u + star omega3 * v = 0) :
    (u = 1 ∧ v = 1) ∨ (u = omega3 ∧ v = star omega3) := by
  have hnorm (w u' : ℂ) (hw : ‖w‖ = 1) (hu' : ‖u'‖ = 1) :
      (w * u').re ^ 2 + (w * u').im ^ 2 = 1 := by
    have hns := Complex.normSq_eq_norm_sq (w * u')
    rw [norm_mul, hw, hu', mul_one, one_pow, Complex.normSq_apply] at hns; nlinarith
  have hsq1 := hnorm omega3 u norm_omega3 hu
  have hsq2 := hnorm (star omega3) v norm_star_omega3 hv
  have hre_sum : (omega3 * u).re + (star omega3 * v).re = -1 := by
    have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at this
    linarith
  have him_sum : (omega3 * u).im + (star omega3 * v).im = 0 := by
    have := congrArg Complex.im h
    simp only [Complex.add_im, Complex.one_im, Complex.zero_im] at this
    linarith
  have hre_eq : (omega3 * u).re = -1 / 2 ∧ (star omega3 * v).re = -1 / 2 := by
    have him2 : (omega3 * u).im ^ 2 = (star omega3 * v).im ^ 2 := by
      rw [show (omega3 * u).im = -(star omega3 * v).im by linarith]; ring
    have hfac : ((omega3 * u).re - (star omega3 * v).re) *
        ((omega3 * u).re + (star omega3 * v).re) = 0 := by linarith
    rw [hre_sum] at hfac; constructor <;> linarith
  have him_sq : (omega3 * u).im ^ 2 = (Real.sqrt 3 / 2) ^ 2 := by
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num); nlinarith [hre_eq.1]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp him_sq with him_pos | him_neg
  · left
    have hw1 : omega3 * u = omega3 :=
      Complex.ext (by rw [hre_eq.1, omega3_re]) (by rw [him_pos, omega3_im])
    have hw2 : star omega3 * v = star omega3 :=
      Complex.ext (by rw [hre_eq.2, star_omega3_re]) (by rw [star_omega3_im]; linarith)
    exact ⟨by rw [← one_mul u, ← star_omega3_mul, mul_assoc, hw1, star_omega3_mul],
      by rw [← one_mul v, ← omega3_mul_star, mul_assoc, hw2, omega3_mul_star]⟩
  · right
    have hw1 : omega3 * u = star omega3 :=
      Complex.ext (by rw [hre_eq.1, star_omega3_re]) (by rw [him_neg, star_omega3_im])
    have hw2 : star omega3 * v = omega3 :=
      Complex.ext (by rw [hre_eq.2, omega3_re]) (by rw [omega3_im]; linarith)
    exact ⟨by rw [← one_mul u, ← star_omega3_mul, mul_assoc, hw1, ← sq, star_omega3_sq],
      by rw [← one_mul v, ← omega3_mul_star, mul_assoc, hw2, ← sq, star_omega3]⟩
/-- Characterization from Appendix D.3 Remark: for $k \neq -k$ and $|\alpha| = |\beta| = 1$,
$\mathbf{z}_{\mathrm{syn},\alpha\beta}^{(k)}$ satisfies all constraints in $R_{\mathrm{c}}$ if
and only if $\alpha \in \{1, -1\}$ and $\beta \in \{1, -1\}$. -/
theorem solZSynAB_hasZeroSet_setRc_iff {K : Type*} [AddCommGroup K] [DecidableEq K]
    {k : K} (hk : k ≠ -k) {α β : ℂ} (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1) :
    HasZeroSet (solZSynAB k α β) (setRc K) ↔ (α = 1 ∨ α = -1) ∧ (β = 1 ∨ β = -1) := by
  have hT := solZSynAB_table1_eval hk hα hβ
  constructor
  · intro hrc
    have h1 : 1 + omega3 * star α ^ 2 + star omega3 * star β ^ 2 = 0 := by
      rw [← hT.2.2.2.2.1]; exact hrc (spCross (-k) k k) ⟨-k, k, k, fun h => hk h.1.symm, rfl⟩
    have h2 : 1 + omega3 * α ^ 2 + star omega3 * β ^ 2 = 0 := by
      rw [← hT.2.2.2.2.2]; exact hrc (spCross k (-k) k) ⟨k, -k, k, fun h => hk h.1, rfl⟩
    rcases unit_sum_omega3_eq_zero_cases (by simp [hα]) (by simp [hβ]) h2 with
      ⟨hαsq, hβsq⟩ | ⟨hαsq, _⟩
    · exact ⟨sq_eq_one_iff.mp hαsq, sq_eq_one_iff.mp hβsq⟩
    · exfalso
      have hsα : star α ^ 2 = star omega3 := by rw [← star_pow, hαsq]
      rcases unit_sum_omega3_eq_zero_cases (by simp [hα]) (by simp [hβ]) h1 with
        ⟨hs1, _⟩ | ⟨hs1, _⟩
      · exact omega3_ne_one (by simpa using congrArg star (hsα.symm.trans hs1))
      · have him := congrArg Complex.im (hsα.symm.trans hs1)
        rw [star_omega3_im, omega3_im] at him
        nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  · rintro ⟨hα1, hβ1⟩
    have hα2 : α ^ 2 = 1 := by rcases hα1 with rfl | rfl <;> norm_num
    have hβ2 : β ^ 2 = 1 := by rcases hβ1 with rfl | rfl <;> norm_num
    exact hasZeroSet_setRc_of_singleFreq (solZSynAB_isHermitian hk α β) (solZSynAB_supp k α β)
      (by rw [hT.2.2.2.2.1, ← star_pow, hα2, ← star_pow, hβ2, star_one, mul_one, mul_one]
          exact one_add_omega3_add_star_omega3)
      (by rw [hT.2.2.2.2.2, hα2, hβ2, mul_one, mul_one]; exact one_add_omega3_add_star_omega3)
      hT.2.1

end Papers.arxiv_2410_01779
