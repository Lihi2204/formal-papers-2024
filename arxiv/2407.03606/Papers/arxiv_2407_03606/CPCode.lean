module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samin Riasat, Hessam Mahdavifar, "Decoding
   Analog Subspace Codes: Algorithms for Character-Polynomial Codes", arXiv:2407.03606 (v3),
   https://arxiv.org/abs/2407.03606v3. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ReedSolomon
public import PaperLib.InformationTheory.Coding.SubspaceCode
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Algebra.Polynomial.Inductions
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.Finite.Trace
public import Mathlib.NumberTheory.LegendreSymbol.Complex

import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Character-Polynomial Codes, GRS Subcode Structure, and Minimum Distance

This module formalizes Sections 2.5 and 3.1.1 of Samin Riasat and Hessam Mahdavifar,
*Decoding Analog Subspace Codes: Algorithms for Character-Polynomial Codes* (`arXiv:2407.03606v3`,
lines 220–492).

## Main declarations

* `Papers.arxiv_2407_03606.msgPolySubspace`, `frobeniusProjPoly`, `cpMsgPolySubspace`,
  `mem_cpMsgPolySubspace_iff_exists_sub_expand`, `cpQuotPolySubspace`, `cpMsgEquivQuot`,
  `cpQuotPolySubspace_coe_eq_image_divX`: message polynomial spaces $\mathcal{F}(k, q)$,
  $\mathcal{F}_p(k, q)$, and $\mathcal{F}_p(k, q)'$, equivalence of the Frobenius-projection and
  zero-coefficient presentations, and the division-by-$X$ linear isomorphism.
* `Papers.arxiv_2407_03606.finrank_cpMsgPolySubspace`, `finrank_cpQuotPolySubspace`,
  `natCard_cpMsgPolySubspace`, `natCard_cpQuotPolySubspace`: exact dimensions
  $k - \lfloor k/p \rfloor$ and cardinalities $q^{k - \lfloor k/p \rfloor}$ of the CP message
  spaces.
* `Papers.arxiv_2407_03606.evalPolyLinearMap`, `cpQuotGRSCode`,
  `evalPolyLinearMap_one_eq_grs_divX`, `image_evalPolyLinearMap_one_cpMsg_eq_cpQuotGRSCode`,
  `cpQuotGRSCode_le_grsCode`, `cpQuotGRSCode_eq_grsCode_of_lt`: identification of the unmodulated
  CP code $\mathrm{RS}(\mathcal{F}_p(k, q))$ with the GRS subcode
  $\mathcal{C} = \mathrm{GRS}(\mathcal{F}_p(k, q)') \le \mathrm{GRS}(\mathcal{F}(k - 1, q))$.
* `Papers.arxiv_2407_03606.cpEncode`, `cpCodeSet`, `cpSubspaceEncode`, `cpSubspaceCode`,
  `isConstantDimCode_cpSubspaceCode`, `cpCodeSet_eq_of_ne_one`, `cpSubspaceCode_eq_of_ne_one`:
  one-dimensional complex CP subspace codes and invariance of the codebook under the choice of
  nontrivial additive character $\chi$.
* `Papers.arxiv_2407_03606.injOn_cpEncode_of_card_eq_prime`,
  `ncard_cpCodeSet_of_card_eq_prime`, `not_injOn_cpEncode_gf4`, `ncard_cpCodeSet_gf4_lt`:
  injectivity and cardinality $p^{k - \lfloor k/p \rfloor}$ over prime fields $q = p$, together with
  a counterexample over $\mathbb{F}_4$ ($q = 4, p = 2, n = 3, k = 3$) when $q > p$.
* `Papers.arxiv_2407_03606.le_hammingMinDist_cpQuotGRSCode`,
  `hammingMinDist_cpQuotGRSCode_le`, `hammingMinDist_cpQuotGRSCode_eq_add_iff_isMDS`,
  `hammingMinDist_cpQuotGRSCode_of_lt`, `hammingMinDist_cpQuotGRSCode_of_dvd_of_not_dvd`,
  `cpQuotGRSCode_gf4_k2_counterexample`: Singleton-type bounds, MDS characterization, exact
  minimum-distance criteria for $\mathcal{C} = \mathrm{GRS}(\mathcal{F}_p(k, q)')$, and a
  counterexample over $\mathbb{F}_4$ ($q = 4, p = 2, n = 3, k = 2$) when $p \mid k$ and
  $(k - 1) \mid (q - 1)$.
* `Papers.arxiv_2407_03606.hammingMinDist_cpCodeSet_le_cpQuotGRSCode`,
  `hammingMinDist_cpCodeSet_le`, `hammingMinDist_cpCodeSet_of_card_eq_prime`,
  `cpCodeSet_gf8_k1_counterexample`: minimum-distance bounds for CP codes, MDS optimality over
  prime fields $q = p$, and a counterexample over $\mathbb{F}_8$ ($q = 8, p = 2, n = 7, k = 1 < 2$)
  showing $d_{\min}(\mathrm{CP}) < d_{\min}(\mathcal{C})$ can occur when $q > p$ even with $k < p$.

## Source correspondence

- Specification: `update.tex` (`arXiv:2407.03606v3`), Sections
  2.5 and 3.1.1 (lines 220–492).
- `\label{def:fpkq}`: `msgPolySubspace`, `frobeniusProjPoly`, `cpMsgPolySubspace`,
  `mem_cpMsgPolySubspace_iff_exists_sub_expand`, `cpQuotPolySubspace`, `cpMsgEquivQuot`,
  `cpQuotPolySubspace_coe_eq_image_divX`.
- `\label{def:cp}` and `\eqref{eq:CPsize}`: `cpEncode`, `cpCodeSet`, `cpSubspaceCode`,
  `isConstantDimCode_cpSubspaceCode`, `cpCodeSet_eq_of_ne_one`,
  `finrank_cpMsgPolySubspace`, `finrank_cpQuotPolySubspace`,
  `natCard_cpMsgPolySubspace`, `natCard_cpQuotPolySubspace`,
  `injOn_cpEncode_of_card_eq_prime`, `ncard_cpCodeSet_of_card_eq_prime`.
- `\label{def:rs}` and `\label{def:grs}`: `evalPolyLinearMap`,
  `map_degreeLT_evalPolyLinearMap_one_eq_reedSolomonCode`,
  `map_degreeLT_evalPolyLinearMap_eq_grsCode`, `cpQuotGRSCode`,
  `evalPolyLinearMap_one_eq_grs_divX`, `image_evalPolyLinearMap_one_cpMsg_eq_cpQuotGRSCode`,
  `cpQuotGRSCode_le_grsCode`, `cpQuotGRSCode_eq_grsCode_of_lt`.
- `\label{thm:GRSdmin}`: `le_hammingMinDist_cpQuotGRSCode`,
  `hammingMinDist_cpQuotGRSCode_le`, `hammingMinDist_cpQuotGRSCode_eq_add_iff_isMDS`,
  `hammingMinDist_cpQuotGRSCode_of_lt`, `hammingMinDist_cpQuotGRSCode_of_dvd_of_not_dvd`.
- `\label{thm:CPdmin}`: `hammingMinDist_cpCodeSet_le_cpQuotGRSCode`,
  `hammingMinDist_cpCodeSet_le`, `hammingMinDist_cpCodeSet_of_card_eq_prime`.

## Formalization Notes

1. In `\eqref{eq:CPsize}` (`arXiv:2407.03606v3`, line 268), the identity
   $|\mathrm{CP}| = |\mathcal{F}_p(k, q)| = q^{k - \lfloor k/p \rfloor}$ requires the CP encoding
   map $f \mapsto \mathrm{CP}(f)$ to be injective on $\mathcal{F}_p(k, q)$. This holds over prime
   fields $q = p$ (`injOn_cpEncode_of_card_eq_prime`, `ncard_cpCodeSet_of_card_eq_prime`), but
   fails over non-prime fields $q > p$: over $\mathbb{F}_4$ with $p = 2, n = 3, k = 3$, the nonzero
   polynomial $X^3 \in \mathcal{F}_2(3, 4)$ collides with $0$ under the trace character
   (`not_injOn_cpEncode_gf4`), and $|\mathrm{CP}| < 4^{3 - \lfloor 3/2 \rfloor}$ for every
   nontrivial additive character (`ncard_cpCodeSet_gf4_lt`).
2. In `\label{thm:GRSdmin}` (`arXiv:2407.03606v3`, lines 379 and 412), the equality
   $d_{\min}(\mathcal{C}) = d$ when $(k - 1) \mid (q - 1)$ uses
   $X^{k - 1} - 1 \in \mathcal{F}_p(k, q)'$, which holds if and only if $p \nmid k$
   (`hammingMinDist_cpQuotGRSCode_of_dvd_of_not_dvd`). When $p \mid k$ and $(k - 1) \mid (q - 1)$,
   $X^{k - 1} - 1 \notin \mathcal{F}_p(k, q)'$ and $d_{\min}(\mathcal{C})$ can strictly exceed $d$:
   for $q = 4, p = 2, n = 3, k = 2$, we have $(k - 1) \mid (q - 1)$ ($1 \mid 3$) and $d = 2$, yet
   $d_{\min}(\mathcal{C}) = 3$ (`cpQuotGRSCode_gf4_k2_counterexample`).
3. In `\label{thm:CPdmin}` (`arXiv:2407.03606v3`, lines 476 and 489), the claims
   $d_{\min}(\mathrm{CP}) = d_{\min}(\mathcal{C})$ and that $\mathrm{CP}$ is MDS when $k < p$ hold
   over prime fields $q = p$ (`hammingMinDist_cpCodeSet_of_card_eq_prime`), but fail when $q > p$
   even if $k < p$: for $q = 8, p = 2, n = 7, k = 1 < 2$, we have $d = 7$ and
   $d_{\min}(\mathcal{C}) = 7$, yet $d_{\min}(\mathrm{CP}) = 4 < 7$
   (`cpCodeSet_gf8_k1_counterexample`).
-/

@[expose] public section

open Polynomial
open scoped Pointwise

namespace Papers.arxiv_2407_03606

noncomputable section

/-! ### 1. Message Polynomial Spaces and Dimensions -/

section MessageSpaces

/-- The message space $\mathcal{F}(k, q) = \{f \in F[X] : \deg(f) \le k\}$ of polynomials over $F$
of degree at most $k$, formalized as `Polynomial.degreeLT F (k + 1)`. -/
def msgPolySubspace (F : Type*) [Field F] (k : ℕ) : Submodule F F[X] :=
  Polynomial.degreeLT F (k + 1)

/-- Defining equation for `msgPolySubspace`. -/
theorem msgPolySubspace_def (F : Type*) [Field F] (k : ℕ) :
    msgPolySubspace F k = Polynomial.degreeLT F (k + 1) := (rfl)

/-- Membership in `msgPolySubspace F k` in terms of `Polynomial.degreeLT`. -/
@[simp, grind =]
theorem mem_msgPolySubspace {F : Type*} [Field F] {k : ℕ} {f : F[X]} :
    f ∈ msgPolySubspace F k ↔ f.degree < ↑(k + 1) := Polynomial.mem_degreeLT

/-- Membership in `msgPolySubspace F k` is equivalent to `f.degree ≤ k`. -/
theorem mem_msgPolySubspace_iff_degree_le {F : Type*} [Field F] {k : ℕ} {f : F[X]} :
    f ∈ msgPolySubspace F k ↔ f.degree ≤ k := by
  rw [msgPolySubspace_def, Polynomial.degreeLT_succ_eq_degreeLE, Polynomial.mem_degreeLE]

/-- Dimension of `msgPolySubspace F k` over `F`. -/
@[simp]
theorem finrank_msgPolySubspace (F : Type*) [Field F] (k : ℕ) :
    Module.finrank F (msgPolySubspace F k) = k + 1 := by
  rw [msgPolySubspace_def, (Polynomial.degreeLTEquiv F (k + 1)).finrank_eq, Module.finrank_fin_fun]

/-- Cardinality of `msgPolySubspace F k` over a finite field `F`. -/
theorem natCard_msgPolySubspace (F : Type*) [Field F] [Fintype F] (k : ℕ) :
    Nat.card (msgPolySubspace F k) = Fintype.card F ^ (k + 1) := by
  rw [msgPolySubspace_def, Nat.card_congr (Polynomial.degreeLTEquiv F (k + 1)).toEquiv,
    Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card]

/-- The $p$-subsampled polynomial $f^{(p)}(X) = \sum_{0 \le j \le k / p} f_{j p} X^j$. -/
def frobeniusProjPoly (p k : ℕ) {F : Type*} [Semiring F] (f : F[X]) : F[X] :=
  ∑ j ∈ Finset.range (k / p + 1), Polynomial.C (f.coeff (j * p)) * Polynomial.X ^ j

/-- Defining sum formula for `frobeniusProjPoly`. -/
theorem frobeniusProjPoly_def (p k : ℕ) {F : Type*} [Semiring F] (f : F[X]) :
    frobeniusProjPoly p k f =
      ∑ j ∈ Finset.range (k / p + 1), Polynomial.C (f.coeff (j * p)) * Polynomial.X ^ j := (rfl)

/-- Coefficient formula for `frobeniusProjPoly p k f`. -/
@[simp, grind =]
theorem coeff_frobeniusProjPoly (p k : ℕ) {F : Type*} [Semiring F] (f : F[X]) (j : ℕ) :
    (frobeniusProjPoly p k f).coeff j = if j < k / p + 1 then f.coeff (j * p) else 0 := by
  rw [frobeniusProjPoly_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with hj
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj; exact ite_eq_right (Ne.symm hbj)
    · intro hmem; exact absurd (Finset.mem_range.mpr hj) hmem
  · refine Finset.sum_eq_zero fun b hb ↦ ?_
    have hbj : j ≠ b := by have := Finset.mem_range.mp hb; omega
    exact ite_eq_right hbj

/-- If `f` vanishes at every index divisible by `p`, then `frobeniusProjPoly p k f = 0`. -/
theorem frobeniusProjPoly_eq_zero_of_forall_coeff {p k : ℕ} {F : Type*} [Semiring F] {f : F[X]}
    (hf : ∀ j : ℕ, f.coeff (j * p) = 0) : frobeniusProjPoly p k f = 0 := by
  ext j; rw [coeff_frobeniusProjPoly, Polynomial.coeff_zero]; split_ifs; exacts [hf j, rfl]

/-- The CP message polynomial subspace
$\mathcal{F}_p(k, q) = \{f \in \mathcal{F}(k, q) : \forall j \ge 0,\; f_{j p} = 0\}$. -/
def cpMsgPolySubspace (F : Type*) [Field F] (p k : ℕ) : Submodule F F[X] where
  carrier := {f ∈ msgPolySubspace F k | ∀ j : ℕ, f.coeff (j * p) = 0}
  zero_mem' := ⟨Submodule.zero_mem _, fun _ ↦ Polynomial.coeff_zero _⟩
  add_mem' {f g} hf hg :=
    ⟨Submodule.add_mem _ hf.1 hg.1, fun j ↦ by rw [Polynomial.coeff_add, hf.2 j, hg.2 j, add_zero]⟩
  smul_mem' c {f} hf :=
    ⟨Submodule.smul_mem _ c hf.1,
      fun j ↦ by rw [AddMonoidAlgebra.coeff_smul_apply, hf.2 j, smul_zero]⟩

/-- Membership characterization of `cpMsgPolySubspace F p k`. -/
@[simp, grind =]
theorem mem_cpMsgPolySubspace {F : Type*} [Field F] {p k : ℕ} {f : F[X]} :
    f ∈ cpMsgPolySubspace F p k ↔ f ∈ msgPolySubspace F k ∧ ∀ j : ℕ, f.coeff (j * p) = 0 :=
  Iff.rfl

/-- `cpMsgPolySubspace F p k` is a submodule of `msgPolySubspace F k`. -/
theorem cpMsgPolySubspace_le_msgPolySubspace (F : Type*) [Field F] (p k : ℕ) :
    cpMsgPolySubspace F p k ≤ msgPolySubspace F k :=
  fun _ hf ↦ hf.1

/-- Every polynomial in `cpMsgPolySubspace F p k` has zero constant term. -/
theorem coeff_zero_of_mem_cpMsgPolySubspace {F : Type*} [Field F] {p k : ℕ} {f : F[X]}
    (hf : f ∈ cpMsgPolySubspace F p k) : f.coeff 0 = 0 := by
  simpa using hf.2 0

/-- Equivalence between the zero-coefficient presentation of `cpMsgPolySubspace F p k` and the
Frobenius-projection presentation $\{f(X) - f^{(p)}(X^p) : f \in \mathcal{F}(k, q)\}$ for `0 < p`.
-/
theorem mem_cpMsgPolySubspace_iff_exists_sub_expand (F : Type*) [Field F] {p : ℕ}
    (hp : 0 < p) (k : ℕ) :
    (cpMsgPolySubspace F p k : Set F[X]) =
      {f - Polynomial.expand F p (frobeniusProjPoly p k f) | f ∈ msgPolySubspace F k} := by
  ext g
  simp only [SetLike.mem_coe, Set.mem_ofPred_eq]
  constructor
  · intro hg
    refine ⟨g, hg.1, ?_⟩
    rw [frobeniusProjPoly_eq_zero_of_forall_coeff hg.2, map_zero, sub_zero]
  · rintro ⟨f, hf, rfl⟩
    refine ⟨?_, ?_⟩
    · refine Submodule.sub_mem _ hf ?_
      rw [msgPolySubspace_def, Polynomial.mem_degreeLT]
      by_cases hq0 : frobeniusProjPoly p k f = 0
      · rw [hq0, map_zero, Polynomial.degree_zero]; exact WithBot.bot_lt_coe (k + 1)
      · have hexp0 : Polynomial.expand F p (frobeniusProjPoly p k f) ≠ 0 :=
          (Polynomial.expand_ne_zero hp).mpr hq0
        rw [Polynomial.degree_eq_natDegree hexp0, Polynomial.natDegree_expand]
        have hq_lt : (frobeniusProjPoly p k f).degree < ↑(k / p + 1) :=
          (Polynomial.degree_lt_iff_coeff_zero _ _).mpr fun n hn ↦ by
            rw [coeff_frobeniusProjPoly, ite_eq_right (by omega)]
        have hq_nat : (frobeniusProjPoly p k f).natDegree ≤ k / p := by
          have := (Polynomial.natDegree_lt_iff_degree_lt hq0).mpr hq_lt; omega
        have hmul : (frobeniusProjPoly p k f).natDegree * p ≤ k :=
          (Nat.mul_le_mul_right p hq_nat).trans (Nat.div_mul_le_self k p)
        exact Nat.cast_lt.mpr (by omega)
    · intro j
      rw [Polynomial.coeff_sub, Polynomial.coeff_expand_mul hp, coeff_frobeniusProjPoly]
      split_ifs with hj
      · exact sub_self _
      · have hk_lt : k < j * p :=
          ((Nat.lt_mul_div_succ k hp).trans_le
            (Nat.mul_le_mul_left p (show k / p + 1 ≤ j by omega))).trans_eq (mul_comm p j)
        have hf0 : f.coeff (j * p) = 0 :=
          (Polynomial.degree_lt_iff_coeff_zero f (k + 1)).mp
            (Polynomial.mem_degreeLT.mp hf) (j * p) (by omega)
        rw [hf0, sub_zero]

/-- The divided message polynomial subspace
$\mathcal{F}_p(k, q)' = \{g \in \mathcal{F}(k - 1, q) : \forall j \ge 0,\; g_{(j + 1) p - 1} = 0\}$.
-/
def cpQuotPolySubspace (F : Type*) [Field F] (p k : ℕ) : Submodule F F[X] where
  carrier := {g ∈ Polynomial.degreeLT F k | ∀ j : ℕ, g.coeff ((j + 1) * p - 1) = 0}
  zero_mem' := ⟨Submodule.zero_mem _, fun _ ↦ Polynomial.coeff_zero _⟩
  add_mem' {f g} hf hg :=
    ⟨Submodule.add_mem _ hf.1 hg.1,
      fun j ↦ by rw [Polynomial.coeff_add, hf.2 j, hg.2 j, add_zero]⟩
  smul_mem' c {f} hf :=
    ⟨Submodule.smul_mem _ c hf.1,
      fun j ↦ by rw [AddMonoidAlgebra.coeff_smul_apply, hf.2 j, smul_zero]⟩

/-- Membership characterization of `cpQuotPolySubspace F p k`. -/
@[simp, grind =]
theorem mem_cpQuotPolySubspace {F : Type*} [Field F] {p k : ℕ} {g : F[X]} :
    g ∈ cpQuotPolySubspace F p k ↔
      g ∈ Polynomial.degreeLT F k ∧ ∀ j : ℕ, g.coeff ((j + 1) * p - 1) = 0 :=
  Iff.rfl

/-- `cpQuotPolySubspace F p k` is a submodule of `Polynomial.degreeLT F k`. -/
theorem cpQuotPolySubspace_le_degreeLT (F : Type*) [Field F] (p k : ℕ) :
    cpQuotPolySubspace F p k ≤ Polynomial.degreeLT F k :=
  fun _ hg ↦ hg.1

/-- When `k < p`, every polynomial of degree `< k` satisfies the vanishing-coefficient condition
of `cpQuotPolySubspace F p k`, so `cpQuotPolySubspace F p k = Polynomial.degreeLT F k`. -/
theorem cpQuotPolySubspace_eq_degreeLT_of_lt (F : Type*) [Field F] {p k : ℕ} (hk : k < p) :
    cpQuotPolySubspace F p k = Polynomial.degreeLT F k := by
  refine le_antisymm (cpQuotPolySubspace_le_degreeLT F p k) fun g hg ↦ ⟨hg, fun j ↦ ?_⟩
  have hlt : k ≤ (j + 1) * p - 1 := by
    have hp1 : p ≤ (j + 1) * p := Nat.le_mul_of_pos_left p (Nat.succ_pos j)
    omega
  exact (Polynomial.degree_lt_iff_coeff_zero g k).mp
    (Polynomial.mem_degreeLT.mp hg) ((j + 1) * p - 1) hlt

/-- Dividing a polynomial in `cpMsgPolySubspace F p k` by `X` yields an element of
`cpQuotPolySubspace F p k` whenever `0 < p`. -/
theorem divX_mem_cpQuotPolySubspace {F : Type*} [Field F] {p k : ℕ} (hp : 0 < p) {f : F[X]}
    (hf : f ∈ cpMsgPolySubspace F p k) : Polynomial.divX f ∈ cpQuotPolySubspace F p k := by
  refine ⟨?_, ?_⟩
  · rw [Polynomial.mem_degreeLT]
    by_cases hf0 : f = 0
    · rw [hf0, Polynomial.divX_zero, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe k
    · have hf_deg : f.natDegree < k + 1 :=
        (Polynomial.natDegree_lt_iff_degree_lt hf0).mpr (Polynomial.mem_degreeLT.mp hf.1)
      have hf_pos : 1 ≤ f.natDegree := by
        by_contra h0
        have hc := Polynomial.eq_C_of_natDegree_eq_zero (show f.natDegree = 0 by omega)
        rw [coeff_zero_of_mem_cpMsgPolySubspace hf, map_zero] at hc
        exact hf0 hc
      refine Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.mpr ?_)
      rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one]
      omega
  · intro j
    rw [Polynomial.coeff_divX, Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos j) hp)]
    exact hf.2 (j + 1)

/-- Multiplying a polynomial in `cpQuotPolySubspace F p k` by `X` yields an element of
`cpMsgPolySubspace F p k` whenever `0 < p`. -/
theorem X_mul_mem_cpMsgPolySubspace {F : Type*} [Field F] {p k : ℕ} (hp : 0 < p) {g : F[X]}
    (hg : g ∈ cpQuotPolySubspace F p k) : Polynomial.X * g ∈ cpMsgPolySubspace F p k := by
  refine ⟨?_, ?_⟩
  · rw [msgPolySubspace_def, Polynomial.mem_degreeLT]
    by_cases hg0 : g = 0
    · rw [hg0, mul_zero, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe (k + 1)
    · have hg_deg : g.natDegree < k :=
        (Polynomial.natDegree_lt_iff_degree_lt hg0).mpr (Polynomial.mem_degreeLT.mp hg.1)
      refine Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.mpr ?_)
      have hmul : (Polynomial.X * g).natDegree ≤ Polynomial.X.natDegree + g.natDegree :=
        Polynomial.natDegree_mul_le
      rw [Polynomial.natDegree_X] at hmul
      omega
  · intro j
    rcases j with _ | j
    · simp
    · have h1 : 1 ≤ (j + 1) * p := Nat.mul_pos (Nat.succ_pos j) hp
      conv_lhs => rw [← Nat.sub_add_cancel h1]
      rw [Polynomial.coeff_X_mul]
      exact hg.2 j

/-- Explicit $F$-linear isomorphism `cpMsgPolySubspace F p k ≃ₗ[F] cpQuotPolySubspace F p k`
sending $f \mapsto f(X) / X$ with inverse $g \mapsto X g(X)$. -/
def cpMsgEquivQuot (F : Type*) [Field F] {p : ℕ} (hp : 0 < p) (k : ℕ) :
    cpMsgPolySubspace F p k ≃ₗ[F] cpQuotPolySubspace F p k where
  toFun f := ⟨Polynomial.divX f.1, divX_mem_cpQuotPolySubspace hp f.2⟩
  invFun g := ⟨Polynomial.X * g.1, X_mul_mem_cpMsgPolySubspace hp g.2⟩
  map_add' _ _ := by ext1; exact Polynomial.divX_add
  map_smul' c f := by
    ext1; change Polynomial.divX (c • f.1) = c • Polynomial.divX f.1
    rw [Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul, Polynomial.divX_C_mul]
  left_inv f := by
    ext1; dsimp only
    have hf0 : f.1.coeff 0 = 0 := coeff_zero_of_mem_cpMsgPolySubspace f.2
    simpa [hf0] using Polynomial.X_mul_divX_add f.1
  right_inv g := by
    ext1; dsimp only; ext n; rw [Polynomial.coeff_divX, Polynomial.coeff_X_mul]

/-- Application formula for `cpMsgEquivQuot`. -/
@[simp, grind =]
theorem cpMsgEquivQuot_apply (F : Type*) [Field F] {p : ℕ} (hp : 0 < p) (k : ℕ)
    (f : cpMsgPolySubspace F p k) :
    (cpMsgEquivQuot F hp k f : F[X]) = Polynomial.divX f.1 := (rfl)

/-- Inverse application formula for `cpMsgEquivQuot`. -/
@[simp, grind =]
theorem cpMsgEquivQuot_symm_apply (F : Type*) [Field F] {p : ℕ} (hp : 0 < p) (k : ℕ)
    (g : cpQuotPolySubspace F p k) :
    ((cpMsgEquivQuot F hp k).symm g : F[X]) = Polynomial.X * g.1 := (rfl)

/-- Set-level image identity $\mathcal{F}_p(k, q)' = \{f(X) / X : f \in \mathcal{F}_p(k, q)\}$
for `0 < p`. -/
theorem cpQuotPolySubspace_coe_eq_image_divX (F : Type*) [Field F] {p : ℕ} (hp : 0 < p) (k : ℕ) :
    (cpQuotPolySubspace F p k : Set F[X]) =
      Polynomial.divX '' (cpMsgPolySubspace F p k : Set F[X]) := by
  ext g; simp only [SetLike.mem_coe, Set.mem_image]
  constructor
  · intro hg
    refine ⟨Polynomial.X * g, X_mul_mem_cpMsgPolySubspace hp hg, ?_⟩
    ext n; rw [Polynomial.coeff_divX, Polynomial.coeff_X_mul]
  · rintro ⟨f, hf, rfl⟩; exact divX_mem_cpQuotPolySubspace hp hf

private def cpMsgEquivFun (F : Type*) [Field F] (p k : ℕ) :
    cpMsgPolySubspace F p k ≃ₗ[F] ({i : Fin (k + 1) // ¬ p ∣ i.1} → F) := by
  classical
  let e := Polynomial.degreeLTEquiv F (k + 1)
  exact
    { toFun := fun f i ↦ e ⟨f.1, f.2.1⟩ i.1
      invFun := fun c ↦
        ⟨(e.symm (fun i ↦ if h : ¬ p ∣ i.1 then c ⟨i, h⟩ else 0)).1,
          ⟨(e.symm (fun i ↦ if h : ¬ p ∣ i.1 then c ⟨i, h⟩ else 0)).2, fun j ↦ by
            by_cases hj : j * p < k + 1
            · have hcoeff := congrFun (e.apply_symm_apply
                (fun i : Fin (k + 1) ↦ if h : ¬ p ∣ i.1 then c ⟨i, h⟩ else 0)) ⟨j * p, hj⟩
              have hdvd : p ∣ j * p := dvd_mul_left p j
              change (e (e.symm _)) ⟨j * p, hj⟩ = 0
              rw [hcoeff, dite_eq_right (fun h ↦ absurd hdvd h)]
            · exact (Polynomial.degree_lt_iff_coeff_zero _ (k + 1)).mp
                (Polynomial.mem_degreeLT.mp (e.symm _).2) (j * p) (by omega)⟩⟩
      map_add' := fun _ _ ↦ by ext i; simp [e, Polynomial.degreeLTEquiv]
      map_smul' := fun _ _ ↦ by ext i; simp [e, Polynomial.degreeLTEquiv]
      left_inv := fun f ↦ by
        ext1; dsimp only
        have hfun : (fun i : Fin (k + 1) ↦ if h : ¬ p ∣ i.1 then e ⟨f.1, f.2.1⟩ i else 0) =
            e ⟨f.1, f.2.1⟩ := by
          ext i; by_cases h : p ∣ i.1
          · rw [dite_eq_right (fun hn ↦ absurd h hn)]
            obtain ⟨j, hj⟩ := h
            exact (by rw [hj, mul_comm]; exact f.2.2 j : f.1.coeff i.1 = 0).symm
          · exact dite_eq_left h
        exact congrArg Subtype.val ((congrArg e.symm hfun).trans (e.symm_apply_apply ⟨f.1, f.2.1⟩))
      right_inv := fun c ↦ by
        ext ⟨i, hi⟩
        have hcoeff := congrFun (e.apply_symm_apply
          (fun j : Fin (k + 1) ↦ if h : ¬ p ∣ j.1 then c ⟨j, h⟩ else 0)) i
        simpa [e, Polynomial.degreeLTEquiv, hi] using hcoeff }

private lemma card_subtype_not_dvd (k : ℕ) {p : ℕ} (hp : 0 < p) :
    Fintype.card {i : Fin (k + 1) // ¬ p ∣ i.1} = k - k / p := by
  classical
  have hmul_equiv : {i : Fin (k + 1) // p ∣ i.1} ≃ Fin (k / p + 1) :=
    { toFun := fun i ↦ ⟨i.1.1 / p, Nat.div_lt_of_lt_mul (by
        have := i.1.2; have hdiv := Nat.lt_mul_div_succ k hp; omega)⟩
      invFun := fun j ↦ ⟨⟨j.1 * p, by
        have hmul := Nat.mul_le_mul_right p (Nat.lt_succ_iff.mp j.2)
        have hdiv := Nat.div_mul_le_self k p; omega⟩, dvd_mul_left p j.1⟩
      left_inv := fun ⟨⟨i, hi⟩, hdvd⟩ ↦ by ext; exact Nat.div_mul_cancel hdvd
      right_inv := fun ⟨j, hj⟩ ↦ by ext; exact Nat.mul_div_cancel j hp }
  have hcard_sum := Fintype.card_subtype_compl (fun i : Fin (k + 1) ↦ p ∣ i.1)
  rw [Fintype.card_fin, Fintype.card_congr hmul_equiv, Fintype.card_fin] at hcard_sum
  have hkp : k / p ≤ k := Nat.div_le_self k p; omega

/-- Exact dimension $\dim_F \mathcal{F}_p(k, q) = k - \lfloor k / p \rfloor$ for `0 < p`. -/
@[simp]
theorem finrank_cpMsgPolySubspace (F : Type*) [Field F] {p : ℕ} (hp : 0 < p) (k : ℕ) :
    Module.finrank F (cpMsgPolySubspace F p k) = k - k / p := by
  rw [(cpMsgEquivFun F p k).finrank_eq, Module.finrank_fintype_fun_eq_card,
    card_subtype_not_dvd k hp]

/-- Exact dimension $\dim_F \mathcal{F}_p(k, q)' = k - \lfloor k / p \rfloor$ for `0 < p`. -/
@[simp]
theorem finrank_cpQuotPolySubspace (F : Type*) [Field F] {p : ℕ} (hp : 0 < p) (k : ℕ) :
    Module.finrank F (cpQuotPolySubspace F p k) = k - k / p := by
  rw [← (cpMsgEquivQuot F hp k).finrank_eq, finrank_cpMsgPolySubspace F hp k]

/-- Exact cardinality $|\mathcal{F}_p(k, q)| = q^{k - \lfloor k / p \rfloor}$ over a finite field
`F` for `0 < p`. -/
theorem natCard_cpMsgPolySubspace (F : Type*) [Field F] [Fintype F] {p : ℕ} (hp : 0 < p) (k : ℕ) :
    Nat.card (cpMsgPolySubspace F p k) = Fintype.card F ^ (k - k / p) := by
  rw [Nat.card_congr (cpMsgEquivFun F p k).toEquiv, Nat.card_fun, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, card_subtype_not_dvd k hp]

/-- Exact cardinality $|\mathcal{F}_p(k, q)'| = q^{k - \lfloor k / p \rfloor}$ over a finite field
`F` for `0 < p`. -/
theorem natCard_cpQuotPolySubspace (F : Type*) [Field F] [Fintype F] {p : ℕ} (hp : 0 < p)
    (k : ℕ) :
    Nat.card (cpQuotPolySubspace F p k) = Fintype.card F ^ (k - k / p) := by
  rw [← Nat.card_congr (cpMsgEquivQuot F hp k).toEquiv, natCard_cpMsgPolySubspace F hp k]

end MessageSpaces

/-! ### 2. GRS Subcode Presentation, CP Subspace Codes, and Character Invariance -/

section CPCodeAndGRS

/-- Weighted polynomial evaluation map $F[X] \to_F F^n$ sending $f$ to
$(v_1 f(\alpha_1), \dots, v_n f(\alpha_n))$. -/
def evalPolyLinearMap (F : Type*) [Field F] {n : ℕ} (α v : Fin n → F) :
    F[X] →ₗ[F] (Fin n → F) where
  toFun f i := v i * f.eval (α i)
  map_add' f g := by ext i; simp [mul_add]
  map_smul' c f := by ext i; simp [mul_left_comm]

/-- Defining constructor equation for `evalPolyLinearMap`. -/
theorem evalPolyLinearMap_def (F : Type*) [Field F] {n : ℕ} (α v : Fin n → F) :
    evalPolyLinearMap F α v =
      { toFun := fun f i ↦ v i * f.eval (α i)
        map_add' := fun f g ↦ by ext i; simp [mul_add]
        map_smul' := fun c f ↦ by ext i; simp [mul_left_comm] } :=
  (rfl)

/-- Pointwise evaluation formula for `evalPolyLinearMap`. -/
@[simp, grind =]
theorem evalPolyLinearMap_apply (F : Type*) [Field F] {n : ℕ} (α v : Fin n → F) (f : F[X])
    (i : Fin n) :
    evalPolyLinearMap F α v f i = v i * f.eval (α i) :=
  (rfl)

/-- Mapping `Polynomial.degreeLT F k` under `evalPolyLinearMap F α (fun i ↦ (v i : F))` recovers
`TauCeti.grsCode α v k`. -/
theorem map_degreeLT_evalPolyLinearMap_eq_grsCode (F : Type*) [Field F] {n : ℕ}
    (α : Fin n → F) (v : Fin n → Fˣ) (k : ℕ) :
    (Polynomial.degreeLT F k).map (evalPolyLinearMap F α (fun i ↦ (v i : F))) =
      TauCeti.grsCode α v k := by
  ext x
  rw [Submodule.mem_map, TauCeti.mem_grsCode]
  exact exists_congr fun f ↦ and_congr_right fun _ ↦
    ⟨fun h i ↦ congrFun h i, fun h ↦ funext h⟩

/-- Mapping `Polynomial.degreeLT F k` under `evalPolyLinearMap F α 1` recovers
`TauCeti.reedSolomonCode α k`. -/
theorem map_degreeLT_evalPolyLinearMap_one_eq_reedSolomonCode (F : Type*) [Field F] {n : ℕ}
    (α : Fin n → F) (k : ℕ) :
    (Polynomial.degreeLT F k).map (evalPolyLinearMap F α 1) =
      TauCeti.reedSolomonCode α k := by
  rw [TauCeti.reedSolomonCode_def, ← map_degreeLT_evalPolyLinearMap_eq_grsCode F α 1 k]
  rfl

/-- The GRS subcode $\mathcal{C} = \mathrm{GRS}(\mathcal{F}_p(k, q)') \le F^n$ associated with
evaluation locus $\alpha : \mathrm{Fin} n \to F^\times$ and multipliers $v_i = \alpha_i$. -/
def cpQuotGRSCode (F : Type*) [Field F] {n : ℕ} (p k : ℕ) (α : Fin n → Fˣ) :
    Submodule F (Fin n → F) :=
  (cpQuotPolySubspace F p k).map
    (evalPolyLinearMap F (fun i ↦ (α i : F)) (fun i ↦ (α i : F)))

/-- Defining equation for `cpQuotGRSCode`. -/
theorem cpQuotGRSCode_def (F : Type*) [Field F] {n : ℕ} (p k : ℕ) (α : Fin n → Fˣ) :
    cpQuotGRSCode F p k α =
      (cpQuotPolySubspace F p k).map
        (evalPolyLinearMap F (fun i ↦ (α i : F)) (fun i ↦ (α i : F))) :=
  (rfl)

/-- Membership characterization for `cpQuotGRSCode`. -/
@[simp, grind =]
theorem mem_cpQuotGRSCode {F : Type*} [Field F] {n p k : ℕ} {α : Fin n → Fˣ} {x : Fin n → F} :
    x ∈ cpQuotGRSCode F p k α ↔
      ∃ g ∈ cpQuotPolySubspace F p k, ∀ i, (α i : F) * g.eval (α i : F) = x i := by
  rw [cpQuotGRSCode_def, Submodule.mem_map]
  exact exists_congr fun g ↦ and_congr_right fun _ ↦
    ⟨fun h i ↦ congrFun h i, fun h ↦ funext h⟩

/-- On any $f \in \mathcal{F}_p(k, q)$, unweighted evaluation at $\alpha_i$ agrees with
$\alpha_i$-weighted evaluation of $f(X) / X$. -/
theorem evalPolyLinearMap_one_eq_grs_divX (F : Type*) [Field F] {n p k : ℕ} (α : Fin n → Fˣ)
    {f : F[X]} (hf : f ∈ cpMsgPolySubspace F p k) :
    evalPolyLinearMap F (fun i ↦ (α i : F)) 1 f =
      evalPolyLinearMap F (fun i ↦ (α i : F)) (fun i ↦ (α i : F)) (Polynomial.divX f) := by
  have hf_eq : Polynomial.X * Polynomial.divX f = f := by
    have hf0 : f.coeff 0 = 0 := coeff_zero_of_mem_cpMsgPolySubspace hf
    simpa [hf0] using Polynomial.X_mul_divX_add f
  ext i; simp only [evalPolyLinearMap_apply, Pi.one_apply, one_mul]
  conv_lhs => rw [← hf_eq]
  rw [Polynomial.eval_mul, Polynomial.eval_X]

/-- Set-level equality $\mathrm{RS}(\mathcal{F}_p(k, q)) = \mathrm{GRS}(\mathcal{F}_p(k, q)')$ for
`0 < p`. -/
theorem image_evalPolyLinearMap_one_cpMsg_eq_cpQuotGRSCode (F : Type*) [Field F] {n p k : ℕ}
    (hp : 0 < p) (α : Fin n → Fˣ) :
    evalPolyLinearMap F (fun i ↦ (α i : F)) 1 '' (cpMsgPolySubspace F p k : Set F[X]) =
      (cpQuotGRSCode F p k α : Set (Fin n → F)) := by
  ext x; simp only [Set.mem_image, SetLike.mem_coe, mem_cpQuotGRSCode]
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨Polynomial.divX f, divX_mem_cpQuotPolySubspace hp hf, fun i ↦ ?_⟩
    exact (congrFun (evalPolyLinearMap_one_eq_grs_divX F α hf) i).symm
  · rintro ⟨g, hg, hgx⟩
    refine ⟨Polynomial.X * g, X_mul_mem_cpMsgPolySubspace hp hg, ?_⟩
    ext i
    rw [evalPolyLinearMap_apply, Pi.one_apply, one_mul, Polynomial.eval_mul, Polynomial.eval_X,
      hgx i]

/-- `cpQuotGRSCode F p k α` is a linear subcode of `TauCeti.grsCode (fun i ↦ (α i : F)) α k`. -/
theorem cpQuotGRSCode_le_grsCode (F : Type*) [Field F] {n : ℕ} (p k : ℕ) (α : Fin n → Fˣ) :
    cpQuotGRSCode F p k α ≤ TauCeti.grsCode (fun i ↦ (α i : F)) α k := by
  rw [cpQuotGRSCode_def, ← map_degreeLT_evalPolyLinearMap_eq_grsCode F (fun i ↦ (α i : F)) α k]
  exact Submodule.map_mono (cpQuotPolySubspace_le_degreeLT F p k)

/-- `cpQuotGRSCode F p k α` is a linear subcode of
`TauCeti.reedSolomonCode (fun i ↦ (α i : F)) (k + 1)` when `0 < p`. -/
theorem cpQuotGRSCode_le_reedSolomonCode_succ (F : Type*) [Field F] {n p k : ℕ}
    (hp : 0 < p) (α : Fin n → Fˣ) :
    cpQuotGRSCode F p k α ≤ TauCeti.reedSolomonCode (fun i ↦ (α i : F)) (k + 1) := by
  intro x hx
  have hx' : x ∈ (cpQuotGRSCode F p k α : Set (Fin n → F)) := hx
  rw [← image_evalPolyLinearMap_one_cpMsg_eq_cpQuotGRSCode F hp α] at hx'
  obtain ⟨f, hf, rfl⟩ := hx'
  rw [← map_degreeLT_evalPolyLinearMap_one_eq_reedSolomonCode F (fun i ↦ (α i : F)) (k + 1)]
  exact Submodule.mem_map_of_mem (cpMsgPolySubspace_le_msgPolySubspace F p k hf)

/-- When `k < p`, `cpQuotGRSCode F p k α` coincides with
`TauCeti.grsCode (fun i ↦ (α i : F)) α k`. -/
theorem cpQuotGRSCode_eq_grsCode_of_lt (F : Type*) [Field F] {n p k : ℕ} (hk : k < p)
    (α : Fin n → Fˣ) :
    cpQuotGRSCode F p k α = TauCeti.grsCode (fun i ↦ (α i : F)) α k := by
  rw [cpQuotGRSCode_def, cpQuotPolySubspace_eq_degreeLT_of_lt F hk,
    map_degreeLT_evalPolyLinearMap_eq_grsCode]

private lemma injective_units_val {F : Type*} [Field F] {n : ℕ} {α : Fin n → Fˣ}
    (hα : Function.Injective α) : Function.Injective (fun i : Fin n ↦ (α i : F)) :=
  fun _ _ h ↦ hα (Units.ext h)

private lemma injOn_evalPolyLinearMap_cpQuot (F : Type*) [Field F] {n p k : ℕ}
    {α : Fin n → Fˣ} (hα : Function.Injective α) (hk : k ≤ n) :
    Set.InjOn (evalPolyLinearMap F (fun i ↦ (α i : F)) (fun i ↦ (α i : F)))
      (cpQuotPolySubspace F p k) := by
  have hinj_grs := TauCeti.injective_grsEvalLinearMap (injective_units_val hα) α
    (k := k) (by simpa using hk)
  intro g₁ hg₁ g₂ hg₂ heq
  have h1 : (⟨g₁, cpQuotPolySubspace_le_degreeLT F p k hg₁⟩ : Polynomial.degreeLT F k) =
      ⟨g₂, cpQuotPolySubspace_le_degreeLT F p k hg₂⟩ :=
    hinj_grs (by
      ext i
      rw [TauCeti.grsEvalLinearMap_apply, TauCeti.grsEvalLinearMap_apply]
      exact congrFun heq i)
  exact congrArg Subtype.val h1

/-- When `α : Fin n → Fˣ` is injective and `k ≤ n`, `cpQuotGRSCode F p k α` has exact dimension
`k - k / p`. -/
@[simp]
theorem finrank_cpQuotGRSCode (F : Type*) [Field F] {n p k : ℕ} (hp : 0 < p)
    {α : Fin n → Fˣ} (hα : Function.Injective α) (hk : k ≤ n) :
    Module.finrank F (cpQuotGRSCode F p k α) = k - k / p := by
  let φ := (evalPolyLinearMap F (fun i ↦ (α i : F)) (fun i ↦ (α i : F))).domRestrict
    (cpQuotPolySubspace F p k)
  have hrange : LinearMap.range φ = cpQuotGRSCode F p k α := by ext x; simp [φ, cpQuotGRSCode_def]
  have hinj : Function.Injective φ := by
    rintro ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ h
    exact Subtype.ext (injOn_evalPolyLinearMap_cpQuot F hα hk hg₁ hg₂ h)
  rw [← hrange, LinearMap.finrank_range_of_inj hinj, finrank_cpQuotPolySubspace F hp k]

/-- For prime `p`, injective `α : Fin n → Fˣ`, and `1 ≤ k ≤ n`, `cpQuotGRSCode F p k α` is
nonzero. -/
theorem cpQuotGRSCode_ne_bot (F : Type*) [Field F] {n p k : ℕ} (hp : Nat.Prime p)
    {α : Fin n → Fˣ} (hα : Function.Injective α) (hk1 : 1 ≤ k) (hk : k ≤ n) :
    cpQuotGRSCode F p k α ≠ ⊥ := by
  intro hbot
  have hdim := finrank_cpQuotGRSCode F hp.pos hα hk
  rw [hbot, finrank_bot] at hdim
  have hkdiv : k / p ≤ k / 2 := Nat.div_le_div_left hp.two_le (by omega)
  omega

/-- The complex character-polynomial encoding map $f \mapsto (\chi(f(\alpha_1)), \dots,
\chi(f(\alpha_n)))$. -/
def cpEncode {F : Type*} [Field F] {n : ℕ} (α : Fin n → F) (χ : AddChar F ℂ) (f : F[X]) :
    Fin n → ℂ := fun i ↦ χ (f.eval (α i))

/-- Defining equation for `cpEncode`. -/
theorem cpEncode_def {F : Type*} [Field F] {n : ℕ} (α : Fin n → F) (χ : AddChar F ℂ) (f : F[X]) :
    cpEncode α χ f = fun i ↦ χ (f.eval (α i)) := (rfl)

/-- Coordinate evaluation of `cpEncode`. -/
@[simp, grind =]
theorem cpEncode_apply {F : Type*} [Field F] {n : ℕ} (α : Fin n → F) (χ : AddChar F ℂ) (f : F[X])
    (i : Fin n) : cpEncode α χ f i = χ (f.eval (α i)) := (rfl)

/-- The set of complex codeword vectors of the CP code $\mathrm{CP}(\mathcal{F}_p(k, q), \chi)$. -/
def cpCodeSet (F : Type*) [Field F] {n : ℕ} (p k : ℕ) (α : Fin n → F) (χ : AddChar F ℂ) :
    Set (Fin n → ℂ) := cpEncode α χ '' (cpMsgPolySubspace F p k : Set F[X])

/-- Defining equation for `cpCodeSet`. -/
theorem cpCodeSet_def (F : Type*) [Field F] {n : ℕ} (p k : ℕ) (α : Fin n → F) (χ : AddChar F ℂ) :
    cpCodeSet F p k α χ = cpEncode α χ '' (cpMsgPolySubspace F p k : Set F[X]) := (rfl)

/-- Relation between `cpCodeSet` and `cpQuotGRSCode`:
$\mathrm{CP}(\mathcal{F}_p(k, q), \chi) = \{(\chi(c_1), \dots, \chi(c_n)) : c \in \mathcal{C}\}$. -/
theorem cpCodeSet_eq_image_cpQuotGRSCode (F : Type*) [Field F] {n p k : ℕ} (hp : 0 < p)
    (α : Fin n → Fˣ) (χ : AddChar F ℂ) :
    cpCodeSet F p k (fun i ↦ (α i : F)) χ =
      (fun c : Fin n → F ↦ fun i ↦ χ (c i)) '' (cpQuotGRSCode F p k α : Set (Fin n → F)) := by
  rw [cpCodeSet_def, ← image_evalPolyLinearMap_one_cpMsg_eq_cpQuotGRSCode F hp α, Set.image_image]
  ext w; simp [cpEncode_def]

/-- The one-dimensional complex subspace in `EuclideanSpace ℂ (Fin n)` spanned by the CP codeword
`cpEncode α χ f`. -/
def cpSubspaceEncode {F : Type*} [Field F] {n : ℕ} (α : Fin n → F) (χ : AddChar F ℂ) (f : F[X]) :
    Submodule ℂ (EuclideanSpace ℂ (Fin n)) :=
  Submodule.span ℂ {(WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm (cpEncode α χ f)}

/-- Defining equation for `cpSubspaceEncode`. -/
theorem cpSubspaceEncode_def {F : Type*} [Field F] {n : ℕ} (α : Fin n → F) (χ : AddChar F ℂ)
    (f : F[X]) :
    cpSubspaceEncode α χ f =
      Submodule.span ℂ {(WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm (cpEncode α χ f)} := (rfl)

/-- The one-dimensional complex CP subspace code $\mathrm{CP}(\mathcal{F}_p(k, q), \chi) \subseteq
G_{1, n}(\mathbb{C})$. -/
def cpSubspaceCode (F : Type*) [Field F] {n : ℕ} (p k : ℕ) (α : Fin n → F) (χ : AddChar F ℂ) :
    Set (Submodule ℂ (EuclideanSpace ℂ (Fin n))) :=
  cpSubspaceEncode α χ '' (cpMsgPolySubspace F p k : Set F[X])

/-- Defining equation for `cpSubspaceCode`. -/
theorem cpSubspaceCode_def (F : Type*) [Field F] {n : ℕ} (p k : ℕ) (α : Fin n → F)
    (χ : AddChar F ℂ) :
    cpSubspaceCode F p k α χ = cpSubspaceEncode α χ '' (cpMsgPolySubspace F p k : Set F[X]) := (rfl)

/-- Every value of a complex additive character on a finite field lies on the unit circle. -/
theorem norm_addChar_eq_one_of_finite {F : Type*} [Field F] [Finite F] (χ : AddChar F ℂ) (z : F) :
    ‖χ z‖ = 1 := by
  let p := ringChar F
  have hp : Nat.Prime p := CharP.char_is_prime F p
  have hpow : χ z ^ p = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul,
      AddChar.map_zero_eq_one]
  have hnorm_pow : ‖χ z‖ ^ p = 1 := by rw [← norm_pow, hpow, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hp.ne_zero).mp hnorm_pow

/-- For `1 ≤ n` over a finite field `F`, `cpSubspaceCode F p k α χ` is a constant-dimension `1`
subspace code in `EuclideanSpace ℂ (Fin n)`. -/
theorem isConstantDimCode_cpSubspaceCode (F : Type*) [Field F] [Finite F] {n : ℕ}
    (hn : 1 ≤ n) (p k : ℕ) (α : Fin n → F) (χ : AddChar F ℂ) :
    SubspaceCode.IsConstantDimCode 1 (cpSubspaceCode F p k α χ) := by
  rintro _ ⟨f, -, rfl⟩
  rw [cpSubspaceEncode_def]
  refine finrank_span_singleton fun h0 ↦ ?_
  have hvec : cpEncode α χ f = 0 :=
    (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm.injective (by simpa using h0)
  have hi0 := congrFun hvec ⟨0, hn⟩
  have hnorm := norm_addChar_eq_one_of_finite χ (f.eval (α ⟨0, hn⟩))
  rw [cpEncode_apply] at hi0
  rw [hi0, Pi.zero_apply, norm_zero] at hnorm
  exact zero_ne_one hnorm

private lemma addChar_map_sum {A M ι : Type*} [AddCommMonoid A] [CommMonoid M]
    (ψ : AddChar A M) (s : Finset ι) (f : ι → A) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, ψ.map_add_eq_mul, ih, Finset.prod_insert hi]

/-- Every complex additive character on a finite field `F` is a multiplicative shift of the
canonical primitive character `AddChar.FiniteField.primitiveChar_to_Complex F`. -/
theorem exists_mulShift_primitiveChar_eq (F : Type*) [Field F] [Finite F] (χ : AddChar F ℂ) :
    ∃ c : F, (AddChar.FiniteField.primitiveChar_to_Complex F).mulShift c = χ := by
  classical
  let _ := Fintype.ofFinite F
  let ψ₀ := AddChar.FiniteField.primitiveChar_to_Complex F
  have hψ₀ : ψ₀.IsPrimitive := AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F
  have hinj_shift : Function.Injective ψ₀.mulShift := AddChar.to_mulShift_inj_of_isPrimitive hψ₀
  let p := ringChar F
  have hp : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  have _ : Module.Finite (ZMod p) F := Module.Finite.of_finite
  let b := Module.finBasis (ZMod p) F
  let r := Module.finrank (ZMod p) F
  let U : Finset ℂ := (Polynomial.X ^ p - 1 : ℂ[X]).roots.toFinset
  have hpoly_ne : (Polynomial.X ^ p - 1 : ℂ[X]) ≠ 0 :=
    Polynomial.X_pow_sub_C_ne_zero hp.out.pos 1
  have hmemU : ∀ (ψ : AddChar F ℂ) (x : F), ψ x ∈ U := by
    intro ψ x
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot.def]
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul,
      AddChar.map_zero_eq_one, sub_self]
  let g : AddChar F ℂ → (Fin r → U) := fun ψ i ↦ ⟨ψ (b i), hmemU ψ (b i)⟩
  have hg_inj : Function.Injective g := by
    intro ψ₁ ψ₂ h
    ext x
    have hx : ∑ i : Fin r, b.repr x i • b i = x := b.sum_repr x
    rw [← hx, addChar_map_sum, addChar_map_sum]
    have hsmul : ∀ (ψ : AddChar F ℂ) (a : ZMod p) (v : F), ψ (a • v) = (ψ v) ^ a.val := by
      intro ψ a v
      conv_lhs =>
        rw [Algebra.smul_def, ← ZMod.natCast_zmod_val a, map_natCast, ← nsmul_eq_mul,
          AddChar.map_nsmul_eq_pow]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hi : ψ₁ (b i) = ψ₂ (b i) := congrArg Subtype.val (congrFun h i)
    rw [hsmul, hsmul, hi]
  let Φ : F → (Fin r → U) := fun c ↦ g (ψ₀.mulShift c)
  have hΦ_inj : Function.Injective Φ := hg_inj.comp hinj_shift
  have hU_card : U.card ≤ p := by
    calc U.card ≤ (Polynomial.X ^ p - 1 : ℂ[X]).roots.card := Multiset.toFinset_card_le _
      _ ≤ (Polynomial.X ^ p - 1 : ℂ[X]).natDegree := Polynomial.card_roots' _
      _ = p := Polynomial.natDegree_X_pow_sub_C 1
  have hcard_le : Fintype.card (Fin r → U) ≤ Fintype.card F := by
    rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, Module.card_fintype b,
      Fintype.card_fin, ZMod.card]
    exact Nat.pow_le_pow_left hU_card r
  have himg_univ : Finset.univ.image Φ = Finset.univ := by
    refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
    rw [Finset.card_image_of_injective _ hΦ_inj, Finset.card_univ, Finset.card_univ]
    exact hcard_le
  have hmem : g χ ∈ Finset.univ.image Φ := by rw [himg_univ]; exact Finset.mem_univ _
  obtain ⟨c, -, hc⟩ := Finset.mem_image.mp hmem
  exact ⟨c, hg_inj hc⟩

/-- **Character invariance of CP codes**: all nontrivial complex additive characters on `F`
produce the exact same codebook `cpCodeSet F p k α χ`. -/
theorem cpCodeSet_eq_of_ne_one (F : Type*) [Field F] [Finite F] {n : ℕ} (p k : ℕ)
    (α : Fin n → F) {χ₁ χ₂ : AddChar F ℂ} (hχ₁ : χ₁ ≠ 1) (hχ₂ : χ₂ ≠ 1) :
    cpCodeSet F p k α χ₁ = cpCodeSet F p k α χ₂ := by
  let ψ₀ := AddChar.FiniteField.primitiveChar_to_Complex F
  have hchar : ∀ {χ : AddChar F ℂ}, χ ≠ 1 → cpCodeSet F p k α χ = cpCodeSet F p k α ψ₀ := by
    intro χ hχ
    obtain ⟨c, rfl⟩ := exists_mulShift_primitiveChar_eq F χ
    have hc : c ≠ 0 := by rintro rfl; exact hχ (AddChar.mulShift_zero ψ₀)
    ext w
    simp only [cpCodeSet_def, Set.mem_image, SetLike.mem_coe]
    constructor
    · rintro ⟨f, hf, rfl⟩
      refine ⟨c • f, Submodule.smul_mem _ c hf, ?_⟩
      ext i
      rw [cpEncode_apply, cpEncode_apply, AddChar.mulShift_apply, Polynomial.smul_eq_C_mul,
        Polynomial.eval_mul, Polynomial.eval_C]
    · rintro ⟨f, hf, rfl⟩
      refine ⟨c⁻¹ • f, Submodule.smul_mem _ c⁻¹ hf, ?_⟩
      ext i
      rw [cpEncode_apply, cpEncode_apply, AddChar.mulShift_apply, Polynomial.smul_eq_C_mul,
        Polynomial.eval_mul, Polynomial.eval_C, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  rw [hchar hχ₁, hchar hχ₂]

/-- Character invariance of the one-dimensional complex CP subspace code `cpSubspaceCode`. -/
theorem cpSubspaceCode_eq_of_ne_one (F : Type*) [Field F] [Finite F] {n : ℕ} (p k : ℕ)
    (α : Fin n → F) {χ₁ χ₂ : AddChar F ℂ} (hχ₁ : χ₁ ≠ 1) (hχ₂ : χ₂ ≠ 1) :
    cpSubspaceCode F p k α χ₁ = cpSubspaceCode F p k α χ₂ := by
  have heq : ∀ χ : AddChar F ℂ, cpSubspaceCode F p k α χ =
      (fun v : Fin n → ℂ ↦
        Submodule.span ℂ {(WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm v}) ''
        cpCodeSet F p k α χ := by
    intro χ; rw [cpSubspaceCode_def, cpCodeSet_def, Set.image_image]; rfl
  rw [heq χ₁, heq χ₂, cpCodeSet_eq_of_ne_one F p k α hχ₁ hχ₂]

end CPCodeAndGRS

/-! ### 3. Prime-Field Cardinality and Counterexample over GF(4) -/

section PrimeFieldAndGF4

private lemma charP_of_card_eq_prime {F : Type*} [Field F] [Fintype F] {p : ℕ}
    (hp : Nat.Prime p) (hcard : Fintype.card F = p) : CharP F p := by
  obtain ⟨q, hchar, r, _, hq⟩ := FiniteField.card' F
  have hpr : q ^ (r : ℕ) = p := hq.symm.trans hcard
  have hr1 : (r : ℕ) = 1 := by
    by_contra hne
    have hrpos : 0 < (r : ℕ) := r.pos
    have hgt : 2 ≤ (r : ℕ) := by omega
    have hpow : q ^ (r : ℕ) = q * q ^ ((r : ℕ) - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ (r : ℕ)), pow_succ']
    have hdvd : q ∣ p := ⟨q ^ ((r : ℕ) - 1), hpr.symm.trans hpow⟩
    rcases hp.eq_one_or_self_of_dvd q hdvd with hq1 | hqp
    · exact Nat.Prime.ne_one (CharP.char_is_prime F q) hq1
    · rw [hqp] at hpr
      exact hne (Nat.pow_right_injective hp.one_lt (hpr.trans (pow_one p).symm))
  rw [hr1, pow_one] at hpr; rwa [← hpr]

/-- Over a prime field `F` of cardinality `p`, every nontrivial complex additive character is
injective. -/
theorem injective_addChar_of_card_eq_prime {F : Type*} [Field F] [Fintype F] {p : ℕ}
    (hp : Nat.Prime p) (hcard : Fintype.card F = p) {χ : AddChar F ℂ} (hχ : χ ≠ 1) :
    Function.Injective χ := by
  have hchar : CharP F p := charP_of_card_eq_prime hp hcard
  have hker : ∀ x : F, χ x = 1 → x = 0 := by
    intro x hx; by_contra hx0
    let φ : Fin p → F := fun m ↦ m.1 • x
    have hle_eq : ∀ {a b : ℕ}, a ≤ b → b < p → (a : F) = (b : F) → a = b := by
      intro a b hle hlt hcast
      have h0 : ((b - a : ℕ) : F) = 0 := by rw [Nat.cast_sub hle, hcast, sub_self]
      have hdvd := (CharP.cast_eq_zero_iff F p (b - a)).mp h0
      have := Nat.eq_zero_of_dvd_of_lt hdvd (by omega); omega
    have hφ_inj : Function.Injective φ := by
      intro m₁ m₂ hm
      have hcast : (m₁.1 : F) = (m₂.1 : F) := by
        have hsub : ((m₁.1 : F) - (m₂.1 : F)) * x = 0 := by
          simpa [φ, sub_mul, nsmul_eq_mul, sub_eq_zero] using hm
        exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hx0)
      rcases le_total m₁.1 m₂.1 with hle | hle
      · exact Fin.ext (hle_eq hle m₂.2 hcast)
      · exact Fin.ext (hle_eq hle m₁.2 hcast.symm).symm
    have hφ_surj : Function.Surjective φ :=
      ((Fintype.bijective_iff_injective_and_card φ).mpr
        ⟨hφ_inj, by rw [Fintype.card_fin, hcard]⟩).2
    apply hχ; ext y; obtain ⟨m, rfl⟩ := hφ_surj y
    dsimp only [φ]; rw [AddChar.map_nsmul_eq_pow, hx, one_pow]; rfl
  intro a b hab
  have hunit : χ b ≠ 0 := by
    intro hb0
    have h1 : χ b * χ (-b) = 1 := by
      rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    rw [hb0, zero_mul] at h1; exact zero_ne_one h1
  have hdiff : χ (a - b) = 1 := by
    have hmul : χ (a - b) * χ b = χ a := by rw [← AddChar.map_add_eq_mul, sub_add_cancel]
    rw [hab] at hmul; exact mul_right_cancel₀ hunit (hmul.trans (one_mul _).symm)
  exact sub_eq_zero.mp (hker (a - b) hdiff)

/-- Over a prime field `F` of cardinality `p` with `k < p` and `α` enumerating `Fˣ`, the CP
encoding map `cpEncode α χ` is injective on `cpMsgPolySubspace F p k` for any nontrivial `χ`. -/
theorem injOn_cpEncode_of_card_eq_prime {F : Type*} [Field F] [Fintype F] {n p k : ℕ}
    (hp : Nat.Prime p) (hcard : Fintype.card F = p) {α : Fin n → F}
    (hα_range : Set.range α = {x : F | x ≠ 0}) (hk : k < p) {χ : AddChar F ℂ} (hχ : χ ≠ 1) :
    Set.InjOn (cpEncode α χ) (cpMsgPolySubspace F p k) := by
  classical
  have hinj_χ := injective_addChar_of_card_eq_prime hp hcard hχ
  intro f hf g hg heq; by_contra hfg
  have hsub_ne : f - g ≠ 0 := sub_ne_zero.mpr hfg
  have hsub_mem : f - g ∈ cpMsgPolySubspace F p k := Submodule.sub_mem _ hf hg
  have hall : ∀ x : F, (f - g).eval x = 0 := by
    intro x; by_cases hx0 : x = 0
    · subst hx0
      rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_zero_of_mem_cpMsgPolySubspace hsub_mem]
    · obtain ⟨i, rfl⟩ : x ∈ Set.range α := by simpa [hα_range] using hx0
      have hi := hinj_χ (congrFun heq i); simp [Polynomial.eval_sub, hi]
  have huniv_sub : (Finset.univ : Finset F) ⊆ (f - g).roots.toFinset := by
    intro x _; rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne, Polynomial.IsRoot.def]
    exact hall x
  have hcard_le : p ≤ (f - g).natDegree := by
    calc p = Fintype.card F := hcard.symm
      _ = (Finset.univ : Finset F).card := (Finset.card_univ).symm
      _ ≤ (f - g).roots.toFinset.card := Finset.card_le_card huniv_sub
      _ ≤ (f - g).roots.card := Multiset.toFinset_card_le _
      _ ≤ (f - g).natDegree := Polynomial.card_roots' _
  have hdeg_lt : (f - g).natDegree < k + 1 :=
    (Polynomial.natDegree_lt_iff_degree_lt hsub_ne).mpr (Polynomial.mem_degreeLT.mp hsub_mem.1)
  omega

/-- Over a prime field `F` of cardinality `p` with `k < p` and `α` enumerating `Fˣ`, the CP
codebook has exact cardinality $p^{k - \lfloor k/p \rfloor}$. -/
theorem ncard_cpCodeSet_of_card_eq_prime {F : Type*} [Field F] [Fintype F] {n p k : ℕ}
    (hp : Nat.Prime p) (hcard : Fintype.card F = p) {α : Fin n → F}
    (hα_range : Set.range α = {x : F | x ≠ 0}) (hk : k < p) {χ : AddChar F ℂ} (hχ : χ ≠ 1) :
    (cpCodeSet F p k α χ).ncard = p ^ (k - k / p) := by
  have hinj := injOn_cpEncode_of_card_eq_prime hp hcard hα_range hk hχ
  rw [cpCodeSet_def, hinj.ncard_image, ← Nat.card_coe_set_eq]
  change Nat.card (cpMsgPolySubspace F p k) = _
  rw [natCard_cpMsgPolySubspace F hp.pos k, hcard]

private local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
private local instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Trace-based nontrivial additive character on `GaloisField 2 2` ($\mathbb{F}_4$) sending
$x \mapsto (-1)^{\mathrm{Tr}_{\mathbb{F}_4 / \mathbb{F}_2}(x)}$. -/
def gf4TraceChar : AddChar (GaloisField 2 2) ℂ :=
  (AddChar.zmodChar 2 (by norm_num : (-1 : ℂ) ^ 2 = 1)).compAddMonoidHom
    (Algebra.trace (ZMod 2) (GaloisField 2 2)).toAddMonoidHom

/-- `gf4TraceChar` is nontrivial. -/
theorem gf4TraceChar_ne_one : gf4TraceChar ≠ 1 := by
  have hex : ∃ b : GaloisField 2 2, Algebra.trace (ZMod 2) (GaloisField 2 2) b ≠ 0 := by
    by_contra! hall
    have h10 : (1 : GaloisField 2 2) = 0 :=
      (traceForm_nondegenerate (ZMod 2) (GaloisField 2 2)).1 1 fun b ↦ by
        simpa [Algebra.traceForm_apply] using hall b
    exact one_ne_zero h10
  obtain ⟨b, hb2⟩ := hex
  intro h1
  have hb1 : gf4TraceChar b = 1 := by
    have := DFunLike.congr_fun h1 b
    simpa using this
  have hval : (Algebra.trace (ZMod 2) (GaloisField 2 2) b).val < 2 := ZMod.val_lt _
  have hne0 : (Algebra.trace (ZMod 2) (GaloisField 2 2) b).val ≠ 0 :=
    fun h0 ↦ hb2 ((ZMod.val_eq_zero _).mp h0)
  have hval1 : (Algebra.trace (ZMod 2) (GaloisField 2 2) b).val = 1 := by omega
  change (-1 : ℂ) ^ (Algebra.trace (ZMod 2) (GaloisField 2 2) b).val = 1 at hb1
  rw [hval1, pow_one] at hb1
  norm_num at hb1

/-- `gf4TraceChar` takes the value `1` on `1 : GaloisField 2 2`. -/
@[simp]
theorem gf4TraceChar_one : gf4TraceChar 1 = 1 := by
  have htr : Algebra.trace (ZMod 2) (GaloisField 2 2) 1 = 0 := by
    have h1 : (1 : GaloisField 2 2) = algebraMap (ZMod 2) (GaloisField 2 2) 1 := rfl
    rw [h1, Algebra.trace_algebraMap, GaloisField.finrank 2 (by norm_num)]
    decide
  change (-1 : ℂ) ^ (Algebra.trace (ZMod 2) (GaloisField 2 2) 1).val = 1
  rw [htr, ZMod.val_zero, pow_zero]

/-- **Counterexample to $|\mathrm{CP}| = q^{k - \lfloor k/p \rfloor}$ for $q > p$**: on
`GaloisField 2 2` ($q = 4, p = 2, n = 3, k = 3$), for any $\alpha : \mathrm{Fin} 3 \to
\mathbb{F}_4^\times$, the nonzero polynomial $X^3 \in \mathcal{F}_2(3, 4)$ has the same CP
encoding as $0$ under `gf4TraceChar`, so `cpEncode` is not injective on $\mathcal{F}_2(3, 4)$. -/
theorem not_injOn_cpEncode_gf4 (α : Fin 3 → (GaloisField 2 2)ˣ) :
    (Polynomial.X ^ 3 : (GaloisField 2 2)[X]) ∈ cpMsgPolySubspace (GaloisField 2 2) 2 3 ∧
      (Polynomial.X ^ 3 : (GaloisField 2 2)[X]) ≠ 0 ∧
      cpEncode (fun i ↦ (α i : GaloisField 2 2)) gf4TraceChar (Polynomial.X ^ 3) =
        cpEncode (fun i ↦ (α i : GaloisField 2 2)) gf4TraceChar 0 ∧
      ¬ Set.InjOn (cpEncode (fun i ↦ (α i : GaloisField 2 2)) gf4TraceChar)
          (cpMsgPolySubspace (GaloisField 2 2) 2 3) := by
  let _ := Fintype.ofFinite (GaloisField 2 2)
  have hmem : (Polynomial.X ^ 3 : (GaloisField 2 2)[X]) ∈
      cpMsgPolySubspace (GaloisField 2 2) 2 3 := by
    refine ⟨?_, fun j ↦ ?_⟩
    · rw [msgPolySubspace_def, Polynomial.mem_degreeLT, Polynomial.degree_X_pow]
      exact WithBot.coe_lt_coe.mpr (by omega)
    · rw [Polynomial.coeff_X_pow]
      exact ite_eq_right (by omega)
  have hne0 : (Polynomial.X ^ 3 : (GaloisField 2 2)[X]) ≠ 0 := pow_ne_zero 3 Polynomial.X_ne_zero
  have hcard4 : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by norm_num)]
    norm_num
  have hcoll : cpEncode (fun i ↦ (α i : GaloisField 2 2)) gf4TraceChar (Polynomial.X ^ 3) =
      cpEncode (fun i ↦ (α i : GaloisField 2 2)) gf4TraceChar 0 := by
    ext i
    simp only [cpEncode_apply, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero,
      AddChar.map_zero_eq_one]
    have hpow3 : (α i : GaloisField 2 2) ^ 3 = 1 := by
      have h := FiniteField.pow_card_sub_one_eq_one (α i : GaloisField 2 2) (α i).ne_zero
      rwa [hcard4] at h
    rw [hpow3, gf4TraceChar_one]
  refine ⟨hmem, hne0, hcoll, fun hinj ↦ ?_⟩
  exact hne0 (hinj hmem (Submodule.zero_mem _) hcoll)

/-- For every nontrivial additive character $\chi$ of $\mathbb{F}_4$ (`GaloisField 2 2`), the
cardinality of `cpCodeSet (GaloisField 2 2) 2 3 _ χ` is strictly less than
$4^{3 - \lfloor 3/2 \rfloor} = 16$. -/
theorem ncard_cpCodeSet_gf4_lt (α : Fin 3 → (GaloisField 2 2)ˣ)
    {χ : AddChar (GaloisField 2 2) ℂ} (hχ : χ ≠ 1) :
    (cpCodeSet (GaloisField 2 2) 2 3 (fun i ↦ (α i : GaloisField 2 2)) χ).ncard <
      Nat.card (GaloisField 2 2) ^ (3 - 3 / 2) := by
  let _ := Fintype.ofFinite (GaloisField 2 2)
  rw [cpCodeSet_eq_of_ne_one (GaloisField 2 2) 2 3 (fun i ↦ (α i : GaloisField 2 2)) hχ
    gf4TraceChar_ne_one]
  obtain ⟨_, _, _, hnot_inj⟩ := not_injOn_cpEncode_gf4 α
  have hfin_ty : Finite (cpMsgPolySubspace (GaloisField 2 2) 2 3) :=
    Finite.of_equiv _ (cpMsgEquivFun (GaloisField 2 2) 2 3).toEquiv.symm
  have hfin : (cpMsgPolySubspace (GaloisField 2 2) 2 3 : Set (GaloisField 2 2)[X]).Finite :=
    @Set.toFinite _ _ hfin_ty
  have hle := Set.ncard_image_le
    (f := cpEncode (fun i ↦ (α i : GaloisField 2 2)) gf4TraceChar)
    (s := (cpMsgPolySubspace (GaloisField 2 2) 2 3 : Set (GaloisField 2 2)[X])) hfin
  have hne : (cpCodeSet (GaloisField 2 2) 2 3
      (fun i ↦ (α i : GaloisField 2 2)) gf4TraceChar).ncard ≠
      (cpMsgPolySubspace (GaloisField 2 2) 2 3 : Set (GaloisField 2 2)[X]).ncard :=
    fun heq ↦ hnot_inj (Set.injOn_of_ncard_image_eq heq hfin)
  have hsub_card : (cpMsgPolySubspace (GaloisField 2 2) 2 3 : Set (GaloisField 2 2)[X]).ncard =
      Nat.card (GaloisField 2 2) ^ (3 - 3 / 2) := by
    rw [← Nat.card_coe_set_eq]
    change Nat.card (cpMsgPolySubspace (GaloisField 2 2) 2 3) = _
    rw [natCard_cpMsgPolySubspace (GaloisField 2 2) (by norm_num) 3, Nat.card_eq_fintype_card]
  rw [hsub_card] at hle hne
  exact lt_of_le_of_ne hle hne

end PrimeFieldAndGF4

/-! ### 4. Minimum Distance of the GRS Subcode $\mathcal{C} = \mathrm{GRS}(\mathcal{F}_p(k, q)')$ -/

section GRSMinDist

/-- Lower bound $n - k + 1 \le d_{\min}(\mathcal{C})$ from the inclusion
$\mathcal{C} \le \mathrm{GRS}(\mathcal{F}(k - 1, q))$. -/
theorem le_hammingMinDist_cpQuotGRSCode (F : Type*) [Field F] [DecidableEq F]
    {n p k : ℕ} (hp : Nat.Prime p) {α : Fin n → Fˣ} (hα : Function.Injective α)
    (hk1 : 1 ≤ k) (hk : k ≤ n) :
    n - k + 1 ≤ (cpQuotGRSCode F p k α : Set (Fin n → F)).hammingMinDist := by
  have hne : cpQuotGRSCode F p k α ≠ ⊥ := cpQuotGRSCode_ne_bot F hp hα hk1 hk
  have hnt : (cpQuotGRSCode F p k α : Set (Fin n → F)).Nontrivial :=
    Set.nontrivial_coe_sort.mp (Submodule.nontrivial_iff_ne_bot.mpr hne)
  have hsub := Set.hammingMinDist_le_of_subset hnt
    (SetLike.coe_subset_coe.mpr (cpQuotGRSCode_le_grsCode F p k α))
  rw [TauCeti.hammingMinDist_grsCode (injective_units_val hα) α hk1 (by simpa using hk),
    Fintype.card_fin] at hsub
  exact hsub

/-- Singleton upper bound $d_{\min}(\mathcal{C}) \le (n - k + 1) + \lfloor k / p \rfloor$. -/
theorem hammingMinDist_cpQuotGRSCode_le (F : Type*) [Field F] [DecidableEq F]
    {n p k : ℕ} (hp : Nat.Prime p) {α : Fin n → Fˣ} (hα : Function.Injective α)
    (hk1 : 1 ≤ k) (hk : k ≤ n) :
    (cpQuotGRSCode F p k α : Set (Fin n → F)).hammingMinDist ≤ (n - k + 1) + k / p := by
  have hne : cpQuotGRSCode F p k α ≠ ⊥ := cpQuotGRSCode_ne_bot F hp hα hk1 hk
  have hub := TauCeti.finrank_add_hammingMinDist_le_card_add_one hne
  rw [finrank_cpQuotGRSCode F hp.pos hα hk, Fintype.card_fin] at hub
  have hkdiv : k / p ≤ k := Nat.div_le_self k p
  omega

/-- Equality $d_{\min}(\mathcal{C}) = (n - k + 1) + \lfloor k / p \rfloor$ holds if and only if
$\mathcal{C}$ is Maximum Distance Separable (`TauCeti.IsMDS`). -/
theorem hammingMinDist_cpQuotGRSCode_eq_add_iff_isMDS (F : Type*) [Field F]
    [DecidableEq F] {n p k : ℕ} (hp : Nat.Prime p) {α : Fin n → Fˣ}
    (hα : Function.Injective α) (hk1 : 1 ≤ k) (hk : k ≤ n) :
    (cpQuotGRSCode F p k α : Set (Fin n → F)).hammingMinDist = (n - k + 1) + k / p ↔
      TauCeti.IsMDS (cpQuotGRSCode F p k α) := by
  have hne : cpQuotGRSCode F p k α ≠ ⊥ := cpQuotGRSCode_ne_bot F hp hα hk1 hk
  rw [TauCeti.isMDS_iff_of_ne_bot hne, finrank_cpQuotGRSCode F hp.pos hα hk, Fintype.card_fin]
  have hkdiv : k / p ≤ k := Nat.div_le_self k p
  omega

/-- When $k < p$, $\mathcal{C} = \mathrm{GRS}(\mathcal{F}(k - 1, q))$ has minimum distance
$n - k + 1$. -/
theorem hammingMinDist_cpQuotGRSCode_of_lt (F : Type*) [Field F] [DecidableEq F]
    {n p k : ℕ} {α : Fin n → Fˣ} (hα : Function.Injective α)
    (hk1 : 1 ≤ k) (hk : k ≤ n) (hkp : k < p) :
    (cpQuotGRSCode F p k α : Set (Fin n → F)).hammingMinDist = n - k + 1 := by
  rw [cpQuotGRSCode_eq_grsCode_of_lt F hkp α,
    TauCeti.hammingMinDist_grsCode (injective_units_val hα) α hk1 (by simpa using hk),
    Fintype.card_fin]

/-- When $(k - 1) \mid (q - 1)$ and $p \nmid k$, $X^{k - 1} - 1 \in \mathcal{F}_p(k, q)'$ splits
completely over $\mathbb{F}_q^\times$, yielding $d_{\min}(\mathcal{C}) = n - k + 1$. -/
theorem hammingMinDist_cpQuotGRSCode_of_dvd_of_not_dvd (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] {n p k : ℕ} (hp : Nat.Prime p) (α : Fin n ≃ Fˣ)
    (hk1 : 1 ≤ k) (hk : k ≤ n) (hdvd : (k - 1) ∣ (Fintype.card F - 1)) (hndvd : ¬ p ∣ k) :
    (cpQuotGRSCode F p k α : Set (Fin n → F)).hammingMinDist = n - k + 1 := by
  classical
  by_cases hk_eq1 : k = 1
  · subst hk_eq1; exact hammingMinDist_cpQuotGRSCode_of_lt F α.injective le_rfl hk hp.one_lt
  · have hk2 : 2 ≤ k := by omega
    have hlb := le_hammingMinDist_cpQuotGRSCode F hp α.injective hk1 hk
    refine le_antisymm ?_ hlb
    let g : F[X] := Polynomial.X ^ (k - 1) - 1
    have hg0 : g ≠ 0 := by
      intro h0; have hev := congrArg (Polynomial.eval 0) h0
      simp [g, zero_pow (by omega : k - 1 ≠ 0)] at hev
    have hg_deg : g.degree < ↑k := by
      have hnat : g.natDegree ≤ k - 1 :=
        (Polynomial.natDegree_sub_le (Polynomial.X ^ (k - 1) : F[X]) 1).trans (by simp)
      exact Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (by omega))
    have hg_mem : g ∈ cpQuotPolySubspace F p k := by
      refine ⟨Polynomial.mem_degreeLT.mpr hg_deg, fun j ↦ ?_⟩
      simp only [g, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one]
      have hm1 : 1 ≤ (j + 1) * p - 1 := by
        have hmul : 2 ≤ (j + 1) * p :=
          (Nat.le_mul_of_pos_left p (Nat.succ_pos j)).trans' hp.two_le
        omega
      have hc1 : (if (j + 1) * p - 1 = 0 then (1 : F) else 0) = 0 := ite_eq_right (by omega)
      rw [hc1, sub_zero]
      by_cases hmeq : (j + 1) * p - 1 = k - 1
      · exfalso; exact hndvd ⟨j + 1, by rw [mul_comm]; omega⟩
      · exact ite_eq_right hmeq
    have hdvd_poly : g ∣ (Polynomial.X ^ (Fintype.card F - 1) - 1 : F[X]) := by
      obtain ⟨m, hm⟩ := hdvd; dsimp only [g]; rw [hm, pow_mul]
      simpa only [one_pow] using sub_dvd_pow_sub_pow (Polynomial.X ^ (k - 1) : F[X]) 1 m
    obtain ⟨Q, hQ⟩ := hdvd_poly
    have hq_pos : 1 ≤ Fintype.card F := Fintype.card_pos
    have hX_mul : Polynomial.X * (Polynomial.X ^ (Fintype.card F - 1) - 1 : F[X]) =
        Polynomial.X ^ Fintype.card F - Polynomial.X := by
      rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel hq_pos]
    have hbig_ne : (Polynomial.X ^ Fintype.card F - Polynomial.X : F[X]) ≠ 0 :=
      Polynomial.X_pow_sub_X_ne_zero Fintype.one_lt_card
    have hmid_ne : (Polynomial.X ^ (Fintype.card F - 1) - 1 : F[X]) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hX_mul; exact hbig_ne hX_mul.symm
    have hQ0 : Q ≠ 0 := by intro h0; rw [h0, mul_zero] at hQ; exact hmid_ne hQ
    have hroots_big := FiniteField.roots_X_pow_card_sub_X F
    have hroots_mul := Polynomial.roots_mul (mul_ne_zero Polynomial.X_ne_zero hmid_ne)
    rw [hX_mul, hroots_big, Polynomial.roots_X] at hroots_mul
    have hmid_card : (Polynomial.X ^ (Fintype.card F - 1) - 1 : F[X]).roots.card =
        Fintype.card F - 1 := by
      have hcard_eq := congrArg Multiset.card hroots_mul
      simp only [Finset.card_val, Finset.card_univ, Multiset.card_add,
        Multiset.card_singleton] at hcard_eq
      omega
    have hroots_gQ : (Polynomial.X ^ (Fintype.card F - 1) - 1 : F[X]).roots =
        g.roots + Q.roots := by rw [hQ, Polynomial.roots_mul (mul_ne_zero hg0 hQ0)]
    have hg_nat : g.natDegree = k - 1 := by
      have h1 : (1 : F[X]).natDegree < (Polynomial.X ^ (k - 1) : F[X]).natDegree := by
        rw [Polynomial.natDegree_one, Polynomial.natDegree_X_pow]; omega
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt h1, Polynomial.natDegree_X_pow]
    have hmid_nat : (Polynomial.X ^ (Fintype.card F - 1) - 1 : F[X]).natDegree =
        Fintype.card F - 1 := by
      have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
      have h1 : (1 : F[X]).natDegree <
          (Polynomial.X ^ (Fintype.card F - 1) : F[X]).natDegree := by
        rw [Polynomial.natDegree_one, Polynomial.natDegree_X_pow]; omega
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt h1, Polynomial.natDegree_X_pow]
    have hQ_nat : Q.natDegree = (Fintype.card F - 1) - (k - 1) := by
      have hnat := congrArg Polynomial.natDegree hQ
      rw [hmid_nat, Polynomial.natDegree_mul hg0 hQ0, hg_nat] at hnat; omega
    have hg_roots_card : g.roots.card = k - 1 := by
      have h1 : g.roots.card ≤ k - 1 := hg_nat ▸ Polynomial.card_roots' g
      have h2 : Q.roots.card ≤ (Fintype.card F - 1) - (k - 1) :=
        hQ_nat ▸ Polynomial.card_roots' Q
      have hsum : g.roots.card + Q.roots.card = Fintype.card F - 1 := by
        rw [← Multiset.card_add, ← hroots_gQ, hmid_card]
      have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
      have hle : k - 1 ≤ Fintype.card F - 1 := Nat.le_of_dvd (by omega) hdvd
      omega
    have hg_nodup : g.roots.Nodup := by
      have hnodup_big : (Finset.univ : Finset F).val.Nodup := Finset.nodup _
      rw [hroots_mul, Multiset.nodup_add] at hnodup_big
      have hnodup_mid := hnodup_big.2.1
      rw [hroots_gQ, Multiset.nodup_add] at hnodup_mid
      exact hnodup_mid.1
    let c : Fin n → F := evalPolyLinearMap F (fun i ↦ (α i : F)) (fun i ↦ (α i : F)) g
    have hc_mem : c ∈ cpQuotGRSCode F p k α := Submodule.mem_map_of_mem hg_mem
    have hc0 : c ≠ 0 := by
      intro h0
      have hsub : (⟨g, cpQuotPolySubspace_le_degreeLT F p k hg_mem⟩ : Polynomial.degreeLT F k) =
          ⟨0, Submodule.zero_mem _⟩ := by
        ext1
        exact injOn_evalPolyLinearMap_cpQuot F α.injective hk hg_mem (Submodule.zero_mem _)
          (by simpa [c] using h0)
      exact hg0 (congrArg Subtype.val hsub)
    let Z : Finset (Fin n) := Finset.univ.filter fun i ↦ c i = 0
    have hZ_equiv : Z ≃ {r : F // r ∈ g.roots.toFinset} :=
      { toFun := fun ⟨i, hi⟩ ↦ ⟨(α i : F), by
          rw [Finset.mem_filter] at hi
          have hci : (α i : F) * g.eval (α i : F) = 0 := hi.2
          have hev : g.eval (α i : F) = 0 := (mul_eq_zero.mp hci).resolve_left (α i).ne_zero
          exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hg0).mpr hev)⟩
        invFun := fun ⟨r, hr⟩ ↦
          have hr_root : r ∈ g.roots := Multiset.mem_toFinset.mp hr
          have hr0 : r ≠ 0 := by
            intro h0; have hev := (Polynomial.mem_roots hg0).mp hr_root
            rw [h0] at hev; simp [g, zero_pow (by omega : k - 1 ≠ 0)] at hev
          ⟨α.symm (Units.mk0 r hr0), by
            rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
            simp only [c, evalPolyLinearMap_apply, Equiv.apply_symm_apply, Units.val_mk0]
            rw [(Polynomial.mem_roots hg0).mp hr_root, mul_zero]⟩
        left_inv := fun ⟨i, _⟩ ↦ by ext; simp
        right_inv := fun ⟨r, _⟩ ↦ by ext; simp }
    have hZ_card : Z.card = k - 1 := by
      rw [← Fintype.card_coe Z, Fintype.card_congr hZ_equiv, Fintype.card_coe,
        Multiset.toFinset_card_of_nodup hg_nodup, hg_roots_card]
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (fun i ↦ c i = 0)
    rw [Finset.card_univ, Fintype.card_fin] at hpart
    have hwt : hammingNorm c = n - (k - 1) := by
      have hsum : Z.card + hammingNorm c = n := hpart
      omega
    have hmin_le : (cpQuotGRSCode F p k α : Set (Fin n → F)).hammingMinDist ≤ hammingNorm c :=
      Set.hammingMinDist_le_hammingNorm (cpQuotGRSCode F p k α).zero_mem hc_mem hc0
    omega

/-- **Counterexample to $d_{\min}(\mathcal{C}) = d$ when $p \mid k$ and $(k - 1) \mid (q - 1)$**:
for any field `F` with $\alpha : \mathrm{Fin} 3 \simeq F^\times$ (so $q = 4$, in particular
`GaloisField 2 2`), $p = 2, n = 3, k = 2$, we have $(k - 1) \mid (q - 1)$ ($1 \mid 3$) and
$d = n - k + 1 = 2$, yet $d_{\min}(\mathcal{C}) = 3$. -/
theorem cpQuotGRSCode_card_four_k2_counterexample (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] (α : Fin 3 ≃ Fˣ) :
    (2 - 1) ∣ (Fintype.card F - 1) ∧ 2 ∣ 2 ∧
      (cpQuotGRSCode F 2 2 α : Set (Fin 3 → F)).hammingMinDist = 3 ∧
      3 - 2 + 1 < (cpQuotGRSCode F 2 2 α : Set (Fin 3 → F)).hammingMinDist := by
  have hub : (cpQuotGRSCode F 2 2 α : Set (Fin 3 → F)).hammingMinDist ≤ (3 - 2 + 1) + 2 / 2 :=
    hammingMinDist_cpQuotGRSCode_le F Nat.prime_two α.injective (by omega) (by omega)
  norm_num at hub
  have hne : cpQuotGRSCode F 2 2 α ≠ ⊥ :=
    cpQuotGRSCode_ne_bot F (k := 2) Nat.prime_two α.injective (by omega) (by omega)
  have hne_add : (cpQuotGRSCode F 2 2 α).toAddSubgroup ≠ ⊥ :=
    fun h ↦ hne (Submodule.toAddSubgroup_injective h)
  have hlb : 3 ≤ (cpQuotGRSCode F 2 2 α : Set (Fin 3 → F)).hammingMinDist := by
    have hlb' : 3 ≤ ((cpQuotGRSCode F 2 2 α).toAddSubgroup : Set (Fin 3 → F)).hammingMinDist := by
      rw [Set.le_hammingMinDist_iff_hammingNorm hne_add]
      intro x hx hx0
      rw [Submodule.mem_toAddSubgroup, mem_cpQuotGRSCode] at hx
      obtain ⟨g, hg, hgx⟩ := hx
      have hg_const : g = Polynomial.C (g.coeff 0) := by
        ext m; rw [Polynomial.coeff_C]
        rcases m with _ | m
        · simp
        · rw [ite_eq_right (Nat.succ_ne_zero m)]
          rcases m with _ | m
          · simpa using hg.2 0
          · exact (Polynomial.degree_lt_iff_coeff_zero g 2).mp
              (Polynomial.mem_degreeLT.mp hg.1) (m + 2) (by omega)
      have hc0 : g.coeff 0 ≠ 0 := by
        intro hc; apply hx0; ext i
        rw [← hgx i, hg_const, hc, map_zero, Polynomial.eval_zero, mul_zero, Pi.zero_apply]
      have hsupp : (Finset.univ.filter fun i : Fin 3 ↦ x i ≠ 0) = Finset.univ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        rw [← hgx i, hg_const, Polynomial.eval_C]; exact mul_ne_zero (α i).ne_zero hc0
      change 3 ≤ (Finset.univ.filter fun i : Fin 3 ↦ x i ≠ 0).card
      rw [hsupp, Finset.card_univ, Fintype.card_fin]
    simpa only [Submodule.coe_toAddSubgroup] using hlb'
  have hdmin3 : (cpQuotGRSCode F 2 2 α : Set (Fin 3 → F)).hammingMinDist = 3 := by omega
  exact ⟨one_dvd _, dvd_refl 2, hdmin3, by omega⟩

/-- Specialization of `cpQuotGRSCode_card_four_k2_counterexample` to `GaloisField 2 2`,
together with explicit non-vacuity `Nonempty (Fin 3 ≃ (GaloisField 2 2)ˣ)`. -/
theorem cpQuotGRSCode_gf4_k2_counterexample :
    Nonempty (Fin 3 ≃ (GaloisField 2 2)ˣ) ∧
      ∃ (instF : Fintype (GaloisField 2 2)) (instD : DecidableEq (GaloisField 2 2)),
        ∀ α : Fin 3 ≃ (GaloisField 2 2)ˣ,
          (2 - 1) ∣ (@Fintype.card (GaloisField 2 2) instF - 1) ∧ 2 ∣ 2 ∧
            (@Set.hammingMinDist (Fin 3) (fun _ ↦ GaloisField 2 2) _ (fun _ ↦ instD)
              (cpQuotGRSCode (GaloisField 2 2) 2 2 α : Set (Fin 3 → GaloisField 2 2))) = 3 ∧
            3 - 2 + 1 < (@Set.hammingMinDist (Fin 3) (fun _ ↦ GaloisField 2 2) _ (fun _ ↦ instD)
            (cpQuotGRSCode (GaloisField 2 2) 2 2 α : Set (Fin 3 → GaloisField 2 2))) := by
  classical
  let _ := Fintype.ofFinite (GaloisField 2 2)
  have hcard : Fintype.card (GaloisField 2 2)ˣ = Fintype.card (Fin 3) := by
    rw [Fintype.card_units, Fintype.card_fin, ← Nat.card_eq_fintype_card,
      GaloisField.card 2 2 (by norm_num)]
    norm_num
  exact ⟨⟨(Fintype.equivOfCardEq hcard).symm⟩,
    Fintype.ofFinite (GaloisField 2 2), Classical.typeDecidableEq (GaloisField 2 2),
    fun α ↦ @cpQuotGRSCode_card_four_k2_counterexample (GaloisField 2 2) _
      (Fintype.ofFinite _) (Classical.typeDecidableEq _) α⟩

end GRSMinDist

/-! ### 5. Minimum Distance of CP Codes and Counterexample over GF(8) -/

section CPMinDist

/-- General comparison bound $d_{\min}(\mathrm{CP}) \le d_{\min}(\mathcal{C})$ for any `0 < p`
and nontrivial character $\chi$. -/
theorem hammingMinDist_cpCodeSet_le_cpQuotGRSCode (F : Type*) [Field F] [DecidableEq F]
    {n p k : ℕ} (hp : 0 < p) (α : Fin n → Fˣ) {χ : AddChar F ℂ} (hχ : χ ≠ 1) :
    (cpCodeSet F p k (fun i ↦ (α i : F)) χ).hammingMinDist ≤
      (cpQuotGRSCode F p k α : Set (Fin n → F)).hammingMinDist := by
  classical
  let postChi : (Fin n → F) → (Fin n → ℂ) := fun c i ↦ χ (c i)
  have himg : cpCodeSet F p k (fun i ↦ (α i : F)) χ =
      postChi '' (cpQuotGRSCode F p k α : Set (Fin n → F)) :=
    cpCodeSet_eq_image_cpQuotGRSCode F hp α χ
  by_cases hbot : cpQuotGRSCode F p k α = ⊥
  · have hsub : (cpCodeSet F p k (fun i ↦ (α i : F)) χ).Subsingleton := by
      rw [himg, hbot, Submodule.bot_coe, Set.image_singleton]; exact Set.subsingleton_singleton
    rw [Set.hammingMinDist_eq_zero_of_subsingleton hsub]; exact Nat.zero_le _
  · have hne_add : (cpQuotGRSCode F p k α).toAddSubgroup ≠ ⊥ :=
      fun h ↦ hbot (Submodule.toAddSubgroup_injective h)
    obtain ⟨c, hc_mem, hc0, hc_wt⟩ := Set.exists_hammingNorm_eq_hammingMinDist hne_add
    rw [Submodule.mem_toAddSubgroup] at hc_mem
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hc0
    obtain ⟨y, hy⟩ := AddChar.ne_one_iff.mp hχ
    let lam : F := y * (c i₀)⁻¹
    have hlam_mem : lam • c ∈ cpQuotGRSCode F p k α := Submodule.smul_mem _ lam hc_mem
    have hw0 : postChi 0 ∈ cpCodeSet F p k (fun i ↦ (α i : F)) χ := by
      rw [himg]; exact ⟨0, (cpQuotGRSCode F p k α).zero_mem, rfl⟩
    have hw1 : postChi (lam • c) ∈ cpCodeSet F p k (fun i ↦ (α i : F)) χ := by
      rw [himg]; exact ⟨lam • c, hlam_mem, rfl⟩
    have hw_ne : postChi (lam • c) ≠ postChi 0 := by
      intro heq
      have h0 := congrFun heq i₀
      have hmul : lam * c i₀ = y := by simp [lam, mul_assoc, inv_mul_cancel₀ hi₀]
      have h0' : χ y = 1 := by simpa [postChi, hmul, AddChar.map_zero_eq_one] using h0
      exact hy h0'
    have hdist_le : hammingDist (postChi (lam • c)) (postChi 0) ≤ hammingNorm c := by
      rw [hammingDist, hammingNorm]
      refine Finset.card_le_card fun i hi ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, postChi, Pi.smul_apply,
        smul_eq_mul, Pi.zero_apply, AddChar.map_zero_eq_one] at hi ⊢
      intro hci; apply hi; rw [hci, mul_zero, AddChar.map_zero_eq_one]
    calc (cpCodeSet F p k (fun i ↦ (α i : F)) χ).hammingMinDist
        ≤ hammingDist (postChi (lam • c)) (postChi 0) := Set.hammingMinDist_le hw1 hw0 hw_ne
      _ ≤ hammingNorm c := hdist_le
      _ = (cpQuotGRSCode F p k α : Set (Fin n → F)).hammingMinDist := by
          simpa only [Submodule.coe_toAddSubgroup] using hc_wt

/-- Singleton-type upper bound $d_{\min}(\mathrm{CP}) \le (n - k + 1) + \lfloor k / p \rfloor$. -/
theorem hammingMinDist_cpCodeSet_le (F : Type*) [Field F]
    {n p k : ℕ} (hp : Nat.Prime p) {α : Fin n → Fˣ} (hα : Function.Injective α)
    (hk1 : 1 ≤ k) (hk : k ≤ n) {χ : AddChar F ℂ} (hχ : χ ≠ 1) :
    (cpCodeSet F p k (fun i ↦ (α i : F)) χ).hammingMinDist ≤ (n - k + 1) + k / p := by
  classical
  exact (hammingMinDist_cpCodeSet_le_cpQuotGRSCode F hp.pos α hχ).trans
    (hammingMinDist_cpQuotGRSCode_le F hp hα hk1 hk)

/-- Singleton-MDS equivalence for CP codes: whenever $|\mathrm{CP}| = q^{k - \lfloor k/p \rfloor}$
with $q = |F| \ge 2$ and $1 \le k \le n$, equality
$|\mathrm{CP}| = q^{n - d_{\min}(\mathrm{CP}) + 1}$ holds if and only if
$d_{\min}(\mathrm{CP}) = (n - k + 1) + \lfloor k / p \rfloor$. -/
theorem ncard_cpCodeSet_eq_pow_iff_hammingMinDist_eq (F : Type*) [Field F] [Fintype F]
    {n p k : ℕ} (hp : Nat.Prime p) {α : Fin n → Fˣ} (hα : Function.Injective α)
    (hk1 : 1 ≤ k) (hk : k ≤ n) {χ : AddChar F ℂ} (hχ : χ ≠ 1)
    (hsize : (cpCodeSet F p k (fun i ↦ (α i : F)) χ).ncard =
      Fintype.card F ^ (k - k / p)) :
    (cpCodeSet F p k (fun i ↦ (α i : F)) χ).ncard =
        Fintype.card F ^ (n - (cpCodeSet F p k (fun i ↦ (α i : F)) χ).hammingMinDist + 1) ↔
      (cpCodeSet F p k (fun i ↦ (α i : F)) χ).hammingMinDist = (n - k + 1) + k / p := by
  have hub : (cpCodeSet F p k (fun i ↦ (α i : F)) χ).hammingMinDist ≤ (n - k + 1) + k / p := by
    convert hammingMinDist_cpCodeSet_le F hp hα hk1 hk hχ
  have hkdiv : k / p < k := Nat.div_lt_self hk1 hp.one_lt
  rw [hsize, (Nat.pow_right_injective Fintype.one_lt_card).eq_iff]
  constructor <;> intro h <;> omega

/-- Over a prime field `F` of cardinality `p` (`q = p`), $d_{\min}(\mathrm{CP}) =
d_{\min}(\mathcal{C}) = n - k + 1$. -/
theorem hammingMinDist_cpCodeSet_of_card_eq_prime (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] {n p k : ℕ} (hp : Nat.Prime p) (hcard : Fintype.card F = p)
    {α : Fin n → Fˣ} (hα : Function.Injective α) (hk1 : 1 ≤ k) (hk : k ≤ n)
    {χ : AddChar F ℂ} (hχ : χ ≠ 1) :
    (cpCodeSet F p k (fun i ↦ (α i : F)) χ).hammingMinDist =
        (cpQuotGRSCode F p k α : Set (Fin n → F)).hammingMinDist ∧
      (cpCodeSet F p k (fun i ↦ (α i : F)) χ).hammingMinDist = n - k + 1 := by
  classical
  have hinj_χ := injective_addChar_of_card_eq_prime hp hcard hχ
  let postChi : (Fin n → F) → (Fin n → ℂ) := fun c i ↦ χ (c i)
  have himg : cpCodeSet F p k (fun i ↦ (α i : F)) χ =
      postChi '' (cpQuotGRSCode F p k α : Set (Fin n → F)) :=
    cpCodeSet_eq_image_cpQuotGRSCode F hp.pos α χ
  have heq_grs : (cpCodeSet F p k (fun i ↦ (α i : F)) χ).hammingMinDist =
      (cpQuotGRSCode F p k α : Set (Fin n → F)).hammingMinDist := by
    rw [himg]
    refine Set.hammingMinDist_image postChi fun c₁ _ c₂ _ _ ↦ ?_
    simp only [hammingDist, postChi]; congr 1; ext i; simp [hinj_χ.ne_iff]
  have hn_le : n ≤ p - 1 := by
    have hle := Fintype.card_le_of_injective α hα
    rw [Fintype.card_fin, Fintype.card_units, hcard] at hle; exact hle
  have hkp : k < p := by omega
  exact ⟨heq_grs, heq_grs.trans (hammingMinDist_cpQuotGRSCode_of_lt F hα hk1 hk hkp)⟩

/-- Over a prime field `F` of cardinality `p` (`q = p`) with $\alpha : \mathrm{Fin} n \simeq
F^\times$, the CP code attains the Singleton cardinality $p^{n - d_{\min}(\mathrm{CP}) + 1}$. -/
theorem ncard_cpCodeSet_of_card_eq_prime_eq_pow_sub (F : Type*) [Field F] [Fintype F]
    {n p k : ℕ} (hp : Nat.Prime p) (hcard : Fintype.card F = p)
    (α : Fin n ≃ Fˣ) (hk1 : 1 ≤ k) (hk : k ≤ n) {χ : AddChar F ℂ} (hχ : χ ≠ 1) :
    (cpCodeSet F p k (fun i ↦ (α i : F)) χ).ncard =
      p ^ (n - (cpCodeSet F p k (fun i ↦ (α i : F)) χ).hammingMinDist + 1) := by
  classical
  have hn_eq : n = p - 1 := by
    have := Fintype.card_congr α; rw [Fintype.card_fin, Fintype.card_units, hcard] at this
    exact this
  have hkp : k < p := by omega
  have hrange : Set.range (fun i : Fin n ↦ (α i : F)) = {x : F | x ≠ 0} := by
    ext x; simp only [Set.mem_range, Set.mem_ofPred_eq]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (α i).ne_zero, fun hx0 ↦ ⟨α.symm (Units.mk0 x hx0), by simp⟩⟩
  have hncard := ncard_cpCodeSet_of_card_eq_prime hp hcard hrange hkp hχ
  have hdmin := (hammingMinDist_cpCodeSet_of_card_eq_prime F hp hcard α.injective hk1 hk hχ).2
  have hkdiv : k / p = 0 := Nat.div_eq_of_lt hkp
  rw [hncard, hdmin, hkdiv, Nat.sub_zero]; congr 1; omega

/-- **Counterexample to $d_{\min}(\mathrm{CP}) = d_{\min}(\mathcal{C})$ and MDS optimality for
$q > p$ with $k < p$**: for any field `F` of characteristic `2` and cardinality `8` (in particular
`GaloisField 2 3`) with $p = 2, n = 7, k = 1 < 2$, we have $d_{\min}(\mathcal{C}) = 7$, yet for
every nontrivial additive character $\chi$, $d_{\min}(\mathrm{CP}) \le 4 < 7$. -/
theorem cpCodeSet_card_eight_k1_counterexample (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] [CharP F 2] (hcard8 : Fintype.card F = 8) (α : Fin 7 ≃ Fˣ)
    {χ : AddChar F ℂ} (hχ : χ ≠ 1) :
    1 < 2 ∧
      (cpQuotGRSCode F 2 1 α : Set (Fin 7 → F)).hammingMinDist = 7 ∧
      (cpCodeSet F 2 1 (fun i ↦ (α i : F)) χ).hammingMinDist ≤ 4 ∧
      (cpCodeSet F 2 1 (fun i ↦ (α i : F)) χ).hammingMinDist <
        (cpQuotGRSCode F 2 1 α : Set (Fin 7 → F)).hammingMinDist := by
  have hgrs7 : (cpQuotGRSCode F 2 1 α : Set (Fin 7 → F)).hammingMinDist = 7 := by
    simpa using hammingMinDist_cpQuotGRSCode_of_lt F α.injective le_rfl (by omega) (by omega)
  have hsq : ∀ x : F, χ x = 1 ∨ χ x = -1 := by
    intro x; apply sq_eq_one_iff.mp
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul,
      AddChar.map_zero_eq_one]
  let S₁ : Finset F := Finset.univ.filter fun x ↦ χ x = 1
  let S₂ : Finset F := Finset.univ.filter fun x ↦ ¬ χ x = 1
  have hpart_field := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset F)) (fun x ↦ χ x = 1)
  rw [Finset.card_univ, hcard8] at hpart_field; change S₁.card + S₂.card = 8 at hpart_field
  have hsum_split : (∑ x ∈ S₁, χ x) + (∑ x ∈ S₂, χ x) = 0 := by
    simpa [S₁, S₂] using (Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset F) (fun x ↦ χ x = 1) χ).trans (AddChar.sum_eq_zero_of_ne_one hχ)
  have hsum1 : ∑ x ∈ S₁, χ x = (S₁.card : ℂ) := by
    rw [Finset.sum_congr rfl fun x hx ↦ (Finset.mem_filter.mp hx).2, Finset.sum_const,
      nsmul_eq_mul, mul_one]
  have hsum2 : ∑ x ∈ S₂, χ x = -(S₂.card : ℂ) := by
    rw [Finset.sum_congr rfl fun x hx ↦ (hsq x).resolve_left (Finset.mem_filter.mp hx).2,
      Finset.sum_const, nsmul_eq_mul, mul_neg_one]
  rw [hsum1, hsum2, ← sub_eq_add_neg, sub_eq_zero] at hsum_split
  have hS12 : S₁.card = S₂.card := Nat.cast_injective hsum_split
  have hS2_card : S₂.card = 4 := by omega
  have hX_mem : (Polynomial.X : F[X]) ∈ cpMsgPolySubspace F 2 1 := by
    refine ⟨?_, fun j ↦ ?_⟩
    · rw [msgPolySubspace_def, Polynomial.mem_degreeLT, Polynomial.degree_X]
      exact WithBot.coe_lt_coe.mpr (by omega)
    · rw [Polynomial.coeff_X]; exact ite_eq_right (by omega)
  let w₀ : Fin 7 → ℂ := cpEncode (fun i ↦ (α i : F)) χ 0
  let wX : Fin 7 → ℂ := cpEncode (fun i ↦ (α i : F)) χ Polynomial.X
  have hw₀ : w₀ ∈ cpCodeSet F 2 1 (fun i ↦ (α i : F)) χ := ⟨0, Submodule.zero_mem _, rfl⟩
  have hwX : wX ∈ cpCodeSet F 2 1 (fun i ↦ (α i : F)) χ := ⟨Polynomial.X, hX_mem, rfl⟩
  let D : Finset (Fin 7) := Finset.univ.filter fun i ↦ wX i ≠ w₀ i
  have hD_equiv : D ≃ {x : F // x ∈ S₂} :=
    { toFun := fun ⟨i, hi⟩ ↦ ⟨(α i : F), by
        rw [Finset.mem_filter] at hi; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        simpa [wX, w₀, cpEncode_apply, AddChar.map_zero_eq_one] using hi.2⟩
      invFun := fun ⟨x, hx⟩ ↦
        have hx0 : x ≠ 0 := by
          intro h0; have hne := (Finset.mem_filter.mp hx).2
          rw [h0, AddChar.map_zero_eq_one] at hne; exact hne rfl
        ⟨α.symm (Units.mk0 x hx0), by
          rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
          have hne := (Finset.mem_filter.mp hx).2
          simpa [wX, w₀, cpEncode_apply, AddChar.map_zero_eq_one] using hne⟩
      left_inv := fun ⟨i, _⟩ ↦ by ext; simp
      right_inv := fun ⟨x, _⟩ ↦ by ext; simp }
  have hD_card : D.card = 4 := by
    rw [← Fintype.card_coe D, Fintype.card_congr hD_equiv, Fintype.card_coe, hS2_card]
  have hw_ne : wX ≠ w₀ := by
    intro heq; have hD0 : D = ∅ := by ext i; simp [D, heq]
    rw [hD0, Finset.card_empty] at hD_card; omega
  have hdist4 : hammingDist wX w₀ = 4 := hD_card
  have hmin_le : (cpCodeSet F 2 1 (fun i ↦ (α i : F)) χ).hammingMinDist ≤ 4 :=
    hdist4 ▸ Set.hammingMinDist_le hwX hw₀ hw_ne
  exact ⟨by omega, hgrs7, hmin_le, by omega⟩

/-- Specialization of `cpCodeSet_card_eight_k1_counterexample` to `GaloisField 2 3`, together
with explicit non-vacuity `Nonempty (Fin 7 ≃ (GaloisField 2 3)ˣ)`. -/
theorem cpCodeSet_gf8_k1_counterexample :
    Nonempty (Fin 7 ≃ (GaloisField 2 3)ˣ) ∧
      ∃ (_ : Fintype (GaloisField 2 3)) (instD : DecidableEq (GaloisField 2 3)),
        ∀ (α : Fin 7 ≃ (GaloisField 2 3)ˣ) {χ : AddChar (GaloisField 2 3) ℂ}, χ ≠ 1 →
          1 < 2 ∧
            (@Set.hammingMinDist (Fin 7) (fun _ ↦ GaloisField 2 3) _ (fun _ ↦ instD)
              (cpQuotGRSCode (GaloisField 2 3) 2 1 α : Set (Fin 7 → GaloisField 2 3))) = 7 ∧
            (cpCodeSet (GaloisField 2 3) 2 1 (fun i ↦ (α i : GaloisField 2 3)) χ).hammingMinDist ≤
              4 ∧
            (cpCodeSet (GaloisField 2 3) 2 1 (fun i ↦ (α i : GaloisField 2 3)) χ).hammingMinDist <
              (@Set.hammingMinDist (Fin 7) (fun _ ↦ GaloisField 2 3) _ (fun _ ↦ instD)
                (cpQuotGRSCode (GaloisField 2 3) 2 1 α : Set (Fin 7 → GaloisField 2 3))) := by
  classical
  let _ := Fintype.ofFinite (GaloisField 2 3)
  have hcard : Fintype.card (GaloisField 2 3) = 8 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 3 (by norm_num)]; norm_num
  have hucard : Fintype.card (GaloisField 2 3)ˣ = Fintype.card (Fin 7) := by
    rw [Fintype.card_units, hcard, Fintype.card_fin]
  exact ⟨⟨(Fintype.equivOfCardEq hucard).symm⟩,
    Fintype.ofFinite (GaloisField 2 3), Classical.typeDecidableEq (GaloisField 2 3),
    fun α {χ} hχ ↦ cpCodeSet_card_eight_k1_counterexample (GaloisField 2 3) hcard α hχ⟩

end CPMinDist

end

end Papers.arxiv_2407_03606
