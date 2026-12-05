module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. V. Bavula, "$\D$-locally nilpotent
   algebras, their ideal structure and simplicity criteria", arXiv:2406.07569,
   https://arxiv.org/abs/2406.07569. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Pi
public import Papers.arxiv_2406_07569.IdealStructure
public import Papers.arxiv_2406_07569.Localization

/-!
# Canonical Form of Differential Operators and the $\mathcal{D}(A)$-Module $A$

This module formalizes the canonical-form expansion of differential operators and the
$\mathcal{D}(A)$-module and ideal correspondence theory of Section 3 of V. V. Bavula,
arXiv:2406.07569v1, in Lean under standard Lean axioms:

1. **Canonical form of differential operators**: commuting multi-commutators
   $\mathrm{ad}_x^\alpha = \prod_{l \in \Lambda} \mathrm{ad}_{l_{x_l}}^{\alpha_l}$, filtration
   order drop, unfiltered and order-$i$ binomial expansions on monomials $x^\alpha$, and uniqueness
   of $i$-th order differential operators from $\{\mathrm{ad}_x^\alpha(\delta)(1)\}$ on finitely
   generated commutative algebras.
2. **The left $\mathcal{D}(A)$-module $A$ and ideals containing $\mathcal{D}(A)_{[0]}$**: the
   direct-sum decomposition $\mathcal{D}(A) = A \oplus \mathcal{D}(A)_{[0]}$, the quotient
   isomorphism $\mathcal{D}(A) / \mathcal{D}(A)_{[0]} \simeq_{\mathcal{D}(A)} A$, the action ideal
   $\mathcal{D}(A)_{[0]} * A$, the order isomorphism $\mathrm{Sub}_{\mathcal{D}(A)}(A) \simeq
   \mathcal{I}(A, \mathcal{D}(A)\text{-}\mathrm{st.})$, the simplicity criterion for $A$ as a left
   $\mathcal{D}(A)$-module, and the order isomorphism between $\mathcal{D}(A)$-stable ideals of $A$
   containing $\mathcal{D}(A)_{[0]} * A$ and two-sided ideals of $\mathcal{D}(A)$ containing
   $\mathcal{D}(A)_{[0]}$, together with the $K = A = \mathbb{Q}$ witness distinguishing
   $\mathcal{D}(A)_{[0]} * A$ from the un-subscripted $\mathcal{D}(A) * A$.

## Main declarations

- `Papers.«arxiv-2406.07569».adMulti`, `Papers.«arxiv-2406.07569».diffOp_canonical_form`,
  `Papers.«arxiv-2406.07569».diffOp_eq_iff_adMulti_apply_one_eq`,
  `Papers.«arxiv-2406.07569».diffOp_eq_iff_forall_adMulti_apply_one_eq`.
- `Papers.«arxiv-2406.07569».diffOpAnnOne`, `Papers.«arxiv-2406.07569».diffOpAnnOneActIdeal`,
  `Papers.«arxiv-2406.07569».isCompl_diffOpConstSubmodule_diffOpAnnOne`,
  `Papers.«arxiv-2406.07569».diffOpQuotAnnOneLinearEquiv`,
  `Papers.«arxiv-2406.07569».mem_span_diffOpAnnOne_iff`,
  `Papers.«arxiv-2406.07569».diffOpSubmoduleOrderIso`,
  `Papers.«arxiv-2406.07569».isSimpleModule_diffOpSubalgebra_iff`,
  `Papers.«arxiv-2406.07569».diffOpIdealContainingAnnOneOrderIso`,
  `Papers.«arxiv-2406.07569».diffOp_act_ne_diffOpAnnOneActIdeal_rat`.

## Source correspondence

- Source preprint: V. V. Bavula, arXiv:2406.07569v1 (`main.tex` lines 1854–1893, 1908–1929).
- `\label{DA=ADA0}`: `isCompl_diffOpConstSubmodule_diffOpAnnOne`, `diffOpQuotAnnOneLinearEquiv`.
- `\label{DD0D}`: `mem_span_diffOpAnnOne_iff`, `span_diffOpAnnOne_comap_eq`.
- `\label{A3Jan20}`: `diffOpSubmoduleOrderIso`, `isSimpleModule_diffOpSubalgebra_iff`,
  `diffOpIdealContainingAnnOneOrderIso`, `diffOpIdealContainingAnnOneOrderIso_least`,
  `diffOp_act_ne_diffOpAnnOneActIdeal_rat`.
- `\label{4Jan20}`: `diffOp_canonical_form`, `diffOp_eq_iff_adMulti_apply_one_eq`,
  `diffOp_eq_iff_forall_adMulti_apply_one_eq`.

## Formalization notes

- In Equation (`\label{DD0D}`) and Proposition `\label{A3Jan20}`(3) (`main.tex` lines 1864, 1869,
  1878), `$\mathcal{D}(A) * A$` omits the subscript `${}_{[0]}$` written in the proof (`main.tex`
  line 1886: `$\mathfrak{b} = \mathcal{D}_{[0]} * A$`); over $K = A = \mathbb{Q}$,
  $\mathcal{D}(\mathbb{Q}) * \mathbb{Q} = \mathbb{Q}$ whereas
  $\mathbb{Q} \cap (\mathcal{D}(\mathbb{Q})_{[0]}) = \mathcal{D}(\mathbb{Q})_{[0]} * \mathbb{Q} = 0$
  (`diffOp_act_ne_diffOpAnnOneActIdeal_rat`).
-/

public section

namespace Papers.arxiv_2406_07569

/-! ### 1. Canonical form of a differential operator -/

section CanonicalForm

variable {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]

/-- Inner derivations by left multiplication operators on a commutative algebra commute. -/
theorem commute_innerDer_lmul (a b : A) :
    Commute (innerDer (K := K) (Algebra.lmul K A a))
      (innerDer (K := K) (Algebra.lmul K A b)) := by
  ext P x
  simp only [mul_apply_eq_comp, innerDer_apply, LinearMap.sub_apply]
  change a * (b * P x - P (b * x)) - (b * P (a * x) - P (b * (a * x))) =
    b * (a * P x - P (a * x)) - (a * P (b * x) - P (a * (b * x)))
  rw [mul_sub, mul_sub, mul_left_comm a b (P x), congrArg P (mul_left_comm b a x)]
  abel

/-- Left post-composition `P ↦ l_a ∘ P` commutes with `innerDer (Algebra.lmul K A b)`. -/
theorem commute_lmul_comp_innerDer_lmul (a b : A) :
    Commute (Algebra.lmul K (Module.End K A) (Algebra.lmul K A a))
      (innerDer (K := K) (Algebra.lmul K A b)) := by
  ext P x
  simp only [mul_apply_eq_comp, innerDer_apply, LinearMap.sub_apply]
  change a * (b * P x - P (b * x)) = b * (a * P x) - a * P (b * x)
  rw [mul_sub, mul_left_comm a b (P x)]

/-- Pairwise commutativity of powers of `innerDer (Algebra.lmul K A (x l))` on any `s : Finset Λ`.
-/
theorem pairwise_commute_innerDer_lmul_pow {Λ : Type*} (x : Λ → A) (α : Λ → ℕ)
    (s : Finset Λ) :
    (s : Set Λ).Pairwise (Function.onFun Commute
      fun l ↦ innerDer (K := K) (Algebra.lmul K A (x l)) ^ α l) :=
  fun _ _ _ _ _ ↦ (commute_innerDer_lmul (K := K) (x _) (x _)).pow_pow _ _

/-- Multi-commutator $\mathrm{ad}_x^\alpha = \prod_{l \in \Lambda} \mathrm{ad}_{l_{x_l}}^{\alpha_l}$
on $\mathrm{End}_K(A)$ for a finite family $x : \Lambda \to A$ and
$\alpha : \Lambda \to \mathbb{N}$. -/
def adMulti {Λ : Type*} [Fintype Λ] (x : Λ → A) (α : Λ → ℕ) :
    Module.End K (Module.End K A) :=
  Finset.univ.noncommProd (fun l ↦ innerDer (K := K) (Algebra.lmul K A (x l)) ^ α l)
    (pairwise_commute_innerDer_lmul_pow x α Finset.univ)

theorem adMulti_def {Λ : Type*} [Fintype Λ] (x : Λ → A) (α : Λ → ℕ) :
    adMulti (K := K) x α =
      Finset.univ.noncommProd (fun l ↦ innerDer (K := K) (Algebra.lmul K A (x l)) ^ α l)
        (pairwise_commute_innerDer_lmul_pow x α Finset.univ) := by
  rfl

private lemma finset_noncommProd_eq_one {ι M : Type*} [Monoid M] (s : Finset ι) (f : ι → M)
    (hc : (s : Set ι).Pairwise (Function.onFun Commute f)) (h1 : ∀ i ∈ s, f i = 1) :
    s.noncommProd f hc = 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha,
      h1 a (Finset.mem_insert_self a s), one_mul]
    exact ih _ fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi)

@[simp, grind =]
theorem adMulti_zero {Λ : Type*} [Fintype Λ] (x : Λ → A) :
    adMulti (K := K) x 0 = 1 :=
  finset_noncommProd_eq_one _ _ _ fun _ _ ↦ pow_zero _

private lemma commute_innerDer_pow_noncommProd {Λ : Type*} (x : Λ → A) (a : A) (n : ℕ)
    (γ : Λ → ℕ) (s : Finset Λ) :
    Commute (innerDer (K := K) (Algebra.lmul K A a) ^ n)
      (s.noncommProd (fun m ↦ innerDer (K := K) (Algebra.lmul K A (x m)) ^ γ m)
        (pairwise_commute_innerDer_lmul_pow x γ s)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert m t hm ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hm]
    exact ((commute_innerDer_lmul (K := K) a (x m)).pow_pow n (γ m)).mul_right ih

/-- Additivity in the multi-index: $\mathrm{ad}_x^{\alpha + \beta} = \mathrm{ad}_x^\alpha \circ
\mathrm{ad}_x^\beta$. -/
theorem adMulti_add {Λ : Type*} [Fintype Λ] (x : Λ → A) (α β : Λ → ℕ) :
    adMulti (K := K) x (α + β) = adMulti (K := K) x α * adMulti (K := K) x β := by
  classical
  suffices ∀ s : Finset Λ,
      s.noncommProd (fun l ↦ innerDer (K := K) (Algebra.lmul K A (x l)) ^ (α + β) l)
        (pairwise_commute_innerDer_lmul_pow x (α + β) s) =
      s.noncommProd (fun l ↦ innerDer (K := K) (Algebra.lmul K A (x l)) ^ α l)
        (pairwise_commute_innerDer_lmul_pow x α s) *
      s.noncommProd (fun l ↦ innerDer (K := K) (Algebra.lmul K A (x l)) ^ β l)
        (pairwise_commute_innerDer_lmul_pow x β s) from
    this Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => simp
  | insert l s hl ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hl,
      Finset.noncommProd_insert_of_notMem _ _ _ _ hl,
      Finset.noncommProd_insert_of_notMem _ _ _ _ hl, ih, Pi.add_apply, pow_add]
    set u := innerDer (K := K) (Algebra.lmul K A (x l)) ^ α l
    set v := innerDer (K := K) (Algebra.lmul K A (x l)) ^ β l
    set pα := s.noncommProd (fun m ↦ innerDer (K := K) (Algebra.lmul K A (x m)) ^ α m)
      (pairwise_commute_innerDer_lmul_pow x α s)
    set pβ := s.noncommProd (fun m ↦ innerDer (K := K) (Algebra.lmul K A (x m)) ^ β m)
      (pairwise_commute_innerDer_lmul_pow x β s)
    have hvpα : v * pα = pα * v := (commute_innerDer_pow_noncommProd x (x l) (β l) α s).eq
    rw [mul_assoc u v (pα * pβ), ← mul_assoc v pα pβ, hvpα, mul_assoc pα v pβ, ← mul_assoc u]

@[simp, grind =]
theorem adMulti_single {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (x : Λ → A) (l : Λ) (n : ℕ) :
    adMulti (K := K) x (Pi.single l n) = innerDer (K := K) (Algebra.lmul K A (x l)) ^ n := by
  rw [adMulti_def, ← Finset.insert_erase (Finset.mem_univ l),
    Finset.noncommProd_insert_of_notMem _ _ _ _ (Finset.notMem_erase l Finset.univ)]
  have h1 : (Finset.univ.erase l).noncommProd
      (fun m ↦ innerDer (K := K) (Algebra.lmul K A (x m)) ^ Pi.single l n m)
      (pairwise_commute_innerDer_lmul_pow x (Pi.single l n) _) = 1 :=
    finset_noncommProd_eq_one _ _ _ fun m hm ↦ by
      rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hm), pow_zero]
  rw [h1, mul_one, Pi.single_eq_same]

/-- Left multiplication by `a : A` commutes with `adMulti x α`. -/
theorem adMulti_lmul_mul {Λ : Type*} [Fintype Λ] (x : Λ → A) (α : Λ → ℕ) (a : A)
    (P : Module.End K A) :
    adMulti (K := K) x α (Algebra.lmul K A a * P) =
      Algebra.lmul K A a * adMulti (K := K) x α P := by
  classical
  suffices ∀ s : Finset Λ,
      Commute (Algebra.lmul K (Module.End K A) (Algebra.lmul K A a))
        (s.noncommProd (fun l ↦ innerDer (K := K) (Algebra.lmul K A (x l)) ^ α l)
          (pairwise_commute_innerDer_lmul_pow x α s)) from
    LinearMap.congr_fun (this Finset.univ).eq.symm P
  intro s
  induction s using Finset.induction with
  | empty => simp
  | insert l s hl ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hl]
    exact ((commute_lmul_comp_innerDer_lmul (K := K) a (x l)).pow_right (α l)).mul_right ih

private lemma innerDer_lmul_pow_mem_diffOpFiltration (a : A) :
    ∀ (n i : ℕ) {δ : Module.End K A}, δ ∈ diffOpFiltration K A i →
      (innerDer (K := K) (Algebra.lmul K A a) ^ n) δ ∈ diffOpFiltration K A (i - n)
  | 0, i, _, hδ => by simpa using hδ
  | n + 1, 0, δ, hδ => by
    have h0 : innerDer (K := K) (Algebra.lmul K A a) δ = 0 := by
      rw [← locNilpotentAlgFiltration_end_eq_diffOpFiltration 0,
        mem_locNilpotentAlgFiltration_zero_iff] at hδ
      exact hδ _ ⟨a, rfl⟩
    rw [pow_succ, mul_apply_eq_comp, h0, map_zero]
    exact zero_mem _
  | n + 1, i + 1, δ, hδ => by
    have h1 : innerDer (K := K) (Algebra.lmul K A a) δ ∈ diffOpFiltration K A i := by
      rw [← locNilpotentAlgFiltration_end_eq_diffOpFiltration (i + 1),
        mem_locNilpotentAlgFiltration_succ_iff] at hδ
      rw [← locNilpotentAlgFiltration_end_eq_diffOpFiltration i]
      exact hδ _ ⟨a, rfl⟩
    rw [pow_succ, mul_apply_eq_comp, Nat.succ_sub_succ_eq_sub]
    exact innerDer_lmul_pow_mem_diffOpFiltration a n i h1

/-- An $n$-th iterated commutator $\mathrm{ad}_{l_a}^n(\delta)$ vanishes whenever $\delta \in
\mathcal{D}(A)_i$ and $i < n$. -/
theorem innerDer_lmul_pow_eq_zero_of_lt (a : A) :
    ∀ {n i : ℕ} {δ : Module.End K A}, δ ∈ diffOpFiltration K A i → i < n →
      (innerDer (K := K) (Algebra.lmul K A a) ^ n) δ = 0
  | 0, _, _, _, hlt => absurd hlt (Nat.not_lt_zero _)
  | n + 1, 0, δ, hδ, _ => by
    have h0 : innerDer (K := K) (Algebra.lmul K A a) δ = 0 := by
      rw [← locNilpotentAlgFiltration_end_eq_diffOpFiltration 0,
        mem_locNilpotentAlgFiltration_zero_iff] at hδ
      exact hδ _ ⟨a, rfl⟩
    rw [pow_succ, mul_apply_eq_comp, h0, map_zero]
  | n + 1, i + 1, δ, hδ, hlt => by
    have h1 : innerDer (K := K) (Algebra.lmul K A a) δ ∈ diffOpFiltration K A i := by
      rw [← locNilpotentAlgFiltration_end_eq_diffOpFiltration (i + 1),
        mem_locNilpotentAlgFiltration_succ_iff] at hδ
      rw [← locNilpotentAlgFiltration_end_eq_diffOpFiltration i]
      exact hδ _ ⟨a, rfl⟩
    rw [pow_succ, mul_apply_eq_comp]
    exact innerDer_lmul_pow_eq_zero_of_lt a h1 (Nat.lt_of_succ_lt_succ hlt)

private lemma noncommProd_innerDer_mem_diffOpFiltration {Λ : Type*} (x : Λ → A) (β : Λ → ℕ)
    (s : Finset Λ) :
    ∀ {j : ℕ} {P : Module.End K A}, P ∈ diffOpFiltration K A j →
      (s.noncommProd (fun l ↦ innerDer (K := K) (Algebra.lmul K A (x l)) ^ β l)
        (pairwise_commute_innerDer_lmul_pow x β s)) P ∈
        diffOpFiltration K A (j - ∑ l ∈ s, β l) := by
  classical
  induction s using Finset.induction with
  | empty => intro j P hP; simpa using hP
  | insert l s hl ih =>
    intro j P hP
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hl, mul_apply_eq_comp,
      Finset.sum_insert hl, add_comm (β l), ← Nat.sub_sub]
    exact innerDer_lmul_pow_mem_diffOpFiltration (x l) (β l) _ (ih hP)

/-- `adMulti x β` lowers differential operator order from `i` to `i - ∑ l, β l`. -/
theorem adMulti_mem_diffOpFiltration {Λ : Type*} [Fintype Λ] (x : Λ → A) (β : Λ → ℕ)
    {i : ℕ} {δ : Module.End K A} (hδ : δ ∈ diffOpFiltration K A i) :
    adMulti (K := K) x β δ ∈ diffOpFiltration K A (i - ∑ l, β l) :=
  noncommProd_innerDer_mem_diffOpFiltration x β Finset.univ hδ

/-- `adMulti x β δ = 0` whenever `δ ∈ diffOpFiltration K A i` and `i < ∑ l, β l`. -/
theorem adMulti_eq_zero_of_lt {Λ : Type*} [Fintype Λ] (x : Λ → A) {β : Λ → ℕ} {i : ℕ}
    {δ : Module.End K A} (hδ : δ ∈ diffOpFiltration K A i) (hlt : i < ∑ l, β l) :
    adMulti (K := K) x β δ = 0 := by
  classical
  suffices ∀ (s : Finset Λ) {j : ℕ} {P : Module.End K A}, P ∈ diffOpFiltration K A j →
      j < ∑ l ∈ s, β l →
      (s.noncommProd (fun l ↦ innerDer (K := K) (Algebra.lmul K A (x l)) ^ β l)
        (pairwise_commute_innerDer_lmul_pow x β s)) P = 0
    from this Finset.univ hδ hlt
  intro s
  induction s using Finset.induction with
  | empty => intro j _ _ h; simp at h
  | insert l s hl ih =>
    intro j P hP hsum
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hl, mul_apply_eq_comp]
    rw [Finset.sum_insert hl] at hsum
    by_cases hs : j < ∑ m ∈ s, β m
    · rw [ih hP hs, map_zero]
    · exact innerDer_lmul_pow_eq_zero_of_lt (x l)
        (noncommProd_innerDer_mem_diffOpFiltration x β s hP) (by omega)

private lemma neg_adLeft_lmul_pow_eq (a : A) (k : ℕ) (δ : Module.End K A) :
    ((-adLeft (Algebra.lmul K A a)) ^ k) δ =
      (-1 : ℤ) ^ k • ((innerDer (K := K) (Algebra.lmul K A a) ^ k) δ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' (-adLeft _), mul_apply_eq_comp, ih, neg_adLeft_apply, pow_succ' (-1 : ℤ),
      mul_smul, neg_one_smul, pow_succ' (innerDer _), mul_apply_eq_comp]
    ext y
    simp only [LinearMap.neg_apply, LinearMap.sub_apply, mul_apply_eq_comp, innerDer_apply,
      LinearMap.smul_apply]
    change (((-1 : ℤ) ^ k • ((innerDer (K := K) (Algebra.lmul K A a) ^ k) δ)) (a * y)) -
      a * (((-1 : ℤ) ^ k • ((innerDer (K := K) (Algebra.lmul K A a) ^ k) δ)) y) =
      -((-1 : ℤ) ^ k • (a * ((innerDer (K := K) (Algebra.lmul K A a) ^ k) δ) y -
        ((innerDer (K := K) (Algebra.lmul K A a) ^ k) δ) (a * y)))
    simp only [LinearMap.smul_apply, smul_sub, mul_smul_comm]
    abel

private lemma apply_pow_mul_eq_sum_innerDer (a y : A) (m : ℕ) (δ : Module.End K A) :
    δ (a ^ m * y) = ∑ k ∈ Finset.range (m + 1),
      (-1 : ℤ) ^ k • (m.choose k • (((innerDer (K := K) (Algebra.lmul K A a) ^ k) δ) y *
        a ^ (m - k))) := by
  have hpow : Algebra.lmul K A (a ^ m) = (Algebra.lmul K A a) ^ m := map_pow _ a m
  have h1 := LinearMap.congr_fun (mul_pow_eq_sum_neg_adLeft (Algebra.lmul K A a) δ m) y
  change (δ * (Algebra.lmul K A a) ^ m) y = _ at h1
  rw [← hpow] at h1
  change δ (a ^ m * y) = _ at h1
  rw [h1, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [LinearMap.smul_apply, mul_apply_eq_comp, ← map_pow (Algebra.lmul K A) a (m - k),
    neg_adLeft_lmul_pow_eq]
  change m.choose k • (a ^ (m - k) * ((-1 : ℤ) ^ k •
    ((innerDer (K := K) (Algebra.lmul K A a) ^ k) δ) y)) = _
  rw [mul_smul_comm, mul_comm (a ^ (m - k)), smul_comm (m.choose k)]

/-- Unfiltered binomial-commutator expansion of $\delta(\prod_{l \in \Lambda} x_l^{\alpha_l})$ for
any $K$-linear endomorphism $\delta \in \mathrm{End}_K(A)$. -/
theorem end_apply_prod_pow_eq_sum {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (x : Λ → A) (α : Λ → ℕ) (δ : Module.End K A) :
    δ (∏ l : Λ, x l ^ α l) =
      ∑ β ∈ Fintype.piFinset (fun l ↦ Finset.range (α l + 1)),
        (-1 : ℤ) ^ (∑ l, β l) •
          ((∏ l : Λ, (α l).choose (β l)) •
            ((adMulti (K := K) x β δ) 1 * ∏ l : Λ, x l ^ (α l - β l))) := by
  let box (s : Finset Λ) : Finset (Λ → ℕ) :=
    Fintype.piFinset fun l ↦ if l ∈ s then Finset.range (α l + 1) else {0}
  suffices ∀ (s : Finset Λ) (P : Module.End K A),
      P (∏ l ∈ s, x l ^ α l) =
        ∑ β ∈ box s,
          (-1 : ℤ) ^ (∑ l, β l) •
            ((∏ l : Λ, (α l).choose (β l)) •
              ((adMulti (K := K) x β P) 1 * ∏ l ∈ s, x l ^ (α l - β l))) by
    simpa [box] using this Finset.univ δ
  intro s
  induction s using Finset.induction with
  | empty =>
    intro P
    have hbox : box ∅ = {0} := by
      ext β
      simp only [box, Finset.notMem_empty, ↓reduceIte, Fintype.mem_piFinset,
        Finset.mem_singleton]
      exact ⟨fun h ↦ funext h, fun h l ↦ h ▸ rfl⟩
    rw [Finset.prod_empty, hbox, Finset.sum_singleton]
    simp
  | insert l₀ s hl₀ ih =>
    intro P
    rw [Finset.prod_insert hl₀, apply_pow_mul_eq_sum_innerDer]
    simp_rw [ih]
    let e : (ℕ × (Λ → ℕ)) → (Λ → ℕ) := fun p ↦ p.2 + Pi.single l₀ p.1
    have hsum_bij :
        ∑ k ∈ Finset.range (α l₀ + 1),
          (-1 : ℤ) ^ k • ((α l₀).choose k •
            ((∑ β' ∈ box s, (-1 : ℤ) ^ (∑ l, β' l) •
              ((∏ l : Λ, (α l).choose (β' l)) •
                ((adMulti (K := K) x β'
                  ((innerDer (K := K) (Algebra.lmul K A (x l₀)) ^ k) P)) 1 *
                  ∏ l ∈ s, x l ^ (α l - β' l)))) * x l₀ ^ (α l₀ - k))) =
        ∑ p ∈ Finset.range (α l₀ + 1) ×ˢ box s,
          (-1 : ℤ) ^ (∑ l, e p l) •
            ((∏ l : Λ, (α l).choose (e p l)) •
              ((adMulti (K := K) x (e p) P) 1 *
                ∏ l ∈ insert l₀ s, x l ^ (α l - e p l))) := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_mul, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun β' hβ' ↦ ?_
      have hβ'0 : β' l₀ = 0 := by
        have hm := (Fintype.mem_piFinset.mp hβ') l₀
        simpa [hl₀] using hm
      have he_l₀ : e (k, β') l₀ = k := by simp [e, hβ'0]
      have he_ne : ∀ l ≠ l₀, e (k, β') l = β' l := fun l hne ↦ by
        simp [e, Pi.single_eq_of_ne hne]
      have hsum_e : ∑ l, e (k, β') l = k + ∑ l, β' l := by
        simp [e, Finset.sum_add_distrib, add_comm]
      have hchoose_e : ∏ l : Λ, (α l).choose (e (k, β') l) =
          (α l₀).choose k * ∏ l : Λ, (α l).choose (β' l) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l₀), he_l₀,
          ← Finset.mul_prod_erase Finset.univ (fun l ↦ (α l).choose (β' l)) (Finset.mem_univ l₀),
          hβ'0, Nat.choose_zero_right, one_mul]
        congr 1
        refine Finset.prod_congr rfl fun l hl ↦ by
          rw [he_ne l (Finset.ne_of_mem_erase hl)]
      have had_e : adMulti (K := K) x (e (k, β')) P =
          adMulti (K := K) x β' ((innerDer (K := K) (Algebra.lmul K A (x l₀)) ^ k) P) := by
        rw [show e (k, β') = β' + Pi.single l₀ k from rfl, adMulti_add, adMulti_single,
          mul_apply_eq_comp]
      have hprod_e : ∏ l ∈ insert l₀ s, x l ^ (α l - e (k, β') l) =
          x l₀ ^ (α l₀ - k) * ∏ l ∈ s, x l ^ (α l - β' l) := by
        rw [Finset.prod_insert hl₀, he_l₀]
        congr 1
        exact Finset.prod_congr rfl fun l hl ↦ by
          rw [he_ne l (ne_of_mem_of_not_mem hl hl₀)]
      rw [hsum_e, pow_add (-1 : ℤ) k (∑ l, β' l), mul_smul, hchoose_e, mul_smul, had_e,
        hprod_e, smul_mul_assoc, smul_mul_assoc, mul_assoc,
        mul_comm (∏ l ∈ s, x l ^ (α l - β' l)) (x l₀ ^ (α l₀ - k)), ← mul_assoc,
        smul_comm ((-1 : ℤ) ^ (∑ l, β' l)) ((α l₀).choose k)]
    rw [hsum_bij]
    refine Finset.sum_nbij' e (fun β ↦ (β l₀, Function.update β l₀ 0)) ?_ ?_ ?_ ?_
      (fun _ _ ↦ rfl)
    · rintro ⟨k, β'⟩ hp
      rcases Finset.mem_product.mp hp with ⟨hk, hβ'⟩
      rw [Fintype.mem_piFinset] at hβ' ⊢
      intro l
      rcases eq_or_ne l l₀ with rfl | hne
      · have h0 : β' l = 0 := by simpa [hl₀] using hβ' l
        simpa [e, h0] using hk
      · simpa [e, Pi.single_eq_of_ne hne, hne] using hβ' l
    · intro β hβ
      rw [Fintype.mem_piFinset] at hβ
      rw [Finset.mem_product, Fintype.mem_piFinset]
      refine ⟨by simpa using hβ l₀, fun l ↦ ?_⟩
      rcases eq_or_ne l l₀ with rfl | hne
      · simp [hl₀]
      · simpa [Function.update_of_ne hne, hne] using hβ l
    · rintro ⟨k, β'⟩ hp
      rcases Finset.mem_product.mp hp with ⟨_, hβ'⟩
      have h0 : β' l₀ = 0 := by simpa [hl₀] using Fintype.mem_piFinset.mp hβ' l₀
      refine Prod.ext (by simp [e, h0]) (funext fun l ↦ ?_)
      rcases eq_or_ne l l₀ with rfl | hne
      · simp [h0]
      · simp [e, Function.update_of_ne hne, Pi.single_eq_of_ne hne]
    · intro β _
      ext l
      rcases eq_or_ne l l₀ with rfl | hne
      · simp [e]
      · simp [e, Function.update_of_ne hne, Pi.single_eq_of_ne hne]

/-- Canonical expansion of an $i$-th order differential operator $\delta \in \mathcal{D}(A)_i$ on
monomials $\prod_{l \in \Lambda} x_l^{\alpha_l}$. -/
theorem diffOp_canonical_form {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (x : Λ → A)
    {i : ℕ} {δ : Module.End K A} (hδ : δ ∈ diffOpFiltration K A i) (α : Λ → ℕ) :
    δ (∏ l : Λ, x l ^ α l) =
      ∑ β ∈ {β ∈ Fintype.piFinset (fun l ↦ Finset.range (α l + 1)) | ∑ l, β l ≤ i},
        (-1 : ℤ) ^ (∑ l, β l) •
          ((∏ l : Λ, (α l).choose (β l)) •
            ((adMulti (K := K) x β δ) 1 * ∏ l : Λ, x l ^ (α l - β l))) := by
  rw [end_apply_prod_pow_eq_sum x α δ]
  refine (Finset.sum_subset (Finset.filter_subset _ _) fun β hβ hnot ↦ ?_).symm
  rw [Finset.mem_filter] at hnot
  have hlt : i < ∑ l, β l := by have := mt (And.intro hβ) hnot; omega
  rw [adMulti_eq_zero_of_lt x hδ hlt, LinearMap.zero_apply, zero_mul, smul_zero, smul_zero]

private lemma span_prod_pow_eq_top {Λ : Type*} [Fintype Λ] {x : Λ → A}
    (hgen : Algebra.adjoin K (Set.range x) = ⊤) :
    Submodule.span K {y : A | ∃ α : Λ → ℕ, y = ∏ l : Λ, x l ^ α l} = ⊤ := by
  classical
  let S : Set A := {y : A | ∃ α : Λ → ℕ, y = ∏ l : Λ, x l ^ α l}
  let M : Submodule K A := Submodule.span K S
  have h1 : (1 : A) ∈ M := Submodule.subset_span ⟨0, by simp⟩
  have hmul : ∀ u v : A, u ∈ M → v ∈ M → u * v ∈ M := by
    intro u v hu hv
    refine Submodule.span_induction
      (fun a ha ↦ ?_) (by simp)
      (fun a b _ _ ha hb ↦ by rw [add_mul]; exact M.add_mem ha hb)
      (fun r a _ ha ↦ by rw [smul_mul_assoc]; exact M.smul_mem r ha) hu
    obtain ⟨α, rfl⟩ := ha
    refine Submodule.span_induction
      (fun b hb ↦ ?_) (by simp)
      (fun a b _ _ ha hb ↦ by rw [mul_add]; exact M.add_mem ha hb)
      (fun r a _ ha ↦ by rw [mul_smul_comm]; exact M.smul_mem r ha) hv
    obtain ⟨β, rfl⟩ := hb
    exact Submodule.subset_span ⟨α + β, by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun l _ ↦ (pow_add (x l) (α l) (β l)).symm⟩
  let B : Subalgebra K A := M.toSubalgebra h1 hmul
  have htop : B = ⊤ := by
    rw [eq_top_iff, ← hgen, Algebra.adjoin_le_iff]
    rintro _ ⟨l₀, rfl⟩
    exact Submodule.subset_span ⟨Pi.single l₀ 1, by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l₀), Pi.single_eq_same, pow_one]
      have hrest : ∏ l ∈ Finset.univ.erase l₀, x l ^ Pi.single l₀ 1 l = 1 :=
        Finset.prod_eq_one fun l hl ↦ by
          rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hl), pow_zero]
      rw [hrest, mul_one]⟩
  rw [eq_top_iff]
  intro y _
  have hy : y ∈ B := htop ▸ Algebra.mem_top
  exact hy

/-- Two $i$-th order differential operators on an algebra generated by $\{x_l\}_{l \in \Lambda}$
are equal if and only if $\mathrm{ad}_x^\alpha(\delta_1)(1) = \mathrm{ad}_x^\alpha(\delta_2)(1)$
for all $|\alpha| \le i$. -/
theorem diffOp_eq_iff_adMulti_apply_one_eq {Λ : Type*} [Fintype Λ] {x : Λ → A}
    (hgen : Algebra.adjoin K (Set.range x) = ⊤) {i : ℕ} {δ₁ δ₂ : Module.End K A}
    (hδ₁ : δ₁ ∈ diffOpFiltration K A i) (hδ₂ : δ₂ ∈ diffOpFiltration K A i) :
    δ₁ = δ₂ ↔ ∀ α : Λ → ℕ, (∑ l, α l) ≤ i →
      adMulti (K := K) x α δ₁ 1 = adMulti (K := K) x α δ₂ 1 := by
  refine ⟨fun h α _ ↦ h ▸ rfl, fun h ↦ ?_⟩
  classical
  have hmon : ∀ α : Λ → ℕ, δ₁ (∏ l : Λ, x l ^ α l) = δ₂ (∏ l : Λ, x l ^ α l) := fun α ↦ by
    rw [diffOp_canonical_form x hδ₁ α, diffOp_canonical_form x hδ₂ α]
    refine Finset.sum_congr rfl fun β hβ ↦ ?_
    rw [h β (Finset.mem_filter.mp hβ).2]
  have hker : (⊤ : Submodule K A) ≤ LinearMap.ker (δ₁ - δ₂) := by
    rw [← span_prod_pow_eq_top hgen, Submodule.span_le]
    rintro _ ⟨α, rfl⟩
    simp [hmon α]
  ext y
  exact sub_eq_zero.mp (hker trivial)

/-- Two $i$-th order differential operators on an algebra generated by $\{x_l\}_{l \in \Lambda}$
are equal if and only if $\mathrm{ad}_x^\alpha(\delta_1)(1) = \mathrm{ad}_x^\alpha(\delta_2)(1)$
for all $\alpha \in \mathbb{N}^\Lambda$. -/
theorem diffOp_eq_iff_forall_adMulti_apply_one_eq {Λ : Type*} [Fintype Λ] {x : Λ → A}
    (hgen : Algebra.adjoin K (Set.range x) = ⊤) {i : ℕ} {δ₁ δ₂ : Module.End K A}
    (hδ₁ : δ₁ ∈ diffOpFiltration K A i) (hδ₂ : δ₂ ∈ diffOpFiltration K A i) :
    δ₁ = δ₂ ↔ ∀ α : Λ → ℕ, adMulti (K := K) x α δ₁ 1 = adMulti (K := K) x α δ₂ 1 :=
  ⟨fun h _ ↦ h ▸ rfl,
    fun h ↦ (diffOp_eq_iff_adMulti_apply_one_eq hgen hδ₁ hδ₂).mpr fun α _ ↦ h α⟩

end CanonicalForm

/-! ### 2. The $\mathcal{D}(A)$-module $A$ and ideals containing $\mathcal{D}(A)_{[0]}$ -/

section DiffOpModuleAndAnnOne

section GeneralAlgebra

variable {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]

/-- Canonical faithful left action of `diffOpSubalgebra K A` on `A`. -/
instance instFaithfulSMulDiffOpSubalgebra : FaithfulSMul (diffOpSubalgebra K A) A where
  eq_of_smul_eq_smul h := Subtype.ext (LinearMap.ext h)

/-- Left `A`-module structure on `diffOpSubalgebra K A` via `a • P = l_a ∘ P`. -/
instance instModuleLeftDiffOpSubalgebra : Module A (diffOpSubalgebra K A) :=
  Module.compHom (diffOpSubalgebra K A)
    (diffOpSubalgebraMap (K := K) (A := A) range_lmul_le_diffOpSubalgebra).toRingHom

@[simp, grind =]
theorem coe_smul_left_diffOpSubalgebra (a : A) (P : diffOpSubalgebra K A) :
    ((a • P : diffOpSubalgebra K A) : Module.End K A) = Algebra.lmul K A a * (P : Module.End K A) :=
  rfl

/-- Right `A`-module structure on `diffOpSubalgebra K A` via `op a • P = P ∘ l_a`. -/
instance instModuleRightDiffOpSubalgebra : Module Aᵐᵒᵖ (diffOpSubalgebra K A) :=
  Module.compHom (diffOpSubalgebra K A)
    (diffOpSubalgebraMap (K := K) (A := A) range_lmul_le_diffOpSubalgebra).toRingHom.op

@[simp, grind =]
theorem coe_op_smul_diffOpSubalgebra (a : A) (P : diffOpSubalgebra K A) :
    ((MulOpposite.op a • P : diffOpSubalgebra K A) : Module.End K A) =
      (P : Module.End K A) * Algebra.lmul K A a :=
  rfl

/-- Bimodule compatibility between left and right `A`-actions on `diffOpSubalgebra K A`. -/
instance instSMulCommClassDiffOpSubalgebra :
    SMulCommClass A Aᵐᵒᵖ (diffOpSubalgebra K A) where
  smul_comm a b P := Subtype.ext <| by
    obtain ⟨b, rfl⟩ := MulOpposite.op_surjective b
    exact mul_assoc (Algebra.lmul K A a) P.1 (Algebra.lmul K A b)

/-- Scalar tower `K → A → diffOpSubalgebra K A` on the left `A`-action. -/
instance instIsScalarTowerLeftDiffOpSubalgebra :
    IsScalarTower K A (diffOpSubalgebra K A) where
  smul_assoc k a P := Subtype.ext <| LinearMap.ext fun x ↦ by
    change (k • a) * P.1 x = k • (a * P.1 x)
    exact smul_mul_assoc k a (P.1 x)

/-- Left `A`-action compatibility `(a • P) * Q = a • (P * Q)` on `diffOpSubalgebra K A`. -/
instance instIsScalarTowerDiffOpSubalgebraSelf :
    IsScalarTower A (diffOpSubalgebra K A) (diffOpSubalgebra K A) where
  smul_assoc a P Q := Subtype.ext <| mul_assoc (Algebra.lmul K A a) P.1 Q.1

variable (K A) in
/-- Left ideal $\mathcal{D}(A)_{[0]} = \{P \in \mathcal{D}(A) \mid P(1) = 0\}$ annihilating
$1 \in A$. -/
def diffOpAnnOne : Submodule (diffOpSubalgebra K A) (diffOpSubalgebra K A) where
  carrier := {P : diffOpSubalgebra K A | (P : Module.End K A) 1 = 0}
  add_mem' {P Q} hP hQ := by change P.1 1 + Q.1 1 = 0; rw [hP, hQ, add_zero]
  zero_mem' := rfl
  smul_mem' Q {P} hP := by change Q.1 (P.1 1) = 0; rw [hP, map_zero]

@[simp, grind =]
theorem mem_diffOpAnnOne_iff {P : diffOpSubalgebra K A} :
    P ∈ diffOpAnnOne K A ↔ (P : Module.End K A) 1 = 0 := Iff.rfl

/-- Every $K$-derivation $\delta \in \mathrm{Der}_K(A)$ lies in $\mathcal{D}(A)_{[0]}$. -/
theorem derivation_mem_diffOpAnnOne (δ : Derivation K A A) :
    (⟨δ.toLinearMap, (mem_diffOpSubalgebra_iff K A).mpr ⟨1, δ.mem_differentialOperators_one⟩⟩ :
      diffOpSubalgebra K A) ∈ diffOpAnnOne K A :=
  δ.map_one_eq_zero

variable (K A) in
/-- Left $A$-submodule $A \cdot 1 \subseteq \mathcal{D}(A)$ of zero-order multiplication operators.
-/
def diffOpConstSubmodule : Submodule A (diffOpSubalgebra K A) where
  carrier := Set.range (diffOpSubalgebraMap (K := K) (A := A) range_lmul_le_diffOpSubalgebra)
  add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, map_add _ a b⟩
  zero_mem' := ⟨0, map_zero _⟩
  smul_mem' c := by rintro _ ⟨a, rfl⟩; exact ⟨c * a, map_mul _ c a⟩

@[simp, grind =]
theorem mem_diffOpConstSubmodule_iff {P : diffOpSubalgebra K A} :
    P ∈ diffOpConstSubmodule K A ↔
      ∃ a : A, diffOpSubalgebraMap range_lmul_le_diffOpSubalgebra a = P := Iff.rfl

/-- Direct-sum decomposition $\mathcal{D}(A) = A \oplus \mathcal{D}(A)_{[0]}$ as left $A$-modules.
-/
theorem isCompl_diffOpConstSubmodule_diffOpAnnOne :
    IsCompl (diffOpConstSubmodule K A) ((diffOpAnnOne K A).restrictScalars A) := by
  let ι := diffOpSubalgebraMap (K := K) (A := A) range_lmul_le_diffOpSubalgebra
  refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · ext P
    rw [Submodule.mem_inf, Submodule.mem_bot]
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ h.symm ▸ ⟨zero_mem _, zero_mem _⟩⟩
    obtain ⟨a, rfl⟩ := mem_diffOpConstSubmodule_iff.mp h1
    have h0 : (ι a : Module.End K A) 1 = 0 := h2
    have ha : a = 0 := by simpa [ι] using h0
    rw [ha, map_zero]
  · rw [eq_top_iff]
    intro P _
    have hsplit : P = ι (P.1 1) + (P - ι (P.1 1)) := (add_sub_cancel (ι (P.1 1)) P).symm
    rw [hsplit]
    refine Submodule.add_mem_sup ⟨P.1 1, rfl⟩ ?_
    change ((P - ι (P.1 1) : diffOpSubalgebra K A) : Module.End K A) 1 = 0
    change P.1 1 - P.1 1 * 1 = 0
    rw [mul_one, sub_self]

variable (K A) in
/-- Left $\mathcal{D}(A)$-module isomorphism $\mathcal{D}(A) \mathbin{\!/\!} \mathcal{D}(A)_{[0]}
\simeq_{\mathcal{D}(A)} A$ induced by $P \mapsto P(1)$. -/
def diffOpQuotAnnOneLinearEquiv :
    (diffOpSubalgebra K A ⧸ diffOpAnnOne K A) ≃ₗ[diffOpSubalgebra K A] A :=
  let ι := diffOpSubalgebraMap (K := K) (A := A) range_lmul_le_diffOpSubalgebra
  let ev : diffOpSubalgebra K A →ₗ[diffOpSubalgebra K A] A :=
    { toFun := fun P ↦ P.1 1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hle : diffOpAnnOne K A ≤ LinearMap.ker ev := fun _ h ↦ h
  { Submodule.liftQ (diffOpAnnOne K A) ev hle with
    invFun := fun a ↦ Submodule.Quotient.mk (ι a)
    left_inv := fun q ↦ by
      obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      change Submodule.Quotient.mk (ι (P.1 1)) = Submodule.Quotient.mk P
      rw [Submodule.Quotient.eq]
      change P.1 1 * 1 - P.1 1 = 0
      rw [mul_one, sub_self]
    right_inv := fun a ↦ mul_one a }

@[simp, grind =]
theorem diffOpQuotAnnOneLinearEquiv_mk (P : diffOpSubalgebra K A) :
    diffOpQuotAnnOneLinearEquiv K A (Submodule.Quotient.mk P) = (P : Module.End K A) 1 := by
  rfl

variable (K A) in
/-- Action ideal $\mathfrak{b} = \mathcal{D}(A)_{[0]} * A$ of $A$ generated by
$\{P(a) \mid P \in \mathcal{D}(A)_{[0]},\; a \in A\}$. -/
def diffOpAnnOneActIdeal : Ideal A :=
  Ideal.span {x : A | ∃ P ∈ diffOpAnnOne K A, ∃ a : A, (P : Module.End K A) a = x}

/-- Every image $P(a)$ for $P \in \mathcal{D}(A)_{[0]}$ belongs to `diffOpAnnOneActIdeal K A`. -/
theorem apply_mem_diffOpAnnOneActIdeal {P : diffOpSubalgebra K A} (hP : P ∈ diffOpAnnOne K A)
    (a : A) : (P : Module.End K A) a ∈ diffOpAnnOneActIdeal K A :=
  Ideal.subset_span ⟨P, hP, a, rfl⟩

variable (K A) in
/-- An ideal $I$ of $A$ is $\mathcal{D}(A)$-stable (`IsDiffOpStableIdeal K A I`) if every
differential operator $P \in \mathcal{D}(A)$ maps $I$ into $I$. -/
def IsDiffOpStableIdeal (I : Ideal A) : Prop :=
  ∀ P ∈ diffOpSubalgebra K A, ∀ a ∈ I, P a ∈ I

@[simp, grind =]
theorem isDiffOpStableIdeal_iff {I : Ideal A} :
    IsDiffOpStableIdeal K A I ↔ ∀ P ∈ diffOpSubalgebra K A, ∀ a ∈ I, P a ∈ I := by
  rfl

/-- An ideal $I$ of $A$ is $\mathcal{D}(A)$-stable if and only if it is
$\mathcal{D}(A)_{[0]}$-stable. -/
theorem isDiffOpStableIdeal_iff_diffOpAnnOne {I : Ideal A} :
    IsDiffOpStableIdeal K A I ↔ ∀ P ∈ diffOpAnnOne K A, ∀ a ∈ I, (P : Module.End K A) a ∈ I := by
  refine ⟨fun h P hP a ha ↦ h P.1 P.2 a ha, fun h P hP a ha ↦ ?_⟩
  let Q : diffOpSubalgebra K A := ⟨P, hP⟩
  let ι := diffOpSubalgebraMap (K := K) (A := A) range_lmul_le_diffOpSubalgebra
  have hQ0 : Q - ι (P 1) ∈ diffOpAnnOne K A := by
    rw [mem_diffOpAnnOne_iff]; change P 1 - P 1 * 1 = 0; rw [mul_one, sub_self]
  rw [show P a = P 1 * a + (Q - ι (P 1)).1 a by change P a = P 1 * a + (P a - P 1 * a); abel]
  exact I.add_mem (I.mul_mem_left (P 1) ha) (h _ hQ0 a ha)

/-- The ideal $\mathcal{D}(A)_{[0]} * A$ (`diffOpAnnOneActIdeal K A`) is $\mathcal{D}(A)$-stable.
-/
theorem isDiffOpStableIdeal_diffOpAnnOneActIdeal :
    IsDiffOpStableIdeal K A (diffOpAnnOneActIdeal K A) := by
  let ι := diffOpSubalgebraMap (K := K) (A := A) range_lmul_le_diffOpSubalgebra
  let J : Ideal A :=
    { carrier := {x : A | ∀ Q : diffOpSubalgebra K A, (Q : Module.End K A) x ∈
        diffOpAnnOneActIdeal K A}
      add_mem' := fun hx hy Q ↦ by rw [map_add]; exact add_mem (hx Q) (hy Q)
      zero_mem' := fun Q ↦ by rw [map_zero]; exact zero_mem _
      smul_mem' := fun c {x} hx Q ↦ hx (Q * ι c) }
  have hle : diffOpAnnOneActIdeal K A ≤ J := by
    rw [diffOpAnnOneActIdeal, Ideal.span_le]
    rintro _ ⟨P, hP, a, rfl⟩ Q
    have hQP : Q * P ∈ diffOpAnnOne K A := by
      rw [mem_diffOpAnnOne_iff]; change Q.1 (P.1 1) = 0; rw [hP, map_zero]
    exact apply_mem_diffOpAnnOneActIdeal hQP a
  exact fun Q hQ x hx ↦ hle hx ⟨Q, hQ⟩

private def twoSidedIdealOfStableIdeal {I : Ideal A} (hI : IsDiffOpStableIdeal K A I)
    (hb : diffOpAnnOneActIdeal K A ≤ I) : TwoSidedIdeal (diffOpSubalgebra K A) :=
  TwoSidedIdeal.mk' {P : diffOpSubalgebra K A | (P : Module.End K A) 1 ∈ I} I.zero_mem
    (fun {P Q} hP hQ ↦ I.add_mem hP hQ)
    (fun {P} hP ↦ I.neg_mem hP)
    (fun {Q P} hP ↦ hI Q.1 Q.2 (P.1 1) hP)
    (fun {P Q} hP ↦ by
      let ι := diffOpSubalgebraMap (K := K) (A := A) range_lmul_le_diffOpSubalgebra
      have hP0 : P - ι (P.1 1) ∈ diffOpAnnOne K A := by
        rw [mem_diffOpAnnOne_iff]; change P.1 1 - P.1 1 * 1 = 0; rw [mul_one, sub_self]
      have hsplit : (P * Q).1 1 = P.1 1 * Q.1 1 + (P - ι (P.1 1)).1 (Q.1 1) := by
        change P.1 (Q.1 1) = P.1 1 * Q.1 1 + (P.1 (Q.1 1) - P.1 1 * Q.1 1); abel
      rw [Set.mem_ofPred_eq, hsplit]
      exact I.add_mem (I.mul_mem_right (Q.1 1) hP)
        (hb (apply_mem_diffOpAnnOneActIdeal hP0 (Q.1 1))))

private lemma mem_twoSidedIdealOfStableIdeal_iff {I : Ideal A} (hI : IsDiffOpStableIdeal K A I)
    (hb : diffOpAnnOneActIdeal K A ≤ I) {P : diffOpSubalgebra K A} :
    P ∈ twoSidedIdealOfStableIdeal hI hb ↔ (P : Module.End K A) 1 ∈ I :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ P

private lemma map_mem_span_diffOpAnnOne {b : A} (hb : b ∈ diffOpAnnOneActIdeal K A) :
    diffOpSubalgebraMap range_lmul_le_diffOpSubalgebra b ∈
      TwoSidedIdeal.span (diffOpAnnOne K A : Set (diffOpSubalgebra K A)) := by
  let ι := diffOpSubalgebraMap (K := K) (A := A) range_lmul_le_diffOpSubalgebra
  let J := TwoSidedIdeal.span (diffOpAnnOne K A : Set (diffOpSubalgebra K A))
  refine Submodule.span_induction
    (fun x hx ↦ ?_) (by rw [map_zero]; exact J.zero_mem)
    (fun x y _ _ hx hy ↦ by rw [map_add]; exact J.add_mem hx hy)
    (fun c x _ hx ↦ by rw [smul_eq_mul, map_mul]; exact J.mul_mem_left (ι c) (ι x) hx) hb
  obtain ⟨P, hP, a, rfl⟩ := hx
  have hdiff : P * ι a - ι (P.1 a) ∈ diffOpAnnOne K A := by
    rw [mem_diffOpAnnOne_iff]; change P.1 (a * 1) - P.1 a * 1 = 0; rw [mul_one, mul_one, sub_self]
  rw [show ι (P.1 a) = P * ι a - (P * ι a - ι (P.1 a)) by abel]
  exact J.sub_mem (J.mul_mem_right P (ι a) (TwoSidedIdeal.subset_span hP))
    (TwoSidedIdeal.subset_span hdiff)

/-- Description of the two-sided ideal $\mathcal{D}(A)\mathcal{D}(A)_{[0]}\mathcal{D}(A) =
(\mathcal{D}(A)_{[0]} * A) + \mathcal{D}(A)_{[0]}$. -/
theorem mem_span_diffOpAnnOne_iff {P : diffOpSubalgebra K A} :
    P ∈ TwoSidedIdeal.span (diffOpAnnOne K A : Set (diffOpSubalgebra K A)) ↔
      (P : Module.End K A) 1 ∈ diffOpAnnOneActIdeal K A := by
  let ι := diffOpSubalgebraMap (K := K) (A := A) range_lmul_le_diffOpSubalgebra
  refine ⟨fun hP ↦ ?_, fun h1 ↦ ?_⟩
  · have hle : TwoSidedIdeal.span (diffOpAnnOne K A : Set (diffOpSubalgebra K A)) ≤
        twoSidedIdealOfStableIdeal isDiffOpStableIdeal_diffOpAnnOneActIdeal le_rfl :=
      TwoSidedIdeal.span_le.mpr fun Q hQ ↦
        (mem_twoSidedIdealOfStableIdeal_iff _ _).mpr (by simp [mem_diffOpAnnOne_iff.mp hQ])
    exact (mem_twoSidedIdealOfStableIdeal_iff _ _).mp (hle hP)
  · have hP0 : P - ι (P.1 1) ∈ diffOpAnnOne K A := by
      rw [mem_diffOpAnnOne_iff]; change P.1 1 - P.1 1 * 1 = 0; rw [mul_one, sub_self]
    rw [show P = ι (P.1 1) + (P - ι (P.1 1)) from (add_sub_cancel (ι (P.1 1)) P).symm]
    exact (TwoSidedIdeal.span _).add_mem (map_mem_span_diffOpAnnOne h1)
      (TwoSidedIdeal.subset_span hP0)

/-- Contraction $A \cap \mathcal{D}(A)\mathcal{D}(A)_{[0]}\mathcal{D}(A) =
\mathcal{D}(A)_{[0]} * A$. -/
theorem span_diffOpAnnOne_comap_eq :
    ((TwoSidedIdeal.span (diffOpAnnOne K A : Set (diffOpSubalgebra K A))).comap
      (diffOpSubalgebraMap range_lmul_le_diffOpSubalgebra).toRingHom).asIdeal =
      diffOpAnnOneActIdeal K A := by
  ext a
  rw [TwoSidedIdeal.mem_asIdeal, TwoSidedIdeal.mem_comap, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, mem_span_diffOpAnnOne_iff]
  change a * 1 ∈ diffOpAnnOneActIdeal K A ↔ _
  rw [mul_one]

/-- Order isomorphism $\mathrm{Sub}_{\mathcal{D}(A)}(A) \simeq \mathcal{I}(A,
\mathcal{D}(A)\text{-}\mathrm{st.})$ between left $\mathcal{D}(A)$-submodules of $A$ and
$\mathcal{D}(A)$-stable ideals of $A$. -/
def diffOpSubmoduleOrderIso :
    Submodule (diffOpSubalgebra K A) A ≃o {I : Ideal A // IsDiffOpStableIdeal K A I} :=
  OrderIso.ofHomInv
    { toFun := fun M ↦ ⟨{
        carrier := M
        add_mem' := M.add_mem
        zero_mem' := M.zero_mem
        smul_mem' := fun a {x} hx ↦
          M.smul_mem (diffOpSubalgebraMap range_lmul_le_diffOpSubalgebra a) hx },
        fun P hP a ha ↦ M.smul_mem ⟨P, hP⟩ ha⟩
      monotone' := fun _ _ h ↦ h }
    { toFun := fun I ↦ {
        carrier := I.1
        add_mem' := I.1.add_mem
        zero_mem' := I.1.zero_mem
        smul_mem' := fun P {x} hx ↦ I.2 P.1 P.2 x hx }
      monotone' := fun _ _ h ↦ h }
    (by ext I x; rfl)
    (by ext M x; rfl)

@[simp, grind =]
theorem mem_diffOpSubmoduleOrderIso_iff (M : Submodule (diffOpSubalgebra K A) A) (x : A) :
    x ∈ (diffOpSubmoduleOrderIso (K := K) (A := A) M).1 ↔ x ∈ M := by
  rfl

/-- Simplicity criterion for $A$ as a left $\mathcal{D}(A)$-module: $A$ is simple if and only if
$A$ is nontrivial and has no nonzero proper $\mathcal{D}(A)$-stable ideal. -/
theorem isSimpleModule_diffOpSubalgebra_iff :
    IsSimpleModule (diffOpSubalgebra K A) A ↔
      Nontrivial A ∧ ∀ I : Ideal A, IsDiffOpStableIdeal K A I → I = ⊥ ∨ I = ⊤ := by
  let e := diffOpSubmoduleOrderIso (K := K) (A := A)
  rw [isSimpleModule_iff]
  refine ⟨fun h ↦ ?_, fun ⟨hnt, hI⟩ ↦ ?_⟩
  · have hnt : Nontrivial A := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      exact h.bot_ne_top (Subsingleton.elim _ _)
    refine ⟨hnt, fun I hst ↦ ?_⟩
    rcases h.eq_bot_or_eq_top (e.symm ⟨I, hst⟩) with hb | ht
    · left
      ext x
      have hx : x ∈ e.symm ⟨I, hst⟩ ↔ x ∈ (⊥ : Submodule (diffOpSubalgebra K A) A) :=
        Iff.of_eq (congrArg (x ∈ ·) hb)
      exact hx
    · right
      ext x
      have hx : x ∈ e.symm ⟨I, hst⟩ ↔ x ∈ (⊤ : Submodule (diffOpSubalgebra K A) A) :=
        Iff.of_eq (congrArg (x ∈ ·) ht)
      exact hx
  · refine { exists_pair_ne := ⟨⊥, ⊤, fun heq ↦ ?_⟩, eq_bot_or_eq_top := fun M ↦ ?_ }
    · have h1 : (1 : A) ∈ (⊥ : Submodule (diffOpSubalgebra K A) A) := heq.symm ▸ trivial
      exact one_ne_zero ((Submodule.mem_bot _).mp h1)
    · rcases hI (e M).1 (e M).2 with hb | ht
      · left; ext x
        have hx : x ∈ (e M).1 ↔ x ∈ (⊥ : Ideal A) := Iff.of_eq (congrArg (x ∈ ·) hb)
        exact hx
      · right; ext x
        have hx : x ∈ (e M).1 ↔ x ∈ (⊤ : Ideal A) := Iff.of_eq (congrArg (x ∈ ·) ht)
        exact hx

/-- Order isomorphism between $\mathcal{D}(A)$-stable ideals of $A$ containing
$\mathcal{D}(A)_{[0]} * A$ and two-sided ideals of $\mathcal{D}(A)$ containing
$\mathcal{D}(A)_{[0]}$. -/
def diffOpIdealContainingAnnOneOrderIso :
    {a : Ideal A // IsDiffOpStableIdeal K A a ∧ diffOpAnnOneActIdeal K A ≤ a} ≃o
      {I : TwoSidedIdeal (diffOpSubalgebra K A) //
        (diffOpAnnOne K A : Set (diffOpSubalgebra K A)) ⊆ I} where
  toFun a := ⟨twoSidedIdealOfStableIdeal a.2.1 a.2.2, fun _ hP ↦
    (mem_twoSidedIdealOfStableIdeal_iff _ _).mpr (by simp [mem_diffOpAnnOne_iff.mp hP])⟩
  invFun I :=
    let ι := diffOpSubalgebraMap (K := K) (A := A) range_lmul_le_diffOpSubalgebra
    ⟨(I.1.comap ι.toRingHom).asIdeal,
      ⟨fun Q hQ x hx ↦ by
        rw [TwoSidedIdeal.mem_asIdeal, TwoSidedIdeal.mem_comap] at hx ⊢
        have hdiff : (⟨Q, hQ⟩ : diffOpSubalgebra K A) * ι x - ι (Q x) ∈ diffOpAnnOne K A := by
          rw [mem_diffOpAnnOne_iff]; change Q (x * 1) - Q x * 1 = 0; rw [mul_one, mul_one, sub_self]
        change ι (Q x) ∈ I.1
        rw [show ι (Q x) = ⟨Q, hQ⟩ * ι x - (⟨Q, hQ⟩ * ι x - ι (Q x)) by abel]
        exact I.1.sub_mem (I.1.mul_mem_left ⟨Q, hQ⟩ (ι x) hx) (I.2 hdiff),
       fun b hb ↦ by
        rw [TwoSidedIdeal.mem_asIdeal, TwoSidedIdeal.mem_comap]
        exact (TwoSidedIdeal.span_le.mpr I.2) (map_mem_span_diffOpAnnOne hb)⟩⟩
  left_inv := fun ⟨a, ha⟩ ↦ Subtype.ext <| by
    let ι := diffOpSubalgebraMap (K := K) (A := A) range_lmul_le_diffOpSubalgebra
    ext x
    change x ∈ ((twoSidedIdealOfStableIdeal ha.1 ha.2).comap ι.toRingHom).asIdeal ↔ x ∈ a
    rw [TwoSidedIdeal.mem_asIdeal, TwoSidedIdeal.mem_comap]
    change ι x ∈ twoSidedIdealOfStableIdeal ha.1 ha.2 ↔ x ∈ a
    rw [mem_twoSidedIdealOfStableIdeal_iff]
    change x * 1 ∈ a ↔ x ∈ a
    rw [mul_one]
  right_inv := fun ⟨I, hI⟩ ↦ Subtype.ext <| by
    let ι := diffOpSubalgebraMap (K := K) (A := A) range_lmul_le_diffOpSubalgebra
    ext P
    rw [mem_twoSidedIdealOfStableIdeal_iff, TwoSidedIdeal.mem_asIdeal, TwoSidedIdeal.mem_comap]
    change ι (P.1 1) ∈ I ↔ P ∈ I
    have hP0 : P - ι (P.1 1) ∈ I := hI (by
      rw [SetLike.mem_coe, mem_diffOpAnnOne_iff]
      change P.1 1 - P.1 1 * 1 = 0; rw [mul_one, sub_self])
    exact ⟨fun h1 ↦ by
      rw [show P = ι (P.1 1) + (P - ι (P.1 1)) from (add_sub_cancel _ _).symm]
      exact I.add_mem h1 hP0,
      fun hP ↦ by
        rw [show ι (P.1 1) = P - (P - ι (P.1 1)) by abel]
        exact I.sub_mem hP hP0⟩
  map_rel_iff' := fun {a₁ a₂} ↦ by
    let ι := diffOpSubalgebraMap (K := K) (A := A) range_lmul_le_diffOpSubalgebra
    change twoSidedIdealOfStableIdeal a₁.2.1 a₁.2.2 ≤
      twoSidedIdealOfStableIdeal a₂.2.1 a₂.2.2 ↔ a₁.1 ≤ a₂.1
    refine ⟨fun h x hx ↦ ?_, fun h P hP ↦
      (mem_twoSidedIdealOfStableIdeal_iff _ _).mpr
        (h ((mem_twoSidedIdealOfStableIdeal_iff _ _).mp hP))⟩
    have hmem : ι x ∈ twoSidedIdealOfStableIdeal a₁.2.1 a₁.2.2 := by
      rw [mem_twoSidedIdealOfStableIdeal_iff]; change x * 1 ∈ a₁.1; rwa [mul_one]
    have hmem₂ := h hmem
    rw [mem_twoSidedIdealOfStableIdeal_iff] at hmem₂
    change x * 1 ∈ a₂.1 at hmem₂
    rwa [mul_one] at hmem₂

@[simp, grind =]
theorem mem_diffOpIdealContainingAnnOneOrderIso_iff
    (a : {a : Ideal A // IsDiffOpStableIdeal K A a ∧ diffOpAnnOneActIdeal K A ≤ a})
    (P : diffOpSubalgebra K A) :
    P ∈ (diffOpIdealContainingAnnOneOrderIso (K := K) (A := A) a).1 ↔
      (P : Module.End K A) 1 ∈ a.1 :=
  mem_twoSidedIdealOfStableIdeal_iff a.2.1 a.2.2

/-- `TwoSidedIdeal.span (diffOpAnnOne K A)` corresponds under `diffOpIdealContainingAnnOneOrderIso`
to the least element `diffOpAnnOneActIdeal K A`. -/
theorem diffOpIdealContainingAnnOneOrderIso_least :
    (diffOpIdealContainingAnnOneOrderIso (K := K) (A := A)
      ⟨diffOpAnnOneActIdeal K A, isDiffOpStableIdeal_diffOpAnnOneActIdeal, le_rfl⟩).1 =
      TwoSidedIdeal.span (diffOpAnnOne K A : Set (diffOpSubalgebra K A)) := by
  ext P
  rw [mem_diffOpIdealContainingAnnOneOrderIso_iff, mem_span_diffOpAnnOne_iff]

end GeneralAlgebra

/-- Statement-discrepancy witness over $K = A = \mathbb{Q}$: the un-subscripted action ideal
$\mathcal{D}(\mathbb{Q}) * \mathbb{Q}$ equals $\top$, whereas $\mathcal{D}(\mathbb{Q})_{[0]} *
\mathbb{Q} = \mathbb{Q} \cap (\mathcal{D}(\mathbb{Q})_{[0]}) = \bot$. -/
theorem diffOp_act_ne_diffOpAnnOneActIdeal_rat :
    let fullAct : Ideal ℚ :=
      Ideal.span {x : ℚ | ∃ P : diffOpSubalgebra ℚ ℚ, ∃ a : ℚ, (P : Module.End ℚ ℚ) a = x}
    fullAct = ⊤ ∧ diffOpAnnOneActIdeal ℚ ℚ = ⊥ ∧ fullAct ≠ diffOpAnnOneActIdeal ℚ ℚ := by
  intro fullAct
  have htop : fullAct = ⊤ := (Ideal.eq_top_iff_one fullAct).mpr <|
    Ideal.subset_span ⟨1, 1, rfl⟩
  have hbot : diffOpAnnOneActIdeal ℚ ℚ = ⊥ := by
    rw [diffOpAnnOneActIdeal, Ideal.span_eq_bot]
    rintro _ ⟨P, hP, a, rfl⟩
    have ha : (P : Module.End ℚ ℚ) a = a • (P : Module.End ℚ ℚ) 1 := by
      simpa using (P : Module.End ℚ ℚ).map_smul a (1 : ℚ)
    rw [ha, mem_diffOpAnnOne_iff.mp hP, smul_zero]
  exact ⟨htop, hbot, by rw [htop, hbot]; exact top_ne_bot⟩

end DiffOpModuleAndAnnOne

end Papers.arxiv_2406_07569
