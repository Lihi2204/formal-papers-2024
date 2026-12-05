module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuandong Tian, "Composing Global Solutions
   to Reasoning Tasks via Algebraic Objects in Neural Nets", arXiv:2410.01779 (v1),
   https://arxiv.org/abs/2410.01779v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2410_01779.PartialSolutions
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Canonical Forms, Low-Order Necessary Conditions, and Order-3 Characterization

This module formalizes Appendix D.3 (`sec:canonical-form`) of `arXiv:2410.01779v1` under standard
Lean axioms: the canonical form predicate $\mathbf{z} \in \mathcal{C}_{k_0}$ and canonical
decomposition $\mathbf{z} = \mathbf{z}' * \mathbf{y}$, the necessary conditions forcing
$r_{kkk}(\mathbf{z}) = 0$ on order-$1$ and order-$2$ weights satisfying $R_{\mathrm{c}}$ (with the
unconditional odd-$d$ corollary and even-$d$ self-conjugate Nyquist counterexample), and the
complete characterization of minimal-norm and $L_2$-regularized order-$3$ canonical solutions.

## Main declarations

* `Papers.arxiv_2410_01779.RawWeight.IsCanonicalAt`,
  `Papers.arxiv_2410_01779.WeightSpace.IsCanonicalAt`: Canonical form predicate
  $\mathbf{z} \in \mathcal{C}_{k_0}$ requiring $z_{p, \pm k_0, 0} = 1$ for $p \in \{a, b, c\}$.
* `Papers.arxiv_2410_01779.canonical_decomposition`,
  `Papers.arxiv_2410_01779.canonical_decomposition_isHermitian`: Canonical decomposition
  $\mathbf{z} = \mathbf{z}' * \mathbf{y}$ into $\mathbf{z}' \in \mathcal{C}_{k_0}$ and order-$1$
  $\mathbf{y}$.
* `Papers.arxiv_2410_01779.order_le_two_spCross_eq_zero_of_hasZeroSet_setRc`,
  `Papers.arxiv_2410_01779.order_le_two_spCross_eq_zero_of_odd`,
  `Papers.arxiv_2410_01779.not_satisfiesSufficientGlobalCond_of_ord_le_two`,
  `Papers.arxiv_2410_01779.ord_one_two_nyquist_counterexample`: Order-$1$ and order-$2$
  necessary conditions for $R_{\mathrm{c}}$ and even-$d$ Nyquist counterexample on $\mathbb{Z}/4$.
* `Papers.arxiv_2410_01779.order3CanonicalRaw`,
  `Papers.arxiv_2410_01779.order3_canonical_real_products`,
  `Papers.arxiv_2410_01779.exists_polar_sign_factorization`,
  `Papers.arxiv_2410_01779.order3_complex_l2_reg_max_iff`,
  `Papers.arxiv_2410_01779.order3_freqNormSq_cubed_ge`,
  `Papers.arxiv_2410_01779.order3_canonical_min_norm_iff`,
  `Papers.arxiv_2410_01779.order3_canonical_full_norm_iff`,
  `Papers.arxiv_2410_01779.order3_canonical_of_l2_reg_max`,
  `Papers.arxiv_2410_01779.order3_canonical_of_l2_reg_max_unbounded_counterexample`,
  `Papers.arxiv_2410_01779.order3_l2_reg_max_eps_ne_one_incompatible`:
  Signed order-$3$ canonical weight, real pairwise products, polar-sign factorization, Lagrangian
  objective, Frobenius norm lower bound, complete equivalence in $\mathcal{Z}$, and
  counterexamples to the unbounded regularized formulation.

## Source correspondence

* Appendix D.3, Definition 8 (`def:canonical`) & Lemma 3 (`candecomp`): `RawWeight.IsCanonicalAt`,
  `WeightSpace.IsCanonicalAt`, `canonical_decomposition`, `canonical_decomposition_isHermitian`.
* Appendix D.3, Lemma 4 (`lemma:order12-necessary`): `spCross_eq_zero_of_hasZeroSet_setRc`,
  `order_two_cubic_sum_eq_zero`, `order_le_two_spCross_eq_zero_of_hasZeroSet_setRc`,
  `order_le_two_spCross_eq_zero_of_odd`, `not_satisfiesSufficientGlobalCond_of_ord_le_two`,
  `ord_one_two_nyquist_counterexample`.
* Appendix D.3, Lemma 5 (`lemma:order3-necessary`): `order3CanonicalRaw`,
  `spCross_order3CanonicalRaw`, `order3_canonical_real_products`,
  `exists_polar_sign_factorization`, `order3_l2_reg_bound`, `order3_l2_reg_eq_iff`,
  `order3_complex_l2_reg_max_iff`, `order3_freqNormSq_cubed_ge`, `order3_canonical_min_norm_iff`,
  `order3_canonical_full_norm_iff`, `order3_canonical_of_l2_reg_max`,
  `order3_canonical_of_l2_reg_max_unbounded_counterexample`,
  `order3_l2_reg_max_eps_ne_one_incompatible`.

## Formalization Notes

* Appendix D.3, Lemma 4 (`lemma:order12-necessary`, `proofs2.tex:336` in `arXiv:2410.01779v1`):
  states $r_{kkk} = 0$ "for all $k$" using $(k, -k, k) \in R_{\mathrm{c}}$ (`proofs2.tex:340`)
  under the tacit assumption $k \neq -k$. For even $d$ at $k = d / 2$ ($k = -k$), $(k, -k, k) =
  (k, k, k) \notin R_{\mathrm{c}}$ (`ord_one_two_nyquist_counterexample` on $\mathbb{Z}/4$ at
  $k = 2$: $r_{222}(\mathbf{1}_2) = 1$ and $r_{222}(\mathbf{z}_{\mathbf{1}}^{(2)}) = 2$). The
  sharp hypothesis is $k \neq -k$ (`order_le_two_spCross_eq_zero_of_hasZeroSet_setRc`), which
  holds unconditionally under zero DC when $d$ is odd (`order_le_two_spCross_eq_zero_of_odd`).
* Appendix D.3, Lemma 5 (`lemma:order3-necessary`, `proofs2.tex:442-466` in `arXiv:2410.01779v1`):
  maximizing $2\,\mathrm{Re}\,r_{k_0 k_0 k_0} - \epsilon \sum_j m_j^2$
  ($m_j = \|z_{a k_0 j}\| \|z_{b k_0 j}\| \|z_{c k_0 j}\|$) with claimed optimum $m_j = 1/\epsilon$
  fails for $\epsilon \neq 1$ since canonicality forces $m_0 = 1$
  (`order3_l2_reg_max_eps_ne_one_incompatible`), and at $\epsilon = 1$ without bounding
  $\sum_{p,j} \|z_{p k_0 j}\|^2 \le 9$ allows unbalanced $(2, \frac{1}{2}, 1)$ node scaling
  (`order3_canonical_of_l2_reg_max_unbounded_counterexample`). Requiring `hnorm` gives the sharp
  repair (`order3_canonical_of_l2_reg_max`, `order3_canonical_min_norm_iff`).
-/

public section

namespace Papers.arxiv_2410_01779

open scoped BigOperators

/-! ### Canonical Forms and Canonical Decomposition -/

/-- A raw weight tensor $\mathbf{z} \in \mathcal{Z}_{q+1}$ of order $q + 1 \ge 1$ is canonical at
frequency $k_0$ ($\mathbf{z} \in \mathcal{C}_{k_0}$) if its first hidden node $j = 0$ satisfies
$z_{p, k_0, 0} = 1$ and $z_{p, -k_0, 0} = 1$ for all parameter banks $p \in \{a, b, c\}$. -/
def RawWeight.IsCanonicalAt {K : Type*} [Neg K] {q : ℕ} (k₀ : K)
    (z : RawWeight K (q + 1)) : Prop :=
  ∀ p : ParamIndex, z p k₀ 0 = 1 ∧ z p (-k₀) 0 = 1
@[simp] theorem RawWeight.isCanonicalAt_iff {K : Type*} [Neg K] {q : ℕ} (k₀ : K)
    (z : RawWeight K (q + 1)) :
    z.IsCanonicalAt k₀ ↔ ∀ p : ParamIndex, z p k₀ 0 = 1 ∧ z p (-k₀) 0 = 1 := Iff.rfl
/-- A weight $\mathbf{z} \in \mathcal{Z}$ in the quotient weight space is canonical at frequency
$k_0$ ($\mathbf{z} \in \mathcal{C}_{k_0}$) if it admits a raw representative of order $q + 1 \ge 1$
that is canonical at $k_0$. -/
def WeightSpace.IsCanonicalAt {K : Type*} [Neg K] (k₀ : K) (z : WeightSpace K) : Prop :=
  ∃ (q : ℕ) (w : RawWeight K (q + 1)), z = WeightSpace.ofRaw w ∧ w.IsCanonicalAt k₀
theorem WeightSpace.isCanonicalAt_iff {K : Type*} [Neg K] (k₀ : K) (z : WeightSpace K) :
    z.IsCanonicalAt k₀ ↔
      ∃ (q : ℕ) (w : RawWeight K (q + 1)), z = WeightSpace.ofRaw w ∧ w.IsCanonicalAt k₀ := Iff.rfl
theorem WeightSpace.isCanonicalAt_ofRaw {K : Type*} [Neg K] {q : ℕ} (k₀ : K)
    {z : RawWeight K (q + 1)} (hz : z.IsCanonicalAt k₀) :
    (WeightSpace.ofRaw z).IsCanonicalAt k₀ := ⟨q, z, rfl, hz⟩

/-- A raw weight tensor $\mathbf{z} \in \mathcal{Z}_q$ represents a canonical weight at $k_0$ in
the quotient space $\mathcal{Z}$ if and only if some hidden node $j_0$ satisfies
$z_{p, k_0, j_0} = 1$ and $z_{p, -k_0, j_0} = 1$ for all $p \in \{a, b, c\}$. -/
theorem WeightSpace.isCanonicalAt_ofRaw_iff_exists_node {K : Type*} [Neg K] {q : ℕ}
    (k₀ : K) (z : RawWeight K q) :
    (WeightSpace.ofRaw z).IsCanonicalAt k₀ ↔
      ∃ j₀ : Fin q, ∀ p : ParamIndex, z p k₀ j₀ = 1 ∧ z p (-k₀) j₀ = 1 := by
  rw [WeightSpace.isCanonicalAt_iff]; constructor
  · rintro ⟨q', w, hzw, hw⟩
    rcases PackedWeight.exists_equiv_of_permRel (Quotient.exact hzw) with ⟨e, he⟩
    exact ⟨e 0, fun p => ⟨(he p k₀ 0).symm.trans ((RawWeight.isCanonicalAt_iff k₀ w).mp hw p).1,
      (he p (-k₀) 0).symm.trans ((RawWeight.isCanonicalAt_iff k₀ w).mp hw p).2⟩⟩
  · rintro ⟨j₀, hj₀⟩; cases q with
    | zero => exact Fin.elim0 j₀
    | succ q' =>
      refine ⟨q', fun p k j => z p k (Equiv.swap 0 j₀ j),
        WeightSpace.ofRaw_eq_of_perm z _ (Equiv.swap 0 j₀) fun _ _ _ => rfl, ?_⟩
      rw [RawWeight.isCanonicalAt_iff]; intro p; rw [Equiv.swap_apply_left]; exact hj₀ p

private noncomputable def canonFactorRaw {K : Type*} [Neg K] [DecidableEq K] {q : ℕ}
    (k₀ : K) (w₀ : RawWeight K (q + 1)) : RawWeight K (q + 1) :=
  fun p k j => if k = k₀ ∨ k = -k₀ then w₀ p k j * (w₀ p k 0)⁻¹ else w₀ p k j

private def ordOneFactorRaw {K : Type*} [Neg K] [DecidableEq K] {q : ℕ}
    (k₀ : K) (w₀ : RawWeight K (q + 1)) : RawWeight K 1 :=
  fun p k _ => if k = k₀ ∨ k = -k₀ then w₀ p k 0 else 1

private theorem exists_canonFactorRaw {K : Type*} [Neg K] [DecidableEq K]
    {q : ℕ} {w : RawWeight K q} (hw_herm : w.IsHermitian) {k₀ : K}
    (hsp : spCross k₀ k₀ k₀ (WeightSpace.ofRaw w) ≠ 0) :
    ∃ (q' : ℕ) (w₀ : RawWeight K (q' + 1)), w₀.IsHermitian ∧
      WeightSpace.ofRaw w =
        WeightSpace.ofRaw (canonFactorRaw k₀ w₀) * WeightSpace.ofRaw (ordOneFactorRaw k₀ w₀) ∧
      (canonFactorRaw k₀ w₀).IsCanonicalAt k₀ ∧
      spCross k₀ k₀ k₀ (WeightSpace.ofRaw (canonFactorRaw k₀ w₀)) ≠ 0 ∧
      spCross k₀ k₀ k₀ (WeightSpace.ofRaw (ordOneFactorRaw k₀ w₀)) ≠ 0 := by
  rw [spCross_ofRaw] at hsp; obtain ⟨j₀, _, hj₀_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsp
  cases q with
  | zero => exact Fin.elim0 j₀
  | succ q' =>
    have hp_ne : ∀ p : ParamIndex, w p k₀ j₀ ≠ 0 := fun
      | .a => left_ne_zero_of_mul (left_ne_zero_of_mul hj₀_ne)
      | .b => right_ne_zero_of_mul (left_ne_zero_of_mul hj₀_ne)
      | .c => right_ne_zero_of_mul hj₀_ne
    let σ : Equiv.Perm (Fin (q' + 1)) := Equiv.swap 0 j₀
    let w₀ : RawWeight K (q' + 1) := fun p k j => w p k (σ j)
    have hw₀_ne : ∀ p : ParamIndex, ∀ k : K, (k = k₀ ∨ k = -k₀) → w₀ p k 0 ≠ 0 := fun p k hk => by
      change w p k (Equiv.swap 0 j₀ 0) ≠ 0; rw [Equiv.swap_apply_left]
      rcases hk with rfl | rfl
      · exact hp_ne p
      · rw [hw_herm p k₀ j₀]; exact star_ne_zero.mpr (hp_ne p)
    have hmul₀ : WeightSpace.ofRaw w₀ =
        WeightSpace.ofRaw (canonFactorRaw k₀ w₀) * WeightSpace.ofRaw (ordOneFactorRaw k₀ w₀) := by
      rw [← WeightSpace.ofRaw_mul]
      refine WeightSpace.ofRaw_eq_of_equiv w₀ _
        (finProdFinEquiv.symm.trans (Equiv.prodUnique (Fin (q' + 1)) (Fin 1))) fun p k j => ?_
      obtain ⟨⟨j₁, j₂⟩, rfl⟩ := finProdFinEquiv.surjective j; rcases Subsingleton.elim j₂ 0 with rfl
      simp only [RawWeight.mul_finProdFinEquiv, Equiv.trans_apply, Equiv.symm_apply_apply,
        Equiv.prodUnique_apply, canonFactorRaw, ordOneFactorRaw]
      split_ifs with hk <;> [exact inv_mul_cancel_right₀ (hw₀_ne p k hk) _; exact mul_one _]
    have hcan₀ : (canonFactorRaw k₀ w₀).IsCanonicalAt k₀ := fun p => by
      simp [canonFactorRaw, mul_inv_cancel₀ (hw₀_ne p k₀ (Or.inl rfl)),
        mul_inv_cancel₀ (hw₀_ne p (-k₀) (Or.inr rfl))]
    have hmul := (WeightSpace.ofRaw_eq_of_perm w w₀ σ fun _ _ _ => rfl).trans hmul₀
    have hsp_prod : spCross k₀ k₀ k₀ (WeightSpace.ofRaw (canonFactorRaw k₀ w₀)) *
        spCross k₀ k₀ k₀ (WeightSpace.ofRaw (ordOneFactorRaw k₀ w₀)) ≠ 0 := by
      rw [← map_mul, ← hmul]; exact spCross_ofRaw k₀ k₀ k₀ w ▸ hsp
    exact ⟨q', w₀, fun p k j => hw_herm p k (σ j), hmul, hcan₀,
      left_ne_zero_of_mul hsp_prod, right_ne_zero_of_mul hsp_prod⟩

/-- Canonical decomposition of a Hermitian weight $\mathbf{z} \in \mathcal{Z}$ with
$r_{k_0 k_0 k_0}(\mathbf{z}) \neq 0$ into $\mathbf{z} = \mathbf{z}' * \mathbf{y}$, where
$\mathbf{z}' \in \mathcal{C}_{k_0}$ is canonical at $k_0$, $\mathrm{ord}(\mathbf{y}) = 1$, and
both $r_{k_0 k_0 k_0}(\mathbf{z}') \neq 0$ and $r_{k_0 k_0 k_0}(\mathbf{y}) \neq 0$. -/
theorem canonical_decomposition {K : Type*} [Neg K]
    {z : WeightSpace K} (hz : z.IsHermitian) {k₀ : K} (hsp : spCross k₀ k₀ k₀ z ≠ 0) :
    ∃ z' y : WeightSpace K, z = z' * y ∧ z'.IsCanonicalAt k₀ ∧ y.ord = 1 ∧
      spCross k₀ k₀ k₀ z' ≠ 0 ∧ spCross k₀ k₀ k₀ y ≠ 0 := by
  classical
  induction z using WeightSpace.ind with | ofRaw q w =>
    rcases exists_canonFactorRaw ((WeightSpace.isHermitian_ofRaw w).mp hz) hsp with
      ⟨_, _, _, hmul, hcan₀, hsp₁, hsp₂⟩
    exact ⟨_, _, hmul, WeightSpace.isCanonicalAt_ofRaw k₀ hcan₀,
      WeightSpace.ord_ofRaw _, hsp₁, hsp₂⟩

/-- Hermitian refinement of `canonical_decomposition`: when frequency negation is involutive, the
canonical factor $\mathbf{z}'$ and the order-$1$ factor $\mathbf{y}$ in
$\mathbf{z} = \mathbf{z}' * \mathbf{y}$ can both be chosen to be Hermitian. -/
theorem canonical_decomposition_isHermitian {K : Type*} [InvolutiveNeg K]
    {z : WeightSpace K} (hz : z.IsHermitian) {k₀ : K} (hsp : spCross k₀ k₀ k₀ z ≠ 0) :
    ∃ z' y : WeightSpace K,
      z = z' * y ∧ z'.IsCanonicalAt k₀ ∧ z'.IsHermitian ∧ y.IsHermitian ∧ y.ord = 1 ∧
      spCross k₀ k₀ k₀ z' ≠ 0 ∧ spCross k₀ k₀ k₀ y ≠ 0 := by
  classical
  induction z using WeightSpace.ind with | ofRaw q w =>
    rcases exists_canonFactorRaw ((WeightSpace.isHermitian_ofRaw w).mp hz) hsp with
      ⟨q', w₀, hw₀_herm, hmul, hcan₀, hsp₁, hsp₂⟩
    have hneg : ∀ k : K, (-k = k₀ ∨ -k = -k₀) ↔ (k = k₀ ∨ k = -k₀) := fun k =>
      ⟨fun h => h.elim (fun h1 => Or.inr (neg_eq_iff_eq_neg.mp h1))
        (fun h2 => Or.inl (neg_inj.mp h2)),
       fun h => h.elim (fun h1 => Or.inr (congrArg Neg.neg h1))
        (fun h2 => Or.inl (by rw [h2, neg_neg]))⟩
    have hz'_herm : (canonFactorRaw k₀ w₀).IsHermitian := fun p k j => by
      dsimp only [canonFactorRaw]; by_cases hk : k = k₀ ∨ k = -k₀
      · simp only [hk, (hneg k).mpr hk, ite_true, hw₀_herm p k j, hw₀_herm p k 0, star_mul,
          star_inv₀]; ring
      · simp only [hk, mt (hneg k).mp hk, ite_false, hw₀_herm p k j]
    have hy_herm : (ordOneFactorRaw k₀ w₀).IsHermitian := fun p k j => by
      dsimp only [ordOneFactorRaw]; by_cases hk : k = k₀ ∨ k = -k₀
      · simp only [hk, (hneg k).mpr hk, ite_true, hw₀_herm p k 0]
      · simp only [hk, mt (hneg k).mp hk, ite_false, star_one]
    exact ⟨_, _, hmul, WeightSpace.isCanonicalAt_ofRaw k₀ hcan₀,
      (WeightSpace.isHermitian_ofRaw _).mpr hz'_herm,
      (WeightSpace.isHermitian_ofRaw _).mpr hy_herm, WeightSpace.ord_ofRaw _, hsp₁, hsp₂⟩

/-! ### Necessary Condition for $R_{\mathrm{c}}$ on Order-$1$ and Order-$2$ Weights -/

/-- If $\mathbf{z} \in \mathcal{Z}$ has $0$-set $R_{\mathrm{c}}$, then $r_{k_1 k_2 k}(\mathbf{z}) =
0$ whenever $(k_1, k_2, k)$ are not all equal. -/
theorem spCross_eq_zero_of_hasZeroSet_setRc {K : Type*} {z : WeightSpace K}
    (hz : HasZeroSet z (setRc K)) {k₁ k₂ k : K} (hne : ¬(k₁ = k₂ ∧ k₂ = k)) :
    spCross k₁ k₂ k z = 0 :=
  hz (spCross k₁ k₂ k) ⟨k₁, k₂, k, hne, rfl⟩

/-- Any weight $\mathbf{z} \in \mathcal{Z}$ of order $0$ has $r_{k_1 k_2 k}(\mathbf{z}) = 0$. -/
theorem spCross_eq_zero_of_ord_eq_zero {K : Type*} {z : WeightSpace K}
    (hord : z.ord = 0) (k₁ k₂ k : K) : spCross k₁ k₂ k z = 0 := by
  induction z using WeightSpace.ind with | ofRaw q w =>
    rw [WeightSpace.ord_ofRaw] at hord; subst hord; simp [spCross_ofRaw]

/-- Every Hermitian weight $\mathbf{z} \in \mathcal{Z}$ of order $1$ satisfying $R_{\mathrm{c}}$
must have $r_{kkk}(\mathbf{z}) = 0$ at every frequency $k \neq -k$. -/
theorem ord_one_spCross_eq_zero_of_hasZeroSet_setRc {K : Type*} [Neg K]
    {z : WeightSpace K} (hz_herm : z.IsHermitian) (hz_rc : HasZeroSet z (setRc K))
    (hord : z.ord = 1) {k : K} (hk : k ≠ -k) : spCross k k k z = 0 := by
  induction z using WeightSpace.ind with | ofRaw q w =>
    have hw_herm := (WeightSpace.isHermitian_ofRaw w).mp hz_herm
    rw [WeightSpace.ord_ofRaw] at hord; subst hord
    have hrc := spCross_eq_zero_of_hasZeroSet_setRc hz_rc (k₁ := k) (k₂ := -k) (k := k) (hk ·.1)
    rw [spCross_ofRaw, Fin.sum_univ_one, hw_herm .b k 0] at hrc
    rw [spCross_ofRaw, Fin.sum_univ_one]
    simp only [mul_eq_zero, star_eq_zero] at hrc; rcases hrc with (h | h) | h <;> simp [h]

private theorem mul_three_eq_zero_of_norm_prod_eq_zero {a b c : ℂ}
    (h : (a * star a) * (b * star b) * (c * star c) = 0) : a * b * c = 0 := by
  simp only [mul_eq_zero, star_eq_zero, or_self] at h; rcases h with (h | h) | h <;> simp [h]

/-- Algebraic helper for order-$2$ weights: if $a_0, b_0, c_0, a_1, b_1, c_1 \in \mathbb{C}$
satisfy $a_0 b_0 \bar{c}_0 + a_1 b_1 \bar{c}_1 = 0$, $a_0 \bar{b}_0 c_0 + a_1 \bar{b}_1 c_1 = 0$,
and $\bar{a}_0 b_0 c_0 + \bar{a}_1 b_1 c_1 = 0$, then $a_0 b_0 c_0 + a_1 b_1 c_1 = 0$. -/
theorem order_two_cubic_sum_eq_zero {a₀ b₀ c₀ a₁ b₁ c₁ : ℂ}
    (h1 : a₀ * b₀ * star c₀ + a₁ * b₁ * star c₁ = 0)
    (h2 : a₀ * star b₀ * c₀ + a₁ * star b₁ * c₁ = 0)
    (h3 : star a₀ * b₀ * c₀ + star a₁ * b₁ * c₁ = 0) :
    a₀ * b₀ * c₀ + a₁ * b₁ * c₁ = 0 := by
  have h1s : star a₀ * star b₀ * c₀ + star a₁ * star b₁ * c₁ = 0 := by
    have hs := congrArg star h1; simp only [star_add, star_mul, star_star, star_zero] at hs
    linear_combination hs
  have hN : (a₁ * star a₁) * (b₁ * star b₁) * (c₁ * star c₁) =
      (a₀ * star a₀) * (b₀ * star b₀) * (c₀ * star c₀) := by
    linear_combination (a₁ * b₁ * star c₁) * h1s - (star a₀ * star b₀ * c₀) * h1
  have hprod : (a₀ * b₀ * c₀ + a₁ * b₁ * c₁) *
      ((a₀ * star a₀) * (b₀ * star b₀) * (c₀ * star c₀)) = 0 := by
    linear_combination (a₀ * b₀ * star c₀) * (a₀ * star b₀ * c₀) * h3 -
      (a₀ * b₀ * star c₀) * (star a₁ * b₁ * c₁) * h2 +
      (a₁ * star b₁ * c₁) * (star a₁ * b₁ * c₁) * h1 - (a₁ * b₁ * c₁) * hN
  rcases mul_eq_zero.mp hprod with hsum | hN₀
  · exact hsum
  · rw [mul_three_eq_zero_of_norm_prod_eq_zero hN₀,
      mul_three_eq_zero_of_norm_prod_eq_zero (hN.trans hN₀), add_zero]

/-- Every Hermitian weight $\mathbf{z} \in \mathcal{Z}$ of order $2$ satisfying $R_{\mathrm{c}}$
must have $r_{kkk}(\mathbf{z}) = 0$ at every frequency $k \neq -k$. -/
theorem ord_two_spCross_eq_zero_of_hasZeroSet_setRc {K : Type*} [Neg K]
    {z : WeightSpace K} (hz_herm : z.IsHermitian) (hz_rc : HasZeroSet z (setRc K))
    (hord : z.ord = 2) {k : K} (hk : k ≠ -k) : spCross k k k z = 0 := by
  induction z using WeightSpace.ind with | ofRaw q w =>
    have hw_herm := (WeightSpace.isHermitian_ofRaw w).mp hz_herm
    rw [WeightSpace.ord_ofRaw] at hord; subst hord
    have h1 := spCross_eq_zero_of_hasZeroSet_setRc hz_rc (k₁ := k) (k₂ := k) (k := -k) (hk ·.2)
    have h2 := spCross_eq_zero_of_hasZeroSet_setRc hz_rc (k₁ := k) (k₂ := -k) (k := k) (hk ·.1)
    have h3 :=
      spCross_eq_zero_of_hasZeroSet_setRc hz_rc (k₁ := -k) (k₂ := k) (k := k) (hk ·.1.symm)
    rw [spCross_ofRaw, Fin.sum_univ_two, hw_herm .c k 0, hw_herm .c k 1] at h1
    rw [spCross_ofRaw, Fin.sum_univ_two, hw_herm .b k 0, hw_herm .b k 1] at h2
    rw [spCross_ofRaw, Fin.sum_univ_two, hw_herm .a k 0, hw_herm .a k 1] at h3
    rw [spCross_ofRaw, Fin.sum_univ_two]; exact order_two_cubic_sum_eq_zero h1 h2 h3

/-- Necessary condition for $R_{\mathrm{c}}$: every Hermitian weight $\mathbf{z} \in \mathcal{Z}$
of order $\mathrm{ord}(\mathbf{z}) \le 2$ satisfying $R_{\mathrm{c}}$ has $r_{kkk}(\mathbf{z}) = 0$
for all frequencies $k \neq -k$. -/
theorem order_le_two_spCross_eq_zero_of_hasZeroSet_setRc {K : Type*} [Neg K]
    {z : WeightSpace K} (hz_herm : z.IsHermitian) (hz_rc : HasZeroSet z (setRc K))
    (hord : z.ord ≤ 2) {k : K} (hk : k ≠ -k) : spCross k k k z = 0 := by
  rcases (by omega : z.ord = 0 ∨ z.ord = 1 ∨ z.ord = 2) with h0 | h1 | h2
  · exact spCross_eq_zero_of_ord_eq_zero h0 k k k
  · exact ord_one_spCross_eq_zero_of_hasZeroSet_setRc hz_herm hz_rc h1 hk
  · exact ord_two_spCross_eq_zero_of_hasZeroSet_setRc hz_herm hz_rc h2 hk

/-- No Hermitian weight $\mathbf{z} \in \mathcal{Z}$ of order $\le 2$ can satisfy the sufficient
global optimality condition `SatisfiesSufficientGlobalCond z` whenever there exists a nonzero
frequency $k \neq 0$ with $k \neq -k$. -/
theorem not_satisfiesSufficientGlobalCond_of_ord_le_two {K : Type*} [AddCommGroup K]
    {z : WeightSpace K} (hz_herm : z.IsHermitian) (hord : z.ord ≤ 2)
    {k : K} (hk0 : k ≠ 0) (hk_neg : k ≠ -k) : ¬SatisfiesSufficientGlobalCond z := fun hz => by
  have hrc : HasZeroSet z (setRc K) := hz.1.mono (Set.subset_union_left.trans Set.subset_union_left)
  exact one_ne_zero (((satisfiesSufficientGlobalCond_iff z).mp hz).1 k hk0 |>.symm.trans
    (order_le_two_spCross_eq_zero_of_hasZeroSet_setRc hz_herm hrc hord hk_neg))

private theorem zmod_ne_neg_self_of_odd {d : ℕ} (hd : Odd d) {k : ZMod d} (hk : k ≠ 0) :
    k ≠ -k := fun heq => by
  rcases hd with ⟨m, hm⟩
  have h2k : k + k = 0 := by nth_rw 2 [heq]; exact add_neg_cancel k
  have hd0 : ((2 * m + 1 : ℕ) : ZMod d) = 0 := hm ▸ ZMod.natCast_self d
  push_cast at hd0; exact hk (by linear_combination k * hd0 - (m : ZMod d) * h2k)

/-- Unconditional odd-$d$ necessary condition: when $d$ is odd, every Hermitian weight
$\mathbf{z} \in \mathcal{Z}$ on $\mathbb{Z}/d\mathbb{Z}$ with zero DC, $\mathrm{ord}(\mathbf{z})
\le 2$, and $0$-set $R_{\mathrm{c}}$ has $r_{kkk}(\mathbf{z}) = 0$ for all
$k \in \mathbb{Z}/d\mathbb{Z}$. -/
theorem order_le_two_spCross_eq_zero_of_odd {d : ℕ} (hd : Odd d)
    {z : WeightSpace (ZMod d)} (hz_herm : z.IsHermitian) (hz_dc : z.IsZeroDC)
    (hz_rc : HasZeroSet z (setRc (ZMod d))) (hord : z.ord ≤ 2) (k : ZMod d) :
    spCross k k k z = 0 := by
  by_cases hk0 : k = 0
  · subst hk0; induction z using WeightSpace.ind with | ofRaw q w =>
    have hw_dc := (RawWeight.isZeroDC_iff w).mp ((WeightSpace.isZeroDC_ofRaw w).mp hz_dc)
    rw [spCross_ofRaw]; exact Finset.sum_eq_zero fun j _ => by simp [hw_dc .a j]
  · exact order_le_two_spCross_eq_zero_of_hasZeroSet_setRc hz_herm hz_rc hord
      (zmod_ne_neg_self_of_odd hd hk0)

private theorem singleFreqGen_nyquist_isHermitian {a b c : ℂ}
    (ha : star a = a) (hb : star b = b) (hc : star c = c) :
    (singleFreqGen (2 : ZMod 4) a b c).IsHermitian := by
  rw [singleFreqGen_def, WeightSpace.isHermitian_ofRaw, RawWeight.isHermitian_iff]
  intro p k j; rw [singleFreqRaw_def, singleFreqRaw_def, sfFactor_def, sfFactor_def]
  have hneg : ∀ x : ZMod 4, (-x = (2 : ZMod 4)) ↔ (x = (2 : ZMod 4)) := by decide
  by_cases hk : k = (2 : ZMod 4)
  · cases p <;> simp [hk, ha, hb, hc]
  · simp [hk, show -k ≠ (2 : ZMod 4) from fun h => hk ((hneg k).mp h),
      show -(2 : ZMod 4) = (2 : ZMod 4) by decide]

private theorem singleFreqGen_nyquist_hasZeroSet_setRc (a b c : ℂ) :
    HasZeroSet (singleFreqGen (2 : ZMod 4) a b c) (setRc (ZMod 4)) := by
  rintro r ⟨k₁, k₂, k₃, hne, rfl⟩; rw [spCross_singleFreqGen]
  have hn2 : -(2 : ZMod 4) = (2 : ZMod 4) := by decide
  by_cases h1 : k₁ = (2 : ZMod 4) <;> by_cases h2 : k₂ = (2 : ZMod 4) <;>
    by_cases h3 : k₃ = (2 : ZMod 4)
  · exact False.elim (hne ⟨h1.trans h2.symm, h2.trans h3.symm⟩)
  all_goals simp [sfFactor_def, hn2, h1, h2, h3]

/-- Even-$d$ Nyquist counterexample to omitting $k \neq -k$ in Lemma 4: on $\mathbb{Z}/4\mathbb{Z}$
at the self-conjugate frequency $k = 2 = -2$, both $\mathbf{1}_2$ (order $1$) and
$\mathbf{z}_{\mathbf{1}}^{(2)} = \mathbf{u}_{\mathbf{1}}^{(2)} + \mathbf{1}_2$ (order $2$) are
Hermitian, have zero DC, and satisfy $R_{\mathrm{c}}$, yet achieve $r_{222}(\mathbf{1}_2) = 1 \neq
0$ and $r_{222}(\mathbf{z}_{\mathbf{1}}^{(2)}) = 2 \neq 0$. -/
theorem ord_one_two_nyquist_counterexample :
    let z₁ : WeightSpace (ZMod 4) := genOne (2 : ZMod 4)
    let z₂ : WeightSpace (ZMod 4) := solZUOne (2 : ZMod 4)
    z₁.ord = 1 ∧ z₁.IsHermitian ∧ z₁.IsZeroDC ∧ HasZeroSet z₁ (setRc (ZMod 4)) ∧
      spCross 2 2 2 z₁ = 1 ∧ spCross 2 2 2 z₁ ≠ 0 ∧
      z₂.ord = 2 ∧ z₂.IsHermitian ∧ z₂.IsZeroDC ∧ HasZeroSet z₂ (setRc (ZMod 4)) ∧
      spCross 2 2 2 z₂ = 2 ∧ spCross 2 2 2 z₂ ≠ 0 := by
  intro z₁ z₂; have hk0 : (2 : ZMod 4) ≠ 0 := by decide
  have hz₁_eq : z₁ = singleFreqGen 2 1 1 1 := genOne_def _
  have hu_eq : genUOne (2 : ZMod 4) = singleFreqGen 2 1 (-1) (-1) := genUOne_def _
  have hz₂_eq : z₂ = genUOne 2 + genOne 2 := solZUOne_def _
  have hz₁_herm := hz₁_eq ▸ singleFreqGen_nyquist_isHermitian (by simp) (by simp) (by simp)
  have hu_herm := hu_eq ▸ singleFreqGen_nyquist_isHermitian (by simp) (by simp) (by simp)
  have hz₁_rc := hz₁_eq ▸ singleFreqGen_nyquist_hasZeroSet_setRc 1 1 1
  have hu_rc := hu_eq ▸ singleFreqGen_nyquist_hasZeroSet_setRc 1 (-1) (-1)
  have hsp₁ : spCross 2 2 2 z₁ = 1 := by rw [hz₁_eq, spCross_singleFreqGen]; simp
  have hsp₂ : spCross 2 2 2 z₂ = 2 := by
    rw [hz₂_eq, map_add, hsp₁, hu_eq, spCross_singleFreqGen]; norm_num
  exact ⟨genOne_ord _, hz₁_herm, genOne_isZeroDC hk0, hz₁_rc, hsp₁, hsp₁ ▸ one_ne_zero,
    solZUOne_ord _, hz₂_eq ▸ hu_herm.add hz₁_herm, solZUOne_isZeroDC hk0,
    fun r hr => by rw [hz₂_eq, map_add, hu_rc r hr, hz₁_rc r hr, add_zero],
    hsp₂, by rw [hsp₂]; norm_num⟩

/-! ### Order-$3$ Canonical Solutions Satisfying $R_{\mathrm{c}}$ and $R_{\mathrm{g}}$ -/

/-- Predicate that a raw weight tensor $\mathbf{z} \in \mathcal{Z}_q$ is supported strictly on the
conjugate frequency pair $\{k_0, -k_0\}$, vanishing at all $k \notin \{k_0, -k_0\}$. -/
def RawWeight.IsSupportedOnPair {K : Type*} [Neg K] (k₀ : K) {q : ℕ}
    (z : RawWeight K q) : Prop := ∀ p k j, k ≠ k₀ → k ≠ -k₀ → z p k j = 0

@[simp] theorem RawWeight.isSupportedOnPair_iff {K : Type*} [Neg K] (k₀ : K) {q : ℕ}
    (z : RawWeight K q) :
    z.IsSupportedOnPair k₀ ↔ ∀ p k j, k ≠ k₀ → k ≠ -k₀ → z p k j = 0 := Iff.rfl

/-- The signed order-$3$ canonical raw weight at frequency $k_0$:
$z_{p, k_0, \cdot} = [1, \alpha_p \omega_3, \beta_p \bar{\omega}_3]$,
$z_{p, -k_0, \cdot} = [1, \alpha_p \bar{\omega}_3, \beta_p \omega_3]$,
and $z_{p, k, \cdot} = 0$ for $k \notin \{k_0, -k_0\}$. -/
noncomputable def order3CanonicalRaw {K : Type*} [Neg K] [DecidableEq K]
    (k₀ : K) (α β : ParamIndex → ℂ) : RawWeight K 3 := fun p k j =>
  if k = k₀ then (![1, α p * omega3, β p * star omega3] : Fin 3 → ℂ) j
  else if k = -k₀ then (![1, α p * star omega3, β p * omega3] : Fin 3 → ℂ) j else 0

theorem order3CanonicalRaw_def {K : Type*} [Neg K] [DecidableEq K]
    (k₀ : K) (α β : ParamIndex → ℂ) :
    order3CanonicalRaw k₀ α β = fun p k j =>
      if k = k₀ then (![1, α p * omega3, β p * star omega3] : Fin 3 → ℂ) j
      else if k = -k₀ then (![1, α p * star omega3, β p * omega3] : Fin 3 → ℂ) j
      else 0 := by rfl

@[simp] theorem order3CanonicalRaw_apply {K : Type*} [Neg K] [DecidableEq K]
    (k₀ : K) (α β : ParamIndex → ℂ) (p : ParamIndex) (k : K) (j : Fin 3) :
    order3CanonicalRaw k₀ α β p k j =
      if k = k₀ then (![1, α p * omega3, β p * star omega3] : Fin 3 → ℂ) j
      else if k = -k₀ then (![1, α p * star omega3, β p * omega3] : Fin 3 → ℂ) j
      else 0 := by rfl

/-- The signed order-$3$ canonical raw weight is canonical at $k_0$. -/
theorem isCanonicalAt_order3CanonicalRaw {K : Type*} [Neg K] [DecidableEq K]
    (k₀ : K) (α β : ParamIndex → ℂ) : (order3CanonicalRaw k₀ α β).IsCanonicalAt k₀ := fun _ =>
  ⟨by simp, by by_cases h : -k₀ = k₀ <;> simp [h]⟩

/-- The signed order-$3$ canonical raw weight is supported on $\{k_0, -k_0\}$. -/
theorem isSupportedOnPair_order3CanonicalRaw {K : Type*} [Neg K] [DecidableEq K]
    (k₀ : K) (α β : ParamIndex → ℂ) : (order3CanonicalRaw k₀ α β).IsSupportedOnPair k₀ :=
  fun _ _ _ hk1 hk2 => by simp [hk1, hk2]

/-- When $k_0 \neq -k_0$ and $\alpha_p, \beta_p \in \{\pm 1\}$, `order3CanonicalRaw k₀ α β` is
Hermitian. -/
theorem isHermitian_order3CanonicalRaw {K : Type*} [InvolutiveNeg K] [DecidableEq K]
    {k₀ : K} (hk₀ : k₀ ≠ -k₀) {α β : ParamIndex → ℂ}
    (hα : ∀ p, α p = 1 ∨ α p = -1) (hβ : ∀ p, β p = 1 ∨ β p = -1) :
    (order3CanonicalRaw k₀ α β).IsHermitian := by
  have hα_s : ∀ p, star (α p) = α p := fun p => by rcases hα p with h | h <;> simp [h]
  have hβ_s : ∀ p, star (β p) = β p := fun p => by rcases hβ p with h | h <;> simp [h]
  rw [RawWeight.isHermitian_iff]; intro p k j
  by_cases hk1 : k = k₀
  · subst hk1; fin_cases j <;> simp [hk₀.symm, hα_s p, hβ_s p]
  · by_cases hk2 : k = -k₀
    · subst hk2; fin_cases j <;> simp [hk1, hα_s p, hβ_s p]
    · simp [show -k ≠ k₀ from fun h => hk2 (neg_eq_iff_eq_neg.mp h),
        show -k ≠ -k₀ from fun h => hk1 (neg_inj.mp h), hk1, hk2]

/-- When $k_0 \neq 0$, `order3CanonicalRaw k₀ α β` has zero DC component. -/
theorem isZeroDC_order3CanonicalRaw {K : Type*} [AddGroup K] [DecidableEq K]
    {k₀ : K} (hk₀ : k₀ ≠ 0) (α β : ParamIndex → ℂ) :
    (order3CanonicalRaw k₀ α β).IsZeroDC := fun _ _ => by
  simp [hk₀.symm, show (0 : K) ≠ -k₀ from fun h => hk₀ (neg_eq_zero.mp h.symm)]

private def freqFactor {K : Type*} [Neg K] [DecidableEq K] (k₀ : K) (w : ℂ) (k : K) : ℂ :=
  if k = k₀ then w else if k = -k₀ then star w else 0
private theorem freqFactor_self {K : Type*} [Neg K] [DecidableEq K] (k₀ : K) (w : ℂ) :
    freqFactor k₀ w k₀ = w := by simp [freqFactor]
private theorem freqFactor_neg {K : Type*} [Neg K] [DecidableEq K] {k₀ : K} (hk₀ : k₀ ≠ -k₀)
    (w : ℂ) : freqFactor k₀ w (-k₀) = star w := by simp [freqFactor, hk₀.symm]
private theorem freqFactor_other {K : Type*} [Neg K] [DecidableEq K] {k₀ k : K}
    (h1 : k ≠ k₀) (h2 : k ≠ -k₀) (w : ℂ) : freqFactor k₀ w k = 0 := by simp [freqFactor, h1, h2]

private theorem order3CanonicalRaw_eq_freqFactor {K : Type*} [Neg K] [DecidableEq K]
    (k₀ : K) (α β : ParamIndex → ℂ) (p : ParamIndex) (k : K) :
    order3CanonicalRaw k₀ α β p k 0 = freqFactor k₀ 1 k ∧
    order3CanonicalRaw k₀ α β p k 1 = α p * freqFactor k₀ omega3 k ∧
    order3CanonicalRaw k₀ α β p k 2 = β p * freqFactor k₀ (star omega3) k := by
  dsimp only [freqFactor]; by_cases hk1 : k = k₀ <;>
    [simp [hk1]; by_cases hk2 : k = -k₀ <;> simp [hk1, hk2]]

/-- Explicit evaluation of $r_{k_1 k_2 k}$ on `order3CanonicalRaw k₀ α β`:
$r_{k_1 k_2 k} = 3 \mathbb{I}(k_1 = k_2 = k = k_0) + 3 \mathbb{I}(k_1 = k_2 = k = -k_0)$. -/
theorem spCross_order3CanonicalRaw {K : Type*} [Neg K] [DecidableEq K]
    {k₀ : K} (hk₀ : k₀ ≠ -k₀) {α β : ParamIndex → ℂ}
    (hα_prod : α .a * α .b * α .c = 1) (hβ_prod : β .a * β .b * β .c = 1)
    (k₁ k₂ k : K) :
    spCross k₁ k₂ k (WeightSpace.ofRaw (order3CanonicalRaw k₀ α β)) =
      if (k₁ = k₀ ∧ k₂ = k₀ ∧ k = k₀) ∨ (k₁ = -k₀ ∧ k₂ = -k₀ ∧ k = -k₀) then 3 else 0 := by
  rw [spCross_ofRaw, Fin.sum_univ_three]
  rcases order3CanonicalRaw_eq_freqFactor k₀ α β .a k₁ with ⟨ha0, ha1, ha2⟩
  rcases order3CanonicalRaw_eq_freqFactor k₀ α β .b k₂ with ⟨hb0, hb1, hb2⟩
  rcases order3CanonicalRaw_eq_freqFactor k₀ α β .c k with ⟨hc0, hc1, hc2⟩
  rw [ha0, ha1, ha2, hb0, hb1, hb2, hc0, hc1, hc2]
  set f2 := freqFactor k₀ omega3; set f3 := freqFactor k₀ (star omega3)
  have hc1 : (α .a * f2 k₁) * (α .b * f2 k₂) * (α .c * f2 k) = f2 k₁ * f2 k₂ * f2 k := by
    linear_combination (f2 k₁ * f2 k₂ * f2 k) * hα_prod
  have hc2 : (β .a * f3 k₁) * (β .b * f3 k₂) * (β .c * f3 k) = f3 k₁ * f3 k₂ * f3 k := by
    linear_combination (f3 k₁ * f3 k₂ * f3 k) * hβ_prod
  rw [hc1, hc2]
  by_cases hk₁ : k₁ = k₀ ∨ k₁ = -k₀; swap
  · rcases not_or.mp hk₁ with ⟨h1, h2⟩; simp [f2, f3, freqFactor_other h1 h2, h1, h2]
  by_cases hk₂ : k₂ = k₀ ∨ k₂ = -k₀; swap
  · rcases not_or.mp hk₂ with ⟨h1, h2⟩; simp [f2, f3, freqFactor_other h1 h2, h1, h2]
  by_cases hk : k = k₀ ∨ k = -k₀; swap
  · rcases not_or.mp hk with ⟨h1, h2⟩; simp [f2, f3, freqFactor_other h1 h2, h1, h2]
  have hw1 : omega3 * omega3 * omega3 = 1 := by linear_combination omega3_cubed
  have hw2 : star omega3 * star omega3 * star omega3 = 1 := by linear_combination star_omega3_cubed
  have hw0 : (omega3 + star omega3) * (omega3 * star omega3 - 1) +
      (1 + omega3 + star omega3) = 0 := by
    linear_combination (omega3 + star omega3) * omega3_mul_star + one_add_omega3_add_star_omega3
  rcases hk₁ with rfl | rfl <;> rcases hk₂ with rfl | rfl <;> rcases hk with rfl | rfl <;>
    simp only [f2, f3, freqFactor_self, freqFactor_neg hk₀, star_one, star_star, hk₀, hk₀.symm,
      and_self, and_false, false_and, true_or, or_true, or_self, ite_true, ite_false] <;>
    [linear_combination hw1 + hw2; linear_combination hw0; linear_combination hw0;
     linear_combination hw0; linear_combination hw0; linear_combination hw0;
     linear_combination hw0; linear_combination hw1 + hw2]

/-- The signed order-$3$ canonical weight satisfies the off-diagonal zero-set $R_{\mathrm{c}}$. -/
theorem hasZeroSet_setRc_order3CanonicalRaw {K : Type*} [Neg K] [DecidableEq K]
    {k₀ : K} (hk₀ : k₀ ≠ -k₀) {α β : ParamIndex → ℂ}
    (hα_prod : α .a * α .b * α .c = 1) (hβ_prod : β .a * β .b * β .c = 1) :
    HasZeroSet (WeightSpace.ofRaw (order3CanonicalRaw k₀ α β)) (setRc K) := by
  rintro r ⟨k₁, k₂, k, hne, rfl⟩
  have hcond : ¬((k₁ = k₀ ∧ k₂ = k₀ ∧ k = k₀) ∨ (k₁ = -k₀ ∧ k₂ = -k₀ ∧ k = -k₀)) := by
    rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> exact hne ⟨rfl, rfl⟩
  simp [spCross_order3CanonicalRaw hk₀ hα_prod hβ_prod, hcond]

/-- The signed order-$3$ canonical weight achieves $r_{k_0 k_0 k_0} = 3$ and
$r_{-k_0, -k_0, -k_0} = 3$. -/
theorem spCross_diag_order3CanonicalRaw {K : Type*} [Neg K] [DecidableEq K]
    {k₀ : K} (hk₀ : k₀ ≠ -k₀) {α β : ParamIndex → ℂ}
    (hα_prod : α .a * α .b * α .c = 1) (hβ_prod : β .a * β .b * β .c = 1) :
    spCross k₀ k₀ k₀ (WeightSpace.ofRaw (order3CanonicalRaw k₀ α β)) = 3 ∧
      spCross (-k₀) (-k₀) (-k₀) (WeightSpace.ofRaw (order3CanonicalRaw k₀ α β)) = 3 :=
  ⟨by simp [spCross_order3CanonicalRaw hk₀ hα_prod hβ_prod],
   by simp [spCross_order3CanonicalRaw hk₀ hα_prod hβ_prod]⟩

/-! ### Real Pairwise-Product Necessary Condition and Polar-Sign Factorization -/

private theorem im_mul_star_eq_zero_aux {a b c : Fin 3 → ℂ}
    (ha0 : a 0 = 1) (hb0 : b 0 = 1) (hc0 : c 0 = 1)
    (habc_bar : ∑ j : Fin 3, a j * b j * star (c j) = 0)
    (hab_bar_c : ∑ j : Fin 3, a j * star (b j) * c j = 0)
    (ha_bar_bc : ∑ j : Fin 3, star (a j) * b j * c j = 0)
    (hdiag : ∑ j : Fin 3, a j * b j * c j ≠ 0) :
    ∀ j : Fin 3, (a j * star (b j)).im = 0 := by
  let u₁ := a 1 * star (b 1); let u₂ := a 2 * star (b 2)
  have h1 : 1 + u₁ * c 1 + u₂ * c 2 = 0 := by
    rw [Fin.sum_univ_three, ha0, hb0, hc0] at hab_bar_c; simpa [u₁, u₂] using hab_bar_c
  have h2 : 1 + u₁ * star (c 1) + u₂ * star (c 2) = 0 := by
    have hst : 1 + u₁ * star (c 1) + u₂ * star (c 2) =
        star (∑ j : Fin 3, star (a j) * b j * c j) := by
      rw [Fin.sum_univ_three, ha0, hb0, hc0]; simp only [u₁, u₂, star_add, star_mul, star_star,
        star_one]; ring
    rw [hst, ha_bar_bc, star_zero]
  have hre1 : (1 + u₁ * c 1 + u₂ * c 2).re = 0 := by rw [h1, Complex.zero_re]
  have him1 : (1 + u₁ * c 1 + u₂ * c 2).im = 0 := by rw [h1, Complex.zero_im]
  have hre2 : (1 + u₁ * star (c 1) + u₂ * star (c 2)).re = 0 := by rw [h2, Complex.zero_re]
  have him2 : (1 + u₁ * star (c 1) + u₂ * star (c 2)).im = 0 := by rw [h2, Complex.zero_im]
  simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.mul_re,
    Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im] at hre1 him1 hre2 him2
  have hA : u₁.re * (c 1).im + u₂.re * (c 2).im = 0 := by linarith
  have hB : u₁.im * (c 1).im + u₂.im * (c 2).im = 0 := by linarith
  have hC : 1 + u₁.re * (c 1).re + u₂.re * (c 2).re = 0 := by linarith
  have hD : u₁.im * (c 1).re + u₂.im * (c 2).re = 0 := by linarith
  have hs_nz : ¬((c 1).im = 0 ∧ (c 2).im = 0) := fun ⟨hs₁, hs₂⟩ => hdiag <| by
    rw [Fin.sum_univ_three, show c 0 = star (c 0) by simp [hc0],
      ← Complex.conj_eq_iff_im.mpr hs₁, ← Complex.conj_eq_iff_im.mpr hs₂]
    simpa [Fin.sum_univ_three] using habc_bar
  have hdet : u₂.re * u₁.im - u₁.re * u₂.im = 0 := by
    by_cases hs₁ : (c 1).im = 0
    · exact (mul_eq_zero.mp (show (u₂.re * u₁.im - u₁.re * u₂.im) * (c 2).im = 0 by
        linear_combination u₁.im * hA - u₁.re * hB)).resolve_right fun hs₂ => hs_nz ⟨hs₁, hs₂⟩
    · exact (mul_eq_zero.mp (show (u₂.re * u₁.im - u₁.re * u₂.im) * (c 1).im = 0 by
        linear_combination u₂.re * hB - u₂.im * hA)).resolve_right hs₁
  have hy₁ : u₁.im = 0 := by linear_combination -u₁.re * hD + u₁.im * hC - (c 2).re * hdet
  have hy₂ : u₂.im = 0 := by linear_combination -u₂.re * hD + u₂.im * hC + (c 1).re * hdet
  intro j; fin_cases j <;> [simp [ha0, hb0]; exact hy₁; exact hy₂]

/-- Real pairwise-product necessary condition for order-$3$ canonical weights: if
$\mathbf{a}, \mathbf{b}, \mathbf{c} \in \mathbb{C}^3$ satisfy $a_0 = b_0 = c_0 = 1$, the
off-diagonal $R_{\mathrm{c}}$ constraints $\sum_j a_j b_j \bar{c}_j = 0$,
$\sum_j a_j \bar{b}_j c_j = 0$, $\sum_j \bar{a}_j b_j c_j = 0$, and the non-vanishing diagonal
signal condition $\sum_j a_j b_j c_j \neq 0$, then
$\mathbf{a} \circ \bar{\mathbf{b}}, \mathbf{b} \circ \bar{\mathbf{c}},
\mathbf{c} \circ \bar{\mathbf{a}} \in \mathbb{R}^3$. -/
theorem order3_canonical_real_products_vec {a b c : Fin 3 → ℂ}
    (ha0 : a 0 = 1) (hb0 : b 0 = 1) (hc0 : c 0 = 1)
    (habc_bar : ∑ j : Fin 3, a j * b j * star (c j) = 0)
    (hab_bar_c : ∑ j : Fin 3, a j * star (b j) * c j = 0)
    (ha_bar_bc : ∑ j : Fin 3, star (a j) * b j * c j = 0)
    (hdiag : ∑ j : Fin 3, a j * b j * c j ≠ 0) :
    ∀ j : Fin 3,
      (a j * star (b j)).im = 0 ∧ (b j * star (c j)).im = 0 ∧ (c j * star (a j)).im = 0 :=
  have hcyc : ∀ {x y w : Fin 3 → ℂ}, x 0 = 1 → y 0 = 1 → w 0 = 1 →
      (∑ j, x j * y j * star (w j) = 0) → (∑ j, x j * star (y j) * w j = 0) →
      (∑ j, star (x j) * y j * w j = 0) → (∑ j, x j * y j * w j ≠ 0) →
      ∀ j, (x j * star (y j)).im = 0 := im_mul_star_eq_zero_aux
  fun j => ⟨hcyc ha0 hb0 hc0 habc_bar hab_bar_c ha_bar_bc hdiag j,
    hcyc hb0 hc0 ha0 (by convert ha_bar_bc using 1; exact Finset.sum_congr rfl fun j _ => by ring)
      (by convert habc_bar using 1; exact Finset.sum_congr rfl fun j _ => by ring)
      (by convert hab_bar_c using 1; exact Finset.sum_congr rfl fun j _ => by ring)
      (by convert hdiag using 1; exact Finset.sum_congr rfl fun j _ => by ring) j,
    hcyc hc0 ha0 hb0 (by convert hab_bar_c using 1; exact Finset.sum_congr rfl fun j _ => by ring)
      (by convert ha_bar_bc using 1; exact Finset.sum_congr rfl fun j _ => by ring)
      (by convert habc_bar using 1; exact Finset.sum_congr rfl fun j _ => by ring)
      (by convert hdiag using 1; exact Finset.sum_congr rfl fun j _ => by ring) j⟩

private theorem offDiag_sums_eq_zero {K : Type*} [Neg K] {q : ℕ}
    {z : RawWeight K q} (hz_herm : z.IsHermitian) {k₀ : K} (hk₀ : k₀ ≠ -k₀)
    (hz_rc : HasZeroSet (WeightSpace.ofRaw z) (setRc K)) :
    (∑ j : Fin q, z .a k₀ j * z .b k₀ j * star (z .c k₀ j) = 0) ∧
      (∑ j : Fin q, z .a k₀ j * star (z .b k₀ j) * z .c k₀ j = 0) ∧
      (∑ j : Fin q, star (z .a k₀ j) * z .b k₀ j * z .c k₀ j = 0) := by
  have hh := (RawWeight.isHermitian_iff z).mp hz_herm
  have h1 := spCross_eq_zero_of_hasZeroSet_setRc hz_rc (k₁ := k₀) (k₂ := k₀) (k := -k₀) (hk₀ ·.2)
  have h2 := spCross_eq_zero_of_hasZeroSet_setRc hz_rc (k₁ := k₀) (k₂ := -k₀) (k := k₀) (hk₀ ·.1)
  have h3 :=
    spCross_eq_zero_of_hasZeroSet_setRc hz_rc (k₁ := -k₀) (k₂ := k₀) (k := k₀) (hk₀ ·.1.symm)
  rw [spCross_ofRaw] at h1 h2 h3
  exact ⟨by simpa [hh .c k₀] using h1, by simpa [hh .b k₀] using h2, by simpa [hh .a k₀] using h3⟩

/-- For any order-$3$ Hermitian raw weight $\mathbf{z} \in \mathcal{Z}_3$ canonical at $k_0$
($k_0 \neq -k_0$) satisfying $R_{\mathrm{c}}$ and $r_{k_0 k_0 k_0}(\mathbf{z}) \neq 0$, the
pairwise Hadamard products $z_{a, k_0, j} \overline{z_{b, k_0, j}}$,
$z_{b, k_0, j} \overline{z_{c, k_0, j}}$, and $z_{c, k_0, j} \overline{z_{a, k_0, j}}$ are real for
all $j \in \mathrm{Fin}\ 3$. -/
theorem order3_canonical_real_products {K : Type*} [Neg K]
    {z : RawWeight K 3} (hz_herm : z.IsHermitian) {k₀ : K} (hk₀ : k₀ ≠ -k₀)
    (hz_can : z.IsCanonicalAt k₀) (hz_rc : HasZeroSet (WeightSpace.ofRaw z) (setRc K))
    (hdiag : spCross k₀ k₀ k₀ (WeightSpace.ofRaw z) ≠ 0) :
    ∀ j : Fin 3, (z .a k₀ j * star (z .b k₀ j)).im = 0 ∧
      (z .b k₀ j * star (z .c k₀ j)).im = 0 ∧ (z .c k₀ j * star (z .a k₀ j)).im = 0 := by
  obtain ⟨h1, h2, h3⟩ := offDiag_sums_eq_zero hz_herm hk₀ hz_rc
  have hc := (RawWeight.isCanonicalAt_iff k₀ z).mp hz_can
  exact order3_canonical_real_products_vec (hc .a).1 (hc .b).1 (hc .c).1 h1 h2 h3
    (spCross_ofRaw k₀ k₀ k₀ z ▸ hdiag)

private theorem im_swap_star_eq_zero {x y : ℂ} (h : (x * star y).im = 0) : (y * star x).im = 0 := by
  linarith [show (y * star x).im = -(x * star y).im by
    simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring]

private theorem eq_real_mul_unit_of_im_mul_star {z₀ w : ℂ} (hz₀ : z₀ ≠ 0)
    (him : (w * star z₀).im = 0) :
    ‖z₀ / (‖z₀‖ : ℂ)‖ = 1 ∧ ∃ r : ℝ, w = (r : ℂ) * (z₀ / (‖z₀‖ : ℂ)) := by
  set u₀ : ℂ := z₀ / (‖z₀‖ : ℂ); have hpos : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀
  have hu₀ : ‖u₀‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_self hpos.ne']
  have hwu : (w * star u₀).im = 0 := by
    have hp : w * star z₀ = (‖z₀‖ : ℂ) * (w * star u₀) := by
      nth_rw 1 [show z₀ = (‖z₀‖ : ℂ) * u₀ from
        (mul_div_cancel₀ z₀ (Complex.ofReal_ne_zero.mpr hpos.ne')).symm]
      rw [star_mul, Complex.star_def, Complex.conj_ofReal]; ring
    rw [hp, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at him
    exact (mul_eq_zero.mp him).resolve_left hpos.ne'
  refine ⟨hu₀, (w * star u₀).re, ?_⟩
  calc w = (w * star u₀) * u₀ := by linear_combination -w * norm_one_mul_star hu₀
    _ = ((w * star u₀).re : ℂ) * u₀ :=
        congrArg (· * u₀) (Complex.ext rfl (by rw [Complex.ofReal_im]; exact hwu))

private theorem exists_common_unit_phase {a b c : ℂ}
    (hab : (a * star b).im = 0) (hbc : (b * star c).im = 0) (hca : (c * star a).im = 0) :
    ∃ (u₀ : ℂ) (r : ParamIndex → ℝ),
      ‖u₀‖ = 1 ∧ a = (r .a : ℂ) * u₀ ∧ b = (r .b : ℂ) * u₀ ∧ c = (r .c : ℂ) * u₀ := by
  by_cases ha : a ≠ 0
  · obtain ⟨hu, rb, hrb⟩ := eq_real_mul_unit_of_im_mul_star ha (im_swap_star_eq_zero hab)
    obtain ⟨_, rc, hrc⟩ := eq_real_mul_unit_of_im_mul_star ha hca
    exact ⟨a / (‖a‖ : ℂ), fun | .a => ‖a‖ | .b => rb | .c => rc, hu,
      (mul_div_cancel₀ a (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha))).symm, hrb, hrc⟩
  · push Not at ha; by_cases hb : b ≠ 0
    · obtain ⟨hu, rc, hrc⟩ := eq_real_mul_unit_of_im_mul_star hb (im_swap_star_eq_zero hbc)
      exact ⟨b / (‖b‖ : ℂ), fun | .a => 0 | .b => ‖b‖ | .c => rc, hu, by simp [ha],
        (mul_div_cancel₀ b (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hb))).symm, hrc⟩
    · push Not at hb; by_cases hc : c ≠ 0
      · have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
        exact ⟨c / (‖c‖ : ℂ), fun | .a => 0 | .b => 0 | .c => ‖c‖,
          by rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_self hpos.ne'],
          by simp [ha], by simp [hb],
          (mul_div_cancel₀ c (Complex.ofReal_ne_zero.mpr hpos.ne')).symm⟩
      · push Not at hc; exact ⟨1, fun _ => 0, norm_one, by simp [ha], by simp [hb], by simp [hc]⟩

/-- Polar-sign factorization of any complex triple $(a, b, c) \in \mathbb{C}^3$ with real pairwise
conjugate products: if $\mathrm{Im}(a \bar{b}) = \mathrm{Im}(b \bar{c}) = \mathrm{Im}(c \bar{a}) =
0$, there exist signs $\sigma : \mathrm{ParamIndex} \to \{\pm 1\}$ with
$\sigma_a \sigma_b \sigma_c = 1$ and a unit phase $u \in \mathbb{C}$ ($\|u\| = 1$) such that
$z_p = \sigma_p \|z_p\| u$ for each $p \in \{a, b, c\}$. -/
theorem exists_polar_sign_factorization {a b c : ℂ}
    (hab : (a * star b).im = 0) (hbc : (b * star c).im = 0) (hca : (c * star a).im = 0) :
    ∃ (σ : ParamIndex → ℂ) (u : ℂ), (∀ p, σ p = 1 ∨ σ p = -1) ∧ σ .a * σ .b * σ .c = 1 ∧
      ‖u‖ = 1 ∧ a = σ .a * (‖a‖ : ℂ) * u ∧ b = σ .b * (‖b‖ : ℂ) * u ∧
      c = σ .c * (‖c‖ : ℂ) * u := by
  classical
  obtain ⟨u₀, r, hu₀, ha, hb, hc⟩ := exists_common_unit_phase hab hbc hca
  let s : ParamIndex → ℂ := fun p => if 0 ≤ r p then 1 else -1
  have hs_pm : ∀ p, s p = 1 ∨ s p = -1 := fun p => by
    dsimp [s]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hs_abs : ∀ p, s p * ((|r p| : ℝ) : ℂ) = (r p : ℂ) := fun p => by
    dsimp [s]; split_ifs with hp
    · rw [abs_of_nonneg hp, one_mul]
    · rw [abs_of_neg (not_le.mp hp)]; push_cast; ring
  have hnorm : ∀ {z : ℂ} {t : ℝ}, z = (t : ℂ) * u₀ → ‖z‖ = |t| := fun {z t} hz => by
    rw [hz, norm_mul, Complex.norm_real, hu₀, mul_one, Real.norm_eq_abs]
  let S : ℂ := s .a * s .b * s .c
  have hS_pm : S = 1 ∨ S = -1 := by
    rcases hs_pm .a with h1 | h1 <;> rcases hs_pm .b with h2 | h2 <;>
      rcases hs_pm .c with h3 | h3 <;> simp [S, h1, h2, h3]
  have hS_sq : S * S = 1 := by rcases hS_pm with h | h <;> simp [h]
  refine ⟨fun p => S * s p, S * u₀, fun p => by
    rcases hS_pm with h1 | h1 <;> rcases hs_pm p with h2 | h2 <;> simp [h1, h2],
    by change (S * s .a) * (S * s .b) * (S * s .c) = 1
       linear_combination S ^ 2 * (rfl : s .a * s .b * s .c = S) + (S * S + 1) * hS_sq,
    by rw [norm_mul, show ‖S‖ = 1 by rcases hS_pm with h | h <;> simp [h], hu₀, mul_one],
    by rw [hnorm ha, ha, ← hs_abs .a]; linear_combination -((|r .a| : ℝ) * s .a * u₀) * hS_sq,
    by rw [hnorm hb, hb, ← hs_abs .b]; linear_combination -((|r .b| : ℝ) * s .b * u₀) * hS_sq,
    by rw [hnorm hc, hc, ← hs_abs .c]; linear_combination -((|r .c| : ℝ) * s .c * u₀) * hS_sq⟩

private theorem polar_triple_eqs {a b c : ℂ} {σ : ParamIndex → ℂ} {u : ℂ}
    (hσ_pm : ∀ p, σ p = 1 ∨ σ p = -1) (hσ_prod : σ .a * σ .b * σ .c = 1) (hu : ‖u‖ = 1)
    (ha : a = σ .a * (‖a‖ : ℂ) * u) (hb : b = σ .b * (‖b‖ : ℂ) * u)
    (hc : c = σ .c * (‖c‖ : ℂ) * u) :
    a * b * c = ((‖a‖ * ‖b‖ * ‖c‖ : ℝ) : ℂ) * u ^ 3 ∧
      a * b * star c = ((‖a‖ * ‖b‖ * ‖c‖ : ℝ) : ℂ) * u := by
  have hσ_star : star (σ .c) = σ .c := by rcases hσ_pm .c with h | h <;> simp [h]
  refine ⟨?_, ?_⟩
  · nth_rw 1 [ha, hb, hc]; push_cast; linear_combination (‖a‖ : ℂ) * ‖b‖ * ‖c‖ * u ^ 3 * hσ_prod
  · nth_rw 1 [ha, hb, hc]; rw [star_mul, star_mul, hσ_star, Complex.star_def, Complex.conj_ofReal,
      ← Complex.star_def]; push_cast
    linear_combination (‖a‖ : ℂ) * ‖b‖ * ‖c‖ * u * (σ .a * σ .b * σ .c) * norm_one_mul_star hu +
      (‖a‖ : ℂ) * ‖b‖ * ‖c‖ * u * hσ_prod

private theorem canonical_vec_polar {a b c : Fin 3 → ℂ}
    (ha0 : a 0 = 1) (hb0 : b 0 = 1) (hc0 : c 0 = 1)
    (h1 : ∑ j : Fin 3, a j * b j * star (c j) = 0)
    (h2 : ∑ j : Fin 3, a j * star (b j) * c j = 0)
    (h3 : ∑ j : Fin 3, star (a j) * b j * c j = 0)
    (hdiag : ∑ j : Fin 3, a j * b j * c j ≠ 0) :
    let m : Fin 3 → ℝ := fun j => ‖a j‖ * ‖b j‖ * ‖c j‖
    ∃ (σ₁ σ₂ : ParamIndex → ℂ) (u : Fin 3 → ℂ),
      (∀ p, σ₁ p = 1 ∨ σ₁ p = -1) ∧ σ₁ .a * σ₁ .b * σ₁ .c = 1 ∧
      (∀ p, σ₂ p = 1 ∨ σ₂ p = -1) ∧ σ₂ .a * σ₂ .b * σ₂ .c = 1 ∧ u 0 = 1 ∧ (∀ j, ‖u j‖ = 1) ∧
      (a 1 = σ₁ .a * (‖a 1‖ : ℂ) * u 1 ∧ b 1 = σ₁ .b * (‖b 1‖ : ℂ) * u 1 ∧
        c 1 = σ₁ .c * (‖c 1‖ : ℂ) * u 1) ∧
      (a 2 = σ₂ .a * (‖a 2‖ : ℂ) * u 2 ∧ b 2 = σ₂ .b * (‖b 2‖ : ℂ) * u 2 ∧
        c 2 = σ₂ .c * (‖c 2‖ : ℂ) * u 2) ∧
      ∑ j : Fin 3, a j * b j * c j = ∑ j : Fin 3, (m j : ℂ) * (u j) ^ 3 ∧
      ∑ j : Fin 3, (m j : ℂ) * u j = 0 := by
  intro m; have hreal := order3_canonical_real_products_vec ha0 hb0 hc0 h1 h2 h3 hdiag
  obtain ⟨σ₁, u₁, hσ₁_pm, hσ₁_prod, hu₁_norm, ha₁, hb₁, hc₁⟩ :=
    exists_polar_sign_factorization (hreal 1).1 (hreal 1).2.1 (hreal 1).2.2
  obtain ⟨σ₂, u₂, hσ₂_pm, hσ₂_prod, hu₂_norm, ha₂, hb₂, hc₂⟩ :=
    exists_polar_sign_factorization (hreal 2).1 (hreal 2).2.1 (hreal 2).2.2
  obtain ⟨ht1, hb1⟩ := polar_triple_eqs hσ₁_pm hσ₁_prod hu₁_norm ha₁ hb₁ hc₁
  obtain ⟨ht2, hb2⟩ := polar_triple_eqs hσ₂_pm hσ₂_prod hu₂_norm ha₂ hb₂ hc₂
  have hm0 : m 0 = 1 := by dsimp [m]; rw [ha0, hb0, hc0]; simp
  refine ⟨σ₁, σ₂, ![1, u₁, u₂], hσ₁_pm, hσ₁_prod, hσ₂_pm, hσ₂_prod, rfl,
    fun j => by fin_cases j <;> simp [hu₁_norm, hu₂_norm], ⟨ha₁, hb₁, hc₁⟩, ⟨ha₂, hb₂, hc₂⟩, ?_, ?_⟩
  · rw [Fin.sum_univ_three, Fin.sum_univ_three]
    change a 0 * b 0 * c 0 + a 1 * b 1 * c 1 + a 2 * b 2 * c 2 =
      (m 0 : ℂ) * 1 ^ 3 + (m 1 : ℂ) * u₁ ^ 3 + (m 2 : ℂ) * u₂ ^ 3
    rw [ha0, hb0, hc0, hm0, Complex.ofReal_one, ht1, ht2]; dsimp [m]; ring
  · rw [Fin.sum_univ_three, ha0, hb0, hc0, star_one, mul_one, mul_one, hb1, hb2] at h1
    rw [Fin.sum_univ_three]; change (m 0 : ℂ) * 1 + (m 1 : ℂ) * u₁ + (m 2 : ℂ) * u₂ = 0
    rwa [hm0, Complex.ofReal_one, mul_one]

private theorem canonical_node_polar {K : Type*} [Neg K]
    {z : RawWeight K 3} (hz_herm : z.IsHermitian) {k₀ : K} (hk₀ : k₀ ≠ -k₀)
    (hz_can : z.IsCanonicalAt k₀) (hz_rc : HasZeroSet (WeightSpace.ofRaw z) (setRc K))
    (hdiag : spCross k₀ k₀ k₀ (WeightSpace.ofRaw z) ≠ 0) :
    let m : Fin 3 → ℝ := fun j => ‖z .a k₀ j‖ * ‖z .b k₀ j‖ * ‖z .c k₀ j‖
    ∃ (σ₁ σ₂ : ParamIndex → ℂ) (u : Fin 3 → ℂ),
      (∀ p, σ₁ p = 1 ∨ σ₁ p = -1) ∧ σ₁ .a * σ₁ .b * σ₁ .c = 1 ∧
      (∀ p, σ₂ p = 1 ∨ σ₂ p = -1) ∧ σ₂ .a * σ₂ .b * σ₂ .c = 1 ∧ u 0 = 1 ∧ (∀ j, ‖u j‖ = 1) ∧
      (∀ p, z p k₀ 1 = σ₁ p * (‖z p k₀ 1‖ : ℂ) * u 1 ∧
        z p k₀ 2 = σ₂ p * (‖z p k₀ 2‖ : ℂ) * u 2) ∧
      spCross k₀ k₀ k₀ (WeightSpace.ofRaw z) = ∑ j : Fin 3, (m j : ℂ) * (u j) ^ 3 ∧
      ∑ j : Fin 3, (m j : ℂ) * u j = 0 := by
  intro m; obtain ⟨h1, h2, h3⟩ := offDiag_sums_eq_zero hz_herm hk₀ hz_rc
  have hc := (RawWeight.isCanonicalAt_iff k₀ z).mp hz_can; rw [spCross_ofRaw] at hdiag ⊢
  obtain ⟨σ₁, σ₂, u, hσ₁_pm, hσ₁_prod, hσ₂_pm, hσ₂_prod, hu0, hu_norm,
    ⟨ha₁, hb₁, hc₁⟩, ⟨ha₂, hb₂, hc₂⟩, hsp_eq, hsum_u⟩ :=
    canonical_vec_polar (hc .a).1 (hc .b).1 (hc .c).1 h1 h2 h3 hdiag
  exact ⟨σ₁, σ₂, u, hσ₁_pm, hσ₁_prod, hσ₂_pm, hσ₂_prod, hu0, hu_norm,
    fun | .a => ⟨ha₁, ha₂⟩ | .b => ⟨hb₁, hb₂⟩ | .c => ⟨hc₁, hc₂⟩, hsp_eq, hsum_u⟩

/-! ### $L_2$-Regularized Cubic Optimization Objective -/

/-- Exact SOS decomposition for the $L_2$-regularized order-$3$ canonical optimization objective:
when $x_0 = 2$ and $\sum_{j=0}^2 m_j x_j = 0$,
$$\sum_{j=0}^2 m_j x_j^3 - \epsilon \sum_{j=0}^2 m_j^2 =
  \frac{3}{\epsilon} + m_1 (x_1 + 1)^2 (x_1 - 2) + m_2 (x_2 + 1)^2 (x_2 - 2) -
  \epsilon \sum_{j=0}^2 \Big(m_j - \frac{1}{\epsilon}\Big)^2.$$ -/
theorem order3_l2_reg_identity {ε : ℝ} (hε : ε ≠ 0) {m x : Fin 3 → ℝ}
    (hx0 : x 0 = 2) (hsum : ∑ j : Fin 3, m j * x j = 0) :
    ∑ j : Fin 3, m j * (x j) ^ 3 - ε * ∑ j : Fin 3, (m j) ^ 2 =
      3 / ε + m 1 * (x 1 + 1) ^ 2 * (x 1 - 2) + m 2 * (x 2 + 1) ^ 2 * (x 2 - 2) -
        ε * ∑ j : Fin 3, (m j - 1 / ε) ^ 2 := by
  rw [Fin.sum_univ_three, hx0] at hsum; rw [Fin.sum_univ_three, Fin.sum_univ_three,
    Fin.sum_univ_three, hx0]
  have h1 : m 0 * (2 : ℝ) ^ 3 + m 1 * (x 1) ^ 3 + m 2 * (x 2) ^ 3 - 2 * (m 0 + m 1 + m 2) =
      m 1 * (x 1 + 1) ^ 2 * (x 1 - 2) + m 2 * (x 2 + 1) ^ 2 * (x 2 - 2) := by
    linear_combination 3 * hsum
  have h2 : 2 * (m 0 + m 1 + m 2) - ε * ((m 0) ^ 2 + (m 1) ^ 2 + (m 2) ^ 2) =
      3 / ε - ε * ((m 0 - 1 / ε) ^ 2 + (m 1 - 1 / ε) ^ 2 + (m 2 - 1 / ε) ^ 2) := by
    field_simp [hε]; ring
  linarith

/-- For any $\epsilon > 0$, non-negative magnitudes $m_j \ge 0$, and $x_j \le 2$ with $x_0 = 2$ and
$\sum_{j=0}^2 m_j x_j = 0$, the $L_2$-regularized order-$3$ objective satisfies
$\sum_{j=0}^2 m_j x_j^3 - \epsilon \sum_{j=0}^2 m_j^2 \le 3 / \epsilon$. -/
theorem order3_l2_reg_bound {ε : ℝ} (hε : 0 < ε) {m x : Fin 3 → ℝ}
    (hm : ∀ j : Fin 3, 0 ≤ m j) (hx0 : x 0 = 2) (hx_le : ∀ j : Fin 3, x j ≤ 2)
    (hsum : ∑ j : Fin 3, m j * x j = 0) :
    ∑ j : Fin 3, m j * (x j) ^ 3 - ε * ∑ j : Fin 3, (m j) ^ 2 ≤ 3 / ε := by
  rw [order3_l2_reg_identity hε.ne' hx0 hsum]
  have hnp : ∀ j, m j * (x j + 1) ^ 2 * (x j - 2) ≤ 0 := fun j =>
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hm j) (sq_nonneg _)) (sub_nonpos.mpr (hx_le j))
  linarith [hnp 1, hnp 2, mul_nonneg hε.le (Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) =>
    sq_nonneg (m j - 1 / ε))]

private theorem sum_three_sq_eq_zero {a b c : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 :=
  ⟨sq_eq_zero_iff.mp (by nlinarith [sq_nonneg b, sq_nonneg c]),
   sq_eq_zero_iff.mp (by nlinarith [sq_nonneg a, sq_nonneg c]),
   sq_eq_zero_iff.mp (by nlinarith [sq_nonneg a, sq_nonneg b])⟩

/-- Under the constraints $m_j \ge 0$, $x_0 = 2$, $x_j \le 2$, and $\sum_{j=0}^2 m_j x_j = 0$, the
$L_2$-regularized order-$3$ objective achieves its global maximum $3 / \epsilon$ if and only if
$m_0 = m_1 = m_2 = 1 / \epsilon$ and $x_1 = x_2 = -1$. -/
theorem order3_l2_reg_eq_iff {ε : ℝ} (hε : 0 < ε) {m x : Fin 3 → ℝ}
    (hm : ∀ j : Fin 3, 0 ≤ m j) (hx0 : x 0 = 2) (hx_le : ∀ j : Fin 3, x j ≤ 2)
    (hsum : ∑ j : Fin 3, m j * x j = 0) :
    ∑ j : Fin 3, m j * (x j) ^ 3 - ε * ∑ j : Fin 3, (m j) ^ 2 = 3 / ε ↔
      m 0 = 1 / ε ∧ m 1 = 1 / ε ∧ m 2 = 1 / ε ∧ x 1 = -1 ∧ x 2 = -1 := by
  rw [order3_l2_reg_identity hε.ne' hx0 hsum]; constructor
  · intro heq; rw [Fin.sum_univ_three] at heq
    have hnp : ∀ j, m j * (x j + 1) ^ 2 * (x j - 2) ≤ 0 := fun j =>
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hm j) (sq_nonneg _)) (sub_nonpos.mpr (hx_le j))
    have hsq : (m 0 - 1 / ε) ^ 2 + (m 1 - 1 / ε) ^ 2 + (m 2 - 1 / ε) ^ 2 = 0 := by
      nlinarith [hnp 1, hnp 2, sq_nonneg (m 0 - 1 / ε), sq_nonneg (m 1 - 1 / ε),
        sq_nonneg (m 2 - 1 / ε)]
    obtain ⟨hm0, hm1, hm2⟩ := sum_three_sq_eq_zero hsq; rw [sub_eq_zero] at hm0 hm1 hm2
    rw [hsq, mul_zero, sub_zero] at heq; have hε_ne : (1 / ε : ℝ) ≠ 0 := one_div_ne_zero hε.ne'
    have hx_sum : 2 + x 1 + x 2 = 0 := by
      rw [Fin.sum_univ_three, hx0, hm0, hm1, hm2] at hsum
      exact (mul_eq_zero.mp (show (1 / ε) * (2 + x 1 + x 2) = 0 by
        linear_combination hsum)).resolve_left hε_ne
    have hroot : ∀ y : ℝ, (1 / ε) * (y + 1) ^ 2 * (y - 2) = 0 → y = -1 ∨ y = 2 := fun y hy =>
      (mul_eq_zero.mp hy).elim (fun hl => Or.inl (by
        linarith [sq_eq_zero_iff.mp ((mul_eq_zero.mp hl).resolve_left hε_ne)]))
        (fun hr => Or.inr (sub_eq_zero.mp hr))
    rcases hroot (x 1) (by rw [← hm1]; linarith [hnp 1, hnp 2]) with hx1 | hx1 <;>
      rcases hroot (x 2) (by rw [← hm2]; linarith [hnp 1, hnp 2]) with hx2 | hx2 <;>
      [exact ⟨hm0, hm1, hm2, hx1, hx2⟩; linarith; linarith; linarith]
  · rintro ⟨hm0, hm1, hm2, hx1, hx2⟩; rw [Fin.sum_univ_three, hm0, hm1, hm2, hx1, hx2]; ring

private theorem unit_sum_eq_zero_omega3_cases {u₁ u₂ : ℂ} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1)
    (hsum : 1 + u₁ + u₂ = 0) :
    (u₁ = omega3 ∧ u₂ = star omega3) ∨ (u₁ = star omega3 ∧ u₂ = omega3) := by
  have hre_sum : u₁.re + u₂.re = -1 := by have h := congrArg Complex.re hsum; simp at h; linarith
  have him_sum : u₁.im + u₂.im = 0 := by have h := congrArg Complex.im hsum; simp at h; linarith
  have hsq : ∀ {z : ℂ}, ‖z‖ = 1 → z.re ^ 2 + z.im ^ 2 = 1 := fun {z} hz => by
    have hns := Complex.normSq_eq_norm_sq z; rw [hz, one_pow, Complex.normSq_apply] at hns; linarith
  have hre_sq : u₁.re ^ 2 = u₂.re ^ 2 := by
    have him_eq : u₁.im ^ 2 = u₂.im ^ 2 := by rw [show u₁.im = -u₂.im by linarith]; ring
    linarith [hsq hu₁, hsq hu₂, him_eq]
  have hre_eq : u₁.re = -1 / 2 ∧ u₂.re = -1 / 2 :=
    (sq_eq_sq_iff_eq_or_eq_neg.mp hre_sq).elim (fun _ => ⟨by linarith, by linarith⟩)
      fun _ => by exfalso; linarith
  have him_sq : u₁.im ^ 2 = (Real.sqrt 3 / 2) ^ 2 := by
    nlinarith [hsq hu₁, hre_eq.1, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp him_sq with him1 | him1
  · exact Or.inl ⟨Complex.ext (hre_eq.1.trans omega3_re.symm) (him1.trans omega3_im.symm),
      Complex.ext (hre_eq.2.trans star_omega3_re.symm) (by rw [star_omega3_im]; linarith)⟩
  · exact Or.inr ⟨Complex.ext (hre_eq.1.trans star_omega3_re.symm) (him1.trans star_omega3_im.symm),
      Complex.ext (hre_eq.2.trans omega3_re.symm) (by rw [omega3_im]; linarith)⟩

/-- Complex phase characterization of the $L_2$-regularized order-$3$ maximum: for unit complex
numbers $u_0, u_1, u_2 \in \mathbb{C}$ ($\|u_j\| = 1$) with $u_0 = 1$ and
$\sum_{j=0}^2 m_j u_j = 0$, the regularized objective
$\sum_{j=0}^2 m_j \mathrm{Re}(u_j^3 + \bar{u}_j^3) - \epsilon \sum_{j=0}^2 m_j^2$ is at most
$3 / \epsilon$, with equality if and only if $m_0 = m_1 = m_2 = 1 / \epsilon$ and
$\{u_1, u_2\} = \{\omega_3, \bar{\omega}_3\}$. -/
theorem order3_complex_l2_reg_max_iff {ε : ℝ} (hε : 0 < ε)
    {m : Fin 3 → ℝ} (hm : ∀ j : Fin 3, 0 ≤ m j)
    {u : Fin 3 → ℂ} (hu0 : u 0 = 1) (hu_norm : ∀ j : Fin 3, ‖u j‖ = 1)
    (hsum : ∑ j : Fin 3, (m j : ℂ) * u j = 0) :
    (∑ j : Fin 3, m j * ((u j) ^ 3 + (star (u j)) ^ 3).re - ε * ∑ j : Fin 3, (m j) ^ 2 ≤
        3 / ε) ∧
      (∑ j : Fin 3, m j * ((u j) ^ 3 + (star (u j)) ^ 3).re - ε * ∑ j : Fin 3, (m j) ^ 2 =
          3 / ε ↔
        m 0 = 1 / ε ∧ m 1 = 1 / ε ∧ m 2 = 1 / ε ∧
          ((u 1 = omega3 ∧ u 2 = star omega3) ∨ (u 1 = star omega3 ∧ u 2 = omega3))) := by
  let x : Fin 3 → ℝ := fun j => 2 * (u j).re
  have hx0 : x 0 = 2 := by simp [x, hu0]
  have hx_le : ∀ j : Fin 3, x j ≤ 2 := fun j => by
    have hre := Complex.re_le_norm (u j); rw [hu_norm j] at hre; dsimp [x]; linarith
  have hsum_re : ∑ j : Fin 3, m j * x j = 0 := by
    have hre := congrArg Complex.re hsum; rw [Complex.re_sum, Complex.zero_re] at hre
    have hmul : ∑ j : Fin 3, m j * x j = 2 * ∑ j : Fin 3, ((m j : ℂ) * u j).re := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by simp [x, Complex.mul_re]; ring
    rw [hmul, hre, mul_zero]
  have hcube_re :
      ∀ j : Fin 3, ((u j) ^ 3 + (star (u j)) ^ 3).re = (x j) ^ 3 - 3 * x j := fun j => by
    have hnsq : (u j).re ^ 2 + (u j).im ^ 2 = 1 := by
      have h1 := Complex.normSq_eq_norm_sq (u j)
      rw [hu_norm j, one_pow, Complex.normSq_apply] at h1; linarith
    rw [show (u j) ^ 3 = u j * (u j * u j) by ring,
      show (star (u j)) ^ 3 = star (u j) * (star (u j) * star (u j)) by ring]
    dsimp [x]; simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    linear_combination -6 * (u j).re * hnsq
  have hobj_eq :
      ∑ j : Fin 3, m j * ((u j) ^ 3 + (star (u j)) ^ 3).re - ε * ∑ j : Fin 3, (m j) ^ 2 =
        ∑ j : Fin 3, m j * (x j) ^ 3 - ε * ∑ j : Fin 3, (m j) ^ 2 := by
    have hsub : ∑ j : Fin 3, m j * ((u j) ^ 3 + (star (u j)) ^ 3).re =
        ∑ j : Fin 3, m j * (x j) ^ 3 - 3 * ∑ j : Fin 3, m j * x j := by
      simp_rw [hcube_re, mul_sub]; rw [Finset.sum_sub_distrib, Finset.mul_sum]
      exact congrArg₂ (· - ·) rfl (Finset.sum_congr rfl fun j _ => by ring)
    rw [hsub, hsum_re, mul_zero, sub_zero]
  rw [hobj_eq]; refine ⟨order3_l2_reg_bound hε hm hx0 hx_le hsum_re, ?_⟩
  rw [order3_l2_reg_eq_iff hε hm hx0 hx_le hsum_re]; constructor
  · rintro ⟨hm0, hm1, hm2, -, -⟩; rw [Fin.sum_univ_three, hu0, hm0, hm1, hm2] at hsum
    have hε_ne : ((1 / ε : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (one_div_ne_zero hε.ne')
    have hu_sum : 1 + u 1 + u 2 = 0 := (mul_eq_zero.mp
      (show ((1 / ε : ℝ) : ℂ) * (1 + u 1 + u 2) = 0 by linear_combination hsum)).resolve_left hε_ne
    exact ⟨hm0, hm1, hm2, unit_sum_eq_zero_omega3_cases (hu_norm 1) (hu_norm 2) hu_sum⟩
  · rintro ⟨hm0, hm1, hm2, (⟨hu1, hu2⟩ | ⟨hu1, hu2⟩)⟩ <;>
    · refine ⟨hm0, hm1, hm2, ?_, ?_⟩ <;> · simp [x, hu1, hu2]; norm_num

/-! ### Heron-Cubic Identity and Complete Weight-Norm Characterization -/

private def heronPoly (a b c : ℝ) : ℝ :=
  2 * a ^ 2 * b ^ 2 + 2 * b ^ 2 * c ^ 2 + 2 * c ^ 2 * a ^ 2 - a ^ 4 - b ^ 4 - c ^ 4

private theorem two_unit_sum_cube_zero {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {u v : ℂ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : (a : ℂ) * u + (b : ℂ) * v = 0) :
    (a : ℂ) * u ^ 3 + (b : ℂ) * v ^ 3 = 0 := by
  have hn := congrArg norm (eq_neg_of_add_eq_zero_right h)
  rw [norm_mul, norm_neg, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, hu, hv, mul_one, mul_one] at hn
  subst hn; linear_combination (u ^ 2 - u * v + v ^ 2) * h

private theorem heron_cubic_norm_eq {m : Fin 3 → ℝ} (hm : ∀ j, 0 ≤ m j)
    {u : Fin 3 → ℂ} (hu : ∀ j, ‖u j‖ = 1) (hsum : ∑ j : Fin 3, (m j : ℂ) * u j = 0) :
    0 ≤ heronPoly (m 0) (m 1) (m 2) ∧
      m 0 * m 1 * m 2 * ‖∑ j : Fin 3, (m j : ℂ) * (u j) ^ 3‖ = heronPoly (m 0) (m 1) (m 2) ∧
      (∑ j : Fin 3, (m j : ℂ) * (u j) ^ 3 ≠ 0 → 0 < m 0 ∧ 0 < m 1 ∧ 0 < m 2) := by
  let z : Fin 3 → ℂ := fun j => (m j : ℂ) * u j
  have hz_sq : ∀ j, (m j : ℂ) * (u j) ^ 3 * star (z j) = (z j) ^ 2 := fun j => by
    change (m j : ℂ) * (u j) ^ 3 * star ((m j : ℂ) * u j) = ((m j : ℂ) * u j) ^ 2
    rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
    linear_combination (m j : ℂ) ^ 2 * (u j) ^ 2 * norm_one_mul_star (hu j)
  have hs_eq : ∀ j, z j * star (z j) = ((m j ^ 2 : ℝ) : ℂ) := fun j => by
    change ((m j : ℂ) * u j) * star ((m j : ℂ) * u j) = ((m j ^ 2 : ℝ) : ℂ)
    rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]; push_cast
    linear_combination (m j : ℂ) ^ 2 * norm_one_mul_star (hu j)
  have hz2 : z 2 = -(z 0 + z 1) := by
    have hz_sum : z 0 + z 1 + z 2 = 0 := by simpa [z, Fin.sum_univ_three] using hsum
    linear_combination hz_sum
  have hprod : star (z 0) * star (z 1) * star (z 2) * ∑ j : Fin 3, (m j : ℂ) * (u j) ^ 3 =
      -(z 0 * star (z 1) - z 1 * star (z 0)) ^ 2 := by
    have h1 : star (z 0) * star (z 1) * star (z 2) * ∑ j : Fin 3, (m j : ℂ) * (u j) ^ 3 =
        (z 0) ^ 2 * star (z 1) * star (z 2) + (z 1) ^ 2 * star (z 2) * star (z 0) +
          (z 2) ^ 2 * star (z 0) * star (z 1) := by
      rw [Fin.sum_univ_three]; linear_combination star (z 1) * star (z 2) * hz_sq 0 +
        star (z 2) * star (z 0) * hz_sq 1 + star (z 0) * star (z 1) * hz_sq 2
    rw [h1, hz2, star_neg, star_add]; ring
  have hring2 : -(z 0 * star (z 1) - z 1 * star (z 0)) ^ 2 =
      ((heronPoly (m 0) (m 1) (m 2) : ℝ) : ℂ) := by
    have hsub : -(z 0 * star (z 1) - z 1 * star (z 0)) ^ 2 =
        2 * (z 0 * star (z 0)) * (z 1 * star (z 1)) + 2 * (z 1 * star (z 1)) * (z 2 * star (z 2)) +
          2 * (z 2 * star (z 2)) * (z 0 * star (z 0)) -
          (z 0 * star (z 0)) ^ 2 - (z 1 * star (z 1)) ^ 2 - (z 2 * star (z 2)) ^ 2 := by
      rw [hz2, star_neg, star_add]; ring
    rw [hsub, hs_eq 0, hs_eq 1, hs_eq 2]; dsimp [heronPoly]; push_cast; ring
  have hheron_nn : 0 ≤ heronPoly (m 0) (m 1) (m 2) := by
    have hre := congrArg Complex.re hring2.symm
    rw [Complex.ofReal_re, show z 1 * star (z 0) =
      star (z 0 * star (z 1)) by simp [star_mul]] at hre
    have him : heronPoly (m 0) (m 1) (m 2) = 4 * (z 0 * star (z 1)).im ^ 2 := by
      rw [hre]; simp only [sq, Complex.neg_re, Complex.mul_re, Complex.sub_re, Complex.sub_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
    rw [him]; positivity
  have hnorm_eq : m 0 * m 1 * m 2 * ‖∑ j : Fin 3, (m j : ℂ) * (u j) ^ 3‖ =
      heronPoly (m 0) (m 1) (m 2) := by
    have hn := congrArg norm (hprod.trans hring2)
    have hzn : ∀ j, ‖z j‖ = m j := fun j => by
      dsimp [z]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hm j), hu j, mul_one]
    rwa [norm_mul, norm_mul, norm_mul, norm_star, norm_star, norm_star, hzn 0, hzn 1, hzn 2,
      Complex.norm_real, Real.norm_of_nonneg hheron_nn] at hn
  refine ⟨hheron_nn, hnorm_eq, fun hne => ?_⟩; rw [Fin.sum_univ_three] at hsum
  refine ⟨(hm 0).lt_of_ne' fun h0 => hne ?_, (hm 1).lt_of_ne' fun h1 => hne ?_,
    (hm 2).lt_of_ne' fun h2 => hne ?_⟩
  · rw [Fin.sum_univ_three, h0]
    simp [two_unit_sum_cube_zero (hm 1) (hm 2) (hu 1) (hu 2) (by simpa [h0] using hsum)]
  · rw [Fin.sum_univ_three, h1]
    simp [two_unit_sum_cube_zero (hm 0) (hm 2) (hu 0) (hu 2) (by simpa [h1] using hsum)]
  · rw [Fin.sum_univ_three, h2]
    simp [two_unit_sum_cube_zero (hm 0) (hm 1) (hu 0) (hu 1) (by simpa [h2] using hsum)]

private theorem deg6Poly_nonneg {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    0 ≤ p ^ 6 + q ^ 6 + r ^ 6 - 2 * p ^ 3 * q ^ 3 - 2 * q ^ 3 * r ^ 3 - 2 * r ^ 3 * p ^ 3 +
      3 * p ^ 2 * q ^ 2 * r ^ 2 := by
  have hbase : ∀ a b c : ℝ, 0 ≤ a → a ≤ b → b ≤ c →
      0 ≤ a ^ 6 + b ^ 6 + c ^ 6 - 2 * a ^ 3 * b ^ 3 - 2 * b ^ 3 * c ^ 3 - 2 * c ^ 3 * a ^ 3 +
        3 * a ^ 2 * b ^ 2 * c ^ 2 := fun a b c ha hab hbc => by
    set x := b - a; set y := c - b
    have hx : 0 ≤ x := sub_nonneg.mpr hab; have hy : 0 ≤ y := sub_nonneg.mpr hbc
    have hexp : a ^ 6 + (a + x) ^ 6 + (a + x + y) ^ 6 - 2 * a ^ 3 * (a + x) ^ 3 -
        2 * (a + x) ^ 3 * (a + x + y) ^ 3 - 2 * (a + x + y) ^ 3 * a ^ 3 +
        3 * a ^ 2 * (a + x) ^ 2 * (a + x + y) ^ 2 =
        6 * a ^ 4 * x ^ 2 + 6 * a ^ 4 * x * y + 6 * a ^ 4 * y ^ 2 + 8 * a ^ 3 * x ^ 3 +
        12 * a ^ 3 * x ^ 2 * y + 36 * a ^ 3 * x * y ^ 2 + 16 * a ^ 3 * y ^ 3 + 3 * a ^ 2 * x ^ 4 +
        6 * a ^ 2 * x ^ 3 * y + 57 * a ^ 2 * x ^ 2 * y ^ 2 + 54 * a ^ 2 * x * y ^ 3 +
        15 * a ^ 2 * y ^ 4 + 36 * a * x ^ 3 * y ^ 2 + 54 * a * x ^ 2 * y ^ 3 +
        30 * a * x * y ^ 4 + 6 * a * y ^ 5 + 9 * x ^ 4 * y ^ 2 + 18 * x ^ 3 * y ^ 3 +
        15 * x ^ 2 * y ^ 4 + 6 * x * y ^ 5 + y ^ 6 := by ring
    rw [show b = a + x by linarith, show c = a + x + y by linarith, hexp]; positivity
  rcases le_total p q with hpq | hqp <;> rcases le_total q r with hqr | hrq <;>
    rcases le_total p r with hpr | hrp <;> first | exact hbase p q r hp hpq hqr |
      exact (hbase p r q hp hpr hrq).trans_eq (by ring) |
      exact (hbase q p r hq hqp hpr).trans_eq (by ring) |
      exact (hbase q r p hq hqr hrp).trans_eq (by ring) |
      exact (hbase r p q hr hrp hpq).trans_eq (by ring) |
      exact (hbase r q p hr hrq hqp).trans_eq (by ring)

private noncomputable def cbrtPos (x : ℝ) : ℝ := x ^ (1 / 3 : ℝ)
private theorem cbrtPos_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ cbrtPos x := Real.rpow_nonneg hx _
private theorem cbrtPos_cubed {x : ℝ} (hx : 0 ≤ x) : (cbrtPos x) ^ 3 = x := by
  dsimp [cbrtPos]; rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

private theorem cubic_am_gm {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    3 * (u * v * w) ≤ u ^ 3 + v ^ 3 + w ^ 3 ∧
      (u ^ 3 + v ^ 3 + w ^ 3 = 3 * (u * v * w) → u = v ∧ v = w) := by
  have hid : u ^ 3 + v ^ 3 + w ^ 3 - 3 * (u * v * w) =
      (u + v + w) * ((u - v) ^ 2 + (v - w) ^ 2 + (w - u) ^ 2) / 2 := by ring
  refine ⟨by nlinarith [sq_nonneg (u - v), sq_nonneg (v - w), sq_nonneg (w - u)], fun heq => ?_⟩
  by_cases hsum : u + v + w = 0
  · exact ⟨by linarith, by linarith⟩
  · have hsq := (mul_eq_zero.mp (show (u + v + w) * ((u - v) ^ 2 + (v - w) ^ 2 + (w - u) ^ 2) = 0
      by linarith)).resolve_left hsum
    exact ⟨by nlinarith [sq_nonneg (u - v), sq_nonneg (v - w), sq_nonneg (w - u)],
      by nlinarith [sq_nonneg (u - v), sq_nonneg (v - w), sq_nonneg (w - u)]⟩

private theorem cubic_am_gm_norm_sq (a b c : ℂ) :
    3 * (cbrtPos (‖a‖ ^ 2) * cbrtPos (‖b‖ ^ 2) * cbrtPos (‖c‖ ^ 2)) ≤
      ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 := by
  have h := (cubic_am_gm (cbrtPos_nonneg (sq_nonneg ‖a‖)) (cbrtPos_nonneg (sq_nonneg ‖b‖))
    (cbrtPos_nonneg (sq_nonneg ‖c‖))).1
  rwa [cbrtPos_cubed (sq_nonneg _), cbrtPos_cubed (sq_nonneg _), cbrtPos_cubed (sq_nonneg _)] at h

private theorem cube_sum_ge_27_mul {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    27 * p * q * r ≤ (p + q + r) ^ 3 ∧
      ((p + q + r) ^ 3 = 27 * p * q * r → p = q ∧ q = r) := by
  obtain ⟨hle, heq⟩ := cubic_am_gm (cbrtPos_nonneg hp) (cbrtPos_nonneg hq) (cbrtPos_nonneg hr)
  rw [cbrtPos_cubed hp, cbrtPos_cubed hq, cbrtPos_cubed hr] at hle heq
  set s := cbrtPos p * cbrtPos q * cbrtPos r
  have hs_nn : 0 ≤ s :=
    mul_nonneg (mul_nonneg (cbrtPos_nonneg hp) (cbrtPos_nonneg hq)) (cbrtPos_nonneg hr)
  have hs3 : s ^ 3 = p * q * r := by
    calc s ^ 3 = (cbrtPos p) ^ 3 * (cbrtPos q) ^ 3 * (cbrtPos r) ^ 3 := by dsimp [s]; ring
      _ = p * q * r := by rw [cbrtPos_cubed hp, cbrtPos_cubed hq, cbrtPos_cubed hr]
  have h27s : 27 * p * q * r = (3 * s) ^ 3 := by linear_combination -27 * hs3
  refine ⟨h27s ▸ pow_le_pow_left₀ (by positivity) hle 3, fun h => ?_⟩
  have hlin : p + q + r = 3 * s := by
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd h
        (ne_of_lt ((pow_lt_pow_left₀ hlt (by positivity) three_ne_zero).trans_eq h27s.symm))
    · exact absurd h (ne_of_gt (h27s ▸ pow_lt_pow_left₀ hgt (by positivity) three_ne_zero))
  obtain ⟨h1, h2⟩ := heq hlin
  exact ⟨by rw [← cbrtPos_cubed hp, ← cbrtPos_cubed hq, h1],
    by rw [← cbrtPos_cubed hq, ← cbrtPos_cubed hr, h2]⟩

private theorem norm_eq_one_of_sq_sum_eq_three {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsum : a ^ 2 + b ^ 2 + c ^ 2 = 3)
    (hp : cbrtPos (a ^ 2) * cbrtPos (b ^ 2) * cbrtPos (c ^ 2) = 1) :
    a = 1 ∧ b = 1 ∧ c = 1 := by
  have hu3 := cbrtPos_cubed (sq_nonneg a); have hv3 := cbrtPos_cubed (sq_nonneg b)
  have hw3 := cbrtPos_cubed (sq_nonneg c)
  obtain ⟨huv, hvw⟩ := (cubic_am_gm (cbrtPos_nonneg (sq_nonneg a)) (cbrtPos_nonneg (sq_nonneg b))
    (cbrtPos_nonneg (sq_nonneg c))).2 (by rw [hu3, hv3, hw3, hp]; linarith)
  have hp' := hp; rw [← hvw, ← huv] at hp'
  have ha2 : a ^ 2 = 1 := by linarith [show cbrtPos (a ^ 2) ^ 3 = 1 by linear_combination hp']
  have hb2 : b ^ 2 = 1 := by rw [← hv3, ← huv, hu3, ha2]
  have hc2 : c ^ 2 = 1 := by rw [← hw3, ← hvw, ← huv, hu3, ha2]
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

private theorem heron_vec_bound {a b c : Fin 3 → ℂ}
    (h1 : ∑ j : Fin 3, a j * b j * star (c j) = 0)
    (h2 : ∑ j : Fin 3, a j * star (b j) * c j = 0)
    (h3 : ∑ j : Fin 3, star (a j) * b j * c j = 0)
    (hdiag : ∑ j : Fin 3, a j * b j * c j ≠ 0) :
    let p : Fin 3 → ℝ := fun j =>
      cbrtPos (‖a j‖ ^ 2) * cbrtPos (‖b j‖ ^ 2) * cbrtPos (‖c j‖ ^ 2)
    0 < p 0 ∧ 0 < p 1 ∧ 0 < p 2 ∧
      3 * ‖∑ j : Fin 3, a j * b j * c j‖ ^ 2 ≤ 27 * p 0 * p 1 * p 2 ∧
      27 * p 0 * p 1 * p 2 ≤ (p 0 + p 1 + p 2) ^ 3 ∧
      3 * (p 0 + p 1 + p 2) ≤ ∑ j : Fin 3, (‖a j‖ ^ 2 + ‖b j‖ ^ 2 + ‖c j‖ ^ 2) := by
  intro p; obtain ⟨j₀, _, hj₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdiag
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 j₀
  have ha0_ne : a (σ 0) ≠ 0 := by
    dsimp [σ]; rw [Equiv.swap_apply_left]; exact left_ne_zero_of_mul (left_ne_zero_of_mul hj₀)
  have hb0_ne : b (σ 0) ≠ 0 := by
    dsimp [σ]; rw [Equiv.swap_apply_left]; exact right_ne_zero_of_mul (left_ne_zero_of_mul hj₀)
  have hc0_ne : c (σ 0) ≠ 0 := by
    dsimp [σ]; rw [Equiv.swap_apply_left]; exact right_ne_zero_of_mul hj₀
  let a' : Fin 3 → ℂ := fun j => a (σ j) / a (σ 0)
  let b' : Fin 3 → ℂ := fun j => b (σ j) / b (σ 0)
  let c' : Fin 3 → ℂ := fun j => c (σ j) / c (σ 0)
  have hdiv0 : ∀ (f g h : Fin 3 → ℂ) (x y w : ℂ), (∑ j : Fin 3, f j * g j * h j = 0) →
      ∑ j : Fin 3, (f (σ j) / x) * (g (σ j) / y) * (h (σ j) / w) = 0 := fun f g h x y w hs => by
    have heq : (∑ j : Fin 3, (f (σ j) / x) * (g (σ j) / y) * (h (σ j) / w)) =
        (∑ j : Fin 3, f (σ j) * g (σ j) * h (σ j)) / (x * y * w) := by
      rw [div_eq_mul_inv, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv]; ring
    rw [heq, Equiv.sum_comp σ fun j => f j * g j * h j, hs, zero_div]
  have h1' : ∑ j : Fin 3, a' j * b' j * star (c' j) = 0 := by
    simpa [a', b', c', star_div₀] using hdiv0 a b _ (a (σ 0)) (b (σ 0)) (star (c (σ 0))) h1
  have h2' : ∑ j : Fin 3, a' j * star (b' j) * c' j = 0 := by
    simpa [a', b', c', star_div₀] using hdiv0 a _ c (a (σ 0)) (star (b (σ 0))) (c (σ 0)) h2
  have h3' : ∑ j : Fin 3, star (a' j) * b' j * c' j = 0 := by
    simpa [a', b', c', star_div₀] using hdiv0 _ b c (star (a (σ 0))) (b (σ 0)) (c (σ 0)) h3
  have hdiag_eq : ∑ j : Fin 3, a' j * b' j * c' j =
      (∑ j : Fin 3, a j * b j * c j) / (a (σ 0) * b (σ 0) * c (σ 0)) := by
    rw [← Equiv.sum_comp σ fun j => a j * b j * c j, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [a', b', c']; rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv]; ring
  have hprod0_ne : a (σ 0) * b (σ 0) * c (σ 0) ≠ 0 := mul_ne_zero (mul_ne_zero ha0_ne hb0_ne) hc0_ne
  have hdiag' : ∑ j : Fin 3, a' j * b' j * c' j ≠ 0 := hdiag_eq ▸ div_ne_zero hdiag hprod0_ne
  obtain ⟨_, _, u, -, -, -, -, -, hu_norm, -, -, hS3', hsum_u⟩ :=
    canonical_vec_polar (div_self ha0_ne) (div_self hb0_ne) (div_self hc0_ne) h1' h2' h3' hdiag'
  let m' : Fin 3 → ℝ := fun j => ‖a' j‖ * ‖b' j‖ * ‖c' j‖
  obtain ⟨_, hheron_eq', hm'_pos⟩ :=
    heron_cubic_norm_eq (m := m') (fun j => by positivity) hu_norm hsum_u
  rw [← hS3'] at hheron_eq' hm'_pos; obtain ⟨hm'0_pos, hm'1_pos, hm'2_pos⟩ := hm'_pos hdiag'
  let M₀ : ℝ := ‖a (σ 0)‖ * ‖b (σ 0)‖ * ‖c (σ 0)‖
  have hM₀_pos : 0 < M₀ := (norm_pos_iff.mpr hprod0_ne).trans_eq (by simp [M₀, mul_assoc])
  let m : Fin 3 → ℝ := fun j => ‖a j‖ * ‖b j‖ * ‖c j‖
  have hm_perm : ∀ j, M₀ * m' j = m (σ j) := fun j => by
    dsimp [m, M₀, m', a', b', c']; rw [norm_div, norm_div, norm_div]
    have ha_ne := norm_ne_zero_iff.mpr ha0_ne; have hb_ne := norm_ne_zero_iff.mpr hb0_ne
    have hc_ne := norm_ne_zero_iff.mpr hc0_ne; field_simp
  have hp_nn : ∀ j, 0 ≤ p j := fun j => mul_nonneg (mul_nonneg
    (cbrtPos_nonneg (sq_nonneg _)) (cbrtPos_nonneg (sq_nonneg _))) (cbrtPos_nonneg (sq_nonneg _))
  have hp_cubed : ∀ j, (p j) ^ 3 = (m j) ^ 2 := fun j => by
    calc (p j) ^ 3 = (cbrtPos (‖a j‖ ^ 2)) ^ 3 * (cbrtPos (‖b j‖ ^ 2)) ^ 3 *
          (cbrtPos (‖c j‖ ^ 2)) ^ 3 := by dsimp [p]; ring
      _ = (m j) ^ 2 := by
          rw [cbrtPos_cubed (sq_nonneg _), cbrtPos_cubed (sq_nonneg _),
            cbrtPos_cubed (sq_nonneg _)]; dsimp [m]; ring
  have hp_pos : ∀ j, 0 < p j := fun j => by
    obtain ⟨i, rfl⟩ := σ.surjective j
    have hm_pos : 0 < m (σ i) := by
      rw [← hm_perm i]; fin_cases i <;> [exact mul_pos hM₀_pos hm'0_pos;
        exact mul_pos hM₀_pos hm'1_pos; exact mul_pos hM₀_pos hm'2_pos]
    have hpos3 : 0 < (p (σ i)) ^ 3 := (hp_cubed _).symm ▸ sq_pos_of_pos hm_pos
    exact (hp_nn _).lt_of_ne' fun h0 => by simp [h0] at hpos3
  have hheron_sym : heronPoly (m (σ 0)) (m (σ 1)) (m (σ 2)) = heronPoly (m 0) (m 1) (m 2) := by
    have hform : ∀ f : Fin 3 → ℝ, heronPoly (f 0) (f 1) (f 2) =
        (∑ j : Fin 3, (f j) ^ 2) ^ 2 - 2 * ∑ j : Fin 3, (f j) ^ 4 := fun f => by
      simp only [heronPoly, Fin.sum_univ_three]; ring
    rw [hform (fun j => m (σ j)), hform m, Equiv.sum_comp σ fun j => (m j) ^ 2,
      Equiv.sum_comp σ fun j => (m j) ^ 4]
  have hheron_m : m 0 * m 1 * m 2 * ‖∑ j : Fin 3, a j * b j * c j‖ =
      heronPoly (m 0) (m 1) (m 2) ∧ 0 ≤ heronPoly (m 0) (m 1) (m 2) := by
    have hnorm_div : ‖∑ j : Fin 3, a j * b j * c j‖ = M₀ * ‖∑ j : Fin 3, a' j * b' j * c' j‖ := by
      rw [hdiag_eq, norm_div, norm_mul, norm_mul]; exact (mul_div_cancel₀ _ hM₀_pos.ne').symm
    have hprod_sym : m (σ 0) * m (σ 1) * m (σ 2) = m 0 * m 1 * m 2 := by
      simpa [Fin.prod_univ_three] using Equiv.prod_comp σ m
    rw [← hheron_sym, ← hprod_sym, ← hm_perm 0, ← hm_perm 1, ← hm_perm 2, hnorm_div]
    have hsc : heronPoly (M₀ * m' 0) (M₀ * m' 1) (M₀ * m' 2) =
        M₀ ^ 4 * heronPoly (m' 0) (m' 1) (m' 2) := by dsimp [heronPoly]; ring
    rw [hsc]; exact ⟨by linear_combination M₀ ^ 4 * hheron_eq', by positivity⟩
  have hheron_le : heronPoly (m 0) (m 1) (m 2) ≤ 3 * (p 0) ^ 2 * (p 1) ^ 2 * (p 2) ^ 2 := by
    have hd6 := deg6Poly_nonneg (hp_nn 0) (hp_nn 1) (hp_nn 2)
    have h0 := hp_cubed 0; have h1c := hp_cubed 1; have h2c := hp_cubed 2
    have hid : 3 * (p 0) ^ 2 * (p 1) ^ 2 * (p 2) ^ 2 - heronPoly (m 0) (m 1) (m 2) =
        p 0 ^ 6 + p 1 ^ 6 + p 2 ^ 6 - 2 * p 0 ^ 3 * p 1 ^ 3 - 2 * p 1 ^ 3 * p 2 ^ 3 -
          2 * p 2 ^ 3 * p 0 ^ 3 + 3 * p 0 ^ 2 * p 1 ^ 2 * p 2 ^ 2 := by
      dsimp [heronPoly]
      linear_combination -(p 0 ^ 3 + m 0 ^ 2) * h0 - (p 1 ^ 3 + m 1 ^ 2) * h1c -
        (p 2 ^ 3 + m 2 ^ 2) * h2c + 2 * p 1 ^ 3 * h0 + 2 * m 0 ^ 2 * h1c +
        2 * p 2 ^ 3 * h1c + 2 * m 1 ^ 2 * h2c + 2 * p 0 ^ 3 * h2c + 2 * m 2 ^ 2 * h0
    linarith
  have hS_bound : 3 * ‖∑ j : Fin 3, a j * b j * c j‖ ^ 2 ≤ 27 * p 0 * p 1 * p 2 := by
    have hsq_eq : (p 0) ^ 3 * (p 1) ^ 3 * (p 2) ^ 3 * ‖∑ j : Fin 3, a j * b j * c j‖ ^ 2 =
        (heronPoly (m 0) (m 1) (m 2)) ^ 2 := by
      rw [hp_cubed 0, hp_cubed 1, hp_cubed 2]
      linear_combination (m 0 * m 1 * m 2 * ‖∑ j : Fin 3, a j * b j * c j‖ +
        heronPoly (m 0) (m 1) (m 2)) * hheron_m.1
    have hsq_le : (heronPoly (m 0) (m 1) (m 2)) ^ 2 ≤ 9 * (p 0) ^ 4 * (p 1) ^ 4 * (p 2) ^ 4 := by
      nlinarith [mul_self_le_mul_self hheron_m.2 hheron_le]
    have hmul_le :
        ((p 0) ^ 3 * (p 1) ^ 3 * (p 2) ^ 3) * (3 * ‖∑ j : Fin 3, a j * b j * c j‖ ^ 2) ≤
          ((p 0) ^ 3 * (p 1) ^ 3 * (p 2) ^ 3) * (27 * p 0 * p 1 * p 2) := by
      have hl : ((p 0) ^ 3 * (p 1) ^ 3 * (p 2) ^ 3) * (3 * ‖∑ j : Fin 3, a j * b j * c j‖ ^ 2) =
          3 * (heronPoly (m 0) (m 1) (m 2)) ^ 2 := by linear_combination 3 * hsq_eq
      have hr : ((p 0) ^ 3 * (p 1) ^ 3 * (p 2) ^ 3) * (27 * p 0 * p 1 * p 2) =
          3 * (9 * (p 0) ^ 4 * (p 1) ^ 4 * (p 2) ^ 4) := by ring
      linarith
    exact le_of_mul_le_mul_left hmul_le (by positivity [hp_pos 0, hp_pos 1, hp_pos 2])
  refine ⟨hp_pos 0, hp_pos 1, hp_pos 2, hS_bound,
    (cube_sum_ge_27_mul (hp_nn 0) (hp_nn 1) (hp_nn 2)).1, ?_⟩
  rw [Fin.sum_univ_three]; linarith [cubic_am_gm_norm_sq (a 0) (b 0) (c 0),
    cubic_am_gm_norm_sq (a 1) (b 1) (c 1), cubic_am_gm_norm_sq (a 2) (b 2) (c 2)]

/-- Sharp per-frequency Frobenius norm lower bound on `RawWeight K 3`: for any Hermitian order-$3$
raw weight $\mathbf{z} \in \mathcal{Z}_3$ satisfying $R_{\mathrm{c}}$ at $k_0 \neq -k_0$,
$\bigl(\sum_{p \in \{a, b, c\}} \sum_{j=0}^2 \|z_{p, k_0, j}\|^2\bigr)^3 \ge
81 \|r_{k_0 k_0 k_0}(\mathbf{z})\|^2$. -/
theorem order3_freqNormSq_cubed_ge {K : Type*} [Neg K]
    {z : RawWeight K 3} (hz_herm : z.IsHermitian) {k₀ : K} (hk₀ : k₀ ≠ -k₀)
    (hz_rc : HasZeroSet (WeightSpace.ofRaw z) (setRc K)) :
    81 * ‖spCross k₀ k₀ k₀ (WeightSpace.ofRaw z)‖ ^ 2 ≤
      (∑ p : ParamIndex, ∑ j : Fin 3, ‖z p k₀ j‖ ^ 2) ^ 3 := by
  by_cases hdiag : spCross k₀ k₀ k₀ (WeightSpace.ofRaw z) = 0
  · rw [hdiag, norm_zero, zero_pow two_ne_zero, mul_zero]
    exact pow_nonneg (Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun j _ => sq_nonneg _) 3
  · obtain ⟨h1, h2, h3⟩ := offDiag_sums_eq_zero hz_herm hk₀ hz_rc
    rw [spCross_ofRaw] at hdiag ⊢
    obtain ⟨hp0, hp1, hp2, hS, h27, hsum_le⟩ := heron_vec_bound h1 h2 h3 hdiag
    have hswap : ∑ p : ParamIndex, ∑ j : Fin 3, ‖z p k₀ j‖ ^ 2 =
        ∑ j : Fin 3, (‖z .a k₀ j‖ ^ 2 + ‖z .b k₀ j‖ ^ 2 + ‖z .c k₀ j‖ ^ 2) := by
      rw [ParamIndex.sum_univ]; simp only [Fin.sum_univ_three]; ring
    rw [hswap]; have hcube := pow_le_pow_left₀ (by linarith) hsum_le 3; nlinarith

private theorem sum_norm_sq_order3CanonicalRaw {K : Type*} [Neg K] [DecidableEq K]
    (k₀ : K) {α β : ParamIndex → ℂ}
    (hα : ∀ p, α p = 1 ∨ α p = -1) (hβ : ∀ p, β p = 1 ∨ β p = -1) :
    ∑ p : ParamIndex, ∑ j : Fin 3, ‖order3CanonicalRaw k₀ α β p k₀ j‖ ^ 2 = 9 := by
  have hαn : ∀ p, ‖α p‖ = 1 := fun p => by rcases hα p with h | h <;> simp [h]
  have hβn : ∀ p, ‖β p‖ = 1 := fun p => by rcases hβ p with h | h <;> simp [h]
  rw [ParamIndex.sum_univ]; simp [Fin.sum_univ_three, hαn, hβn]; norm_num

private theorem p_eq_one_of_squeeze {p₀ p₁ p₂ : ℝ} (h0 : 0 ≤ p₀) (h1 : 0 ≤ p₁) (h2 : 0 ≤ p₂)
    (hprod : 27 ≤ 27 * p₀ * p₁ * p₂) (hcube : 27 * p₀ * p₁ * p₂ ≤ (p₀ + p₁ + p₂) ^ 3)
    (hsum : 3 * (p₀ + p₁ + p₂) ≤ 9) : p₀ = 1 ∧ p₁ = 1 ∧ p₂ = 1 := by
  have hs_le : p₀ + p₁ + p₂ ≤ 3 := by linarith
  have hc_le : (p₀ + p₁ + p₂) ^ 3 ≤ 27 :=
    (pow_le_pow_left₀ (by linarith) hs_le 3).trans_eq (by norm_num)
  obtain ⟨h01, h12⟩ := (cube_sum_ge_27_mul h0 h1 h2).2 (by linarith)
  have hs_eq : p₀ + p₁ + p₂ = 3 := by
    by_contra hne; have hlt : p₀ + p₁ + p₂ < 3 := lt_of_le_of_ne hs_le hne
    linarith [show (p₀ + p₁ + p₂) ^ 3 < 27 by nlinarith [sq_nonneg (p₀ + p₁ + p₂ + 3 / 2)]]
  exact ⟨by linarith, by linarith, by linarith⟩

private theorem canon_perm_eq {K : Type*} [Neg K] [DecidableEq K]
    {z : RawWeight K 3} {k₀ : K} (hk₀ : k₀ ≠ -k₀)
    (hh : ∀ p k j, z p (-k) j = star (z p k j))
    (hc : ∀ p, z p k₀ 0 = 1 ∧ z p (-k₀) 0 = 1)
    (hsupp : ∀ p k j, k ≠ k₀ → k ≠ -k₀ → z p k j = 0)
    {α β : ParamIndex → ℂ} (hα : ∀ p, α p = 1 ∨ α p = -1) (hβ : ∀ p, β p = 1 ∨ β p = -1)
    (hperm : ∃ σ : Equiv.Perm (Fin 3), σ 0 = 0 ∧
      (∀ p, z p k₀ (σ 1) = α p * omega3) ∧ (∀ p, z p k₀ (σ 2) = β p * star omega3)) :
    WeightSpace.ofRaw z = WeightSpace.ofRaw (order3CanonicalRaw k₀ α β) := by
  rcases hperm with ⟨σ, hσ0, hσ1, hσ2⟩
  have hα_s : ∀ p, star (α p) = α p := fun p => by rcases hα p with h | h <;> simp [h]
  have hβ_s : ∀ p, star (β p) = β p := fun p => by rcases hβ p with h | h <;> simp [h]
  refine WeightSpace.ofRaw_eq_of_perm z (order3CanonicalRaw k₀ α β) σ fun p k j => ?_
  by_cases hk1 : k = k₀
  · subst hk1; fin_cases j <;> simp [hσ0, (hc p).1, hσ1 p, hσ2 p]
  · by_cases hk2 : k = -k₀
    · subst hk2; fin_cases j
      · simp [hk₀.symm, hσ0, (hc p).2]
      · simp [hk₀.symm, hh p k₀ (σ 1), hσ1 p, star_mul, hα_s p, mul_comm]
      · simp [hk₀.symm, hh p k₀ (σ 2), hσ2 p, star_mul, hβ_s p, mul_comm]
    · simp [hk1, hk2, hsupp p k _ hk1 hk2]

/-- Complete Lemma 5 minimal-norm characterization on `RawWeight K 3`: for any Hermitian order-$3$
raw weight $\mathbf{z} \in \mathcal{Z}_3$ supported on $\{k_0, -k_0\}$ ($k_0 \neq -k_0$),
canonical at $k_0$, satisfying $R_{\mathrm{c}}$, and achieving $\|r_{k_0 k_0 k_0}(\mathbf{z})\|
\ge 3$, the frequency-$k_0$ Frobenius norm satisfies $\sum_p \sum_j \|z_{p, k_0, j}\|^2 \ge 9$,
with equality if and only if $\mathbf{z}$ equals `order3CanonicalRaw k₀ α β` in $\mathcal{Z}$ for
some signs $\alpha_p, \beta_p \in \{\pm 1\}$ with
$\alpha_a \alpha_b \alpha_c = \beta_a \beta_b \beta_c = 1$. -/
theorem order3_canonical_min_norm_iff {K : Type*} [Neg K] [DecidableEq K]
    {z : RawWeight K 3} {k₀ : K} (hz_herm : z.IsHermitian) (hz_supp : z.IsSupportedOnPair k₀)
    (hk₀ : k₀ ≠ -k₀) (hz_can : z.IsCanonicalAt k₀)
    (hz_rc : HasZeroSet (WeightSpace.ofRaw z) (setRc K))
    (hdiag : 3 ≤ ‖spCross k₀ k₀ k₀ (WeightSpace.ofRaw z)‖) :
    (9 ≤ ∑ p : ParamIndex, ∑ j : Fin 3, ‖z p k₀ j‖ ^ 2) ∧
      (∑ p : ParamIndex, ∑ j : Fin 3, ‖z p k₀ j‖ ^ 2 = 9 ↔
        ∃ α β : ParamIndex → ℂ,
          (∀ p, α p = 1 ∨ α p = -1) ∧ (∀ p, β p = 1 ∨ β p = -1) ∧
          α .a * α .b * α .c = 1 ∧ β .a * β .b * β .c = 1 ∧
          WeightSpace.ofRaw z = WeightSpace.ofRaw (order3CanonicalRaw k₀ α β)) := by
  set N := ∑ p : ParamIndex, ∑ j : Fin 3, ‖z p k₀ j‖ ^ 2
  have hcubed := order3_freqNormSq_cubed_ge hz_herm hk₀ hz_rc
  have hdiag_sq : 9 ≤ ‖spCross k₀ k₀ k₀ (WeightSpace.ofRaw z)‖ ^ 2 := by nlinarith
  have hN_ge : 9 ≤ N := by
    have hN3 : 729 ≤ N ^ 3 := by linarith
    by_contra hlt; push Not at hlt; nlinarith [sq_nonneg (N + 9 / 2)]
  refine ⟨hN_ge, ⟨fun hN_eq => ?_, ?_⟩⟩
  · have hsp_ne : spCross k₀ k₀ k₀ (WeightSpace.ofRaw z) ≠ 0 := fun h0 => by
      rw [h0, norm_zero] at hdiag; linarith
    obtain ⟨σ₁, σ₂, u, hσ₁_pm, hσ₁_prod, hσ₂_pm, hσ₂_prod, hu0, hu_norm, hfac, _, hsum_u⟩ :=
      canonical_node_polar hz_herm hk₀ hz_can hz_rc hsp_ne
    have hh := (RawWeight.isHermitian_iff z).mp hz_herm
    have hc := (RawWeight.isCanonicalAt_iff k₀ z).mp hz_can
    have hsupp := (RawWeight.isSupportedOnPair_iff k₀ z).mp hz_supp
    obtain ⟨h1, h2, h3⟩ := offDiag_sums_eq_zero hz_herm hk₀ hz_rc
    rw [spCross_ofRaw] at hsp_ne hdiag_sq
    obtain ⟨hp0, hp1, hp2, hS, h27, hsum_le⟩ := heron_vec_bound h1 h2 h3 hsp_ne
    dsimp only at hp0 hp1 hp2 hS h27 hsum_le
    have hN_sum : ∑ j : Fin 3, (‖z .a k₀ j‖ ^ 2 + ‖z .b k₀ j‖ ^ 2 + ‖z .c k₀ j‖ ^ 2) = 9 := by
      rw [← hN_eq]; dsimp [N]; rw [ParamIndex.sum_univ]; simp only [Fin.sum_univ_three]; ring
    rw [hN_sum] at hsum_le
    obtain ⟨hp0_1, hp1_1, hp2_1⟩ :=
      p_eq_one_of_squeeze hp0.le hp1.le hp2.le (by linarith) h27 hsum_le
    have hp_1 : ∀ j : Fin 3, cbrtPos (‖z .a k₀ j‖ ^ 2) * cbrtPos (‖z .b k₀ j‖ ^ 2) *
        cbrtPos (‖z .c k₀ j‖ ^ 2) = 1 := fun j => by fin_cases j <;> assumption
    have h3_le : ∀ j : Fin 3, 3 ≤ ‖z .a k₀ j‖ ^ 2 + ‖z .b k₀ j‖ ^ 2 + ‖z .c k₀ j‖ ^ 2 :=
      fun j => by linarith [cubic_am_gm_norm_sq (z .a k₀ j) (z .b k₀ j) (z .c k₀ j), hp_1 j]
    rw [Fin.sum_univ_three] at hN_sum
    have h3_ge : ∀ j : Fin 3, ‖z .a k₀ j‖ ^ 2 + ‖z .b k₀ j‖ ^ 2 + ‖z .c k₀ j‖ ^ 2 ≤ 3 := fun
      | 0 => by linarith [h3_le 1, h3_le 2]
      | 1 => by linarith [h3_le 0, h3_le 2]
      | 2 => by linarith [h3_le 0, h3_le 1]
    have hn : ∀ j : Fin 3, ‖z .a k₀ j‖ = 1 ∧ ‖z .b k₀ j‖ = 1 ∧ ‖z .c k₀ j‖ = 1 := fun j =>
      norm_eq_one_of_sq_sum_eq_three (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
        (le_antisymm (h3_ge j) (h3_le j)) (hp_1 j)
    have hu_sum : 1 + u 1 + u 2 = 0 := by
      rw [Fin.sum_univ_three, hu0] at hsum_u
      simpa [(hn 0).1, (hn 0).2.1, (hn 0).2.2, (hn 1).1, (hn 1).2.1, (hn 1).2.2,
        (hn 2).1, (hn 2).2.1, (hn 2).2.2] using hsum_u
    have hfac1 : ∀ q, z q k₀ 1 = σ₁ q * u 1 := fun q => by
      have hn1 : ‖z q k₀ 1‖ = 1 := by
        cases q <;> [exact (hn 1).1; exact (hn 1).2.1; exact (hn 1).2.2]
      rw [(hfac q).1, hn1, Complex.ofReal_one, mul_one]
    have hfac2 : ∀ q, z q k₀ 2 = σ₂ q * u 2 := fun q => by
      have hn2 : ‖z q k₀ 2‖ = 1 := by
        cases q <;> [exact (hn 2).1; exact (hn 2).2.1; exact (hn 2).2.2]
      rw [(hfac q).2, hn2, Complex.ofReal_one, mul_one]
    rcases unit_sum_eq_zero_omega3_cases (hu_norm 1) (hu_norm 2) hu_sum with
      ⟨hu1, hu2⟩ | ⟨hu1, hu2⟩
    · exact ⟨σ₁, σ₂, hσ₁_pm, hσ₂_pm, hσ₁_prod, hσ₂_prod,
        canon_perm_eq hk₀ hh hc hsupp hσ₁_pm hσ₂_pm ⟨Equiv.refl _, rfl,
          fun q => by simp [hfac1 q, hu1], fun q => by simp [hfac2 q, hu2]⟩⟩
    · exact ⟨σ₂, σ₁, hσ₂_pm, hσ₁_pm, hσ₂_prod, hσ₁_prod,
        canon_perm_eq hk₀ hh hc hsupp hσ₂_pm hσ₁_pm ⟨Equiv.swap 1 2, by decide,
          fun q => by simp [show (Equiv.swap (1 : Fin 3) 2) 1 = 2 by decide, hfac2 q, hu2],
          fun q => by simp [show (Equiv.swap (1 : Fin 3) 2) 2 = 1 by decide, hfac1 q, hu1]⟩⟩
  · rintro ⟨α, β, hα_pm, hβ_pm, -, -, hraw_eq⟩
    rcases PackedWeight.exists_equiv_of_permRel (Quotient.exact hraw_eq) with ⟨e, he⟩
    have hsum_e : ∑ p : ParamIndex, ∑ j : Fin 3, ‖order3CanonicalRaw k₀ α β p k₀ j‖ ^ 2 = N :=
      Finset.sum_congr rfl fun p _ => (Finset.sum_congr rfl fun j _ =>
        congrArg (‖·‖ ^ 2) (he p k₀ j)).trans (Equiv.sum_comp e fun j => ‖z p k₀ j‖ ^ 2)
    rw [← hsum_e, sum_norm_sq_order3CanonicalRaw k₀ hα_pm hβ_pm]

/-- Full-tensor Frobenius norm characterization on finite frequency domains `[Fintype K]`: for any
Hermitian order-$3$ raw weight $\mathbf{z} \in \mathcal{Z}_3$ supported on $\{k_0, -k_0\}$
($k_0 \neq -k_0$), canonical at $k_0$, satisfying $R_{\mathrm{c}}$, and achieving
$\|r_{k_0 k_0 k_0}(\mathbf{z})\| \ge 3$, the total Frobenius norm satisfies
$\sum_p \sum_k \sum_j \|z_{pkj}\|^2 \ge 18$, with equality if and only if $\mathbf{z}$ equals
`order3CanonicalRaw k₀ α β` in $\mathcal{Z}$. -/
theorem order3_canonical_full_norm_iff {K : Type*} [InvolutiveNeg K] [Fintype K] [DecidableEq K]
    {z : RawWeight K 3} {k₀ : K} (hz_herm : z.IsHermitian) (hz_supp : z.IsSupportedOnPair k₀)
    (hk₀ : k₀ ≠ -k₀) (hz_can : z.IsCanonicalAt k₀)
    (hz_rc : HasZeroSet (WeightSpace.ofRaw z) (setRc K))
    (hdiag : 3 ≤ ‖spCross k₀ k₀ k₀ (WeightSpace.ofRaw z)‖) :
    (18 ≤ ∑ p : ParamIndex, ∑ k : K, ∑ j : Fin 3, ‖z p k j‖ ^ 2) ∧
      (∑ p : ParamIndex, ∑ k : K, ∑ j : Fin 3, ‖z p k j‖ ^ 2 = 18 ↔
        ∃ α β : ParamIndex → ℂ,
          (∀ p, α p = 1 ∨ α p = -1) ∧ (∀ p, β p = 1 ∨ β p = -1) ∧
          α .a * α .b * α .c = 1 ∧ β .a * β .b * β .c = 1 ∧
          WeightSpace.ofRaw z = WeightSpace.ofRaw (order3CanonicalRaw k₀ α β)) := by
  have hh := (RawWeight.isHermitian_iff z).mp hz_herm
  have hsupp := (RawWeight.isSupportedOnPair_iff k₀ z).mp hz_supp
  have hfull : ∑ p : ParamIndex, ∑ k : K, ∑ j : Fin 3, ‖z p k j‖ ^ 2 =
      2 * ∑ p : ParamIndex, ∑ j : Fin 3, ‖z p k₀ j‖ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
    have hsub : ∑ k : K, ∑ j : Fin 3, ‖z p k j‖ ^ 2 =
        ∑ k ∈ ({k₀, -k₀} : Finset K), ∑ j : Fin 3, ‖z p k j‖ ^ 2 := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk_not => ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk_not
      exact Finset.sum_eq_zero fun j _ => by simp [hsupp p k j hk_not.1 hk_not.2]
    rw [hsub, Finset.sum_pair hk₀]
    have hneg_eq : ∑ j : Fin 3, ‖z p (-k₀) j‖ ^ 2 = ∑ j : Fin 3, ‖z p k₀ j‖ ^ 2 :=
      Finset.sum_congr rfl fun j _ => by rw [hh p k₀ j, norm_star]
    linarith
  obtain ⟨hge, hiff⟩ := order3_canonical_min_norm_iff hz_herm hz_supp hk₀ hz_can hz_rc hdiag
  rw [hfull]
  exact ⟨by linarith, ⟨fun h => hiff.mp (by linarith), fun h => by rw [hiff.mpr h]; norm_num⟩⟩

/-- Lagrangian cubic-objective characterization of `order3CanonicalRaw`: if a Hermitian order-$3$
raw weight $\mathbf{z} \in \mathcal{Z}_3$ supported on $\{k_0, -k_0\}$ ($k_0 \neq -k_0$),
canonical at $k_0$, and satisfying $R_{\mathrm{c}}$ achieves the regularized maximum
$2\,\mathrm{Re}\,r_{k_0 k_0 k_0}(\mathbf{z}) - \sum_{j=0}^2 (\|z_{a,k_0,j}\|\|z_{b,k_0,j}\|
\|z_{c,k_0,j}\|)^2 = 3$ with $\sum_p \sum_j \|z_{p, k_0, j}\|^2 \le 9$, then $\mathbf{z}$ equals
`order3CanonicalRaw k₀ α β` in $\mathcal{Z}$. -/
theorem order3_canonical_of_l2_reg_max {K : Type*} [Neg K] [DecidableEq K]
    {z : RawWeight K 3} {k₀ : K} (hz_herm : z.IsHermitian) (hz_supp : z.IsSupportedOnPair k₀)
    (hk₀ : k₀ ≠ -k₀) (hz_can : z.IsCanonicalAt k₀)
    (hz_rc : HasZeroSet (WeightSpace.ofRaw z) (setRc K))
    (hobj : 2 * (spCross k₀ k₀ k₀ (WeightSpace.ofRaw z)).re -
      ∑ j : Fin 3, (‖z .a k₀ j‖ * ‖z .b k₀ j‖ * ‖z .c k₀ j‖) ^ 2 = 3)
    (hnorm : ∑ p : ParamIndex, ∑ j : Fin 3, ‖z p k₀ j‖ ^ 2 ≤ 9) :
    ∃ α β : ParamIndex → ℂ,
      (∀ p, α p = 1 ∨ α p = -1) ∧ (∀ p, β p = 1 ∨ β p = -1) ∧
      α .a * α .b * α .c = 1 ∧ β .a * β .b * β .c = 1 ∧
      WeightSpace.ofRaw z = WeightSpace.ofRaw (order3CanonicalRaw k₀ α β) := by
  have hsp_ne : spCross k₀ k₀ k₀ (WeightSpace.ofRaw z) ≠ 0 := fun h0 => by
    rw [h0, Complex.zero_re, mul_zero] at hobj
    linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) =>
      sq_nonneg (‖z .a k₀ j‖ * ‖z .b k₀ j‖ * ‖z .c k₀ j‖)]
  obtain ⟨_, _, u, -, -, -, -, hu0, hu_norm, -, hsp_eq, hsum_u⟩ :=
    canonical_node_polar hz_herm hk₀ hz_can hz_rc hsp_ne
  let m : Fin 3 → ℝ := fun j => ‖z .a k₀ j‖ * ‖z .b k₀ j‖ * ‖z .c k₀ j‖
  have hre_eq : 2 * (spCross k₀ k₀ k₀ (WeightSpace.ofRaw z)).re =
      ∑ j : Fin 3, m j * ((u j) ^ 3 + (star (u j)) ^ 3).re := by
    rw [hsp_eq, Complex.re_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [← star_pow]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.add_re, Complex.star_def, Complex.conj_re]; ring
  have hmax : ∑ j : Fin 3, m j * ((u j) ^ 3 + (star (u j)) ^ 3).re -
      1 * ∑ j : Fin 3, (m j) ^ 2 = 3 / 1 := by rw [← hre_eq, one_mul, div_one]; exact hobj
  obtain ⟨hm0, hm1, hm2, hu_cases⟩ :=
    (order3_complex_l2_reg_max_iff zero_lt_one (fun j => by positivity) hu0 hu_norm hsum_u).2.mp
      hmax
  have hsp3 : spCross k₀ k₀ k₀ (WeightSpace.ofRaw z) = 3 := by
    rw [hsp_eq, Fin.sum_univ_three, hu0]; dsimp only; rw [hm0, hm1, hm2]
    rcases hu_cases with ⟨hu1, hu2⟩ | ⟨hu1, hu2⟩ <;>
      · rw [hu1, hu2, omega3_cubed, star_omega3_cubed]; norm_num
  have hdiag : 3 ≤ ‖spCross k₀ k₀ k₀ (WeightSpace.ofRaw z)‖ := by rw [hsp3]; norm_num
  obtain ⟨hge, hiff⟩ := order3_canonical_min_norm_iff hz_herm hz_supp hk₀ hz_can hz_rc hdiag
  exact hiff.mp (le_antisymm hnorm hge)

/-- Counterexample showing that without `hnorm`, achieving the exact maximum $3$ of
`proofs2.tex:442` at $\epsilon = 1$ does not force `order3CanonicalRaw`: scaling node $j = 1$ of
`order3CanonicalRaw 1 1 1` on $\mathbb{Z}/3$ by $(2, \frac{1}{2}, 1)$ satisfies all hypotheses
and attains objective $3$, yet has squared norm $\frac{45}{4} \neq 9$. -/
theorem order3_canonical_of_l2_reg_max_unbounded_counterexample :
    let scale : ParamIndex → Fin 3 → ℂ := fun p j =>
      if j = 1 then match p with | .a => 2 | .b => 2⁻¹ | .c => 1 else 1
    let z : RawWeight (ZMod 3) 3 := fun p k j =>
      scale p j * order3CanonicalRaw (1 : ZMod 3) (fun _ => 1) (fun _ => 1) p k j
    z.IsHermitian ∧ z.IsSupportedOnPair (1 : ZMod 3) ∧ (1 : ZMod 3) ≠ -1 ∧
      z.IsCanonicalAt (1 : ZMod 3) ∧ HasZeroSet (WeightSpace.ofRaw z) (setRc (ZMod 3)) ∧
      2 * (spCross (1 : ZMod 3) 1 1 (WeightSpace.ofRaw z)).re -
        ∑ j : Fin 3, (‖z .a 1 j‖ * ‖z .b 1 j‖ * ‖z .c 1 j‖) ^ 2 = 3 ∧
      ¬∃ α β : ParamIndex → ℂ, (∀ p, α p = 1 ∨ α p = -1) ∧ (∀ p, β p = 1 ∨ β p = -1) ∧
        α .a * α .b * α .c = 1 ∧ β .a * β .b * β .c = 1 ∧
        WeightSpace.ofRaw z = WeightSpace.ofRaw (order3CanonicalRaw 1 α β) := by
  intro scale z
  let z₀ := order3CanonicalRaw (1 : ZMod 3) (fun _ => 1) (fun _ => 1)
  have hk0 : (1 : ZMod 3) ≠ -1 := by decide
  have h1 : ∀ p j, star (scale p j) = scale p j := fun p j => by
    by_cases hj : j = 1 <;> [cases p <;> simp [scale, hj]; simp [scale, hj]]
  have hprod : ∀ j : Fin 3, scale .a j * scale .b j * scale .c j = 1 := fun j => by
    fin_cases j <;> simp [scale]
  have hsp : ∀ k₁ k₂ k : ZMod 3, spCross k₁ k₂ k (WeightSpace.ofRaw z) =
      spCross k₁ k₂ k (WeightSpace.ofRaw z₀) := fun k₁ k₂ k => by
    simp only [spCross_ofRaw]; refine Finset.sum_congr rfl fun j _ => ?_
    change (scale .a j * z₀ .a k₁ j) * (scale .b j * z₀ .b k₂ j) * (scale .c j * z₀ .c k j) =
      z₀ .a k₁ j * z₀ .b k₂ j * z₀ .c k j
    linear_combination (z₀ .a k₁ j * z₀ .b k₂ j * z₀ .c k j) * hprod j
  have hh_base : z₀.IsHermitian := isHermitian_order3CanonicalRaw hk0 (α := fun _ => 1)
    (β := fun _ => 1) (fun _ => Or.inl rfl) (fun _ => Or.inl rfl)
  have hz_h : z.IsHermitian := fun p k j => by
    rw [show z p (-k) j = scale p j * z₀ p (-k) j from rfl,
      show z p k j = scale p j * z₀ p k j from rfl, hh_base p k j, star_mul, h1 p j, mul_comm]
  have hz_s : z.IsSupportedOnPair (1 : ZMod 3) := (RawWeight.isSupportedOnPair_iff _ _).mpr
    fun p k j ha hb => by simp [z, ha, hb]
  have hz_c : z.IsCanonicalAt (1 : ZMod 3) :=
    (RawWeight.isCanonicalAt_iff _ _).mpr fun p => ⟨by simp [z, scale], by simp [z, scale]⟩
  have hz_r : HasZeroSet (WeightSpace.ofRaw z) (setRc (ZMod 3)) := fun r hr => by
    rcases hr with ⟨k₁, k₂, k₃, hne, rfl⟩; rw [hsp]
    exact hasZeroSet_setRc_order3CanonicalRaw hk0 (by norm_num) (by norm_num) _ ⟨_, _, _, hne, rfl⟩
  have hsp1 : spCross (1 : ZMod 3) 1 1 (WeightSpace.ofRaw z) = 3 :=
    (hsp 1 1 1).trans (spCross_diag_order3CanonicalRaw hk0 (by norm_num) (by norm_num)).1
  refine ⟨hz_h, hz_s, hk0, hz_c, hz_r, ?_, fun h => ?_⟩
  · rw [hsp1]; have hm : ∀ j : Fin 3, ‖z .a 1 j‖ * ‖z .b 1 j‖ * ‖z .c 1 j‖ = 1 := fun j => by
      fin_cases j <;> simp [z, scale, norm_omega3]
    simp [hm]; norm_num
  · have h9 := ((order3_canonical_min_norm_iff hz_h hz_s hk0 hz_c hz_r
      (by rw [hsp1]; norm_num)).2).mpr h
    have hz_norm : ∑ p : ParamIndex, ∑ j : Fin 3, ‖z p 1 j‖ ^ 2 = (45 / 4 : ℝ) := by
      rw [ParamIndex.sum_univ]; simp only [Fin.sum_univ_three, z, scale, order3CanonicalRaw_apply,
        ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]; norm_num
    linarith
/-- For $\epsilon \neq 1$, `proofs2.tex:444, 458`'s optimum $m_0 = 1/\epsilon$ contradicts the
canonical condition $z_{p, k_0, 0} = 1 \implies m_0 = 1$. -/
theorem order3_l2_reg_max_eps_ne_one_incompatible {K : Type*} [Neg K] {z : RawWeight K 3}
    {k₀ : K} (hz_can : z.IsCanonicalAt k₀) {ε : ℝ} (hε : ε ≠ 1) :
    ‖z .a k₀ 0‖ * ‖z .b k₀ 0‖ * ‖z .c k₀ 0‖ = 1 ∧
      ‖z .a k₀ 0‖ * ‖z .b k₀ 0‖ * ‖z .c k₀ 0‖ ≠ ε⁻¹ := by
  have hm0 : ‖z .a k₀ 0‖ * ‖z .b k₀ 0‖ * ‖z .c k₀ 0‖ = 1 := by
    simp [(RawWeight.isCanonicalAt_iff k₀ z).mp hz_can]
  exact ⟨hm0, fun h => hε (by simpa [hm0] using (congrArg Inv.inv h).symm)⟩
end Papers.arxiv_2410_01779
