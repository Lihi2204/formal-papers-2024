module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dong-Dong Hou, Yan-Quan Feng, Dimitri
   Leemans, Hai-Peng Qu, "String C-groups of order $4p^m$", arXiv:2407.10388,
   https://arxiv.org/abs/2407.10388, DOI: https://doi.org/10.1080/00927872.2025.2459858.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.NoncommProd
public import Papers.arxiv_2407_10388.MaximalClassConstruction

/-!
# Additive Commutator Sequence and Lemma 1 for Maximal-Class $p$-Groups

Establishes the additive commutator sequence `mcAbelianSeq` inside `MaximalClassAbelian p m` and
proves Lemma 1 (`lemma1`, `rightConj_mcSeq_mcBeta_one_sub`,
`map_mcSeq_of_eq_mcGenS_zero_mcBeta_inv`) from Section 5 of Hou, Feng, Leemans, and Qu,
*String C-groups of order $4p^m$* (`arXiv:2407.10388`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `mcAbelianSeq`, `mcAbelianSeq_zero`, `mcAbelianSeq_one`, `mcAbelianSeq_succ_succ`,
  `inl_ofAdd_mcAbelianSeq`, `mcAbelianSeq_add_one`, `mcAbelianSeq_prime`,
  `mcAbelianSeq_prime_add_one`, `iterate_mcShiftHom_mcAbelianSeq`.
* `rightConj_mcSeq_mcBeta_pow`, `rightConj_mcSeq_mcBeta_one_sub`,
  `map_mcSeq_of_eq_mcGenS_zero_mcBeta_inv`, `lemma1`.

## Source correspondence

* `main.tex` (`arXiv:2407.10388`):
  * `\label{lemma1}` (lines 509–546): `rightConj_mcSeq_mcBeta_pow`,
    `rightConj_mcSeq_mcBeta_one_sub`, `map_mcSeq_of_eq_mcGenS_zero_mcBeta_inv`, `lemma1`.

## Formalization Notes

* None.
-/

public section

namespace Papers.arxiv_2407_10388

private lemma prime_two_le {p : ℕ} [Fact p.Prime] : 2 ≤ p := (Fact.out : p.Prime).two_le

private lemma prime_sub_one_pos {p : ℕ} [Fact p.Prime] : 0 < p - 1 := by
  have := prime_two_le (p := p); omega

/-- Additive commutator sequence $s_k$ inside `MaximalClassAbelian p m`, with $s_0 = 0$,
$s_1 = e_0$, and $s_{k+2} = T(s_{k+1}) - s_{k+1}$ for $T = \mathtt{mcShiftHom}\ p\ m$. -/
def mcAbelianSeq (p m : ℕ) [Fact p.Prime] : ℕ → MaximalClassAbelian p m
  | 0 => 0
  | 1 => Pi.single ⟨0, prime_sub_one_pos⟩ 1
  | k + 2 => mcShiftHom p m (mcAbelianSeq p m (k + 1)) - mcAbelianSeq p m (k + 1)

/-- Zeroth value `mcAbelianSeq p m 0 = 0`. -/
@[simp] theorem mcAbelianSeq_zero (p m : ℕ) [Fact p.Prime] :
    mcAbelianSeq p m 0 = 0 := by rfl

/-- First value `mcAbelianSeq p m 1 = Pi.single 0 1`. -/
@[simp] theorem mcAbelianSeq_one (p m : ℕ) [Fact p.Prime] :
    mcAbelianSeq p m 1 = Pi.single ⟨0, Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt⟩ 1 := by rfl

/-- Recurrence relation `mcAbelianSeq p m (k + 2) = T (s_{k+1}) - s_{k+1}`. -/
@[simp] theorem mcAbelianSeq_succ_succ (p m : ℕ) [Fact p.Prime] (k : ℕ) :
    mcAbelianSeq p m (k + 2) =
      mcShiftHom p m (mcAbelianSeq p m (k + 1)) - mcAbelianSeq p m (k + 1) := by rfl

/-- Embedding of `mcAbelianSeq p m k` into `MaximalClassPGroup p m` equals `mcSeq p m k`. -/
theorem inl_ofAdd_mcAbelianSeq (p m : ℕ) [Fact p.Prime] (k : ℕ) :
    (SemidirectProduct.inl (Multiplicative.ofAdd (mcAbelianSeq p m k)) :
      MaximalClassPGroup p m) = mcSeq p m k := by
  match k with
  | 0 => simp [mcAbelianSeq]
  | 1 => simp [mcAbelianSeq, mcSeq_one, mcGenS_def]
  | k + 2 =>
    rw [mcAbelianSeq, ← invCommutator_inl_mcBeta, inl_ofAdd_mcAbelianSeq p m (k + 1),
      ← mcSeq_succ_of_pos p m (Nat.succ_pos k)]

/-- For $i < p - 1$, `mcAbelianSeq p m (i + 1)` equals the basis vector `Pi.single i 1`. -/
theorem mcAbelianSeq_add_one (p m : ℕ) [Fact p.Prime] (i : Fin (p - 1)) :
    mcAbelianSeq p m (i.1 + 1) = Pi.single i 1 := by
  apply Multiplicative.ofAdd.injective; apply SemidirectProduct.inl_injective (φ := mcAction p m)
  rw [inl_ofAdd_mcAbelianSeq, mcSeq_add_one_eq_mcGenS, mcGenS_def]

private lemma noncommProd_inl_ofAdd {M G ι : Type*} [AddCommGroup M] [Group G]
    {φ : G →* MulAut (Multiplicative M)} (s : Finset ι) (f : ι → M)
    (hcomm : (s : Set ι).Pairwise fun i j ↦
      Commute (SemidirectProduct.inl (Multiplicative.ofAdd (f i)) : Multiplicative M ⋊[φ] G)
        (SemidirectProduct.inl (Multiplicative.ofAdd (f j)))) :
    s.noncommProd (fun i ↦ (SemidirectProduct.inl (Multiplicative.ofAdd (f i)) :
      Multiplicative M ⋊[φ] G)) hcomm =
      SemidirectProduct.inl (Multiplicative.ofAdd (∑ i ∈ s, f i)) := by
  classical induction s using Finset.induction with | empty => simp | @insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem s a _ hcomm ha, Finset.sum_insert ha, ofAdd_add,
      map_mul, ih (hcomm.mono (Finset.subset_insert a s))]

/-- Expansion of `mcAbelianSeq p m p` in the basis `Pi.single i 1`. -/
theorem mcAbelianSeq_prime (p m : ℕ) [Fact p.Prime] :
    mcAbelianSeq p m p =
      ∑ i : Fin (p - 1), (-(Nat.choose p (i.1 + 1) : ℤ)) • Pi.single i 1 := by
  apply Multiplicative.ofAdd.injective; apply SemidirectProduct.inl_injective (φ := mcAction p m)
  rw [inl_ofAdd_mcAbelianSeq, mcSeq_prime, ofAdd_sum]; symm
  rw [← Fin.prod_ofFn, map_list_prod, List.map_ofFn]
  refine congrArg List.prod (congrArg List.ofFn (funext fun i ↦ ?_))
  rw [Function.comp_apply, ofAdd_zsmul, map_zpow, mcGenS_def]

/-- Expansion of `mcAbelianSeq p m (p + 1)` in terms of `mcAbelianSeq p m (i + 2)`. -/
theorem mcAbelianSeq_prime_add_one (p m : ℕ) [Fact p.Prime] :
    mcAbelianSeq p m (p + 1) =
      ∑ i : Fin (p - 1), (-(Nat.choose p (i.1 + 1) : ℤ)) • mcAbelianSeq p m (i.1 + 2) := by
  apply Multiplicative.ofAdd.injective; apply SemidirectProduct.inl_injective (φ := mcAction p m)
  rw [inl_ofAdd_mcAbelianSeq, mcSeq_prime_add_one, ofAdd_sum]; symm
  rw [← Fin.prod_ofFn, map_list_prod, List.map_ofFn]
  refine congrArg List.prod (congrArg List.ofFn (funext fun i ↦ ?_))
  rw [Function.comp_apply, ofAdd_zsmul, map_zpow, inl_ofAdd_mcAbelianSeq]

private abbrev mcShiftEnd (p m : ℕ) [Fact p.Prime] :
    AddMonoid.End (MaximalClassAbelian p m) := mcShiftHom p m

private lemma end_pow_apply {M : Type*} [AddCommMonoid M] (f : AddMonoid.End M) (n : ℕ)
    (a : M) : (f ^ n) a = f^[n] a := by
  induction n with | zero => rfl | succ n ih =>
    rw [pow_succ']; exact (congrArg f ih).trans (Function.iterate_succ_apply' f n a).symm

private lemma end_sum_apply {M ι : Type*} [AddCommGroup M] (s : Finset ι)
    (f : ι → AddMonoid.End M) (a : M) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical induction s using Finset.induction with | empty => simp | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (AddMonoidHom.add_apply _ _ a).trans (congrArg _ ih)

private lemma mcAbelianSeq_add_eq_pow_sub_one {p m : ℕ} [Fact p.Prime] {k : ℕ} (hk : 1 ≤ k)
    (j : ℕ) :
    mcAbelianSeq p m (k + j) = ((mcShiftEnd p m - 1) ^ j) (mcAbelianSeq p m k) := by
  induction j with | zero => simp | succ j ih =>
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k + j ≠ 0)
    rw [show k + (j + 1) = r + 2 by omega]
    change mcShiftHom p m (mcAbelianSeq p m (r + 1)) - mcAbelianSeq p m (r + 1) = _
    rw [← Nat.succ_eq_add_one, ← hr, ih, pow_succ']; rfl

/-- Iterated shift expansion $T^n(s_k) = \sum_{i=k}^{k+n} \binom{n}{i-k} s_i$ for $k \ge 1$. -/
theorem iterate_mcShiftHom_mcAbelianSeq (p m : ℕ) [Fact p.Prime] {k : ℕ} (hk : 1 ≤ k)
    (n : ℕ) : (mcShiftHom p m)^[n] (mcAbelianSeq p m k) =
      ∑ i ∈ Finset.Icc k (k + n), (Nat.choose n (i - k) : ℤ) • mcAbelianSeq p m i := by
  let D : AddMonoid.End (MaximalClassAbelian p m) := mcShiftEnd p m - 1
  have hpow : (mcShiftHom p m)^[n] (mcAbelianSeq p m k) =
      ((D + 1) ^ n) (mcAbelianSeq p m k) := by
    rw [show D + 1 = mcShiftEnd p m from sub_add_cancel _ _, end_pow_apply]; rfl
  rw [hpow, (Commute.one_right D).add_pow n, end_sum_apply]
  have hrange : (∑ j ∈ Finset.range (n + 1),
      ((D ^ j * 1 ^ (n - j) * (Nat.choose n j : AddMonoid.End (MaximalClassAbelian p m)))
        (mcAbelianSeq p m k))) =
      ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℤ) • mcAbelianSeq p m (k + j) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [one_pow, mul_one, mcAbelianSeq_add_eq_pow_sub_one hk j]
      change (D ^ j) (Nat.choose n j • mcAbelianSeq p m k) = _; rw [map_nsmul, natCast_zsmul]
  rw [hrange]; symm
  exact Finset.sum_bij (fun i _ ↦ i - k)
    (fun i hi ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hi; omega))
    (fun _ hi₁ _ hi₂ h ↦ by rw [Finset.mem_Icc] at hi₁ hi₂; omega)
    (fun j hj ↦ ⟨k + j, Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hj; omega), by omega⟩)
    (fun i hi ↦ by rw [Finset.mem_Icc] at hi; rw [Nat.add_sub_cancel' hi.1])

private lemma rightConj_inl_ofAdd_mcBeta_pow (p m : ℕ) [Fact p.Prime]
    (a : MaximalClassAbelian p m) (n : ℕ) :
    rightConj (SemidirectProduct.inl (Multiplicative.ofAdd a) : MaximalClassPGroup p m)
        (mcBeta p m ^ n) =
      SemidirectProduct.inl (Multiplicative.ofAdd ((mcShiftHom p m)^[n] a)) := by
  induction n with | zero => simp | succ n ih =>
    rw [pow_succ, ← rightConj_rightConj, ih, rightConj_inl_mcBeta, Function.iterate_succ_apply']

/-- Power conjugation formula (Lemma 1(1) generalized to arbitrary $n \in \mathbb{N}$):
$s_k^{\beta^n} = \prod_{i=k}^{k+n} s_i^{\binom{n}{i-k}}$ for any $k \ge 1$. -/
theorem rightConj_mcSeq_mcBeta_pow (p m : ℕ) [Fact p.Prime] {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    rightConj (mcSeq p m k) (mcBeta p m ^ n) =
      (Finset.Icc k (k + n)).noncommProd
        (fun i ↦ mcSeq p m i ^ (Nat.choose n (i - k) : ℤ))
        (fun i _ j _ _ ↦ (commute_mcSeq p m i j).zpow_zpow _ _) := by
  rw [← inl_ofAdd_mcAbelianSeq, rightConj_inl_ofAdd_mcBeta_pow,
    iterate_mcShiftHom_mcAbelianSeq p m hk n,
    ← noncommProd_inl_ofAdd _ _ (fun i _ j _ _ ↦ by
      simp only [ofAdd_zsmul, map_zpow, inl_ofAdd_mcAbelianSeq]
      exact (commute_mcSeq p m i j).zpow_zpow _ _)]
  exact Finset.noncommProd_congr rfl (fun i _ ↦ by
    rw [ofAdd_zsmul, map_zpow, inl_ofAdd_mcAbelianSeq]) _

/-- **Lemma 1(1)**: for $1 \le k \le p$,
$s_k^{\beta^{1-k}} = \prod_{i=k}^{p+1} s_i^{\binom{p+1-k}{i-k}}$. -/
theorem rightConj_mcSeq_mcBeta_one_sub (p m : ℕ) [Fact p.Prime] {k : ℕ} (hk1 : 1 ≤ k)
    (hkp : k ≤ p) :
    rightConj (mcSeq p m k) (mcBeta p m ^ (1 - (k : ℤ))) =
      (Finset.Icc k (p + 1)).noncommProd
        (fun i ↦ mcSeq p m i ^ (Nat.choose (p + 1 - k) (i - k) : ℤ))
        (fun i _ j _ _ ↦ (commute_mcSeq p m i j).zpow_zpow _ _) := by
  have hpowp : mcBeta p m ^ (p : ℤ) = 1 := by
    rw [zpow_natCast]; conv_lhs => arg 2; rw [← orderOf_mcBeta p m]
    exact pow_orderOf_eq_one _
  have hzpow : mcBeta p m ^ (1 - (k : ℤ)) = mcBeta p m ^ (p + 1 - k) := by
    calc mcBeta p m ^ (1 - (k : ℤ))
      _ = mcBeta p m ^ (1 - (k : ℤ)) * mcBeta p m ^ (p : ℤ) := by rw [hpowp, mul_one]
      _ = mcBeta p m ^ ((p + 1 - k : ℕ) : ℤ) := by rw [← zpow_add]; congr 1; omega
      _ = mcBeta p m ^ (p + 1 - k) := zpow_natCast _ _
  rw [hzpow, rightConj_mcSeq_mcBeta_pow p m hk1 (p + 1 - k)]
  exact Finset.noncommProd_congr (by congr 1; omega) (fun _ _ ↦ rfl) _

private def rightConjHom {G : Type*} [Group G] (y : G) : G →* G where
  toFun x := rightConj x y; map_one' := one_rightConj y; map_mul' a b := mul_rightConj a b y

private lemma rightConj_invCommutator {G : Type*} [Group G] (x y z : G) :
    invCommutator (rightConj x z) (rightConj y z) = rightConj (invCommutator x y) z :=
  (map_invCommutator (rightConjHom z) x y).symm

private lemma commute_mcBeta_zpow (p m : ℕ) [Fact p.Prime] (n : ℤ) :
    rightConj (mcBeta p m)⁻¹ (mcBeta p m ^ n) = (mcBeta p m)⁻¹ :=
  rightConj_eq_self_iff_commute.mpr ((Commute.refl (mcBeta p m)).zpow_right n).inv_left

private lemma rightConj_mcSeq_inv_mcBeta (p m : ℕ) [Fact p.Prime] {k : ℕ} (hk : 1 ≤ k) :
    invCommutator (mcSeq p m k)⁻¹ (mcBeta p m)⁻¹ =
      rightConj (mcSeq p m (k + 1)) (mcBeta p m)⁻¹ := by
  have h1 : invCommutator (mcSeq p m k)⁻¹ (mcBeta p m)⁻¹ =
      rightConj (mcSeq p m (k + 1)) (mcSeq p m k * mcBeta p m)⁻¹ := by
    calc invCommutator (mcSeq p m k)⁻¹ (mcBeta p m)⁻¹
      _ = rightConj (rightConj (invCommutator (mcSeq p m k)⁻¹ (mcBeta p m)⁻¹)
            (mcSeq p m k * mcBeta p m)) (mcSeq p m k * mcBeta p m)⁻¹ := by
          rw [rightConj_rightConj, mul_inv_cancel, rightConj_one]
      _ = rightConj (mcSeq p m (k + 1)) (mcSeq p m k * mcBeta p m)⁻¹ := by
          rw [rightConj_invCommutator_inv_inv (mcSeq p m k) (mcBeta p m),
            ← mcSeq_succ_of_pos p m hk]
  rw [h1, mul_inv_rev, ← rightConj_rightConj, rightConj_eq_self_iff_commute]
  have hmem : rightConj (mcSeq p m (k + 1)) (mcBeta p m)⁻¹ ∈ mcMaximalAbelian p m := by
    rw [rightConj_def, inv_inv]
    exact (mcMaximalAbelian_normal p m).conj_mem _ (mcSeq_mem_mcMaximalAbelian p m (k + 1))
      (mcBeta p m)
  exact congrArg Subtype.val ((isMulCommutative_mcMaximalAbelian p m).is_comm.comm
    ⟨rightConj (mcSeq p m (k + 1)) (mcBeta p m)⁻¹, hmem⟩
    ⟨(mcSeq p m k)⁻¹, (mcMaximalAbelian p m).inv_mem (mcSeq_mem_mcMaximalAbelian p m k)⟩)

private lemma rightConj_mcSeq_mcBeta_inv (p m : ℕ) [Fact p.Prime] {k : ℕ} (hk : 1 ≤ k) :
    invCommutator (mcSeq p m k) (mcBeta p m)⁻¹ =
      (rightConj (mcSeq p m (k + 1)) (mcBeta p m)⁻¹)⁻¹ := by
  calc invCommutator (mcSeq p m k) (mcBeta p m)⁻¹
    _ = rightConj (rightConj (invCommutator (mcSeq p m k) (mcBeta p m)⁻¹) (mcBeta p m))
          (mcBeta p m)⁻¹ := by rw [rightConj_rightConj, mul_inv_cancel, rightConj_one]
    _ = rightConj (mcSeq p m (k + 1))⁻¹ (mcBeta p m)⁻¹ := by
        rw [rightConj_invCommutator_inv_right, ← mcSeq_succ_of_pos p m hk]
    _ = (rightConj (mcSeq p m (k + 1)) (mcBeta p m)⁻¹)⁻¹ := inv_rightConj _ _

/-- **Lemma 1(2)**: for any automorphism $\sigma \in \mathrm{Aut}(P)$
satisfying $\sigma(s_1) = s_1$ and $\sigma(\beta) = \beta^{-1}$, and any $k \ge 1$,
$\sigma(s_k) = s_k^{\beta^{1-k}}$ when $k$ is odd and $(s_k^{\beta^{1-k}})^{-1}$ when $k$ is
even. -/
theorem map_mcSeq_of_eq_mcGenS_zero_mcBeta_inv {p m : ℕ} [Fact p.Prime]
    (σ : MulAut (MaximalClassPGroup p m))
    (hσs : σ (mcGenS p m ⟨0, Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt⟩) =
      mcGenS p m ⟨0, Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt⟩)
    (hσβ : σ (mcBeta p m) = (mcBeta p m)⁻¹) {k : ℕ} (hk : 1 ≤ k) :
    σ (mcSeq p m k) =
      if Odd k then rightConj (mcSeq p m k) (mcBeta p m ^ (1 - (k : ℤ)))
      else (rightConj (mcSeq p m k) (mcBeta p m ^ (1 - (k : ℤ))))⁻¹ := by
  induction k, hk using Nat.le_induction with
  | base => simp [mcSeq_one, hσs]
  | succ k hk ih =>
    have hpow_step : (mcBeta p m)⁻¹ * mcBeta p m ^ (1 - (k : ℤ)) =
        mcBeta p m ^ (1 - ((k + 1 : ℕ) : ℤ)) := by
      rw [← zpow_neg_one (mcBeta p m), ← zpow_add]; congr 1; push_cast; ring
    rw [mcSeq_succ_of_pos p m hk]
    change σ.toMonoidHom (invCommutator (mcSeq p m k) (mcBeta p m)) = _
    rw [map_invCommutator]
    change invCommutator (σ (mcSeq p m k)) (σ (mcBeta p m)) = _
    rw [ih, hσβ]
    by_cases hodd : Odd k
    · have hodd' : ¬ Odd (k + 1) := fun h ↦ (Nat.not_odd_iff_even.mpr hodd.add_one) h
      simp only [hodd, ↓reduceIte, hodd']
      conv_lhs => arg 2; rw [← commute_mcBeta_zpow p m (1 - (k : ℤ))]
      rw [rightConj_invCommutator, rightConj_mcSeq_mcBeta_inv p m hk, inv_rightConj,
        rightConj_rightConj, hpow_step, ← mcSeq_succ_of_pos p m hk]
    · have hodd' : Odd (k + 1) := (Nat.not_odd_iff_even.mp hodd).add_one
      simp only [hodd, ↓reduceIte, hodd']
      rw [← inv_rightConj]
      conv_lhs => arg 2; rw [← commute_mcBeta_zpow p m (1 - (k : ℤ))]
      rw [rightConj_invCommutator, rightConj_mcSeq_inv_mcBeta p m hk,
        rightConj_rightConj, hpow_step, ← mcSeq_succ_of_pos p m hk]

/-- **Lemma 1**: combined statement for $1 \le k \le p$. -/
theorem lemma1 {p m : ℕ} [Fact p.Prime] (σ : MulAut (MaximalClassPGroup p m))
    (hσs : σ (mcGenS p m ⟨0, Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt⟩) =
      mcGenS p m ⟨0, Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt⟩)
    (hσβ : σ (mcBeta p m) = (mcBeta p m)⁻¹) {k : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ p) :
    rightConj (mcSeq p m k) (mcBeta p m ^ (1 - (k : ℤ))) =
        (Finset.Icc k (p + 1)).noncommProd
          (fun i ↦ mcSeq p m i ^ (Nat.choose (p + 1 - k) (i - k) : ℤ))
          (fun i _ j _ _ ↦ (commute_mcSeq p m i j).zpow_zpow _ _) ∧
      σ (mcSeq p m k) =
        (if Odd k then rightConj (mcSeq p m k) (mcBeta p m ^ (1 - (k : ℤ)))
        else (rightConj (mcSeq p m k) (mcBeta p m ^ (1 - (k : ℤ))))⁻¹) :=
  ⟨rightConj_mcSeq_mcBeta_one_sub p m hk1 hkp,
    map_mcSeq_of_eq_mcGenS_zero_mcBeta_inv σ hσs hσβ hk1⟩

end Papers.arxiv_2407_10388
