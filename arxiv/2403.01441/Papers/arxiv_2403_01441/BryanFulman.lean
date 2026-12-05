module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelmalek Abdesselam, Bernhard Heim,
   Markus Neuhauser, "On a mod $3$ property of $\ell $-tuples of pairwise commuting
   permutations", arXiv:2403.01441, https://arxiv.org/abs/2403.01441v1, DOI:
   https://doi.org/10.1007/s11139-024-00967-7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.DonaldsonThomas.Plethystic
public import PaperLib.Combinatorics.Enumerative.WeightedPartition
public import Papers.arxiv_2403_01441.Defs
public import TauCeti.RepresentationTheory.Symmetric.Partitions

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.PowerSeries.Log
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Bryan–Fulman Generating Series, Weighted-Partition Integrality, and Small-Index Log-Concavity

Generating-function identities, integrality of $N_\ell(n)$, rank-$2$ partition and conjugacy-class
specializations, composition/convolution recurrences, closed forms for $N_\ell(1..4)$, and the
small-index log-concavity classification for Abdesselam–Heim–Neuhauser, *On a mod $3$ property of
$\ell$-tuples of pairwise commuting permutations* (`arXiv:2403.01441v1`, *The Ramanujan Journal*
2024). Proved under standard Lean axioms.

## Source correspondence

- `main.tex` (`arXiv:2403.01441v1`):
  - Section 1 (`main.tex:165, 176–200`): integrality $N_\ell(n) \in \mathbb{N}$ ($\ell \ge 1$),
    Theorem 1.1 (`\label{th:BF}`, Bryan–Fulman Theorem 2.1), $N_2(n) = p(n) = |\mathrm{Cl}(S_n)|$.
  - Section 2 (`main.tex:489–508`): exponential identity, Eq. (2.1), Eq. (2.2), and Lemma 2.1.
  - Section 3.3 (`main.tex:831–839`): closed forms for $N_\ell(1..3)$ and ratio
    $N_\ell(1) N_\ell(3) / N_\ell(2)^2$.

## Formalization Notes

In Section 3.3 (`main.tex:836–839`), after evaluating $N_\ell(1) = 1$, $N_\ell(2) = 2^{\ell - 1}$,
and $N_\ell(3) = \frac{1}{2} \cdot 3^{\ell - 1} + 2^{\ell - 1} - \frac{1}{2}$, the text writes
$N_\ell(1) N_\ell(3) / N_\ell(2)^2 > 1$ for $\ell \ge 2$ (at $\ell = 2$ the ratio is $3 / 4 < 1$,
matching Lemma 2.1's $\Delta_\ell(2) > 0$); see `commutingPermNorm_ratio_two_lt_one` and
`commutingPermNorm_ratio_two_at_two`.
-/

public section

open scoped Finset PowerSeries.WithPiTopology

namespace Papers.arxiv_2403_01441

/-! ### Exponential Generating Series and Weighted-Partition Integrality -/

private lemma fg_freeAbelian (ℓ : ℕ) : Group.FG (Fin ℓ → Multiplicative ℤ) :=
  Group.fg_iff.mpr ⟨↑(Finset.univ.image (freeAbelianGen ℓ)), eq_top_iff.mpr fun v _ ↦ by
    have hv : v = ∏ i : Fin ℓ, (freeAbelianGen ℓ i) ^ (Multiplicative.toAdd (v i) : ℤ) := by
      ext j; rw [Finset.prod_apply, Finset.prod_eq_single j]
      · simp [freeAbelianGen_def]
      · intro i _ hij; change (freeAbelianGen ℓ i j) ^ (Multiplicative.toAdd (v i) : ℤ) = 1
        rw [freeAbelianGen_def, Pi.mulSingle_eq_of_ne hij.symm, one_zpow]
      · exact fun hj ↦ absurd (Finset.mem_univ j) hj
    rw [hv]; exact Subgroup.prod_mem _ fun i _ ↦ Subgroup.zpow_mem _ (Subgroup.subset_closure
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i)))) _,
    Finset.finite_toSet _⟩

/-- Generating series $\sum_{n=0}^\infty N_\ell(n) X^n \in \mathbb{Q}\llbracket X \rrbracket$. -/
def commutingPermExpSeries (ℓ : ℕ) : PowerSeries ℚ := PowerSeries.mk (commutingPermNorm ℓ)

/-- Definitional unfolding of `commutingPermExpSeries`. -/
theorem commutingPermExpSeries_def (ℓ : ℕ) :
    commutingPermExpSeries ℓ = PowerSeries.mk (commutingPermNorm ℓ) := by
  rw [commutingPermExpSeries]

/-- Coefficient extraction for `commutingPermExpSeries ℓ`. -/
@[simp, grind =] theorem coeff_commutingPermExpSeries (ℓ n : ℕ) :
    PowerSeries.coeff n (commutingPermExpSeries ℓ) = commutingPermNorm ℓ n := by
  rw [commutingPermExpSeries_def, PowerSeries.coeff_mk]

/-- Constant coefficient `1` of `commutingPermExpSeries ℓ`. -/
@[simp, grind =] theorem constantCoeff_commutingPermExpSeries (ℓ : ℕ) :
    PowerSeries.constantCoeff (commutingPermExpSeries ℓ) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_commutingPermExpSeries,
    commutingPermNorm_zero_right]

/-- Identification of `commutingPermExpSeries ℓ` with `Group.permHomExpSeries`. -/
theorem commutingPermExpSeries_eq_permHomExpSeries (ℓ : ℕ) :
    commutingPermExpSeries ℓ = Group.permHomExpSeries (Fin ℓ → Multiplicative ℤ) := by
  ext n; rw [coeff_commutingPermExpSeries, Group.coeff_permHomExpSeries,
    commutingPermNorm_eq_permHomCount_div]

/-- Formal logarithm $\log(\sum_n N_\ell(n) X^n) = \sum_{n \ge 1} \frac{g_\ell(n)}{n} X^n$. -/
theorem logOf_commutingPermExpSeries (ℓ : ℕ) :
    PowerSeries.logOf (commutingPermExpSeries ℓ) = PowerSeries.mk fun n ↦
      (n : ℚ)⁻¹ • (Group.subgroupGrowth (Fin ℓ → Multiplicative ℤ) n : ℚ) := by
  have _ : Group.FG (Fin ℓ → Multiplicative ℤ) := fg_freeAbelian ℓ
  rw [commutingPermExpSeries_eq_permHomExpSeries,
    PowerSeries.logOf_eq_mk_iff (Group.constantCoeff_permHomExpSeries _),
    ← Group.subgroupGrowthShiftSeries_def, Group.derivative_permHomExpSeries _]

/-- Exponential identity $\sum_n N_\ell(n) X^n = \exp(\sum_{n \ge 1} g_\ell(n) X^n / n)$. -/
theorem commutingPermExpSeries_eq_subst_exp (ℓ : ℕ) :
    commutingPermExpSeries ℓ = (PowerSeries.exp ℚ).subst (PowerSeries.mk fun n ↦
      (n : ℚ)⁻¹ • (Group.subgroupGrowth (Fin ℓ → Multiplicative ℤ) n : ℚ)) := by
  rw [← PowerSeries.subst_exp_logOf (constantCoeff_commutingPermExpSeries ℓ),
    logOf_commutingPermExpSeries]

/-- Divisor-sum recurrence $g_{d + 1}(m) = \sum_{k \mid m} k \, g_d(k)$ as `weightedDivisorSum`. -/
theorem subgroupGrowth_freeAbelian_succ_eq_weightedDivisorSum (d m : ℕ) :
    Group.subgroupGrowth (Fin (d + 1) → Multiplicative ℤ) m =
      Combinatorics.weightedDivisorSum (Group.subgroupGrowth (Fin d → Multiplicative ℤ)) m := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [Group.subgroupGrowth_zero, Combinatorics.weightedDivisorSum_zero]
  · rw [Group.subgroupGrowth_freeAbelian_succ d hm, Combinatorics.weightedDivisorSum_def]

/-- For $\ell \ge 1$, `commutingPermExpSeries ℓ` equals `weightedPartitionSeries ℚ (g_{\ell-1})`. -/
theorem commutingPermExpSeries_eq_weightedPartitionSeries {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    commutingPermExpSeries ℓ = PowerSeries.weightedPartitionSeries ℚ
      (Group.subgroupGrowth (Fin (ℓ - 1) → Multiplicative ℤ)) := by
  rw [← PowerSeries.logOf_inj (constantCoeff_commutingPermExpSeries ℓ)
      (PowerSeries.constantCoeff_weightedPartitionSeries ℚ _),
    logOf_commutingPermExpSeries, PowerSeries.logOf_weightedPartitionSeries]
  ext m; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  simp [subgroupGrowth_freeAbelian_succ_eq_weightedDivisorSum]

/-- Rational weighted-partition identity $N_\ell(n) = p_{g_{\ell - 1}}(n)$ for $\ell \ge 1$. -/
theorem commutingPermNorm_eq_weightedPartitionCount {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (n : ℕ) :
    commutingPermNorm ℓ n = (Combinatorics.weightedPartitionCount
      (Group.subgroupGrowth (Fin (ℓ - 1) → Multiplicative ℤ)) n : ℚ) := by
  have h := congrArg (PowerSeries.coeff n) (commutingPermExpSeries_eq_weightedPartitionSeries hℓ)
  rwa [coeff_commutingPermExpSeries, PowerSeries.coeff_weightedPartitionSeries] at h

private lemma card_commutingPermTuples_eq_weightedPartitionCount_mul_factorial {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (n : ℕ) : #(commutingPermTuples ℓ n) = Combinatorics.weightedPartitionCount
      (Group.subgroupGrowth (Fin (ℓ - 1) → Multiplicative ℤ)) n * n.factorial := by
  have h := commutingPermNorm_eq_weightedPartitionCount hℓ n
  rw [commutingPermNorm_def, div_eq_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))] at h
  exact_mod_cast h

/-- Integrality of $N_\ell(n)$: for $\ell \ge 1$, $n!$ divides $|C_{\ell, n}|$. -/
theorem factorial_dvd_card_commutingPermTuples {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (n : ℕ) :
    n.factorial ∣ #(commutingPermTuples ℓ n) := by
  rw [card_commutingPermTuples_eq_weightedPartitionCount_mul_factorial hℓ n]; exact dvd_mul_left _ _

/-- Exact natural-number identity $N_\ell(n) = p_{g_{\ell - 1}}(n)$ for $\ell \ge 1$. -/
theorem commutingPermNormNat_eq_weightedPartitionCount {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (n : ℕ) :
    commutingPermNormNat ℓ n = Combinatorics.weightedPartitionCount
      (Group.subgroupGrowth (Fin (ℓ - 1) → Multiplicative ℤ)) n := by
  rw [commutingPermNormNat_def,
    card_commutingPermTuples_eq_weightedPartitionCount_mul_factorial hℓ n,
    Nat.mul_div_cancel _ (Nat.factorial_pos n)]

/-- Rational cast of `commutingPermNormNat ℓ n` equals `commutingPermNorm ℓ n` ($\ell \ge 1$). -/
@[simp, grind =] theorem ratCast_commutingPermNormNat {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (n : ℕ) :
    (commutingPermNormNat ℓ n : ℚ) = commutingPermNorm ℓ n := by
  rw [commutingPermNormNat_eq_weightedPartitionCount hℓ n,
    commutingPermNorm_eq_weightedPartitionCount hℓ n]

/-- Rational cast of `commutingPermDiscrNat ℓ n` equals `commutingPermDiscr ℓ n` ($\ell \ge 1$). -/
@[simp, grind =] theorem intCast_commutingPermDiscrNat {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (n : ℕ) :
    (commutingPermDiscrNat ℓ n : ℚ) = commutingPermDiscr ℓ n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [commutingPermDiscrNat_def, commutingPermDiscr_def]
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    rw [commutingPermDiscrNat_def, natLogConcaveDiscr_of_one_le _ hn,
      commutingPermDiscr_of_one_le _ hn]; push_cast; simp [hℓ]

/-! ### Bryan–Fulman Polynomial Generating Series -/

/-- Discrete topology on $\mathbb{Q}[x]$ for coefficientwise convergence in
$(\mathbb{Q}[x])\llbracket t \rrbracket$. -/
local instance instTopologicalSpacePolynomialRat : TopologicalSpace (Polynomial ℚ) := ⊥

/-- Discrete-topology witness for `Polynomial ℚ`. -/
local instance instDiscreteTopologyPolynomialRat : DiscreteTopology (Polynomial ℚ) := ⟨rfl⟩

/-- Bryan–Fulman series $\exp(x \sum_{n \ge 1} g_\ell(n) \frac{t^n}{n})$. -/
noncomputable def bryanFulmanSeries (ℓ : ℕ) : PowerSeries (Polynomial ℚ) :=
  (PowerSeries.exp (Polynomial ℚ)).subst (PowerSeries.mk fun n ↦ (n : ℚ)⁻¹ •
    Polynomial.C (Group.subgroupGrowth (Fin ℓ → Multiplicative ℤ) n : ℚ) * Polynomial.X)

/-- Definitional unfolding of `bryanFulmanSeries`. -/
theorem bryanFulmanSeries_def (ℓ : ℕ) :
    bryanFulmanSeries ℓ = (PowerSeries.exp (Polynomial ℚ)).subst (PowerSeries.mk fun n ↦
      (n : ℚ)⁻¹ • Polynomial.C (Group.subgroupGrowth (Fin ℓ → Multiplicative ℤ) n : ℚ) *
        Polynomial.X) := by rw [bryanFulmanSeries]

/-- The $n$-th Bryan–Fulman polynomial $P_n^{g_\ell}(x) \in \mathbb{Q}[x]$. -/
noncomputable def bryanFulmanPoly (ℓ n : ℕ) : Polynomial ℚ :=
  PowerSeries.coeff n (bryanFulmanSeries ℓ)

/-- Definitional unfolding of `bryanFulmanPoly`. -/
theorem bryanFulmanPoly_def (ℓ n : ℕ) :
    bryanFulmanPoly ℓ n = PowerSeries.coeff n (bryanFulmanSeries ℓ) := by rw [bryanFulmanPoly]

/-- Coefficient extraction for `bryanFulmanSeries ℓ`. -/
@[simp, grind =] theorem coeff_bryanFulmanSeries (ℓ n : ℕ) :
    PowerSeries.coeff n (bryanFulmanSeries ℓ) = bryanFulmanPoly ℓ n := by rw [bryanFulmanPoly_def]

/-- Generating-series identity $\sum_n P_n^{g_\ell}(x) t^n = \mathrm{bryanFulmanSeries}(\ell)$. -/
theorem mk_bryanFulmanPoly (ℓ : ℕ) : PowerSeries.mk (bryanFulmanPoly ℓ) = bryanFulmanSeries ℓ := by
  ext n; rw [PowerSeries.coeff_mk, coeff_bryanFulmanSeries]

/-- Formal binomial factor $(1 - X^m)^{-a} := \exp(-a \log(1 - X^m)) \in A\llbracket X
\rrbracket$. -/
noncomputable def oneSubXPowNegSeries {A : Type*} [CommRing A] [Algebra ℚ A]
    (m : ℕ) (a : A) : PowerSeries A :=
  (PowerSeries.exp A).subst (-PowerSeries.C a * PowerSeries.logOf (1 - PowerSeries.X ^ m))

/-- Definitional unfolding of `oneSubXPowNegSeries`. -/
theorem oneSubXPowNegSeries_def {A : Type*} [CommRing A] [Algebra ℚ A] (m : ℕ) (a : A) :
    oneSubXPowNegSeries m a = (PowerSeries.exp A).subst
      (-PowerSeries.C a * PowerSeries.logOf (1 - PowerSeries.X ^ m)) := by rw [oneSubXPowNegSeries]

private lemma divisorTransform_C_mul {A : Type*} [CommRing A] [Algebra ℚ A]
    (a : A) (f : PowerSeries A) : PowerSeries.divisorTransform (PowerSeries.C a * f) =
      PowerSeries.C a * PowerSeries.divisorTransform f := by
  ext n; simp only [PowerSeries.coeff_divisorTransform, PowerSeries.coeff_C_mul]; split_ifs
  · rw [mul_zero]
  · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ ↦ by
      rw [mul_left_comm]

private lemma logOf_one_sub_X_pow {A : Type*} [CommRing A] [Algebra ℚ A] {m : ℕ} (hm : m ≠ 0) :
    PowerSeries.logOf (1 - (PowerSeries.X : PowerSeries A) ^ m) =
      -PowerSeries.divisorTransform (PowerSeries.X ^ m) := by
  have h := PowerSeries.plethysticExp_neg_X_pow (A := A) hm
  rw [PowerSeries.plethysticExp_def, map_neg] at h
  rw [← h, PowerSeries.logOf_subst_exp (by simp [PowerSeries.constantCoeff_divisorTransform])]

/-- Identification $(1 - X^m)^{-a} = \mathrm{PExp}(a X^m)$ for $m \neq 0$. -/
theorem oneSubXPowNegSeries_eq_plethysticExp {A : Type*} [CommRing A] [Algebra ℚ A]
    {m : ℕ} (hm : m ≠ 0) (a : A) :
    oneSubXPowNegSeries m a = PowerSeries.plethysticExp (PowerSeries.C a * PowerSeries.X ^ m) := by
  rw [oneSubXPowNegSeries_def, logOf_one_sub_X_pow hm, mul_neg, neg_mul, neg_neg,
    ← divisorTransform_C_mul, PowerSeries.plethysticExp_def]

/-- Congruence $(1 - X^m)^{-a} \equiv 1 \pmod{X^m}$ for $m \neq 0$. -/
theorem X_pow_dvd_oneSubXPowNegSeries_sub_one {A : Type*} [CommRing A] [Algebra ℚ A]
    {m : ℕ} (hm : m ≠ 0) (a : A) : PowerSeries.X ^ m ∣ oneSubXPowNegSeries m a - 1 := by
  rw [oneSubXPowNegSeries_eq_plethysticExp hm, PowerSeries.plethysticExp_def]
  have hdvd : (PowerSeries.X : PowerSeries A) ^ m ∣
      PowerSeries.divisorTransform (PowerSeries.C a * PowerSeries.X ^ m) - 0 := by
    rw [sub_zero, PowerSeries.X_pow_dvd_iff]; intro n hn; rw [PowerSeries.coeff_divisorTransform]
    split_ifs
    · rfl
    · exact Finset.sum_eq_zero fun d _ ↦ by
        rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_right_iff.mpr
          (fun h ↦ absurd h (lt_of_le_of_lt (Nat.div_le_self n d) hn).ne), mul_zero, mul_zero]
  simpa [PowerSeries.subst_exp_zero] using PowerSeries.X_pow_dvd_subst_sub_subst
    (PowerSeries.constantCoeff_divisorTransform _) hdvd (PowerSeries.exp A)

/-- At $k \in \mathbb{N}$, `oneSubXPowNegSeries m (k : A)` agrees with $((1 - X^m)^{-1})^k$. -/
theorem oneSubXPowNegSeries_natCast {A : Type*} [CommRing A] [Algebra ℚ A]
    {m : ℕ} (hm : m ≠ 0) (k : ℕ) :
    oneSubXPowNegSeries m (k : A) =
      (((PowerSeries.oneSubXPowUnit A m hm)⁻¹ ^ k : (PowerSeries A)ˣ) : PowerSeries A) := by
  rw [oneSubXPowNegSeries_eq_plethysticExp hm,
    show (PowerSeries.C (k : A) * PowerSeries.X ^ m : PowerSeries A) =
      (k : ℤ) • PowerSeries.X ^ m by rw [natCast_zsmul, map_natCast, nsmul_eq_mul],
    PowerSeries.plethysticExp_zsmul_X_pow hm, zpow_natCast]

/-- Exact inverse relation $(1 - X^m)^k \cdot (1 - X^m)^{-k} = 1$ for $m \neq 0$. -/
theorem one_sub_X_pow_mul_oneSubXPowNegSeries_natCast {A : Type*} [CommRing A] [Algebra ℚ A]
    {m : ℕ} (hm : m ≠ 0) (k : ℕ) :
    (1 - (PowerSeries.X : PowerSeries A) ^ m) ^ k * oneSubXPowNegSeries m (k : A) = 1 := by
  rw [oneSubXPowNegSeries_natCast hm k, ← PowerSeries.val_oneSubXPowUnit m hm,
    ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← mul_pow, mul_inv_cancel, one_pow, Units.val_one]

private lemma map_algHom_subst_exp {A B : Type*} [CommRing A] [Algebra ℚ A]
    [CommRing B] [Algebra ℚ B] (φ : A →ₐ[ℚ] B) {g : PowerSeries A}
    (hg : PowerSeries.constantCoeff g = 0) :
    PowerSeries.map φ.toRingHom ((PowerSeries.exp A).subst g) =
      (PowerSeries.exp B).subst (PowerSeries.map φ.toRingHom g) := by
  have hφg : PowerSeries.constantCoeff (PowerSeries.map φ.toRingHom g) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, hg, map_zero]
  ext n; rw [PowerSeries.coeff_map, PowerSeries.coeff_subst_eq_sum_range (PowerSeries.exp A) hg n,
    PowerSeries.coeff_subst_eq_sum_range (PowerSeries.exp B) hφg n, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PowerSeries.coeff_exp, PowerSeries.coeff_exp, smul_eq_mul, smul_eq_mul,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, φ.commutes]
  congr 1; rw [← RingHom.coe_coe, ← AlgHom.toRingHom_eq_coe, ← PowerSeries.coeff_map, ← map_pow]

private lemma hasProd_of_eq {M ι : Type*} [CommMonoid M] [TopologicalSpace M]
    {f : ι → M} {a b : M} (h : HasProd f a) (hab : a = b) : HasProd f b := by subst hab; exact h

private lemma hasProd_oneSubXPowNegSeries_plethysticExp {A : Type*} [CommRing A] [Algebra ℚ A]
    [TopologicalSpace A] (w : ℕ → A) :
    HasProd (fun m : ℕ ↦ oneSubXPowNegSeries (m + 1) (w (m + 1)))
      (PowerSeries.plethysticExp (PowerSeries.mk fun k ↦ if k = 0 then 0 else w k)) := by
  classical
  let f : PowerSeries A := PowerSeries.mk fun k ↦ if k = 0 then 0 else w k
  have hpe_sum : ∀ s : Finset ℕ, ∀ h : ℕ → PowerSeries A,
      PowerSeries.plethysticExp (∑ i ∈ s, h i) = ∏ i ∈ s, PowerSeries.plethysticExp (h i) := by
    intro s h; induction s using Finset.induction_on with
    | empty => simp [PowerSeries.plethysticExp_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, PowerSeries.plethysticExp_add, ih, Finset.prod_insert ha]
  have hcoeff : ∀ n : ℕ, PowerSeries.coeff n (PowerSeries.plethysticExp f) =
      PowerSeries.coeff n (∏ m ∈ Finset.range n, oneSubXPowNegSeries (m + 1) (w (m + 1))) := by
    intro n; let fn := ∑ m ∈ Finset.range n, PowerSeries.C (w (m + 1)) * PowerSeries.X ^ (m + 1)
    have hdvd_diff : PowerSeries.X ^ (n + 1) ∣ f - fn := by
      rw [PowerSeries.X_pow_dvd_iff]; intro k hk; rw [map_sub, PowerSeries.coeff_mk]
      rcases eq_or_ne k 0 with rfl | hk0
      · simp [fn]
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        simp only [Nat.succ_ne_zero, ite_false, fn, map_sum, PowerSeries.coeff_C_mul,
          PowerSeries.coeff_X_pow]
        rw [Finset.sum_eq_single m (fun j _ hjm ↦ by
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd (Nat.succ.inj h).symm hjm), mul_zero])
          (fun hm ↦ absurd (Finset.mem_range.mpr (Nat.succ_lt_succ_iff.mp hk)) hm)]; simp
    have hdvd_div : PowerSeries.X ^ (n + 1) ∣
        PowerSeries.divisorTransform f - PowerSeries.divisorTransform fn := by
      rw [← map_sub, PowerSeries.X_pow_dvd_iff]; intro k hk; rw [PowerSeries.coeff_divisorTransform]
      split_ifs
      · rfl
      · exact Finset.sum_eq_zero fun d _ ↦ by
          rw [PowerSeries.X_pow_dvd_iff.mp hdvd_diff (k / d)
            (lt_of_le_of_lt (Nat.div_le_self k d) hk), mul_zero]
    have hdvd_exp := PowerSeries.X_pow_dvd_subst_sub_subst
      (PowerSeries.constantCoeff_divisorTransform f) hdvd_div (PowerSeries.exp A)
    have hce : PowerSeries.coeff n (PowerSeries.plethysticExp f) =
        PowerSeries.coeff n (PowerSeries.plethysticExp fn) := sub_eq_zero.mp (by
      rw [← PowerSeries.plethysticExp_def, ← PowerSeries.plethysticExp_def] at hdvd_exp
      simpa only [map_sub] using PowerSeries.X_pow_dvd_iff.mp hdvd_exp n (Nat.lt_succ_self n))
    rw [hce, hpe_sum]; congr 1
    exact Finset.prod_congr rfl fun m _ ↦
      (oneSubXPowNegSeries_eq_plethysticExp m.succ_ne_zero (w (m + 1))).symm
  have hprod := PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one
    (g := fun m : ℕ ↦ oneSubXPowNegSeries (m + 1) (w (m + 1))) Finset.range fun n m hm ↦
      (pow_dvd_pow (PowerSeries.X : PowerSeries A)
        (by rw [Finset.mem_range] at hm; omega)).trans
        (X_pow_dvd_oneSubXPowNegSeries_sub_one m.succ_ne_zero (w (m + 1)))
  exact hasProd_of_eq hprod (by ext n; rw [PowerSeries.coeff_mk, hcoeff n])

/-- Convergent Euler product (`HasProd`) of `bryanFulmanSeries ℓ` for $\ell \ge 1$. -/
theorem hasProd_bryanFulmanSeries {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    HasProd (fun m : ℕ ↦ oneSubXPowNegSeries (m + 1) (Polynomial.X *
      Polynomial.C (Group.subgroupGrowth (Fin (ℓ - 1) → Multiplicative ℤ) (m + 1) : ℚ)))
      (bryanFulmanSeries ℓ) := by
  have hpe : bryanFulmanSeries ℓ = PowerSeries.plethysticExp (PowerSeries.mk fun k ↦
      if k = 0 then 0 else Polynomial.X *
        Polynomial.C (Group.subgroupGrowth (Fin (ℓ - 1) → Multiplicative ℤ) k : ℚ)) := by
    have hmul : (PowerSeries.mk fun k ↦ if k = 0 then (0 : Polynomial ℚ) else Polynomial.X *
        Polynomial.C (Group.subgroupGrowth (Fin (ℓ - 1) → Multiplicative ℤ) k : ℚ)) =
        PowerSeries.C Polynomial.X * PowerSeries.mk fun k ↦ if k = 0 then (0 : Polynomial ℚ)
          else (Group.subgroupGrowth (Fin (ℓ - 1) → Multiplicative ℤ) k : Polynomial ℚ) := by
      ext k; simp only [PowerSeries.coeff_mk, PowerSeries.coeff_C_mul]; split_ifs <;> simp
    rw [PowerSeries.plethysticExp_def, hmul, divisorTransform_C_mul,
      PowerSeries.divisorTransform_mk_natCast, bryanFulmanSeries_def]; congr 1; ext m
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk, Nat.add_sub_cancel,
      ← subgroupGrowth_freeAbelian_succ_eq_weightedDivisorSum]; simp [Algebra.smul_def, mul_comm]
  exact hasProd_of_eq (hasProd_oneSubXPowNegSeries_plethysticExp fun k ↦ Polynomial.X *
      Polynomial.C (Group.subgroupGrowth (Fin (ℓ - 1) → Multiplicative ℤ) k : ℚ)) hpe.symm

/-- Topological infinite product (`∏'`) of `bryanFulmanSeries ℓ` for $\ell \ge 1$. -/
theorem tprod_bryanFulmanSeries {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (∏' m : ℕ, oneSubXPowNegSeries (m + 1) (Polynomial.X *
      Polynomial.C (Group.subgroupGrowth (Fin (ℓ - 1) → Multiplicative ℤ) (m + 1) : ℚ))) =
      bryanFulmanSeries ℓ := (hasProd_bryanFulmanSeries hℓ).tprod_eq

/-- Explicit ordered-composition expansion of $P_n^{g_\ell}(x)$ in $\{x^k\}_{0 \le k \le n}$. -/
theorem bryanFulmanPoly_eq_sum_range (ℓ n : ℕ) :
    bryanFulmanPoly ℓ n = ∑ k ∈ Finset.range (n + 1), Polynomial.C ((1 / (k.factorial : ℚ)) *
      ∑ K ∈ Combinatorics.posCompositionsOfLength k n, (K.map fun m ↦
        (Group.subgroupGrowth (Fin ℓ → Multiplicative ℤ) m : ℚ) / (m : ℚ)).prod) *
      Polynomial.X ^ k := by
  have hprod_CX : ∀ (a : ℕ → ℚ) (K : List ℕ), (K.map fun m ↦ Polynomial.C (a m) * Polynomial.X).prod
      = Polynomial.C (K.map a).prod * Polynomial.X ^ K.length := fun a K ↦ by
    induction K with
    | nil => simp
    | cons m L ih => simp only [List.map_cons, List.prod_cons, ih, List.length_cons, pow_succ',
        Polynomial.C_mul]; ring
  let g : PowerSeries (Polynomial ℚ) := PowerSeries.mk fun m ↦
    (m : ℚ)⁻¹ • Polynomial.C (Group.subgroupGrowth (Fin ℓ → Multiplicative ℤ) m : ℚ) * Polynomial.X
  rw [bryanFulmanPoly_def, bryanFulmanSeries_def,
    Combinatorics.coeff_subst_eq_sum_posCompositionsOfLength (PowerSeries.exp (Polynomial ℚ))
      (by simp) n]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hinner : (∑ K ∈ Combinatorics.posCompositionsOfLength k n,
      (K.map fun m ↦ PowerSeries.coeff m g).prod) =
      Polynomial.C (∑ K ∈ Combinatorics.posCompositionsOfLength k n, (K.map fun m ↦
        (Group.subgroupGrowth (Fin ℓ → Multiplicative ℤ) m : ℚ) / (m : ℚ)).prod) *
        Polynomial.X ^ k := by
    rw [map_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun K hK ↦ ?_
    have hmap : (K.map fun m ↦ PowerSeries.coeff m g) = K.map fun m ↦ Polynomial.C
        ((Group.subgroupGrowth (Fin ℓ → Multiplicative ℤ) m : ℚ) / (m : ℚ)) * Polynomial.X :=
      List.map_congr_left fun m _ ↦ by simp [g, Algebra.smul_def, div_eq_inv_mul, Polynomial.C_mul]
    rw [hmap, hprod_CX, (Combinatorics.mem_posCompositionsOfLength_iff.mp hK).1]
  rw [PowerSeries.coeff_exp, hinner, Polynomial.algebraMap_eq, ← mul_assoc, ← Polynomial.C_mul]

/-- Coefficient formula for $P_n^{g_\ell}(x)$ at degree $k$. -/
theorem coeff_bryanFulmanPoly (ℓ n k : ℕ) :
    (bryanFulmanPoly ℓ n).coeff k = if k ≤ n then (1 / (k.factorial : ℚ)) *
      ∑ K ∈ Combinatorics.posCompositionsOfLength k n, (K.map fun m ↦
        (Group.subgroupGrowth (Fin ℓ → Multiplicative ℤ) m : ℚ) / (m : ℚ)).prod else 0 := by
  change Polynomial.lcoeff ℚ k (bryanFulmanPoly ℓ n) = _
  rw [bryanFulmanPoly_eq_sum_range, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hkn : k ≤ n
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hkn h), Finset.sum_eq_single k (fun j _ hjk ↦ by
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hjk), mul_zero])
      (fun hk ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn)) hk)]; simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkn)]
    exact Finset.sum_eq_zero fun j hj ↦ by
      rw [ite_eq_right_iff.mpr (fun h ↦ by rw [Finset.mem_range] at hj; omega), mul_zero]

/-- Leading coefficient evaluation $[x^n] P_n^{g_\ell}(x) = 1 / n!$. -/
theorem coeff_bryanFulmanPoly_self (ℓ n : ℕ) :
    (bryanFulmanPoly ℓ n).coeff n = 1 / (n.factorial : ℚ) := by
  have h1 : ∀ {K : List ℕ},
      (∀ m ∈ K, 1 ≤ m) → K.sum ≤ K.length → K = List.replicate K.length 1 := by
    intro K; induction K with
    | nil => exact fun _ _ ↦ rfl
    | cons a L ih =>
      intro hpos hsum
      have hLpos : ∀ m ∈ L, 1 ≤ m := fun m hm ↦ hpos m (List.mem_cons_of_mem _ hm)
      have ha : 1 ≤ a := hpos a List.mem_cons_self
      have hLlen : L.length ≤ L.sum := Combinatorics.length_le_sum_of_forall_pos hLpos
      rw [List.sum_cons, List.length_cons] at hsum
      rw [List.length_cons, List.replicate_succ, show a = 1 by omega, ← ih hLpos (by omega)]
  have hself : Combinatorics.posCompositionsOfLength n n = {List.replicate n 1} := by
    ext K; rw [Combinatorics.mem_posCompositionsOfLength_iff, Finset.mem_singleton]
    exact ⟨fun ⟨hlen, hpos, hsum⟩ ↦ hlen ▸ h1 hpos (by omega),
      fun h ↦ h ▸ ⟨List.length_replicate, fun m hm ↦ by rw [(List.mem_replicate.mp hm).2], by simp⟩⟩
  rw [coeff_bryanFulmanPoly, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), hself,
    Finset.sum_singleton, List.map_replicate, Group.subgroupGrowth_one, Nat.cast_one, div_one,
    List.prod_replicate, one_pow, mul_one]

/-- Exact polynomial `degree` of $P_n^{g_\ell}(x)$ is $n$. -/
@[simp, grind =] theorem degree_bryanFulmanPoly (ℓ n : ℕ) : (bryanFulmanPoly ℓ n).degree = n := by
  refine Polynomial.degree_eq_of_le_of_coeff_ne_zero
    (Polynomial.degree_le_iff_coeff_zero _ _ |>.mpr fun k hnk ↦ ?_) ?_
  · rw [coeff_bryanFulmanPoly, ite_eq_right_iff.mpr (fun h ↦ by have := Nat.cast_lt.mp hnk; omega)]
  · rw [coeff_bryanFulmanPoly_self]
    exact one_div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))

/-- Exact `natDegree` of $P_n^{g_\ell}(x)$ is $n$. -/
@[simp, grind =] theorem natDegree_bryanFulmanPoly (ℓ n : ℕ) :
    (bryanFulmanPoly ℓ n).natDegree = n :=
  Polynomial.natDegree_eq_of_degree_eq_some (degree_bryanFulmanPoly ℓ n)

/-- Specialization of `bryanFulmanSeries ℓ` at $x = 1$ yields `commutingPermExpSeries ℓ`. -/
theorem map_evalRingHom_one_bryanFulmanSeries (ℓ : ℕ) :
    PowerSeries.map (Polynomial.evalRingHom 1) (bryanFulmanSeries ℓ) =
      commutingPermExpSeries ℓ := by
  have heval : Polynomial.evalRingHom (1 : ℚ) = (Polynomial.aeval (1 : ℚ)).toRingHom := by
    ext <;> simp
  rw [bryanFulmanSeries_def, heval, map_algHom_subst_exp (Polynomial.aeval (1 : ℚ)) (by simp),
    commutingPermExpSeries_eq_subst_exp]
  congr 1; ext n; simp [PowerSeries.coeff_map, Algebra.smul_def]

/-- Specialization $P_n^{g_\ell}(1) = N_\ell(n)$ for all $\ell, n \in \mathbb{N}$. -/
@[simp, grind =] theorem eval_one_bryanFulmanPoly (ℓ n : ℕ) :
    (bryanFulmanPoly ℓ n).eval 1 = commutingPermNorm ℓ n := by
  have h := congrArg (PowerSeries.coeff n) (map_evalRingHom_one_bryanFulmanSeries ℓ)
  simpa [PowerSeries.coeff_map] using h

/-- Specialization at $x = 1$ of the $m$-th Euler factor to $((1 - X^{m+1})^{-1})^{g_d(m+1)}$. -/
theorem map_evalRingHom_one_eulerFactor (d m : ℕ) :
    PowerSeries.map (Polynomial.evalRingHom 1) (oneSubXPowNegSeries (m + 1) (Polynomial.X *
      Polynomial.C (Group.subgroupGrowth (Fin d → Multiplicative ℤ) (m + 1) : ℚ))) =
      (((PowerSeries.oneSubXPowUnit ℚ (m + 1) m.succ_ne_zero)⁻¹ ^
        Group.subgroupGrowth (Fin d → Multiplicative ℤ) (m + 1) : (PowerSeries ℚ)ˣ) :
        PowerSeries ℚ) := by
  have heval : Polynomial.evalRingHom (1 : ℚ) = (Polynomial.aeval (1 : ℚ)).toRingHom := by
    ext <;> simp
  have hg0 : PowerSeries.constantCoeff (-PowerSeries.C (Polynomial.X *
      Polynomial.C (Group.subgroupGrowth (Fin d → Multiplicative ℤ) (m + 1) : ℚ)) *
      PowerSeries.logOf (1 - (PowerSeries.X : PowerSeries (Polynomial ℚ)) ^ (m + 1))) = 0 := by
    rw [logOf_one_sub_X_pow m.succ_ne_zero, map_mul, map_neg, map_neg,
      PowerSeries.constantCoeff_divisorTransform, neg_zero, mul_zero]
  rw [oneSubXPowNegSeries_def, heval, map_algHom_subst_exp (Polynomial.aeval (1 : ℚ)) hg0,
    ← oneSubXPowNegSeries_natCast m.succ_ne_zero, oneSubXPowNegSeries_def]; congr 1
  have hlog : PowerSeries.map ((Polynomial.aeval (1 : ℚ)).toRingHom)
      (PowerSeries.logOf (1 - (PowerSeries.X : PowerSeries (Polynomial ℚ)) ^ (m + 1))) =
      PowerSeries.logOf (1 - (PowerSeries.X : PowerSeries ℚ) ^ (m + 1)) := by
    rw [logOf_one_sub_X_pow m.succ_ne_zero, logOf_one_sub_X_pow m.succ_ne_zero, map_neg]
    congr 1; ext k; simp only [PowerSeries.coeff_map, PowerSeries.coeff_divisorTransform]
    split_ifs
    · simp
    · rw [← heval, map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [PowerSeries.coeff_X_pow]; split_ifs <;> simp
  rw [map_mul, map_neg, hlog]; simp [PowerSeries.map_C]

/-- Generating-series identity of Bryan and Fulman for $\ell \ge 1$. -/
theorem bryanFulman_generating_series {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    PowerSeries.mk (bryanFulmanPoly ℓ) = bryanFulmanSeries ℓ ∧
      HasProd (fun m : ℕ ↦ oneSubXPowNegSeries (m + 1) (Polynomial.X * Polynomial.C
        (Group.subgroupGrowth (Fin (ℓ - 1) → Multiplicative ℤ) (m + 1) : ℚ)))
        (bryanFulmanSeries ℓ) ∧
      (∏' m : ℕ, oneSubXPowNegSeries (m + 1) (Polynomial.X * Polynomial.C
        (Group.subgroupGrowth (Fin (ℓ - 1) → Multiplicative ℤ) (m + 1) : ℚ))) =
        bryanFulmanSeries ℓ ∧
      (∀ n : ℕ, (bryanFulmanPoly ℓ n).degree = n ∧ (bryanFulmanPoly ℓ n).natDegree = n) ∧
      (∀ n : ℕ, (bryanFulmanPoly ℓ n).eval 1 = commutingPermNorm ℓ n) :=
  ⟨mk_bryanFulmanPoly ℓ, hasProd_bryanFulmanSeries hℓ, tprod_bryanFulmanSeries hℓ,
    fun n ↦ ⟨degree_bryanFulmanPoly ℓ n, natDegree_bryanFulmanPoly ℓ n⟩,
    eval_one_bryanFulmanPoly ℓ⟩

/-! ### Specializations at $\ell = 2$: Partition Numbers and Conjugacy Classes of $S_n$ -/

/-- At $\ell = 2$, $N_2(n)$ equals the partition number $p(n) = |\mathrm{Partition}(n)|$. -/
theorem commutingPermNormNat_two (n : ℕ) :
    commutingPermNormNat 2 n = Fintype.card (Nat.Partition n) := by
  rw [commutingPermNormNat_eq_weightedPartitionCount (by decide : 1 ≤ 2) n, show 2 - 1 = 1 by rfl,
    Combinatorics.weightedPartitionCount_congr (β := fun _ ↦ 1)
      (fun m hm _ ↦ Group.subgroupGrowth_freeAbelian_one (by omega)),
    Combinatorics.weightedPartitionCount_const_one]

/-- Rational form of $N_2(n) = p(n)$. -/
theorem commutingPermNorm_two (n : ℕ) :
    commutingPermNorm 2 n = (Fintype.card (Nat.Partition n) : ℚ) := by
  rw [← ratCast_commutingPermNormNat (by decide : 1 ≤ 2) n, commutingPermNormNat_two]

/-- At $\ell = 2$, $N_2(n)$ equals the number of conjugacy classes in $S_n$. -/
theorem commutingPermNormNat_two_eq_card_conjClasses (n : ℕ) :
    commutingPermNormNat 2 n = Fintype.card (ConjClasses (Equiv.Perm (Fin n))) := by
  rw [commutingPermNormNat_two, TauCeti.card_conjClasses_perm]

/-- Rational form of $N_2(n) = |\mathrm{ConjClasses}(S_n)|$. -/
theorem commutingPermNorm_two_eq_card_conjClasses (n : ℕ) :
    commutingPermNorm 2 n = (Fintype.card (ConjClasses (Equiv.Perm (Fin n))) : ℚ) := by
  rw [commutingPermNorm_two, TauCeti.card_conjClasses_perm]

/-! ### Ordered-Composition Expansion, Convolution Recurrence, and Small-$n$ Closed Forms -/

/-- Ordered-composition expansion (`Finset.range (n + 1)` form) of $N_\ell(n)$. -/
theorem commutingPermNorm_eq_sum_range (ℓ n : ℕ) :
    commutingPermNorm ℓ n = ∑ k ∈ Finset.range (n + 1), (1 / (k.factorial : ℚ)) *
      ∑ K ∈ Combinatorics.posCompositionsOfLength k n, (K.map fun m ↦
        (Group.subgroupGrowth (Fin ℓ → Multiplicative ℤ) m : ℚ) / (m : ℚ)).prod := by
  rw [← eval_one_bryanFulmanPoly, bryanFulmanPoly_eq_sum_range]
  change Polynomial.evalRingHom 1 _ = _; rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, one_pow, mul_one, map_sum]

/-- Ordered-composition expansion (`Finset.Icc 1 n` form) of $N_\ell(n)$ for $n \ge 1$. -/
theorem commutingPermNorm_eq_sum_Icc (ℓ : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    commutingPermNorm ℓ n = ∑ k ∈ Finset.Icc 1 n, (1 / (k.factorial : ℚ)) *
      ∑ K ∈ Combinatorics.posCompositionsOfLength k n, (K.map fun m ↦
        (Group.subgroupGrowth (Fin ℓ → Multiplicative ℤ) m : ℚ) / (m : ℚ)).prod := by
  rw [commutingPermNorm_eq_sum_range, Finset.sum_range_eq_add_Ico _ (by omega),
    Combinatorics.posCompositionsOfLength_zero_left, ite_eq_right_iff.mpr (fun h ↦ by omega),
    Finset.sum_empty, mul_zero, zero_add]; rfl

/-- Unstratified ordered-composition expansion of $N_\ell(n)$ over `posCompositions n`. -/
theorem commutingPermNorm_eq_sum_posCompositions (ℓ n : ℕ) :
    commutingPermNorm ℓ n = ∑ K ∈ Combinatorics.posCompositions n,
      (1 / (K.length.factorial : ℚ)) * (K.map fun m ↦
        (Group.subgroupGrowth (Fin ℓ → Multiplicative ℤ) m : ℚ) / (m : ℚ)).prod := by
  rw [Combinatorics.sum_posCompositions_eq_sum_posCompositionsOfLength,
    commutingPermNorm_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun K hK ↦ by
    rw [(Combinatorics.mem_posCompositionsOfLength_iff.mp hK).1]

/-- Clear-denominator convolution recurrence
$n N_\ell(n) = \sum_{k=1}^n g_\ell(k) N_\ell(n - k)$. -/
theorem mul_commutingPermNorm_eq_sum (ℓ n : ℕ) :
    (n : ℚ) * commutingPermNorm ℓ n = ∑ k ∈ Finset.Icc 1 n,
      (Group.subgroupGrowth (Fin ℓ → Multiplicative ℤ) k : ℚ) * commutingPermNorm ℓ (n - k) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have _ : Group.FG (Fin ℓ → Multiplicative ℤ) := fg_freeAbelian ℓ
    have h := Group.permHomCount_div_factorial_pred_eq_sum (Fin ℓ → Multiplicative ℤ) hn0
    have hfac : (n.factorial : ℚ) = (n : ℚ) * ((n - 1).factorial : ℚ) := by
      exact_mod_cast (Nat.mul_factorial_pred hn0).symm
    have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    calc (n : ℚ) * commutingPermNorm ℓ n
        = (Group.permHomCount (Fin ℓ → Multiplicative ℤ) n : ℚ) / ((n - 1).factorial : ℚ) := by
          rw [commutingPermNorm_eq_permHomCount_div, hfac]; field_simp [hn_ne]
      _ = ∑ k ∈ Finset.Icc 1 n, (Group.subgroupGrowth (Fin ℓ → Multiplicative ℤ) k : ℚ) *
            commutingPermNorm ℓ (n - k) := by
          rw [h]; exact Finset.sum_congr rfl fun k _ ↦ by rw [commutingPermNorm_eq_permHomCount_div]

/-- Rational recurrence $N_\ell(n) = \frac{1}{n} \sum_{k=1}^n g_\ell(k) N_\ell(n - k)$
($n \ge 1$). -/
theorem commutingPermNorm_eq_inv_mul_sum (ℓ : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    commutingPermNorm ℓ n = (1 / (n : ℚ)) * ∑ k ∈ Finset.Icc 1 n,
      (Group.subgroupGrowth (Fin ℓ → Multiplicative ℤ) k : ℚ) * commutingPermNorm ℓ (n - k) := by
  rw [← mul_commutingPermNorm_eq_sum ℓ n, one_div,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (by omega))]

/-- Natural-number recurrence
$n N_\ell(n) = \sum_{k=1}^n g_\ell(k) N_\ell(n - k)$ ($\ell \ge 1$). -/
theorem mul_commutingPermNormNat_eq_sum {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (n : ℕ) :
    n * commutingPermNormNat ℓ n = ∑ k ∈ Finset.Icc 1 n,
      Group.subgroupGrowth (Fin ℓ → Multiplicative ℤ) k * commutingPermNormNat ℓ (n - k) := by
  have h := mul_commutingPermNorm_eq_sum ℓ n
  simp only [← ratCast_commutingPermNormNat hℓ] at h; exact_mod_cast h

private lemma ratCast_subgroupGrowth_two (ℓ : ℕ) :
    (Group.subgroupGrowth (Fin ℓ → Multiplicative ℤ) 2 : ℚ) = (2 : ℚ) ^ ℓ - 1 := by
  rw [subgroupGrowth_freeAbelian_two_index, Nat.cast_sub (Nat.one_le_pow ℓ 2 (by decide))]; simp

private lemma ratCast_subgroupGrowth_three (ℓ : ℕ) :
    (Group.subgroupGrowth (Fin ℓ → Multiplicative ℤ) 3 : ℚ) = ((3 : ℚ) ^ ℓ - 1) / 2 := by
  have h : ((2 * Group.subgroupGrowth (Fin ℓ → Multiplicative ℤ) 3 : ℕ) : ℚ) =
      ((3 ^ ℓ - 1 : ℕ) : ℚ) := congrArg Nat.cast (two_mul_subgroupGrowth_freeAbelian_three_index ℓ)
  rw [Nat.cast_sub (Nat.one_le_pow ℓ 3 (by decide))] at h; push_cast at h; linarith

private lemma ratCast_subgroupGrowth_four (ℓ : ℕ) :
    (Group.subgroupGrowth (Fin ℓ → Multiplicative ℤ) 4 : ℚ) =
      ((2 : ℚ) ^ ℓ - 1) * (2 * (2 : ℚ) ^ ℓ - 1) / 3 := by
  have h : (3 : ℚ) * (Group.subgroupGrowth (Fin ℓ → Multiplicative ℤ) 4 : ℚ) =
      ((2 : ℚ) ^ ℓ - 1) * (2 * (2 : ℚ) ^ ℓ - 1) := by
    have hcast : (((2 ^ ℓ - 1) * (2 ^ (ℓ + 1) - 1) : ℕ) : ℚ) =
        ((2 : ℚ) ^ ℓ - 1) * (2 * (2 : ℚ) ^ ℓ - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub (Nat.one_le_pow ℓ 2 (by decide)),
        Nat.cast_sub (Nat.one_le_pow (ℓ + 1) 2 (by decide)), pow_succ']; push_cast; ring
    rw [← hcast]; exact_mod_cast three_mul_subgroupGrowth_freeAbelian_four_index ℓ
  linarith

/-- Uniform closed form $N_\ell(2) = 2^{\ell - 1}$ over $\mathbb{Q}$. -/
theorem commutingPermNorm_two_right_zpow (ℓ : ℕ) :
    commutingPermNorm ℓ 2 = (2 : ℚ) ^ ((ℓ : ℤ) - 1) := by
  have h := mul_commutingPermNorm_eq_sum ℓ 2
  rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)] at h
  simp only [Nat.reduceSub, Group.subgroupGrowth_one, Nat.cast_one, Nat.cast_ofNat,
    commutingPermNorm_one_right, commutingPermNorm_zero_right, mul_one,
    ratCast_subgroupGrowth_two] at h
  rw [zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_natCast, zpow_one]; linarith

/-- Closed form $N_\ell(2) = 2^{\ell - 1}$ for $\ell \ge 1$. -/
theorem commutingPermNorm_two_right {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    commutingPermNorm ℓ 2 = (2 : ℚ) ^ (ℓ - 1) := by
  rw [commutingPermNorm_two_right_zpow, show ((ℓ : ℤ) - 1) = ↑(ℓ - 1) by omega, zpow_natCast]

/-- Natural-number closed form $N_\ell(2) = 2^{\ell - 1}$ for $\ell \ge 1$. -/
theorem commutingPermNormNat_two_right {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    commutingPermNormNat ℓ 2 = 2 ^ (ℓ - 1) := by
  have h := commutingPermNorm_two_right hℓ
  rw [← ratCast_commutingPermNormNat hℓ] at h; exact_mod_cast h

/-- Uniform closed form
$N_\ell(3) = \frac{1}{2} \cdot 3^{\ell - 1} + 2^{\ell - 1} - \frac{1}{2}$ over $\mathbb{Q}$. -/
theorem commutingPermNorm_three_right_zpow (ℓ : ℕ) :
    commutingPermNorm ℓ 3 =
      (1 / 2 : ℚ) * (3 : ℚ) ^ ((ℓ : ℤ) - 1) + (2 : ℚ) ^ ((ℓ : ℤ) - 1) - 1 / 2 := by
  have h := mul_commutingPermNorm_eq_sum ℓ 3
  rw [show Finset.Icc 1 3 = {1, 2, 3} by decide, Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)] at h
  simp only [Nat.reduceSub, Group.subgroupGrowth_one, Nat.cast_one, Nat.cast_ofNat, one_mul,
    commutingPermNorm_one_right, commutingPermNorm_zero_right, mul_one,
    commutingPermNorm_two_right_zpow, ratCast_subgroupGrowth_two,
    ratCast_subgroupGrowth_three] at h
  have h2 : (2 : ℚ) ^ ℓ = 2 * (2 : ℚ) ^ ((ℓ : ℤ) - 1) := by
    rw [zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_natCast, zpow_one]; ring
  have h3 : (3 : ℚ) ^ ℓ = 3 * (3 : ℚ) ^ ((ℓ : ℤ) - 1) := by
    rw [zpow_sub₀ (by norm_num : (3 : ℚ) ≠ 0), zpow_natCast, zpow_one]; ring
  linarith

/-- Closed form $N_\ell(3) = \frac{1}{2} \cdot 3^{\ell - 1} + 2^{\ell - 1} - \frac{1}{2}$
for $\ell \ge 1$. -/
theorem commutingPermNorm_three_right {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    commutingPermNorm ℓ 3 = (1 / 2 : ℚ) * (3 : ℚ) ^ (ℓ - 1) + (2 : ℚ) ^ (ℓ - 1) - 1 / 2 := by
  rw [commutingPermNorm_three_right_zpow, show ((ℓ : ℤ) - 1) = ↑(ℓ - 1) by omega, zpow_natCast,
    zpow_natCast]

/-- Closed form $N_\ell(4) = \frac{7}{6} \cdot 4^{\ell - 1} + \frac{1}{2} \cdot 3^{\ell - 1} -
\frac{1}{2} \cdot 2^{\ell - 1} - \frac{1}{6}$ for $\ell \ge 1$. -/
theorem commutingPermNorm_four_right {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    commutingPermNorm ℓ 4 = (7 / 6 : ℚ) * (4 : ℚ) ^ (ℓ - 1) +
      (1 / 2 : ℚ) * (3 : ℚ) ^ (ℓ - 1) - (1 / 2 : ℚ) * (2 : ℚ) ^ (ℓ - 1) - 1 / 6 := by
  have h := mul_commutingPermNorm_eq_sum ℓ 4
  rw [show Finset.Icc 1 4 = {1, 2, 3, 4} by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at h
  simp only [Nat.reduceSub, Group.subgroupGrowth_one, Nat.cast_one, Nat.cast_ofNat, one_mul,
    commutingPermNorm_one_right, commutingPermNorm_zero_right, mul_one,
    commutingPermNorm_two_right hℓ, commutingPermNorm_three_right hℓ,
    ratCast_subgroupGrowth_two, ratCast_subgroupGrowth_three, ratCast_subgroupGrowth_four] at h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hℓ; rw [Nat.add_sub_cancel] at h ⊢
  have h4 : (4 : ℚ) ^ d = ((2 : ℚ) ^ d) ^ 2 := by rw [sq, ← mul_pow]; norm_num
  rw [pow_succ' (2 : ℚ) d, pow_succ' (3 : ℚ) d] at h; rw [h4]; linarith

/-! ### Small-Index Log-Concavity Discriminants and Ratio Evaluations -/

/-- At $\ell = 1$, $\Delta_1(n) = 0$ for every $n \in \mathbb{N}$. -/
@[simp, grind =] theorem commutingPermDiscr_one_left (n : ℕ) : commutingPermDiscr 1 n = 0 := by
  rw [commutingPermDiscr_def, show commutingPermNorm 1 = fun _ ↦ (1 : ℚ) from
    funext commutingPermNorm_one_left, logConcaveDiscr_const]

/-- Integer discriminant $\Delta_1(n) = 0$ for every $n \in \mathbb{N}$. -/
@[simp, grind =] theorem commutingPermDiscrNat_one_left (n : ℕ) :
    commutingPermDiscrNat 1 n = 0 := by
  have h := intCast_commutingPermDiscrNat (le_refl 1) n
  rw [commutingPermDiscr_one_left] at h; exact_mod_cast h

/-- For every $\ell > 1$, $\Delta_\ell(1) < 0$. -/
theorem commutingPermDiscr_one_right_neg {ℓ : ℕ} (hℓ : 1 < ℓ) : commutingPermDiscr ℓ 1 < 0 := by
  rw [commutingPermDiscr_of_one_le _ (le_refl 1), Nat.sub_self, commutingPermNorm_one_right,
    commutingPermNorm_zero_right, commutingPermNorm_two_right (by omega)]
  have h2 : (1 : ℚ) < (2 : ℚ) ^ (ℓ - 1) := one_lt_pow₀ (by norm_num) (by omega); linarith

/-- Integer form of $\Delta_\ell(1) < 0$ for $\ell > 1$. -/
theorem commutingPermDiscrNat_one_right_neg {ℓ : ℕ} (hℓ : 1 < ℓ) :
    commutingPermDiscrNat ℓ 1 < 0 := by
  have h := commutingPermDiscr_one_right_neg hℓ
  rw [← intCast_commutingPermDiscrNat (by omega)] at h; exact_mod_cast h

/-- For every $\ell > 1$, $\Delta_\ell(2) > 0$. -/
theorem commutingPermDiscr_two_right_pos {ℓ : ℕ} (hℓ : 1 < ℓ) : 0 < commutingPermDiscr ℓ 2 := by
  rw [commutingPermDiscr_of_one_le _ (by decide : 1 ≤ 2), show 2 - 1 = 1 by rfl,
    commutingPermNorm_one_right, commutingPermNorm_two_right (by omega),
    commutingPermNorm_three_right (by omega)]
  set d : ℕ := ℓ - 1
  have h4 : ((2 : ℚ) ^ d) ^ 2 = (4 : ℚ) ^ d := by rw [sq, ← mul_pow]; norm_num
  have hlt : (3 : ℚ) ^ d < (4 : ℚ) ^ d := pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
  have hsq : (0 : ℚ) ≤ ((2 : ℚ) ^ d - 1) ^ 2 := sq_nonneg _; linarith

/-- Integer form of $\Delta_\ell(2) > 0$ for $\ell > 1$. -/
theorem commutingPermDiscrNat_two_right_pos {ℓ : ℕ} (hℓ : 1 < ℓ) :
    0 < commutingPermDiscrNat ℓ 2 := by
  have h := commutingPermDiscr_two_right_pos hℓ
  rw [← intCast_commutingPermDiscrNat (by omega)] at h; exact_mod_cast h

/-- Exact evaluation $N_0(1) N_0(3) / N_0(2)^2 = 2 / 3$. -/
theorem commutingPermNorm_ratio_two_zero_left :
    commutingPermNorm 0 1 * commutingPermNorm 0 3 / commutingPermNorm 0 2 ^ 2 = 2 / 3 := by
  rw [commutingPermNorm_one_right, commutingPermNorm_two_right_zpow,
    commutingPermNorm_three_right_zpow]; norm_num

/-- Exact evaluation $N_1(1) N_1(3) / N_1(2)^2 = 1$. -/
theorem commutingPermNorm_ratio_two_one_left :
    commutingPermNorm 1 1 * commutingPermNorm 1 3 / commutingPermNorm 1 2 ^ 2 = 1 := by simp

/-- Counterexample witness at $\ell = 2$: $N_2(1) N_2(3) / N_2(2)^2 = 3 / 4 < 1$. -/
theorem commutingPermNorm_ratio_two_at_two :
    commutingPermNorm 2 1 * commutingPermNorm 2 3 / commutingPermNorm 2 2 ^ 2 = 3 / 4 := by
  rw [commutingPermNorm_one_right, commutingPermNorm_two_right (by decide),
    commutingPermNorm_three_right (by decide)]; norm_num

/-- For every $\ell \ge 2$, $N_\ell(1) N_\ell(3) / N_\ell(2)^2 < 1$. -/
theorem commutingPermNorm_ratio_two_lt_one {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    commutingPermNorm ℓ 1 * commutingPermNorm ℓ 3 / commutingPermNorm ℓ 2 ^ 2 < 1 := by
  rw [div_sq_lt_one_iff_isStrictLogConcaveAt (by decide : 1 ≤ 2) (commutingPermNorm_pos ℓ 2),
    ← logConcaveDiscr_pos_iff, ← commutingPermDiscr_def]
  exact commutingPermDiscr_two_right_pos hℓ

/-- Equivalent reciprocal inequality $1 < N_\ell(2)^2 / (N_\ell(1) N_\ell(3))$ for $\ell \ge 2$. -/
theorem one_lt_commutingPermNorm_sq_div_two {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    1 < commutingPermNorm ℓ 2 ^ 2 / (commutingPermNorm ℓ 1 * commutingPermNorm ℓ 3) := by
  rw [one_lt_div_iff_isStrictLogConcaveAt (by decide : 1 ≤ 2)
      (mul_pos (commutingPermNorm_pos ℓ 1) (commutingPermNorm_pos ℓ 3)),
    ← logConcaveDiscr_pos_iff, ← commutingPermDiscr_def]
  exact commutingPermDiscr_two_right_pos hℓ

private lemma commutingPermDiscr_three_closed_form {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    commutingPermDiscr ℓ 3 =
      (1 / 4 : ℚ) * (9 : ℚ) ^ (ℓ - 1) - (7 / 6 : ℚ) * (8 : ℚ) ^ (ℓ - 1) +
        (1 / 2 : ℚ) * (6 : ℚ) ^ (ℓ - 1) + (3 / 2 : ℚ) * (4 : ℚ) ^ (ℓ - 1) -
        (1 / 2 : ℚ) * (3 : ℚ) ^ (ℓ - 1) - (5 / 6 : ℚ) * (2 : ℚ) ^ (ℓ - 1) + 1 / 4 := by
  rw [commutingPermDiscr_of_one_le _ (by decide : 1 ≤ 3), show 3 - 1 = 2 by rfl,
    commutingPermNorm_two_right hℓ, commutingPermNorm_three_right hℓ,
    commutingPermNorm_four_right hℓ]
  set d : ℕ := ℓ - 1
  have h4 : (4 : ℚ) ^ d = (2 : ℚ) ^ d * (2 : ℚ) ^ d := by rw [← mul_pow]; norm_num
  have h6 : (6 : ℚ) ^ d = (2 : ℚ) ^ d * (3 : ℚ) ^ d := by rw [← mul_pow]; norm_num
  have h8 : (8 : ℚ) ^ d = (2 : ℚ) ^ d * (4 : ℚ) ^ d := by rw [← mul_pow]; norm_num
  have h9 : (9 : ℚ) ^ d = (3 : ℚ) ^ d * (3 : ℚ) ^ d := by rw [← mul_pow]; norm_num
  rw [h9, h8, h6, h4]; ring

/-- For $2 \le \ell \le 13$, $\Delta_\ell(3) < 0$. -/
theorem commutingPermDiscr_three_right_neg {ℓ : ℕ} (hℓ2 : 2 ≤ ℓ) (hℓ13 : ℓ ≤ 13) :
    commutingPermDiscr ℓ 3 < 0 := by
  rw [commutingPermDiscr_three_closed_form (by omega)]; interval_cases ℓ <;> norm_num

/-- Integer form of $\Delta_\ell(3) < 0$ for $2 \le \ell \le 13$. -/
theorem commutingPermDiscrNat_three_right_neg {ℓ : ℕ} (hℓ2 : 2 ≤ ℓ) (hℓ13 : ℓ ≤ 13) :
    commutingPermDiscrNat ℓ 3 < 0 := by
  have h := commutingPermDiscr_three_right_neg hℓ2 hℓ13
  rw [← intCast_commutingPermDiscrNat (by omega)] at h; exact_mod_cast h

/-- For every $\ell \ge 14$, $\Delta_\ell(3) > 0$. -/
theorem commutingPermDiscr_three_right_pos {ℓ : ℕ} (hℓ : 14 ≤ ℓ) : 0 < commutingPermDiscr ℓ 3 := by
  rw [commutingPermDiscr_three_closed_form (by omega)]
  rcases eq_or_lt_of_le hℓ with rfl | h15
  · norm_num
  · obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 15 := ⟨ℓ - 15, by omega⟩
    rw [show k + 15 - 1 = k + 14 by omega]
    have h98 : (7 / 6 : ℚ) * (8 : ℚ) ^ (k + 14) ≤ (1 / 4 : ℚ) * (9 : ℚ) ^ (k + 14) := by
      calc (7 / 6 : ℚ) * (8 : ℚ) ^ (k + 14)
          = (8 : ℚ) ^ k * ((7 / 6 : ℚ) * (8 : ℚ) ^ 14) := by rw [pow_add]; ring
        _ ≤ (8 : ℚ) ^ k * ((1 / 4 : ℚ) * (9 : ℚ) ^ 14) :=
            mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
        _ ≤ (9 : ℚ) ^ k * ((1 / 4 : ℚ) * (9 : ℚ) ^ 14) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) k)
              (by positivity)
        _ = (1 / 4 : ℚ) * (9 : ℚ) ^ (k + 14) := by rw [pow_add]; ring
    have h63 : (3 : ℚ) ^ (k + 14) ≤ (6 : ℚ) ^ (k + 14) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have h42 : (2 : ℚ) ^ (k + 14) ≤ (4 : ℚ) ^ (k + 14) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have h2pos : (0 : ℚ) ≤ (2 : ℚ) ^ (k + 14) := by positivity
    linarith

/-- Integer form of $\Delta_\ell(3) > 0$ for $\ell \ge 14$. -/
theorem commutingPermDiscrNat_three_right_pos {ℓ : ℕ} (hℓ : 14 ≤ ℓ) :
    0 < commutingPermDiscrNat ℓ 3 := by
  have h := commutingPermDiscr_three_right_pos hℓ
  rw [← intCast_commutingPermDiscrNat (by omega)] at h; exact_mod_cast h

/-- Complete small-index log-concavity classification: $\Delta_1(n) = 0$ for $n \ge 1$;
$\Delta_\ell(1) < 0$ and $\Delta_\ell(2) > 0$ for $\ell > 1$; $\Delta_\ell(3) < 0$ for
$2 \le \ell \le 13$; and $\Delta_\ell(3) > 0$ for $\ell \ge 14$. -/
theorem commutingPermDiscr_small_indices :
    (∀ n : ℕ, 1 ≤ n → commutingPermDiscr 1 n = 0) ∧
      (∀ ℓ : ℕ, 1 < ℓ → commutingPermDiscr ℓ 1 < 0) ∧
      (∀ ℓ : ℕ, 1 < ℓ → 0 < commutingPermDiscr ℓ 2) ∧
      (∀ ℓ : ℕ, 2 ≤ ℓ → ℓ ≤ 13 → commutingPermDiscr ℓ 3 < 0) ∧
      (∀ ℓ : ℕ, 14 ≤ ℓ → 0 < commutingPermDiscr ℓ 3) :=
  ⟨fun n _ ↦ commutingPermDiscr_one_left n, fun _ ↦ commutingPermDiscr_one_right_neg,
    fun _ ↦ commutingPermDiscr_two_right_pos, fun _ ↦ commutingPermDiscr_three_right_neg,
    fun _ ↦ commutingPermDiscr_three_right_pos⟩

/-- Alias for `commutingPermDiscr_small_indices`. -/
alias lemma_two_one := commutingPermDiscr_small_indices

end Papers.arxiv_2403_01441
