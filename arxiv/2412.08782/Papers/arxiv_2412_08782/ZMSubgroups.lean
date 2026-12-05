module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Tărnăuceanu, "Finite groups with
   dense solitary subgroups", arXiv:2412.08782, https://arxiv.org/abs/2412.08782v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_08782.ZMGroup

/-!
# Calhoun's Subgroup Lattice Bijection in ZM-Groups

This module formalizes Calhoun's parametrization of the subgroup lattice $L(\mathrm{ZM}(m, n, r))$
following Section 1 (lines 69–79) of Marius Tărnăuceanu, *Finite groups with dense solitary
subgroups* (`arXiv:2412.08782v1`).

For natural numbers `m, n, r` satisfying `ZMGroup.ValidParams m n r`, set
$$L = \left\{(m_1, n_1, s) \in \mathbb{N}^3 \;\middle|\;
  m_1 \mid m,\; n_1 \mid n,\; s < m_1,\;
  m_1 \;\middle|\; s \frac{r^n - 1}{r^{n_1} - 1}\right\}$$
and $H_{(m_1, n_1, s)} = \langle a^{m_1}, \alpha(n_1, s) \rangle$ where
$\alpha(x, y) = b^x a^y$. We prove the coset union decomposition
$H_{(m_1, n_1, s)} = \bigcup_{k=1}^{n / n_1} \alpha(n_1, s)^k \langle a^{m_1} \rangle$, the base
intersection $H_{(m_1, n_1, s)} \cap \langle a \rangle = \langle a^{m_1} \rangle$, the
cardinality formula $|H_{(m_1, n_1, s)}| = m n / (m_1 n_1)$, and Calhoun's bijection
`ZMGroup.calhounEquiv : calhounSet m n r ≃ Subgroup (ZMGroup m n r)`.

## Main declarations

* `Papers.arxiv_2412_08782.ZMGroup.alpha`, `Papers.arxiv_2412_08782.ZMGroup.alpha_pow`,
  `Papers.arxiv_2412_08782.ZMGroup.mul_geomSum_pow`,
  `Papers.arxiv_2412_08782.ZMGroup.pow_sub_one_div_eq_geomSum`:
  elements $\alpha(x, y) = b^x a^y$ and geometric-sum identities.
* `Papers.arxiv_2412_08782.ZMGroup.calhounSet`,
  `Papers.arxiv_2412_08782.ZMGroup.calhounSubgroup`,
  `Papers.arxiv_2412_08782.ZMGroup.mem_calhounSet_iff_gcd_dvd`,
  `Papers.arxiv_2412_08782.ZMGroup.coe_calhounSubgroup_eq_biUnion`,
  `Papers.arxiv_2412_08782.ZMGroup.calhounSubgroup_inf_zpowers_a`,
  `Papers.arxiv_2412_08782.ZMGroup.natCard_calhounSubgroup`,
  `Papers.arxiv_2412_08782.ZMGroup.calhounEquiv`:
  Calhoun's parameter set, subgroups, coset decomposition, order formula, and bijection.

## Source correspondence

* `main.tex` (`arXiv:2412.08782v1`):
  * Section 1, lines 70–79: `ZMGroup.alpha`, `ZMGroup.calhounSet`, `ZMGroup.calhounSubgroup`,
    `ZMGroup.coe_calhounSubgroup_eq_biUnion`, `ZMGroup.natCard_calhounSubgroup`,
    `ZMGroup.calhounEquiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_08782

open Subgroup
open scoped Pointwise

namespace ZMGroup

/-! ### 1. Elements $\alpha(x, y) = b^x a^y$ and Geometric-Sum Power Law -/

section Alpha

/-- Normal-form element $\alpha(x, y) = b^x a^y$ in `ZMGroup m n r`. -/
@[expose] def alpha (m n r x y : ℕ) : ZMGroup m n r :=
  (b m n r) ^ x * (a m n r) ^ y

/-- Definitional equation for `ZMGroup.alpha`. -/
theorem alpha_def (m n r x y : ℕ) :
    alpha m n r x y = (b m n r) ^ x * (a m n r) ^ y := rfl

/-- Geometric-sum power law in `ZMGroup m n r`:
$\alpha(x, y)^k = b^{k x} a^{y \sum_{j=0}^{k-1} r^{j x}}$. -/
theorem alpha_pow (m n r x y k : ℕ) :
    (alpha m n r x y) ^ k =
      (b m n r) ^ (k * x) * (a m n r) ^ (y * ∑ j ∈ Finset.range k, r ^ (j * x)) := by
  induction k with
  | zero => simp [alpha_def]
  | succ k ih =>
    have hsum : (∑ j ∈ Finset.range k, r ^ (j * x)) * r ^ x + 1 =
        ∑ j ∈ Finset.range (k + 1), r ^ (j * x) := by
      rw [Finset.sum_range_succ', Finset.sum_mul]
      simp only [zero_mul, pow_zero]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [add_mul, one_mul, pow_add]
    calc (alpha m n r x y) ^ (k + 1)
        = ((b m n r) ^ (k * x) * (a m n r) ^ (y * ∑ j ∈ Finset.range k, r ^ (j * x))) *
            ((b m n r) ^ x * (a m n r) ^ y) := by rw [pow_succ, ih, alpha_def]
      _ = (b m n r) ^ (k * x) *
            ((a m n r) ^ (y * ∑ j ∈ Finset.range k, r ^ (j * x)) * (b m n r) ^ x) *
            (a m n r) ^ y := by group
      _ = (b m n r) ^ (k * x) *
            ((b m n r) ^ x * (a m n r) ^ (y * (∑ j ∈ Finset.range k, r ^ (j * x)) * r ^ x)) *
            (a m n r) ^ y := by rw [a_pow_mul_b_pow]
      _ = (b m n r) ^ ((k + 1) * x) *
            (a m n r) ^ (y * ((∑ j ∈ Finset.range k, r ^ (j * x)) * r ^ x + 1)) := by
          rw [← mul_assoc ((b m n r) ^ (k * x)), ← pow_add, ← add_one_mul k x,
            mul_assoc ((b m n r) ^ ((k + 1) * x)), ← pow_add, mul_assoc y, mul_add, mul_one]
      _ = (b m n r) ^ ((k + 1) * x) *
            (a m n r) ^ (y * ∑ j ∈ Finset.range (k + 1), r ^ (j * x)) := by rw [hsum]

private lemma pos_pow_sub_one {r x : ℕ} (hx : 1 ≤ x) (hr : 2 ≤ r) : 0 < r ^ x - 1 := by
  have h1 : 2 ^ 1 ≤ r ^ x := Nat.pow_le_pow_left hr x |>.trans' (Nat.pow_le_pow_right (by omega) hx)
  omega

/-- Geometric series identity in `ℕ`: when `1 ≤ x` and `2 ≤ r`,
$(r^x - 1) \sum_{j=0}^{k-1} r^{j x} = r^{k x} - 1$. -/
theorem mul_geomSum_pow {r x : ℕ} (hx : 1 ≤ x) (hr : 2 ≤ r) (k : ℕ) :
    (r ^ x - 1) * (∑ j ∈ Finset.range k, r ^ (j * x)) = r ^ (k * x) - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hkx : 1 ≤ r ^ (k * x) := Nat.one_le_pow _ _ (by omega)
    have hrx : 1 ≤ r ^ x := Nat.one_le_pow _ _ (by omega)
    have hmul : (r ^ x - 1) * r ^ (k * x) = r ^ ((k + 1) * x) - r ^ (k * x) := by
      rw [Nat.sub_mul, one_mul, add_one_mul, add_comm (k * x) x, pow_add]
    have hle : r ^ (k * x) ≤ r ^ ((k + 1) * x) :=
      Nat.pow_le_pow_right (by omega) (by nlinarith)
    omega

end Alpha

/-! ### 2. Calhoun's Triple Set, GCD Splitting, and Subgroups $H_{(m_1, n_1, s)}$ -/

section CalhounDefs

/-- Calhoun's parameter set
$L = \{(m_1, n_1, s) \in \mathbb{N}^3 \mid m_1 \mid m,\; n_1 \mid n,\; s < m_1,\;
m_1 \mid s ((r^n - 1) / (r^{n_1} - 1))\}$. -/
@[expose] def calhounSet (m n r : ℕ) : Set (ℕ × ℕ × ℕ) :=
  {t | t.1 ∣ m ∧ t.2.1 ∣ n ∧ t.2.2 < t.1 ∧ t.1 ∣ t.2.2 * ((r ^ n - 1) / (r ^ t.2.1 - 1))}

/-- Definitional equation for `ZMGroup.calhounSet`. -/
theorem calhounSet_def (m n r : ℕ) :
    calhounSet m n r =
      {t | t.1 ∣ m ∧ t.2.1 ∣ n ∧ t.2.2 < t.1 ∧
        t.1 ∣ t.2.2 * ((r ^ n - 1) / (r ^ t.2.1 - 1))} := rfl

/-- Membership characterization for `ZMGroup.calhounSet`. -/
@[simp, grind =]
theorem mem_calhounSet_iff {m n r : ℕ} {t : ℕ × ℕ × ℕ} :
    t ∈ calhounSet m n r ↔
      t.1 ∣ m ∧ t.2.1 ∣ n ∧ t.2.2 < t.1 ∧
        t.1 ∣ t.2.2 * ((r ^ n - 1) / (r ^ t.2.1 - 1)) := Iff.rfl

/-- Calhoun's subgroup $H_{(m_1, n_1, s)} = \langle a^{m_1}, \alpha(n_1, s) \rangle$ in
`ZMGroup m n r`. -/
@[expose] def calhounSubgroup (m n r m₁ n₁ s : ℕ) : Subgroup (ZMGroup m n r) :=
  Subgroup.closure {(a m n r) ^ m₁, alpha m n r n₁ s}

/-- Definitional equation for `ZMGroup.calhounSubgroup`. -/
theorem calhounSubgroup_def (m n r m₁ n₁ s : ℕ) :
    calhounSubgroup m n r m₁ n₁ s =
      Subgroup.closure {(a m n r) ^ m₁, alpha m n r n₁ s} := rfl

/-- Exact quotient identity for the geometric sum when `1 ≤ n`, `n₁ ∣ n`, and `2 ≤ r`:
$(r^n - 1) / (r^{n_1} - 1) = \sum_{j=0}^{n/n_1 - 1} r^{j n_1}$. -/
theorem pow_sub_one_div_eq_geomSum {n n₁ r : ℕ} (hn : 1 ≤ n) (hn₁ : n₁ ∣ n) (hr : 2 ≤ r) :
    (r ^ n - 1) / (r ^ n₁ - 1) = ∑ j ∈ Finset.range (n / n₁), r ^ (j * n₁) := by
  have hn₁_pos : 1 ≤ n₁ := Nat.pos_of_dvd_of_pos hn₁ hn
  have hpos : 0 < r ^ n₁ - 1 := pos_pow_sub_one hn₁_pos hr
  have hmul := mul_geomSum_pow hn₁_pos hr (n / n₁)
  rw [Nat.div_mul_cancel hn₁] at hmul
  rw [← hmul, Nat.mul_div_cancel_left _ hpos]

/-- Under `ValidParams m n r`, for `m₁ ∣ m` and `n₁ ∣ n`, the factors
`u = Nat.gcd m₁ (r ^ n₁ - 1)` and `v = Nat.gcd m₁ ((r ^ n - 1) / (r ^ n₁ - 1))` are coprime and
satisfy `u * v = m₁`. -/
theorem coprime_and_mul_gcd_pow_sub_one {m n r m₁ n₁ : ℕ} (h : ValidParams m n r)
    (hm₁ : m₁ ∣ m) (hn₁ : n₁ ∣ n) :
    (Nat.gcd m₁ (r ^ n₁ - 1)).Coprime (Nat.gcd m₁ ((r ^ n - 1) / (r ^ n₁ - 1))) ∧
      Nat.gcd m₁ (r ^ n₁ - 1) * Nat.gcd m₁ ((r ^ n - 1) / (r ^ n₁ - 1)) = m₁ := by
  let G := (r ^ n - 1) / (r ^ n₁ - 1)
  let u := Nat.gcd m₁ (r ^ n₁ - 1)
  let v := Nat.gcd m₁ G
  have hG_eq : G = ∑ j ∈ Finset.range (n / n₁), r ^ (j * n₁) :=
    pow_sub_one_div_eq_geomSum h.2.1 hn₁ h.two_le_r
  have hn₁_pos : 1 ≤ n₁ := Nat.pos_of_dvd_of_pos hn₁ h.2.1
  have hcop : u.Coprime v := by
    let d := Nat.gcd u v
    change d = 1
    have hd_u : d ∣ u := Nat.gcd_dvd_left u v
    have hd_v : d ∣ v := Nat.gcd_dvd_right u v
    have hd_m : d ∣ m := (hd_u.trans (Nat.gcd_dvd_left _ _)).trans hm₁
    have hd_rn1 : d ∣ r ^ n₁ - 1 := hd_u.trans (Nat.gcd_dvd_right _ _)
    have hd_G : d ∣ G := hd_v.trans (Nat.gcd_dvd_right _ _)
    have hrn1_ge : 1 ≤ r ^ n₁ := Nat.one_le_pow _ _ h.2.2.1
    have hmod_rn1 : (r ^ n₁ : ZMod d) = 1 := by
      have hmod : r ^ n₁ ≡ 1 [MOD d] := ((Nat.modEq_iff_dvd' hrn1_ge).mpr hd_rn1).symm
      exact_mod_cast (ZMod.natCast_eq_natCast_iff (r ^ n₁) 1 d).mpr hmod
    have hG_zmod : (G : ZMod d) = ((n / n₁ : ℕ) : ZMod d) := by
      rw [hG_eq, Nat.cast_sum]
      calc ∑ j ∈ Finset.range (n / n₁), ((r ^ (j * n₁) : ℕ) : ZMod d)
          = ∑ j ∈ Finset.range (n / n₁), ((r ^ n₁ : ZMod d)) ^ j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [mul_comm j n₁, pow_mul, Nat.cast_pow, Nat.cast_pow]
        _ = ∑ _j ∈ Finset.range (n / n₁), (1 : ZMod d) := by simp [hmod_rn1]
        _ = ((n / n₁ : ℕ) : ZMod d) := by simp
    have hG_zero : (G : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff G d).mpr hd_G
    have hd_q : d ∣ n / n₁ := (ZMod.natCast_eq_zero_iff (n / n₁) d).mp (hG_zmod ▸ hG_zero)
    have hd_n : d ∣ n := by
      rw [← Nat.div_mul_cancel hn₁]
      exact dvd_mul_of_dvd_left hd_q n₁
    have hd_one : d ∣ 1 := h.2.2.2.1.gcd_eq_one ▸ Nat.dvd_gcd hd_m hd_n
    exact Nat.eq_one_of_dvd_one hd_one
  refine ⟨hcop, Nat.dvd_antisymm ?_ ?_⟩
  · exact hcop.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
  · have hm_rn : m ∣ r ^ n - 1 :=
      (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ h.2.2.1)).mp h.2.2.2.2.2.symm
    have hm₁_prod : m₁ ∣ (r ^ n₁ - 1) * G := by
      have hmul := mul_geomSum_pow hn₁_pos h.two_le_r (n / n₁)
      rw [Nat.div_mul_cancel hn₁, ← hG_eq] at hmul
      rw [hmul]
      exact hm₁.trans hm_rn
    have h1 : m₁ ∣ u * G := by
      rw [← Nat.gcd_mul_right]
      exact Nat.dvd_gcd (dvd_mul_right m₁ G) hm₁_prod
    rw [← Nat.gcd_mul_left]
    exact Nat.dvd_gcd (dvd_mul_left m₁ u) h1

/-- GCD characterization of `ZMGroup.calhounSet`: under `ValidParams m n r`,
`(m₁, n₁, s) ∈ calhounSet m n r ↔ m₁ ∣ m ∧ n₁ ∣ n ∧ s < m₁ ∧ Nat.gcd m₁ (r ^ n₁ - 1) ∣ s`. -/
theorem mem_calhounSet_iff_gcd_dvd {m n r m₁ n₁ s : ℕ} (h : ValidParams m n r) :
    (m₁, n₁, s) ∈ calhounSet m n r ↔
      m₁ ∣ m ∧ n₁ ∣ n ∧ s < m₁ ∧ Nat.gcd m₁ (r ^ n₁ - 1) ∣ s := by
  rw [mem_calhounSet_iff]
  dsimp only
  refine ⟨fun ⟨hm₁, hn₁, hs, hdvd⟩ ↦ ⟨hm₁, hn₁, hs, ?_⟩,
    fun ⟨hm₁, hn₁, hs, hugcd⟩ ↦ ⟨hm₁, hn₁, hs, ?_⟩⟩
  · obtain ⟨hcop, hmul⟩ := coprime_and_mul_gcd_pow_sub_one h hm₁ hn₁
    let G := (r ^ n - 1) / (r ^ n₁ - 1)
    let u := Nat.gcd m₁ (r ^ n₁ - 1)
    let v := Nat.gcd m₁ G
    have hu_dvd_prod : u ∣ s * G := (Dvd.intro v hmul).trans hdvd
    have huG_cop : u.Coprime G := by
      let d := Nat.gcd u G
      change d = 1
      have hd_u : d ∣ u := Nat.gcd_dvd_left u G
      have hd_m₁ : d ∣ m₁ := hd_u.trans (Nat.gcd_dvd_left _ _)
      have hd_v : d ∣ v := Nat.dvd_gcd hd_m₁ (Nat.gcd_dvd_right u G)
      exact Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd_u hd_v)
    exact huG_cop.dvd_of_dvd_mul_right hu_dvd_prod
  · obtain ⟨_, hmul⟩ := coprime_and_mul_gcd_pow_sub_one h hm₁ hn₁
    rw [← hmul]
    exact mul_dvd_mul hugcd (Nat.gcd_dvd_right m₁ _)

end CalhounDefs

/-! ### 3. Coset Decomposition, Base Intersection, Cardinality, and Calhoun's Bijection -/

section CalhounBijection

/-- For every `m₁ : ℕ`, `⟨a ^ m₁⟩` is normal in `ZMGroup m n r` whenever `0 < n`. -/
theorem normal_zpowers_a_pow {m n r : ℕ} (hn : 0 < n) (m₁ : ℕ) :
    (Subgroup.zpowers ((a m n r) ^ m₁)).Normal := by
  let A₁ : Subgroup (ZMGroup m n r) := Subgroup.zpowers ((a m n r) ^ m₁)
  let φ : MulAut (ZMGroup m n r) := MulAut.conj (b m n r)⁻¹
  have hφ_le : φ • A₁ ≤ A₁ := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    change φ (((a m n r) ^ m₁) ^ z) ∈ A₁
    rw [map_zpow]
    have hm : φ ((a m n r) ^ m₁) = ((a m n r) ^ m₁) ^ r := by
      dsimp only [φ]
      rw [map_pow, MulAut.conj_apply, inv_inv, b_inv_mul_a_mul_b, ← pow_mul, mul_comm r m₁, pow_mul]
    rw [hm]
    exact zpow_mem (pow_mem (Subgroup.mem_zpowers _) r) z
  have hφ_pow_le : ∀ k : ℕ, (φ ^ k) • A₁ ≤ A₁ := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_smul]
      exact (Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr ih).trans hφ_le
  have hφ_eq : φ • A₁ = A₁ := by
    refine le_antisymm hφ_le ?_
    have hφn : φ ^ n = 1 := by
      dsimp only [φ]
      rw [← map_pow, inv_pow, b_pow_self, inv_one, map_one]
    calc A₁ = (φ ^ n) • A₁ := by rw [hφn, one_smul]
      _ = φ • ((φ ^ (n - 1)) • A₁) := by rw [← mul_smul, ← pow_succ', Nat.sub_add_cancel hn]
      _ ≤ φ • A₁ := Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr (hφ_pow_le (n - 1))
  have hnorm_top : Subgroup.normalizer (A₁ : Set (ZMGroup m n r)) = ⊤ := by
    rw [eq_top_iff, ← closure_a_b m n r, Subgroup.closure_le]
    rintro g (rfl | rfl)
    · rw [SetLike.mem_coe, Subgroup.mem_normalizer_iff]
      intro x
      have hcomm : ∀ z : ℤ, a m n r * ((a m n r) ^ m₁) ^ z * (a m n r)⁻¹ =
          ((a m n r) ^ m₁) ^ z := fun z ↦ by
        rw [← zpow_natCast, ← zpow_mul, ← zpow_one_add, ← zpow_sub_one]
        congr 1
        ring
      constructor
      · intro hx
        obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
        exact Subgroup.mem_zpowers_iff.mpr ⟨z, (hcomm z).symm⟩
      · intro hx
        obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp hx
        refine Subgroup.mem_zpowers_iff.mpr ⟨z, ?_⟩
        calc ((a m n r) ^ m₁) ^ z
            = (a m n r)⁻¹ * (a m n r * ((a m n r) ^ m₁) ^ z * (a m n r)⁻¹) * a m n r := by group
          _ = (a m n r)⁻¹ * (a m n r * x * (a m n r)⁻¹) * a m n r := by rw [← hz, hcomm z]
          _ = x := by group
    · have hbinv : (b m n r)⁻¹ ∈ Subgroup.normalizer (A₁ : Set (ZMGroup m n r)) :=
        Subgroup.conjAct_pointwise_smul_iff.mp hφ_eq
      simpa using inv_mem hbinv
  exact Subgroup.normalizer_eq_top_iff.mp hnorm_top

/-- Projection homomorphism `ZMGroup m n r →* Multiplicative (ZMod n)` sending `a ↦ 1` and
`b ↦ ofAdd 1`. -/
@[expose] def actExpHom (m n r : ℕ) : ZMGroup m n r →* Multiplicative (ZMod n) :=
  lift 1 (Multiplicative.ofAdd 1) (one_pow m)
    (by rw [← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, ofAdd_zero])
    (by simp)

/-- Evaluation of `actExpHom` on `a m n r`. -/
@[simp, grind =]
theorem actExpHom_a (m n r : ℕ) : actExpHom m n r (a m n r) = 1 :=
  lift_a _ _ _ _ _

/-- Evaluation of `actExpHom` on `b m n r`. -/
@[simp, grind =]
theorem actExpHom_b (m n r : ℕ) : actExpHom m n r (b m n r) = Multiplicative.ofAdd 1 :=
  lift_b _ _ _ _ _

/-- Evaluation of `actExpHom` on `alpha m n r x y`. -/
@[simp, grind =]
theorem actExpHom_alpha (m n r x y : ℕ) :
    actExpHom m n r (alpha m n r x y) = Multiplicative.ofAdd (x : ZMod n) := by
  rw [alpha_def, map_mul, map_pow, map_pow, actExpHom_b, actExpHom_a, one_pow, mul_one,
    ← ofAdd_nsmul, nsmul_eq_mul, mul_one]

/-- Whenever `0 < m`, `0 < n`, and `r ^ n ≡ 1 [MOD m]`, the kernel of `actExpHom m n r` is
`⟨a⟩`. -/
theorem ker_actExpHom {m n r : ℕ} (hm : 0 < m) (hn : 0 < n) (hr : r ^ n ≡ 1 [MOD m]) :
    (actExpHom m n r).ker = Subgroup.zpowers (a m n r) := by
  refine le_antisymm (fun g hg ↦ ?_) (Subgroup.zpowers_le.mpr ?_)
  · obtain ⟨⟨x, y⟩, ⟨hx, _, rfl⟩, -⟩ := existsUnique_b_pow_mul_a_pow hm hn hr g
    dsimp only at hx hg ⊢
    rw [MonoidHom.mem_ker, ← alpha_def, actExpHom_alpha] at hg
    have hx_cast : (x : ZMod n) = 0 := Multiplicative.ofAdd.injective hg
    have : NeZero n := ⟨hn.ne'⟩
    have hx0 : x = 0 := by
      have := congrArg ZMod.val hx_cast
      rwa [ZMod.val_natCast_of_lt hx, ZMod.val_zero] at this
    rw [hx0, pow_zero, one_mul]
    exact pow_mem (Subgroup.mem_zpowers _) y
  · rw [MonoidHom.mem_ker, actExpHom_a]

private lemma alpha_pow_div_mem_zpowers_a_pow {m n r m₁ n₁ s : ℕ} (h : ValidParams m n r)
    (ht : (m₁, n₁, s) ∈ calhounSet m n r) :
    (alpha m n r n₁ s) ^ (n / n₁) ∈ Subgroup.zpowers ((a m n r) ^ m₁) := by
  obtain ⟨_, hn₁, _, hdvd⟩ := mem_calhounSet_iff.mp ht
  dsimp only at hn₁ hdvd
  rw [alpha_pow, Nat.div_mul_cancel hn₁, b_pow_self, one_mul,
    ← pow_sub_one_div_eq_geomSum h.2.1 hn₁ h.two_le_r]
  obtain ⟨k, hk⟩ := hdvd
  rw [hk, pow_mul]
  exact pow_mem (Subgroup.mem_zpowers _) k

/-- **Coset decomposition of $H_{(m_1, n_1, s)}$**: under `ValidParams m n r`, for every
`(m₁, n₁, s) ∈ calhounSet m n r`,
$$H_{(m_1, n_1, s)} = \bigcup_{k=1}^{n / n_1} \alpha(n_1, s)^k \langle a^{m_1} \rangle.$$ -/
theorem coe_calhounSubgroup_eq_biUnion {m n r m₁ n₁ s : ℕ} (h : ValidParams m n r)
    (ht : (m₁, n₁, s) ∈ calhounSet m n r) :
    (calhounSubgroup m n r m₁ n₁ s : Set (ZMGroup m n r)) =
      ⋃ k ∈ Finset.Icc 1 (n / n₁),
        (fun z ↦ (alpha m n r n₁ s) ^ k * z) ''
          (Subgroup.zpowers ((a m n r) ^ m₁) : Set (ZMGroup m n r)) := by
  let A₁ : Subgroup (ZMGroup m n r) := Subgroup.zpowers ((a m n r) ^ m₁)
  have hA₁_norm : A₁.Normal := normal_zpowers_a_pow h.pos_n m₁
  let α := alpha m n r n₁ s
  let q := n / n₁
  have hn₁ : n₁ ∣ n := (mem_calhounSet_iff.mp ht).2.1
  have hq_pos : 1 ≤ q := by
    have hn₁_le : n₁ ≤ n := Nat.le_of_dvd h.pos_n hn₁
    have hn₁_pos : 0 < n₁ := Nat.pos_of_dvd_of_pos hn₁ h.pos_n
    exact Nat.div_pos hn₁_le hn₁_pos
  have hαq_mem : α ^ q ∈ A₁ := alpha_pow_div_mem_zpowers_a_pow h ht
  refine Set.Subset.antisymm (fun g hg ↦ ?_) ?_
  · have hzpow_decomp : ∃ z : ℤ, ∃ w ∈ A₁, α ^ z * w = g := by
      rw [SetLike.mem_coe, calhounSubgroup_def] at hg
      refine Subgroup.closure_induction (p := fun x _ ↦ ∃ z : ℤ, ∃ w ∈ A₁, α ^ z * w = x) ?_ ?_
        ?_ ?_ hg
      · rintro x (rfl | rfl)
        · exact ⟨0, (a m n r) ^ m₁, Subgroup.mem_zpowers _, by simp⟩
        · exact ⟨1, 1, one_mem A₁, by simp [α]⟩
      · exact ⟨0, 1, one_mem A₁, by simp⟩
      · rintro x y _ _ ⟨z₁, w₁, hw₁, rfl⟩ ⟨z₂, w₂, hw₂, rfl⟩
        refine ⟨z₁ + z₂, (α ^ (-z₂) * w₁ * (α ^ (-z₂))⁻¹) * w₂,
          mul_mem (hA₁_norm.conj_mem w₁ hw₁ (α ^ (-z₂))) hw₂, ?_⟩
        rw [zpow_add]
        group
      · rintro x _ ⟨z, w, hw, rfl⟩
        refine ⟨-z, α ^ z * w⁻¹ * (α ^ z)⁻¹, hA₁_norm.conj_mem w⁻¹ (inv_mem hw) (α ^ z), ?_⟩
        group
    obtain ⟨z, w, hw, rfl⟩ := hzpow_decomp
    have hq_int_pos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq_pos
    let rem : ℕ := (z % (q : ℤ)).toNat
    have hrem_nonneg : 0 ≤ z % (q : ℤ) := Int.emod_nonneg z hq_int_pos.ne'
    have hrem_cast : (rem : ℤ) = z % (q : ℤ) := Int.toNat_of_nonneg hrem_nonneg
    have hrem_lt : rem < q := by
      have hlt : z % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos z hq_int_pos
      exact_mod_cast hrem_cast ▸ hlt
    have hz_eq : z = (rem : ℤ) + (q : ℤ) * (z / (q : ℤ)) := by
      rw [hrem_cast, add_comm]
      exact (Int.mul_ediv_add_emod z (q : ℤ)).symm
    rcases eq_or_ne rem 0 with hrem0 | hrem_ne
    · rw [Set.mem_iUnion₂]
      refine ⟨q, Finset.mem_Icc.mpr ⟨hq_pos, le_rfl⟩,
        (α ^ q) ^ (z / (q : ℤ) - 1) * w, mul_mem (zpow_mem hαq_mem _) hw, ?_⟩
      have hz_eq' : z = (q : ℤ) + (q : ℤ) * (z / (q : ℤ) - 1) := by
        rw [hrem0, Nat.cast_zero, zero_add] at hz_eq
        linear_combination hz_eq
      conv_rhs => rw [hz_eq']
      rw [zpow_add, zpow_mul, zpow_natCast, mul_assoc]
    · rw [Set.mem_iUnion₂]
      refine ⟨rem, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        (α ^ q) ^ (z / (q : ℤ)) * w, mul_mem (zpow_mem hαq_mem _) hw, ?_⟩
      conv_rhs => rw [hz_eq]
      rw [zpow_add, zpow_mul, zpow_natCast, zpow_natCast, mul_assoc]
  · rw [Set.iUnion₂_subset_iff]
    rintro k _ _ ⟨w, hw, rfl⟩
    have hα_mem : α ∈ calhounSubgroup m n r m₁ n₁ s :=
      Subgroup.subset_closure (by simp [α])
    have ha_mem : A₁ ≤ calhounSubgroup m n r m₁ n₁ s :=
      Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp))
    exact mul_mem (pow_mem hα_mem k) (ha_mem hw)

/-- **Exact base intersection**: under `ValidParams m n r`, for every
`(m₁, n₁, s) ∈ calhounSet m n r`,
$$H_{(m_1, n_1, s)} \cap \langle a \rangle = \langle a^{m_1} \rangle.$$ -/
theorem calhounSubgroup_inf_zpowers_a {m n r m₁ n₁ s : ℕ} (h : ValidParams m n r)
    (ht : (m₁, n₁, s) ∈ calhounSet m n r) :
    calhounSubgroup m n r m₁ n₁ s ⊓ Subgroup.zpowers (a m n r) =
      Subgroup.zpowers ((a m n r) ^ m₁) := by
  refine le_antisymm ?_ (le_inf ?_ ?_)
  · rintro g ⟨hgH, hgA⟩
    have hmem : g ∈ (calhounSubgroup m n r m₁ n₁ s : Set (ZMGroup m n r)) := hgH
    rw [coe_calhounSubgroup_eq_biUnion h ht, Set.mem_iUnion₂] at hmem
    obtain ⟨k, hk_mem, w, hwA₁, rfl⟩ := hmem
    rw [Finset.mem_Icc] at hk_mem
    have hwA : w ∈ Subgroup.zpowers (a m n r) :=
      (Subgroup.zpowers_le.mpr (pow_mem (Subgroup.mem_zpowers _) m₁)) hwA₁
    have hαk_A : (alpha m n r n₁ s) ^ k ∈ Subgroup.zpowers (a m n r) := by
      have := (Subgroup.zpowers (a m n r)).mul_mem hgA ((Subgroup.zpowers (a m n r)).inv_mem hwA)
      rwa [mul_inv_cancel_right] at this
    rw [← ker_actExpHom h.pos_m h.pos_n h.2.2.2.2.2, MonoidHom.mem_ker, map_pow,
      actExpHom_alpha, ← ofAdd_nsmul, nsmul_eq_mul] at hαk_A
    have hkn₁_zero : ((k * n₁ : ℕ) : ZMod n) = 0 := by
      simpa using Multiplicative.ofAdd.injective hαk_A
    have hn_dvd : n ∣ k * n₁ := (ZMod.natCast_eq_zero_iff (k * n₁) n).mp hkn₁_zero
    have hn₁ : n₁ ∣ n := (mem_calhounSet_iff.mp ht).2.1
    have hn₁_pos : 0 < n₁ := Nat.pos_of_dvd_of_pos hn₁ h.pos_n
    have hq_dvd_k : n / n₁ ∣ k := by
      rw [← Nat.div_mul_cancel hn₁] at hn_dvd
      exact (Nat.mul_dvd_mul_iff_right hn₁_pos).mp hn_dvd
    have hk_eq : k = n / n₁ := Nat.le_antisymm hk_mem.2 (Nat.le_of_dvd hk_mem.1 hq_dvd_k)
    rw [hk_eq]
    exact mul_mem (alpha_pow_div_mem_zpowers_a_pow h ht) hwA₁
  · exact Subgroup.zpowers_le.mpr (Subgroup.subset_closure (Set.mem_insert _ _))
  · exact Subgroup.zpowers_le.mpr (pow_mem (Subgroup.mem_zpowers _) m₁)

/-- For `(m₁, n₁, s) ∈ calhounSet m n r`, `m₁ * n₁ ∣ m * n`. -/
theorem mul_dvd_mul_of_mem_calhounSet {m n r m₁ n₁ s : ℕ}
    (ht : (m₁, n₁, s) ∈ calhounSet m n r) : m₁ * n₁ ∣ m * n :=
  mul_dvd_mul ht.1 ht.2.1

/-- Image of `calhounSubgroup m n r m₁ n₁ s` under `actExpHom m n r`. -/
theorem map_actExpHom_calhounSubgroup (m n r m₁ n₁ s : ℕ) :
    (calhounSubgroup m n r m₁ n₁ s).map (actExpHom m n r) =
      Subgroup.zpowers (Multiplicative.ofAdd (n₁ : ZMod n)) := by
  rw [calhounSubgroup_def, MonoidHom.map_closure]
  refine le_antisymm ((Subgroup.closure_le (K := Subgroup.zpowers
    (Multiplicative.ofAdd (n₁ : ZMod n)))).mpr ?_) (Subgroup.zpowers_le.mpr ?_)
  · rintro _ ⟨z, (rfl | rfl), rfl⟩ <;> simp [Subgroup.mem_zpowers]
  · exact Subgroup.subset_closure ⟨alpha m n r n₁ s, by simp, actExpHom_alpha m n r n₁ s⟩

/-- Product-quotient identity `m * n / (m₁ * n₁) = (m / m₁) * (n / n₁)` for divisors `m₁ ∣ m`
and `n₁ ∣ n`. -/
theorem div_mul_div_eq_mul_div_mul {m n m₁ n₁ : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hm₁ : m₁ ∣ m) (hn₁ : n₁ ∣ n) :
    m * n / (m₁ * n₁) = (m / m₁) * (n / n₁) := by
  have hm₁_pos : 0 < m₁ := Nat.pos_of_dvd_of_pos hm₁ hm
  have hn₁_pos : 0 < n₁ := Nat.pos_of_dvd_of_pos hn₁ hn
  have hp : ((m / m₁) * (n / n₁)) * (m₁ * n₁) = m * n := by
    calc ((m / m₁) * (n / n₁)) * (m₁ * n₁) = ((m / m₁) * m₁) * ((n / n₁) * n₁) := by ring
      _ = m * n := by rw [Nat.div_mul_cancel hm₁, Nat.div_mul_cancel hn₁]
  rw [← hp, Nat.mul_div_cancel _ (Nat.mul_pos hm₁_pos hn₁_pos)]

/-- **Cardinality of $H_{(m_1, n_1, s)}$**: under `ValidParams m n r`, for every
`(m₁, n₁, s) ∈ calhounSet m n r`,
$$|H_{(m_1, n_1, s)}| = \frac{m n}{m_1 n_1}.$$ -/
theorem natCard_calhounSubgroup {m n r m₁ n₁ s : ℕ} (h : ValidParams m n r)
    (ht : (m₁, n₁, s) ∈ calhounSet m n r) :
    Nat.card (calhounSubgroup m n r m₁ n₁ s) = m * n / (m₁ * n₁) := by
  have := h.finite
  obtain ⟨hm₁, hn₁, -, -⟩ := mem_calhounSet_iff.mp ht
  dsimp only at hm₁ hn₁
  let H := calhounSubgroup m n r m₁ n₁ s
  let A₁ := Subgroup.zpowers ((a m n r) ^ m₁)
  let ψ : H →* Multiplicative (ZMod n) := (actExpHom m n r).comp H.subtype
  have hker_eq : ψ.ker = A₁.subgroupOf H := by
    ext x
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype, ← MonoidHom.mem_ker,
      ker_actExpHom h.pos_m h.pos_n h.2.2.2.2.2, Subgroup.mem_subgroupOf]
    dsimp only [A₁]; rw [← calhounSubgroup_inf_zpowers_a h ht]
    exact ⟨fun hxA ↦ ⟨x.2, hxA⟩, fun ⟨_, hxA⟩ ↦ hxA⟩
  have hA₁_le : A₁ ≤ H := Subgroup.zpowers_le.mpr (Subgroup.subset_closure (Set.mem_insert _ _))
  have hcard_ker : Nat.card ψ.ker = m / m₁ := by
    rw [hker_eq, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hA₁_le).toEquiv, Nat.card_zpowers,
      orderOf_pow, orderOf_a_of_modEq h.pos_m h.pos_n h.2.2.2.2.2, Nat.gcd_eq_right hm₁]
  have hrange_eq : ψ.range = Subgroup.zpowers (Multiplicative.ofAdd (n₁ : ZMod n)) := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
    exact map_actExpHom_calhounSubgroup m n r m₁ n₁ s
  have hcard_range : Nat.card ψ.range = n / n₁ := by
    have : NeZero n := ⟨h.pos_n.ne'⟩
    rw [hrange_eq, Nat.card_zpowers]
    change addOrderOf (n₁ : ZMod n) = n / n₁
    rw [ZMod.addOrderOf_coe n₁ h.pos_n.ne', Nat.gcd_eq_right hn₁]
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup ψ.ker,
    Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ).toEquiv, hcard_range, hcard_ker,
    div_mul_div_eq_mul_div_mul h.pos_m h.pos_n hm₁ hn₁, mul_comm]

/-- Injectivity of Calhoun's subgroup map on `calhounSet m n r`. -/
theorem calhounSubgroup_injective {m n r : ℕ} (h : ValidParams m n r) :
    Function.Injective (fun t : calhounSet m n r ↦ calhounSubgroup m n r t.1.1 t.1.2.1 t.1.2.2) :=
  by
    have := h.finite
    rintro ⟨⟨m₁, n₁, s₁⟩, ht₁⟩ ⟨⟨m₂, n₂, s₂⟩, ht₂⟩ heq
    dsimp only at heq
    obtain ⟨hm₁, hn₁, hs₁, -⟩ := mem_calhounSet_iff.mp ht₁
    obtain ⟨hm₂, hn₂, hs₂, -⟩ := mem_calhounSet_iff.mp ht₂
    dsimp only at hm₁ hn₁ hs₁ hm₂ hn₂ hs₂
    have hinf : Subgroup.zpowers ((a m n r) ^ m₁) = Subgroup.zpowers ((a m n r) ^ m₂) := by
      rw [← calhounSubgroup_inf_zpowers_a h ht₁, ← calhounSubgroup_inf_zpowers_a h ht₂, heq]
    have hdiv_m : m / m₁ = m / m₂ := by
      have hcard := congrArg (fun S : Subgroup (ZMGroup m n r) ↦ Nat.card S) hinf
      simpa only [Nat.card_zpowers, orderOf_pow, orderOf_a_of_modEq h.pos_m h.pos_n h.2.2.2.2.2,
        Nat.gcd_eq_right hm₁, Nat.gcd_eq_right hm₂] using hcard
    have hm₁_eq : m₁ = m₂ := by
      have hq_pos : 0 < m / m₁ :=
        Nat.div_pos (Nat.le_of_dvd h.pos_m hm₁) (Nat.pos_of_dvd_of_pos hm₁ h.pos_m)
      have hmul : (m / m₁) * m₁ = (m / m₁) * m₂ := by
        rw [Nat.div_mul_cancel hm₁, hdiv_m, Nat.div_mul_cancel hm₂]
      exact Nat.eq_of_mul_eq_mul_left hq_pos hmul
    subst hm₁_eq
    have hcard_H : Nat.card (calhounSubgroup m n r m₁ n₁ s₁) =
        Nat.card (calhounSubgroup m n r m₁ n₂ s₂) :=
      congrArg (fun S : Subgroup (ZMGroup m n r) ↦ Nat.card S) heq
    rw [natCard_calhounSubgroup h ht₁, natCard_calhounSubgroup h ht₂,
      div_mul_div_eq_mul_div_mul h.pos_m h.pos_n hm₁ hn₁,
      div_mul_div_eq_mul_div_mul h.pos_m h.pos_n hm₁ hn₂] at hcard_H
    have hqm_pos : 0 < m / m₁ :=
      Nat.div_pos (Nat.le_of_dvd h.pos_m hm₁) (Nat.pos_of_dvd_of_pos hm₁ h.pos_m)
    have hdiv_n : n / n₁ = n / n₂ := Nat.eq_of_mul_eq_mul_left hqm_pos hcard_H
    have hn₁_eq : n₁ = n₂ := by
      have hqn_pos : 0 < n / n₁ :=
        Nat.div_pos (Nat.le_of_dvd h.pos_n hn₁) (Nat.pos_of_dvd_of_pos hn₁ h.pos_n)
      have hmul : (n / n₁) * n₁ = (n / n₁) * n₂ := by
        rw [Nat.div_mul_cancel hn₁, hdiv_n, Nat.div_mul_cancel hn₂]
      exact Nat.eq_of_mul_eq_mul_left hqn_pos hmul
    subst hn₁_eq
    have hα_mem : alpha m n r n₁ s₁ ∈ (calhounSubgroup m n r m₁ n₁ s₂ : Set (ZMGroup m n r)) := by
      rw [← heq]
      exact Subgroup.subset_closure (by simp)
    rw [coe_calhounSubgroup_eq_biUnion h ht₂, Set.mem_iUnion₂] at hα_mem
    obtain ⟨k, hk_mem, w, hw, hkw⟩ := hα_mem
    rw [Finset.mem_Icc] at hk_mem
    have hk1 : k = 1 := by
      rcases eq_or_lt_of_le hk_mem.1 with hk1 | hk_gt1
      · exact hk1.symm
      · exfalso
        have hexp := congrArg (actExpHom m n r) hkw
        have hw_ker : actExpHom m n r w = 1 := by
          rw [← MonoidHom.mem_ker, ker_actExpHom h.pos_m h.pos_n h.2.2.2.2.2]
          exact (Subgroup.zpowers_le.mpr (pow_mem (Subgroup.mem_zpowers _) m₁)) hw
        rw [map_mul, map_pow, actExpHom_alpha, hw_ker, mul_one, actExpHom_alpha,
          ← ofAdd_nsmul, nsmul_eq_mul] at hexp
        have hzmod : ((k * n₁ : ℕ) : ZMod n) = (n₁ : ZMod n) := by
          simpa using Multiplicative.ofAdd.injective hexp
        have hmod : k * n₁ ≡ 1 * n₁ [MOD n] := by
          simpa using (ZMod.natCast_eq_natCast_iff (k * n₁) n₁ n).mp hzmod
        have hdvd_sub : n ∣ k * n₁ - 1 * n₁ :=
          (Nat.modEq_iff_dvd' (Nat.mul_le_mul_right n₁ hk_mem.1)).mp hmod.symm
        rw [← Nat.sub_mul, ← Nat.div_mul_cancel hn₁] at hdvd_sub
        have hq_dvd : n / n₁ ∣ k - 1 :=
          (Nat.mul_dvd_mul_iff_right (Nat.pos_of_dvd_of_pos hn₁ h.pos_n)).mp hdvd_sub
        have hle : n / n₁ ≤ k - 1 := Nat.le_of_dvd (by omega) hq_dvd
        have := hk_mem.2
        omega
    subst hk1
    dsimp only at hkw
    rw [pow_one, alpha_def, alpha_def, mul_assoc] at hkw
    have ha_eq : (a m n r) ^ s₂ * w = (a m n r) ^ s₁ := mul_left_cancel hkw
    obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hw
    have hzpow_eq : (a m n r) ^ ((s₂ : ℤ) + (m₁ : ℤ) * z) = (a m n r) ^ (s₁ : ℤ) := by
      rw [zpow_add, zpow_natCast, zpow_natCast, zpow_mul, zpow_natCast, ha_eq]
    have hord_a : orderOf (a m n r) = m := orderOf_a_of_modEq h.pos_m h.pos_n h.2.2.2.2.2
    have hmod_m : (s₂ : ℤ) + (m₁ : ℤ) * z ≡ (s₁ : ℤ) [ZMOD (m : ℤ)] := by
      rwa [← hord_a, ← zpow_eq_zpow_iff_modEq]
    obtain ⟨c, hc⟩ := hmod_m.symm.dvd
    obtain ⟨d, rfl⟩ := hm₁
    have hm₁_dvd_diff : (m₁ : ℤ) ∣ (s₂ : ℤ) - (s₁ : ℤ) :=
      ⟨d * c - z, by push_cast at hc ⊢; linear_combination hc⟩
    have hs_eq : s₁ = s₂ := by
      obtain ⟨t, ht_eq⟩ := hm₁_dvd_diff
      rcases eq_or_ne t 0 with rfl | ht0
      · omega
      · exfalso
        rcases lt_or_gt_of_ne ht0 with hneg | hpos
        · have : (s₂ : ℤ) - (s₁ : ℤ) ≤ -(m₁ : ℤ) := by nlinarith
          omega
        · have : (m₁ : ℤ) ≤ (s₂ : ℤ) - (s₁ : ℤ) := by nlinarith
          omega
    subst hs_eq
    rfl

/-- Surjectivity of Calhoun's subgroup map onto `Subgroup (ZMGroup m n r)`. -/
theorem calhounSubgroup_surjective {m n r : ℕ} (h : ValidParams m n r) :
    Function.Surjective (fun t : calhounSet m n r ↦ calhounSubgroup m n r t.1.1 t.1.2.1 t.1.2.2) :=
  by
    have := h.finite
    intro K
    let A := Subgroup.zpowers (a m n r)
    have hKA_dvd : Nat.card ↥(K ⊓ A) ∣ m := by
      have hd := Subgroup.card_dvd_of_le (inf_le_right : K ⊓ A ≤ A)
      rwa [natCard_zpowers_a h.pos_m h.pos_n h.2.2.2.2.2] at hd
    let m₁ : ℕ := m / Nat.card ↥(K ⊓ A)
    have hm₁_dvd : m₁ ∣ m := Nat.div_dvd_of_dvd hKA_dvd
    have hm₁_pos : 0 < m₁ := Nat.pos_of_dvd_of_pos hm₁_dvd h.pos_m
    have hdiv_m₁ : m / m₁ = Nat.card ↥(K ⊓ A) := Nat.div_div_self hKA_dvd h.pos_m.ne'
    let A₁ := Subgroup.zpowers ((a m n r) ^ m₁)
    have hKA_eq : K ⊓ A = A₁ := by
      have hA_cyc : IsCyclic A := inferInstance
      have hA₁_le : A₁ ≤ A := Subgroup.zpowers_le.mpr (pow_mem (Subgroup.mem_zpowers _) m₁)
      have hcard_eq : Nat.card ((K ⊓ A).subgroupOf A) = Nat.card (A₁.subgroupOf A) := by
        rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_right).toEquiv,
          Nat.card_congr (Subgroup.subgroupOfEquivOfLe hA₁_le).toEquiv,
          Nat.card_zpowers, orderOf_pow, orderOf_a_of_modEq h.pos_m h.pos_n h.2.2.2.2.2,
          Nat.gcd_eq_right hm₁_dvd, hdiv_m₁]
      have hsub_eq : (K ⊓ A).subgroupOf A = A₁.subgroupOf A :=
        IsCyclic.subgroup_eq_iff_card_eq.mpr hcard_eq
      have hmap := congrArg (Subgroup.map A.subtype) hsub_eq
      rwa [Subgroup.map_subgroupOf_eq_of_le inf_le_right,
        Subgroup.map_subgroupOf_eq_of_le hA₁_le] at hmap
    let M := K.map (actExpHom m n r)
    have hM_dvd : Nat.card M ∣ n := by
      have hd := Subgroup.card_subgroup_dvd_card M
      rwa [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at hd
    let n₁ : ℕ := n / Nat.card M
    have hn₁_dvd : n₁ ∣ n := Nat.div_dvd_of_dvd hM_dvd
    have hdiv_n₁ : n / n₁ = Nat.card M := Nat.div_div_self hM_dvd h.pos_n.ne'
    have hM_eq : M = Subgroup.zpowers (Multiplicative.ofAdd (n₁ : ZMod n)) := by
      have : NeZero n := ⟨h.pos_n.ne'⟩
      refine IsCyclic.subgroup_eq_iff_card_eq.mpr ?_
      rw [Nat.card_zpowers]
      change Nat.card M = addOrderOf (n₁ : ZMod n)
      rw [ZMod.addOrderOf_coe n₁ h.pos_n.ne', Nat.gcd_eq_right hn₁_dvd, hdiv_n₁]
    have hmem_M : Multiplicative.ofAdd (n₁ : ZMod n) ∈ M := by
      rw [hM_eq]; exact Subgroup.mem_zpowers _
    obtain ⟨g₀, hg₀K, hg₀_exp⟩ := hmem_M
    have hg₀_form : ((b m n r) ^ n₁)⁻¹ * g₀ ∈ A := by
      dsimp only [A]
      rw [← ker_actExpHom h.pos_m h.pos_n h.2.2.2.2.2, MonoidHom.mem_ker, map_mul, map_inv,
        map_pow, actExpHom_b, hg₀_exp, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, inv_mul_cancel]
    obtain ⟨z₀, hz₀⟩ := Subgroup.mem_zpowers_iff.mp hg₀_form
    have hg₀_eq : g₀ = (b m n r) ^ n₁ * (a m n r) ^ z₀ := by
      calc g₀ = (b m n r) ^ n₁ * (((b m n r) ^ n₁)⁻¹ * g₀) := by group
        _ = (b m n r) ^ n₁ * (a m n r) ^ z₀ := by rw [← hz₀]
    let s : ℕ := (z₀ % (m₁ : ℤ)).toNat
    have hm₁_int_pos : (0 : ℤ) < (m₁ : ℤ) := by exact_mod_cast hm₁_pos
    have hs_nonneg : 0 ≤ z₀ % (m₁ : ℤ) := Int.emod_nonneg z₀ hm₁_int_pos.ne'
    have hs_cast : (s : ℤ) = z₀ % (m₁ : ℤ) := Int.toNat_of_nonneg hs_nonneg
    have hs_lt : s < m₁ := by
      have hlt : z₀ % (m₁ : ℤ) < (m₁ : ℤ) := Int.emod_lt_of_pos z₀ hm₁_int_pos
      exact_mod_cast hs_cast ▸ hlt
    have ha_m₁_K : (a m n r) ^ m₁ ∈ K := by
      have hm : (a m n r) ^ m₁ ∈ A₁ := Subgroup.mem_zpowers _
      rw [← hKA_eq] at hm
      exact hm.1
    have hα_K : alpha m n r n₁ s ∈ K := by
      let q₀ : ℤ := z₀ / (m₁ : ℤ)
      have hz₀_decomp : z₀ = (s : ℤ) + (m₁ : ℤ) * q₀ := by
        dsimp only [q₀]
        rw [hs_cast, add_comm]
        exact (Int.mul_ediv_add_emod z₀ (m₁ : ℤ)).symm
      have hg₀_eq' : g₀ = alpha m n r n₁ s * ((a m n r) ^ m₁) ^ q₀ := by
        rw [hg₀_eq, hz₀_decomp, zpow_add, zpow_natCast, zpow_mul, zpow_natCast, alpha_def,
          mul_assoc]
      have hmul_inv : g₀ * (((a m n r) ^ m₁) ^ q₀)⁻¹ ∈ K :=
        mul_mem hg₀K (inv_mem (zpow_mem ha_m₁_K _))
      rwa [hg₀_eq', mul_inv_cancel_right] at hmul_inv
    have ht : (m₁, n₁, s) ∈ calhounSet m n r := by
      refine ⟨hm₁_dvd, hn₁_dvd, hs_lt, ?_⟩
      let G := (r ^ n - 1) / (r ^ n₁ - 1)
      have hpow_K : (alpha m n r n₁ s) ^ (n / n₁) ∈ K := pow_mem hα_K (n / n₁)
      rw [alpha_pow, Nat.div_mul_cancel hn₁_dvd, b_pow_self, one_mul,
        ← pow_sub_one_div_eq_geomSum h.2.1 hn₁_dvd h.two_le_r] at hpow_K
      have hpow_KA : (a m n r) ^ (s * G) ∈ K ⊓ A :=
        ⟨hpow_K, pow_mem (Subgroup.mem_zpowers _) _⟩
      rw [hKA_eq] at hpow_KA
      obtain ⟨w, hw⟩ := Subgroup.mem_zpowers_iff.mp hpow_KA
      have hord_a : orderOf (a m n r) = m := orderOf_a_of_modEq h.pos_m h.pos_n h.2.2.2.2.2
      have hzpow_eq : (a m n r) ^ ((m₁ : ℤ) * w) = (a m n r) ^ ((s * G : ℕ) : ℤ) := by
        rw [zpow_mul, zpow_natCast, zpow_natCast]
        exact hw
      have hmod_m : (m₁ : ℤ) * w ≡ ((s * G : ℕ) : ℤ) [ZMOD (m : ℤ)] := by
        rwa [← hord_a, ← zpow_eq_zpow_iff_modEq]
      obtain ⟨c, hc⟩ := hmod_m.dvd
      obtain ⟨d, hd⟩ := hm₁_dvd
      have hdvd_int : (m₁ : ℤ) ∣ ((s * G : ℕ) : ℤ) :=
        ⟨w + d * c, by
          have hd' : (m : ℤ) = (m₁ : ℤ) * (d : ℤ) := by exact_mod_cast hd
          linear_combination hc + c * hd'⟩
      exact Int.natCast_dvd_natCast.mp hdvd_int
    have hle : calhounSubgroup m n r m₁ n₁ s ≤ K := by
      rw [calhounSubgroup_def, Subgroup.closure_le]
      rintro g (rfl | rfl)
      · exact ha_m₁_K
      · exact hα_K
    refine ⟨⟨(m₁, n₁, s), ht⟩, le_antisymm hle ?_⟩
    dsimp only
    let ψK : K →* Multiplicative (ZMod n) := (actExpHom m n r).comp K.subtype
    have hker_ψK : ψK.ker = (K ⊓ A).subgroupOf K := by
      ext x
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype, ← MonoidHom.mem_ker,
        ker_actExpHom h.pos_m h.pos_n h.2.2.2.2.2, Subgroup.mem_subgroupOf]
      exact ⟨fun hxA ↦ ⟨x.2, hxA⟩, fun ⟨_, hxA⟩ ↦ hxA⟩
    have hrange_ψK : ψK.range = M := by
      rw [MonoidHom.range_comp, Subgroup.range_subtype]
    have hcard_K : Nat.card K = Nat.card (calhounSubgroup m n r m₁ n₁ s) := by
      rw [Subgroup.card_eq_card_quotient_mul_card_subgroup ψK.ker,
        Nat.card_congr (QuotientGroup.quotientKerEquivRange ψK).toEquiv,
        hrange_ψK, hker_ψK,
        Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv,
        ← hdiv_n₁, ← hdiv_m₁, natCard_calhounSubgroup h ht,
        div_mul_div_eq_mul_div_mul h.pos_m h.pos_n hm₁_dvd hn₁_dvd, mul_comm]
    exact (Subgroup.eq_of_le_of_card_ge hle hcard_K.le).symm.le

/-- **Calhoun's Subgroup Lattice Bijection** (Calhoun 1987): under `ValidParams m n r`, the map
$(m_1, n_1, s) \mapsto H_{(m_1, n_1, s)}$ is a bijection from `calhounSet m n r` onto
`Subgroup (ZMGroup m n r)`. -/
noncomputable def calhounEquiv {m n r : ℕ} (h : ValidParams m n r) :
    calhounSet m n r ≃ Subgroup (ZMGroup m n r) :=
  Equiv.ofBijective
    (fun t ↦ calhounSubgroup m n r t.1.1 t.1.2.1 t.1.2.2)
    ⟨calhounSubgroup_injective h, calhounSubgroup_surjective h⟩

/-- Forward evaluation of `ZMGroup.calhounEquiv`. -/
@[simp, grind =]
theorem calhounEquiv_apply {m n r : ℕ} (h : ValidParams m n r) (t : calhounSet m n r) :
    calhounEquiv h t = calhounSubgroup m n r t.1.1 t.1.2.1 t.1.2.2 := by
  unfold calhounEquiv
  exact Equiv.ofBijective_apply _ _ t

end CalhounBijection

end ZMGroup

end Papers.arxiv_2412_08782

end
