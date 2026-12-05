module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fawaz Aseeri and Julian Kaspczyk, "The
   conjugacy diameters of non-abelian finite $p$-groups with cyclic maximal subgroups",
   arXiv:2401.09645 (v1), https://arxiv.org/abs/2401.09645. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.GeometricGroupTheory.ConjugacyDiameter
public import Papers.arxiv_2401_09645.Defs
public import Papers.arxiv_2401_09645.ModularGenerators
public import Papers.arxiv_2401_09645.ModularStructure

/-!
# Conjugacy Diameters of Modular $p$-Groups

Formalization of the Section 5 word-length upper bounds, normal-form lower bounds, and the main
conjugacy diameter formula for modular $p$-groups $M_n(p) = \mathrm{ModularGroupOfOrderPrimePow}\
p\ n$ ($p$ prime, $n \ge 4$ if $p = 2$, $n \ge 3$ if $p$ is odd) from Sections 1.2 and 5 of
Aseeri--Kaspczyk (`arXiv:2401.09645v1`), inside `namespace Papers.«arxiv-2401.09645».Modular`.

## Main declarations

- `Papers.«arxiv-2401.09645».Modular.conjLength_le_of_mem_zpowers_two`,
  `Papers.«arxiv-2401.09645».Modular.conjLength_le_of_mem_zpowers_odd`,
  `Papers.«arxiv-2401.09645».Modular.conjLength_le_of_mem_zpowers_three`,
  `Papers.«arxiv-2401.09645».Modular.conjLength_le_of_notMem_zpowers_two`,
  `Papers.«arxiv-2401.09645».Modular.conjLength_le_of_notMem_zpowers_odd`,
  `Papers.«arxiv-2401.09645».Modular.conjLength_le_of_notMem_zpowers_three`.
- `Papers.«arxiv-2401.09645».Modular.exists_zpow_mul_pow_of_prod_mem`,
  `Papers.«arxiv-2401.09645».Modular.two_pow_add_one_le_conjDiamSet_pair`,
  `Papers.«arxiv-2401.09645».Modular.odd_le_conjDiamSet_pair`.
- `Papers.«arxiv-2401.09645».Modular.conjugacyDiameter_eq`,
  `Papers.«arxiv-2401.09645».Modular.conjugacyDiameter_two_eq`,
  `Papers.«arxiv-2401.09645».Modular.conjugacyDiameter_odd_eq`,
  `Papers.«arxiv-2401.09645».Modular.conjugacyDiameter_eq_of_mulEquiv`,
  `Papers.«arxiv-2401.09645».Modular.conjugacyDiameter_two_four`,
  `Papers.«arxiv-2401.09645».Modular.conjugacyDiameter_three_three`.

## Source correspondence

Corresponds to `main.tex`:
- Section 1.2 `\label{Result3}` — `Modular.conjugacyDiameter_eq`,
  `Modular.conjugacyDiameter_two_eq`, `Modular.conjugacyDiameter_odd_eq`,
  `Modular.conjugacyDiameter_eq_of_mulEquiv`.
- Section 5 (`\label{namewithoutdate}`, `\label{27oct2023}`, `\label{30635}`, `\label{3oxt23}`,
  `\label{equlaityresu}`).
-/

public section

namespace Papers.arxiv_2401_09645

open scoped Pointwise

namespace Modular

open ModularMaximalCyclicGroup

/-! ### 2. Section 5 Word-Length Bounds, Normal Form, and Lower Bounds -/

section Section5UpperBounds

private lemma z_pow_mul_a_mem_conjSymm {p n : ℕ} (hp : p.Prime)
    (hn : (p = 2 ∧ 4 ≤ n) ∨ (Odd p ∧ 3 ≤ n)) {a b : ModularGroupOfOrderPrimePow p n}
    (hab : IsModularStdGenPair p n a b) (l j m : ℕ) (hm : m < p) :
    (a ^ (p ^ (n - 2))) ^ m * a ∈
      Group.conjSymm ({a, a ^ l * b ^ j} : Set (ModularGroupOfOrderPrimePow p n)) := by
  obtain ⟨g, hg⟩ := (isConj_iff_exists_inv_mul_mul a _).mp (by
    change _ ∈ {w | IsConj a w}; rw [setOf_isConj_a hp hn hab]; exact ⟨m, hm, rfl⟩)
  exact ⟨g, a, Or.inl (by simp), hg.symm⟩

private lemma z_pow_mul_a_inv_mem_conjSymm {p n : ℕ} (hp : p.Prime)
    (hn : (p = 2 ∧ 4 ≤ n) ∨ (Odd p ∧ 3 ≤ n)) {a b : ModularGroupOfOrderPrimePow p n}
    (hab : IsModularStdGenPair p n a b) (l j m : ℕ) (hm : m < p) :
    (a ^ (p ^ (n - 2))) ^ m * a⁻¹ ∈
      Group.conjSymm ({a, a ^ l * b ^ j} : Set (ModularGroupOfOrderPrimePow p n)) := by
  obtain ⟨g, hg⟩ := (isConj_iff_exists_inv_mul_mul a⁻¹ _).mp (by
    change _ ∈ {w | IsConj a⁻¹ w}; rw [setOf_isConj_a_inv hp hn hab]; exact ⟨m, hm, rfl⟩)
  exact ⟨g, a⁻¹, Or.inr (by simp), hg.symm⟩

private lemma z_pow_mul_ab_mem_conjSymm {p n : ℕ} (hp : p.Prime)
    (hn : (p = 2 ∧ 4 ≤ n) ∨ (Odd p ∧ 3 ≤ n)) {a b : ModularGroupOfOrderPrimePow p n}
    (hab : IsModularStdGenPair p n a b) (l : ℕ) {j : ℕ} (hj0 : 0 < j)
    (hjp : j < p) (m : ℕ) (hm : m < p) :
    (a ^ (p ^ (n - 2))) ^ m * a ^ l * b ^ j ∈
      Group.conjSymm ({a, a ^ l * b ^ j} : Set (ModularGroupOfOrderPrimePow p n)) := by
  obtain ⟨g, hg⟩ := (isConj_iff_exists_inv_mul_mul (a ^ l * b ^ j) _).mp (by
    change _ ∈ {w | IsConj (a ^ l * b ^ j) w}
    rw [setOf_isConj_pow_mul_pow hp hn hab l hj0 hjp]; exact ⟨m, hm, rfl⟩)
  exact ⟨g, a ^ l * b ^ j, Or.inl (by simp), hg.symm⟩

private lemma z_pow_mul_ab_inv_mem_conjSymm {p n : ℕ} (hp : p.Prime)
    (hn : (p = 2 ∧ 4 ≤ n) ∨ (Odd p ∧ 3 ≤ n)) {a b : ModularGroupOfOrderPrimePow p n}
    (hab : IsModularStdGenPair p n a b) (l : ℕ) {j : ℕ} (hj0 : 0 < j)
    (hjp : j < p) (m : ℕ) (hm : m < p) :
    (a ^ (p ^ (n - 2))) ^ m * (a ^ l)⁻¹ * (b ^ j)⁻¹ ∈
      Group.conjSymm ({a, a ^ l * b ^ j} : Set (ModularGroupOfOrderPrimePow p n)) := by
  obtain ⟨g, hg⟩ := (isConj_iff_exists_inv_mul_mul (a ^ l * b ^ j)⁻¹ _).mp (by
    change _ ∈ {w | IsConj (a ^ l * b ^ j)⁻¹ w}
    rw [setOf_isConj_pow_mul_pow_inv hp hn hab l hj0 hjp]; exact ⟨m, hm, rfl⟩)
  exact ⟨g, (a ^ l * b ^ j)⁻¹, Or.inr (by simp), hg.symm⟩

private lemma conjLength_pow_le {G : Type*} [Group G] {S : Set G}
    (hS : Group.NormallyGenerates S) (x : G) (k : ℕ) :
    Group.conjLength S (x ^ k) ≤ k * Group.conjLength S x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Nat.add_mul, one_mul]
                 exact (Group.conjLength_mul_le hS _ _).trans (Nat.add_le_add ih le_rfl)

private lemma conjBall_pow_mem_of_mem_conjSymm {G : Type*} [Group G] {S : Set G}
    {x : G} (hx : x ∈ Group.conjSymm S) (k : ℕ) : x ^ k ∈ Group.conjBall S k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← Group.conjBall_mul_conjBall S k 1]
                 exact Set.mul_mem_mul ih (Group.conjSymm_subset_conjBall_one S hx)

private lemma conjLength_pow_a_le_max {p n : ℕ} (hp : p.Prime)
    (hn : (p = 2 ∧ 4 ≤ n) ∨ (Odd p ∧ 3 ≤ n))
    {a b : ModularGroupOfOrderPrimePow p n} (hab : IsModularStdGenPair p n a b)
    {l j : ℕ} (hj0 : 0 < j) (hjp : j < p)
    {g : ModularGroupOfOrderPrimePow p n} (hg : g ∈ Subgroup.zpowers a) :
    Group.conjLength ({a, a ^ l * b ^ j} : Set (ModularGroupOfOrderPrimePow p n)) g ≤
      max 2 (p ^ (n - 2) / 2) := by
  have hn3 : 3 ≤ n := three_le_of_valid hn
  obtain ⟨r, hr, rfl⟩ := exists_lt_pow_of_mem_zpowers hp hab hg
  let S : Set (ModularGroupOfOrderPrimePow p n) := {a, a ^ l * b ^ j}; let z := a ^ (p ^ (n - 2))
  have hz_ord : orderOf z = p := orderOf_z_eq_prime hp hn3 hab
  have hz_center := pow_prime_pow_sub_two_mem_center hp hn hab
  have hS_gen := (pair_mem_normalGenSetsBounded_two hp hn hab l hj0 hjp).2.2
  have ha_symm : a ∈ Group.conjSymm S := Group.mem_conjSymm_of_mem (by simp [S])
  have hainv_symm : a⁻¹ ∈ Group.conjSymm S := Group.inv_mem_conjSymm_of_mem (by simp [S])
  by_cases hdvd : p ^ (n - 2) ∣ r
  · obtain ⟨s, hs⟩ := hdvd
    have hs_lt : s < p := (Nat.mul_lt_mul_left (pow_pos hp.pos _)).mp
      (by rw [← hs, ← pow_succ, show n - 2 + 1 = n - 1 by omega]; exact hr)
    have hcomm := Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ hz_center s) a⁻¹
    have har : a ^ r = a⁻¹ * (z ^ s * a) := by
      rw [hs, show a ^ (p ^ (n - 2) * s) = z ^ s by rw [pow_mul], ← mul_assoc, hcomm,
        mul_assoc, inv_mul_cancel, mul_one]
    have h2 : Group.conjLength S (a ^ r) ≤ 2 := by
      rw [Group.conjLength_le_iff hS_gen _ 2, har, ← Group.conjBall_mul_conjBall S 1 1]
      exact Set.mul_mem_mul (Group.conjSymm_subset_conjBall_one S hainv_symm)
        (Group.conjSymm_subset_conjBall_one S (z_pow_mul_a_mem_conjSymm hp hn hab l j s hs_lt))
    exact h2.trans (le_max_left _ _)
  · let q := r / p ^ (n - 2); let rem := r % p ^ (n - 2)
    have hq_lt : q < p := by
      rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos _), ← pow_succ', show n - 2 + 1 = n - 1 by omega]
      exact hr
    have hrem_pos : 0 < rem := Nat.pos_of_ne_zero fun h0 ↦ hdvd (Nat.dvd_of_mod_eq_zero h0)
    have hrem_lt : rem < p ^ (n - 2) := Nat.mod_lt r (pow_pos hp.pos _)
    have hr_decomp : r = q * p ^ (n - 2) + rem := by
      simpa only [mul_comm] using (Nat.div_add_mod r (p ^ (n - 2))).symm
    by_cases hle : rem ≤ p ^ (n - 2) / 2
    · have har : a ^ r = (z ^ q * a) * a ^ (rem - 1) := by
        calc a ^ r = a ^ (q * p ^ (n - 2) + (1 + (rem - 1))) := by
                rw [hr_decomp, Nat.add_sub_cancel' hrem_pos]
          _ = (z ^ q * a) * a ^ (rem - 1) := by
                rw [pow_add, show a ^ (q * p ^ (n - 2)) = z ^ q by rw [mul_comm q, pow_mul],
                  pow_add a 1 (rem - 1), pow_one]; group
      have hball : Group.conjBall S rem = Group.conjBall S 1 * Group.conjBall S (rem - 1) := by
        conv_lhs => rw [show rem = 1 + (rem - 1) by omega]
        exact (Group.conjBall_mul_conjBall S 1 (rem - 1)).symm
      exact ((Group.conjLength_le_iff hS_gen _ rem).mpr (by
        rw [har, hball]; exact Set.mul_mem_mul (Group.conjSymm_subset_conjBall_one S
          (z_pow_mul_a_mem_conjSymm hp hn hab l j q hq_lt))
          (conjBall_pow_mem_of_mem_conjSymm ha_symm (rem - 1)))).trans
        (hle.trans (le_max_right _ _))
    · let s' := p ^ (n - 2) - rem; let m' := (q + 1) % p
      have hs'_pos : 1 ≤ s' := by omega
      have hzm : z ^ (q + 1) = z ^ m' := by
        rw [pow_eq_pow_iff_modEq, hz_ord]; exact (Nat.mod_modEq (q + 1) p).symm
      have hsum : r + s' = (q + 1) * p ^ (n - 2) := by
        rw [hr_decomp]; dsimp only [s']; rw [add_assoc, Nat.add_sub_of_le hrem_lt.le, add_one_mul]
      have har : a ^ r = (z ^ m' * a⁻¹) * (a⁻¹) ^ (s' - 1) := by
        have h1 : a ^ r * a ^ s' = z ^ (q + 1) := by
          rw [← pow_add, hsum, mul_comm (q + 1), pow_mul]
        calc a ^ r = z ^ (q + 1) * (a ^ s')⁻¹ := eq_mul_inv_of_mul_eq h1
          _ = (z ^ m' * a⁻¹) * (a⁻¹) ^ (s' - 1) := by
                rw [hzm]; conv_lhs => rw [← Nat.sub_add_cancel hs'_pos, pow_succ a (s' - 1)]
                rw [mul_inv_rev, ← inv_pow, mul_assoc]
      have hball : Group.conjBall S s' = Group.conjBall S 1 * Group.conjBall S (s' - 1) := by
        conv_lhs => rw [show s' = 1 + (s' - 1) by omega]
        exact (Group.conjBall_mul_conjBall S 1 (s' - 1)).symm
      exact ((Group.conjLength_le_iff hS_gen _ s').mpr (by
        rw [har, hball]; exact Set.mul_mem_mul (Group.conjSymm_subset_conjBall_one S
          (z_pow_mul_a_inv_mem_conjSymm hp hn hab l j m' (Nat.mod_lt _ hp.pos)))
          (conjBall_pow_mem_of_mem_conjSymm hainv_symm (s' - 1)))).trans
        (Nat.le_trans (by dsimp only [s']; omega) (le_max_right 2 (p ^ (n - 2) / 2)))

/-- For $p = 2$, $n \ge 4$, $\ell \in \mathbb{N}$, $0 < j < 2$, and $g \in \langle a \rangle$,
$\|g\|_{\{a, a^\ell b^j\}} \le 2^{n - 3}$. -/
theorem conjLength_le_of_mem_zpowers_two {n : ℕ} (hn : 4 ≤ n)
    {a b : ModularGroupOfOrderPrimePow 2 n} (hab : IsModularStdGenPair 2 n a b)
    (l : ℕ) {j : ℕ} (hj0 : 0 < j) (hj2 : j < 2)
    {g : ModularGroupOfOrderPrimePow 2 n} (hg : g ∈ Subgroup.zpowers a) :
    Group.conjLength ({a, a ^ l * b ^ j} : Set (ModularGroupOfOrderPrimePow 2 n)) g ≤
      2 ^ (n - 3) := by
  refine (conjLength_pow_a_le_max Nat.prime_two (Or.inl ⟨rfl, hn⟩) hab hj0 hj2 hg).trans ?_
  have h2le := (pow_one 2).symm.trans_le (Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ n - 3))
  rw [show 2 ^ (n - 2) / 2 = 2 ^ (n - 3) by
    rw [show n - 2 = n - 3 + 1 by omega, pow_succ, Nat.mul_div_cancel _ (by decide)],
    max_eq_right h2le]

/-- For an odd prime $p$, $n \ge 3$ with $(p, n) \ne (3, 3)$, $\ell \in \mathbb{N}$, $0 < j < p$,
and $g \in \langle a \rangle$, $\|g\|_{\{a, a^\ell b^j\}} \le (p^{n - 2} - 1) / 2$. -/
theorem conjLength_le_of_mem_zpowers_odd {p n : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hn : 3 ≤ n) (hpn : (p, n) ≠ (3, 3))
    {a b : ModularGroupOfOrderPrimePow p n} (hab : IsModularStdGenPair p n a b)
    (l : ℕ) {j : ℕ} (hj0 : 0 < j) (hjp : j < p)
    {g : ModularGroupOfOrderPrimePow p n} (hg : g ∈ Subgroup.zpowers a) :
    Group.conjLength ({a, a ^ l * b ^ j} : Set (ModularGroupOfOrderPrimePow p n)) g ≤
      (p ^ (n - 2) - 1) / 2 := by
  refine (conjLength_pow_a_le_max hp (Or.inr ⟨hp_odd, hn⟩) hab hj0 hjp hg).trans ?_
  obtain ⟨k, hk⟩ := hp_odd.pow
  have h5 : 5 ≤ p ^ (n - 2) := by
    by_cases hp3 : p = 3
    · subst hp3; have hn4 : 4 ≤ n := by by_contra hlt; exact hpn (Prod.ext rfl (by omega))
      exact (by decide : 5 ≤ 3 ^ 2).trans (Nat.pow_le_pow_right (by decide) (by omega))
    · have hp5 : 5 ≤ p := by obtain ⟨m, rfl⟩ := hp_odd; have := hp.two_le; omega
      exact hp5.trans (Nat.le_self_pow (by omega) p)
  rw [hk]; exact max_le (by omega) (by omega)

/-- For $p = n = 3$, $\ell \in \mathbb{N}$, $0 < j < 3$, and $g \in \langle a \rangle$,
$\|g\|_{\{a, a^\ell b^j\}} \le 2$. -/
theorem conjLength_le_of_mem_zpowers_three
    {a b : ModularGroupOfOrderPrimePow 3 3} (hab : IsModularStdGenPair 3 3 a b)
    (l : ℕ) {j : ℕ} (hj0 : 0 < j) (hj3 : j < 3)
    {g : ModularGroupOfOrderPrimePow 3 3} (hg : g ∈ Subgroup.zpowers a) :
    Group.conjLength ({a, a ^ l * b ^ j} : Set (ModularGroupOfOrderPrimePow 3 3)) g ≤ 2 :=
  (conjLength_pow_a_le_max Nat.prime_three (Or.inr ⟨by decide, le_rfl⟩)
    hab hj0 hj3 hg).trans (by decide)

/-- For $p = 2$, $n \ge 4$, $\ell \in \mathbb{N}$, $0 < j < 2$, and $g \notin \langle a \rangle$,
$\|g\|_{\{a, a^\ell b^j\}} \le 2^{n - 3} + 1$. -/
theorem conjLength_le_of_notMem_zpowers_two {n : ℕ} (hn : 4 ≤ n)
    {a b : ModularGroupOfOrderPrimePow 2 n} (hab : IsModularStdGenPair 2 n a b)
    (l : ℕ) {j : ℕ} (hj0 : 0 < j) (hj2 : j < 2)
    {g : ModularGroupOfOrderPrimePow 2 n} (hg : g ∉ Subgroup.zpowers a) :
    Group.conjLength ({a, a ^ l * b ^ j} : Set (ModularGroupOfOrderPrimePow 2 n)) g ≤
      2 ^ (n - 3) + 1 := by
  have hn3 : 3 ≤ n := by omega
  let S : Set (ModularGroupOfOrderPrimePow 2 n) := {a, a ^ l * b ^ j}
  have hS_gen := (pair_mem_normalGenSetsBounded_two Nat.prime_two (Or.inl ⟨rfl, hn⟩)
    hab l hj0 hj2).2.2
  obtain ⟨r, _, s, hs, rfl⟩ :=
    hab.exists_pow_mul_pow Nat.prime_two hn3 (natCard_modularGroupOfOrderPrimePow hn3) g
  have hs1 : s = 1 := by
    by_contra hne; exact hg (by
      rw [show s = 0 by omega, pow_zero, mul_one]; exact pow_mem (Subgroup.mem_zpowers a) r)
  have hj1 : j = 1 := by omega
  rw [hs1, show a ^ r * b ^ 1 = (a ^ r * (a ^ l)⁻¹) * (a ^ l * b ^ 1) by group]
  have h1 := conjLength_le_of_mem_zpowers_two hn hab l hj0 hj2
    (mul_mem (pow_mem (Subgroup.mem_zpowers a) r) (inv_mem (pow_mem (Subgroup.mem_zpowers a) l)))
  have h2 : Group.conjLength S (a ^ l * b ^ 1) ≤ 1 := by
    conv_lhs => rw [← hj1]
    exact (Group.conjLength_le_iff hS_gen (a ^ l * b ^ j) 1).mpr
      (Group.conjSymm_subset_conjBall_one S (Group.mem_conjSymm_of_mem (by simp [S])))
  exact (Group.conjLength_mul_le hS_gen _ _).trans (Nat.add_le_add h1 h2)

private lemma conjLength_le_of_notMem_zpowers_odd_aux {p n : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hn : 3 ≤ n) (hpn : (p, n) ≠ (3, 3))
    {a b : ModularGroupOfOrderPrimePow p n} (hab : IsModularStdGenPair p n a b)
    (l : ℕ) {j : ℕ} (hj0 : 0 < j) (hjp : j < p)
    {r s k : ℕ} (hk_pos : 1 ≤ k) (hk_le : k ≤ (p - 1) / 2) (l₀ j₀ : ℤ) (hw_symm : a ^ l₀ * b ^ j₀ ∈
      Group.conjSymm ({a, a ^ l * b ^ j} : Set (ModularGroupOfOrderPrimePow p n)))
    (hbkj : b ^ ((k : ℤ) * j₀) = b ^ s) : Group.conjLength
      ({a, a ^ l * b ^ j} : Set (ModularGroupOfOrderPrimePow p n)) (a ^ r * b ^ s) ≤
      (p ^ (n - 2) + p - 2) / 2 := by
  have hn' : (p = 2 ∧ 4 ≤ n) ∨ (Odd p ∧ 3 ≤ n) := Or.inr ⟨hp_odd, hn⟩
  let S : Set (ModularGroupOfOrderPrimePow p n) := {a, a ^ l * b ^ j}
  have hS_gen := (pair_mem_normalGenSetsBounded_two hp hn' hab l hj0 hjp).2.2
  let z := a ^ (p ^ (n - 2)); let w : ModularGroupOfOrderPrimePow p n := a ^ l₀ * b ^ j₀
  let u := a ^ ((k : ℤ) * l₀) * z ^ (-(((k * (k - 1) / 2 : ℕ) : ℤ) * j₀ * l₀))
  have hz_center := pow_prime_pow_sub_two_mem_center hp hn' hab
  have hcomm : Commute (z ^ (-(((k * (k - 1) / 2 : ℕ) : ℤ) * j₀ * l₀))) (b ^ s) :=
    (Subgroup.mem_center_iff.mp (Subgroup.zpow_mem _ hz_center
      (-(((k * (k - 1) / 2 : ℕ) : ℤ) * j₀ * l₀))) (b ^ s)).symm
  have hpow' : w ^ k = u * b ^ s := by
    have hpow := pow_zpow_mul_zpow_eq hp hn' hab l₀ j₀ hk_pos; rw [hbkj] at hpow
    dsimp only [w, u]; rw [hpow, mul_assoc (a ^ ((k : ℤ) * l₀)) (b ^ s), ← hcomm.eq, ← mul_assoc]
  have hu_mem : a ^ r * u⁻¹ ∈ Subgroup.zpowers a :=
    mul_mem (pow_mem (Subgroup.mem_zpowers a) r) (inv_mem (mul_mem (Subgroup.zpow_mem_zpowers a _)
      (Subgroup.zpow_mem _ (pow_mem (Subgroup.mem_zpowers a) _) _)))
  have h1 := conjLength_le_of_mem_zpowers_odd hp hp_odd hn hpn hab l hj0 hjp hu_mem
  have h2 : Group.conjLength S (w ^ k) ≤ k := (conjLength_pow_le hS_gen w k).trans (by
    nlinarith [(Group.conjLength_le_iff hS_gen w 1).mpr
      (Group.conjSymm_subset_conjBall_one S hw_symm)])
  obtain ⟨m, hm⟩ := Odd.pow (n := n - 2) hp_odd; have hp_odd' := hp_odd; obtain ⟨t, ht⟩ := hp_odd'
  rw [show a ^ r * b ^ s = (a ^ r * u⁻¹) * w ^ k by rw [hpow']; group]
  exact (Group.conjLength_mul_le hS_gen _ _).trans ((Nat.add_le_add h1 (h2.trans hk_le)).trans_eq
    (by rw [hm, ht]; omega))

/-- For an odd prime $p$, $n \ge 3$ with $(p, n) \ne (3, 3)$, $\ell \in \mathbb{N}$, $0 < j < p$,
and $g \notin \langle a \rangle$, $\|g\|_{\{a, a^\ell b^j\}} \le (p^{n - 2} + p - 2) / 2$. -/
theorem conjLength_le_of_notMem_zpowers_odd {p n : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hn : 3 ≤ n) (hpn : (p, n) ≠ (3, 3))
    {a b : ModularGroupOfOrderPrimePow p n} (hab : IsModularStdGenPair p n a b)
    (l : ℕ) {j : ℕ} (hj0 : 0 < j) (hjp : j < p)
    {g : ModularGroupOfOrderPrimePow p n} (hg : g ∉ Subgroup.zpowers a) :
    Group.conjLength ({a, a ^ l * b ^ j} : Set (ModularGroupOfOrderPrimePow p n)) g ≤
      (p ^ (n - 2) + p - 2) / 2 := by
  have hn' : (p = 2 ∧ 4 ≤ n) ∨ (Odd p ∧ 3 ≤ n) := Or.inr ⟨hp_odd, hn⟩; have : Fact p.Prime := ⟨hp⟩
  obtain ⟨r, _, s, hs, rfl⟩ :=
    hab.exists_pow_mul_pow hp hn (natCard_modularGroupOfOrderPrimePow hn) g
  have hs_pos : 0 < s := by by_contra hs0; exact hg (by
    rw [show s = 0 by omega, pow_zero, mul_one]; exact pow_mem (Subgroup.mem_zpowers a) r)
  have hj_ne0 : (j : ZMod p) ≠ 0 :=
    fun h0 ↦ (Nat.not_dvd_of_pos_of_lt hj0 hjp) ((ZMod.natCast_eq_zero_iff j p).mp h0)
  have hs_ne0 : (s : ZMod p) ≠ 0 :=
    fun h0 ↦ (Nat.not_dvd_of_pos_of_lt hs_pos hs) ((ZMod.natCast_eq_zero_iff s p).mp h0)
  let k₀ : ZMod p := (s : ZMod p) * (j : ZMod p)⁻¹
  have hk₀_pos : 0 < k₀.val := Nat.pos_of_ne_zero fun h0 ↦
    (mul_ne_zero hs_ne0 (inv_ne_zero hj_ne0)) ((ZMod.val_eq_zero _).mp h0)
  by_cases hle : k₀.val ≤ (p - 1) / 2
  · have hbkj : b ^ ((k₀.val : ℤ) * (j : ℤ)) = b ^ s := by
      rw [← zpow_natCast b s, zpow_eq_zpow_iff_modEq, hab.orderOf_b, ← ZMod.intCast_eq_intCast_iff]
      push_cast; simp only [ZMod.natCast_zmod_val, k₀, mul_assoc, inv_mul_cancel₀ hj_ne0, mul_one]
    exact conjLength_le_of_notMem_zpowers_odd_aux hp hp_odd hn hpn hab l hj0 hjp hk₀_pos hle
      (l : ℤ) (j : ℤ) (Group.mem_conjSymm_of_mem (by simp [zpow_natCast])) hbkj
  · let k := p - k₀.val; have hk₀_lt := ZMod.val_lt k₀
    have hp_odd' := hp_odd; obtain ⟨t, ht⟩ := hp_odd'; have hk_le : k ≤ (p - 1) / 2 := by omega
    have hbkj : b ^ ((k : ℤ) * (-(j : ℤ))) = b ^ s := by
      rw [← zpow_natCast b s, zpow_eq_zpow_iff_modEq, hab.orderOf_b, ← ZMod.intCast_eq_intCast_iff]
      push_cast; have hk_mod : (k : ZMod p) = -k₀ := by
        rw [show (k : ZMod p) = (p : ZMod p) - (k₀.val : ZMod p) by
          rw [← Nat.cast_sub (by omega : k₀.val ≤ p)], ZMod.natCast_self, zero_sub,
          ZMod.natCast_zmod_val]
      rw [hk_mod, neg_mul, mul_neg, neg_neg]
      simp only [k₀, mul_assoc, inv_mul_cancel₀ hj_ne0, mul_one]
    have hw_symm := z_pow_mul_ab_inv_mem_conjSymm hp hn' hab l hj0 hjp 0 hp.pos
    simp only [← zpow_neg, ← zpow_natCast] at hw_symm
    exact conjLength_le_of_notMem_zpowers_odd_aux hp hp_odd hn hpn hab l hj0 hjp (by omega) hk_le
      (-(l : ℤ)) (-(j : ℤ)) (by simpa using hw_symm) hbkj

/-- For $p = n = 3$, $\ell \in \mathbb{N}$, $0 < j < 3$, and $g \notin \langle a \rangle$,
$\|g\|_{\{a, a^\ell b^j\}} \le 2$. -/
theorem conjLength_le_of_notMem_zpowers_three
    {a b : ModularGroupOfOrderPrimePow 3 3} (hab : IsModularStdGenPair 3 3 a b)
    (l : ℕ) {j : ℕ} (hj0 : 0 < j) (hj3 : j < 3)
    {g : ModularGroupOfOrderPrimePow 3 3} (hg : g ∉ Subgroup.zpowers a) :
    Group.conjLength ({a, a ^ l * b ^ j} : Set (ModularGroupOfOrderPrimePow 3 3)) g ≤ 2 := by
  have hp : Nat.Prime 3 := Nat.prime_three
  have hn' : (3 = 2 ∧ 4 ≤ 3) ∨ (Odd 3 ∧ 3 ≤ 3) := Or.inr ⟨by decide, le_rfl⟩
  let S : Set (ModularGroupOfOrderPrimePow 3 3) := {a, a ^ l * b ^ j}
  have hS_gen := (pair_mem_normalGenSetsBounded_two hp hn' hab l hj0 hj3).2.2
  let z := a ^ (3 ^ (3 - 2)); have hz_ord := orderOf_z_eq_prime hp le_rfl hab
  have hz3 : a ^ 3 = z := by dsimp only [z]; rw [show 3 ^ (3 - 2) = 3 by decide]
  have hzpow_not_dvd_symm : ∀ d : ℤ, ¬ ((3 : ℤ) ∣ d) → a ^ d ∈ Group.conjSymm S := fun d hd ↦ by
    let k := (d : ZMod 9).val; have hk_lt := ZMod.val_lt (d : ZMod 9)
    have had : a ^ d = a ^ k := by
      rw [← zpow_natCast a k, zpow_eq_zpow_iff_modEq, hab.orderOf_a,
        show 3 ^ (3 - 1) = 9 by decide, ← ZMod.intCast_eq_intCast_iff, Int.cast_natCast]
      exact (ZMod.natCast_zmod_val _).symm
    have hk_ndvd3 : ¬ 3 ∣ k := fun ⟨q, hq⟩ ↦ hd <| by
      let π := ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)
      have hmod3 := congrArg π (ZMod.natCast_zmod_val (d : ZMod 9))
      change π (k : ZMod 9) = π (d : ZMod 9) at hmod3
      rw [hq, Nat.cast_mul, map_mul, show π ((3 : ℕ) : ZMod 9) = 0 by decide,
        zero_mul, map_intCast] at hmod3
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd d 3).mp hmod3.symm
    rw [had]; have hmod : k % 3 = 1 ∨ k % 3 = 2 := by
      have := Nat.mod_lt k (by decide : 0 < 3)
      have : k % 3 ≠ 0 := fun h0 ↦ hk_ndvd3 (Nat.dvd_of_mod_eq_zero h0); omega
    rcases hmod with h1 | h2
    · rw [show a ^ k = z ^ (k / 3) * a by
        conv_lhs => rw [show k = 3 * (k / 3) + 1 by omega]; rw [pow_add, pow_one, pow_mul, hz3]]
      exact z_pow_mul_a_mem_conjSymm hp hn' hab l j (k / 3) (by omega)
    · obtain ⟨m, hm, hzm⟩ := zpow_z_eq_pow_mod hp hz_ord ((k / 3 + 1 : ℕ) : ℤ)
      rw [zpow_natCast] at hzm
      rw [show a ^ k = (a ^ k * a) * a⁻¹ by group,
        show a ^ k * a = z ^ (k / 3 + 1) by
          rw [← pow_succ, show k + 1 = 3 * (k / 3 + 1) by omega, pow_mul, hz3], hzm]
      exact z_pow_mul_a_inv_mem_conjSymm hp hn' hab l j m hm
  obtain ⟨r, _, s, hs, rfl⟩ :=
    hab.exists_pow_mul_pow hp le_rfl (natCard_modularGroupOfOrderPrimePow le_rfl) g
  have hs_pos : 0 < s := by by_contra hs0; exact hg (by
    rw [show s = 0 by omega, pow_zero, mul_one]; exact pow_mem (Subgroup.mem_zpowers a) r)
  have hstep : ∀ (d : ℤ) (y : ModularGroupOfOrderPrimePow 3 3),
      (∀ m < 3, z ^ m * y ∈ Group.conjSymm S) → Group.conjLength S (a ^ d * y) ≤ 2 := by
    intro d y hy; by_cases hd3 : (3 : ℤ) ∣ d
    · obtain ⟨q, hq⟩ := hd3; obtain ⟨m, hm, hzm⟩ := zpow_z_eq_pow_mod hp hz_ord q
      rw [show a ^ d = z ^ m by
        rw [hq, show (3 : ℤ) * q = ((3 : ℕ) : ℤ) * q by norm_num, zpow_mul, zpow_natCast, hz3, hzm]]
      exact ((Group.conjLength_le_iff hS_gen _ 1).mpr
        (Group.conjSymm_subset_conjBall_one S (hy m hm))).trans (by decide)
    · exact (Group.conjLength_mul_le hS_gen _ _).trans (Nat.add_le_add
        ((Group.conjLength_le_iff hS_gen (a ^ d) 1).mpr
          (Group.conjSymm_subset_conjBall_one S (hzpow_not_dvd_symm d hd3)))
        ((Group.conjLength_le_iff hS_gen y 1).mpr
          (Group.conjSymm_subset_conjBall_one S (by simpa using hy 0 (by decide)))))
  by_cases hsj : s = j
  · subst hsj; rw [show a ^ r * b ^ s = a ^ ((r : ℤ) - l) * (a ^ l * b ^ s) by
      rw [zpow_sub, zpow_natCast, zpow_natCast]; group]
    exact hstep _ _ fun m hm ↦ by
      simpa only [mul_assoc] using z_pow_mul_ab_mem_conjSymm hp hn' hab l hj0 hj3 m hm
  · have hb3 := Eq.mpr (congrArg (fun k ↦ b ^ k = 1) hab.orderOf_b.symm) (pow_orderOf_eq_one b)
    have hbs_inv : b ^ s = (b ^ j)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← pow_add, show s + j = 3 by omega, hb3])
    rw [show a ^ r * b ^ s = a ^ ((r : ℤ) + l) * ((a ^ l)⁻¹ * (b ^ j)⁻¹) by
      rw [hbs_inv, zpow_add, zpow_natCast, zpow_natCast]; group]
    exact hstep _ _ fun m hm ↦ by
      simpa only [mul_assoc] using z_pow_mul_ab_inv_mem_conjSymm hp hn' hab l hj0 hj3 m hm

end Section5UpperBounds

/-! ### 3. Section 5 Word Normal Form and Lower Bounds (`\label{3oxt23}`, `\label{equlaityresu}`) -/

section Section5LowerBounds

private lemma disjoint_X₁_X₂ {p n : ℕ} (hp : p.Prime)
    (hn : (p = 2 ∧ 4 ≤ n) ∨ (Odd p ∧ 3 ≤ n))
    {a b : ModularGroupOfOrderPrimePow p n} (hab : IsModularStdGenPair p n a b) :
    Disjoint
      ((Subgroup.zpowers (a ^ (p ^ (n - 2))) : Set (ModularGroupOfOrderPrimePow p n)) *
        ({a, a⁻¹} : Set (ModularGroupOfOrderPrimePow p n)))
      ((Subgroup.zpowers (a ^ (p ^ (n - 2))) : Set (ModularGroupOfOrderPrimePow p n)) *
        ({b, b⁻¹} : Set (ModularGroupOfOrderPrimePow p n))) := by
  have hn3 : 3 ≤ n := three_le_of_valid hn
  rw [Set.disjoint_left]
  rintro x ⟨u, hu, y₁, hy₁, rfl⟩ ⟨v, hv, y₂, hy₂, heq⟩
  have huz := Subgroup.zpowers_le.mpr (pow_mem (Subgroup.mem_zpowers a) _) hu
  have hvz := Subgroup.zpowers_le.mpr (pow_mem (Subgroup.mem_zpowers a) _) hv
  have hy₁_mem : y₁ ∈ Subgroup.zpowers a := (Set.mem_insert_iff.mp hy₁).elim
    (· ▸ Subgroup.mem_zpowers a)
    (fun h ↦ (Set.mem_singleton_iff.mp h) ▸ inv_mem (Subgroup.mem_zpowers a))
  have hy₂_mem : y₂ ∈ Subgroup.zpowers a := by
    have h1 : v * y₂ ∈ Subgroup.zpowers a := by
      change (fun x1 x2 ↦ x1 * x2) v y₂ ∈ Subgroup.zpowers a
      rw [heq]; exact mul_mem huz hy₁_mem
    have h2 := mul_mem (inv_mem hvz) h1
    rwa [inv_mul_cancel_left] at h2
  rcases Set.mem_insert_iff.mp hy₂ with hy2b | hy2'
  · exact hab.b_notMem_zpowers_a hp hn3 (hy2b ▸ hy₂_mem)
  · exact hab.b_notMem_zpowers_a hp hn3
      (by simpa [Set.mem_singleton_iff.mp hy2'] using inv_mem hy₂_mem)

private lemma ncard_fin_succ_eq {α : Type*} {k : ℕ} (x : Fin (k + 1) → α) (P : α → Prop) :
    (P (x 0) → Set.ncard {i : Fin (k + 1) | P (x i)} =
      Set.ncard {i : Fin k | P (x i.succ)} + 1) ∧
    (¬ P (x 0) → Set.ncard {i : Fin (k + 1) | P (x i)} =
      Set.ncard {i : Fin k | P (x i.succ)}) := by
  have himg : Fin.succ '' {i : Fin k | P (x i.succ)} = {i : Fin (k + 1) | P (x i)} \ {0} := by
    ext i; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨hj, Fin.succ_ne_zero j⟩
    · rintro ⟨hiP, hi0⟩; obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi0; exact ⟨j, hiP, rfl⟩
  have hcard_img := Set.ncard_image_of_injective {i : Fin k | P (x i.succ)} (Fin.succ_injective k)
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · have h0not : (0 : Fin (k + 1)) ∉ Fin.succ '' {i : Fin k | P (x i.succ)} :=
      fun ⟨j, _, hj⟩ ↦ Fin.succ_ne_zero j hj
    rw [← Set.insert_sdiff_self_of_mem (s := {i : Fin (k + 1) | P (x i)}) h0, ← himg,
      Set.ncard_insert_of_notMem h0not (Set.toFinite _), hcard_img]
  · have hset : {i : Fin (k + 1) | P (x i)} = Fin.succ '' {i : Fin k | P (x i.succ)} := by
      rw [himg]; ext i; simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun hi ↦ ⟨hi, fun h ↦ h0 (h ▸ hi)⟩, fun h ↦ h.1⟩
    rw [hset, hcard_img]

private lemma exists_zpow_mul_pow_of_prod_mem_aux {p n : ℕ} (hp : p.Prime)
    (hn : (p = 2 ∧ 4 ≤ n) ∨ (Odd p ∧ 3 ≤ n))
    {a b : ModularGroupOfOrderPrimePow p n} (hab : IsModularStdGenPair p n a b) :
    let z := a ^ (p ^ (n - 2))
    let X₁ : Set (ModularGroupOfOrderPrimePow p n) := (Subgroup.zpowers z : Set _) * {a, a⁻¹}
    let X₂ : Set (ModularGroupOfOrderPrimePow p n) := (Subgroup.zpowers z : Set _) * {b, b⁻¹}
    ∀ (k : ℕ) (x : Fin k → ModularGroupOfOrderPrimePow p n), (∀ i, x i ∈ X₁ ∪ X₂) →
      let s := Set.ncard {i : Fin k | x i ∈ X₁}; let t := Set.ncard {i : Fin k | x i ∈ X₂}
      ∃ r < p, ∃ s₀ : ℤ, -(s : ℤ) ≤ s₀ ∧ s₀ ≤ (s : ℤ) ∧
        ∃ t₀ : ℤ, -(t : ℤ) ≤ t₀ ∧ t₀ ≤ (t : ℤ) ∧ (List.ofFn x).prod = z ^ r * a ^ s₀ * b ^ t₀ := by
  classical
  intro z X₁ X₂ k x hx; have hn3 := three_le_of_valid hn
  have hz_ord := orderOf_z_eq_prime hp hn3 hab
  have hz_center := pow_prime_pow_sub_two_mem_center hp hn hab
  have hdisj : Disjoint X₁ X₂ := disjoint_X₁_X₂ hp hn hab
  induction k with
  | zero => exact ⟨0, hp.pos, 0, by simp, by simp, 0, by simp, by simp, by simp⟩
  | succ k ih =>
    let x' : Fin k → ModularGroupOfOrderPrimePow p n := fun i ↦ x i.succ
    obtain ⟨r', _, s₀', hs₀'_ge, hs₀'_le, t₀', ht₀'_ge, ht₀'_le, hprod'⟩ := ih x' fun i ↦ hx i.succ
    dsimp only [x'] at hs₀'_ge hs₀'_le ht₀'_ge ht₀'_le
    have hprod_step : (List.ofFn x).prod = x 0 * (List.ofFn x').prod := by
      rw [List.ofFn_succ, List.prod_cons]
    rcases hx 0 with h0X₁ | h0X₂
    · have hs_eq := (ncard_fin_succ_eq x (· ∈ X₁)).1 h0X₁
      have ht_eq := (ncard_fin_succ_eq x (· ∈ X₂)).2 (Set.disjoint_left.mp hdisj h0X₁)
      rcases Set.mem_mul.mp h0X₁ with ⟨u, hu, y, hy, hx0⟩
      obtain ⟨r'', _, rfl⟩ := (mem_zpowers_z_iff hp hz_ord u).mp hu
      have hy_eps : ∃ ε : ℤ, (-1 ≤ ε ∧ ε ≤ 1) ∧ y = a ^ ε :=
        (Set.mem_insert_iff.mp hy).elim (fun h ↦ ⟨1, by omega, h ▸ (zpow_one a).symm⟩)
          (fun h ↦ ⟨-1, by omega, (Set.mem_singleton_iff.mp h) ▸ (zpow_neg_one a).symm⟩)
      obtain ⟨ε, ⟨hε1, hε2⟩, rfl⟩ := hy_eps
      obtain ⟨r, hr, hzr⟩ := zpow_z_eq_pow_mod hp hz_ord ((r'' : ℤ) + (r' : ℤ))
      refine ⟨r, hr, ε + s₀', by rw [hs_eq]; push_cast; omega, by rw [hs_eq]; push_cast; omega,
        t₀', by rw [ht_eq]; exact ht₀'_ge, by rw [ht_eq]; exact ht₀'_le, ?_⟩
      have hcomm : Commute (a ^ ε) (z ^ r') :=
        Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ hz_center r') (a ^ ε)
      have hassoc : (z ^ r'' * a ^ ε) * (z ^ r' * a ^ s₀' * b ^ t₀') =
          z ^ r'' * (a ^ ε * z ^ r') * a ^ s₀' * b ^ t₀' := by group
      rw [hprod_step, ← hx0, hprod', hassoc, hcomm.eq, ← zpow_natCast z r'', ← zpow_natCast z r']
      calc z ^ (r'' : ℤ) * (z ^ (r' : ℤ) * a ^ ε) * a ^ s₀' * b ^ t₀'
          = z ^ ((r'' : ℤ) + (r' : ℤ)) * a ^ (ε + s₀') * b ^ t₀' := by
              rw [zpow_add, zpow_add]; group
        _ = z ^ r * a ^ (ε + s₀') * b ^ t₀' := by rw [hzr]
    · have hs_eq := (ncard_fin_succ_eq x (· ∈ X₁)).2 (Set.disjoint_right.mp hdisj h0X₂)
      have ht_eq := (ncard_fin_succ_eq x (· ∈ X₂)).1 h0X₂
      rcases Set.mem_mul.mp h0X₂ with ⟨u, hu, y, hy, hx0⟩
      obtain ⟨r'', _, rfl⟩ := (mem_zpowers_z_iff hp hz_ord u).mp hu
      have hy_eps : ∃ ε : ℤ, (-1 ≤ ε ∧ ε ≤ 1) ∧ y = b ^ ε :=
        (Set.mem_insert_iff.mp hy).elim (fun h ↦ ⟨1, by omega, h ▸ (zpow_one b).symm⟩)
          (fun h ↦ ⟨-1, by omega, (Set.mem_singleton_iff.mp h) ▸ (zpow_neg_one b).symm⟩)
      obtain ⟨ε, ⟨hε1, hε2⟩, rfl⟩ := hy_eps
      have hba : b ^ ε * a ^ s₀' = z ^ (-ε * s₀') * a ^ s₀' * b ^ ε := by
        calc b ^ ε * a ^ s₀' = (b ^ ε * a ^ s₀' * b ^ (-ε)) * b ^ ε := by
                rw [mul_assoc, zpow_neg, inv_mul_cancel, mul_one]
          _ = z ^ (-ε * s₀') * a ^ s₀' * b ^ ε := by
                rw [zpow_b_mul_zpow_a_mul_zpow_neg_b hp hn hab ε s₀']
      obtain ⟨r, hr, hzr⟩ := zpow_z_eq_pow_mod hp hz_ord ((r'' : ℤ) + (r' : ℤ) + (-ε * s₀'))
      refine ⟨r, hr, s₀', by rw [hs_eq]; exact hs₀'_ge, by rw [hs_eq]; exact hs₀'_le,
        ε + t₀', by rw [ht_eq]; push_cast; omega, by rw [ht_eq]; push_cast; omega, ?_⟩
      have hcomm1 : Commute (b ^ ε) (z ^ r') :=
        Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ hz_center r') (b ^ ε)
      have hassoc : (z ^ r'' * b ^ ε) * (z ^ r' * a ^ s₀' * b ^ t₀') =
          z ^ r'' * (b ^ ε * z ^ r') * a ^ s₀' * b ^ t₀' := by group
      have hassoc2 : z ^ r'' * (z ^ r' * b ^ ε) * a ^ s₀' * b ^ t₀' =
          z ^ r'' * z ^ r' * (b ^ ε * a ^ s₀') * b ^ t₀' := by simp only [mul_assoc]
      have hassoc3 : z ^ r'' * z ^ r' * (z ^ (-ε * s₀') * a ^ s₀' * b ^ ε) * b ^ t₀' =
          (z ^ (r'' : ℤ) * z ^ (r' : ℤ) * z ^ (-ε * s₀')) * a ^ s₀' * (b ^ ε * b ^ t₀') := by
        rw [zpow_natCast, zpow_natCast]; simp only [mul_assoc]
      calc (List.ofFn x).prod = (z ^ r'' * b ^ ε) * (z ^ r' * a ^ s₀' * b ^ t₀') := by
            rw [hprod_step, ← hx0, hprod']
        _ = (z ^ (r'' : ℤ) * z ^ (r' : ℤ) * z ^ (-ε * s₀')) * a ^ s₀' * (b ^ ε * b ^ t₀') := by
            rw [hassoc, hcomm1.eq, hassoc2, hba, hassoc3]
        _ = z ^ r * a ^ s₀' * b ^ (ε + t₀') := by rw [← zpow_add, ← zpow_add, ← zpow_add, hzr]

/-- Any product of $s + t$ elements from
$X = \langle z \rangle \{a, a^{-1}\} \cup \langle z \rangle \{b, b^{-1}\}$ ($z = a^{p^{n - 2}}$)
with $s$ factors in $X_1 = \langle z \rangle \{a, a^{-1}\}$ and $t$ factors in
$X_2 = \langle z \rangle \{b, b^{-1}\}$ can be written as $z^r a^{s_0} b^{t_0}$ with $0 \le r < p$,
$-s \le s_0 \le s$, and $-t \le t_0 \le t$. -/
theorem exists_zpow_mul_pow_of_prod_mem {p n : ℕ} (hp : p.Prime)
    (hn : (p = 2 ∧ 4 ≤ n) ∨ (Odd p ∧ 3 ≤ n))
    {a b : ModularGroupOfOrderPrimePow p n} (hab : IsModularStdGenPair p n a b)
    {s t : ℕ} (x : Fin (s + t) → ModularGroupOfOrderPrimePow p n)
    (g : ModularGroupOfOrderPrimePow p n) (hx : ∀ i, x i ∈
      (Subgroup.zpowers (a ^ (p ^ (n - 2))) : Set _) * ({a, a⁻¹} : Set _) ∪
      (Subgroup.zpowers (a ^ (p ^ (n - 2))) : Set _) * ({b, b⁻¹} : Set _))
    (hs : Set.ncard {i : Fin (s + t) |
      x i ∈ (Subgroup.zpowers (a ^ (p ^ (n - 2))) : Set _) * ({a, a⁻¹} : Set _)} = s)
    (ht : Set.ncard {i : Fin (s + t) |
      x i ∈ (Subgroup.zpowers (a ^ (p ^ (n - 2))) : Set _) * ({b, b⁻¹} : Set _)} = t)
    (hg : (List.ofFn x).prod = g) : ∃ r < p, ∃ s₀ : ℤ, -(s : ℤ) ≤ s₀ ∧ s₀ ≤ (s : ℤ) ∧
      ∃ t₀ : ℤ, -(t : ℤ) ≤ t₀ ∧ t₀ ≤ (t : ℤ) ∧ g = (a ^ (p ^ (n - 2))) ^ r * a ^ s₀ * b ^ t₀ := by
  simpa only [hs, ht, hg] using exists_zpow_mul_pow_of_prod_mem_aux hp hn hab (s + t) x hx

private lemma conjSymm_pair_subset_union {p n : ℕ} (hp : p.Prime)
    (hn : (p = 2 ∧ 4 ≤ n) ∨ (Odd p ∧ 3 ≤ n))
    {a b : ModularGroupOfOrderPrimePow p n} (hab : IsModularStdGenPair p n a b) :
    Group.conjSymm ({a, b} : Set (ModularGroupOfOrderPrimePow p n)) ⊆
      (Subgroup.zpowers (a ^ (p ^ (n - 2))) : Set _) * ({a, a⁻¹} : Set _) ∪
      (Subgroup.zpowers (a ^ (p ^ (n - 2))) : Set _) * ({b, b⁻¹} : Set _) := by
  let z := a ^ (p ^ (n - 2))
  have ha_set := setOf_isConj_a hp hn hab; have hainv_set := setOf_isConj_a_inv hp hn hab
  have hb_set := setOf_isConj_pow_mul_pow hp hn hab 0 Nat.zero_lt_one hp.one_lt
  have hbinv_set := setOf_isConj_pow_mul_pow_inv hp hn hab 0 Nat.zero_lt_one hp.one_lt
  simp only [pow_zero, pow_one, one_mul, mul_one, inv_one] at hb_set hbinv_set
  intro w hw; rw [Group.mem_conjSymm_iff] at hw; rcases hw with ⟨h, s, hs, rfl⟩
  rw [Set.mem_union, Set.mem_mul, Set.mem_mul]
  rcases hs with hsa | hsi
  · rcases Set.mem_insert_iff.mp hsa with hsa' | hsb
    · rw [hsa']; obtain ⟨r, _, hr⟩ := show h⁻¹ * a * h ∈ {w | ∃ r < p, w = z ^ r * a} by
        rw [← ha_set]; exact (isConj_iff_exists_inv_mul_mul a _).mpr ⟨h, rfl⟩
      exact Or.inl ⟨z ^ r, pow_mem (Subgroup.mem_zpowers z) r, a, by simp, hr.symm⟩
    · rw [Set.mem_singleton_iff.mp hsb]
      obtain ⟨r, _, hr⟩ := show h⁻¹ * b * h ∈ {w | ∃ r < p, w = z ^ r * b} by
        rw [← hb_set]; exact (isConj_iff_exists_inv_mul_mul b _).mpr ⟨h, rfl⟩
      exact Or.inr ⟨z ^ r, pow_mem (Subgroup.mem_zpowers z) r, b, by simp, hr.symm⟩
  · rcases Set.mem_insert_iff.mp hsi with ha_inv | hb_inv
    · rw [show s = a⁻¹ by rw [← inv_inv s, ha_inv]]
      obtain ⟨r, _, hr⟩ := show h⁻¹ * a⁻¹ * h ∈ {w | ∃ r < p, w = z ^ r * a⁻¹} by
        rw [← hainv_set]; exact (isConj_iff_exists_inv_mul_mul a⁻¹ _).mpr ⟨h, rfl⟩
      exact Or.inl ⟨z ^ r, pow_mem (Subgroup.mem_zpowers z) r, a⁻¹, by simp, hr.symm⟩
    · rw [show s = b⁻¹ by rw [← inv_inv s, Set.mem_singleton_iff.mp hb_inv]]
      obtain ⟨r, _, hr⟩ := show h⁻¹ * b⁻¹ * h ∈ {w | ∃ r < p, w = z ^ r * b⁻¹} by
        rw [← hbinv_set]; exact (isConj_iff_exists_inv_mul_mul b⁻¹ _).mpr ⟨h, rfl⟩
      exact Or.inr ⟨z ^ r, pow_mem (Subgroup.mem_zpowers z) r, b⁻¹, by simp, hr.symm⟩

private lemma le_conjLength_pair_of_bounds {p n : ℕ} (hp : p.Prime)
    (hn : (p = 2 ∧ 4 ≤ n) ∨ (Odd p ∧ 3 ≤ n))
    {a b : ModularGroupOfOrderPrimePow p n} (hab : IsModularStdGenPair p n a b)
    (k₀ j₀ : ℕ) (hk₀_bound : 2 * k₀ ≤ p ^ (n - 2))
    (hj₀_bound : j₀ = 1 ∧ p = 2 ∨ 2 * j₀ = p - 1 ∧ Odd p) :
    k₀ + j₀ ≤
      Group.conjLength ({a, b} : Set (ModularGroupOfOrderPrimePow p n)) (a ^ k₀ * b ^ j₀) := by
  classical
  have hn3 := three_le_of_valid hn; let T : Set (ModularGroupOfOrderPrimePow p n) := {a, b}
  have hT_gen : Group.NormallyGenerates T := by
    simpa [T] using (pair_mem_normalGenSetsBounded_two hp hn hab 0 Nat.zero_lt_one hp.one_lt).2.2
  have hmem_cl : a ^ k₀ * b ^ j₀ ∈ Submonoid.closure (Group.conjSymm T) := by
    rw [Group.submonoid_closure_conjSymm_eq_normalClosure, Group.normallyGenerates_iff.mp hT_gen]
    trivial
  obtain ⟨w, hw, hlen⟩ := Monoid.exists_isWordOver_length_eq_setWordLength hmem_cl
  rw [Group.conjLength_def, ← hlen]
  let m := w.length; let x : Fin m → ModularGroupOfOrderPrimePow p n := fun i ↦ w[i]
  let X₁ : Set (ModularGroupOfOrderPrimePow p n) :=
    (Subgroup.zpowers (a ^ (p ^ (n - 2))) : Set _) * ({a, a⁻¹} : Set _)
  let X₂ : Set (ModularGroupOfOrderPrimePow p n) :=
    (Subgroup.zpowers (a ^ (p ^ (n - 2))) : Set _) * ({b, b⁻¹} : Set _)
  have hx_mem : ∀ i : Fin m, x i ∈ X₁ ∪ X₂ :=
    fun i ↦ conjSymm_pair_subset_union hp hn hab (hw.1 (x i) (List.getElem_mem _))
  let s := Set.ncard {i : Fin m | x i ∈ X₁}; let t := Set.ncard {i : Fin m | x i ∈ X₂}
  have hdisj := disjoint_X₁_X₂ hp hn hab
  have hst : s + t = m := by
    have hdisj_fin : Disjoint {i : Fin m | x i ∈ X₁} {i : Fin m | x i ∈ X₂} :=
      Set.disjoint_left.mpr fun i h1 h2 ↦ Set.disjoint_left.mp hdisj h1 h2
    have hunion : {i : Fin m | x i ∈ X₁} ∪ {i : Fin m | x i ∈ X₂} = Set.univ := by
      ext i; simpa only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true] using hx_mem i
    rw [← Set.ncard_union_eq hdisj_fin (Set.toFinite _) (Set.toFinite _), hunion,
      Set.ncard_univ, Nat.card_fin]
  have hprod_eq : (List.ofFn x).prod = a ^ k₀ * b ^ j₀ :=
    (congrArg List.prod (List.ofFn_getElem (xs := w))).trans hw.2
  obtain ⟨r, _, s₀, hs₀_ge, hs₀_le, t₀, ht₀_ge, ht₀_le, hdecomp⟩ :=
    exists_zpow_mul_pow_of_prod_mem_aux hp hn hab m x hx_mem
  change -(s : ℤ) ≤ s₀ at hs₀_ge; change s₀ ≤ (s : ℤ) at hs₀_le
  change -(t : ℤ) ≤ t₀ at ht₀_ge; change t₀ ≤ (t : ℤ) at ht₀_le
  have hdecomp' : a ^ (k₀ : ℤ) * b ^ (j₀ : ℤ) =
      a ^ ((r : ℤ) * (p ^ (n - 2) : ℤ) + s₀) * b ^ t₀ := by
    rw [zpow_natCast, zpow_natCast, hprod_eq.symm.trans hdecomp,
      ← zpow_natCast (a ^ (p ^ (n - 2))) r, ← zpow_natCast a (p ^ (n - 2)), ← zpow_mul,
      ← zpow_add, mul_comm ((p ^ (n - 2) : ℕ) : ℤ) r, Nat.cast_pow]
  obtain ⟨ha_dvd, hb_dvd⟩ := (zpow_a_mul_zpow_b_eq_iff hp hn3 hab).mp hdecomp'
  have hs_ge : k₀ ≤ s := by
    by_contra hlt; have hs_lt : s < k₀ := by omega
    have hpow_dvd : (p ^ (n - 2) : ℤ) ∣ (p ^ (n - 1) : ℤ) := by
      exact_mod_cast Nat.pow_dvd_pow p (by omega : n - 2 ≤ n - 1)
    have hdiff_dvd : (p ^ (n - 2) : ℤ) ∣ (k₀ : ℤ) - s₀ := by
      rw [show (k₀ : ℤ) - s₀ = (k₀ : ℤ) - ((r : ℤ) * (p ^ (n - 2) : ℤ) + s₀) +
        (r : ℤ) * (p ^ (n - 2) : ℤ) by ring]
      exact dvd_add (dvd_trans hpow_dvd ha_dvd) (dvd_mul_left _ _)
    obtain ⟨q, hq⟩ := hdiff_dvd; have hpos_diff : 0 < (k₀ : ℤ) - s₀ := by omega
    have hk2 : 2 * (k₀ : ℤ) ≤ (p ^ (n - 2) : ℤ) := by exact_mod_cast hk₀_bound
    have hlt_diff : (k₀ : ℤ) - s₀ < (p ^ (n - 2) : ℤ) := by omega
    rw [hq] at hpos_diff hlt_diff
    have hp_pos : (0 : ℤ) < (p ^ (n - 2) : ℤ) := by exact_mod_cast pow_pos hp.pos (n - 2)
    have : 0 < q := by nlinarith
    have : q < 1 := by nlinarith
    omega
  have ht_ge : j₀ ≤ t := by
    by_contra hlt; have ht_lt : t < j₀ := by omega
    rcases hj₀_bound with ⟨rfl, rfl⟩ | ⟨hj_eq, _⟩
    · have ht0 : t = 0 := by omega
      rw [ht0] at ht₀_ge ht₀_le; have ht₀_zero : t₀ = 0 := by omega
      rw [ht₀_zero, Nat.cast_one, sub_zero] at hb_dvd
      have h21 : (2 : ℤ) ≤ 1 := Int.le_of_dvd (by omega) hb_dvd; omega
    · obtain ⟨q, hq⟩ := hb_dvd; have hneg : -(p : ℤ) < t₀ - (j₀ : ℤ) := by omega
      have hneg0 : t₀ - (j₀ : ℤ) < 0 := by omega
      have hq' : t₀ - (j₀ : ℤ) = -(p : ℤ) * q := by linarith
      rw [hq'] at hneg hneg0; have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
      have : 0 < q := by nlinarith
      have : q < 1 := by nlinarith
      omega
  change k₀ + j₀ ≤ m; omega

/-- For $p = 2$, $n \ge 4$, and any modular standard generator pair $(a, b)$ of $M_n(2)$,
$2^{n - 3} + 1 \le \mathrm{diam}_{\{a, b\}}(M_n(2))$. -/
theorem two_pow_add_one_le_conjDiamSet_pair {n : ℕ} (hn : 4 ≤ n)
    {a b : ModularGroupOfOrderPrimePow 2 n} (hab : IsModularStdGenPair 2 n a b) :
    ((2 ^ (n - 3) + 1 : ℕ) : ENat) ≤
      Group.conjDiamSet ({a, b} : Set (ModularGroupOfOrderPrimePow 2 n)) :=
  Group.le_conjDiamSet_of_exists ⟨a ^ (2 ^ (n - 3)) * b ^ 1, Nat.cast_le.mpr
    (le_conjLength_pair_of_bounds Nat.prime_two (Or.inl ⟨rfl, hn⟩) hab (2 ^ (n - 3)) 1
      (by rw [← pow_succ', show n - 3 + 1 = n - 2 by omega]) (Or.inl ⟨rfl, rfl⟩))⟩

/-- For an odd prime $p$, $n \ge 3$, and any modular standard generator pair $(a, b)$ of $M_n(p)$,
$\frac{p^{n - 2} + p - 2}{2} \le \mathrm{diam}_{\{a, b\}}(M_n(p))$. -/
theorem odd_le_conjDiamSet_pair {p n : ℕ} (hp : p.Prime) (hp_odd : Odd p) (hn : 3 ≤ n)
    {a b : ModularGroupOfOrderPrimePow p n} (hab : IsModularStdGenPair p n a b) :
    (((p ^ (n - 2) + p - 2) / 2 : ℕ) : ENat) ≤
      Group.conjDiamSet ({a, b} : Set (ModularGroupOfOrderPrimePow p n)) := by
  obtain ⟨k₀, hk₀⟩ := Odd.pow (n := n - 2) hp_odd
  have hp_odd' := hp_odd; obtain ⟨j₀, hj₀⟩ := hp_odd'
  have hp2 := hp.two_le; have hpow1 := Nat.one_le_pow (n - 2) p hp.pos
  rw [show (p ^ (n - 2) + p - 2) / 2 = k₀ + j₀ by rw [hk₀, hj₀]; omega]
  exact Group.le_conjDiamSet_of_exists ⟨a ^ k₀ * b ^ j₀, Nat.cast_le.mpr
    (le_conjLength_pair_of_bounds hp (Or.inr ⟨hp_odd, hn⟩) hab
      k₀ j₀ (by omega) (Or.inr ⟨by omega, hp_odd⟩))⟩

end Section5LowerBounds

/-! ### 4. Conjugacy Diameter of $M_n(p)$ (`\label{Result3}`) -/

section MainTheorem

private lemma conjDiamSet_le_of_pair_bound {p n : ℕ} (hp : p.Prime)
    (hn : (p = 2 ∧ 4 ≤ n) ∨ (Odd p ∧ 3 ≤ n)) (d : ℕ)
    (hd : ∀ a b : ModularGroupOfOrderPrimePow p n, IsModularStdGenPair p n a b →
      ∀ l : ℕ, ∀ j, 0 < j → j < p → ∀ g : ModularGroupOfOrderPrimePow p n,
        Group.conjLength ({a, a ^ l * b ^ j} : Set (ModularGroupOfOrderPrimePow p n)) g ≤ d) :
    Group.boundedConjDiameter (ModularGroupOfOrderPrimePow p n) 2 ≤ (d : ENat) := by
  refine iSup₂_le fun S hS ↦ ?_
  obtain ⟨a, b, hab, haS, l, _, j, hj0, hjp, habjS⟩ :=
    exists_isModularStdGenPair_subset_normalGenSets hp hn
      (Group.normalGenSetsBounded_subset_normalGenSets _ 2 hS)
  have hTS : ({a, a ^ l * b ^ j} : Set _) ⊆ S := fun w hw ↦
    (Set.mem_insert_iff.mp hw).elim (· ▸ haS) (fun hw1 ↦ Set.mem_singleton_iff.mp hw1 ▸ habjS)
  exact (Group.conjDiamSet_anti hTS
    (pair_mem_normalGenSetsBounded_two hp hn hab l hj0 hjp).2.2).trans
    (Group.conjDiamSet_le_iff.mpr fun g ↦ Nat.cast_le.mpr (hd a b hab l j hj0 hjp g))

/-- **Conjugacy diameters of modular $p$-groups**: for every prime $p$ and natural number $n$ with
$n \ge 4$ when $p = 2$ and $n \ge 3$ when $p$ is odd, the conjugacy diameter of
$M_n(p) = \mathrm{ModularGroupOfOrderPrimePow}\ p\ n$ is
$$\Delta(M_n(p)) = \begin{cases}
  2^{n - 3} + 1 & \text{if } p = 2,\\
  \frac{p^{n - 2} + p - 2}{2} & \text{if } p \text{ is odd.}
\end{cases}$$ -/
theorem conjugacyDiameter_eq {p n : ℕ} (hp : p.Prime)
    (hn : (p = 2 ∧ 4 ≤ n) ∨ (Odd p ∧ 3 ≤ n)) :
    Group.conjugacyDiameter (ModularGroupOfOrderPrimePow p n) =
      if p = 2 then ((2 ^ (n - 3) + 1 : ℕ) : ENat)
      else (((p ^ (n - 2) + p - 2) / 2 : ℕ) : ENat) := by
  have hn3 := three_le_of_valid hn; rw [← boundedConjDiameter_two_eq_conjugacyDiameter hp hn]
  rcases hn with ⟨rfl, hn4⟩ | ⟨hp_odd, hn3'⟩
  · rw [ite_eq_left rfl]; apply le_antisymm
    · refine conjDiamSet_le_of_pair_bound hp (Or.inl ⟨rfl, hn4⟩) (2 ^ (n - 3) + 1)
        fun a b hab l j hj0 hj2 g ↦ ?_
      by_cases hg : g ∈ Subgroup.zpowers a
      · exact (conjLength_le_of_mem_zpowers_two hn4 hab l hj0 hj2 hg).trans (Nat.le_succ _)
      · exact conjLength_le_of_notMem_zpowers_two hn4 hab l hj0 hj2 hg
    · have hab := isModularStdGenPair_canonical hp hn3
      let a₀ : ModularGroupOfOrderPrimePow 2 n := SplitMetacyclicGroup.a _ _ _ _
      let b₀ : ModularGroupOfOrderPrimePow 2 n := (SplitMetacyclicGroup.s _ _ _ _)⁻¹
      have hT_mem : ({a₀, b₀} : Set (ModularGroupOfOrderPrimePow 2 n)) ∈
          Group.normalGenSetsBounded _ 2 := by
        simpa [a₀, b₀] using pair_mem_normalGenSetsBounded_two hp (Or.inl ⟨rfl, hn4⟩) hab 0
          Nat.zero_lt_one hp.one_lt
      exact (two_pow_add_one_le_conjDiamSet_pair hn4 hab).trans
        (le_iSup₂ (f := fun U (_ : U ∈ Group.normalGenSetsBounded _ 2) ↦ Group.conjDiamSet U)
          ({a₀, b₀} : Set (ModularGroupOfOrderPrimePow 2 n)) hT_mem)
  · have hp_ne2 : p ≠ 2 := by rintro rfl; exact (Nat.not_odd_iff_even.mpr even_two) hp_odd
    rw [ite_eq_right hp_ne2]; apply le_antisymm
    · refine conjDiamSet_le_of_pair_bound hp (Or.inr ⟨hp_odd, hn3'⟩)
        ((p ^ (n - 2) + p - 2) / 2) fun a b hab l j hj0 hjp g ↦ ?_
      by_cases hpn : (p, n) = (3, 3)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpn; rw [show (3 ^ (3 - 2) + 3 - 2) / 2 = 2 by decide]
        by_cases hg : g ∈ Subgroup.zpowers a
        · exact conjLength_le_of_mem_zpowers_three hab l hj0 hjp hg
        · exact conjLength_le_of_notMem_zpowers_three hab l hj0 hjp hg
      · by_cases hg : g ∈ Subgroup.zpowers a
        · refine (conjLength_le_of_mem_zpowers_odd hp hp_odd hn3' hpn hab l hj0 hjp hg).trans ?_
          have hp3 : 3 ≤ p := by obtain ⟨m, rfl⟩ := hp_odd; have := hp.two_le; omega
          have hpow1 := Nat.one_le_pow (n - 2) p hp.pos; exact Nat.div_le_div_right (by omega)
        · exact conjLength_le_of_notMem_zpowers_odd hp hp_odd hn3' hpn hab l hj0 hjp hg
    · have hab := isModularStdGenPair_canonical hp hn3
      let a₀ : ModularGroupOfOrderPrimePow p n := SplitMetacyclicGroup.a _ _ _ _
      let b₀ : ModularGroupOfOrderPrimePow p n := (SplitMetacyclicGroup.s _ _ _ _)⁻¹
      have hT_mem : ({a₀, b₀} : Set (ModularGroupOfOrderPrimePow p n)) ∈
          Group.normalGenSetsBounded _ 2 := by
        simpa [a₀, b₀] using pair_mem_normalGenSetsBounded_two hp (Or.inr ⟨hp_odd, hn3'⟩) hab 0
          Nat.zero_lt_one hp.one_lt
      exact (odd_le_conjDiamSet_pair hp hp_odd hn3' hab).trans
        (le_iSup₂ (f := fun U (_ : U ∈ Group.normalGenSetsBounded _ 2) ↦ Group.conjDiamSet U)
          ({a₀, b₀} : Set (ModularGroupOfOrderPrimePow p n)) hT_mem)

/-- For every $n \ge 4$, the conjugacy diameter of $M_n(2)$ is $2^{n - 3} + 1$. -/
theorem conjugacyDiameter_two_eq {n : ℕ} (hn : 4 ≤ n) :
    Group.conjugacyDiameter (ModularGroupOfOrderPrimePow 2 n) = ((2 ^ (n - 3) + 1 : ℕ) : ENat) := by
  simpa only [↓reduceIte] using conjugacyDiameter_eq Nat.prime_two (Or.inl ⟨rfl, hn⟩)

/-- For every odd prime $p$ and $n \ge 3$, the conjugacy diameter of $M_n(p)$ is
$\frac{p^{n - 2} + p - 2}{2}$. -/
theorem conjugacyDiameter_odd_eq {p n : ℕ} (hp : p.Prime) (hp_odd : Odd p) (hn : 3 ≤ n) :
    Group.conjugacyDiameter (ModularGroupOfOrderPrimePow p n) =
      (((p ^ (n - 2) + p - 2) / 2 : ℕ) : ENat) := by
  have hp_ne2 : p ≠ 2 := by rintro rfl; exact (Nat.not_odd_iff_even.mpr even_two) hp_odd
  simpa only [hp_ne2, ↓reduceIte] using conjugacyDiameter_eq hp (Or.inr ⟨hp_odd, hn⟩)

/-- Isomorphism-invariant form of the conjugacy diameter formula for any group $G$ isomorphic to
$M_n(p)$ ($p$ prime, $n \ge 4$ if $p = 2$, $n \ge 3$ if $p$ is odd). -/
theorem conjugacyDiameter_eq_of_mulEquiv {G : Type*} [Group G] {p n : ℕ} (hp : p.Prime)
    (hn : (p = 2 ∧ 4 ≤ n) ∨ (Odd p ∧ 3 ≤ n)) (e : G ≃* ModularGroupOfOrderPrimePow p n) :
    Group.conjugacyDiameter G = if p = 2 then ((2 ^ (n - 3) + 1 : ℕ) : ENat)
      else (((p ^ (n - 2) + p - 2) / 2 : ℕ) : ENat) :=
  (Group.conjugacyDiameter_congr e).trans (conjugacyDiameter_eq hp hn)

/-- Concrete non-vacuity witness at $(p, n) = (2, 4)$: $\Delta(M_4(2)) = 3$. -/
theorem conjugacyDiameter_two_four :
    Group.conjugacyDiameter (ModularGroupOfOrderPrimePow 2 4) = 3 := by
  rw [conjugacyDiameter_two_eq le_rfl]; norm_num

/-- Concrete non-vacuity witness at $(p, n) = (3, 3)$: $\Delta(M_3(3)) = 2$. -/
theorem conjugacyDiameter_three_three :
    Group.conjugacyDiameter (ModularGroupOfOrderPrimePow 3 3) = 2 := by
  rw [conjugacyDiameter_odd_eq Nat.prime_three (by decide) le_rfl]; norm_num

end MainTheorem

end Modular

end Papers.arxiv_2401_09645

end
