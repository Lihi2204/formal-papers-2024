module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Rui-Jing Wang,
"On a problem of Pongsriiam", arXiv:2402.07931 (v2),
https://arxiv.org/abs/2402.07931. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv-2402.07931/README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.EulerProduct.Basic

import PaperLib.NumberTheory.ArithmeticFunction.UnitShiftTotient
import PaperLib.NumberTheory.EulerProduct.PrimeSupport
import Mathlib.NumberTheory.ZetaValues

/-!
# Linear Congruences Modulo $d$ and Associated Dirichlet Series

Formalizes the congruence counts $B_k(d) = \#\{m \in \mathbb{Z}/d\mathbb{Z} : 30m + k = 0\}$
(including $B_0(d)$ at $k = 0$), their coprime multiplicativity, prime-power values, uniform
upper bounds, interval counting estimates on $[1, \lfloor x \rfloor]$, and the Euler-product and
closed-form evaluations of the Dirichlet series $\beta_k = \sum_{d=1}^{\infty} B_k(d)/d^2$ from
Section 2 of Rui-Jing Wang, *On a problem of Pongsriiam* (arXiv:2402.07931v2).

## Main declarations

- `Papers.arxiv_2402_07931.modThirtyCongruenceCount`,
  `Papers.arxiv_2402_07931.modThirtyCongruenceCount_def`: number of residue classes
  $m \in \mathbb{Z}/d\mathbb{Z}$ satisfying $30m + k = 0$.
- `Papers.arxiv_2402_07931.modThirtyCongruenceCount_zero_right`,
  `Papers.arxiv_2402_07931.modThirtyCongruenceCount_one_right`,
  `Papers.arxiv_2402_07931.modThirtyCongruenceCount_zero_left`,
  `Papers.arxiv_2402_07931.modThirtyCongruenceCount_of_coprime`:
  boundary values and explicit arithmetic characterizations of $B_0(d)$ and $B_k(d)$.
- `Papers.arxiv_2402_07931.modThirtyCongruenceCount_mul`: coprime multiplicativity of
  $d \mapsto B_k(d)$.
- `Papers.arxiv_2402_07931.modThirtyCongruenceCount_zero_prime_pow_of_not_dvd`,
  `Papers.arxiv_2402_07931.modThirtyCongruenceCount_prime_pow_of_not_dvd`,
  `Papers.arxiv_2402_07931.modThirtyCongruenceCount_zero_prime_pow_of_mem`,
  `Papers.arxiv_2402_07931.modThirtyCongruenceCount_prime_pow_of_mem`: prime-power evaluations at
  primes not dividing $30$ and at $p \in \{2, 3, 5\}$.
- `Papers.arxiv_2402_07931.modThirtyCongruenceCount_zero_le_thirty`,
  `Papers.arxiv_2402_07931.modThirtyCongruenceCount_le_one`:
  uniform upper bounds $B_0(d) \le 30$ and $B_k(d) \le 1$ when $\gcd(k, 30) = 1$.
- `Papers.arxiv_2402_07931.abs_card_Icc_dvd_thirty_mul_add_sub_le`: uniform remainder bound
  $\bigl|\#\{m \in [1, \lfloor x \rfloor] : d \mid 30m + k\} - B_k(d)\,x/d\bigr| \le B_k(d)$.
- `Papers.arxiv_2402_07931.modThirtyDirichletConst`,
  `Papers.arxiv_2402_07931.modThirtyDirichletConst_def`,
  `Papers.arxiv_2402_07931.modThirtyDirichletConst_eq_tsum_succ`,
  `Papers.arxiv_2402_07931.summable_modThirtyCongruenceCount_div_sq`:
  the Dirichlet series $\beta_k = \sum_{d=1}^{\infty} B_k(d)/d^2$ and its summability.
- `Papers.arxiv_2402_07931.hasProd_euler_modThirtyDirichletConst`,
  `Papers.arxiv_2402_07931.hasProd_one_sub_prime_sq_inv_not_dvd_thirty`,
  `Papers.arxiv_2402_07931.modThirtyDirichletConst_zero`,
  `Papers.arxiv_2402_07931.modThirtyDirichletConst_of_coprime`:
  Euler product expansion and closed forms $\beta_0 = 319\pi^2/1080$ and $\beta_k = 8\pi^2/75$.

## Source correspondence

References to `main.tex` (arXiv:2402.07931v2, Section 2):
- Definitions of $B_0(d)$, $B_k(d)$, $\beta_0$, $\beta_k$, multiplicativity, prime-power values,
  bounds, and Euler-product evaluations: `Papers.arxiv_2402_07931.modThirtyCongruenceCount`,
  `Papers.arxiv_2402_07931.modThirtyCongruenceCount_mul`,
  `Papers.arxiv_2402_07931.modThirtyCongruenceCount_zero_prime_pow_of_not_dvd`,
  `Papers.arxiv_2402_07931.modThirtyCongruenceCount_prime_pow_of_not_dvd`,
  `Papers.arxiv_2402_07931.modThirtyCongruenceCount_zero_prime_pow_of_mem`,
  `Papers.arxiv_2402_07931.modThirtyCongruenceCount_prime_pow_of_mem`,
  `Papers.arxiv_2402_07931.modThirtyCongruenceCount_zero_le_thirty`,
  `Papers.arxiv_2402_07931.modThirtyCongruenceCount_le_one`,
  `Papers.arxiv_2402_07931.modThirtyDirichletConst`,
  `Papers.arxiv_2402_07931.hasProd_euler_modThirtyDirichletConst`,
  `Papers.arxiv_2402_07931.hasProd_one_sub_prime_sq_inv_not_dvd_thirty`,
  `Papers.arxiv_2402_07931.modThirtyDirichletConst_zero`,
  `Papers.arxiv_2402_07931.modThirtyDirichletConst_of_coprime`.
- Interval congruence counting identity used in Lemma 2.1 and Lemma 2.2:
  `Papers.arxiv_2402_07931.abs_card_Icc_dvd_thirty_mul_add_sub_le`.
-/

@[expose] public section

namespace Papers.arxiv_2402_07931

section CongruenceCount

/-- Number of residue classes $m \in \mathbb{Z}/d\mathbb{Z}$ satisfying $30m + k = 0$. -/
noncomputable def modThirtyCongruenceCount (k d : ℕ) : ℕ :=
  Nat.card {m : ZMod d // (30 : ZMod d) * m + (k : ZMod d) = 0}

/-- Definitional unfolding of `Papers.arxiv_2402_07931.modThirtyCongruenceCount`. -/
theorem modThirtyCongruenceCount_def (k d : ℕ) :
    modThirtyCongruenceCount k d =
      Nat.card {m : ZMod d // (30 : ZMod d) * m + (k : ZMod d) = 0} :=
  rfl

@[simp]
theorem modThirtyCongruenceCount_zero_right (k : ℕ) :
    modThirtyCongruenceCount k 0 = if 30 ∣ k then 1 else 0 := by
  rw [modThirtyCongruenceCount_def]
  change Nat.card {m : ℤ // (30 : ℤ) * m + (k : ℤ) = 0} = if 30 ∣ k then 1 else 0
  by_cases h : 30 ∣ k
  · rw [ite_eq_left h]
    obtain ⟨q, rfl⟩ := h
    have hsub : Subsingleton {m : ℤ // (30 : ℤ) * m + ((30 * q : ℕ) : ℤ) = 0} :=
      ⟨fun ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ ↦ Subtype.ext (by linarith)⟩
    exact Nat.card_of_subsingleton ⟨-(q : ℤ), by push_cast; ring⟩
  · rw [ite_eq_right h]
    have hemp : IsEmpty {m : ℤ // (30 : ℤ) * m + (k : ℤ) = 0} :=
      ⟨fun ⟨m, hm⟩ ↦ h (Int.ofNat_dvd.mp ⟨-m, by omega⟩)⟩
    exact Nat.card_of_isEmpty

@[simp]
theorem modThirtyCongruenceCount_one_right (k : ℕ) :
    modThirtyCongruenceCount k 1 = 1 := by
  rw [modThirtyCongruenceCount_def]
  exact Nat.card_of_subsingleton ⟨0, Subsingleton.elim _ _⟩

private lemma gcd_val_thirty_zmod {d : ℕ} (hd : 0 < d) :
    Nat.gcd (30 : ZMod d).val d = Nat.gcd 30 d := by
  let _ : NeZero d := ⟨hd.ne'⟩
  rw [show (30 : ZMod d) = ((30 : ℕ) : ZMod d) from rfl, ZMod.val_natCast, ← Nat.gcd_rec d 30,
    Nat.gcd_comm]

/-- For $d > 0$, the homogeneous congruence $30m \equiv 0 \pmod d$ has exactly $\gcd(30, d)$
solutions modulo $d$. -/
theorem modThirtyCongruenceCount_zero_left {d : ℕ} (hd : 0 < d) :
    modThirtyCongruenceCount 0 d = Nat.gcd 30 d := by
  rw [modThirtyCongruenceCount_def]
  have heq : {m : ZMod d // (30 : ZMod d) * m + ((0 : ℕ) : ZMod d) = 0} ≃
      {m : ZMod d // (30 : ZMod d) * m = 0} :=
    Equiv.subtypeEquivRight fun _ ↦ by simp
  rw [Nat.card_congr heq, ZMod.natCard_mul_eq_of_exists hd ⟨0, mul_zero _⟩,
    gcd_val_thirty_zmod hd]

/-- For $d > 0$ and $\gcd(k, 30) = 1$, the congruence $30m + k \equiv 0 \pmod d$ has a unique
solution modulo $d$ if $\gcd(d, 30) = 1$, and no solutions otherwise. -/
theorem modThirtyCongruenceCount_of_coprime {k : ℕ} (hcop : k.Coprime 30) {d : ℕ} (hd : 0 < d) :
    modThirtyCongruenceCount k d = if d.Coprime 30 then 1 else 0 := by
  let _ : NeZero d := ⟨hd.ne'⟩
  rw [modThirtyCongruenceCount_def]
  have heq : {m : ZMod d // (30 : ZMod d) * m + (k : ZMod d) = 0} ≃
      {m : ZMod d // (30 : ZMod d) * m = -(k : ZMod d)} :=
    Equiv.subtypeEquivRight fun _ ↦ add_eq_zero_iff_eq_neg
  rw [Nat.card_congr heq]
  by_cases hd30 : d.Coprime 30
  · rw [ite_eq_left hd30, ZMod.natCard_mul_eq hd, gcd_val_thirty_zmod hd,
      Nat.gcd_comm, hd30.gcd_eq_one, ite_eq_left (one_dvd _)]
  · rw [ite_eq_right hd30]
    have hemp : IsEmpty {m : ZMod d // (30 : ZMod d) * m = -(k : ZMod d)} := by
      refine ⟨fun ⟨m, hm⟩ ↦ hd30 ?_⟩
      have hz : ((30 * m.val + k : ℕ) : ZMod d) = 0 := by
        push_cast
        rw [ZMod.natCast_zmod_val, add_eq_zero_iff_eq_neg.mpr hm]
      have hdvd_sum : d.gcd 30 ∣ 30 * m.val + k :=
        (Nat.gcd_dvd_left d 30).trans ((ZMod.natCast_eq_zero_iff _ _).mp hz)
      have hdvd_k : d.gcd 30 ∣ k :=
        (Nat.dvd_add_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_right d 30) m.val)).mp hdvd_sum
      have hdvd_one : d.gcd 30 ∣ 1 :=
        hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd_k (Nat.gcd_dvd_right d 30)
      exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_one_of_dvd_one hdvd_one)
    exact Nat.card_of_isEmpty

/-- Coprime multiplicativity of $d \mapsto B_k(d)$ via the Chinese remainder isomorphism. -/
theorem modThirtyCongruenceCount_mul {k m n : ℕ} (hcop : m.Coprime n) :
    modThirtyCongruenceCount k (m * n) =
      modThirtyCongruenceCount k m * modThirtyCongruenceCount k n := by
  rw [modThirtyCongruenceCount_def, modThirtyCongruenceCount_def, modThirtyCongruenceCount_def,
    ← Nat.card_prod]
  let e : ZMod (m * n) ≃+* ZMod m × ZMod n := ZMod.chineseRemainder hcop
  have hiff : ∀ x : ZMod (m * n),
      (30 : ZMod (m * n)) * x + (k : ZMod (m * n)) = 0 ↔
        (30 : ZMod m) * (e x).1 + (k : ZMod m) = 0 ∧
          (30 : ZMod n) * (e x).2 + (k : ZMod n) = 0 := fun x ↦ by
    rw [← map_eq_zero_iff e e.injective, map_add, map_mul, map_ofNat, map_natCast, Prod.ext_iff]
    rfl
  refine Nat.card_congr
    { toFun := fun ⟨x, hx⟩ ↦ ⟨⟨(e x).1, ((hiff x).mp hx).1⟩, ⟨(e x).2, ((hiff x).mp hx).2⟩⟩
      invFun := fun ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩ ↦
        ⟨e.symm (x₁, x₂), (hiff _).mpr (by rw [e.apply_symm_apply]; exact ⟨hx₁, hx₂⟩)⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (e.symm_apply_apply x)
      right_inv := fun ⟨⟨x₁, _⟩, ⟨x₂, _⟩⟩ ↦ by
        ext <;> simp }

/-- At any prime power $p^\alpha$ with $p \nmid 30$, $B_0(p^\alpha) = 1$. -/
theorem modThirtyCongruenceCount_zero_prime_pow_of_not_dvd {p α : ℕ} (hp : p.Prime)
    (h30 : ¬ p ∣ 30) : modThirtyCongruenceCount 0 (p ^ α) = 1 := by
  rw [modThirtyCongruenceCount_zero_left (pow_pos hp.pos α)]
  exact ((hp.coprime_iff_not_dvd.mpr h30).symm.pow_right α).gcd_eq_one

/-- For $\gcd(k, 30) = 1$ and any prime power $p^\alpha$ with $p \nmid 30$, $B_k(p^\alpha) = 1$. -/
theorem modThirtyCongruenceCount_prime_pow_of_not_dvd {k p α : ℕ} (hk : k.Coprime 30)
    (hp : p.Prime) (h30 : ¬ p ∣ 30) : modThirtyCongruenceCount k (p ^ α) = 1 := by
  rw [modThirtyCongruenceCount_of_coprime hk (pow_pos hp.pos α),
    ite_eq_left ((hp.coprime_iff_not_dvd.mpr h30).pow_left α)]

/-- For $p \in \{2, 3, 5\}$ and $\alpha > 0$, $B_0(p^\alpha) = p$. -/
theorem modThirtyCongruenceCount_zero_prime_pow_of_mem {p α : ℕ}
    (hp : p ∈ ({2, 3, 5} : Finset ℕ)) (hα : 0 < α) :
    modThirtyCongruenceCount 0 (p ^ α) = p := by
  obtain ⟨β, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hα.ne'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · rw [modThirtyCongruenceCount_zero_left (by positivity), pow_succ',
      show (30 : ℕ) = 2 * 15 by decide, Nat.gcd_mul_left,
      ((by decide : Nat.Coprime 15 2).pow_right β).gcd_eq_one, mul_one]
  · rw [modThirtyCongruenceCount_zero_left (by positivity), pow_succ',
      show (30 : ℕ) = 3 * 10 by decide, Nat.gcd_mul_left,
      ((by decide : Nat.Coprime 10 3).pow_right β).gcd_eq_one, mul_one]
  · rw [modThirtyCongruenceCount_zero_left (by positivity), pow_succ',
      show (30 : ℕ) = 5 * 6 by decide, Nat.gcd_mul_left,
      ((by decide : Nat.Coprime 6 5).pow_right β).gcd_eq_one, mul_one]

/-- For $\gcd(k, 30) = 1$, $p \in \{2, 3, 5\}$, and $\alpha > 0$, $B_k(p^\alpha) = 0$. -/
theorem modThirtyCongruenceCount_prime_pow_of_mem {k p α : ℕ} (hk : k.Coprime 30)
    (hp : p ∈ ({2, 3, 5} : Finset ℕ)) (hα : 0 < α) :
    modThirtyCongruenceCount k (p ^ α) = 0 := by
  have hp_props : 0 < p ∧ 1 < p ∧ p ∣ 30 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> decide
  rw [modThirtyCongruenceCount_of_coprime hk (pow_pos hp_props.1 α),
    ite_eq_right (Nat.not_coprime_of_dvd_of_dvd hp_props.2.1 (dvd_pow_self p hα.ne')
      hp_props.2.2)]

private lemma modThirtyCongruenceCount_le_thirty (k d : ℕ) :
    modThirtyCongruenceCount k d ≤ 30 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [modThirtyCongruenceCount_zero_right]
    split_ifs <;> omega
  · rw [modThirtyCongruenceCount_def]
    have heq : {m : ZMod d // (30 : ZMod d) * m + (k : ZMod d) = 0} ≃
        {m : ZMod d // (30 : ZMod d) * m = -(k : ZMod d)} :=
      Equiv.subtypeEquivRight fun _ ↦ add_eq_zero_iff_eq_neg
    rw [Nat.card_congr heq, ZMod.natCard_mul_eq hd, gcd_val_thirty_zmod hd]
    split_ifs
    · exact Nat.gcd_le_left d (by decide)
    · exact Nat.zero_le 30

/-- Uniform upper bound $B_0(d) \le 30$ for every $d \in \mathbb{N}$. -/
theorem modThirtyCongruenceCount_zero_le_thirty (d : ℕ) :
    modThirtyCongruenceCount 0 d ≤ 30 :=
  modThirtyCongruenceCount_le_thirty 0 d

/-- Uniform upper bound $B_k(d) \le 1$ for every $d \in \mathbb{N}$ when $\gcd(k, 30) = 1$. -/
theorem modThirtyCongruenceCount_le_one {k : ℕ} (hk : k.Coprime 30) (d : ℕ) :
    modThirtyCongruenceCount k d ≤ 1 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [modThirtyCongruenceCount_zero_right]
    split_ifs <;> omega
  · rw [modThirtyCongruenceCount_of_coprime hk hd]
    split_ifs <;> omega

end CongruenceCount

section IntervalCount

private lemma dvd_thirty_mul_add_iff_zmod (k d m : ℕ) :
    d ∣ 30 * m + k ↔ (30 : ZMod d) * (m : ZMod d) + (k : ZMod d) = 0 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rfl

private lemma injOn_natCast_zmod_Icc (a L d : ℕ) (hL : L ≤ d) :
    Set.InjOn (fun m : ℕ ↦ (m : ZMod d)) ↑(Finset.Icc (a + 1) (a + L)) := by
  intro m₁ hm₁ m₂ hm₂ hcast
  simp only [Finset.mem_coe, Finset.mem_Icc] at hm₁ hm₂
  have hmod : m₁ ≡ m₂ [MOD d] := (ZMod.natCast_eq_natCast_iff m₁ m₂ d).mp hcast
  rcases le_total m₁ m₂ with hle | hle
  · have hdvd : d ∣ m₂ - m₁ := (Nat.modEq_iff_dvd' hle).mp hmod
    have hzero := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    omega
  · have hdvd : d ∣ m₁ - m₂ := (Nat.modEq_iff_dvd' hle).mp hmod.symm
    have hzero := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    omega

private lemma card_filter_zmod_eq_congruenceCount (k : ℕ) {d : ℕ} (hd : 0 < d) :
    (let _ : NeZero d := ⟨hd.ne'⟩
     (Finset.univ.filter (fun z : ZMod d ↦ (30 : ZMod d) * z + (k : ZMod d) = 0)).card) =
      modThirtyCongruenceCount k d := by
  let _ : NeZero d := ⟨hd.ne'⟩
  rw [modThirtyCongruenceCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma card_filter_Icc_le_congruenceCount (k : ℕ) {d : ℕ} (hd : 0 < d) (a L : ℕ)
    (hL : L ≤ d) :
    ((Finset.Icc (a + 1) (a + L)).filter (fun m ↦ d ∣ 30 * m + k)).card ≤
      modThirtyCongruenceCount k d := by
  let _ : NeZero d := ⟨hd.ne'⟩
  rw [← card_filter_zmod_eq_congruenceCount k hd]
  refine Finset.card_le_card_of_injOn (fun m : ℕ ↦ (m : ZMod d)) (fun m hm ↦ ?_)
    ((injOn_natCast_zmod_Icc a L d hL).mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
  simp only [Finset.mem_coe, Finset.mem_filter] at hm ⊢
  exact ⟨Finset.mem_univ _, (dvd_thirty_mul_add_iff_zmod k d m).mp hm.2⟩

private lemma card_filter_Icc_add_eq_congruenceCount (k : ℕ) {d : ℕ} (hd : 0 < d) (a : ℕ) :
    ((Finset.Icc (a + 1) (a + d)).filter (fun m ↦ d ∣ 30 * m + k)).card =
      modThirtyCongruenceCount k d := by
  let _ : NeZero d := ⟨hd.ne'⟩
  apply le_antisymm (card_filter_Icc_le_congruenceCount k hd a d le_rfl)
  rw [← card_filter_zmod_eq_congruenceCount k hd]
  have himg : (Finset.Icc (a + 1) (a + d)).image (fun m : ℕ ↦ (m : ZMod d)) = Finset.univ := by
    refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
    rw [Finset.card_image_of_injOn (injOn_natCast_zmod_Icc a d d le_rfl), Nat.card_Icc,
      Finset.card_univ, ZMod.card]
    omega
  have hsub : Finset.univ.filter (fun z : ZMod d ↦ (30 : ZMod d) * z + (k : ZMod d) = 0) ⊆
      ((Finset.Icc (a + 1) (a + d)).filter (fun m ↦ d ∣ 30 * m + k)).image
        (fun m : ℕ ↦ (m : ZMod d)) := by
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    have hz_mem : z ∈ (Finset.Icc (a + 1) (a + d)).image (fun m : ℕ ↦ (m : ZMod d)) := by
      rw [himg]; exact Finset.mem_univ z
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hz_mem
    exact Finset.mem_image.mpr ⟨m, Finset.mem_filter.mpr
      ⟨hm, (dvd_thirty_mul_add_iff_zmod k d m).mpr hz⟩, rfl⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

private lemma Icc_one_add_eq_union (A B : ℕ) :
    Finset.Icc 1 (A + B) = Finset.Icc 1 A ∪ Finset.Icc (A + 1) (A + B) := by
  ext m
  simp only [Finset.mem_Icc, Finset.mem_union]
  omega

private lemma disjoint_Icc_one_add (A B : ℕ) :
    Disjoint (Finset.Icc 1 A) (Finset.Icc (A + 1) (A + B)) := by
  rw [Finset.disjoint_left]
  intro m hm₁ hm₂
  simp only [Finset.mem_Icc] at hm₁ hm₂
  omega

private lemma card_filter_Icc_mul_eq (k : ℕ) {d : ℕ} (hd : 0 < d) (q : ℕ) :
    ((Finset.Icc 1 (q * d)).filter (fun m ↦ d ∣ 30 * m + k)).card =
      q * modThirtyCongruenceCount k d := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hmul : (q + 1) * d = q * d + d := Nat.succ_mul q d
    rw [hmul, Icc_one_add_eq_union (q * d) d, Finset.filter_union,
      Finset.card_union_of_disjoint
        ((disjoint_Icc_one_add (q * d) d).mono (Finset.filter_subset _ _)
          (Finset.filter_subset _ _)),
      ih, card_filter_Icc_add_eq_congruenceCount k hd (q * d), Nat.succ_mul]

/-- For $d > 0$ and $x \ge 0$, the number of integers $1 \le m \le \lfloor x \rfloor$ satisfying
$d \mid 30m + k$ differs from $B_k(d)\,x/d$ by at most $B_k(d)$ in absolute value. -/
theorem abs_card_Icc_dvd_thirty_mul_add_sub_le (k : ℕ) {d : ℕ} (hd : 0 < d) {x : ℝ}
    (hx : 0 ≤ x) :
    |(((Finset.Icc 1 ⌊x⌋₊).filter (fun m ↦ d ∣ 30 * m + k)).card : ℝ) -
        (modThirtyCongruenceCount k d : ℝ) * (x / (d : ℝ))| ≤
      (modThirtyCongruenceCount k d : ℝ) := by
  let M : ℕ := ⌊x⌋₊
  let q : ℕ := M / d
  let r : ℕ := M % d
  have hM_eq : M = q * d + r := by
    dsimp only [q, r]
    rw [mul_comm, Nat.div_add_mod]
  have hr_lt : r < d := Nat.mod_lt M hd
  let R : ℕ := ((Finset.Icc (q * d + 1) (q * d + r)).filter (fun m ↦ d ∣ 30 * m + k)).card
  have hcard : ((Finset.Icc 1 M).filter (fun m ↦ d ∣ 30 * m + k)).card =
      q * modThirtyCongruenceCount k d + R := by
    rw [hM_eq, Icc_one_add_eq_union (q * d) r, Finset.filter_union,
      Finset.card_union_of_disjoint
        ((disjoint_Icc_one_add (q * d) r).mono (Finset.filter_subset _ _)
          (Finset.filter_subset _ _)),
      card_filter_Icc_mul_eq k hd q]
  have hR_le : (R : ℝ) ≤ (modThirtyCongruenceCount k d : ℝ) := by
    exact_mod_cast card_filter_Icc_le_congruenceCount k hd (q * d) r hr_lt.le
  have hR_nonneg : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hq_le : (q : ℝ) ≤ x / (d : ℝ) := by
    rw [le_div_iff₀ hd_pos]
    have hqd_le_M : ((q * d : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : q * d ≤ M)
    simpa only [Nat.cast_mul] using hqd_le_M.trans (Nat.floor_le hx)
  have hx_lt_succ : x / (d : ℝ) < (q : ℝ) + 1 := by
    rw [div_lt_iff₀ hd_pos]
    have hM_lt : x < (M : ℝ) + 1 := Nat.lt_floor_add_one x
    have hsucc_le : (M : ℝ) + 1 ≤ ((q : ℝ) + 1) * (d : ℝ) := by
      have hnat : M + 1 ≤ (q + 1) * d := by rw [Nat.succ_mul]; omega
      exact_mod_cast hnat
    exact hM_lt.trans_le hsucc_le
  have hB_nonneg : (0 : ℝ) ≤ (modThirtyCongruenceCount k d : ℝ) := Nat.cast_nonneg _
  have hprod_nonneg :
      (0 : ℝ) ≤ (modThirtyCongruenceCount k d : ℝ) * (x / (d : ℝ) - (q : ℝ)) :=
    mul_nonneg hB_nonneg (sub_nonneg.mpr hq_le)
  have hprod_le :
      (modThirtyCongruenceCount k d : ℝ) * (x / (d : ℝ) - (q : ℝ)) ≤
        (modThirtyCongruenceCount k d : ℝ) := by
    calc (modThirtyCongruenceCount k d : ℝ) * (x / (d : ℝ) - (q : ℝ))
        ≤ (modThirtyCongruenceCount k d : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) hB_nonneg
      _ = (modThirtyCongruenceCount k d : ℝ) := mul_one _
  change |(((Finset.Icc 1 M).filter (fun m ↦ d ∣ 30 * m + k)).card : ℝ) -
      (modThirtyCongruenceCount k d : ℝ) * (x / (d : ℝ))| ≤
    (modThirtyCongruenceCount k d : ℝ)
  rw [hcard, Nat.cast_add, Nat.cast_mul]
  have hrew :
      (q : ℝ) * (modThirtyCongruenceCount k d : ℝ) + (R : ℝ) -
          (modThirtyCongruenceCount k d : ℝ) * (x / (d : ℝ)) =
        (R : ℝ) - (modThirtyCongruenceCount k d : ℝ) * (x / (d : ℝ) - (q : ℝ)) := by ring
  rw [hrew, abs_le]
  constructor <;> linarith

end IntervalCount

section DirichletSeries

/-- The Dirichlet-series constant $\beta_k = \sum_{d=1}^{\infty} B_k(d)/d^2$ associated with the
congruence $30m + k \equiv 0 \pmod d$. -/
noncomputable def modThirtyDirichletConst (k : ℕ) : ℝ :=
  ∑' d : ℕ, (modThirtyCongruenceCount k d : ℝ) / (d : ℝ) ^ 2

/-- Definitional unfolding of `Papers.arxiv_2402_07931.modThirtyDirichletConst`. -/
theorem modThirtyDirichletConst_def (k : ℕ) :
    modThirtyDirichletConst k = ∑' d : ℕ, (modThirtyCongruenceCount k d : ℝ) / (d : ℝ) ^ 2 :=
  rfl

/-- Summability of $d \mapsto B_k(d)/d^2$ on $\mathbb{N}$ for every $k \in \mathbb{N}$. -/
theorem summable_modThirtyCongruenceCount_div_sq (k : ℕ) :
    Summable (fun d : ℕ ↦ (modThirtyCongruenceCount k d : ℝ) / (d : ℝ) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun d ↦ by positivity) (fun d ↦ ?_)
    (hasSum_zeta_two.summable.mul_left 30)
  have hle : (modThirtyCongruenceCount k d : ℝ) ≤ 30 := by
    exact_mod_cast modThirtyCongruenceCount_le_thirty k d
  calc (modThirtyCongruenceCount k d : ℝ) / (d : ℝ) ^ 2
      ≤ 30 / (d : ℝ) ^ 2 := div_le_div_of_nonneg_right hle (sq_nonneg _)
    _ = 30 * ((1 : ℝ) / (d : ℝ) ^ 2) := by ring

/-- Shifting the index of `Papers.arxiv_2402_07931.modThirtyDirichletConst` to $d \ge 1$ ($d + 1$
for $d \in \mathbb{N}$), since the $d = 0$ term vanishes. -/
theorem modThirtyDirichletConst_eq_tsum_succ (k : ℕ) :
    modThirtyDirichletConst k =
      ∑' d : ℕ, (modThirtyCongruenceCount k (d + 1) : ℝ) / ((d + 1 : ℕ) : ℝ) ^ 2 := by
  rw [modThirtyDirichletConst_def, (summable_modThirtyCongruenceCount_div_sq k).tsum_eq_zero_add]
  simp

private lemma modThirtySummand_mul {k m n : ℕ} (hcop : m.Coprime n) :
    (modThirtyCongruenceCount k (m * n) : ℝ) / ((m * n : ℕ) : ℝ) ^ 2 =
      ((modThirtyCongruenceCount k m : ℝ) / (m : ℝ) ^ 2) *
        ((modThirtyCongruenceCount k n : ℝ) / (n : ℝ) ^ 2) := by
  rw [modThirtyCongruenceCount_mul hcop]
  push_cast
  ring

/-- Euler product representation of $\beta_k = \sum_{d=1}^{\infty} B_k(d)/d^2$ over all primes. -/
theorem hasProd_euler_modThirtyDirichletConst (k : ℕ) :
    HasProd
      (fun p : Nat.Primes ↦
        ∑' j : ℕ, (modThirtyCongruenceCount k ((p : ℕ) ^ j) : ℝ) / (((p : ℕ) ^ j : ℕ) : ℝ) ^ 2)
      (modThirtyDirichletConst k) :=
  EulerProduct.eulerProduct_hasProd
    (f := fun d ↦ (modThirtyCongruenceCount k d : ℝ) / (d : ℝ) ^ 2)
    (by simp) (fun hcop ↦ modThirtySummand_mul hcop)
    (summable_modThirtyCongruenceCount_div_sq k).norm (by simp)

private lemma tsum_one_div_prime_pow_sq {p : ℕ} (hp : p.Prime) :
    (∑' j : ℕ, (1 : ℝ) / ((p ^ j : ℕ) : ℝ) ^ 2) = (1 - (1 : ℝ) / (p : ℝ) ^ 2)⁻¹ := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp.two_le
  have hsq : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
  have hlt : (1 : ℝ) / (p : ℝ) ^ 2 < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hcongr : ∀ j : ℕ, (1 : ℝ) / ((p ^ j : ℕ) : ℝ) ^ 2 = ((1 : ℝ) / (p : ℝ) ^ 2) ^ j :=
    fun j ↦ by
      rw [one_div_pow, Nat.cast_pow]
      ring
  simp_rw [hcongr]
  exact tsum_geometric_of_lt_one (by positivity) hlt

private lemma prime_mem_two_three_five_iff_dvd_thirty {p : ℕ} (hp : p.Prime) :
    p ∈ (({2, 3, 5} : Finset ℕ) : Set ℕ) ↔ p ∣ 30 := by
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl) <;> decide
  · intro hdvd
    have h30 : (30 : ℕ) = 2 * (3 * 5) := by decide
    rw [h30] at hdvd
    rcases hp.dvd_mul.mp hdvd with h2 | h15
    · left
      exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
    · rcases hp.dvd_mul.mp h15 with h3 | h5
      · right; left
        exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3
      · right; right
        exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp h5

private lemma primes_two_three_five : ∀ p ∈ ({2, 3, 5} : Finset ℕ), p.Prime := by
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · exact Nat.prime_two
  · exact Nat.prime_three
  · exact Nat.prime_five

private lemma tsum_one_div_sq_compl_two_three_five :
    (∑' r : Nat.primeSupportSet {p : ℕ | p.Prime ∧ p ∉ (({2, 3, 5} : Finset ℕ) : Set ℕ)},
      (1 : ℝ) / ((r : ℕ) : ℝ) ^ 2) = 8 * Real.pi ^ 2 / 75 := by
  let g : ℕ → ℝ := fun n ↦ (1 : ℝ) / (n : ℝ) ^ 2
  have hg₀ : g 0 = 0 := by simp [g]
  have hg₁ : g 1 = 1 := by simp [g]
  have hmul : ∀ {m n : ℕ}, m.Coprime n → g (m * n) = g m * g n := fun {m n} _ ↦ by
    dsimp only [g]; push_cast; ring
  have hsum : Summable (fun n ↦ ‖g n‖) := hasSum_zeta_two.summable.norm
  have hsplit := EulerProduct.tsum_eq_prod_mul_tsum_primeSupportSet_compl hg₀ hg₁ hmul hsum
    primes_two_three_five
  rw [hasSum_zeta_two.tsum_eq] at hsplit
  have hprod : (∏ p ∈ ({2, 3, 5} : Finset ℕ), ∑' k : ℕ, g (p ^ k)) = 25 / 16 := by
    have h2 : (∑' k : ℕ, g (2 ^ k)) = (1 - (1 : ℝ) / (2 : ℝ) ^ 2)⁻¹ :=
      tsum_one_div_prime_pow_sq Nat.prime_two
    have h3 : (∑' k : ℕ, g (3 ^ k)) = (1 - (1 : ℝ) / (3 : ℝ) ^ 2)⁻¹ :=
      tsum_one_div_prime_pow_sq Nat.prime_three
    have h5 : (∑' k : ℕ, g (5 ^ k)) = (1 - (1 : ℝ) / (5 : ℝ) ^ 2)⁻¹ :=
      tsum_one_div_prime_pow_sq Nat.prime_five
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
      h2, h3, h5]
    norm_num
  rw [hprod] at hsplit
  linarith

/-- Closed-form Euler product $\prod_{p \nmid 30} (1 - p^{-2})^{-1} = 8\pi^2/75$. -/
theorem hasProd_one_sub_prime_sq_inv_not_dvd_thirty :
    HasProd (fun p : {p : Nat.Primes // ¬ (p : ℕ) ∣ 30} ↦ (1 - ((p : ℕ) : ℝ) ^ (-2 : ℤ))⁻¹)
      (8 * Real.pi ^ 2 / 75) := by
  let g : ℕ → ℝ := fun n ↦ (1 : ℝ) / (n : ℝ) ^ 2
  have hg₁ : g 1 = 1 := by simp [g]
  have hmul : ∀ {m n : ℕ}, m.Coprime n → g (m * n) = g m * g n := fun {m n} _ ↦ by
    dsimp only [g]; push_cast; ring
  have hsum : Summable (fun n ↦ ‖g n‖) := hasSum_zeta_two.summable.norm
  have hep := EulerProduct.hasProd_compl_primeSupportSet_of_summable hg₁ hmul hsum
    (({2, 3, 5} : Finset ℕ) : Set ℕ)
  rw [tsum_one_div_sq_compl_two_three_five] at hep
  let e : {p : Nat.Primes // ¬ (p : ℕ) ∣ 30} ≃
      {p : Nat.Primes // (p : ℕ) ∉ (({2, 3, 5} : Finset ℕ) : Set ℕ)} :=
    Equiv.subtypeEquivRight fun p ↦ (prime_mem_two_three_five_iff_dvd_thirty p.2).not.symm
  refine (e.hasProd_iff.mpr hep).congr_fun fun p ↦ ?_
  dsimp only [Function.comp_def, e, Equiv.subtypeEquivRight_apply, g]
  rw [tsum_one_div_prime_pow_sq p.1.2]
  congr 2
  rw [zpow_neg, zpow_two, ← sq, one_div]

private lemma modThirtyDirichletConst_eq_prod_mul_compl (k : ℕ) :
    modThirtyDirichletConst k =
      (∏ p ∈ ({2, 3, 5} : Finset ℕ),
          ∑' j : ℕ, (modThirtyCongruenceCount k (p ^ j) : ℝ) / ((p ^ j : ℕ) : ℝ) ^ 2) *
        ∑' r : Nat.primeSupportSet {p : ℕ | p.Prime ∧ p ∉ (({2, 3, 5} : Finset ℕ) : Set ℕ)},
          (modThirtyCongruenceCount k (r : ℕ) : ℝ) / ((r : ℕ) : ℝ) ^ 2 :=
  EulerProduct.tsum_eq_prod_mul_tsum_primeSupportSet_compl
    (f := fun d ↦ (modThirtyCongruenceCount k d : ℝ) / (d : ℝ) ^ 2)
    (by simp) (by simp) (fun hcop ↦ modThirtySummand_mul hcop)
    (summable_modThirtyCongruenceCount_div_sq k).norm primes_two_three_five

private lemma pos_and_coprime_thirty_of_mem_compl {r : ℕ}
    (hr : r ∈ Nat.primeSupportSet {p : ℕ | p.Prime ∧ p ∉ (({2, 3, 5} : Finset ℕ) : Set ℕ)}) :
    0 < r ∧ r.Coprime 30 := by
  have hsub : (({2, 3, 5} : Finset ℕ) : Set ℕ) ⊆ {p : ℕ | p.Prime} :=
    fun p hp ↦ primes_two_three_five p (Finset.mem_coe.mp hp)
  obtain ⟨hr_pos, hcop⟩ := (Nat.mem_primeSupportSet_compl_iff_coprime hsub).mp hr
  have hc2 : r.Coprime 2 := hcop 2 (by simp)
  have hc3 : r.Coprime 3 := hcop 3 (by simp)
  have hc5 : r.Coprime 5 := hcop 5 (by simp)
  refine ⟨hr_pos, ?_⟩
  rw [show (30 : ℕ) = 2 * (3 * 5) by decide]
  exact hc2.mul_right (hc3.mul_right hc5)

private lemma tsum_zero_euler_factor_of_mem {p : ℕ} (hp : p ∈ ({2, 3, 5} : Finset ℕ)) :
    (∑' j : ℕ, (modThirtyCongruenceCount 0 (p ^ j) : ℝ) / ((p ^ j : ℕ) : ℝ) ^ 2) =
      1 + ((1 : ℝ) / (p : ℝ)) * (1 - (1 : ℝ) / (p : ℝ) ^ 2)⁻¹ := by
  have hp_prime : p.Prime := primes_two_three_five p hp
  have hsum : Summable (fun j : ℕ ↦
      (modThirtyCongruenceCount 0 (p ^ j) : ℝ) / ((p ^ j : ℕ) : ℝ) ^ 2) :=
    (summable_modThirtyCongruenceCount_div_sq 0).comp_injective
      (Nat.pow_right_injective hp_prime.one_lt)
  rw [hsum.tsum_eq_zero_add]
  have h0 : (modThirtyCongruenceCount 0 (p ^ 0) : ℝ) / ((p ^ 0 : ℕ) : ℝ) ^ 2 = 1 := by simp
  have hsucc : ∀ j : ℕ,
      (modThirtyCongruenceCount 0 (p ^ (j + 1)) : ℝ) / ((p ^ (j + 1) : ℕ) : ℝ) ^ 2 =
        ((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / ((p ^ j : ℕ) : ℝ) ^ 2) := fun j ↦ by
    rw [modThirtyCongruenceCount_zero_prime_pow_of_mem hp (Nat.succ_pos j), pow_succ']
    have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
    push_cast
    field_simp [hp_ne]
    ring
  simp_rw [h0, hsucc, tsum_mul_left, tsum_one_div_prime_pow_sq hp_prime]

/-- Closed-form evaluation $\beta_0 = \sum_{d=1}^{\infty} B_0(d)/d^2 = 319\pi^2/1080$. -/
theorem modThirtyDirichletConst_zero :
    modThirtyDirichletConst 0 = 319 * Real.pi ^ 2 / 1080 := by
  rw [modThirtyDirichletConst_eq_prod_mul_compl 0]
  have hcompl :
      (∑' r : Nat.primeSupportSet {p : ℕ | p.Prime ∧ p ∉ (({2, 3, 5} : Finset ℕ) : Set ℕ)},
        (modThirtyCongruenceCount 0 (r : ℕ) : ℝ) / ((r : ℕ) : ℝ) ^ 2) =
        8 * Real.pi ^ 2 / 75 := by
    rw [← tsum_one_div_sq_compl_two_three_five]
    refine tsum_congr fun r ↦ ?_
    obtain ⟨hr_pos, hcop⟩ := pos_and_coprime_thirty_of_mem_compl r.2
    simp only [modThirtyCongruenceCount_zero_left hr_pos, hcop.symm.gcd_eq_one, Nat.cast_one]
  have hprod :
      (∏ p ∈ ({2, 3, 5} : Finset ℕ),
        ∑' j : ℕ, (modThirtyCongruenceCount 0 (p ^ j) : ℝ) / ((p ^ j : ℕ) : ℝ) ^ 2) =
        1595 / 576 := by
    have h2 := tsum_zero_euler_factor_of_mem (show 2 ∈ ({2, 3, 5} : Finset ℕ) by decide)
    have h3 := tsum_zero_euler_factor_of_mem (show 3 ∈ ({2, 3, 5} : Finset ℕ) by decide)
    have h5 := tsum_zero_euler_factor_of_mem (show 5 ∈ ({2, 3, 5} : Finset ℕ) by decide)
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
      h2, h3, h5]
    norm_num
  rw [hprod, hcompl]
  ring

/-- Closed-form evaluation $\beta_k = \sum_{d=1}^{\infty} B_k(d)/d^2 = 8\pi^2/75$ whenever
$\gcd(k, 30) = 1$. -/
theorem modThirtyDirichletConst_of_coprime {k : ℕ} (hk : k.Coprime 30) :
    modThirtyDirichletConst k = 8 * Real.pi ^ 2 / 75 := by
  rw [modThirtyDirichletConst_eq_prod_mul_compl k]
  have hcompl :
      (∑' r : Nat.primeSupportSet {p : ℕ | p.Prime ∧ p ∉ (({2, 3, 5} : Finset ℕ) : Set ℕ)},
        (modThirtyCongruenceCount k (r : ℕ) : ℝ) / ((r : ℕ) : ℝ) ^ 2) =
        8 * Real.pi ^ 2 / 75 := by
    rw [← tsum_one_div_sq_compl_two_three_five]
    refine tsum_congr fun r ↦ ?_
    obtain ⟨hr_pos, hcop⟩ := pos_and_coprime_thirty_of_mem_compl r.2
    simp only [modThirtyCongruenceCount_of_coprime hk hr_pos, ite_eq_left hcop, Nat.cast_one]
  have hprod :
      (∏ p ∈ ({2, 3, 5} : Finset ℕ),
        ∑' j : ℕ, (modThirtyCongruenceCount k (p ^ j) : ℝ) / ((p ^ j : ℕ) : ℝ) ^ 2) = 1 := by
    refine Finset.prod_eq_one fun p hp ↦ ?_
    rw [tsum_eq_single 0]
    · simp
    · intro j hj
      simp [modThirtyCongruenceCount_prime_pow_of_mem hk hp (Nat.pos_of_ne_zero hj)]
  rw [hprod, hcompl, one_mul]

end DirichletSeries

end Papers.arxiv_2402_07931
