module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengmeng Gao, Dun Zhou, "Dynamics of a
   class of time-period strongly 2-cooperative system: Integer-valued Lyapunov function and
   embedding property of limit sets", arXiv:2401.08137, https://arxiv.org/abs/2401.08137, DOI:
   https://doi.org/10.1016/j.jde.2025.01.004. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finite.Defs
public import Mathlib.Data.Set.Basic

import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Linear Combinations in Infinite Subsets of Natural Numbers

This module formalizes Section 2.3 (Lemma 2.2, `main.tex` L327–342) of Gao–Zhou,
concerning positive-integer linear combinations of triples drawn from two infinite subsets
$M, N \subseteq \mathbb{N}$.

## Main declarations

- `Papers.arxiv_2401_08137.exist_k`: Tereščák's arithmetic linear-combination identity
  $m_3 = l_1 n_1 + l_2 n_2 + n_3 - k_1 m_1 - k_2 m_2$ with $k_1 m_1 + k_2 m_2 + m_1 < n_3$,
  for arbitrary infinite subsets $M, N \subseteq \mathbb{N}$.
- `Papers.arxiv_2401_08137.exist_k_literal`: proof that the verbatim printed identity
  $m_3 = l_1 n_1 + l_2^2 + n_3 - k_1 m_1 + k_2 m_2$ also holds for arbitrary infinite subsets
  $M, N \subseteq \mathbb{N}$.
- `Papers.arxiv_2401_08137.exists_exist_k_even_odd_witness`: concrete nontrivial instantiation
  on the infinite sets of even and odd natural numbers.

## Source correspondence

Corresponds to `main.tex` (Section 2.3, Lemma 2.2, L327–342): `exist_k` and `exist_k_literal`
(see `README.md` `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2401_08137

open Set

section NaturalNumberSets

/-- Pigeonhole lemma for infinite subsets of $\mathbb{N}$: for any $d \ge 1$ and any infinite set
$S \subseteq \mathbb{N}$, there exists a remainder $r < d$ with $\{x \in S \mid x \bmod d = r\}$
infinite. -/
private lemma exists_infinite_mod_eq {S : Set ℕ} (hS : S.Infinite) {d : ℕ} (hd : 0 < d) :
    ∃ r < d, {x ∈ S | x % d = r}.Infinite := by
  by_contra! hfin
  have hcov : S ⊆ ⋃ r ∈ Finset.range d, {x ∈ S | x % d = r} := by
    intro x hx
    exact Set.mem_biUnion (Finset.mem_range.mpr (Nat.mod_lt x hd)) ⟨hx, rfl⟩
  have hU_fin : (⋃ r ∈ Finset.range d, {x ∈ S | x % d = r}).Finite :=
    Set.Finite.biUnion (Finset.finite_toSet (Finset.range d))
      fun r hr ↦ hfin r (Finset.mem_range.mp hr)
  exact hS (hU_fin.subset hcov)

/-- Removing all elements $\le B$ from an infinite subset of $\mathbb{N}$ leaves an infinite set. -/
private lemma infinite_inter_Ioi {S : Set ℕ} (hS : S.Infinite) (B : ℕ) :
    {x ∈ S | B < x}.Infinite := by
  have hsub : S \ Set.Iic B ⊆ {x ∈ S | B < x} := fun x hx ↦ ⟨hx.1, Nat.lt_of_not_ge hx.2⟩
  exact (hS.sdiff (Set.finite_Iic B)).mono hsub

/-- Tereščák's linear combination lemma for two infinite subsets $M, N \subseteq \mathbb{N}$:
there exist strictly increasing triples $m_1 < m_2 < m_3$ in $M$ and $n_1 < n_2 < n_3$ in $N$ and
positive integers $k_1, k_2, l_1, l_2 \ge 1$ such that $k_1 m_1 + k_2 m_2 + m_1 < n_3$ and
$m_3 = l_1 n_1 + l_2 n_2 + n_3 - k_1 m_1 - k_2 m_2$ in $\mathbb{Z}$. -/
theorem exist_k {M N : Set ℕ} (hM_inf : M.Infinite) (hN_inf : N.Infinite) :
    ∃ m₁ ∈ M, ∃ m₂ ∈ M, ∃ m₃ ∈ M, ∃ n₁ ∈ N, ∃ n₂ ∈ N, ∃ n₃ ∈ N,
      ∃ k₁ k₂ l₁ l₂ : ℕ,
        m₁ < m₂ ∧ m₂ < m₃ ∧ n₁ < n₂ ∧ n₂ < n₃ ∧
        1 ≤ k₁ ∧ 1 ≤ k₂ ∧ 1 ≤ l₁ ∧ 1 ≤ l₂ ∧
        k₁ * m₁ + k₂ * m₂ + m₁ < n₃ ∧
        (m₃ : ℤ) = (l₁ : ℤ) * n₁ + (l₂ : ℤ) * n₂ + n₃ - (k₁ : ℤ) * m₁ - (k₂ : ℤ) * m₂ := by
  have hM2 : {m ∈ M | 1 < m}.Infinite := infinite_inter_Ioi hM_inf 1
  have hN2 : {n ∈ N | 1 < n}.Infinite := infinite_inter_Ioi hN_inf 1
  obtain ⟨n₁, hn₁M, hn₁_gt⟩ := hN2.nonempty
  have hn₁_pos : 0 < n₁ := by omega
  obtain ⟨r, -, hM₁⟩ := exists_infinite_mod_eq hM2 hn₁_pos
  obtain ⟨s, -, hN₁⟩ := exists_infinite_mod_eq (infinite_inter_Ioi hN2 n₁) hn₁_pos
  obtain ⟨m₁, ⟨hm₁M, _⟩, hm₁_mod⟩ := hM₁.nonempty
  obtain ⟨m₂, ⟨⟨hm₂M, _⟩, hm₂_mod⟩, hm₁₂⟩ := hM₁.exists_gt m₁
  obtain ⟨n₂, ⟨⟨hn₂M, _⟩, hn₁₂⟩, hn₂_mod⟩ := hN₁.nonempty
  let k₁ : ℕ := n₁ - 1
  let k₂ : ℕ := n₁
  let l₂ : ℕ := n₁ - 1
  obtain ⟨n₃, ⟨⟨⟨hn₃M, _⟩, _⟩, hn₃_mod⟩, hn₃_gt⟩ :=
    hN₁.exists_gt (max n₂ (k₁ * m₁ + k₂ * m₂ + m₁))
  obtain ⟨m₃, ⟨⟨hm₃M, _⟩, hm₃_mod⟩, hm₃_gt⟩ :=
    hM₁.exists_gt (max m₂ (n₁ + l₂ * n₂ + n₃))
  have hn₂₃ : n₂ < n₃ := (le_max_left _ _).trans_lt hn₃_gt
  have hk_lt_n₃ : k₁ * m₁ + k₂ * m₂ + m₁ < n₃ := (le_max_right _ _).trans_lt hn₃_gt
  have hm₂₃ : m₂ < m₃ := (le_max_left _ _).trans_lt hm₃_gt
  have hm₃_big : n₁ + l₂ * n₂ + n₃ < m₃ := (le_max_right _ _).trans_lt hm₃_gt
  let d : ℕ := (m₃ + k₁ * m₁ + k₂ * m₂) - (l₂ * n₂ + n₃)
  have hd_gt : n₁ < d := by omega
  have hd_dvd_int : (n₁ : ℤ) ∣ (d : ℤ) := by
    have hd_cast : (d : ℤ) = ((m₃ : ℤ) + (k₁ : ℤ) * m₁ + (k₂ : ℤ) * m₂) -
        ((l₂ : ℤ) * n₂ + n₃) := by omega
    have hk₁_cast : (k₁ : ℤ) = (n₁ : ℤ) - 1 := by omega
    have hk₂_cast : (k₂ : ℤ) = n₁ := rfl
    have hm₁_div : (m₁ : ℤ) = n₁ * (m₁ / n₁ : ℕ) + r := by
      exact_mod_cast (hm₁_mod ▸ (Nat.div_add_mod m₁ n₁).symm)
    have hm₂_div : (m₂ : ℤ) = n₁ * (m₂ / n₁ : ℕ) + r := by
      exact_mod_cast (hm₂_mod ▸ (Nat.div_add_mod m₂ n₁).symm)
    have hm₃_div : (m₃ : ℤ) = n₁ * (m₃ / n₁ : ℕ) + r := by
      exact_mod_cast (hm₃_mod ▸ (Nat.div_add_mod m₃ n₁).symm)
    have hn₂_div : (n₂ : ℤ) = n₁ * (n₂ / n₁ : ℕ) + s := by
      exact_mod_cast (hn₂_mod ▸ (Nat.div_add_mod n₂ n₁).symm)
    have hn₃_div : (n₃ : ℤ) = n₁ * (n₃ / n₁ : ℕ) + s := by
      exact_mod_cast (hn₃_mod ▸ (Nat.div_add_mod n₃ n₁).symm)
    refine ⟨(m₃ / n₁ : ℕ) + (k₁ : ℤ) * (m₁ / n₁ : ℕ) + (n₁ : ℤ) * (m₂ / n₁ : ℕ) + 2 * r -
      ((l₂ : ℤ) * (n₂ / n₁ : ℕ) + (n₃ / n₁ : ℕ) + s), ?_⟩
    rw [hd_cast, hm₁_div, hm₂_div, hm₃_div, hn₂_div, hn₃_div, hk₁_cast, hk₂_cast]
    ring
  have hd_dvd : n₁ ∣ d := Int.ofNat_dvd.mp hd_dvd_int
  let l₁ : ℕ := d / n₁
  have hl₁_mul : l₁ * n₁ = d := Nat.div_mul_cancel hd_dvd
  have hl₁_ge : 1 ≤ l₁ := Nat.div_pos hd_gt.le hn₁_pos
  refine ⟨m₁, hm₁M, m₂, hm₂M, m₃, hm₃M, n₁, hn₁M, n₂, hn₂M, n₃, hn₃M, k₁, k₂, l₁, l₂,
    hm₁₂, hm₂₃, hn₁₂, hn₂₃, by omega, by omega, hl₁_ge, by omega, hk_lt_n₃, ?_⟩
  have h_nat_eq : l₁ * n₁ + (l₂ * n₂ + n₃) = m₃ + k₁ * m₁ + k₂ * m₂ := by omega
  omega

/-- Quadratic-term linear combination lemma for two infinite subsets $M, N \subseteq \mathbb{N}$:
there exist strictly increasing triples $m_1 < m_2 < m_3$ in $M$ and $n_1 < n_2 < n_3$ in $N$ and
positive integers $k_1, k_2, l_1, l_2 \ge 1$ such that $k_1 m_1 + k_2 m_2 + m_1 < n_3$ and
$m_3 = l_1 n_1 + l_2 l_2 + n_3 - k_1 m_1 + k_2 m_2$ in $\mathbb{Z}$. -/
theorem exist_k_literal {M N : Set ℕ} (hM_inf : M.Infinite) (hN_inf : N.Infinite) :
    ∃ m₁ ∈ M, ∃ m₂ ∈ M, ∃ m₃ ∈ M, ∃ n₁ ∈ N, ∃ n₂ ∈ N, ∃ n₃ ∈ N,
      ∃ k₁ k₂ l₁ l₂ : ℕ,
        m₁ < m₂ ∧ m₂ < m₃ ∧ n₁ < n₂ ∧ n₂ < n₃ ∧
        1 ≤ k₁ ∧ 1 ≤ k₂ ∧ 1 ≤ l₁ ∧ 1 ≤ l₂ ∧
        k₁ * m₁ + k₂ * m₂ + m₁ < n₃ ∧
        (m₃ : ℤ) = (l₁ : ℤ) * n₁ + (l₂ : ℤ) * l₂ + n₃ - (k₁ : ℤ) * m₁ + (k₂ : ℤ) * m₂ := by
  have hM2 : {m ∈ M | 1 < m}.Infinite := infinite_inter_Ioi hM_inf 1
  have hN2 : {n ∈ N | 1 < n}.Infinite := infinite_inter_Ioi hN_inf 1
  obtain ⟨m₁, hm₁M, hm₁_gt⟩ := hM2.nonempty
  have hm₁_pos : 0 < m₁ := by omega
  obtain ⟨s, -, hN₀⟩ := exists_infinite_mod_eq hN2 hm₁_pos
  obtain ⟨n₁, ⟨hn₁M, hn₁_gt⟩, hn₁_mod⟩ := hN₀.nonempty
  have hn₁_pos : 0 < n₁ := by omega
  obtain ⟨n₂, ⟨⟨hn₂M, _⟩, hn₂_mod⟩, hn₁₂⟩ := hN₀.exists_gt n₁
  obtain ⟨t, -, hN₁⟩ := exists_infinite_mod_eq (infinite_inter_Ioi hN₀ n₂) hn₁_pos
  obtain ⟨nw, ⟨⟨_, hnwm⟩, _⟩, hnw_mod⟩ := hN₁.nonempty
  let g : ℕ := Nat.gcd m₁ n₁
  have hg_dvd_t : g ∣ t := by
    have hg_m₁ : (g : ℤ) ∣ m₁ := Int.ofNat_dvd.mpr (Nat.gcd_dvd_left m₁ n₁)
    have hg_n₁ : (g : ℤ) ∣ n₁ := Int.ofNat_dvd.mpr (Nat.gcd_dvd_right m₁ n₁)
    have hm₁_diff : (m₁ : ℤ) ∣ (nw : ℤ) - (n₁ : ℤ) := by
      refine ⟨(nw / m₁ : ℕ) - (n₁ / m₁ : ℕ), ?_⟩
      have h1 : (m₁ : ℤ) * (nw / m₁ : ℕ) + s = nw := by
        exact_mod_cast (hnwm ▸ Nat.div_add_mod nw m₁)
      have h2 : (m₁ : ℤ) * (n₁ / m₁ : ℕ) + s = n₁ := by
        exact_mod_cast (hn₁_mod ▸ Nat.div_add_mod n₁ m₁)
      linear_combination -h1 + h2
    have hg_nw : (g : ℤ) ∣ nw :=
      (Int.dvd_iff_dvd_of_dvd_sub (hg_m₁.trans hm₁_diff)).mpr hg_n₁
    have ht_eq : (t : ℤ) = (nw : ℤ) - n₁ * (nw / n₁ : ℕ) := by
      have h : (n₁ : ℤ) * (nw / n₁ : ℕ) + t = nw := by
        exact_mod_cast (hnw_mod ▸ Nat.div_add_mod nw n₁)
      linear_combination h
    apply Int.ofNat_dvd.mp
    rw [ht_eq]
    exact dvd_sub hg_nw (hg_n₁.mul_right _)
  let a : ℤ := (t / g : ℕ) * Nat.gcdA m₁ n₁
  obtain ⟨u, hu⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg a (by omega : (n₁ : ℤ) ≠ 0))
  let k₁ : ℕ := u + n₁
  let k₂ : ℕ := 1
  let l₂ : ℕ := n₁
  have hk₁_cong : (n₁ : ℤ) ∣ (k₁ : ℤ) * m₁ - t := by
    have hk₁_a : (n₁ : ℤ) ∣ (k₁ : ℤ) - a := by
      refine ⟨1 - a / n₁, ?_⟩
      have hmod := Int.emod_add_mul_ediv a n₁
      have hk₁_def : (k₁ : ℤ) = (u : ℤ) + n₁ := rfl
      linear_combination hk₁_def - hu + hmod
    have ha_m₁ : a * m₁ - t = (n₁ : ℤ) * (-(t / g : ℕ) * Nat.gcdB m₁ n₁) := by
      have hbez := Nat.gcd_eq_gcd_ab m₁ n₁
      have htg : (t / g : ℕ) * g = t := Nat.div_mul_cancel hg_dvd_t
      have htg_z : ((t / g : ℕ) : ℤ) * (g : ℤ) = t := by exact_mod_cast htg
      calc
        a * m₁ - t =
            ((t / g : ℕ) : ℤ) * ((m₁ : ℤ) * Nat.gcdA m₁ n₁) - ((t / g : ℕ) : ℤ) * g := by
          rw [htg_z]; ring
        _ = ((t / g : ℕ) : ℤ) * ((m₁ : ℤ) * Nat.gcdA m₁ n₁ - g) := by ring
        _ = (n₁ : ℤ) * (-(t / g : ℕ) * Nat.gcdB m₁ n₁) := by
          rw [show (g : ℤ) = Nat.gcd m₁ n₁ from rfl, hbez]; ring
    have hsplit : (k₁ : ℤ) * m₁ - t = ((k₁ : ℤ) - a) * m₁ + (a * m₁ - t) := by ring
    rw [hsplit]
    exact dvd_add (hk₁_a.mul_right _) ⟨-(t / g : ℕ) * Nat.gcdB m₁ n₁, ha_m₁⟩
  obtain ⟨r, -, hM₁⟩ := exists_infinite_mod_eq (infinite_inter_Ioi hM2 m₁) hn₁_pos
  obtain ⟨m₂, ⟨⟨hm₂M, _⟩, hm₁₂⟩, hm₂_mod⟩ := hM₁.nonempty
  obtain ⟨n₃, ⟨⟨⟨⟨hn₃M, _⟩, _⟩, _⟩, hn₃_mod⟩, hn₃_gt⟩ :=
    hN₁.exists_gt (max n₂ (k₁ * m₁ + k₂ * m₂ + m₁))
  obtain ⟨m₃, ⟨⟨⟨hm₃M, _⟩, _⟩, hm₃_mod⟩, hm₃_gt⟩ :=
    hM₁.exists_gt (max m₂ (n₁ + l₂ * l₂ + n₃ + k₂ * m₂))
  have hn₂₃ : n₂ < n₃ := (le_max_left _ _).trans_lt hn₃_gt
  have hk_lt_n₃ : k₁ * m₁ + k₂ * m₂ + m₁ < n₃ := (le_max_right _ _).trans_lt hn₃_gt
  have hm₂₃ : m₂ < m₃ := (le_max_left _ _).trans_lt hm₃_gt
  have hm₃_big : n₁ + l₂ * l₂ + n₃ + k₂ * m₂ < m₃ := (le_max_right _ _).trans_lt hm₃_gt
  let d : ℕ := (m₃ + k₁ * m₁) - (l₂ * l₂ + n₃ + k₂ * m₂)
  have hd_gt : n₁ < d := by omega
  have hd_dvd_int : (n₁ : ℤ) ∣ (d : ℤ) := by
    have hd_cast : (d : ℤ) = ((m₃ : ℤ) - m₂) + ((k₁ : ℤ) * m₁ - t) -
        ((l₂ : ℤ) * l₂ + ((n₃ : ℤ) - t)) := by
      have hk₂_one : (k₂ : ℤ) * m₂ = m₂ := one_mul _
      omega
    have hm_diff : (n₁ : ℤ) ∣ (m₃ : ℤ) - m₂ := by
      refine ⟨(m₃ / n₁ : ℕ) - (m₂ / n₁ : ℕ), ?_⟩
      have h1 : (n₁ : ℤ) * (m₃ / n₁ : ℕ) + r = m₃ := by
        exact_mod_cast (hm₃_mod ▸ Nat.div_add_mod m₃ n₁)
      have h2 : (n₁ : ℤ) * (m₂ / n₁ : ℕ) + r = m₂ := by
        exact_mod_cast (hm₂_mod ▸ Nat.div_add_mod m₂ n₁)
      linear_combination -h1 + h2
    have hn_diff : (n₁ : ℤ) ∣ (n₃ : ℤ) - t := by
      refine ⟨(n₃ / n₁ : ℕ), ?_⟩
      have h : (n₁ : ℤ) * (n₃ / n₁ : ℕ) + t = n₃ := by
        exact_mod_cast (hn₃_mod ▸ Nat.div_add_mod n₃ n₁)
      linear_combination -h
    have hl₂_dvd : (n₁ : ℤ) ∣ (l₂ : ℤ) * l₂ := dvd_mul_right (n₁ : ℤ) (n₁ : ℤ)
    rw [hd_cast]
    exact dvd_sub (dvd_add hm_diff hk₁_cong) (dvd_add hl₂_dvd hn_diff)
  have hd_dvd : n₁ ∣ d := Int.ofNat_dvd.mp hd_dvd_int
  let l₁ : ℕ := d / n₁
  have hl₁_mul : l₁ * n₁ = d := Nat.div_mul_cancel hd_dvd
  have hl₁_ge : 1 ≤ l₁ := Nat.div_pos hd_gt.le hn₁_pos
  refine ⟨m₁, hm₁M, m₂, hm₂M, m₃, hm₃M, n₁, hn₁M, n₂, hn₂M, n₃, hn₃M, k₁, k₂, l₁, l₂,
    hm₁₂, hm₂₃, hn₁₂, hn₂₃, by omega, le_rfl, hl₁_ge, by omega, hk_lt_n₃, ?_⟩
  have h_nat_eq : l₁ * n₁ + (l₂ * l₂ + n₃ + k₂ * m₂) = m₃ + k₁ * m₁ := by omega
  omega

/-- Concrete instantiation of `exist_k` on the infinite sets of even and odd natural numbers. -/
theorem exists_exist_k_even_odd_witness :
    ∃ m₁ ∈ {k : ℕ | Even k}, ∃ m₂ ∈ {k : ℕ | Even k}, ∃ m₃ ∈ {k : ℕ | Even k},
      ∃ n₁ ∈ {k : ℕ | Odd k}, ∃ n₂ ∈ {k : ℕ | Odd k}, ∃ n₃ ∈ {k : ℕ | Odd k},
      ∃ k₁ k₂ l₁ l₂ : ℕ,
        m₁ < m₂ ∧ m₂ < m₃ ∧ n₁ < n₂ ∧ n₂ < n₃ ∧
        1 ≤ k₁ ∧ 1 ≤ k₂ ∧ 1 ≤ l₁ ∧ 1 ≤ l₂ ∧
        k₁ * m₁ + k₂ * m₂ + m₁ < n₃ ∧
        (m₃ : ℤ) = (l₁ : ℤ) * n₁ + (l₂ : ℤ) * n₂ + n₃ - (k₁ : ℤ) * m₁ - (k₂ : ℤ) * m₂ := by
  have hE : ({k : ℕ | Even k} : Set ℕ).Infinite :=
    Set.infinite_of_forall_exists_gt fun n ↦ ⟨2 * (n + 1), ⟨n + 1, by ring⟩, by omega⟩
  have hO : ({k : ℕ | Odd k} : Set ℕ).Infinite :=
    Set.infinite_of_forall_exists_gt fun n ↦ ⟨2 * n + 1, ⟨n, rfl⟩, by omega⟩
  exact exist_k hE hO

end NaturalNumberSets

end Papers.arxiv_2401_08137
